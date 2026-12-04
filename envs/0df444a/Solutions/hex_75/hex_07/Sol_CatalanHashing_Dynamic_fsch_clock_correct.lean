-- Prove2me | solution 1 for CatalanHashing.Dynamic.fsch_clock_correct
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-03T17:56:04.444503+00:00
-- url     : https://prove2.me/submissions/13af746e-9bd6-417f-b496-c5e941353d38

import Definitions.hex_98.hex_6f.Def_CatalanHashing_Dynamic_ServicePopulation
import Definitions.hex_03.hex_f6.Def_CatalanHashing_Dynamic_ProcessorSharingLine
import Definitions.hex_3f.hex_38.Def_CatalanHashing_Dynamic_PSService

open MeasureTheory Set
open scoped Classical ENNReal Interval
namespace CatalanHashing.Dynamic.PSService
variable {ι : Type*} [Fintype ι]
private theorem rate_m (a d : ι → ℝ) : Measurable (rate a d) := by
  let b (t : ℝ) (i : ι) := decide (a i ≤ t ∧ t < d i)
  have hb : Measurable b := measurable_pi_lambda _ (fun i => by
    have eq (p : Prop) [Decidable p] : (if p then true else false) = decide p := by by_cases h : p <;> simp [h]
    have hp : MeasurableSet {t : ℝ | a i ≤ t ∧ t < d i} :=
      (measurableSet_le (measurable_const (a := a i)) measurable_id).inter (measurableSet_lt measurable_id (measurable_const (a := d i)))
    simpa only [b,eq] using (measurable_const (a := true)).ite
      hp (measurable_const (a := false)))
  let read (v : ι → Bool) : ℝ := ((Finset.univ.filter (fun i => v i)).card : ℝ)⁻¹
  convert (measurable_of_finite read).comp hb using 1
  funext t
  simp [rate,active,read,b,Function.comp_def]

private theorem rate_nn (a d : ι → ℝ) (t : ℝ) : 0 ≤ rate a d t := by unfold rate; positivity
private theorem rate_le (a d : ι → ℝ) (t : ℝ) : rate a d t ≤ 1 := by
  by_cases h : (active a d t).card = 0
  · simp [rate,h]
  · apply inv_le_one_of_one_le₀
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr h

private theorem rate_int (a d : ι → ℝ) (l r : ℝ) : IntervalIntegrable (rate a d) volume l r := by
  apply (intervalIntegrable_const (μ := volume) (a := l) (b := r) (c := (1:ℝ))).mono_fun
    (rate_m a d).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun t => by simpa [Real.norm_eq_abs,abs_of_nonneg (rate_nn a d t)] using rate_le a d t)

private theorem recv_add (a d : ι → ℝ) (l t r : ℝ) :
    received a d l t + received a d t r = received a d l r :=
  intervalIntegral.integral_add_adjacent_intervals (rate_int ..) (rate_int ..)

private theorem recv_pos (a d : ι → ℝ) {x : ι} {l r : ℝ} (hx : a x ≤ l) (hl : l < r)
    (he : r ≤ d x) : 0 < received a d l r := by
  have lower (t : ℝ) (ht : t ∈ Ioo l r) : (Fintype.card ι : ℝ)⁻¹ ≤ rate a d t := by
    have hm : x ∈ active a d t := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx.trans ht.1.le,ht.2.trans_le he⟩
    have pos : 0 < (active a d t).card := Finset.card_pos.mpr ⟨x,hm⟩
    exact inv_anti₀ (by exact_mod_cast pos) (by exact_mod_cast Finset.card_le_univ (active a d t))
  have h := intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume) hl.le intervalIntegrable_const
    (rate_int a d l r) lower
  have hcard : 0 < (Fintype.card ι : ℝ) := by letI : Nonempty ι := ⟨x⟩; exact_mod_cast Fintype.card_pos
  exact lt_of_lt_of_le (by rw [intervalIntegral.integral_const]; simp; exact mul_pos (sub_pos.mpr hl) (inv_pos.mpr hcard)) h

private theorem recv_congr_before (a d e : ι → ℝ) {l t : ℝ} (hlt : l ≤ t)
    (agree : ∀ i, d i = e i ∨ t ≤ min (d i) (e i)) :
    received a d l t = received a e l t := by
  have eq (u : ℝ) (hu : u ∈ Ioo l t) : rate a d u = rate a e u := by
    have same : active a d u = active a e u := by
      ext i
      rcases agree i with h | h
      · simp [active,h]
      · simp [active,hu.2.trans_le (h.trans (min_le_left ..)),hu.2.trans_le (h.trans (min_le_right ..))]
    rw [rate,rate,same]
  exact le_antisymm
    (intervalIntegral.integral_mono_on_of_le_Ioo hlt (rate_int ..) (rate_int ..) (fun u hu => (eq u hu).le))
    (intervalIntegral.integral_mono_on_of_le_Ioo hlt (rate_int ..) (rate_int ..) (fun u hu => (eq u hu).ge))

private theorem unique (size a d e : ι → ℝ) (hd : Valid size a d) (he : Valid size a e) : d = e := by
  by_contra hn
  let S := Finset.univ.filter (fun i => d i ≠ e i)
  have hex : ∃ i, d i ≠ e i := Function.ne_iff.mp hn
  obtain ⟨x,hx,hmin⟩ := S.exists_min_image (fun i => min (d i) (e i)) (by
    obtain ⟨i,hi⟩ := hex; exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩)
  let t := min (d x) (e x)
  have agree (i : ι) : d i = e i ∨ t ≤ min (d i) (e i) := by
    by_cases h : d i = e i
    · exact Or.inl h
    · exact Or.inr (hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
  have h := recv_congr_before a d e (le_min (hd x).1.le (he x).1.le) agree
  rcases lt_or_gt_of_ne (Finset.mem_filter.mp hx).2 with lt | gt
  · rw [min_eq_left lt.le,(hd x).2] at h
    have extra := recv_pos a e (x := x) (hd x).1.le lt le_rfl
    linarith [recv_add a e (a x) (d x) (e x),(he x).2]
  · rw [min_eq_right gt.le,(he x).2] at h
    have extra := recv_pos a d (x := x) (he x).1.le gt le_rfl
    linarith [recv_add a d (a x) (e x) (d x),(hd x).2]
open FairSojourn
private theorem clock_sub (a d : ι → ℝ) (l r : ℝ) :
    wallClock a d r - wallClock a d l = received a d l r := by
  unfold wallClock; linarith [recv_add a d 0 l r]

private theorem clock_mono (a d : ι → ℝ) : Monotone (wallClock a d) := by
  intro u v h
  apply sub_nonneg.mp
  rw [clock_sub]
  exact intervalIntegral.integral_nonneg h (fun t _ => rate_nn a d t)

private def cap (fs : List ℝ) (u : ℝ) := (fs.map (min u)).sum

private theorem cap_permute {fs gs : List ℝ} (h : fs.Perm gs) (u : ℝ) :
    cap fs u = cap gs u := (h.map _).sum_eq

private theorem cap_linear {fs : List ℝ} {v u : ℝ} (h : ∀ f ∈ fs, u ≤ f) (hvu : v ≤ u) :
    cap fs u - cap fs v = fs.length * (u-v) := by
  induction fs with
  | nil => simp [cap]
  | cons f fs ih =>
    have hf := h f (by simp)
    have hr := ih (fun z hz => h z (by simp [hz]))
    simp only [cap,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,
      min_eq_left hf,min_eq_left (hvu.trans hf)] at hr ⊢
    linarith

private theorem cap_monotone (fs : List ℝ) : Monotone (cap fs) := by
  intro u v huv
  induction fs with
  | nil => rfl
  | cons f fs ih => exact add_le_add (min_le_min_right _ huv) ih

/-- A virtual level is determined by elapsed service. Either all elapsed time is used,
or the level has reached every finish tag and the surplus elapsed time is idle. -/
private theorem advance_unique (fs : List ℝ) (hs : fs.Pairwise (· ≤ ·)) {v u d : ℝ}
    (hd : 0 ≤ d) (hu : v ≤ u) (budget : cap fs u - cap fs v ≤ d)
    (sat : cap fs u - cap fs v = d ∨ ∀ f ∈ fs, f ≤ u)
    (reach : u ≤ v ∨ ∃ f ∈ fs, u ≤ f) : advance v d fs = u := by
  induction fs generalizing v u d with
  | nil => simpa [advance] using hu.antisymm (by simpa using reach)
  | cons f fs ih =>
    have hp := List.pairwise_cons.mp hs
    let k : ℝ := fs.length + 1
    have hk : 0 < k := by dsimp [k]; positivity
    simp only [advance,Nat.cast_add,Nat.cast_one]
    by_cases low : f ≤ v
    · rw [if_pos low]
      have eq : cap (f::fs) u - cap (f::fs) v = cap fs u - cap fs v := by
        simp [cap,min_eq_right low,min_eq_right (low.trans hu)]
      apply ih hp.2 hd hu (eq ▸ budget)
      · exact sat.imp (fun h => eq ▸ h) (fun h x hx => h x (by simp [hx]))
      · rcases reach with h | ⟨a,ha,h⟩
        · exact Or.inl h
        · rcases List.mem_cons.mp ha with rfl | ha
          · exact Or.inl (h.trans low)
          · exact Or.inr ⟨_,ha,h⟩
    rw [if_neg low]
    have hfv : v ≤ f := le_of_not_ge low
    have all : ∀ z ∈ f::fs, f ≤ z := by intro z hz; rcases List.mem_cons.mp hz with rfl|h; rfl; exact hp.1 _ h
    have first := cap_linear all hfv
    have hklen : ((f::fs).length : ℝ) = k := by simp [k]
    rw [hklen] at first
    by_cases short : d ≤ k*(f-v)
    · rw [if_pos short]
      have ule : u ≤ f := by
        by_contra! h
        obtain hreach | ⟨z,hz,hzle⟩ := reach
        · linarith
        have strict : cap (f::fs) f < cap (f::fs) u := by
          have one (ls : List ℝ) (hmem : z ∈ ls) : cap ls f < cap ls u := by
            induction ls with
            | nil => simp at hmem
            | cons y ys ih =>
              rcases List.mem_cons.mp hmem with rfl | hmem
              · exact add_lt_add_of_lt_of_le (by simpa [min_eq_left hzle,min_eq_left (h.le.trans hzle)] using h)
                  (cap_monotone ys h.le)
              · exact add_lt_add_of_le_of_lt (min_le_min_right _ h.le) (ih hmem)
          exact one _ hz
        linarith
      have slope := cap_linear (fun z hz => ule.trans (all z hz)) hu
      rw [hklen] at slope
      have same : d = k*(u-v) := by
        rcases sat with hs | hall
        · linarith
        · have he := hall f (by simp)
          have := ule.antisymm he
          nlinarith
      change v+d/k = u
      rw [same,mul_div_cancel_left₀ _ hk.ne']
      ring
    · rw [if_neg short]
      have fu : f ≤ u := by
        rcases sat with hs | hall
        · by_contra! h; have := cap_monotone (f::fs) h.le; linarith
        · exact hall f (by simp)
      have eq : cap (f::fs) u - cap (f::fs) f = cap fs u - cap fs f := by simp [cap,min_eq_right fu]
      apply ih hp.2 (by linarith) fu (by linarith)
      · rcases sat with hs | hall
        · exact Or.inl (by linarith)
        · exact Or.inr fun z hz => hall z (by simp [hz])
      · rcases reach with h | ⟨z,hz,h⟩
        · exact Or.inl (h.trans hfv)
        · rcases List.mem_cons.mp hz with rfl | hz
          · exact Or.inl h
          · exact Or.inr ⟨_,hz,h⟩
private noncomputable def portion (a d : ι → ℝ) (i : ι) (u : ℝ) :=
  if u < d i then rate a d u else 0

private theorem portion_int (a d : ι → ℝ) (i : ι) (l r : ℝ) :
    IntervalIntegrable (portion a d i) volume l r := by
  apply (rate_int a d l r).mono_fun
    ((rate_m a d).ite (measurableSet_lt measurable_id measurable_const) measurable_const).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun u => by by_cases h : u < d i <;> simp [portion,h])

private theorem portion_eq (a d : ι → ℝ) (i : ι) (l r : ℝ) (hlr : l ≤ r) :
    (∫ u in l..r, portion a d i u) =
      min (wallClock a d r) (wallClock a d (d i)) - min (wallClock a d l) (wallClock a d (d i)) := by
  have early (u v : ℝ) (hu : u ≤ v) (hv : v ≤ d i) :
      (∫ t in u..v, portion a d i t) = received a d u v :=
    intervalIntegral.integral_congr_Ioo_of_le hu (fun q h => if_pos (h.2.trans_le hv))
  have late (u v : ℝ) (hu : u ≤ v) (hl : d i ≤ u) :
      (∫ t in u..v, portion a d i t) = 0 := by
    rw [intervalIntegral.integral_congr_Ioo_of_le (f := portion a d i) (g := fun _ => (0:ℝ)) hu
      (fun q h => if_neg ((hl.trans h.1.le).not_gt)),intervalIntegral.integral_zero]
  have mono := clock_mono a d
  by_cases h : r ≤ d i
  · rw [early _ _ hlr h,min_eq_left (mono h),min_eq_left (mono (hlr.trans h)),clock_sub]
  by_cases h' : d i ≤ l
  · rw [late _ _ hlr h',min_eq_right (mono (h'.trans hlr)),min_eq_right (mono h'),sub_self]
  · have h1 := le_of_not_ge h'
    have h2 := le_of_not_ge h
    rw [← intervalIntegral.integral_add_adjacent_intervals (portion_int a d i l (d i)) (portion_int a d i (d i) r),
      early _ _ h1 le_rfl,late _ _ h2 le_rfl,add_zero,min_eq_right (mono h2),min_eq_left (mono h1),clock_sub]

private theorem real_advance (a d : ι → ℝ) (l r : ℝ) (hlr : l ≤ r) (S : Finset ι)
    (early : ∀ i ∈ S, a i ≤ l) (late : ∀ i ∉ S, r ≤ a i)
    (fs : List ℝ) (sorted : fs.Pairwise (· ≤ ·)) (perm : fs.Perm (S.toList.map (fun i => wallClock a d (d i)))) :
    advance (wallClock a d l) (r-l) fs = wallClock a d r := by
  let V := wallClock a d
  have mono := clock_mono a d
  let B (u : ℝ) := ∑ i ∈ S, portion a d i u
  have integral : cap fs (V r) - cap fs (V l) = ∫ u in l..r, B u := by
    rw [cap_permute perm,cap_permute perm,intervalIntegral.integral_finsetSum (fun i _ => portion_int a d i l r)]
    simp only [portion_eq a d _ _ _ hlr,cap,List.map_map,Function.comp_def,Finset.sum_map_toList,Finset.sum_sub_distrib,V]
  have terms (u : ℝ) (hu : u ∈ Ioo l r) : B u = (active a d u).card * rate a d u := by
    have eq : S.filter (fun i => u < d i) = active a d u := by
      ext i
      constructor
      · intro hi
        obtain ⟨hi,hd⟩ := Finset.mem_filter.mp hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(early i hi).trans hu.1.le,hd⟩
      · intro hi
        obtain ⟨_,ha,hd⟩ := Finset.mem_filter.mp hi
        exact Finset.mem_filter.mpr ⟨by by_contra no; linarith [late i no,hu.2],hd⟩
    simp only [B,portion,← Finset.sum_filter,eq,Finset.sum_const,nsmul_eq_mul]
  have one (u : ℝ) (hu : u ∈ Ioo l r) (hi : (active a d u).Nonempty) : B u = 1 := by
    have hcard : ((active a d u).card:ℝ) ≠ 0 := by exact_mod_cast Finset.card_ne_zero.mpr hi
    rw [terms u hu,rate,mul_inv_cancel₀ hcard]
  have bound : cap fs (V r) - cap fs (V l) ≤ r-l := by
    rw [integral,← show (∫ _ : ℝ in l..r, (1:ℝ)) = r-l by simp]
    have bi : IntervalIntegrable B volume l r := by
      have eq : B = ∑ i ∈ S, portion a d i := by funext u; simp [B,Finset.sum_apply]
      rw [eq]; exact IntervalIntegrable.sum S (fun i _ => portion_int a d i l r)
    apply intervalIntegral.integral_mono_on_of_le_Ioo hlr bi intervalIntegrable_const
    intro u hu
    by_cases h : (active a d u).Nonempty
    · exact (one u hu h).le
    · simp [terms u hu,Finset.not_nonempty_iff_eq_empty.mp h]
  apply advance_unique fs sorted (sub_nonneg.mpr hlr) (mono hlr) bound
  · by_cases h : ∀ f ∈ fs, f ≤ V r
    · exact Or.inr h
    · push_neg at h
      obtain ⟨f,hf,hgt⟩ := h
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (perm.mem_iff.mp hf)
      have his := Finset.mem_toList.mp hi
      have hd : r < d i := lt_of_not_ge (fun he => hgt.not_ge (mono he))
      left
      rw [integral,intervalIntegral.integral_congr_Ioo_of_le (g := fun _ => (1:ℝ)) hlr]
      · simp
      · intro u hu
        exact one u hu ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(early i his).trans hu.1.le,hu.2.trans hd⟩⟩
  · by_cases h : ∃ f ∈ fs, V r ≤ f
    · exact Or.inr h
    left
    by_cases has : S.Nonempty
    · obtain ⟨i,hi,hmax⟩ := S.exists_max_image d has
      have hf := perm.mem_iff.mpr (List.mem_map_of_mem (f := fun i => V (d i)) (Finset.mem_toList.mpr hi))
      have hstrict : V (d i) < V r := lt_of_not_ge fun hle => h ⟨_,hf,hle⟩
      have di : d i < r := lt_of_not_ge fun hle => hstrict.not_ge (mono hle)
      let b := max l (d i)
      have hbr : b ≤ r := max_le hlr di.le
      have no : received a d b r = 0 := by
        unfold received
        rw [intervalIntegral.integral_congr_Ioo_of_le (g := fun _ => (0:ℝ)) hbr,intervalIntegral.integral_zero]
        intro u hu
        have empty : active a d u = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro j hj
          obtain ⟨_,ha,hd⟩ := Finset.mem_filter.mp hj
          by_cases hjS : j ∈ S
          · have := hmax j hjS; have := le_max_right l (d i); dsimp [b] at hu; linarith [hu.1]
          · linarith [late j hjS,hu.2]
        simp [rate,empty]
      have veq : V r = V b := sub_eq_zero.mp ((clock_sub a d b r).trans no)
      rcases le_total (d i) l with he | he
      · exact (by simpa only [b,max_eq_left he] using veq.le)
      · have := hstrict.ne (by simpa [b,max_eq_right he] using veq.symm)
        contradiction
    · have no : received a d l r = 0 := by
        unfold received
        rw [intervalIntegral.integral_congr_Ioo_of_le (g := fun _ => (0:ℝ)) hlr,intervalIntegral.integral_zero]
        intro u hu
        have empty : active a d u = ∅ := by
          ext i; simp [active,not_le.mpr (hu.2.trans_le (late i (fun hi => has ⟨_,hi⟩)))]
        simp [rate,empty]
      exact (sub_eq_zero.mp ((clock_sub a d l r).trans no)).le
private theorem fold_service (len : ι → ℕ) (a d : ι → ℝ) (hv : Valid (fun x => (len x : ℝ)) a d)
    (xs : List ι) (ord : xs.Pairwise (fun i j => a i ≤ a j)) (s : FairSojourn.Clock ι)
    (starts : ∀ i ∈ xs, s.time ≤ a i)
    (order : s.finishes.Pairwise (fun p q => p.2 ≤ q.2))
    (perm : ((s.finishes.map Prod.fst) ++ xs).Perm (Finset.univ : Finset ι).toList)
    (progress : s.virtualTime = wallClock a d s.time)
    (past : ∀ p ∈ s.finishes, a p.1 ≤ s.time ∧ p.2 = wallClock a d (d p.1)) :
    let result := xs.foldl (admitJob len a) s
    (result.finishes.map Prod.fst).Perm (Finset.univ : Finset ι).toList ∧
    ∀ p ∈ result.finishes, p.2 = wallClock a d (d p.1) := by
  induction xs generalizing s with
  | nil =>
    exact ⟨by simpa using perm,fun p hp => (past p hp).2⟩
  | cons x xs ih =>
    let labels := s.finishes.map Prod.fst
    let S := labels.toFinset
    have nd := List.nodup_append.mp (perm.nodup_iff.mpr (Finset.nodup_toList _))
    have right : ∀ i ∉ S, a x ≤ a i := by
      intro i hn
      have all := perm.mem_iff.mpr (show i ∈ (Finset.univ : Finset ι).toList by simp)
      rcases List.mem_append.mp all with h | h
      · exact False.elim (hn (List.mem_toFinset.mpr h))
      · rcases List.mem_cons.mp h with rfl | h
        · rfl
        · exact (List.pairwise_cons.mp ord).1 i h
    have left : ∀ i ∈ S, a i ≤ s.time := by
      intro i hi
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
      exact (past p hp).1
    let F (i : ι) := wallClock a d (d i)
    have eq : s.finishes.map Prod.snd = labels.map F := by
      dsimp only [labels]; rw [List.map_map]
      apply List.map_congr_left
      intro p hp
      exact (past p hp).2
    have tagp : (s.finishes.map Prod.snd).Perm (S.toList.map F) :=
      eq ▸ ((List.toFinset_toList nd.1).symm.map F)
    have sort : (s.finishes.map Prod.snd).Pairwise (· ≤ ·) := List.pairwise_map.mpr order
    have htime := starts x (by simp)
    let s' := admitJob len a s x
    have advance_eq : s'.virtualTime = wallClock a d (a x) := by
      change advance _ _ _ = _
      rw [progress]
      exact real_advance a d s.time (a x) htime S left right _ sort tagp
    have newf : s'.virtualTime + len x = F x := by
      have hx := (clock_sub a d (a x) (d x)).trans (hv x).2
      dsimp [F]; linarith
    let pair : ι × ℝ := (x,s'.virtualTime + len x)
    have ip := List.perm_orderedInsert (fun p q : ι × ℝ => p.2 ≤ q.2) pair s.finishes
    have ip' : (s'.finishes.map Prod.fst).Perm (x::labels) := ip.map Prod.fst
    have hp' : ((s'.finishes.map Prod.fst) ++ xs).Perm (Finset.univ : Finset ι).toList :=
      (ip'.append_right xs).trans ((List.perm_middle ..).symm.trans perm)
    let R (p q : ι × ℝ) := p.2 ≤ q.2
    letI : Std.Total R := ⟨fun p q => le_total p.2 q.2⟩
    letI : IsTrans _ R := ⟨fun _ _ _ => le_trans⟩
    apply ih ord.of_cons s' (List.pairwise_cons.mp ord).1 (List.Pairwise.orderedInsert (r := R) pair _ order)
      hp' advance_eq
    intro p hp
    rcases List.mem_cons.mp (ip.mem_iff.mp hp) with rfl | hp
    · exact ⟨le_rfl,newf⟩
    · exact ⟨(past p hp).1.trans htime,(past p hp).2⟩

private theorem tags_match (m : ℕ) [NeZero m] (len : ι → ℕ) (h : ι → unitInterval) (d : ι → ℝ)
    (hv : Valid (fun x => (len x : ℝ)) (fun x => arrival (lapStart m len (fun y => canonical m (h y))) (h x)) d) :
    let a := fun x => arrival (lapStart m len (fun y => canonical m (h y))) (h x)
    let tags := finishTags m len h
    (tags.map Prod.fst).Perm (Finset.univ : Finset ι).toList ∧
      ∀ p ∈ tags, p.2 = wallClock a d (d p.1) := by
  intro a tags
  let xs := (Finset.univ : Finset ι).toList.mergeSort (fun i j => decide (a i ≤ a j))
  have ho : xs.Pairwise (fun i j => a i ≤ a j) := by
    simpa [xs] using (List.pairwise_mergeSort (le := fun i j : ι => decide (a i ≤ a j))
      (fun i j k => by simpa using (fun (h1 : a i ≤ a j) (h2 : a j ≤ a k) => h1.trans h2))
      (fun i j => by simpa using le_total (a i) (a j)) (Finset.univ : Finset ι).toList)
  apply fold_service len a d hv xs ho (⟨0,0,[]⟩ : Clock ι)
  · exact fun i _ => add_nonneg (Nat.cast_nonneg _) (Int.fract_nonneg _)
  · simp
  · exact List.mergeSort_perm .. 
  · simp [wallClock,received]
  · simp

end CatalanHashing.Dynamic.PSService


open MeasureTheory Matrix
open scoped Classical ENNReal
namespace CatalanHashing.Dynamic.ProcessorSharingLine
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem up_pos (k : ℕ) : 0 < up k := by
  unfold up; split_ifs with h
  · norm_num
  · have hk : (0:ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero h
    positivity

private theorem chosen {s : Finset ι} {v : ι → ℝ} {j : ι} (h : chooseEvent s v = some j) :
    j ∈ s ∧ ∀ i ∈ s, v j ≤ v i := by
  exact ⟨Finset.mem_toList.mp (List.mem_of_find?_eq_some h),by simpa using List.find?_some h⟩

private theorem exists_chosen {s : Finset ι} {v : ι → ℝ} (hs : s.Nonempty) :
    ∃ j, chooseEvent s v = some j := by
  obtain ⟨j,hj,hmin⟩ := s.exists_min_image v hs
  cases h : chooseEvent s v with
  | some i => exact ⟨i,rfl⟩
  | none => exact False.elim ((List.find?_eq_none.mp h j (Finset.mem_toList.mpr hj)) (by simpa using hmin))

private def admissible (size : ι → ℝ) : List ι → Finset ι → Finset ι → (ι → ℝ) → Prop
  | [],s,p,_ => s = ∅ ∧ p = ∅
  | j::js,s,p,v => j ∈ s ∪ p ∧ (∀ i ∈ s ∪ p, v j ≤ v i) ∧
    admissible size js (toggle s j) (p.erase j) (transition size s j v)

private theorem toggle_disjoint {s p : Finset ι} (hd : Disjoint s p) (j : ι) :
    Disjoint (toggle s j) (p.erase j) := by
  rw [Finset.disjoint_left] at hd ⊢
  intro i hi hp
  obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hp
  by_cases hj : j ∈ s
  · exact hd (Finset.mem_of_mem_erase (by simpa [toggle,hj] using hi)) hm
  · have his : i ∈ s := by simpa [toggle,hj,hne] using hi
    exact hd his hm

private theorem trace_ok (size : ι → ℝ) (n : ℕ) (s p : Finset ι) (v : ι → ℝ)
    (hd : Disjoint s p) (hn : s.card + 2*p.card ≤ n) :
    admissible size (trace size n s p v) s p v := by
  induction n generalizing s p v with
  | zero =>
    have es : s = ∅ := Finset.card_eq_zero.mp (by omega)
    have ep : p = ∅ := Finset.card_eq_zero.mp (by omega)
    exact ⟨es,ep⟩
  | succ n ih =>
    rw [trace]
    split
    next he =>
      have hem : ¬ (s∪p).Nonempty := by
        intro h
        obtain ⟨i,hi⟩ := exists_chosen (v := v) h
        simp [hi] at he
      simpa [admissible] using Finset.not_nonempty_iff_eq_empty.mp hem
    next j he =>
      obtain ⟨hmem,hmin⟩ := chosen he
      refine ⟨hmem,hmin,ih _ _ _ (toggle_disjoint hd _) ?_⟩
      by_cases h : j ∈ s
      · have hnot := Finset.disjoint_left.mp hd h
        simp only [toggle,if_pos h,Finset.erase_eq_of_notMem hnot,Finset.card_erase_of_mem h]
        have := Finset.card_pos.mpr (show s.Nonempty from ⟨j,h⟩)
        omega
      · have hp := (Finset.mem_union.mp hmem).resolve_left h
        simp [toggle,h,Finset.card_erase_of_mem hp,Finset.card_insert_of_notMem h]
        have hnz := Finset.card_pos.mpr (show p.Nonempty from ⟨j,hp⟩)
        omega

private def futureR (s p : Finset ι) : Finset ι := (s ∪ p)ᶜ

private inductive Walk (size : ι → ℝ) : Finset ι → Finset ι → (ι → ℝ) → List ι →
    Finset ι → Finset ι → (ι → ℝ) → Prop
  | nil (s p v) : Walk size s p v [] s p v
  | cons {s p v j js s' p' v'} (mem : j ∈ s ∪ p)
      (least : ∀ i ∈ s ∪ p, v j ≤ v i)
      (rest : Walk size (toggle s j) (p.erase j) (transition size s j v) js s' p' v') :
      Walk size s p v (j::js) s' p' v'

private def Bounds (size : ι → ℝ) (s p : Finset ι) (v : ι → ℝ) (t : ℝ) :=
  (∀ i ∈ s ∪ p, t ≤ v i) ∧ (∀ i ∈ futureR s p, v i ≤ t) ∧
  ∀ i ∈ s, v i ≤ t + (s.card:ℝ) * size i

private theorem forward_bounds {size : ι → ℝ} (hpos : ∀ i, 0 < size i) {s p : Finset ι}
    {v : ι → ℝ} {t : ℝ} {j : ι} (hd : Disjoint s p) (ht : Bounds size s p v t)
    (mem : j ∈ s ∪ p) (least : ∀ i ∈ s ∪ p, v j ≤ v i) :
    Bounds size (toggle s j) (p.erase j) (transition size s j v) (v j) := by
  have htime := ht.1 j mem
  have upper {i : ι} (hi : i ∈ s) : v i - v j ≤ (s.card:ℝ)*size i := by
    linarith [ht.2.2 i hi]
  by_cases hj : j ∈ s
  · have hnot := Finset.disjoint_left.mp hd hj
    let S := s.erase j
    have hc : s.card = S.card+1 := (Finset.card_erase_add_one hj).symm
    have coeff : 0 < (up S.card)⁻¹ := inv_pos.mpr (up_pos _)
    rw [toggle,if_pos hj,Finset.erase_eq_of_notMem hnot,transition,if_pos hj]
    change Bounds size S p (event S j (up S.card)⁻¹ 0 v) (v j)
    constructor
    · intro i hi
      have he : i ≠ j := by
        rcases Finset.mem_union.mp hi with h | h
        · exact (Finset.mem_erase.mp h).1
        · exact fun e => hnot (e ▸ h)
      by_cases h : i ∈ S
      · have hv := least i (Finset.mem_union_left _ (Finset.mem_of_mem_erase h))
        simp only [event,if_neg he,if_pos h]; linarith [mul_nonneg coeff.le (sub_nonneg.mpr hv)]
      · have hp := (Finset.mem_union.mp hi).resolve_left h
        simpa [event,he,h] using least i (Finset.mem_union_right _ hp)
    constructor
    · intro i hi
      by_cases he : i = j
      · subst i; simp [event]
      · have h' : i ∉ S ∧ i ∉ p := by simpa [futureR] using hi
        have old : i ∈ futureR s p := by simp [futureR]; exact ⟨fun h => h'.1 (Finset.mem_erase.mpr ⟨he,h⟩),h'.2⟩
        simpa [event,he,h'.1] using (ht.2.1 i old).trans htime
    · intro i hi
      have hi' := Finset.mem_erase.mp hi
      have hn : S.card ≠ 0 := Finset.card_ne_zero.mpr ⟨_,hi⟩
      have hv := mul_le_mul_of_nonneg_left (upper hi'.2) coeff.le
      have cancel : (up S.card)⁻¹ * s.card = (S.card:ℝ) := by
        rw [hc,up,if_neg hn]; push_cast; field_simp
      simp only [event,if_neg hi'.1,if_pos hi]
      rw [←mul_assoc,cancel] at hv
      linarith
  · have hjp := (Finset.mem_union.mp mem).resolve_left hj
    have hc := Finset.card_insert_of_notMem hj
    have coeff := up_pos s.card
    rw [toggle,if_neg hj,transition,if_neg hj]
    constructor
    · intro i hi
      by_cases he : i = j
      · subst i; simp [event]; exact mul_nonneg (by positivity) (hpos _).le
      · by_cases his : i ∈ s
        · have hv := least i (Finset.mem_union_left _ his)
          simp only [event,if_neg he,if_pos his]
          linarith [mul_nonneg coeff.le (sub_nonneg.mpr hv)]
        · have hp : i ∈ p := by simpa [he,his] using hi
          simpa [event,he,his] using least i (Finset.mem_union_right _ hp)
    constructor
    · intro i hi
      have h' : i ≠ j ∧ i ∉ s ∧ i ∉ p := by simp [futureR] at hi; tauto
      have old : i ∈ futureR s p := by simp [futureR,h'.2.1,h'.2.2]
      simpa [event,h'.1,h'.2.1] using (ht.2.1 i old).trans htime
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | his
      · simp [event,hc]
      · have he : i ≠ j := fun e => hj (e ▸ his)
        have hn : s.card ≠ 0 := Finset.card_ne_zero.mpr ⟨_,his⟩
        have hv := mul_le_mul_of_nonneg_left (upper his) coeff.le
        have cancel : up s.card * s.card = (s.card:ℝ)+1 := by rw [up,if_neg hn]; field_simp
        rw [←mul_assoc,cancel] at hv
        simp only [event,if_neg he,if_pos his,hc,Nat.cast_add,Nat.cast_one]
        linarith

private theorem walk_of_admissible {size : ι → ℝ} {s p v js} (h : admissible size js s p v) :
    Walk size s p v js ∅ ∅ (runPath size js s v) := by
  induction js generalizing s p v with
  | nil => obtain ⟨rfl,rfl⟩ := h; exact .nil ..
  | cons j js ih => exact .cons h.1 h.2.1 (ih h.2.2)

private theorem full_walk (size v : ι → ℝ) :
    Walk size ∅ Finset.univ v (lineOrder size v) ∅ ∅ (lineDepartures size v) :=
  walk_of_admissible (trace_ok size _ _ _ _ (by simp) (by simp))
open CatalanHashing.Dynamic.PSService
open Set
open scoped Interval

private theorem Walk.fixed {size : ι → ℝ} {s p v js se pe ve} (h : Walk size s p v js se pe ve)
    (i : ι) (hs : i ∉ s) (hp : i ∉ p) : ve i = v i := by
  induction h with
  | nil => rfl
  | @cons s p v j js se pe ve mem least rest ih =>
    have he : i ≠ j := fun eq => by subst i; rcases Finset.mem_union.mp mem with hj|hj; exact hs hj; exact hp hj
    have hh : i ∉ toggle s j := by by_cases h : j ∈ s <;> simp [toggle,h,he,hs]
    rw [ih hh (fun hi => hp (Finset.mem_of_mem_erase hi))]
    unfold transition; split_ifs <;> simp [event,he,hs]

private theorem Walk.future_lower {size : ι → ℝ} (hpos : ∀ i, 0 < size i)
    {s p v js se pe ve} (h : Walk size s p v js se pe ve)
    (hd : Disjoint s p) {t : ℝ} (ht : Bounds size s p v t) (i : ι) (hi : i ∈ s ∪ p) : t ≤ ve i := by
  induction h generalizing t with
  | nil => exact ht.1 i hi
  | @cons s p v j js se pe ve mem least rest ih =>
    have hb := forward_bounds hpos hd ht mem least
    by_cases still : i ∈ toggle s j ∪ p.erase j
    · exact (ht.1 _ mem).trans (ih (toggle_disjoint hd _) hb still)
    · have he : i = j := by
        by_contra hn
        by_cases hj : j ∈ s <;> simp [toggle,hj,hn] at still
        all_goals simp_all
      subst i
      have hj : j ∈ s := by by_contra hn; simp [toggle,hn] at still
      rw [rest.fixed j (by simp [toggle,hj]) (Finset.notMem_erase _ _)]
      simpa [transition,hj,event] using ht.1 _ mem

private theorem residual_scale {s : Finset ι} {j i : ι} (size : ι → ℝ) (v : ι → ℝ)
    (hi : i ∈ s) (he : i ≠ j) :
    (transition size s j v i - v j) / (toggle s j).card = (v i-v j)/s.card := by
  by_cases hj : j ∈ s
  · let S := s.erase j
    have hi' : i ∈ S := Finset.mem_erase.mpr ⟨he,hi⟩
    have hn : S.card ≠ 0 := Finset.card_ne_zero.mpr ⟨_,hi'⟩
    have hc : s.card = S.card+1 := (Finset.card_erase_add_one hj).symm
    simp only [transition,if_pos hj,toggle,event,if_neg he,if_pos (show i ∈ s.erase j from hi'),add_sub_cancel_left]
    change (up S.card)⁻¹ * _ / _ = _
    rw [up,if_neg hn,hc]
    push_cast
    have hn' : (S.card:ℝ) ≠ 0 := by exact_mod_cast hn
    change (((S.card : ℝ) + 1) / (S.card : ℝ))⁻¹ * (v i - v j) / ↑S.card = (v i-v j)/(↑S.card+1)
    field_simp
  · have hn := Finset.card_ne_zero.mpr (show s.Nonempty from ⟨i,hi⟩)
    simp only [transition,toggle,if_neg hj,event,if_neg he,if_pos hi,add_sub_cancel_left,
      Finset.card_insert_of_notMem hj,Nat.cast_add,Nat.cast_one,up,if_neg hn]
    field_simp

private structure Progress (size a d : ι → ℝ) (s p : Finset ι) (v : ι → ℝ) (t : ℝ) : Prop where
  future : ∀ i ∈ p, v i = a i
  arrived : ∀ i ∈ s, a i ≤ t
  service : ∀ i ∈ s, received a d (a i) t + (v i-t)/s.card = size i
  past : ∀ i ∈ futureR s p, a i ≤ d i ∧ received a d (a i) (d i) = size i

private theorem walk_service {size a d : ι → ℝ} (hpos : ∀ i, 0 < size i)
    {s p v js se pe} (walk : Walk size s p v js se pe d) (hd : Disjoint s p)
    {t : ℝ} (ht : Bounds size s p v t) (hp : Progress size a d s p v t) (hse : se = ∅) (hpe : pe = ∅) : Valid size a d := by
  induction walk generalizing t with
  | nil =>
    subst_vars
    intro i
    obtain ⟨hlo,he⟩ := hp.past i (by simp [futureR])
    refine ⟨lt_of_le_of_ne hlo (fun eq => ?_),he⟩
    rw [eq] at he
    simp [received] at he
    linarith [hpos i]
  | @cons s p v j js se pe ve mem least rest ih =>
    have htime := ht.1 _ mem
    let u := v j
    let S := toggle s j
    let P := p.erase j
    let w := transition size s j v
    have hb := forward_bounds hpos hd ht mem least
    have same (q : ℝ) (hq : q ∈ Ioo t u) : active a ve q = s := by
      ext i
      by_cases hi : i ∈ s
      · have hlower : u ≤ ve i := by
          by_cases h1 : i ∈ S ∪ P
          · exact rest.future_lower hpos (toggle_disjoint hd j) hb i h1
          · have he : i = j := by by_contra hh; by_cases hj : j ∈ s <;> simp [S,P,toggle,hj,hh,hi] at h1
            subst i
            rw [rest.fixed j (by simp [toggle,hi]) (Finset.notMem_erase _ _)]
            simp [u,transition,hi,event]
        simp [active,hi,(hp.arrived i hi).trans hq.1.le,hq.2.trans_le hlower]
      · by_cases hpend : i ∈ p
        · have ha := (hp.future i hpend) ▸ least i (Finset.mem_union_right _ hpend)
          have hn : ¬ a i ≤ q := not_le.mpr (hq.2.trans_le ha)
          simp [active,hi,hn]
        · have old := (Walk.cons mem least rest).fixed i hi hpend
          have hb' := ht.2.1 i (by simp [futureR,hi,hpend])
          simp [active,hi,old,not_lt.mpr (hb'.trans hq.1.le)]
    have slice : received a ve t u = (u-t)/s.card := by
      unfold received
      rw [intervalIntegral.integral_congr_Ioo_of_le (g := fun _ => ((s.card:ℝ)⁻¹)) htime (fun q hq => by simp [rate,same q hq]),intervalIntegral.integral_const]
      simp [div_eq_mul_inv,u]
    have upto (i : ι) (hi : i ∈ s) :
        received a ve (a i) u + (v i-u)/s.card = size i := by
      have rateadd := recv_add a ve (a i) t u
      rw [slice] at rateadd
      have hsum := hp.service i hi
      linarith [show (u-t)/(s.card:ℝ)+(v i-u)/s.card=(v i-t)/s.card by ring]
    apply ih (toggle_disjoint hd j) hb ?_ hse hpe
    constructor
    · intro i hp'
      obtain ⟨he,hpend⟩ := Finset.mem_erase.mp hp'
      have hnot := Finset.disjoint_right.mp hd hpend
      have old := hp.future i hpend
      unfold transition; split_ifs <;> simp [event,he,hnot,old]
    · intro i hi
      by_cases he : i = j
      · subst i
        have hn : j ∉ s := by intro hj; simp [toggle,hj] at hi
        exact (hp.future _ ((Finset.mem_union.mp mem).resolve_left hn)).ge
      · have old : i ∈ s := by by_cases hj : j ∈ s <;> simpa [toggle,hj,he] using hi
        exact (hp.arrived i old).trans htime
    · intro i hi
      by_cases he : i = j
      · subst i
        have hn : j ∉ s := by intro hj; simp [toggle,hj] at hi
        have ea := hp.future _ ((Finset.mem_union.mp mem).resolve_left hn)
        simp [transition,hn,toggle,event,Finset.card_insert_of_notMem hn,← ea,received]
        field_simp
      · have old : i ∈ s := by by_cases hj : j ∈ s <;> simpa [toggle,hj,he] using hi
        rw [residual_scale size v old he]
        exact upto i old
    · intro i hi
      by_cases old : i ∈ futureR s p
      · exact hp.past i old
      · have gone : i ∈ s ∧ i = j := by
          by_cases hj : j ∈ s <;> by_cases he : i = j <;> simp_all [futureR,toggle]
        obtain ⟨hj,rfl⟩ := gone
        have ed := rest.fixed i (by simp [toggle,hj]) (Finset.notMem_erase _ _)
        have ee : ve i = v i := by simpa [transition,hj,event] using ed
        rw [ee]
        exact ⟨(hp.arrived i hj).trans htime,by simpa [u] using upto i hj⟩


private theorem line_valid (size a : ι → ℝ) (hs : ∀ i, 0 < size i) :
    Valid size a (lineDepartures size a) := by
  let t := (-∑ i, |a i| : ℝ)
  have ht : Bounds size ∅ Finset.univ a t := by
    refine ⟨fun i _ => ?_,by simp [futureR],by simp⟩
    have hb := Finset.single_le_sum (f := fun j => |a j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    dsimp [t]; linarith [neg_abs_le (a i)]
  apply walk_service hs (full_walk size a) (by simp) ht _ rfl rfl
  constructor <;> simp [futureR]

end CatalanHashing.Dynamic.ProcessorSharingLine

open CatalanHashing.Dynamic
theorem solution (m : ℕ) [NeZero m] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (len : ι → ℕ) (hlen : ∀ i, 0 < len i) (h : ι → unitInterval) :
    let cut := FairSojourn.lapStart m len (fun i => canonical m (h i))
    let a := fun i => FairSojourn.arrival cut (h i)
    let d := ProcessorSharingLine.lineDepartures (fun i => (len i : ℝ)) a
    let tags := FairSojourn.finishTags m len h
    PSService.Valid (fun i => (len i : ℝ)) a d ∧
      (tags.map Prod.fst).Perm (Finset.univ : Finset ι).toList ∧
      ∀ p ∈ tags, p.2 = PSService.wallClock a d (d p.1) := by
  intro cut a d tags
  have hv : PSService.Valid (fun i => (len i : ℝ)) a d :=
    ProcessorSharingLine.line_valid _ _ (fun i => by exact_mod_cast hlen i)
  exact ⟨hv, PSService.tags_match m len h d hv⟩
