-- Prove2me | solution 1 for CatalanHashing.Dynamic.theorem_7_5
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-03T17:18:36.295355+00:00
-- url     : https://prove2.me/submissions/12a346cb-c74a-4d7f-be32-3eb1b4903b85

import Theorems.hex_fd.hex_b3.Thm_CatalanHashing_Dynamic_fsch_rounded_deadline
import Theorems.hex_07.hex_29.Thm_CatalanHashing_Dynamic_fsch_ps_stretch
import Theorems.hex_d1.hex_9b.Thm_CatalanHashing_Dynamic_lemma_3_2
import Theorems.hex_6e.hex_70.Thm_CatalanHashing_Dynamic_lemma_3_3

open MeasureTheory CatalanHashing.Dynamic
open scoped ENNReal Classical
universe u

private theorem room_of_load {ι : Type*} [Fintype ι] {ε : ℝ} (hε : 0 < ε) (m : ℕ)
    [NeZero m] (len : ι → ℕ) (hl : (∑ z, (len z : ℝ)) ≤ (1 - ε) * m) : (∑ z, len z) < m := by
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have h : (∑ z, (len z : ℝ)) < m := by nlinarith [mul_pos hε hm]
  exact_mod_cast h

private theorem distance_lt {m : ℕ} (a b : Fin m) : cdist a b < m :=
  Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)

private theorem distance_shift {m : ℕ} (a : Fin m) (j : ℕ) (hj : j < m) :
    cdist a (shift a j) = j := by
  change (((a.val + j) % m) + m - a.val) % m = j
  by_cases h : a.val + j < m
  · rw [Nat.mod_eq_of_lt h]
    have hsum : a.val + j + m - a.val = j + m := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  · have hmod : (a.val + j) % m = a.val + j - m := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by have := a.isLt; omega)]
    rw [hmod]
    have hsum : a.val + j - m + m - a.val = j := by omega
    rw [hsum, Nat.mod_eq_of_lt hj]

private theorem shift_distance {m : ℕ} (a b : Fin m) : shift a (cdist a b) = b := by
  apply Fin.ext
  change (a.val + ((b.val + m - a.val) % m)) % m = b.val
  have ha := a.isLt
  have hb := b.isLt
  by_cases h : a.val ≤ b.val
  · have hmod : (b.val + m - a.val) % m = b.val - a.val := by
      rw [Nat.mod_eq_sub_mod (by omega)]
      have hsub : b.val + m - a.val - m = b.val - a.val := by omega
      rw [hsub, Nat.mod_eq_of_lt (by omega)]
    rw [hmod, show a.val + (b.val - a.val) = b.val by omega, Nat.mod_eq_of_lt hb]
  · rw [Nat.mod_eq_of_lt (by omega : b.val + m - a.val < m)]
    rw [show a.val + (b.val + m - a.val) = b.val + m by omega]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt hb]

private theorem mem_scan {m : ℕ} (t d : Fin m) : d ∈ scanFrom t := by
  exact List.mem_map.mpr ⟨cdist t d, List.mem_range.mpr (distance_lt _ _), shift_distance _ _⟩

private theorem sorted_scan {m : ℕ} (t : Fin m) :
    (scanFrom t).Pairwise (fun a b => cdist t a < cdist t b) := by
  rw [scanFrom, List.pairwise_map]
  apply List.Pairwise.imp_of_mem (S := fun i j => cdist t (shift t i) < cdist t (shift t j))
      _ List.pairwise_lt_range
  intro i j hi hj hij
  rwa [distance_shift _ _ (List.mem_range.mp hi), distance_shift _ _ (List.mem_range.mp hj)]

private noncomputable def freeScan {m : ℕ} {ι : Type u}
    (occ : Occupancy m ι) (t : Fin m) : List (Fin m) :=
  (scanFrom t).filter (fun d => decide (occ d = none))

private theorem mem_freeScan {m : ℕ} {ι : Type u} (occ : Occupancy m ι) (t d : Fin m) :
    d ∈ freeScan occ t ↔ occ d = none := by
  simp [freeScan, mem_scan]

private theorem sorted_freeScan {m : ℕ} {ι : Type u} (occ : Occupancy m ι) (t : Fin m) :
    (freeScan occ t).Pairwise (fun a b => cdist t a < cdist t b) :=
  (sorted_scan t).filter _

private theorem mem_take_of_distance_le {m : ℕ} {ι : Type u} {occ : Occupancy m ι}
    {t d e : Fin m} {n : ℕ} (he : e ∈ (freeScan occ t).take n)
    (hd : occ d = none) (hle : cdist t d ≤ cdist t e) :
    d ∈ (freeScan occ t).take n := by
  let cells := freeScan occ t
  by_contra h
  have hmem : d ∈ cells.take n ++ cells.drop n := by
    rw [List.take_append_drop]
    exact (mem_freeScan ..).mpr hd
  have hdrop : d ∈ cells.drop n := (List.mem_append.mp hmem).resolve_left h
  have hs : (cells.take n ++ cells.drop n).Pairwise (fun a b => cdist t a < cdist t b) := by
    rw [List.take_append_drop]
    exact sorted_freeScan occ t
  exact (not_lt_of_ge hle) ((List.pairwise_append.mp hs).2.2 e he d hdrop)


private theorem home_prefix {m : ℕ} {ι : Type u} (len : ι → ℕ) (c : ι → Fin m)
    (order : List ι) (hnd : order.Nodup) :
    (∀ d x j, bottomUp len c order d = some (x,j) → x ∈ order) ∧
    ∀ x a e, bottomUp len c order a = some (x,0) → bottomUp len c order e = some (x,len x - 1) →
      cdist (c x) a ≤ cdist (c x) e ∧
      ∀ k ≤ cdist (c x) e, bottomUp len c order (shift (c x) k) ≠ none := by
  induction order using List.reverseRecOn with
  | nil => simp [bottomUp]
  | append_singleton order y ih =>
    have nd := List.nodup_append.mp hnd
    obtain ⟨oldMem, oldPrefix⟩ := ih nd.1
    let old := bottomUp len c order
    let cells := (freeScan old (c y)).take (len y)
    let new := placeItem len c old y
    have cell (d : Fin m) : new d = if d ∈ cells then some (y,cells.idxOf d) else old d := rfl
    have fresh : y ∉ order := fun hy => nd.2.2 _ hy _ (List.mem_singleton_self _) rfl
    have prev (d : Fin m) (hd : old d ≠ none) : new d ≠ none := by
      rw [cell]; split_ifs <;> simp_all
    have inserted (d : Fin m) (j : ℕ) (h : new d = some (y,j)) :
        d ∈ cells ∧ cells.idxOf d = j := by
      rw [cell] at h
      split_ifs at h with hd
      · exact ⟨hd, (Prod.mk.inj (Option.some.inj h)).2⟩
      · exact (fresh (oldMem d y j h)).elim
    have other (d : Fin m) (x : ι) (j : ℕ) (hxy : x ≠ y) (h : new d = some (x,j)) :
        old d = some (x,j) := by
      rw [cell] at h
      split_ifs at h with hd
      · exact (hxy (Prod.mk.inj (Option.some.inj h)).1.symm).elim
      · exact h
    have same : bottomUp len c (order ++ [y]) = new := by simp [new,old,bottomUp]
    rw [same]
    constructor
    · intro d x j hx
      by_cases hxy : x = y
      · simp [hxy]
      · exact List.mem_append_left _ (oldMem d x j (other d x j hxy hx))
    · intro x a e ha he
      by_cases hxy : x = y
      · subst x
        obtain ⟨ha, hi⟩ := inserted a 0 ha
        obtain ⟨he, hj⟩ := inserted e _ he
        have hs : cells.Pairwise (fun d b => cdist (c y) d < cdist (c y) b) :=
          (sorted_freeScan old (c y)).take
        constructor
        · by_cases hae : a = e
          · simp [hae]
          · have ia := List.idxOf_lt_length_of_mem ha
            have ie := List.idxOf_lt_length_of_mem he
            have hlt : cells.idxOf a < cells.idxOf e := by
              by_contra! hn
              have eq : cells.idxOf a = cells.idxOf e := by omega
              exact hae ((List.getElem_idxOf ia).symm.trans (by simpa only [eq] using List.getElem_idxOf ie))
            have hp := List.pairwise_iff_getElem.mp hs _ _ ia ie hlt
            simpa only [List.getElem_idxOf] using hp.le
        · intro k hk
          let d := shift (c y) k
          change new d ≠ none
          by_cases hd : old d = none
          · have hdist : cdist (c y) d = k := distance_shift _ _ (lt_of_le_of_lt hk (distance_lt _ _))
            have hmem : d ∈ cells := mem_take_of_distance_le he hd (hdist ▸ hk)
            simp [cell d, hmem]
          · exact prev d hd
      · obtain ⟨h1,h2⟩ := oldPrefix x a e (other a x _ hxy ha) (other e x _ hxy he)
        exact ⟨h1,fun k hk => prev _ (h2 k hk)⟩

private theorem measurable_canonical (m : ℕ) [NeZero m] : Measurable (canonical m) := by
  apply measurable_to_countable'
  intro j
  have hf : Measurable fun u : unitInterval => min ⌊(m : ℝ) * (u : ℝ)⌋₊ (m-1) := by fun_prop
  convert hf (measurableSet_singleton j.val) using 1
  ext u
  exact Fin.ext_iff

private theorem canonical_uniform (m : ℕ) [NeZero m] :
    MeasurePreserving (canonical m) volume (PMF.uniformOfFintype (Fin m)).toMeasure := by
  refine ⟨measurable_canonical m, Measure.ext_of_singleton fun j => ?_⟩
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hj : ((j.val : ℝ) + 1) ≤ m := by exact_mod_cast j.isLt
  let a : unitInterval := ⟨j.val / (m : ℝ), by constructor <;> first | positivity | apply (div_le_one hm).2; linarith⟩
  let b : unitInterval := ⟨(j.val + 1 : ℝ) / m, by constructor <;> first | positivity | exact (div_le_one hm).2 hj⟩
  have hn : ∀ᵐ u : unitInterval ∂volume, u ≠ 1 := by
    simp [ae_iff]
  have same : (canonical m ⁻¹' {j}) =ᵐ[volume] Set.Ico a b := by
    filter_upwards [hn] with u hu
    have hlt : (u : ℝ) < 1 := lt_of_le_of_ne u.property.2 (fun he => hu (Subtype.ext he))
    have hnon : 0 ≤ (m : ℝ) * (u : ℝ) := mul_nonneg hm.le u.property.1
    have hf : ⌊(m : ℝ) * (u : ℝ)⌋₊ < m :=
      (Nat.floor_lt hnon).2 (by nlinarith [mul_lt_mul_of_pos_left hlt hm])
    apply propext
    change canonical m u = j ↔ (j.val : ℝ) / m ≤ u.val ∧ u.val < (j.val + 1 : ℝ) / m
    rw [Fin.ext_iff]
    change min ⌊(m : ℝ) * (u : ℝ)⌋₊ (m-1) = j.val ↔ _
    rw [min_eq_left (by omega), Nat.floor_eq_iff hnon, div_le_iff₀ hm, lt_div_iff₀ hm, mul_comm (u : ℝ) (m : ℝ)]
  rw [Measure.map_apply (measurable_canonical m) (measurableSet_singleton _), measure_congr same,
    unitInterval.volume_Ico, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformOfFintype_apply, Fintype.card_fin]
  change ENNReal.ofReal (((j.val : ℝ) + 1) / m - j.val / m) = _
  rw [← sub_div, add_sub_cancel_left, one_div, ENNReal.ofReal_inv_of_pos hm]
  simp

section Schedule
open FairSojourn
variable {Ω ι β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
private abbrev MR (Ω : Type*) [MeasurableSpace Ω] := {f : Ω → ℝ // Measurable f}
private def evalTags (xs : List (ι × MR Ω)) (w : Ω) : List (ι × ℝ) :=
  xs.map fun p => (p.1, p.2.val w)

private theorem mif {p : Ω → Prop} [DecidablePred p] {f g : Ω → β}
    (hf : Measurable f) (hs : MeasurableSet {w | p w}) (hg : Measurable g) :
    Measurable fun w => if p w then f w else g w := hf.ite hs hg

private theorem advance_m (fs : List (MR Ω)) (v d : MR Ω) :
    Measurable fun w => advance (v.val w) (d.val w) (fs.map fun f => f.val w) := by
  classical
  induction fs generalizing v d with
  | nil => exact v.property
  | cons f fs ih =>
    let k : ℝ := fs.length + 1
    let t : MR Ω := ⟨fun w => k * (f.val w - v.val w), measurable_const.mul (f.2.sub v.2)⟩
    have h := (mif (v.2.add (d.2.div_const k)) (measurableSet_le d.2 t.2)
      (ih f ⟨fun w => d.val w - t.val w, d.2.sub t.2⟩))
    simpa [advance, k, t] using mif (ih v d) (measurableSet_le f.2 v.2) h

private theorem insert_m (x : ι) (f : MR Ω) (xs : List (ι × MR Ω))
    (G : Ω → List (ι × ℝ) → β)
    (hg : ∀ ys : List (ι × MR Ω), Measurable fun w => G w (evalTags ys w)) :
    Measurable fun w => G w ((evalTags xs w).orderedInsert
      (fun a b : ι × ℝ => a.2 ≤ b.2) (x, f.val w)) := by
  classical
  induction xs generalizing G with
  | nil => exact hg [(x,f)]
  | cons p ps ih =>
    have htail := ih (fun w l => G w ((p.1,p.2.val w)::l))
      (fun ys => hg (p::ys))
    have both := mif (hg ((x,f)::p::ps)) (measurableSet_le f.2 p.2.property) htail
    convert both using 1
    funext w
    simp only [evalTags, List.map_cons, List.orderedInsert]
    split_ifs <;> rfl

private theorem fold_m (len : ι → ℕ) (arr : ι → MR Ω) (order : List ι)
    (time v : MR Ω) (tags : List (ι × MR Ω)) (G : Ω → List ι → β)
    (hg : ∀ l, Measurable fun w => G w l) :
    Measurable fun w => G w ((order.foldl (admitJob len (fun x => (arr x).val w))
      (⟨time.val w, v.val w, evalTags tags w⟩ : Clock ι)).finishes.map Prod.fst) := by
  induction order generalizing time v tags with
  | nil => simpa [evalTags, List.map_map, Function.comp_def] using hg (tags.map Prod.fst)
  | cons x xs ih =>
    let d : MR Ω := ⟨fun w => (arr x).val w - time.val w, (arr x).2.sub time.2⟩
    let fs := tags.map Prod.snd
    let nv : MR Ω := ⟨_, advance_m fs v d⟩
    let f : MR Ω := ⟨fun w => nv.val w + len x, nv.2.add measurable_const⟩
    have step := insert_m x f tags (fun w l => G w ((xs.foldl
      (admitJob len (fun y => (arr y).val w))
      (⟨(arr x).val w,nv.val w,l⟩ : Clock ι)).finishes.map Prod.fst))
      (fun ys => ih (arr x) nv ys)
    simpa [admitJob, evalTags, fs, f, nv, d, List.map_map, Function.comp_def] using step

end Schedule

private theorem fsch_observe {ι : Type*} [Fintype ι] (m : ℕ) [NeZero m] (len : ι → ℕ)
    {β : Type*} [MeasurableSpace β] (f : (ι → Fin m) → Occupancy m ι → β) :
    Measurable fun h : ι → unitInterval => f (fun z => canonical m (h z)) (FairSojourn.table m len h) := by
  let C := ι → Fin m
  let B := ι → ι → Bool
  let homes (h : ι → unitInterval) : C := fun z => canonical m (h z)
  have hc : Measurable homes := measurable_pi_lambda _ (fun z =>
    (measurable_canonical m).comp (measurable_pi_apply z))
  let arr (x : ι) (h : ι → unitInterval) :=
    FairSojourn.arrival (FairSojourn.lapStart m len (homes h)) (h x)
  have ha (x : ι) : Measurable (arr x) :=
    ((measurable_of_finite (fun c : C => (cdist (FairSojourn.lapStart m len c) (c x) : ℝ))).comp hc).add
      ((measurable_const.mul (measurable_subtype_coe.comp (measurable_pi_apply x))).fract)
  let cmp (h : ι → unitInterval) : B := fun x y => decide (arr x h ≤ arr y h)
  have hb : Measurable cmp := by
    apply measurable_pi_lambda
    intro x
    apply measurable_pi_lambda
    intro y
    have e (p : Prop) [Decidable p] : (if p then true else false) = decide p := by by_cases hp : p <;> simp [hp]
    simpa only [cmp, e] using (measurable_const (a := true)).ite
      (measurableSet_le (ha x) (ha y)) (measurable_const (a := false))
  let run (p : (ι → unitInterval) × B) :=
    let order := (Finset.univ : Finset ι).toList.mergeSort p.2
    let tags := (order.foldl (FairSojourn.admitJob len (fun y => arr y p.1))
      (⟨0,0,[]⟩ : FairSojourn.Clock ι)).finishes
    f (homes p.1) (bottomUp len (homes p.1) (tags.map Prod.fst))
  have hr : Measurable run := measurable_from_prod_countable_left fun cmp' =>
    fold_m len (fun x => ⟨arr x, ha x⟩) ((Finset.univ : Finset ι).toList.mergeSort cmp') ⟨fun _ => 0,measurable_const⟩ ⟨fun _ => 0,measurable_const⟩ []
      (fun h l => f (homes h) (bottomUp len (homes h) l))
      (fun l => (measurable_of_finite (fun c : C => f c (bottomUp len c l))).comp hc)
  exact hr.comp (measurable_id.prodMk hb)

private theorem fold_perm {ι : Type*} (len : ι → ℕ) (arr : ι → ℝ) (order : List ι)
    (s : FairSojourn.Clock ι) :
    ((order.foldl (FairSojourn.admitJob len arr) s).finishes.map Prod.fst).Perm
      (order.reverse ++ s.finishes.map Prod.fst) := by
  induction order generalizing s with
  | nil => simp
  | cons x xs ih =>
    have h := List.perm_orderedInsert (fun a b : ι × ℝ => a.2 ≤ b.2)
      (x, (FairSojourn.admitJob len arr s x).virtualTime + len x) s.finishes
    have hp := h.map Prod.fst
    simpa [List.reverse_cons, List.append_assoc] using
      (ih (FairSojourn.admitJob len arr s x)).trans (hp.append_left xs.reverse)
private theorem fsch_placement {m : ℕ} [NeZero m] {ι : Type u} [Fintype ι] (len : ι → ℕ)
    (hlen : ∀ x, 1 ≤ len x) (hroom : ∑ x, len x < m) (h : ι → unitInterval) :
    IsCatalanPlacement len (fun z => canonical m (h z)) (FairSojourn.table m len h) := by
  let order := FairSojourn.priority m len h
  have perm : order.Perm (Finset.univ : Finset ι).toList := by
    let cut := FairSojourn.lapStart m len (fun y => canonical m (h y))
    let arr := fun y => FairSojourn.arrival cut (h y)
    let jobs := (Finset.univ : Finset ι).toList.mergeSort (fun x y => decide (arr x ≤ arr y))
    have p := fold_perm len arr jobs (⟨0,0,[]⟩ : FairSojourn.Clock ι)
    exact (by simpa [order, FairSojourn.priority, jobs, cut, arr] using p : order.Perm jobs.reverse).trans
      (jobs.reverse_perm.trans (List.mergeSort_perm _ _))
  have hn := perm.nodup_iff.mpr (Finset.nodup_toList _)
  have hall (x : ι) : x ∈ order := perm.mem_iff.mpr (by simp)
  obtain ⟨hp,hnest⟩ := lemma_3_3 len hlen (fun z => canonical m (h z)) order hn hall hroom
  exact ⟨hp, hnest, (home_prefix len _ order hn).2⟩

theorem solution (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (m : ℕ) [NeZero m]
    {ι : Type*} [Fintype ι] (len : ι → ℕ) (hlen : ∀ x, 1 ≤ len x)
    (hload : (∑ x, (len x : ℝ)) ≤ (1 - ε) * m) :
    Fintype.card CellMeta ≤ 2 ^ 5 ∧
    (∀ x : ι, (∫⁻ h : ι → unitInterval,
        (FairSojourn.scanCost m len h (some x) (h x) : ℝ≥0∞)
        ∂(Measure.pi fun _ => volume)) ≤ ENNReal.ofReal (1 + (len x : ℝ) / ε)) ∧
    ((∫⁻ p : (ι → unitInterval) × unitInterval,
        (FairSojourn.scanCost m len p.1 none p.2 : ℝ≥0∞)
        ∂((Measure.pi fun _ => volume).prod volume)) ≤ ENNReal.ofReal (2 + 1 / ε)) ∧
    (∫⁻ h : ι → unitInterval,
        (Finset.univ : Finset ι).sup (fun x =>
          (FairSojourn.scanCost m len h (some x) (h x) : ℝ≥0∞) / (len x : ℝ≥0∞))
        ∂(Measure.pi fun _ => volume)) ≤
      ENNReal.ofReal (1 + (Real.log (Fintype.card ι : ℝ) + 1) / ε) := by
  let P : Measure (ι → unitInterval) := Measure.pi fun _ => volume
  have room := room_of_load hε0 m len hload
  have addMean (a b : (ι → unitInterval) → ℝ≥0∞) (s : ℝ) (hs : 0 ≤ s)
      (hab : ∀ h, a h ≤ 1 + b h) (hb : ∫⁻ h, b h ∂P ≤ ENNReal.ofReal s) :
      ∫⁻ h, a h ∂P ≤ ENNReal.ofReal (1 + s) := by
    calc
      _ ≤ ∫⁻ h, 1 + b h ∂P := lintegral_mono hab
      _ = 1 + ∫⁻ h, b h ∂P := by rw [lintegral_add_left measurable_const]; simp
      _ ≤ 1 + ENNReal.ofReal s := by gcongr
      _ = _ := by rw [ENNReal.ofReal_add zero_le_one hs, ENNReal.ofReal_one]
  have positive (x : ι) := by
    letI : Nonempty ι := ⟨x⟩
    exact addMean _ _ _ (by positivity : 0 ≤ (len x : ℝ) / ε)
      (fun h => fsch_rounded_deadline m len hlen room h x)
      ((fsch_ps_stretch ε hε0 hε1 m len hlen hload).1 x)
  refine ⟨by decide, positive, ?_, ?_⟩
  · let U := (PMF.uniformOfFintype (Fin m)).toMeasure
    let c := fun (h : ι → unitInterval) (y : ι) => canonical m (h y)
    let occ := FairSojourn.table m len
    let D (p : (ι → unitInterval) × Fin m) : ℝ≥0∞ := queryCost len (c p.1) (occ p.1) none p.2
    have hc (v : ι → Fin m) : MeasurableSet {h | c h = v} :=
      measurableSet_setOfPred.mpr (fsch_observe m len (fun homes _ => homes = v))
    have ho (o : Occupancy m ι) : MeasurableSet {h | occ h = o} :=
      measurableSet_setOfPred.mpr (fsch_observe m len (fun _ table => table = o))
    have hD : Measurable D := measurable_from_prod_countable_left (fun j =>
      fsch_observe m len (fun homes table => (queryCost len homes table none j : ℝ≥0∞)))
    have hpos (x : ι) : (∫⁻ h, (queryCost len (c h) (occ h) (some x) (c h x) : ℝ≥0∞) ∂P)
        ≤ ENNReal.ofReal ((1 + 1 / ε) * len x) := by
      refine (positive x).trans (ENNReal.ofReal_le_ofReal ?_)
      have hx : (1 : ℝ) ≤ len x := by exact_mod_cast hlen x
      rw [add_mul, one_mul, one_div, div_eq_inv_mul]
      linarith
    have neg := lemma_3_2 len hlen P c occ hc ho (fsch_placement len hlen room)
      (1 + 1/ε) (by positivity) hpos
    have eq : (1 : ℝ) + (1 + 1/ε) = 2 + 1/ε := by ring
    rw [eq] at neg
    exact (((MeasurePreserving.id P).prod (canonical_uniform m)).lintegral_comp hD).le.trans neg
  · cases isEmpty_or_nonempty ι with
    | inl hempty => simp
    | inr hne =>
      let _ := hne
      have hlog := Real.log_nonneg (show 1 ≤ (Fintype.card ι : ℝ) by exact_mod_cast Fintype.card_pos)
      refine addMean _ _ _ (by positivity) (fun h => Finset.sup_le fun x _ => ?_)
        (fsch_ps_stretch ε hε0 hε1 m len hlen hload).2
      calc
        _ ≤ (1 + FairSojourn.sojourn m len h x) / (len x : ℝ≥0∞) := by
          exact ENNReal.div_le_div_right (fsch_rounded_deadline m len hlen room h x) _
        _ = 1 / (len x : ℝ≥0∞) + _ := ENNReal.add_div
        _ ≤ 1 + (Finset.univ : Finset ι).sup (fun y => FairSojourn.sojourn m len h y / (len y : ℝ≥0∞)) := by
          apply add_le_add
          · rw [one_div]
            exact ENNReal.inv_le_one.mpr (by exact_mod_cast hlen x)
          · exact Finset.le_sup (f := fun y => FairSojourn.sojourn m len h y / (len y : ℝ≥0∞)) (Finset.mem_univ x)
