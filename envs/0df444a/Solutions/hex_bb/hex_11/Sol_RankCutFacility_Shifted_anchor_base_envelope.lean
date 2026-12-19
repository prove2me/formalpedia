-- Prove2me | solution 1 for RankCutFacility.Shifted.anchor_base_envelope
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-19T16:34:51.730264+00:00
-- url     : https://prove2.me/submissions/43a00c32-bfd2-4b23-8cf8-f0cb05c34c94

import Definitions.hex_73.hex_32.Def_RankCutFacility_Shifted_Analysis

noncomputable section
open scoped BigOperators

open Finset
open RankCutFacility.Shifted
namespace UpperHull

abbrev Pt := ℝ × ℝ
def L (v : Pt) (t : ℝ) := t*v.1-v.2

def allocation {m : ℕ} (w x : Fin m → ℝ) (v : Pt) (t : ℝ) :=
  ∃ s : Fin m → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ w i ∧ (t < x i → s i = 0)) ∧
    (∑ i, s i) = v.1 ∧ (∑ i, s i*x i) = v.2

def add {m : ℕ} (w : Fin m → ℝ) (a : ℝ) : Fin (m+1) → ℝ :=
  Fin.cons (a - ∑ i, w i) w

def clip {m : ℕ} (x : Fin m → ℝ) (c : ℝ) : Fin (m+1) → ℝ :=
  Fin.cons c (fun i => min (x i) c)

lemma preserve {m : ℕ} {w x : Fin m → ℝ} {a c t : ℝ} {v : Pt}
    (ha : (∑ i, w i) < a) (ht : t ≤ c) (h : allocation w x v t) :
    allocation (add w a) (clip x c) v t := by
  obtain ⟨s, hs, h1, h2⟩ := h
  refine ⟨Fin.cons 0 s, ?_, ?_, ?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => simp [add, sub_nonneg.mpr ha.le]
    | succ i =>
      simp only [Fin.cons_succ, add, clip]
      exact ⟨(hs i).1, (hs i).2.1, fun hlt => (hs i).2.2 (lt_min_iff.mp hlt).1⟩
  · simpa [Fin.sum_univ_succ] using h1
  · rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, zero_mul, zero_add, Fin.cons_succ, clip]
    refine Eq.trans (sum_congr rfl fun i _ => ?_) h2
    rcases le_or_gt (x i) c with h|h
    · rw [min_eq_left h]
    · rw [(hs i).2.2 (ht.trans_lt h), zero_mul, zero_mul]

lemma lower {P : Finset Pt} {v : Pt} (hv : v ∈ P) (t : ℝ) :
    L v t ≤ increasingEnvelope P t := by
  let f := fun z : Pt => L z t
  exact le_trans (le_csSup ((P.finite_toSet.image f).bddAbove) ⟨v,hv,rfl⟩) (le_max_right _ _)

lemma pos (P : Finset Pt) (t : ℝ) : 0 ≤ increasingEnvelope P t := le_max_left _ _

lemma upper {P : Finset Pt} {t z : ℝ} (hz : 0 ≤ z) (h : ∀ v ∈ P, L v t ≤ z) :
    increasingEnvelope P t ≤ z := by
  unfold increasingEnvelope
  apply max_le hz
  rcases P.eq_empty_or_nonempty with he|hne
  · simpa [he, Real.sSup_empty] using hz
  · refine csSup_le (hne.to_set.image _) ?_
    rintro _ ⟨v,hv,rfl⟩
    exact h v hv

lemma mono {P Q : Finset Pt} (h : Q ⊆ P) (t : ℝ) :
    increasingEnvelope Q t ≤ increasingEnvelope P t :=
  upper (pos P t) (fun _ hv => lower (h hv) t)

lemma sum_add {m : ℕ} (w : Fin m → ℝ) (a : ℝ) : ∑ i, add w a i = a := by
  simp [add, Fin.sum_univ_succ]

lemma early {m : ℕ} (w x : Fin m → ℝ) (a : ℝ) {c t : ℝ} (ht : t ≤ c) :
    ∑ i, add w a i * positivePart (t - clip x c i) =
      ∑ i, w i * positivePart (t - x i) := by
  rw [Fin.sum_univ_succ]
  simp only [clip, add, Fin.cons_zero, Fin.cons_succ, positivePart,
    max_eq_right (sub_nonpos.mpr ht), mul_zero, zero_add]
  refine sum_congr rfl fun i _ => ?_
  rcases le_total (x i) c with hi|hi
  · rw [min_eq_left hi]
  · rw [min_eq_right hi, max_eq_right (sub_nonpos.mpr ht),
      max_eq_right (sub_nonpos.mpr (ht.trans hi))]

lemma late {m : ℕ} (w x : Fin m → ℝ) (a : ℝ) {c t : ℝ} (ht : c ≤ t) :
    ∑ i, add w a i * positivePart (t - clip x c i) =
      t*a - ∑ i, add w a i * clip x c i := by
  have he : ∀ i, clip x c i ≤ c := by
    intro i
    cases i using Fin.cases with
    | zero => simp [clip]
    | succ i => simpa only [clip, Fin.cons_succ] using min_le_right (x i) c
  conv_rhs => lhs; rhs; rw [← sum_add w a]
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [positivePart, max_eq_left (sub_nonneg.mpr ((he i).trans ht))]
  ring

lemma crossing (Q : Finset Pt) (v : Pt) (ha : 0 < v.1) (hb : 0 ≤ v.2)
    (hq : ∀ z ∈ Q, z.1 < v.1) :
    ∃ c : ℝ, 0 ≤ c ∧ increasingEnvelope Q c = L v c ∧
      (∀ t, t < c → L v t < increasingEnvelope Q t) ∧
      (∀ t, c < t → ∀ z ∈ Q, L z t < L v t) := by
  classical
  let S := insert ((0,0) : Pt) Q
  let r := fun z : Pt => (v.2-z.2)/(v.1-z.1)
  have mem : ((0,0) : Pt) ∈ S := mem_insert_self _ _
  obtain ⟨z,hz,hm⟩ := exists_max_image S r ⟨_,mem⟩
  have hs (u : Pt) (hu : u ∈ S) : 0 < v.1-u.1 := by
    rcases mem_insert.mp hu with rfl|hu
    · simpa using ha
    · exact sub_pos.mpr (hq u hu)
  have bound (u : Pt) (hu : u ∈ S) : L u (r z) ≤ L v (r z) := by
    have e := (div_le_iff₀ (hs u hu)).mp (hm u hu)
    unfold L
    nlinarith
  have htie : L z (r z) = L v (r z) := by
    have e : r z * (v.1-z.1) = v.2-z.2 := div_mul_cancel₀ _ (hs z hz).ne'
    unfold L
    nlinarith
  have low (t : ℝ) : L z t ≤ increasingEnvelope Q t := by
    rcases mem_insert.mp hz with h|h
    · simpa [h, L] using pos Q t
    · exact lower h t
  refine ⟨r z, le_trans ?_ (hm _ mem), le_antisymm ?_ (htie.symm.trans_le (low (r z))), ?_, ?_⟩
  · simpa [r] using div_nonneg hb ha.le
  · apply upper
    · simpa [L] using bound _ mem
    · exact fun u hu => bound u (mem_insert_of_mem hu)
  · intro t ht
    apply lt_of_lt_of_le _ (low t)
    unfold L at htie ⊢
    nlinarith [mul_pos (sub_pos.mpr ht) (hs z hz)]
  · intro t ht u hu
    have h := bound u (mem_insert_of_mem hu)
    unfold L at h ⊢
    nlinarith [mul_pos (sub_pos.mpr ht) (sub_pos.mpr (hq u hu))]

def Rep (P : Finset Pt) : Prop :=
  ∃ m : ℕ, ∃ w x : Fin m → ℝ,
    (∀ i, 0 < w i ∧ 0 ≤ x i) ∧
    (∀ t : ℝ, 0 ≤ t → increasingEnvelope P t = ∑ i, w i * positivePart (t-x i)) ∧
    ((∑ i, w i) = 0 ∨ ∃ u ∈ P, (∑ i, w i) = u.1) ∧
    ∀ u ∈ P, ∀ t : ℝ, 0 < t → L u t = increasingEnvelope P t → allocation w x u t

lemma extendHull (P Q : Finset Pt) (v : Pt) (hv : v ∈ P)
    (ha : 0 < v.1) (hb : 0 ≤ v.2) (hsub : Q ⊆ P)
    (hq : ∀ z ∈ Q, z.1 < v.1)
    (hrest : ∀ z ∈ P, z ∉ Q → z.1 = v.1 ∧ v.2 ≤ z.2)
    (old : Rep Q) : Rep P := by
  obtain ⟨m,w,x,hw,he,hs,ho⟩ := old
  obtain ⟨c,hc,hcross,hbefore,hafter⟩ := crossing Q v ha hb hq
  have ha' : (∑ i, w i) < v.1 := by
    rcases hs with h|⟨u,hu,h⟩
    · rw [h]; exact ha
    · rw [h]; exact hq u hu
  have best (z : Pt) (hz : z ∈ P) (hn : z ∉ Q) (t : ℝ) : L z t ≤ L v t := by
    obtain ⟨h1,h2⟩ := hrest z hz hn
    unfold L
    rw [h1]
    linarith
  have before (t : ℝ) (ht : t ≤ c) : increasingEnvelope P t = increasingEnvelope Q t := by
    apply le_antisymm _ (mono hsub t)
    refine upper (pos Q t) fun z hz => ?_
    by_cases h : z ∈ Q
    · exact lower h t
    apply (best z hz h t).trans
    rcases ht.eq_or_lt with rfl|hlt
    · exact hcross.ge
    · exact (hbefore t hlt).le
  have after (t : ℝ) (ht : c ≤ t) : increasingEnvelope P t = L v t := by
    rcases ht.eq_or_lt with rfl|hlt
    · exact (before _ le_rfl).trans hcross
    apply le_antisymm _ (lower hv t)
    apply upper
    · have e := (pos Q c).trans_eq hcross
      unfold L at e ⊢
      nlinarith
    · intro z hz
      by_cases h : z ∈ Q
      · exact (hafter t hlt z h).le
      · exact best z hz h t
  have cost : ∑ i, add w v.1 i * clip x c i = v.2 := by
    have e := late w x v.1 (le_refl c)
    rw [early w x v.1 (le_refl c), ← he c hc, hcross, L] at e
    linarith
  have good (i : Fin (m+1)) : 0 < add w v.1 i ∧ 0 ≤ clip x c i := by
    cases i using Fin.cases with
    | zero => simpa [add, clip] using And.intro (sub_pos.mpr ha') hc
    | succ i => simpa [add, clip] using And.intro (hw i).1 (le_min (hw i).2 hc)
  refine ⟨m+1, add w v.1, clip x c, good, ?_, Or.inr ⟨v,hv,sum_add w v.1⟩, ?_⟩
  · intro t ht
    rcases le_total t c with h|h
    · rw [before t h, he t ht, early w x v.1 h]
    · rw [after t h, late w x v.1 h, cost, L]
  · intro z hz t ht hzmax
    by_cases h : z ∈ Q
    · have tc : t ≤ c := le_of_not_gt fun hlt =>
        (hafter t hlt z h).not_ge ((lower hv t).trans_eq hzmax.symm)
      rw [before t tc] at hzmax
      exact preserve ha' tc (ho z h t ht hzmax)
    · have ct : c ≤ t := le_of_not_gt fun hlt =>
        (hbefore t hlt).not_ge ((mono hsub t).trans (hzmax.ge.trans (best z hz h t)))
      obtain ⟨h1,h2⟩ := hrest z hz h
      rw [after t ct, L, L, h1] at hzmax
      have h2' : z.2 = v.2 := by linarith
      refine ⟨add w v.1, ?_, (sum_add w v.1).trans h1.symm, cost.trans h2'.symm⟩
      intro i
      refine ⟨(good i).1.le, le_rfl, fun hi => False.elim (hi.not_ge ?_)⟩
      apply le_trans _ ct
      cases i using Fin.cases with
      | zero => simp [clip]
      | succ j => simp [clip]

lemma build (P : Finset Pt) (hP : ∀ z ∈ P, 0 ≤ z.1 ∧ 0 ≤ z.2) : Rep P := by
  classical
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    by_cases hp : ∃ z ∈ P, 0 < z.1
    · obtain ⟨u,hu,hpos⟩ := hp
      obtain ⟨y,hy,hmax⟩ := exists_max_image P Prod.fst ⟨u,hu⟩
      let S := P.filter (fun z => z.1 = y.1)
      obtain ⟨v,hv,hm⟩ := exists_min_image S Prod.snd ⟨y,mem_filter.mpr ⟨hy,rfl⟩⟩
      obtain ⟨hvP,hvy⟩ := mem_filter.mp hv
      let Q := P.filter (fun z => z.1 < v.1)
      have sub : Q ⊂ P := filter_ssubset.mpr ⟨v,hvP,lt_irrefl _⟩
      have ha : 0 < v.1 := by rw [hvy]; exact hpos.trans_le (hmax u hu)
      apply extendHull P Q v hvP ha (hP v hvP).2 sub.1 (fun z hz => (mem_filter.mp hz).2)
      · intro z hz hn
        have e : z.1 = v.1 := le_antisymm ((hmax z hz).trans_eq hvy.symm)
          (le_of_not_gt fun h => hn (mem_filter.mpr ⟨hz,h⟩))
        exact ⟨e,hm z (mem_filter.mpr ⟨hz,e.trans hvy⟩)⟩
      · exact ih Q sub (fun z hz => hP z (sub.1 hz))
    · have zero (z : Pt) (hz : z ∈ P) : z.1 = 0 :=
        le_antisymm (le_of_not_gt fun h => hp ⟨z,hz,h⟩) (hP z hz).1
      have env (t : ℝ) : increasingEnvelope P t = 0 := by
        refine le_antisymm (upper le_rfl ?_) (pos P t)
        intro z hz
        simpa [L, zero z hz] using (hP z hz).2
      refine ⟨0,fun _ => 0,fun _ => 0,fun i => Fin.elim0 i,?_,Or.inl (by simp),?_⟩
      · intro t _
        simp [env]
      · intro z hz t _ e
        rw [env, L, zero z hz, mul_zero] at e
        refine ⟨fun _ => 0, fun i => Fin.elim0 i, ?_, ?_⟩
        · simp [zero z hz]
        · simp only [mul_zero, sum_const_zero]
          linarith

lemma scan {ι : Type} (f : ι → ℝ) (l : List ι) (z : ι) :
    let y := l.foldl (fun b j => if f j < f b then j else b) z
    f y ≤ f z ∧ ∀ j ∈ l, f y ≤ f j := by
  induction l generalizing z with
  | nil => simp
  | cons i l ih =>
    dsimp only [List.foldl_cons]
    let a := if f i < f z then i else z
    have h : f a ≤ f z ∧ f a ≤ f i := by
      unfold a
      split <;> constructor <;> linarith
    refine ⟨(ih a).1.trans h.1, ?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl|hj
    · exact (ih a).1.trans h.2
    · exact (ih a).2 j hj

variable {M : Type*} [MetricSpace M]

lemma bestSite (G : Geometry M) (β : ℝ) (z : M) (j : Fin G.m) :
    dist z (G.site (select G β z)) + β * G.fee (select G β z) ≤
    dist z (G.site j) + β * G.fee j := by
  exact (scan (fun i => dist z (G.site i) + β * G.fee i)
    (List.finRange G.m) ⟨0,G.m_pos⟩).2 j (by simp)

variable {n : ℕ}

lemma prefix_eq {C : Finset (Fin n)} {p : Fin n} {o : List (Fin n)}
    {π : Arrival n} (hπ : π ∈ identityOutsideFiber C p o) :
    (labelList π).take (π.symm p).val = o.take (π.symm p).val := by
  obtain ⟨ha,ho⟩ := (mem_filter.mp hπ).2
  obtain ⟨_,l,r,he,hl⟩ := List.find?_eq_some_iff_append.mp ha
  have hlen : l.length < (labelList π).length := by rw [he]; simp
  have e : (labelList π)[l.length] = p := by
    simp [he]
  have hn : l.length < n := by simpa [labelList] using hlen
  have ei : π ⟨l.length,hn⟩ = p := by simpa [labelList] using e
  have hj : (π.symm p).val = l.length := by rw [← ei, π.symm_apply_apply]
  have hf : l.filter (fun i => i ∉ C) = l := by
    apply List.filter_eq_self.mpr
    intro i hi
    simpa using hl i hi
  rw [hj, ← ho, outside, he, List.filter_append, hf]
  simp

lemma nested (G : Geometry M) (u : Fin n → M) (μ δ : ℝ)
    {C : Finset (Fin n)} {p : Fin n} {o : List (Fin n)}
    {π σ : Arrival n} (hπ : π ∈ identityOutsideFiber C p o)
    (hσ : σ ∈ identityOutsideFiber C p o) (h : rank π p ≤ rank σ p) :
    beforeCopy G u μ δ π p ⊆ beforeCopy G u μ δ σ p := by
  have he : (π.symm p).val ≤ (σ.symm p).val := Nat.le_of_succ_le_succ h
  unfold beforeCopy stream
  rw [← List.map_take, ← List.map_take, prefix_eq hπ, prefix_eq hσ]
  have ht : o.take (σ.symm p).val =
      o.take (π.symm p).val ++ (o.take (σ.symm p).val).drop (π.symm p).val := by
    simpa [List.take_take, min_eq_left he] using
      (List.take_append_drop (π.symm p).val (o.take (σ.symm p).val)).symm
  rw [ht, List.map_append, openAfter, openAfter, List.zipIdx_append, List.foldl_append]
  suffices ∀ (l : List (M × ℕ)) (A : Finset (Fin G.m)),
      A ⊆ l.foldl (fun O z => nextOpen G O (penalty n (z.2 + 1) μ δ) z.1) A from this _ _
  intro l
  induction l with
  | nil => exact fun _ => Finset.Subset.refl _
  | cons a l ih =>
    intro A
    rw [List.foldl_cons]
    refine Finset.Subset.trans ?_ (ih _)
    unfold nextOpen
    split
    · exact subset_insert _ _
    · exact Finset.Subset.refl _

lemma conn_le (G : Geometry M) (z : M) {O : Finset (Fin G.m)} {i : Fin G.m}
    (h : i ∈ O) : connection G O z ≤ dist z (G.site i) :=
  csInf_le ((O.finite_toSet.image (fun j => dist z (G.site j))).bddBelow) ⟨_,h,rfl⟩

lemma conn_mono (G : Geometry M) (z : M) {O T : Finset (Fin G.m)} (h : O ⊆ T)
    (hn : O ≠ ∅) : connection G T z ≤ connection G O z := by
  apply le_csInf ((nonempty_iff_ne_empty.mpr hn).to_set.image _)
  rintro _ ⟨i,hi,rfl⟩
  exact conn_le G z (h hi)

def score (G : Geometry M) (z : M) (O : Finset (Fin G.m)) (β : ℝ) : ℝ := by
  classical
  exact if opens G O β z then phi G β z else connection G O z

lemma barrier (G : Geometry M) (u : Fin n → M) (μ δ : ℝ) (hm : 0 < μ)
    (C : Finset (Fin n)) (p : Fin n) (o : List (Fin n))
    (ho : (identityOutsideFiber C p o).Nonempty) :
    ∃ B : ℝ, ∀ π ∈ identityOutsideFiber C p o,
      let O := beforeCopy G u μ δ π p
      let β := penalty n (rank π p) μ δ
      (opens G O β (u p) → phi G β (u p) ≤ B) ∧
      (¬opens G O β (u p) → connection G O (u p) ≤ B ∧ B ≤ phi G β (u p)) := by
  let A := fun σ => score G (u p) (beforeCopy G u μ δ σ p) (penalty n (rank σ p) μ δ)
  obtain ⟨σ,hσ,hmax⟩ := exists_max_image _ A ho
  refine ⟨A σ,fun π hπ => ?_⟩
  have e := hmax π hπ
  dsimp only [A, score] at e ⊢
  constructor
  · intro h
    rwa [if_pos h] at e
  intro h
  rw [if_neg h] at e
  refine ⟨e,?_⟩
  have he : beforeCopy G u μ δ π p ≠ ∅ := fun he => h (Or.inl he)
  have lt := lt_of_not_ge (fun hh => h (Or.inr hh) :
    ¬phi G (penalty n (rank π p) μ δ) (u p) ≤ connection G (beforeCopy G u μ δ π p) (u p))
  rcases le_total (rank σ p) (rank π p) with hle|hle
  · have hm' : penalty n (rank σ p) μ δ ≤ penalty n (rank π p) μ δ := by
      unfold penalty clock
      gcongr
    have hp : phi G (penalty n (rank σ p) μ δ) (u p) ≤
        phi G (penalty n (rank π p) μ δ) (u p) := by
      refine (bestSite G _ (u p) (select G (penalty n (rank π p) μ δ) (u p))).trans ?_
      unfold phi
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hm' (G.fee_pos _).le)
    split
    · exact hp
    · rename_i hs
      exact (lt_of_not_ge (fun hh => hs (Or.inr hh))).le.trans hp
  · have sub := nested G u μ δ hπ hσ hle
    have hconn := (conn_mono G (u p) sub he).trans lt.le
    split
    · rename_i hs
      rcases hs with hempty | hl
      · exact False.elim (he (Finset.Subset.antisymm (hempty ▸ sub) (empty_subset _)))
      · exact hl.trans hconn
    · exact hconn

def pt (f D F d : ℝ) : Pt := (max (f-F) 0, max (d-D) 0)
def choices (G : Geometry M) (z : M) (f D B : ℝ) : Finset Pt := by
  classical
  exact insert (pt f D 0 B) (univ.image (fun y => pt f D (G.fee y) (dist z (G.site y))))

lemma scoreLine {f D β F d b : ℝ} (_hβ : 0 < β) (h : b ≤ D+β*f)
    (hb : b ≤ d+β*F) : L (pt f D F d) β ≤ D+β*f-b := by
  simp only [L, pt]
  rcases le_total 0 (f-F) with hF|hF
  · rw [max_eq_left hF]
    nlinarith [le_max_left (d-D) 0]
  · rw [max_eq_right hF,mul_zero]
    linarith [le_max_right (d-D) 0]

lemma realize (G : Geometry M) (z : M) (f D B F d β : ℝ) (hβ : 0 < β)
    (h : d+β*F ≤ D+β*f) (hphi : d+β*F ≤ phi G β z)
    (hb : d+β*F ≤ B) (hd : D < d)
    (hv : pt f D F d ∈ choices G z f D B) :
    F ≤ f ∧ L (pt f D F d) β = increasingEnvelope (choices G z f D B) β := by
  have hF : F ≤ f := by nlinarith
  refine ⟨hF,le_antisymm (lower hv _) ?_⟩
  have eq : L (pt f D F d) β = D+β*f-(d+β*F) := by
    simp only [L, pt, max_eq_left (sub_nonneg.mpr hF), max_eq_left (sub_nonneg.mpr hd.le)]
    ring
  rw [eq]
  apply upper (sub_nonneg.mpr h)
  intro v hv'
  rcases mem_insert.mp hv' with rfl|hi
  · exact scoreLine hβ h (by simpa using hb)
  · obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact scoreLine hβ h (hphi.trans (bestSite G β z j))

def bonus (k μ q x : ℝ) : ℝ :=
  if μ*x ≤ q then positivePart (k*x-1) else 0

lemma bonus_nn (k μ q x : ℝ) : 0 ≤ bonus k μ q x := by
  unfold bonus
  split
  · exact le_max_right _ _
  · exact le_rfl

lemma charge {m : ℕ} {w x : Fin m → ℝ} (hw : ∀ i, 0 < w i ∧ 0 ≤ x i)
    {μ q β f D F d : ℝ} (hm : 0 < μ) (he : β = min 1 (q / μ)) (hf : F ≤ f)
    (hd : D < d) (ha : allocation w x (pt f D F d) β) (k : ℝ) :
    F + k * (d-D) ≤ f + ∑ i, w i * bonus k μ q (min (x i) 1) := by
  obtain ⟨s,hs,hs1,hs2⟩ := ha
  simp only [pt,max_eq_left (sub_nonneg.mpr hf),max_eq_left (sub_nonneg.mpr hd.le)] at hs1 hs2
  have h : ∑ i, s i * (k*x i-1) ≤ ∑ i, w i * bonus k μ q (min (x i) 1) := by
    refine sum_le_sum fun i _ => ?_
    by_cases hi : β < x i
    · rw [(hs i).2.2 hi, zero_mul]
      exact mul_nonneg (hw i).1.le (bonus_nn _ _ _ _)
    · have hi' := le_min_iff.mp (show x i ≤ min 1 (q/μ) by rw [← he]; exact le_of_not_gt hi)
      have hh : μ*x i ≤ q := by rw [mul_comm]; exact (le_div_iff₀ hm).mp hi'.2
      rw [min_eq_left hi'.1, bonus, if_pos hh]
      exact (mul_le_mul_of_nonneg_left (le_max_left _ _) (hs i).1).trans
        (mul_le_mul_of_nonneg_right (hs i).2.1 (le_max_right _ _))
  have eq : ∑ i, s i * (k*x i-1) = k*(d-D)-(f-F) := by
    rw [← hs1, ← hs2, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  linarith

lemma estimate (G : Geometry M) (z : M) (c : Fin G.m) (O : Finset (Fin G.m))
    (k μ q β B : ℝ) (hk : 0 ≤ k) (hm : 0 < μ) (hβ : 0 < β)
    (he : β = min 1 (q / μ))
    (hB : (opens G O β z → phi G β z ≤ B) ∧
      (¬opens G O β z → connection G O z ≤ B ∧ B ≤ phi G β z))
    {m : ℕ} {w x : Fin m → ℝ} (hw : ∀ i, 0 < w i ∧ 0 ≤ x i)
    (ho : ∀ v ∈ choices G z (G.fee c) (dist z (G.site c)) B, ∀ t : ℝ, 0 < t →
      L v t = increasingEnvelope (choices G z (G.fee c) (dist z (G.site c)) B) t →
        allocation w x v t) :
    min (triggeredFee G O β z) (G.fee c) +
        k * positivePart (connection G (nextOpen G O β z) z - dist z (G.site c)) ≤
      G.fee c + ∑ i, w i * bonus k μ q (min (x i) 1) := by
  have hn : 0 ≤ ∑ i, w i * bonus k μ q (min (x i) 1) :=
    sum_nonneg fun i _ => mul_nonneg (hw i).1.le (bonus_nn _ _ _ _)
  rcases le_or_gt (connection G (nextOpen G O β z) z) (dist z (G.site c)) with h|h
  · rw [positivePart,max_eq_right (sub_nonpos.mpr h),mul_zero,add_zero]
    exact (min_le_right _ _).trans (le_add_of_nonneg_right hn)
  rw [positivePart, max_eq_left (sub_nonneg.mpr h.le)]
  have hc : phi G β z ≤ dist z (G.site c) + β * G.fee c := bestSite G β z c
  by_cases op : opens G O β z
  · let y := select G β z
    have hl : connection G (nextOpen G O β z) z ≤ dist z (G.site y) := by
      apply conn_le
      rw [nextOpen, if_pos op]
      exact mem_insert_self _ _
    have hd := h.trans_le hl
    have mem : pt (G.fee c) (dist z (G.site c)) (G.fee y) (dist z (G.site y)) ∈
        choices G z (G.fee c) (dist z (G.site c)) B :=
      mem_insert_of_mem (mem_image_of_mem _ (mem_univ y))
    obtain ⟨hf,eq⟩ := realize G z _ _ B (G.fee y) (dist z (G.site y)) β hβ hc le_rfl (hB.1 op) hd mem
    rw [triggeredFee, if_pos op, min_eq_left hf]
    exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub_right hl _) hk))
      (charge hw hm he hf hd (ho _ mem _ hβ eq) k)
  · rw [nextOpen, if_neg op] at h ⊢
    obtain ⟨hl,hb⟩ := hB.2 op
    have hd := h.trans_le hl
    have mem : pt (G.fee c) (dist z (G.site c)) 0 B ∈ choices G z (G.fee c) (dist z (G.site c)) B :=
      mem_insert_self _ _
    obtain ⟨hf,eq⟩ := realize G z _ _ B 0 B β hβ (by simpa using hb.trans hc)
      (by simpa using hb) (by simp) hd mem
    rw [triggeredFee, if_neg op, min_eq_left hf]
    exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub_right hl _) hk))
      (charge hw hm he hf hd (ho _ mem _ hβ eq) k)

end UpperHull
open UpperHull

theorem solution {M : Type*} [MetricSpace M] (G : Geometry M)
    {n : ℕ} (hn : 0 < n) (u : Fin n → M) (μ δ : ℝ)
    (hμ : 0 < μ ∧ μ ≤ 1) (hδ : 0 < δ ∧ δ ≤ 1)
    (Q : Comparator G n) (hQ : IsOptimal G u Q) (c : Fin G.m)
    (hC : (cluster Q c).Nonempty)
    (p : Fin n) (hp : p ∈ cluster Q c) (o : List (Fin n))
    (ho : (identityOutsideFiber (cluster Q c) p o).Nonempty) :
    ∃ m : ℕ, ∃ w x : Fin m → ℝ,
      (∀ i, 0 ≤ w i ∧ 0 ≤ x i ∧ x i ≤ 1) ∧ (∑ i, w i) = G.fee c ∧
      ∀ π ∈ identityOutsideFiber (cluster Q c) p o,
        baseOpening G u μ δ c π p + (cluster Q c).card * excessDistance G u μ δ c π p ≤
          ∑ i, w i * (1 + if μ*x i ≤ clock n (rank π p) δ then
            positivePart ((cluster Q c).card * x i - 1) else 0) := by
  obtain ⟨B,hB⟩ := barrier G u μ δ hμ.1 (cluster Q c) p o ho
  let D := dist (u p) (G.site c)
  let S := choices G (u p) (G.fee c) D B
  have properties (v : Pt) (hv : v ∈ S) : 0 ≤ v.1 ∧ v.1 ≤ G.fee c ∧ 0 ≤ v.2 := by
    rcases mem_insert.mp hv with rfl|hv
    · exact ⟨le_max_right _ _,max_le (sub_le_self _ le_rfl) (G.fee_pos c).le, le_max_right _ _⟩
    · obtain ⟨j,_,rfl⟩ := mem_image.mp hv
      exact ⟨le_max_right _ _,max_le (sub_le_self _ (G.fee_pos j).le) (G.fee_pos c).le, le_max_right _ _⟩
  obtain ⟨m,w,x,hw,_,hs,ha⟩ := build S (fun v hv =>
    ⟨(properties v hv).1,(properties v hv).2.2⟩)
  have hsum : (∑ i, w i) ≤ G.fee c := by
    rcases hs with h|⟨v,hv,h⟩
    · exact h.trans_le (G.fee_pos c).le
    · exact h.trans_le (properties v hv).2.1
  let X : Fin (m+1) → ℝ := Fin.cons 0 (fun i => min (x i) 1)
  refine ⟨m+1, UpperHull.add w (G.fee c), X, ?_, UpperHull.sum_add _ _, ?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => simp [X, UpperHull.add, hsum]
    | succ i =>
      simp only [X, UpperHull.add, Fin.cons_succ]
      exact ⟨(hw i).1.le, le_min (hw i).2 zero_le_one, min_le_right _ _⟩
  intro π hπ
  let k := ((cluster Q c).card : ℝ)
  let q := clock n (rank π p) δ
  have hr : 1 ≤ (rank π p : ℝ) := by
    exact_mod_cast (show 1 ≤ rank π p by unfold rank; omega)
  have hβ : 0 < penalty n (rank π p) μ δ :=
    lt_min zero_lt_one (div_pos (div_pos (by linarith [hδ.1]) (by positivity)) hμ.1)
  refine le_trans (estimate G (u p) c (beforeCopy G u μ δ π p) k μ q
    (penalty n (rank π p) μ δ) B (by unfold k; positivity) hμ.1 hβ rfl (hB π hπ) hw ha) ?_
  change _ ≤ ∑ i, UpperHull.add w (G.fee c) i * (1 + bonus k μ q (X i))
  simp only [mul_add, mul_one, sum_add_distrib, UpperHull.sum_add]
  apply add_le_add le_rfl
  rw [Fin.sum_univ_succ]
  simp only [UpperHull.add, X, Fin.cons_zero, Fin.cons_succ]
  exact le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hsum) (bonus_nn _ _ _ _))

end
