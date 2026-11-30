-- Prove2me | solution 1 for BatchedFacilityLocation.Nonuniform.claim_4_6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:40:29.846935+00:00
-- url     : https://prove2.me/submissions/e6f19674-65b3-4126-80ef-68f7e1ee54d8

import Mathlib
import Definitions.hex_ef.hex_f8.Def_BatchedFacilityLocation_Nonuniform_Certificates
import Definitions.hex_fb.hex_9c.Def_BFL_Run
open MeasureTheory
open scoped ENNReal
namespace BatchedFacilityLocation.Nonuniform.E46
open BatchedFacilityLocation.Nonuniform BatchedFacilityLocation.Nonuniform.Lib
noncomputable section
open Classical
variable {S : Type*} [Fintype S] [MetricSpace S]
def Gw (c : S) (F : Finset S) (x : S) (M : Finset S) : ℝ≥0∞ :=
  min (dset c F - ENNReal.ofReal (dist c x)) (dset x M)
def termw (f : S → ℝ) (c : S) (F : Finset S) (x : S) (t : Lev f) : ℝ≥0∞ :=
  min (ENNReal.ofReal (t : ℝ)) (Gw c F x (MsetLt f t) - Gw c F x (Mset f t))
theorem Gw_anti (c : S) (F : Finset S) (x : S) {M M' : Finset S} (h : M ⊆ M') :
    Gw c F x M' ≤ Gw c F x M :=
  min_le_min le_rfl (dset_anti x h)
theorem Gw_ne_top (f : S → ℝ) (c : S) (F : Finset S) (x : S) (t : Lev f) :
    Gw c F x (Mset f t) ≠ ⊤ :=
  ne_top_of_le_ne_top (dset_Mset_ne_top f x t) (min_le_right _ _)
theorem diff_eq (A d1 d2 : ℝ≥0∞) (h : d2 ≤ d1) : min d1 A - d2 = min A d1 - min A d2 := by
  rcases le_total A d2 with hA | hA
  · rw [min_eq_right (hA.trans h), min_eq_left hA, min_eq_left (hA.trans h),
      tsub_eq_zero_of_le hA, tsub_self]
  · rw [min_eq_right hA, min_comm]
theorem mul_min_div (a X : ℝ≥0∞) (ha0 : a ≠ 0) (hat : a ≠ ⊤) :
    a * min 1 (X / a) = min a X := by
  rw [mul_min, mul_one, ENNReal.mul_div_cancel ha0 hat]
theorem lintegral_Ystep (f : S → ℝ) (hf : ∀ y, 0 < f y) (c : S) (F : Finset S) (x : S) :
    ∫⁻ u, Ystep f c F x u ∂(stepLaw f) =
      ∑ t ∈ Finset.univ.filter (fun t : Lev f => (t : ℝ) ≤ fhat f c), termw f c F x t := by
  unfold Ystep
  rw [lintegral_finsetSum]
  · refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [lintegral_const_mul _ (Measurable.ite (measurableSet_certStep f c F x t)
      measurable_const measurable_const), lintegral_certStep f hf]
    have ht := lev_pos f t
    rw [mul_min_div _ _ (by simpa using ht) ENNReal.ofReal_ne_top, termw, Gw, Gw,
      diff_eq _ _ _ (dset_anti x (MsetLt_subset_Mset f t))]
  · intro t _
    exact (Measurable.ite (measurableSet_certStep f c F x t) measurable_const
      measurable_const).const_mul _
theorem tele (f : S → ℝ) (G : Finset S → ℝ≥0∞) (hG : ∀ M M', M ⊆ M' → G M' ≤ G M)
    (a : ℝ) (b : ℝ) :
    ∑ t ∈ Finset.univ.filter (fun t : Lev f => a < (t : ℝ) ∧ (t : ℝ) ≤ b),
      (G (MsetLt f t) - G (Mset f t)) = G (Mset f a) - G (Mset f b) := by
  suffices H : ∀ L : Finset (Lev f), ∀ b : ℝ,
      L = Finset.univ.filter (fun t : Lev f => a < (t : ℝ) ∧ (t : ℝ) ≤ b) →
      ∑ t ∈ L, (G (MsetLt f t) - G (Mset f t)) = G (Mset f a) - G (Mset f b) from
    H _ b rfl
  intro L
  induction L using Finset.induction_on_max with
  | empty =>
    intro b hL
    rw [Finset.sum_empty]
    rcases le_or_gt a b with hab | hab
    · have : Mset f a = Mset f b := by
        ext y
        simp only [Mset, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h; exact h.trans hab
        · intro h
          by_contra h'
          push Not at h'
          have hm : (⟨fhat f y, fhat_mem_levels f y⟩ : Lev f) ∈
              Finset.univ.filter (fun t : Lev f => a < (t : ℝ) ∧ (t : ℝ) ≤ b) := by
            simp [h', h]
          rw [← hL] at hm
          simp at hm
      rw [this, tsub_self]
    · exact (tsub_eq_zero_of_le (hG _ _ (Mset_mono f hab.le))).symm
  | insert t L' hlt IH =>
    intro b hL
    have htmem : t ∈ Finset.univ.filter (fun t : Lev f => a < (t : ℝ) ∧ (t : ℝ) ≤ b) := by
      rw [← hL]; exact Finset.mem_insert_self _ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at htmem
    have hnot : t ∉ L' := fun h => lt_irrefl _ (hlt t h)
    have memL : ∀ s : Lev f, a < (s : ℝ) → (s : ℝ) ≤ b → s ≠ t → s ∈ L' := by
      intro s h1 h2 h3
      have : s ∈ insert t L' := by rw [hL]; simp [h1, h2]
      rcases Finset.mem_insert.1 this with h | h
      · exact absurd h h3
      · exact h
    have memL' : ∀ s ∈ L', a < (s : ℝ) ∧ (s : ℝ) ≤ b := by
      intro s hs
      have : s ∈ insert t L' := Finset.mem_insert_of_mem hs
      rw [hL] at this; simpa using this
    set b' : ℝ := if h : L'.Nonempty then ((L'.max' h : Lev f) : ℝ) else a with hb'
    have hab' : a ≤ b' := by
      rw [hb']; split_ifs with h
      · exact (memL' _ (L'.max'_mem h)).1.le
      · exact le_rfl
    have hb't : b' < t := by
      rw [hb']; split_ifs with h
      · exact hlt _ (L'.max'_mem h)
      · exact htmem.1
    have hL' : L' = Finset.univ.filter (fun t : Lev f => a < (t : ℝ) ∧ (t : ℝ) ≤ b') := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hs
        refine ⟨(memL' s hs).1, ?_⟩
        rw [hb', dif_pos ⟨s, hs⟩]
        exact L'.le_max' s hs
      · intro ⟨h1, h2⟩
        exact memL s h1 (h2.trans (hb't.le.trans htmem.2)) (fun h => by
          subst h; exact lt_irrefl _ (lt_of_le_of_lt h2 hb't))
    have hLt : MsetLt f t = Mset f b' := by
      ext y
      simp only [MsetLt, Mset, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hy
        by_cases hya : fhat f y ≤ a
        · exact hya.trans hab'
        · push Not at hya
          have hs := memL ⟨fhat f y, fhat_mem_levels f y⟩ hya (hy.le.trans htmem.2)
            (fun h => by
              have : fhat f y = (t : ℝ) := congrArg Subtype.val h
              exact lt_irrefl _ (this ▸ hy))
          rw [hb', dif_pos ⟨_, hs⟩]
          exact L'.le_max' _ hs
      · intro hy; exact lt_of_le_of_lt hy hb't
    have hbt : Mset f b = Mset f t := by
      ext y
      simp only [Mset, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hy
        by_cases hya : fhat f y ≤ a
        · exact hya.trans htmem.1.le
        · push Not at hya
          by_cases hyt : (⟨fhat f y, fhat_mem_levels f y⟩ : Lev f) = t
          · exact (congrArg Subtype.val hyt).le
          · exact (hlt _ (memL _ hya hy hyt)).le
      · intro hy; exact hy.trans htmem.2
    rw [Finset.sum_insert hnot, IH b' hL', hLt, hbt, add_comm]
    exact tsub_add_tsub_cancel (hG _ _ (Mset_mono f hab')) (hG _ _ (Mset_mono f hb't.le))
theorem Gw_lip (c : S) (F : Finset S) (x y : S) (M : Finset S) :
    Gw c F y M ≤ Gw c F x M + ENNReal.ofReal (dist x y) := by
  unfold Gw
  rw [← min_add_add_right]
  refine min_le_min ?_ ?_
  · rw [tsub_le_iff_right]
    calc dset c F ≤ dset c F - ENNReal.ofReal (dist c x) + ENNReal.ofReal (dist c x) :=
          le_tsub_add
      _ ≤ dset c F - ENNReal.ofReal (dist c x) + (ENNReal.ofReal (dist c y) +
            ENNReal.ofReal (dist x y)) := by
          gcongr
          rw [← ENNReal.ofReal_add dist_nonneg dist_nonneg]
          exact ENNReal.ofReal_le_ofReal (by
            have := dist_triangle c y x; rw [dist_comm y x] at this; linarith)
      _ = _ := by ring
  · rw [add_comm, dist_comm]; exact dset_le_add y x M
theorem key_47 (f : S → ℝ) (c : S) (F : Finset S) (x y : S) :
    ∑ t ∈ Finset.univ.filter (fun t : Lev f => (t : ℝ) ≤ fhat f c), termw f c F y t ≤
      2 * ∑ t ∈ Finset.univ.filter (fun t : Lev f => (t : ℝ) ≤ fhat f c), termw f c F x t +
        2 * ENNReal.ofReal (dist x y) := by
  set T := Finset.univ.filter (fun t : Lev f => (t : ℝ) ≤ fhat f c) with hT
  set Cap := T.filter (fun t : Lev f => ENNReal.ofReal (t : ℝ) ≤
    Gw c F x (MsetLt f t) - Gw c F x (Mset f t)) with hCap
  set l : ℝ := if h : Cap.Nonempty then ((Cap.max' h : Lev f) : ℝ) else 0 with hl
  have hl0 : 0 ≤ l := by
    rw [hl]; split_ifs with h
    · exact (lev_pos f _).le
    · exact le_rfl
  set δ := ENNReal.ofReal (dist x y)
  have hsplit : ∀ g : Lev f → ℝ≥0∞, ∑ t ∈ T, g t =
      ∑ t ∈ T.filter (fun t : Lev f => (t : ℝ) ≤ l), g t +
        ∑ t ∈ Finset.univ.filter (fun t : Lev f => l < (t : ℝ) ∧ (t : ℝ) ≤ fhat f c), g t := by
    intro g
    rw [← Finset.sum_filter_add_sum_filter_not T (fun t => (t : ℝ) ≤ l)]
    congr 1
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext t; simp [hT, and_comm]
  have hhigh : ∀ t ∈ Finset.univ.filter (fun t : Lev f => l < (t : ℝ) ∧ (t : ℝ) ≤ fhat f c),
      termw f c F x t = Gw c F x (MsetLt f t) - Gw c F x (Mset f t) := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    unfold termw
    apply min_eq_right
    by_contra hc
    push Not at hc
    have hmem : t ∈ Cap := by
      simp only [hCap, hT, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨ht.2, hc.le⟩
    have : (t : ℝ) ≤ l := by
      rw [hl, dif_pos ⟨t, hmem⟩]; exact Cap.le_max' t hmem
    linarith [ht.1]
  have htele : ∀ z : S, ∑ t ∈ Finset.univ.filter
      (fun t : Lev f => l < (t : ℝ) ∧ (t : ℝ) ≤ fhat f c),
      (Gw c F z (MsetLt f t) - Gw c F z (Mset f t)) =
      Gw c F z (Mset f l) - Gw c F z (Mset f (fhat f c)) :=
    fun z => tele f (Gw c F z) (fun M M' h => Gw_anti c F z h) l _
  have hx : ENNReal.ofReal l + (Gw c F x (Mset f l) - Gw c F x (Mset f (fhat f c))) ≤
      ∑ t ∈ T, termw f c F x t := by
    rw [hsplit, ← htele x, Finset.sum_congr rfl hhigh]
    gcongr
    by_cases h : Cap.Nonempty
    · have hlv : l = ((Cap.max' h : Lev f) : ℝ) := by rw [hl, dif_pos h]
      have hm := Cap.max'_mem h
      have hmT : Cap.max' h ∈ T.filter (fun t : Lev f => (t : ℝ) ≤ l) := by
        simp only [hCap, Finset.mem_filter] at hm
        simp only [Finset.mem_filter]
        exact ⟨hm.1, hlv.ge⟩
      calc ENNReal.ofReal l = termw f c F x (Cap.max' h) := by
            rw [hlv]; unfold termw; simp only [hCap, Finset.mem_filter] at hm
            exact (min_eq_left hm.2).symm
        _ ≤ _ := Finset.single_le_sum (f := fun t => termw f c F x t)
            (fun _ _ => bot_le) hmT
    · have hlv : l = 0 := by rw [hl, dif_neg h]
      rw [hlv]; simp
  have hy : ∑ t ∈ T, termw f c F y t ≤
      ENNReal.ofReal (2 * l) + (Gw c F y (Mset f l) - Gw c F y (Mset f (fhat f c))) := by
    rw [hsplit, ← htele y]
    gcongr with t ht
    · calc ∑ t ∈ T.filter (fun t : Lev f => (t : ℝ) ≤ l), termw f c F y t
          ≤ ∑ t ∈ T.filter (fun t : Lev f => (t : ℝ) ≤ l), ENNReal.ofReal (t : ℝ) :=
            Finset.sum_le_sum (fun t _ => min_le_left _ _)
        _ = ENNReal.ofReal (∑ t ∈ T.filter (fun t : Lev f => (t : ℝ) ≤ l), (t : ℝ)) :=
            (ENNReal.ofReal_sum_of_nonneg (fun t _ => (lev_pos f t).le)).symm
        _ ≤ ENNReal.ofReal (2 * l) := by
            apply ENNReal.ofReal_le_ofReal
            refine le_trans ?_ (sum_levels_le f l hl0)
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro t; simp [hT]
            · intro t _ _; exact (lev_pos f t).le
    · exact min_le_right _ _
  have hend : Gw c F y (Mset f l) - Gw c F y (Mset f (fhat f c)) ≤
      (Gw c F x (Mset f l) - Gw c F x (Mset f (fhat f c))) + 2 * δ := by
    rw [tsub_le_iff_right]
    calc Gw c F y (Mset f l) ≤ Gw c F x (Mset f l) + δ := Gw_lip c F x y _
      _ ≤ (Gw c F x (Mset f l) - Gw c F x (Mset f (fhat f c))) +
            Gw c F x (Mset f (fhat f c)) + δ := by gcongr; exact le_tsub_add
      _ ≤ (Gw c F x (Mset f l) - Gw c F x (Mset f (fhat f c))) +
            (Gw c F y (Mset f (fhat f c)) + δ) + δ := by
          gcongr
          have := Gw_lip c F y x (Mset f (fhat f c))
          rwa [dist_comm] at this
      _ = _ := by ring
  calc ∑ t ∈ T, termw f c F y t
      ≤ ENNReal.ofReal (2 * l) + (Gw c F y (Mset f l) - Gw c F y (Mset f (fhat f c))) := hy
    _ ≤ 2 * ENNReal.ofReal l + ((Gw c F x (Mset f l) - Gw c F x (Mset f (fhat f c))) +
          2 * δ) := by
        gcongr
        rw [ENNReal.ofReal_mul (by norm_num)]; simp
    _ ≤ 2 * (ENNReal.ofReal l + (Gw c F x (Mset f l) - Gw c F x (Mset f (fhat f c)))) +
          2 * δ := by
        rw [mul_add, add_assoc]; gcongr; exact le_mul_of_one_le_left bot_le (by norm_num)
    _ ≤ 2 * ∑ t ∈ T, termw f c F x t + 2 * δ := by gcongr
theorem lintegral_cert_sum (f : S → ℝ) (hf : ∀ y, 0 < f y) (c : S) (F : Finset S) (x : S)
    (s : Finset (Lev f)) :
    ∫⁻ u, ∑ t ∈ s, ENNReal.ofReal (t : ℝ) * (if certStep f c F x u t then 1 else 0)
      ∂(stepLaw f) = ∑ t ∈ s, termw f c F x t := by
  rw [lintegral_finsetSum]
  · refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [lintegral_const_mul _ (Measurable.ite (measurableSet_certStep f c F x t)
      measurable_const measurable_const), lintegral_certStep f hf]
    have ht := lev_pos f t
    rw [mul_min_div _ _ (by simpa using ht) ENNReal.ofReal_ne_top, termw, Gw, Gw,
      diff_eq _ _ _ (dset_anti x (MsetLt_subset_Mset f t))]
  · intro t _
    exact (Measurable.ite (measurableSet_certStep f c F x t) measurable_const
      measurable_const).const_mul _
theorem measurable_cert_sum (f : S → ℝ) (c : S) (F : Finset S) (x : S) (s : Finset (Lev f)) :
    Measurable (fun u : Lev f → ℝ =>
      ∑ t ∈ s, ENNReal.ofReal (t : ℝ) * (if certStep f c F x u t then 1 else 0)) :=
  Finset.measurable_sum _ (fun t _ => (Measurable.ite (measurableSet_certStep f c F x t)
      measurable_const measurable_const).const_mul _)
theorem Mset_zero (f : S → ℝ) : Mset f 0 = ∅ := by
  ext y
  simp only [Mset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
    not_le]
  exact fhat_pos f y
def condSet (f : S → ℝ) (c : S) (D : ℝ≥0∞) (F : Finset S) : Finset (Lev f) :=
  Finset.univ.filter (fun t : Lev f => (t : ℝ) ≤ fhat f c ∧ dset c F ≤ dset c (Mset f t) + D)
theorem cond_bound (f : S → ℝ) (hf : ∀ y, 0 < f y) (c : S) (D : ℝ≥0∞) (F : Finset S) (x : S) :
    ∑ t ∈ condSet f c D F, termw f c F x t ≤ D := by
  by_cases hK : (condSet f c D F).Nonempty
  · set k := (condSet f c D F).max' hK with hk
    have hkmem := (condSet f c D F).max'_mem hK
    rw [← hk] at hkmem
    simp only [condSet, Finset.mem_filter, Finset.mem_univ, true_and] at hkmem
    have hKeq : condSet f c D F =
        Finset.univ.filter (fun t : Lev f => (0 : ℝ) < (t : ℝ) ∧ (t : ℝ) ≤ (k : ℝ)) := by
      ext t
      simp only [condSet, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro ht
        refine ⟨lev_pos f t, ?_⟩
        have : t ∈ condSet f c D F := by
          simp only [condSet, Finset.mem_filter, Finset.mem_univ, true_and]; exact ht
        exact (condSet f c D F).le_max' t this
      · intro ⟨_, htk⟩
        refine ⟨htk.trans hkmem.1, hkmem.2.trans ?_⟩
        gcongr
        exact dset_anti c (Mset_mono f htk)
    calc ∑ t ∈ condSet f c D F, termw f c F x t
        ≤ ∑ t ∈ condSet f c D F, (Gw c F x (MsetLt f t) - Gw c F x (Mset f t)) :=
          Finset.sum_le_sum (fun t _ => min_le_right _ _)
      _ = Gw c F x (Mset f 0) - Gw c F x (Mset f k) := by
          rw [hKeq]; exact tele f (Gw c F x) (fun M M' h => Gw_anti c F x h) 0 k
      _ ≤ D := by
          rw [Mset_zero, Gw, Gw, dset_empty, min_eq_left le_top]
          have h1 : dset c F - ENNReal.ofReal (dist c x) -
              min (dset c F - ENNReal.ofReal (dist c x)) (dset x (Mset f k)) ≤
              dset c F - ENNReal.ofReal (dist c x) - dset x (Mset f k) := by
            rcases le_total (dset c F - ENNReal.ofReal (dist c x)) (dset x (Mset f k)) with h | h
            · rw [min_eq_left h, tsub_self]; exact bot_le
            · rw [min_eq_right h]
          refine h1.trans ?_
          rw [tsub_tsub]
          calc dset c F - (ENNReal.ofReal (dist c x) + dset x (Mset f k))
              ≤ dset c F - dset c (Mset f k) := tsub_le_tsub_left (dset_le_add c x _) _
            _ ≤ D := by rw [tsub_le_iff_left]; exact hkmem.2
  · rw [Finset.not_nonempty_iff_eq_empty.1 hK, Finset.sum_empty]; exact bot_le
theorem claim46 (tb : TieBreak S) (f : S → ℝ)
    (hf : ∀ y, 0 < f y) (I : Instance S) (c : S) (C : Finset (Fin I.n))
    (b : Fin I.B) (N : Finset (Fin I.n))
    (hN : N ⊆ C.filter (fun i => I.batch i = b))
    (hcard : N.card = ((C.filter (fun i => I.batch i = b)).card + 1) / 2)
    (hnear : ∀ u ∈ N, ∀ w ∈ C.filter (fun i => I.batch i = b), w ∉ N →
      dist c (I.loc u) ≤ dist c (I.loc w)) :
    Ex f I (fun σ τ U => ∑ i ∈ N, Y tb f I c σ τ U i) ≤
      Ex f I (Wb tb f I c C b) +
        2 * ENNReal.ofReal (connC I.loc c (C.filter (fun i => I.batch i = b))) := by
  set Cb := C.filter (fun i => I.batch i = b) with hCb
  rcases N.eq_empty_or_nonempty with hNe | hNne
  · subst hNe
    simp only [Finset.sum_empty]
    rw [Ex_const]; exact bot_le
  have hK : (0 : ℝ) < N.card := by exact_mod_cast hNne.card_pos
  have hconn0 : 0 ≤ connC I.loc c Cb := Finset.sum_nonneg (fun _ _ => dist_nonneg)
  set Dr : ℝ := 2 * connC I.loc c Cb / N.card with hDr
  set D := ENNReal.ofReal Dr with hD
  have hnd : ∀ v ∈ N, 2 * dist c (I.loc v) ≤ Dr := by
    intro v hv
    have h1 : (N.card : ℝ) * dist c (I.loc v) ≤ connC I.loc c Cb := by
      set Fr := insert v (Cb \ N) with hFr
      have hsub : Fr ⊆ Cb := Finset.insert_subset (hN hv) Finset.sdiff_subset
      have hNC : N.card ≤ Cb.card := Finset.card_le_card hN
      have hcardFr : N.card ≤ Fr.card := by
        rw [hFr, Finset.card_insert_of_notMem (by simp [hv]), Finset.card_sdiff_of_subset hN]
        omega
      calc (N.card : ℝ) * dist c (I.loc v) ≤ Fr.card * dist c (I.loc v) := by
            gcongr
        _ = ∑ i ∈ Fr, dist c (I.loc v) := by simp
        _ ≤ ∑ i ∈ Fr, dist c (I.loc i) := by
            apply Finset.sum_le_sum
            intro i hi
            rcases Finset.mem_insert.1 hi with rfl | hi
            · exact le_rfl
            · rw [Finset.mem_sdiff] at hi
              exact hnear v hv i hi.1 hi.2
        _ ≤ ∑ i ∈ Cb, dist c (I.loc i) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => dist_nonneg)
    rw [hDr, le_div_iff₀ hK]
    unfold connC at h1 ⊢
    linarith
  have hcondafter : ∀ σ τ U (i : Fin I.n) (t : Lev f), i ∈ N →
      certified tb f I c σ τ U i t →
      dset c (Fplus tb f (Fpre tb f I σ τ U i) (I.loc i) (U i)) ≤ dset c (Mset f t) + D := by
    intro σ τ U i t hi hc
    calc dset c (Fplus tb f (Fpre tb f I σ τ U i) (I.loc i) (U i))
        ≤ ENNReal.ofReal (dist c (I.loc i)) + dset (I.loc i) (Mset f t) :=
          dset_c_Fplus_le tb f c _ _ _ t hc
      _ ≤ ENNReal.ofReal (dist c (I.loc i)) +
            (ENNReal.ofReal (dist (I.loc i) c) + dset c (Mset f t)) := by
          gcongr; exact dset_le_add _ _ _
      _ = dset c (Mset f t) + ENNReal.ofReal (2 * dist c (I.loc i)) := by
          rw [dist_comm (I.loc i) c, two_mul, ENNReal.ofReal_add dist_nonneg dist_nonneg]; ring
      _ ≤ dset c (Mset f t) + D := by
          gcongr; exact ENNReal.ofReal_le_ofReal (hnd i hi)
  have hone : ∀ σ τ U (t : Lev f),
      ∑ i ∈ N, (if ¬ (dset c (Fpre tb f I σ τ U i) ≤ dset c (Mset f t) + D) ∧
          certified tb f I c σ τ U i t then (1 : ℝ≥0∞) else 0) ≤
        (if ∃ i ∈ C, I.batch i = b ∧ certified tb f I c σ τ U i t then 1 else 0) := by
    intro σ τ U t
    by_cases hex : ∃ i ∈ C, I.batch i = b ∧ certified tb f I c σ τ U i t
    · rw [if_pos hex, Finset.sum_boole]
      norm_cast
      rw [Finset.card_le_one]
      intro i hi j hj
      simp only [Finset.mem_filter] at hi hj
      by_contra hij
      have hne : arrivalKey I σ τ i ≠ arrivalKey I σ τ j :=
        fun h => hij (arrivalKey_injective I σ τ h)
      rcases lt_or_gt_of_ne hne with h | h
      · apply hj.2.1
        calc dset c (Fpre tb f I σ τ U j)
            ≤ dset c (Fplus tb f (Fpre tb f I σ τ U i) (I.loc i) (U i)) :=
              dset_anti c (Fplus_subset_Fpre tb f I σ τ U h)
          _ ≤ _ := hcondafter σ τ U i t hi.1 hi.2.2
      · apply hi.2.1
        calc dset c (Fpre tb f I σ τ U i)
            ≤ dset c (Fplus tb f (Fpre tb f I σ τ U j) (I.loc j) (U j)) :=
              dset_anti c (Fplus_subset_Fpre tb f I σ τ U h)
          _ ≤ _ := hcondafter σ τ U j t hj.1 hj.2.2
    · rw [if_neg hex]
      apply le_of_eq
      apply Finset.sum_eq_zero
      intro i hi
      rw [if_neg]
      rintro ⟨_, hc⟩
      have := hN hi
      rw [Finset.mem_filter] at this
      exact hex ⟨i, this.1, this.2, hc⟩
  set T := Finset.univ.filter (fun t : Lev f => (t : ℝ) ≤ fhat f c) with hT
  set hc : Equiv.Perm (Fin I.B) → Equiv.Perm (Fin I.n) → (Fin I.n → Lev f → ℝ) → Fin I.n → ℝ≥0∞ :=
    fun σ τ U i => ∑ t ∈ condSet f c D (Fpre tb f I σ τ U i), ENNReal.ofReal (t : ℝ) *
      (if certStep f c (Fpre tb f I σ τ U i) (I.loc i) (U i) t then 1 else 0) with hhc
  have hpt : ∀ σ τ U, ∑ i ∈ N, Y tb f I c σ τ U i ≤
      ∑ i ∈ N, hc σ τ U i + Wb tb f I c C b σ τ U := by
    intro σ τ U
    have hY : ∀ i, Y tb f I c σ τ U i = hc σ τ U i + ∑ t ∈ T, ENNReal.ofReal (t : ℝ) *
        (if ¬ (dset c (Fpre tb f I σ τ U i) ≤ dset c (Mset f t) + D) ∧
          certified tb f I c σ τ U i t then 1 else 0) := by
      intro i
      simp only [hhc, Y, Ystep, condSet]
      rw [show Finset.univ.filter (fun t : Lev f => (t : ℝ) ≤ fhat f c ∧
          dset c (Fpre tb f I σ τ U i) ≤ dset c (Mset f t) + D) =
          T.filter (fun t : Lev f => dset c (Fpre tb f I σ τ U i) ≤ dset c (Mset f t) + D) by
        rw [hT, Finset.filter_filter]]
      rw [← hT, ← Finset.sum_filter_add_sum_filter_not T
        (fun t : Lev f => dset c (Fpre tb f I σ τ U i) ≤ dset c (Mset f t) + D)]
      congr 1
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      unfold certified
      by_cases hp : dset c (Fpre tb f I σ τ U i) ≤ dset c (Mset f t) + D
      · simp [hp]
      · simp [hp]
    simp only [hY, Finset.sum_add_distrib]
    gcongr
    rw [Finset.sum_comm]
    unfold Wb
    rw [← hT]
    gcongr with t ht
    rw [← Finset.mul_sum]
    gcongr
    exact hone σ τ U t
  have hmeas : ∀ i σ τ, Measurable (fun U => hc σ τ U i) := by
    intro i σ τ
    exact measurable_Fpre_comp tb f I σ τ i
      (fun F U => ∑ t ∈ condSet f c D F, ENNReal.ofReal (t : ℝ) *
        (if certStep f c F (I.loc i) (U i) t then 1 else 0))
      (fun F => (measurable_cert_sum f c F (I.loc i) _).comp (measurable_pi_apply i))
  have hbound : ∀ i, Ex f I (fun σ τ U => hc σ τ U i) ≤ D := by
    intro i
    have := Ex_fresh tb i (fun _ _ F u => ∑ t ∈ condSet f c D F, ENNReal.ofReal (t : ℝ) *
        (if certStep f c F (I.loc i) u t then 1 else 0))
      (fun _ _ F => measurable_cert_sum f c F (I.loc i) _)
    refine this.le.trans ?_
    calc _ ≤ Ex f I (fun _ _ _ => D) := Ex_mono (fun σ τ U => by
            rw [lintegral_cert_sum f hf]; exact cond_bound f hf c D _ _)
      _ = D := Ex_const D
  calc Ex f I (fun σ τ U => ∑ i ∈ N, Y tb f I c σ τ U i)
      ≤ Ex f I (fun σ τ U => ∑ i ∈ N, hc σ τ U i + Wb tb f I c C b σ τ U) := Ex_mono hpt
    _ = ∑ i ∈ N, Ex f I (fun σ τ U => hc σ τ U i) + Ex f I (Wb tb f I c C b) := by
        rw [Ex_add (fun σ τ => Finset.measurable_sum _ (fun i _ => hmeas i σ τ))]
        rw [Ex_sum N (fun i σ τ U => hc σ τ U i) (fun i σ τ => hmeas i σ τ)]
    _ ≤ ∑ i ∈ N, D + Ex f I (Wb tb f I c C b) := by gcongr with i; exact hbound i
    _ = Ex f I (Wb tb f I c C b) + 2 * ENNReal.ofReal (connC I.loc c Cb) := by
        rw [add_comm, Finset.sum_const, nsmul_eq_mul, hD, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [hDr, mul_div_cancel₀ _ hK.ne', ENNReal.ofReal_mul (by norm_num)]
        simp
end
end BatchedFacilityLocation.Nonuniform.E46
open BatchedFacilityLocation.Nonuniform
theorem solution {S : Type*} [Fintype S] [MetricSpace S] (tb : TieBreak S) (f : S → ℝ)
    (hf : ∀ y, 0 < f y) (I : Instance S) (hI : I.Valid) (c : S) (C : Finset (Fin I.n))
    (b : Fin I.B) (N : Finset (Fin I.n))
    (hN : N ⊆ C.filter (fun i => I.batch i = b))
    (hcard : N.card = ((C.filter (fun i => I.batch i = b)).card + 1) / 2)
    (hnear : ∀ u ∈ N, ∀ w ∈ C.filter (fun i => I.batch i = b), w ∉ N →
      dist c (I.loc u) ≤ dist c (I.loc w)) :
    Ex f I (fun σ τ U => ∑ i ∈ N, Y tb f I c σ τ U i) ≤
      Ex f I (Wb tb f I c C b) +
        2 * ENNReal.ofReal (connC I.loc c (C.filter (fun i => I.batch i = b))) :=
  BatchedFacilityLocation.Nonuniform.E46.claim46 tb f hf I c C b N hN hcard hnear
