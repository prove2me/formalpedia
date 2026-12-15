-- Prove2me | solution 1 for ConvBoundsQA.lower_me_exists
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:55:56.960995+00:00
-- url     : https://prove2.me/submissions/866bfb86-8a97-4eab-90c9-696aa0fa9370

import Mathlib
import Definitions.hex_c1.hex_85.Def_ConvBoundsQA_qPlus
import Definitions.hex_f2.hex_c1.Def_ConvBoundsQA_Lam
import Definitions.hex_ca.hex_02.Def_ConvBoundsQA_LowerME

open MeasureTheory

open ConvBoundsQA

lemma lme_null_above (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    μ {x : ℝ | qMinus 1 μ < (x : EReal)} = 0 := by
  apply measure_mono_null (t := ⋃ q : {q : ℚ // 1 ≤ μ (Set.Iic (q : ℝ))}, Set.Ioi ((q : ℚ) : ℝ))
  · intro x hx
    simp only [Set.mem_ofPred_eq] at hx
    unfold qMinus at hx
    obtain ⟨_, ⟨y, hy, rfl⟩, hyx⟩ := sInf_lt_iff.mp hx
    rw [EReal.coe_lt_coe_iff] at hyx
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hyx
    have hy' : ENNReal.ofReal 1 ≤ μ (Set.Iic y) := hy
    rw [ENNReal.ofReal_one] at hy'
    exact Set.mem_iUnion.mpr ⟨⟨q, hy'.trans (measure_mono (Set.Iic_subset_Iic.mpr hq1.le))⟩, hq2⟩
  · apply measure_iUnion_null
    intro q
    rw [← Set.compl_Iic, prob_compl_eq_zero_iff measurableSet_Iic]
    exact le_antisymm prob_le_one q.2

lemma lme_null_below (μ : Measure ℝ) :
    μ {x : ℝ | (x : EReal) < qPlus 0 μ} = 0 := by
  apply measure_mono_null (t := ⋃ q : {q : ℚ // μ (Set.Iic (q : ℝ)) = 0}, Set.Iic ((q : ℚ) : ℝ))
  · intro x hx
    simp only [Set.mem_ofPred_eq] at hx
    obtain ⟨d, hd1, hd2⟩ := EReal.lt_iff_exists_real_btwn.mp hx
    rw [EReal.coe_lt_coe_iff] at hd1
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hd1
    have hq0 : μ (Set.Iic (q : ℝ)) = 0 := by
      by_contra hne
      have hmem : (q : ℝ) ∈ {x : ℝ | ENNReal.ofReal 0 < μ (Set.Iic x)} := by
        show ENNReal.ofReal 0 < μ (Set.Iic (q : ℝ))
        rw [ENNReal.ofReal_zero]
        exact pos_iff_ne_zero.mpr hne
      have hle : qPlus 0 μ ≤ ((q : ℝ) : EReal) := sInf_le ⟨_, hmem, rfl⟩
      have : ((q : ℝ) : EReal) < (d : EReal) := EReal.coe_lt_coe_iff.mpr hq2
      exact absurd (lt_of_lt_of_le hd2 hle) (not_lt.mpr this.le)
    exact Set.mem_iUnion.mpr ⟨⟨q, hq0⟩, hq1.le⟩
  · apply measure_iUnion_null
    intro q
    exact q.2

theorem solution {n : ℕ} (μ : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (h : ∑ i, μ i {x : ℝ | qPlus 0 (μ i) < (x : EReal) ∧ (x : EReal) ≤ qMinus 1 (μ i)} ≤ 1) :
    ∃ π ∈ Gam μ, LowerME μ π := by
  classical
  set e : Fin n → EReal := fun i => qPlus 0 (μ i) with he
  set e' : Fin n → ℝ := fun i => (e i).toReal with he'
  set B : Fin n → Set ℝ := fun i => {x : ℝ | e i < (x : EReal)} with hBdef
  have hB : ∀ i, MeasurableSet (B i) := fun i =>
    measurableSet_lt measurable_const measurable_coe_real_ereal
  set p : Fin n → ENNReal := fun i => μ i (B i) with hpdef
  have hp : ∑ i, p i ≤ 1 := by
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) h
    have hsub : B i ⊆ {x : ℝ | qPlus 0 (μ i) < (x : EReal) ∧ (x : EReal) ≤ qMinus 1 (μ i)} ∪
        {x : ℝ | qMinus 1 (μ i) < (x : EReal)} := by
      intro x hx
      by_cases hc : (x : EReal) ≤ qMinus 1 (μ i)
      · left; exact ⟨hx, hc⟩
      · right; exact not_le.mp hc
    calc p i ≤ μ i (_ ∪ _) := measure_mono hsub
      _ ≤ μ i _ + μ i _ := measure_union_le _ _
      _ = _ := by rw [lme_null_above, add_zero]
  have hZ : ∀ i, μ i {x : ℝ | (x : EReal) < e i} = 0 := fun i => lme_null_below (μ i)
  have hconc : ∀ i (s : Set ℝ), MeasurableSet s →
      μ i (s \ B i) = (1 - p i) * s.indicator 1 (e' i) := by
    intro i s hs
    have hkey : ∀ x : ℝ, x ∉ B i → x ≠ e' i → (x : EReal) < e i := by
      intro x hx hne
      have hle : (x : EReal) ≤ e i := not_lt.mp hx
      refine lt_of_le_of_ne hle ?_
      intro heq
      apply hne
      show x = (e i).toReal
      rw [← heq, EReal.toReal_coe]
    by_cases hmem : e' i ∈ s
    · rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
      have h1 : μ i (B i)ᶜ = 1 - p i := prob_compl_eq_one_sub (hB i)
      rw [← h1]
      apply le_antisymm (measure_mono (fun x hx => hx.2))
      have hsub : (B i)ᶜ ⊆ (s \ B i) ∪ {x : ℝ | (x : EReal) < e i} := by
        intro x hx
        by_cases hxs : x ∈ s
        · left; exact ⟨hxs, hx⟩
        · right; exact hkey x hx (fun h => hxs (h ▸ hmem))
      calc μ i (B i)ᶜ ≤ μ i (_ ∪ _) := measure_mono hsub
        _ ≤ μ i _ + μ i _ := measure_union_le _ _
        _ = _ := by rw [hZ i, add_zero]
    · rw [Set.indicator_of_notMem hmem, mul_zero]
      apply measure_mono_null _ (hZ i)
      intro x hx
      exact hkey x hx.2 (fun h => hmem (h ▸ hx.1))
  set π : Measure (Fin n → ℝ) :=
    ∑ i, ((μ i).restrict (B i)).map (fun x => Function.update e' i x) +
      (1 - ∑ i, p i) • Measure.dirac e' with hπ
  have hupd : ∀ i, Measurable (fun x : ℝ => Function.update e' i x) := fun i =>
    measurable_update e'
  have hπapp : ∀ T, MeasurableSet T → π T =
      ∑ i, μ i ((fun x => Function.update e' i x) ⁻¹' T ∩ B i) +
        (1 - ∑ i, p i) * T.indicator 1 e' := by
    intro T hT
    rw [hπ, Measure.add_apply, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply,
      Measure.dirac_apply' _ hT, smul_eq_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Measure.map_apply (hupd i) hT, Measure.restrict_apply ((hupd i) hT)]
  refine ⟨π, ⟨⟨?_⟩, ?_⟩, ?_⟩
  · rw [hπapp _ MeasurableSet.univ]
    simp only [Set.preimage_univ, Set.univ_inter, Set.indicator_univ, Pi.one_apply, mul_one]
    exact add_tsub_cancel_of_le hp
  · intro j
    ext s hs
    rw [Measure.map_apply (measurable_pi_apply j) hs, hπapp _ ((measurable_pi_apply j) hs)]
    have hterm : ∀ i, μ i ((fun x => Function.update e' i x) ⁻¹'
        ((fun x : Fin n → ℝ => x j) ⁻¹' s) ∩ B i) =
        if i = j then μ j (s ∩ B j) else p i * s.indicator 1 (e' j) := by
      intro i
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl]
        congr 1
        ext x
        simp
      · rw [if_neg hij]
        by_cases hmem : e' j ∈ s
        · rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
          congr 1
          ext x
          simp [Function.update_of_ne (Ne.symm hij), hmem]
        · rw [Set.indicator_of_notMem hmem, mul_zero]
          apply measure_mono_null (t := ∅) _ measure_empty
          intro x hx
          have hx1 := hx.1
          simp only [Set.mem_preimage, Function.update_of_ne (Ne.symm hij)] at hx1
          exact hmem hx1
    rw [Finset.sum_congr rfl (fun i _ => hterm i), ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      if_pos rfl]
    have htail : ∑ i ∈ Finset.univ.erase j, (if i = j then μ j (s ∩ B j) else
        p i * s.indicator 1 (e' j)) = (∑ i ∈ Finset.univ.erase j, p i) * s.indicator 1 (e' j) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [if_neg (Finset.ne_of_mem_erase hi)]
    have hind : ((fun f : Fin n → ℝ => f j) ⁻¹' s).indicator (1 : (Fin n → ℝ) → ENNReal) e' =
        s.indicator 1 (e' j) := by
      by_cases hm : e' j ∈ s <;> simp [Set.indicator, hm]
    rw [htail, ← measure_inter_add_sdiff s (hB j), hconc j s hs, add_assoc, hind, ← add_mul]
    congr 2
    have hsplit : ∑ i, p i = p j + ∑ i ∈ Finset.univ.erase j, p i :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm
    rw [hsplit] at hp ⊢
    apply ENNReal.eq_sub_of_add_eq (measure_ne_top _ _)
    rw [add_right_comm, add_comm _ (p j)]
    exact add_tsub_cancel_of_le hp
  · intro i j hij
    set T : Set (Fin n → ℝ) := {x | e i < ((x i : ℝ) : EReal) ∧ e j < ((x j : ℝ) : EReal)} with hTdef
    have hT : MeasurableSet T :=
      (measurableSet_lt measurable_const (measurable_coe_real_ereal.comp (measurable_pi_apply i))).inter
        (measurableSet_lt measurable_const (measurable_coe_real_ereal.comp (measurable_pi_apply j)))
    show π T = 0
    rw [hπapp _ hT]
    have hH : ∀ k, e k < (e' k : EReal) → p k = 1 := by
      intro k hk
      have hbot : e k = ⊥ := by
        by_contra hne
        have hnt : e k ≠ ⊤ := fun h => by rw [h] at hk; exact not_top_lt hk
        have : ((e' k : ℝ) : EReal) = e k := EReal.coe_toReal hnt hne
        rw [this] at hk
        exact lt_irrefl _ hk
      show μ k (B k) = 1
      have : B k = Set.univ := by
        ext x
        simp only [hBdef, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        rw [hbot]
        exact EReal.bot_lt_coe x
      rw [this, measure_univ]
    have hpz : ∀ k l, k ≠ l → p k = 1 → p l = 0 := by
      intro k l hkl hk1
      have : p k + p l ≤ 1 := le_trans (by
        rw [← Finset.sum_pair hkl]
        exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)) hp
      rw [hk1] at this
      by_contra hne
      exact absurd this (not_le.mpr (ENNReal.lt_add_right ENNReal.one_ne_top hne))
    have hsum1 : ∀ k, p k = 1 → 1 - ∑ i, p i = 0 := by
      intro k hk
      rw [tsub_eq_zero_iff_le, ← hk]
      exact Finset.single_le_sum (fun _ _ => by simp) (Finset.mem_univ k)
    have hterm0 : ∀ c, (∀ x : Fin n → ℝ, x ∈ T → e c < ((x c : ℝ) : EReal)) → ∀ k, k ≠ c →
        μ k ((fun x => Function.update e' k x) ⁻¹' T ∩ B k) = 0 := by
      intro c hc k hkc
      by_cases hlt : e c < (e' c : EReal)
      · have : p k = 0 := hpz c k (Ne.symm hkc) (hH c hlt)
        exact measure_mono_null Set.inter_subset_right this
      · apply measure_mono_null (t := ∅) _ measure_empty
        intro x hx
        have := hc _ hx.1
        rw [Function.update_of_ne (Ne.symm hkc)] at this
        exact hlt this
    have hs0 : ∑ k, μ k ((fun x => Function.update e' k x) ⁻¹' T ∩ B k) = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      by_cases hki : k = i
      · exact hterm0 j (fun x hx => hx.2) k (by rw [hki]; exact hij)
      · exact hterm0 i (fun x hx => hx.1) k hki
    rw [hs0, zero_add]
    by_cases hlt : e i < (e' i : EReal)
    · rw [hsum1 i (hH i hlt), zero_mul]
    · have : e' ∉ T := fun hmem => hlt hmem.1
      rw [Set.indicator_of_notMem this, mul_zero]
