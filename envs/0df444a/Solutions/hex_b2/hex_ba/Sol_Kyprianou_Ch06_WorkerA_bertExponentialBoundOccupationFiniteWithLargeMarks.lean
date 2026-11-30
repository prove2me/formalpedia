-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerA.bertExponentialBoundOccupationFiniteWithLargeMarks
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T14:03:00.22785+00:00
-- url     : https://prove2.me/submissions/0e192745-f050-4b24-951c-b004afefc3ef

import Theorems.hex_f2.hex_f6.Thm_Kyprianou_Ch06_WorkerA_bertExponentialSuppressionTimeIntegral
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Prod
open MeasureTheory Filter Set
open scoped ENNReal
set_option autoImplicit false

/-- A uniform exponential suppression bound implies integrable positive occupation. -/
theorem solution (mu : Measure Real) [SFinite mu] (B : Real → Real)
    (hB : Measurable B) (p : Real → ENNReal) (d : Real) (hd : 0 < d)
    (hpos : ∀ x ∈ Ioo (0 : Real) d, 0 < B x)
    (C : Real) (hC : 0 ≤ C) (hlarge : ∀ x ≥ d, -C ≤ B x)
    (hfin : (∫⁻ x in Ioo (0 : Real) d, ENNReal.ofReal (1/B x) ∂mu) < ⊤)
    (htail : mu (Ici d) < ⊤)
    (hprob : ∀ t ∈ Ioo (0 : Real) 1, p t ≤ ENNReal.ofReal t *
      ∫⁻ x in Ioi (0 : Real), ENNReal.ofReal (Real.exp 1 * Real.exp (-B x*t)) ∂mu) :
    (∫⁻ t in Ioo (0 : Real) 1, ENNReal.ofReal (1/t) * p t ∂volume) < ⊤ := by
  let F (t x : Real) := ENNReal.ofReal (Real.exp (-B x*t))
  let K := ENNReal.ofReal (Real.exp 1)
  have hF : Measurable (Function.uncurry F) := by
    dsimp [F,Function.uncurry]
    fun_prop
  have hG : Measurable (fun t => ∫⁻ x in Ioo (0 : Real) d, F t x ∂mu) :=
    hF.lintegral_prod_right
  have hdis : Disjoint (Ioo (0 : Real) d) (Ici d) :=
    disjoint_left.mpr (fun x hx hy => (not_le_of_gt hx.2) hy)
  have hunion : Ioo (0 : Real) d ∪ Ici d = Ioi 0 := by
    ext x
    simp only [mem_union,mem_Ioo,mem_Ici,mem_Ioi]
    constructor
    · rintro (h|h)
      · exact h.1
      · exact hd.trans_le h
    · intro hx
      rcases lt_or_ge x d with h|h
      · exact Or.inl ⟨hx,h⟩
      · exact Or.inr h
  have hsplit (t : Real) (ht : t ∈ Ioo (0 : Real) 1) :
      (∫⁻ x in Ioi (0 : Real), ENNReal.ofReal (Real.exp 1 * Real.exp (-B x*t)) ∂mu) ≤
        K * ((∫⁻ x in Ioo (0 : Real) d, F t x ∂mu) + ENNReal.ofReal (Real.exp C) * mu (Ici d)) := by
    simp_rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
    change (∫⁻ x in Ioi (0 : Real), K * F t x ∂mu) ≤ _
    have hm : Measurable (F t) := hF.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_const_mul _ hm,← hunion,lintegral_union measurableSet_Ici hdis]
    apply mul_le_mul_right
    apply add_le_add_right
    calc
      _ ≤ ∫⁻ _ in Ici d, ENNReal.ofReal (Real.exp C) ∂mu := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
        apply ENNReal.ofReal_le_ofReal
        apply Real.exp_le_exp.mpr
        have hh := mul_le_mul_of_nonneg_right (hlarge x hx) ht.1.le
        have hh' := mul_le_mul_of_nonneg_left ht.2.le hC
        linarith
      _ = _ := by rw [lintegral_const,Measure.restrict_apply_univ]
  have hp : (∫⁻ t in Ioo (0 : Real) 1, ENNReal.ofReal (1/t) * p t ∂volume) ≤
      ∫⁻ t in Ioo (0 : Real) 1, K * ((∫⁻ x in Ioo (0 : Real) d, F t x ∂mu) +
        ENNReal.ofReal (Real.exp C) * mu (Ici d)) ∂volume := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have h := hprob t ht
    have h' := (mul_le_mul_right (hsplit t ht) (ENNReal.ofReal t))
    have h := h.trans h'
    calc
      _ ≤ ENNReal.ofReal (1/t) * (ENNReal.ofReal t *
          (K * ((∫⁻ x in Ioo (0 : Real) d, F t x ∂mu) + ENNReal.ofReal (Real.exp C) * mu (Ici d)))) :=
        mul_le_mul_right h _
      _ = _ := by
        rw [← mul_assoc,← ENNReal.ofReal_mul (one_div_nonneg.mpr ht.1.le),
          one_div_mul_cancel (ne_of_gt ht.1),ENNReal.ofReal_one,one_mul]
  apply lt_of_le_of_lt hp
  have hm : Measurable (fun t => (∫⁻ x in Ioo (0 : Real) d, F t x ∂mu) + ENNReal.ofReal (Real.exp C) * mu (Ici d)) := hG.add measurable_const
  rw [lintegral_const_mul _ hm,lintegral_add_left hG,
    lintegral_const,Measure.restrict_apply_univ]
  apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top
  apply ENNReal.add_lt_top.mpr
  refine ⟨?_,ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top htail) (by simp [Real.volume_Ioo])⟩
  calc
    _ ≤ ∫⁻ t in Ioi (0 : Real), ∫⁻ x in Ioo (0 : Real) d, F t x ∂mu :=
      lintegral_mono_set Ioo_subset_Ioi_self
    _ = _ := Kyprianou.Ch06.WorkerA.bertExponentialSuppressionTimeIntegral
      mu B hB (Ioo 0 d) measurableSet_Ioo hpos
    _ < ⊤ := hfin
