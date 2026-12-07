-- Prove2me | solution 1 for GlobalTheory.VacShift.smul_y_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:05:45.648531+00:00
-- url     : https://prove2.me/submissions/0e8b247d-8207-4600-bbde-08d81e60fb6f

import Mathlib
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_09.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MemConfTOfDetNeZero
import Definitions.hex_3c.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalUnitLevi
import Theorems.hex_ac.hex_92.Thm_GlobalTheory_VacShift_form_swap
import Theorems.hex_bd.hex_8c.Thm_GlobalTheory_VacShift_form_smul_left
import Theorems.hex_d9.hex_a9.Thm_GlobalTheory_VacShift_form_smul_right
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_VacShift_form_add_right
import Theorems.hex_5b.hex_ee.Thm_GlobalTheory_VacShift_mem_conjI
import Theorems.hex_b0.hex_e5.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_form_smul_left
import Theorems.hex_23.hex_ac.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_form_smul_right
import Theorems.hex_5e.hex_00.Thm_Formalism_L2_DIV_LiftTest_mem_one_iff
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth
import Theorems.hex_38.hex_0e.Thm_GlobalTheory_AdelicU_IsSplitBasis_dual
import Theorems.hex_f0.hex_f4.Thm_GlobalTheory_FinWeil_IsHeis_skew
import Theorems.hex_a0.hex_00.Thm_GlobalTheory_IdemModTwo_SplitAt_orth
import Theorems.hex_ac.hex_ab.Thm_GlobalTheory_IsGradedMap_neg
import Theorems.hex_df.hex_c2.Thm_GlobalTheory_IwahoriInj_Deep_neg
import Theorems.hex_a5.hex_30.Thm_GlobalTheory_SgSpan_form_add_right
import Theorems.hex_7d.hex_64.Thm_GlobalTheory_SgSpan_form_smul_left
import Theorems.hex_04.hex_27.Thm_GlobalTheory_SgSpan_form_smul_right
import Theorems.hex_cb.hex_69.Thm_GlobalTheory_SplitUnitary_form_add_right
import Theorems.hex_3c.hex_17.Thm_GlobalTheory_SplitUnitary_form_swap
import Theorems.hex_a0.hex_f6.Thm_GlobalTheory_StepData_IntM_neg
import Theorems.hex_98.hex_37.Thm_GlobalTheory_StepData_MaxM_neg
import Theorems.hex_93.hex_84.Thm_GlobalTheory_TauLat_mem_one_iff
import Theorems.hex_97.hex_d6.Thm_GlobalTheory_WittLow_mem_dual
import Theorems.hex_61.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_neg
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_91.hex_4a.Thm_UpperTheory_MU_neg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.UnrEuler
open GlobalTheory.Doubling (absE absEv unitFin ideleAt)
open scoped GlobalTheory.VacAny
open GlobalTheory GlobalTheory.VacShift
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.VacShift
theorem _root_.solution {σ : E →ₐ[F] E} (hσ : ∀ x, σ (σ x) = x) {B : Base F E} {d d₁ : ℕ} {W : Spc F E d}
    {W₁ : Spc F E d₁} {H' : Plane E d d₁} {i₀ i₁ r s : ℕ} (hW : W.IsSkew σ B r s)
    (hH : H'.IsAdapted σ B W W₁ i₀ i₁) {t : E} (ht : t ∈ (conjI σ H'.𝔟)⁻¹ * (diffE E)⁻¹) : t • H'.y ∈ W.L := by
  by_cases h0 : conjI σ H'.𝔟 = 0
  · rw [h0, inv_zero, zero_mul, FractionalIdeal.mem_zero_iff] at ht
    rw [ht, zero_smul]
    exact W.L.zero_mem
  refine (hW.dual _).2 fun x hx o => ?_
  obtain ⟨s, t', u, hs, -, -, rfl⟩ := hH.split x hx
  have hs' : s ∈ H'.𝔟 := (hH.ideal s).2 hs
  have hyx : form σ W.J H'.y H'.x = -1 := by rw [form_swap hσ _ hW.skew, hH.xy, map_one]
  have hyι : form σ W.J H'.y (H'.ι *ᵥ u) = 0 := by
    rw [form_swap hσ _ hW.skew, (hH.orth u).2, map_zero, neg_zero]
  have e : form σ W.J (t • H'.y) (s • H'.x + H'.ι *ᵥ u + t' • H'.y) = -(t * σ s) := by
    rw [form_smul_left, form_add_right, form_add_right, form_smul_right, form_smul_right, hyx, hyι, hH.yy]
    ring
  have hmem : (o : E) * (t * σ s) ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 E)⁰ E) := by
    have h1 : (o : E) ∈ (1 : FractionalIdeal (𝓞 E)⁰ E) := (FractionalIdeal.mem_one_iff _).2 ⟨o, rfl⟩
    have h2 := FractionalIdeal.mul_mem_mul h1 (FractionalIdeal.mul_mem_mul ht (mem_conjI σ hs'))
    rwa [one_mul, mul_right_comm, inv_mul_cancel₀ h0, one_mul, diffE, coeIdeal_differentIdeal ℤ ℚ, inv_inv] at h2
  obtain ⟨k, hk⟩ := (FractionalIdeal.mem_dual (one_ne_zero (α := FractionalIdeal (𝓞 E)⁰ E))).1 hmem 1 ((FractionalIdeal.mem_one_iff _).2 ⟨1, map_one _⟩)
  rw [Algebra.traceForm_apply, mul_one] at hk
  rw [e, mul_neg, map_neg, ← hk]
  exact isIntegral_algebraMap.neg
end GlobalTheory.VacShift
