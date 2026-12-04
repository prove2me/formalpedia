-- Prove2me | solution 1 for GlobalTheory.SnMass.Inhab.exists_isStdChar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T08:30:14.927587+00:00
-- url     : https://prove2.me/submissions/cc99c9b9-3c37-437f-a6a5-5a45a4b80d9e

import Mathlib
import Definitions.hex_09.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MemConfTOfDetNeZero
import Definitions.hex_d6.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsUnitaryAdelicVolumeMeasure
import Definitions.hex_ac.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FundamentalDomainUnitaryAdelicExistsMeasureEq
import Definitions.hex_bc.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueIsStdChar
import Definitions.hex_00.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_OneAddZeta21PowSevenAddPowFourteenEqZero
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c0.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SpanEqTopOfSelfDual
import Definitions.hex_8d.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteVolumeAdelicUnitaryQuotient
import Definitions.hex_77.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SumPlacesEqTrace
import Theorems.hex_bb.hex_30.Thm_GlobalTheory_SnMass_Inhab_stdAt_of_psiInf
import Theorems.hex_48.hex_e2.Thm_GlobalTheory_SnMass_Inhab_sum_places_eq_trace
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_19.hex_71.Thm_GlobalTheory_StdAdelicChar_exists_char_of_trace
import Theorems.hex_0d.hex_42.Thm_GlobalTheory_StdAdelicChar_isCharAF_inv
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants GlobalTheory.SgAlg GlobalTheory.SgGlob
open Formalism.MainNotions.S (IsHaarOn)
open scoped TensorProduct ENNReal nonZeroDivisors
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.Inhab
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.SnMass.Inhab
theorem _root_.solution (F : Type) [Field F] [NumberField F] [IsTotallyReal F] : ∃ ψ, IsStdChar F ψ := by
  let L : Ainf F →+ ℂ := AddMonoidHom.mk'
    (fun x => ((∑ w : InfinitePlace F, (InfinitePlace.Completion.extensionEmbedding w (x w)).re : ℝ) : ℂ))
    fun a b => by
      rw [← Complex.ofReal_add, ← Finset.sum_add_distrib]
      refine congrArg _ (Finset.sum_congr rfl fun w _ => ?_)
      rw [← Complex.add_re, ← map_add]
      rfl
  have hL : Continuous L := Complex.continuous_ofReal.comp (continuous_finset_sum _ fun w _ =>
    Complex.continuous_re.comp
      ((InfinitePlace.Completion.isometry_extensionEmbedding w).continuous.comp (continuous_apply w)))
  have hT : ∀ x : F, L (algebraMap F _ x) = ((Algebra.trace ℚ F x : ℚ) : ℂ) := fun x => by
    rw [← sum_places_eq_trace]
    refine congrArg Complex.ofReal (Finset.sum_congr rfl fun w _ => congrArg Complex.re ?_)
    exact InfinitePlace.Completion.extensionEmbedding_coe w _
  obtain ⟨ψ, h1, h2⟩ := GlobalTheory.StdAdelicChar.exists_char_of_trace F L hL hT
  have h3 : ∀ x, psiInf F ψ⁻¹ x = Complex.exp (2 * Real.pi * Complex.I * L x) := fun x => by
    have e : psiInf F ψ⁻¹ x = psiInf F ψ (-x) := by
      rw [psiInf, psiInf, AddChar.inv_apply]
      exact congrArg ψ (Prod.ext rfl neg_zero)
    rw [e, h2, map_neg]
    congr 1
    push_cast
    ring
  have h4 := GlobalTheory.StdAdelicChar.isCharAF_inv h1
  exact ⟨ψ⁻¹, h4, h3, stdAt_of_psiInf h4 fun a => by rw [h3, hT]⟩
end GlobalTheory.SnMass.Inhab
