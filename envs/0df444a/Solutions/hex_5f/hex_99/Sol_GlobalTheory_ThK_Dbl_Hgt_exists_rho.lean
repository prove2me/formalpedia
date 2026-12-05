-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.Hgt.exists_rho
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:08:29.052064+00:00
-- url     : https://prove2.me/submissions/e314dc87-e159-4bc9-bd95-f6a1c789051c

import Mathlib
import Definitions.hex_d7.hex_b6.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HgtCount
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_96.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModerateGrowthOfHasCompactSupport
import Definitions.hex_00.hex_01.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaHeisenbergTranslatesSeparate
import Definitions.hex_9f.hex_b6.Def_Development_WeilBound_ThetaLifts_LatticeBasics_CompactBound
import Theorems.hex_e0.hex_49.Thm_GlobalTheory_ThK_Dbl_Hgt_nnnorm_nat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Hgt
open scoped NNReal ENNReal TensorProduct Pointwise
open NumberField IsDedekindDomain MeasureTheory Topology GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Doubling
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem solution : ∃ ρ : (AF F)ˣ, (∀ w, ‖evInf F w ρ‖₊ = 2⁻¹) ∧ ∀ v, evFin F v ρ = 1 := by
  have e : algebraMap F (Ainf F) 2⁻¹ * algebraMap F (Ainf F) 2 = 1 := by rw [← map_mul, inv_mul_cancel₀ two_ne_zero, map_one]
  refine ⟨⟨((algebraMap F (Ainf F) 2⁻¹, 1) : Ainf F × Af F), ((algebraMap F (Ainf F) 2, 1) : Ainf F × Af F),
    Prod.ext e (mul_one _), Prod.ext ((mul_comm _ _).trans e) (mul_one _)⟩, fun w => ?_,
    fun v => map_one (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.evalV F v)⟩
  change ‖GlobalTheory.AutFunCompare.evW w (algebraMap F (Ainf F) 2⁻¹)‖₊ = _
  rw [AlgHom.commutes, map_inv₀, map_ofNat, nnnorm_inv]
  exact congrArg _ (nnnorm_nat w 2)
