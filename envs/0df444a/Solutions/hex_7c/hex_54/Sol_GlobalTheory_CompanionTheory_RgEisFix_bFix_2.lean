-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.RgEisFix.bFix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:15:22.220429+00:00
-- url     : https://prove2.me/submissions/f39f4d2c-38d2-49b4-a2ce-2385543a1fef

import Definitions.hex_f5.hex_78.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SiegelOneDescent_Descend2
import Definitions.hex_df.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapHalfTr
import Theorems.hex_4f.hex_07.Thm_GlobalTheory_CompanionTheory_RgEisFix_rr_nu
import Theorems.hex_85.hex_59.Thm_GlobalTheory_CompanionTheory_RgEisFix_cA_nu
import Theorems.hex_6d.hex_4a.Thm_GlobalTheory_CompanionTheory_RgEisFix_nu_rr
import Theorems.hex_fe.hex_88.Thm_GlobalTheory_CompanionTheory_RgEisFix_continuous_nu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.RgEis PositivityTheory.RgEis.So
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgEisFix
open scoped TensorProduct
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.CompanionTheory.RgEisFix
theorem _root_.solution : BFix := by
  intro F E _ _ _ _ _ σ χ c hCM _ _ _
  refine ⟨continuous_nu, Function.LeftInverse.injective (rr_nu σ hCM), cA_nu σ, rr σ,
    IsModuleTopology.continuous_of_linearMap (rr σ), fun x hx => ?_⟩
  have hx' : cA σ x = x := hx
  rw [nu_rr σ hCM, hx', ← two_smul F x, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
end GlobalTheory.CompanionTheory.RgEisFix
