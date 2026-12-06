-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.RgEisFix.rr_nu
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:39:56.316532+00:00
-- url     : https://prove2.me/submissions/deb0244e-1e50-4f23-a038-3bba6ecfbcb3

import Definitions.hex_f5.hex_78.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SiegelOneDescent_Descend2
import Definitions.hex_df.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapHalfTr
import Theorems.hex_2c.hex_69.Thm_GlobalTheory_CompanionTheory_RgEisFix_halfTr_one
import Theorems.hex_f5.hex_37.Thm_GlobalTheory_CompanionTheory_RgEisFix_rr_tmul
import Theorems.hex_e7.hex_a4.Thm_GlobalTheory_CompanionTheory_RgEisFix_nu_apply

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
theorem _root_.solution (σ : E →ₐ[F] E) (h : IsCMExt F E σ) (x : AF F) : rr σ (nuCM F E x) = x := by
  rw [nu_apply, rr_tmul, halfTr_one σ h, one_smul]
end GlobalTheory.CompanionTheory.RgEisFix
