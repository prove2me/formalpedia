-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_FouCoord_infPartPi_crd_998eaaf4884e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T11:59:10.378433+00:00
-- url     : https://prove2.me/submissions/75137ea8-bc3c-412f-bdc2-1cb5c362bff8

import Mathlib
import Definitions.hex_b3.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsCovolOne
import Definitions.hex_3b.hex_30.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRing
import Definitions.hex_1f.hex_42.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ExistsTraceFormGramMatrixInBasis
import Definitions.hex_4d.hex_a3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ExistsEqAdelicCharMul
import Definitions.hex_8a.hex_07.Def_GroundTheory_HeightsAndTheta_Theta_AdelicFourierCoord
import Definitions.hex_2f.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IntegralSelfDualEqAdelicFourier
import Theorems.hex_f5.hex_65.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_FouCoord_crd_apply_a4441654cdf9
import Theorems.hex_d3.hex_fd.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_FouCoord_repr_map_221a1430e6f0
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.OneV GlobalTheory.CompanionTheory.Hypotheses₂.OneV.FouCoord
open GroundTheory.Global GroundTheory.Automorphic.GJMatrix GroundTheory.Heights₂.Theta NumberField NumberField.mixedEmbedding
  IsDedekindDomain MeasureTheory Matrix
open scoped NumberField.AdeleRing ENNReal NNReal SchwartzMap nonZeroDivisors Classical
set_option synthInstance.maxSize 1000
set_option maxSynthPendingDepth 1
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι]
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published.SiegelOneVector GlobalTheory.CompanionTheory.Hypotheses₂.OneV
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
namespace GlobalTheory.CompanionTheory.Hypotheses₂.OneV.FouCoord
theorem _root_.solution {d : ℕ} (b : Module.Basis (Fin d) F E) {M : ℕ}
    (X : Fin 1 → Fin M → AF F ⊗[F] E) :
    infPartPi (crd (AF F) b M X) = crdInf b M (projInf X) := by
  funext p
  show homeomorphMixedSpace F ((crd (AF F) b M X p).1) =
    homeomorphMixedSpace F (crd (Ainf F) b M (projInf X) p)
  rw [crd_apply, crd_apply]
  exact congrArg _ (repr_map (fstA F) b (X 0 p.1) p.2).symm
end GlobalTheory.CompanionTheory.Hypotheses₂.OneV.FouCoord
