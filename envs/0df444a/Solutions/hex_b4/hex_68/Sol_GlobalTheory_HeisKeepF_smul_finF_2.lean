-- Prove2me | solution 2 for GlobalTheory.HeisKeepF.smul_finF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:17:22.499167+00:00
-- url     : https://prove2.me/submissions/7e78a199-5589-4c4c-b593-45e308187dcd

import Mathlib
import Definitions.hex_ad.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfPartFPlaceIdem
import Definitions.hex_51.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenNsmulAdelicCompletionOfVectorSet
import Definitions.hex_ea.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasDerivAtOfContinuousRealToComplexExponential
import Definitions.hex_68.hex_e8.Def_GroundTheory_GlobalFields_TateThesis_NoSmallSubgroups
import Definitions.hex_20.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergOperatorFPreservesIsThetaFunction
import Theorems.hex_7c.hex_f0.Thm_GlobalTheory_HeisKeepF_smul_eq_zero_of_infF
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Topology ContDiff
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.IndefR.DatumF MeasureTheory
open GlobalTheory GlobalTheory.HeisKeepF
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
attribute [local instance] GlobalTheory.HeisKeepF.modTopAEF
attribute [local instance] GlobalTheory.HeisKeepF.topRingAEF
variable (σ : E →ₐ[F] E) {nS nT : ℕ} (JS : Matrix (Fin nS) (Fin nS) E) (JT : Matrix (Fin nT) (Fin nT) E) (xi0 : E)
variable {σ JS JT xi0}
namespace GlobalTheory.HeisKeepF
theorem _root_.solution {u : WOF F E nS nT} (hu : u.map (infPartF F E) = 0) : eInfF F • u = 0 := by
  ext i j; exact smul_eq_zero_of_infF (congrFun (congrFun hu i) j)
end GlobalTheory.HeisKeepF
