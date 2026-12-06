-- Prove2me | solution 1 for GlobalTheory.SphLineComm.Bound.incV_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:22:19.620782+00:00
-- url     : https://prove2.me/submissions/d4d2cdad-4c37-49b2-801f-d41694f5dd21

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAtAlt
import Definitions.hex_21.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocKLeLocU
import Definitions.hex_fd.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexConjNeZero
import Definitions.hex_f3.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalMatrixPreservesLatticeMultiple
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
noncomputable section
open GlobalTheory GlobalTheory.SphLineComm GlobalTheory.SphLineComm.Bound
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
omit [NumberField E]
namespace GlobalTheory.SphLineComm.Bound
theorem _root_.solution {d : ℕ} (o : 𝓞 E) (x : Fin d → E) :
    incV F (o • x) = inclR (F := F) (AF F) (algebraMap (𝓞 E) E o) • incV F x := by
  funext i
  show inclR (F := F) (AF F) (algebraMap (𝓞 E) E o * x i) = inclR (F := F) (AF F) (algebraMap (𝓞 E) E o) * inclR (F := F) (AF F) (x i)
  exact map_mul _ _ _
end GlobalTheory.SphLineComm.Bound
