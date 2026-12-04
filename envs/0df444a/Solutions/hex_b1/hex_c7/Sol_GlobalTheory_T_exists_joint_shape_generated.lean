-- Prove2me | solution 1 for GlobalTheory.T.exists_joint_shape_generated
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T18:29:53.91243+00:00
-- url     : https://prove2.me/submissions/00875c9d-7c74-402f-acba-c7a5553aed1d

import Mathlib
import Definitions.hex_1e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsJointShapeGenerated
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_96.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsJointShapeGeneratedStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_07.hex_f0.Thm_GlobalTheory_RealLift_GenLift_genBy_of_isLift


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (P Q R S : ℕ) (x t : ℚ) (M : Formalism.BasicNotions.TH.GKMod R S) (pr : Formalism.BasicNotions.TH.Pol P Q R S →ₗ[ℂ] M.V), GlobalTheory.RealLift.IsLift x t M pr → Nontrivial M.V → ∃ μ' : Formalism.BasicNotions.TH.Ix R S → ℚ, Formalism.BasicNotions.TH.JointShape P Q R S (fun _ => x) μ' ∧ GlobalTheory.RealLift.GenBy M (fun c => μ' c + t) := by
  first | exact @GlobalTheory.RealLift.GenLift.genBy_of_isLift | exact GlobalTheory.RealLift.GenLift.genBy_of_isLift | (intros; apply GlobalTheory.RealLift.GenLift.genBy_of_isLift <;> assumption)
end _root_.GlobalTheory.T
