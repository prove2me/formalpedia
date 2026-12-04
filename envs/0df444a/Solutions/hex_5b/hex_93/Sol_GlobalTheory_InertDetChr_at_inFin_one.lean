-- Prove2me | solution 1 for GlobalTheory.InertDetChr.at_inFin_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T18:02:51.790373+00:00
-- url     : https://prove2.me/submissions/d23710de-53e7-49ba-8761-90cb2229dfbe

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_9c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FromBlocksMem
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_ab.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IdeleCharacterFinitePlaceComponentEqOfInert
import Definitions.hex_0b.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComparisonCharacterDetEqOneInertPlace
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.InertDetChr
open GlobalTheory.LFun GlobalTheory.Doubling
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.InertDetChr
theorem _root_.solution (v : Pl F) : At (evFin F v) (inFin v (1 : Fv F v)) := by
  intro u hu
  rw [smul_eq_mul]
  refine Prod.ext (mul_zero _) (af_ext fun u' => ?_)
  show evalV F u' (u.2 * singleFin v 1) = evalV F u' 0
  rw [map_mul, map_zero]
  by_cases e : u' = v
  · subst e
    exact mul_eq_zero_of_left hu _
  · rw [evalV_singleFin_ne e, mul_zero]
end GlobalTheory.InertDetChr
