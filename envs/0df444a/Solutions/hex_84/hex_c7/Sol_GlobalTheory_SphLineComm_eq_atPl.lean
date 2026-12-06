-- Prove2me | solution 1 for GlobalTheory.SphLineComm.eq_atPl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:51:45.947919+00:00
-- url     : https://prove2.me/submissions/462efa84-b7fa-4124-825d-5d3e3c350c5b

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAtAlt
import Definitions.hex_21.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocKLeLocU
import Definitions.hex_fd.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexConjNeZero
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_b5.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeUnitQuotientFiniteReps
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective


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
open GlobalTheory GlobalTheory.SphLineComm
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.SphLineComm
theorem _root_.solution (v : Pl F) (x : AF F) (hx : evI F x = 0) (hxw : ∀ w : Pl F, w ≠ v → evFin F w x = 0) :
    x = atPl v (evFin F v x) := by
  have h1 : x.1 = 0 := (InfiniteAdeleRing.ringEquiv_mixedSpace F).injective (by rw [map_zero]; exact hx)
  refine Prod.ext h1 ?_
  refine RestrictedProduct.ext _ _ fun w => ?_
  show Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.evalV F w x.2 = Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.evalV F w (singleFin v (evFin F v x))
  by_cases hw : w = v
  · subst hw; rw [evalV_singleFin_self]; rfl
  · rw [evalV_singleFin_ne hw]; exact hxw w hw
end GlobalTheory.SphLineComm
