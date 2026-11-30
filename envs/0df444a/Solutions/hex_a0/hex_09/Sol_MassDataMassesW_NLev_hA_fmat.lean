-- Prove2me | solution 1 for MassDataMassesW.NLev.hA_fmat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:58:23.568913+00:00
-- url     : https://prove2.me/submissions/789b3b4a-2569-40f5-ae64-13a93ffc625e

import Mathlib
import Definitions.hex_8b.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_StrongApproxN
import Definitions.hex_8d.hex_81.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_FrameStd
import Definitions.hex_a9.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_SigROneTmul
import Theorems.hex_43.hex_28.Thm_Formalism_UG_P_hform_mulVec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open scoped TensorProduct
open Matrix
open MassDataMassesW MassDataMassesW.NLev
variable (I : AutInst)
namespace MassDataMassesW.NLev
theorem _root_.solution (s : I.Gf) (x y : VA I) : hA I (I.fmat s *ᵥ x) (I.fmat s *ᵥ y) = hA I x y := by
  have hs : Formalism.UG.cT (Formalism.UG.sigR I.cm.sig (Af I.F)) (I.fmat s) *
      (I.J.map (Formalism.UG.inclE (F := I.F) (Af I.F))) * I.fmat s =
      I.J.map (Formalism.UG.inclE (F := I.F) (Af I.F)) := s.2
  unfold hA
  rw [Formalism.UG.P.hform_mulVec, hs]
end MassDataMassesW.NLev
