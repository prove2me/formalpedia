-- Prove2me | solution 1 for P2M_MassDataIdxSteps_imA_bwd_eps__bc48a7f4de1f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:21:07.49004+00:00
-- url     : https://prove2.me/submissions/053ed7e2-48a7-4ddd-95b9-c54cef89d90f

import Definitions.hex_f0.hex_21.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ImAInModPSplit
import Definitions.hex_b4.hex_f7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ImABwdEps
import Theorems.hex_c4.hex_84.Thm_P2M_MassDataIdxSteps_imA_eps__eq_a0830c732af1
import Theorems.hex_80.hex_ce.Thm_P2M_MassDataIdxSteps_imA_vecV_smul__32e42f164375


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataIdxSteps
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting
open scoped TensorProduct Matrix
variable {D : D7} (X : HidaSetting D)
namespace MassDataIdxSteps
theorem _root_.solution (p : TypX X) (i : Fin D.R.k) :
    (1 - epsP X p) • PI.FinKW.vecV X.B.I p.1 (X.bwd i) = PI.FinKW.vecV X.B.I p.1 (X.bwd i) := by
  conv_rhs => rw [X.bwd_w i]
  rw [imA_vecV_smul', imA_eps'_eq]
end MassDataIdxSteps
