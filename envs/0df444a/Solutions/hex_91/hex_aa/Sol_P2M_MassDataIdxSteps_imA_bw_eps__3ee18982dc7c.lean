-- Prove2me | solution 1 for P2M_MassDataIdxSteps_imA_bw_eps__3ee18982dc7c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:47:09.642574+00:00
-- url     : https://prove2.me/submissions/f7d80104-f2e6-497e-9e0b-fcc47dd1d792

import Definitions.hex_f0.hex_21.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ImAInModPSplit
import Definitions.hex_b4.hex_f7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ImABwdEps
import Theorems.hex_be.hex_55.Thm_MassDataIdxSteps_imA_bw_eps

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
    (1 - epsP X p) • PI.FinKW.vecV X.B.I p.1 (X.bw i) = 0 := by
  rw [sub_smul, one_smul, imA_bw_eps, sub_self]
end MassDataIdxSteps
