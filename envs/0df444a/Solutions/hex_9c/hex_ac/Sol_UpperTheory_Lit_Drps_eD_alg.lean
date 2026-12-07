-- Prove2me | solution 1 for UpperTheory.Lit.Drps.eD_alg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:29:16.671147+00:00
-- url     : https://prove2.me/submissions/011c4b43-ecfb-4ab9-a90d-176ddb186ddb

import Definitions.hex_60.hex_9b.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_FockModels_TiltedDrinfeld_LinearIndepOnOfInvariant
import Definitions.hex_a3.hex_90.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_FockModels_TiltedDrinfeld_ExistsBeta
import Definitions.hex_44.hex_20.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_LocalComparison_LocTied6
import Definitions.hex_f1.hex_ec.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_FockModels_TiltedDrinfeld_Bridge
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_cb.hex_a0.Thm_P2M_PositivityTheory_LocInh__CD_qB_8faee73605a6
import Theorems.hex_e6.hex_95.Thm_P2M_period_ring_base_BaseA___eq_11b74ff99c89
import Theorems.hex_c3.hex_ef.Thm_P2M_period_ring_base_base___q_05c678b6772e
import Theorems.hex_99.hex_49.Thm_PositivityTheory_LocInh_tie_qD
import Theorems.hex_49.hex_e4.Thm_period_ring_base_BaseA_qB_eq
import Theorems.hex_43.hex_b4.Thm_period_ring_base_DualB_qB_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Drps
open DeRhamPotentiallySemistable.DRPst
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P}
namespace UpperTheory.Lit.Drps
theorem _root_.solution (T : LocTied6 l P AI) (q : ℚ_[l]) : T.eD (algebraMap ℚ_[l] P.R.BdR q) = qQ l q := by
  rw [PositivityTheory.LocInh.tie_qD T, ← PositivityTheory.LocInh.ιCD_qB, ← period_ring_base.BaseA.ι_eq, ← period_ring_base.BaseA.qB_eq, period_ring_base.base_ι_q]
end UpperTheory.Lit.Drps
