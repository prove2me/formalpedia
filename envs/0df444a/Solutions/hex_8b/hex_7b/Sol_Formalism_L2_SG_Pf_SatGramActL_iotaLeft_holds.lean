-- Prove2me | solution 1 for Formalism.L2.SG.Pf.SatGramActL.iotaLeft_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:53:56.478861+00:00
-- url     : https://prove2.me/submissions/315433b9-1763-4fc0-a835-cbb2372115fa

import Mathlib
import Definitions.hex_50.hex_fb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramActLStmt
import Definitions.hex_c8.hex_b3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LeviColsPf
import Definitions.hex_cf.hex_92.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_FormHermitianPositive
import Definitions.hex_ca.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramActLIota
import Theorems.hex_e8.hex_91.Thm_Formalism_L2_SG_Pf_SatGramActL_levi_kB_mul_kBB_of_good
import Theorems.hex_0e.hex_0b.Thm_Formalism_L2_SG_Closed_AdmPar_holds
import Theorems.hex_03.hex_c0.Thm_Formalism_L2_SG_Full_Full_frameTie
import Theorems.hex_3c.hex_32.Thm_Formalism_NormUnitaryCountingLemmas_NU_rep


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.NormCut Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.Pf.unitaryCongruence
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.SatGramActL
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.Pf.SatGramActL
theorem _root_.solution : IotaLeft := by
  intro D X Y u u' t γ hk
  exact levi_kB_mul_kBB_of_good Y u u' t.lam t.lam' γ hk t.rep.1.1
    (Formalism.L2.SG.Closed.AdmPar_holds (Y.cs u) (Y.cs u') (Formalism.L2.SG.Full.Full.frameTie (X := X) u u') t)
end Formalism.L2.SG.Pf.SatGramActL
