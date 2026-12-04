-- Prove2me | solution 1 for Formalism.L2.SG.TermOp.Vanish.rcm_sset_compact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T14:35:55.134283+00:00
-- url     : https://prove2.me/submissions/b9a3c0da-afbe-4464-b943-e1f2bf0d7c45

import Mathlib
import Definitions.hex_ff.hex_5b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RCocompactPf
import Definitions.hex_cf.hex_75.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RCocompactPfConj
import Definitions.hex_22.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RCocompactPfMain
import Theorems.hex_30.hex_06.Thm_Formalism_L2_SG_Pf_Unip_cay_continuous
import Theorems.hex_ca.hex_71.Thm_Formalism_REAL_uJEmb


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
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Pf.UnipB Formalism.L2.SG.Pf.Unip
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.TermOp Formalism.L2.SG.TermOp.Vanish
open Formalism.L2.SG.Full
namespace Formalism.L2.SG.TermOp.Vanish
theorem _root_.solution {D : D7} (X : HidaSetting D) (C : ℝ) : IsCompact (rcm_Sset X C) :=
  isCompact_univ_pi fun v => ((Formalism.REAL.uJEmb X.B.I.n (X.B.I.ε v)).1).isCompact_preimage
    ((isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℂ) C).image
      ((continuous_const.matrix_mul (cay_continuous (2 * D.R.rS + 2))).matrix_mul continuous_const))
end Formalism.L2.SG.TermOp.Vanish
