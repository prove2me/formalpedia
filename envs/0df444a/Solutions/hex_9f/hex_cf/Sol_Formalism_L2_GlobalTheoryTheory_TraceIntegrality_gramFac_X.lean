-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.gramFac_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T16:40:22.568813+00:00
-- url     : https://prove2.me/submissions/c3be11ab-5ad7-4a91-a489-cbdeb694ca57

import Definitions.hex_c1.hex_36.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PCoordH
import Definitions.hex_f2.hex_0b.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PCoord
import Theorems.hex_d8.hex_dd.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_Cc_gramFac_of_definite
import Theorems.hex_55.hex_b8.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_host_star


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions Formalism.MainNotions.flipTwoThree Cc
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution (D : D7) (i : ℕ) (hi : i ≤ D.R.m) : GramFac (D.sp.X i) :=
  gramFac_of_definite _ (host_star D) (D.sp.X_sig i) (D.sp.X_def i hi)
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
