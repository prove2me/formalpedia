-- Prove2me | solution 1 for LateralTheory.E.TruncationKernel.relExact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T16:14:20.351676+00:00
-- url     : https://prove2.me/submissions/227b2a90-2f7a-4534-8d22-302db8e56d23

import Definitions.hex_c2.hex_8f.Def_Development_EtaleCohomology_EtaleSheaves_KerLocPf
import Definitions.hex_85.hex_30.Def_Development_EtaleCohomology_EtaleSheaves_LeafGhostCut
import Definitions.hex_7d.hex_b3.Def_Development_EtaleCohomology_EtaleSheaves_TruncKerPf
import Theorems.hex_81.hex_9b.Thm_LateralTheory_E_TruncationKernel_exists_fgt_eq_of_pull_eq_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry CochainComplex CochainComplex.HomComplex GlobalTheory.EtC LateralTheory.E.t_E3Cut LateralTheory.E.StalkCut LateralTheory.E.DescLocPf LateralTheory.E.LeafGhostCut
open LateralTheory LateralTheory.E LateralTheory.E.TruncationKernel
namespace LateralTheory.E.TruncationKernel
theorem _root_.solution : RelExact := exists_fgt_eq_of_pull_eq_zero
end LateralTheory.E.TruncationKernel
