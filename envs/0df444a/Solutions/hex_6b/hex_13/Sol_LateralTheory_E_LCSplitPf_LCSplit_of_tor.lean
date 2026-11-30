-- Prove2me | solution 1 for LateralTheory.E.LCSplitPf.LCSplit_of_tor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:05:27.58828+00:00
-- url     : https://prove2.me/submissions/0ea8d83b-e452-4682-9d23-21ce94985645

import Definitions.hex_8f.hex_d4.Def_Development_EtaleCohomology_EtaleSheaves_EtaleDegreeZeroCohomologyEquivLocallyConstantFun
import Definitions.hex_f1.hex_a1.Def_Development_EtaleCohomology_EtaleSheaves_LCSplitPf
import Theorems.hex_36.hex_1d.Thm_LateralTheory_E_LCSplitPf_LCSplit_of
import Theorems.hex_e1.hex_6f.Thm_LateralTheory_E_LCSplitPf_torsor_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open LateralTheory LateralTheory.E LateralTheory.E.LCSplitPf
open LateralTheory.E.t_E1Cut
namespace LateralTheory.E.LCSplitPf
theorem _root_.solution (hF : FinEtSection) (hE : TorEt) (hS : TorSec) : LCSplit := LCSplit_of hF (torsor_of hE hS)
end LateralTheory.E.LCSplitPf
