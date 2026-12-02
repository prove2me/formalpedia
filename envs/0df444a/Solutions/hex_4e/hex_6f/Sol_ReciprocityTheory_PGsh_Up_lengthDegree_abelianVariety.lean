-- Prove2me | solution 1 for ReciprocityTheory.PGsh.Up.lengthDegree_abelianVariety
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T09:40:59.361157+00:00
-- url     : https://prove2.me/submissions/edf5f7df-fa5f-4bc6-9e53-10543e3f024f

import Definitions.hex_44.hex_ba.Def_ReciprocityTheory_DualLattices_ColengthSqMulLeProd
import Definitions.hex_42.hex_61.Def_ReciprocityTheory_DualLattices_CokernelsAgreeEquivariantly
import Definitions.hex_25.hex_3b.Def_ReciprocityTheory_DualLattices_LengthDegreeOfFrobenius
import Definitions.hex_bf.hex_91.Def_ReciprocityTheory_DualLattices_LengthDegreeOfWdetFrobenius
import Definitions.hex_ab.hex_00.Def_ReciprocityTheory_DualLattices_LengthDegreeAbelianVariety
import Theorems.hex_ef.hex_a7.Thm_ReciprocityTheory_PGsh_Up_idemGen
import Theorems.hex_bb.hex_7d.Thm_ReciprocityTheory_PGsh_Up_killedGen
import Theorems.hex_ce.hex_8b.Thm_ReciprocityTheory_PGsh_Up_lenEx
import Theorems.hex_75.hex_25.Thm_ReciprocityTheory_PGsh_Up_permutedCokernelLowerBound_of
import Theorems.hex_40.hex_83.Thm_ReciprocityTheory_PGsh_Up_u6


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open ReciprocityTheory ReciprocityTheory.PGsh ReciprocityTheory.PGsh.Up
open ReciprocityTheory.PGsh.L2
namespace ReciprocityTheory.PGsh.Up
theorem _root_.solution : PermutedCokernelLowerBoundStatement := permutedCokernelLowerBound_of u6 lenEx killedGen idemGen
end ReciprocityTheory.PGsh.Up
