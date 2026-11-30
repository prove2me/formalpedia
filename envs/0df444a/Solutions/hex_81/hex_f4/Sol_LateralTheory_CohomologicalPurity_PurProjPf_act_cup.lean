-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.PurProjPf.act_cup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:50:03.482564+00:00
-- url     : https://prove2.me/submissions/d7a8bddb-32e3-42b0-9960-3066eb5820f7

import Definitions.hex_b9.hex_e0.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPurPf
import Definitions.hex_3d.hex_b1.Def_Development_EtaleCohomology_CohomologicalPurity_LeafActNatPf
import Definitions.hex_bb.hex_53.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPurProjPf
import Theorems.hex_24.hex_2f.Thm_LateralTheory_CohomologicalPurity_PurProjPf_HsCast_val
import Theorems.hex_ec.hex_65.Thm_LateralTheory_CohomologicalPurity_PurProjPf_act_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity
open LateralTheory.CohomologicalPurity.PurProjPf
open PurPf
namespace LateralTheory.CohomologicalPurity.PurProjPf
theorem _root_.solution (hA : DivisorNaturality) (hR : DivisorRingCompatibility) (q : ℕ) [NeZero q] {P : Arrow Spc} {n m k i j l : ℤ}
    (x : Ht q P.right n i) (y : Ht q P.right m j) (c : Hs q P k l) :
    Hs.act q (cup q x y) c = HsCast (by ring) (by ring) (Hs.act q x (Hs.act q y c)) := by
  apply Subtype.ext
  rw [HsCast_val, act_val hA, act_val hA, act_val hA, (hA q).1, (hR q _).2.1]
end LateralTheory.CohomologicalPurity.PurProjPf
