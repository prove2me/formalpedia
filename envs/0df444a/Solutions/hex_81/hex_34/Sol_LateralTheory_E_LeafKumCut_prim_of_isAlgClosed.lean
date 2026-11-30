-- Prove2me | solution 1 for LateralTheory.E.LeafKumCut.prim_of_isAlgClosed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:27:01.508324+00:00
-- url     : https://prove2.me/submissions/8f1e12d4-4124-4275-bc55-cae1f46b2db5

import Definitions.hex_95.hex_03.Def_Development_EtaleCohomology_EtaleSheaves_H0TwistOverClosedField
import Definitions.hex_ee.hex_5a.Def_Development_EtaleCohomology_EtaleSheaves_LeafKumCut

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4
open LateralTheory LateralTheory.E LateralTheory.E.LeafKumCut
namespace LateralTheory.E.LeafKumCut
theorem _root_.solution (q : ℕ) [NeZero q] (k : Type) [Field k] [IsAlgClosed k] (hq : IsUnit (q : k)) :
    Nonempty (Prim q k) := by
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic q k)
    (ne_of_gt (Polynomial.degree_cyclotomic_pos q k (NeZero.pos q)))
  refine ⟨⟨ζ, hq, ?_⟩⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
  exact hζ
end LateralTheory.E.LeafKumCut
