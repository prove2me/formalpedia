-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.expand_pow_zmod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:49:52.525496+00:00
-- url     : https://prove2.me/submissions/e8048f8a-b130-44b6-bd7f-412980d78876

import Definitions.hex_c5.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_ColumnWordReductionOfFour
import Definitions.hex_c6.hex_1d.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_FrobeniusReductionProduct
import Theorems.hex_fa.hex_5b.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_SuppIn_add
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
namespace Formalism.MainNotions.SelectionLemmas.Pf
theorem _root_.solution (p : ℕ) [Fact p.Prime] {σ : Type} (f : MvPolynomial σ (ZMod p)) (n : ℕ) :
    expand (p ^ n) f = f ^ (p ^ n) := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [expand_C, ← map_pow, ZMod.pow_card_pow]
  | add u v hu hv => rw [map_add, hu, hv, add_pow_char_pow]
  | mul_X q v h => rw [map_mul, h, expand_X, mul_pow]
end Formalism.MainNotions.SelectionLemmas.Pf
