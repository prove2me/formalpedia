-- Prove2me | solution 1 for Formalism.MainNotions.G.SymmetricFormBlocks.card_xiMons
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:34:22.554065+00:00
-- url     : https://prove2.me/submissions/84147b21-3886-476e-afcd-a84dc621d683

import Definitions.hex_f2.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestPlusOf
import Definitions.hex_a1.hex_79.Def_Formalism_PolynomialDimension_MultinomialDepth_PartnerM
import Definitions.hex_80.hex_75.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestRankLProved
import Theorems.hex_40.hex_73.Thm_Formalism_MainNotions_G_CountingStatementReduction_card_Ev


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset
variable (p : ℕ) [Fact p.Prime] {N r : ℕ} [NeZero r] (G : Formalism.GM.M.BlockData N)
namespace Formalism.MainNotions.G.SymmetricFormBlocks
theorem _root_.solution (n : ℕ) : (xiMons (r := r) G n).card ≤ dXi r n := by
  classical
  unfold xiMons
  refine (Finset.card_image_le).trans ?_
  rw [CountingStatementReduction.card_Ev]
  unfold dXi
  have hr : 1 ≤ r := Nat.one_le_iff_ne_zero.2 (NeZero.ne r)
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  have e1 : r' + 1 + n - 1 = n + r' := by omega
  have e2 : n + (r' + 1) - 1 = n + r' := by omega
  rw [e1, e2, Nat.add_sub_cancel, Nat.choose_symm_add]
end Formalism.MainNotions.G.SymmetricFormBlocks
