-- Prove2me | solution 1 for Formalism.MainNotions.G.ColumnFamilies.productBasis_mem_multihomogeneous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:07:44.133643+00:00
-- url     : https://prove2.me/submissions/7639999a-b0d5-4df6-884b-fdf207f85a77

import Definitions.hex_20.hex_47.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_GlOperatorsFormRepresentation
import Definitions.hex_d0.hex_9a.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_LiePolarizationDerEqZeroOfDisjoint
import Definitions.hex_bb.hex_d7.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_StandardPathBasisAnyRing
import Definitions.hex_59.hex_1c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_RenameMulRenameMemSpanProductBasis
import Theorems.hex_5c.hex_da.Thm_Formalism_MainNotions_G_ColumnFamilies_rename_mul_rename_mem_multihomogeneous
import Theorems.hex_35.hex_31.Thm_Formalism_MainNotions_G_ColumnFamilies_standardWord_mem_multihomogeneous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.G.Joints Formalism.MainNotions.LemmaBAlt
namespace Formalism.MainNotions.G.ColumnFamilies
theorem _root_.solution (R : Type) [CommRing R] (N r K : ℕ) (LL : Letters (Fin N)) (B : Fin N → ℕ)
    (x : PIdx r K LL B) : pvec R r K LL B x ∈ Pol R (r + K) B := by
  obtain ⟨b', b'', hb, ⟨P1, h1⟩, ⟨P2, h2⟩⟩ := x.2.1
  unfold pvec PsiPl PsiTan
  refine rename_mul_rename_mem_multihomogeneous hb ?_ ?_
  · rw [← h1]
    exact standardWord_mem_multihomogeneous R P1 _ (h1 ▸ x.2.2.1)
  · rw [← h2]
    exact standardWord_mem_multihomogeneous R P2 _ (h2 ▸ x.2.2.2)
end Formalism.MainNotions.G.ColumnFamilies
