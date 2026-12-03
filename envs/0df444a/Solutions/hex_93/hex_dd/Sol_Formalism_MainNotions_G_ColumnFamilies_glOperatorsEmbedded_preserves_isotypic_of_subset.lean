-- Prove2me | solution 1 for Formalism.MainNotions.G.ColumnFamilies.glOperatorsEmbedded_preserves_isotypic_of_subset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T05:34:53.944141+00:00
-- url     : https://prove2.me/submissions/344452a0-123a-44aa-8348-beea20fb8b99

import Definitions.hex_20.hex_47.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_GlOperatorsFormRepresentation
import Definitions.hex_d0.hex_9a.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_LiePolarizationDerEqZeroOfDisjoint
import Definitions.hex_af.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_SubProjectorProductMemStrict
import Definitions.hex_85.hex_cb.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_DominantOfIsHighestWeightVectorPolynomial
import Theorems.hex_0b.hex_c0.Thm_Formalism_MainNotions_G_ColumnFamilies_glOperatorsEmbedded_commute_of_disjoint
import Theorems.hex_83.hex_13.Thm_Formalism_MainNotions_G_ColumnFamilies_glOperatorsEmbedded_union_split
import Theorems.hex_66.hex_fb.Thm_Formalism_MainNotions_G_Joints_isoSub_map_of_comm
import Theorems.hex_07.hex_61.Thm_Formalism_MainNotions_G_Joints_isoSub_stab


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
theorem _root_.solution {F : Type} [Field F] {N m k : ℕ} (LL : Letters (Fin N)) (S S' : Set (Fin N)) (h : S ⊆ S')
    (e : Fin m → Fin k) (c d : Fin m) (mu : Fin m → ℤ) (x : MvPolynomial (Fin N × Fin k) F)
    (hx : x ∈ isoSub (glOpsE F LL S e) mu) : glOpsE F LL S' e c d x ∈ isoSub (glOpsE F LL S e) mu := by
  rw [glOperatorsEmbedded_union_split LL S S' e h c d x]
  refine Submodule.add_mem _ (isoSub_stab _ mu c d x hx) ?_
  exact isoSub_map_of_comm _ (glOpsE F LL (S' \ S) e c d)
    (fun a b y => glOperatorsEmbedded_commute_of_disjoint LL (S' \ S) S e e (Or.inl fun l hl => hl.2) c d a b y) mu x hx
end Formalism.MainNotions.G.ColumnFamilies
