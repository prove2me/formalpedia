-- Prove2me | solution 1 for Formalism.MainNotions.G.ColumnFamilies.polynomialProjectors_commute_nested
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T08:57:35.526362+00:00
-- url     : https://prove2.me/submissions/f500feed-fc9f-4dea-b2f4-04e0e2c55d37

import Definitions.hex_20.hex_47.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_GlOperatorsFormRepresentation
import Definitions.hex_d0.hex_9a.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_LiePolarizationDerEqZeroOfDisjoint
import Definitions.hex_af.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_SubProjectorProductMemStrict
import Definitions.hex_85.hex_cb.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_DominantOfIsHighestWeightVectorPolynomial
import Theorems.hex_56.hex_93.Thm_Formalism_MainNotions_G_ColumnFamilies_glOperatorsEmbedded_commute_decomposition
import Theorems.hex_93.hex_dd.Thm_Formalism_MainNotions_G_ColumnFamilies_glOperatorsEmbedded_preserves_isotypic_of_subset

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
theorem _root_.solution : ProjectorsCommuteNested := by
  intro F _ _ N m k LL S S' e _ hSS pr pr' sys sys' a b
  rcases hSS with h | h
  · exact glOperatorsEmbedded_commute_decomposition LL S S' e e pr pr' sys sys' (fun c d mu x hx => glOperatorsEmbedded_preserves_isotypic_of_subset LL S S' h e c d mu x hx) a b
  · exact (glOperatorsEmbedded_commute_decomposition LL S' S e e pr' pr sys' sys (fun c d mu x hx => glOperatorsEmbedded_preserves_isotypic_of_subset LL S' S h e c d mu x hx) b a).symm
end Formalism.MainNotions.G.ColumnFamilies
