-- Prove2me | solution 1 for Formalism.MainNotions.G.ColumnFamilies.polynomialHighestWeight_dominant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:00:50.335749+00:00
-- url     : https://prove2.me/submissions/878b9f7c-1e8a-4306-b2eb-60c2f05d6993

import Definitions.hex_20.hex_47.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_GlOperatorsFormRepresentation
import Definitions.hex_d0.hex_9a.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_LiePolarizationDerEqZeroOfDisjoint
import Definitions.hex_af.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_SubProjectorProductMemStrict
import Definitions.hex_85.hex_cb.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_DominantOfIsHighestWeightVectorPolynomial
import Theorems.hex_27.hex_98.Thm_Formalism_MainNotions_G_ColumnFamilies_dominant_of_isHighestWeightVector_polynomial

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
theorem _root_.solution (D : Formalism.BasicNotions.D7) : IsotypicZeroOfNonDominant := by
  intro F _ _ N m k LL S e he a ha
  rw [isoSub, Submodule.span_eq_bot]
  rintro x ⟨u, _, v, hv, rfl⟩
  exact absurd (dominant_of_isHighestWeightVector_polynomial LL S e D he a v hv) ha
end Formalism.MainNotions.G.ColumnFamilies
