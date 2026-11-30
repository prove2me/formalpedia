-- Prove2me | solution 1 for GlobalTheory.T.cm_type_host_aut_permutation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:57:31.720538+00:00
-- url     : https://prove2.me/submissions/5c913578-2d4d-4b2d-bef8-bce4be2617fe

import Mathlib
import Definitions.hex_30.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CmTypeHostAutPermutation
import Definitions.hex_37.hex_50.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_AdelicGroupAlgebraActionInjective
import Definitions.hex_03.hex_1c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHTFormOver
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_60.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CmTypeHostAutPermutationStatement
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_f5.hex_ad.Thm_GlobalTheory_CompanionTheory_Ar_Label_automorphism_permutes_labels


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (l : Level H) (c : Coeff l) (g : HostAut H), ∃ π : CMType H ≃ CMType H, (∀ τ, (π τ).1 = τ.1.comp g.σ.toRingHom) ∧ ∀ s, labelEmb c (Sum.map π π s) = (labelEmb c s).comp g.s.toRingHom := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Label.automorphism_permutes_labels | exact GlobalTheory.CompanionTheory.Ar.Label.automorphism_permutes_labels | (intros; apply GlobalTheory.CompanionTheory.Ar.Label.automorphism_permutes_labels <;> assumption)
end _root_.GlobalTheory.T
