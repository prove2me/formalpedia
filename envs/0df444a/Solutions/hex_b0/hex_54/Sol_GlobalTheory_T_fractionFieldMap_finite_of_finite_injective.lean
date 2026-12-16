-- Prove2me | solution 1 for GlobalTheory.T.fractionFieldMap_finite_of_finite_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T14:22:38.733649+00:00
-- url     : https://prove2.me/submissions/b87e5bd3-dfbf-4f5d-817f-ce8b3663fd31

import Mathlib
import Definitions.hex_ae.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FractionFieldMapFiniteOfFiniteInjective
import Definitions.hex_d2.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FracMapAlgebraMap
import Definitions.hex_f0.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FractionFieldMapFiniteOfFiniteInjectiveStatement
import Theorems.hex_53.hex_12.Thm_GlobalTheory_Mum_GenDesc_fracMap_finite


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum GlobalTheory.Mum.GenDesc
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R R' : Type) [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] (ρ : R →+* R') (hρ : Function.Injective ρ), ρ.Finite → (fracMap ρ hρ).Finite := by
  first | exact @GlobalTheory.Mum.GenDesc.fracMap_finite | exact GlobalTheory.Mum.GenDesc.fracMap_finite | (intros; apply GlobalTheory.Mum.GenDesc.fracMap_finite <;> assumption)
end _root_.GlobalTheory.T
