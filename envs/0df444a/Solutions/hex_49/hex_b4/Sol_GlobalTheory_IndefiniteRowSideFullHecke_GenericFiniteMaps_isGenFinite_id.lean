-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.GenericFiniteMaps.isGenFinite_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T09:31:12.24268+00:00
-- url     : https://prove2.me/submissions/ac1b1589-6beb-4478-934f-7ea16387c461

import Mathlib
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_e2.hex_34.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GenericFiniteMaps

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (toMod)
open GlobalTheory.VB
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.GenericFiniteMaps
variable {k : Type} [Field k] {T : Scheme.{0}} [Algebra k Γ(T, ⊤)] {E F : T.Modules} {r : ℕ}
variable [IsIntegral T]
namespace GlobalTheory.IndefiniteRowSideFullHecke.GenericFiniteMaps
theorem _root_.solution : IsGenFinite (𝟙 T) 1 := by
  refine ⟨inferInstance, one_pos, ?_⟩
  letI := ((𝟙 T : T ⟶ T).stalkMap (genericPoint T)).hom.toAlgebra
  exact Module.finrank_of_bijective_algebraMap
    (ConcreteCategory.bijective_of_isIso ((𝟙 T : T ⟶ T).stalkMap (genericPoint T)))
end GlobalTheory.IndefiniteRowSideFullHecke.GenericFiniteMaps
