-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.GenericFiniteMaps.degCh2_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T09:30:17.558237+00:00
-- url     : https://prove2.me/submissions/3d4f8bcf-7e2c-46c7-aacc-14fca29159e3

import Mathlib
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_e2.hex_34.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GenericFiniteMaps
import Theorems.hex_43.hex_8b.Thm_GlobalTheory_VB_ActsThrough_dual
import Theorems.hex_e5.hex_db.Thm_GlobalTheory_VB_IsEquivariant_dual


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
theorem _root_.solution (φ : E ≅ F) : degCh2 k E = degCh2 k F := by
  have ψ : dual F ≅ dual E := (dualFunctor T).mapIso φ.op
  rw [degCh2, degCh2, chi_congr k φ, chi_congr k ψ, genRank_congr φ]
end GlobalTheory.IndefiniteRowSideFullHecke.GenericFiniteMaps
