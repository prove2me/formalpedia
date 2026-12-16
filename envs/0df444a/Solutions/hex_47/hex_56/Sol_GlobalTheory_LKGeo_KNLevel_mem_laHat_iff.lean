-- Prove2me | solution 1 for GlobalTheory.LKGeo.KNLevel.mem_laHat_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T08:44:57.602739+00:00
-- url     : https://prove2.me/submissions/fe803670-10f4-4f43-bafb-080c4bbcd8d0

import Mathlib
import Definitions.hex_6f.hex_f0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Classify
import Definitions.hex_e8.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_T2SpaceTensorRatFiniteAlgebraModuleTopology
import Definitions.hex_76.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLevelEqKN
import Theorems.hex_81.hex_17.Thm_GlobalTheory_LKGeo_KNLevel_repr_isIntAf
import Theorems.hex_1c.hex_0c.Thm_GlobalTheory_LKGeo_KNLevel_mem_laHat_of_repr
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField Matrix IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.DiscreteGroups.LocalClassField
open GlobalTheory GlobalTheory.AV GlobalTheory.AV.AbVar GlobalTheory.PDivGroup GlobalTheory.Dieu GlobalTheory.UPel.HT GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKGeo
open scoped TensorProduct
open scoped Classical
open scoped RestrictedProduct
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LKGeo GlobalTheory.LKGeo.KNLevel
variable {p : ℕ} [Fact p.Prime] {D : Datum p} {κ : Type} [Fintype κ] [DecidableEq κ]
namespace GlobalTheory.LKGeo.KNLevel
theorem _root_.solution (b : Module.Basis κ ℤ D.La) (u : AfP p ⊗[ℚ] VQ D) :
    u ∈ LaHat D ↔ ∀ i, IsIntAf ((bA b).repr u i) :=
  ⟨fun h i => repr_isIntAf b u h i, mem_laHat_of_repr b u⟩
end GlobalTheory.LKGeo.KNLevel
