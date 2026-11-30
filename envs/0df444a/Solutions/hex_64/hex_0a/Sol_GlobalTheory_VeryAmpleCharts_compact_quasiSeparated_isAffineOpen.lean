-- Prove2me | solution 1 for GlobalTheory.VeryAmpleCharts.compact_quasiSeparated_isAffineOpen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T04:51:28.814182+00:00
-- url     : https://prove2.me/submissions/f6e6fc5d-2575-4a1e-bf74-99e0c9ab0388

import Mathlib
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_57.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ExistsAwayFracOfMemHomLoc
import Definitions.hex_df.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeTotalComplexAcyclicOfSlicesInductionOnCard
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_d8.hex_93.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_VeryAmpleCompactQuasiSeparatedAffineCharts
import Theorems.hex_29.hex_f8.Thm_GlobalTheory_VeryAmpleCharts_isAffineOpen_biInf_nonzeroLocus
import Theorems.hex_60.hex_b8.Thm_GlobalTheory_VeryAmpleCharts_quasiSeparatedSpace_of_cover
import Theorems.hex_63.hex_de.Thm_GlobalTheory_VeryAmpleCharts_compactSpace_of_finite_cover

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry DirectSum TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbLaw
open GlobalTheory GlobalTheory.VeryAmpleCharts
variable {Y : Scheme.{0}} {H : LB Y}
namespace GlobalTheory.VeryAmpleCharts
theorem _root_.solution : ∀ (R : Type) [CommRing R] (Y : Scheme.{0}) (f : Y ⟶ Spec (CommRingCat.of R)) (H : LB Y) (m : ℕ) (s : Fin (m + 1) → LB.Sec H), H.IsLB → VeryAmpleBy f H s → CompactSpace Y ∧ QuasiSeparatedSpace Y ∧ ∀ I : Finset (Fin (m + 1)), I.Nonempty → IsAffineOpen (⨅ i ∈ I, nonzeroLocus (s i)) :=
  fun _ _ _ _ _ _ s hH hs =>
    ⟨compactSpace_of_finite_cover _ hs.1 fun i => (hs.2 i).1,
      quasiSeparatedSpace_of_cover hH s hs.1 fun i => (hs.2 i).1,
      isAffineOpen_biInf_nonzeroLocus hH s fun i => (hs.2 i).1⟩
end GlobalTheory.VeryAmpleCharts
