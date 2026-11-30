-- Prove2me | solution 1 for QEC.Coding.HighDimensionalExpander.CartwrightSteger.image_buildingColoredGeneratorFinset_reduction
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-11T18:27:33.417081+00:00
-- url     : https://prove2.me/submissions/f595b8f2-c47f-407e-a0ae-2e8126338c5c

import Definitions.hex_f9.hex_52.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_Arithmetic_PrasadSpecialization
import Definitions.hex_0e.hex_1d.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_Order_Reduction
import Definitions.hex_98.hex_c1.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_Building_ApartmentCompletion
import Definitions.hex_30.hex_11.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_Building_BuildingQuotient
import Definitions.hex_97.hex_e2.Def_QEC_Coding_HighDimensionalExpander_Combinatorics_CayleyClique
import Definitions.hex_a4.hex_bb.Def_QEC_Coding_HighDimensionalExpander_Combinatorics_SimplicialChain
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Definitions.hex_f6.hex_5c.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_Building_QuotientComplex
import Theorems.hex_1b.hex_c8.Thm_QEC_Coding_HighDimensionalExpander_CartwrightSteger_image_buildingColorGeneratorFinset_reduction

set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.HighDimensionalExpander QEC.Coding.HighDimensionalExpander.CartwrightSteger
open Finset
namespace QEC.Coding.HighDimensionalExpander.CartwrightSteger
theorem _root_.solution
    (P : BasePrime) (r : Rank) (level : Nat) :
    (buildingColoredGeneratorFinset P r).image
        (buildingLatticeFiniteReduction P r level) =
      indexColoredGeneratorFinset P r level := by
  classical
  rw [buildingColoredGeneratorFinset, indexColoredGeneratorFinset,
    Finset.biUnion_image]
  apply Finset.biUnion_congr rfl
  intro k hk
  exact image_buildingColorGeneratorFinset_reduction P r level k
end QEC.Coding.HighDimensionalExpander.CartwrightSteger
