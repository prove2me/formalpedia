-- Prove2me | solution 1 for QEC.Coding.HighDimensionalExpander.CartwrightSteger.card_indexGeneratorFinset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-11T18:25:39.354104+00:00
-- url     : https://prove2.me/submissions/ca4dfded-86eb-40f7-a603-a31379c6dfa9

import Definitions.hex_f9.hex_52.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_Arithmetic_PrasadSpecialization
import Definitions.hex_0e.hex_1d.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_Order_Reduction
import Definitions.hex_98.hex_c1.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_Building_ApartmentCompletion
import Definitions.hex_30.hex_11.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_Building_BuildingQuotient
import Definitions.hex_97.hex_e2.Def_QEC_Coding_HighDimensionalExpander_Combinatorics_CayleyClique
import Definitions.hex_a4.hex_bb.Def_QEC_Coding_HighDimensionalExpander_Combinatorics_SimplicialChain
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Definitions.hex_f6.hex_5c.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_Building_QuotientComplex
import Theorems.hex_70.hex_e0.Thm_QEC_Coding_HighDimensionalExpander_CartwrightSteger_bundledIndexGenerator_injective

set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.HighDimensionalExpander QEC.Coding.HighDimensionalExpander.CartwrightSteger
open Finset
namespace QEC.Coding.HighDimensionalExpander.CartwrightSteger
theorem _root_.solution
    (P : BasePrime) (r : Rank) (level : Nat) :
    (indexGeneratorFinset P r level).card =
      Fintype.card (ConstantProjectiveClass P r) := by
  rw [indexGeneratorFinset,
    Finset.card_image_of_injective _
      (bundledIndexGenerator_injective P r level),
    Finset.card_univ]
end QEC.Coding.HighDimensionalExpander.CartwrightSteger
