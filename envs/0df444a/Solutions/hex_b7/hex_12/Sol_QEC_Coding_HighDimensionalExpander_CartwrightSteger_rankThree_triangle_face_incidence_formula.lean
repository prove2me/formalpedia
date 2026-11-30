-- Prove2me | solution 1 for QEC.Coding.HighDimensionalExpander.CartwrightSteger.rankThree_triangle_face_incidence_formula
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-12T04:03:01.189758+00:00
-- url     : https://prove2.me/submissions/1c79fe82-4488-4acb-8acc-0d2acc416d42

import Definitions.hex_f9.hex_52.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_Arithmetic_PrasadSpecialization
import Definitions.hex_0e.hex_1d.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_Order_Reduction
import Definitions.hex_98.hex_c1.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_Building_ApartmentCompletion
import Definitions.hex_30.hex_11.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_Building_BuildingQuotient
import Definitions.hex_97.hex_e2.Def_QEC_Coding_HighDimensionalExpander_Combinatorics_CayleyClique
import Definitions.hex_a4.hex_bb.Def_QEC_Coding_HighDimensionalExpander_Combinatorics_SimplicialChain
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Definitions.hex_f6.hex_5c.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_Building_QuotientComplex
import Theorems.hex_31.hex_ec.Thm_QEC_Coding_HighDimensionalExpander_CartwrightSteger_cayley_face_incidence_formula

set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.HighDimensionalExpander QEC.Coding.HighDimensionalExpander.CartwrightSteger
open Finset
namespace QEC.Coding.HighDimensionalExpander.CartwrightSteger
theorem _root_.solution
    (P : BasePrime) (level : Nat) :
    3 * Fintype.card
        (SimplicialChain.Face (lsvTwoDimensionalQuotient P level) 3) =
      Fintype.card (IndexFiniteGroup P .three level) *
        Fintype.card
          {σ : SimplicialChain.Face
              (lsvTwoDimensionalQuotient P level) 3 //
            1 ∈ σ.vertices} := by
  exact cayley_face_incidence_formula
    (indexColoredGeneratorFinset P .three level :
      Set (IndexFiniteGroup P .three level)) 3
end QEC.Coding.HighDimensionalExpander.CartwrightSteger
