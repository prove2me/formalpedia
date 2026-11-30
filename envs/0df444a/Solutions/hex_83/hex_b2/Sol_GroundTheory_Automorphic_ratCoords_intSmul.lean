-- Prove2me | solution 1 for GroundTheory.Automorphic.ratCoords_intSmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:41:24.847708+00:00
-- url     : https://prove2.me/submissions/2a7615f9-c594-4de3-ad67-b3e02bf7a20f

import Mathlib
import Definitions.hex_bc.hex_da.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_AdelicLattice
import Definitions.hex_e8.hex_0a.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_GramReduction
import Definitions.hex_25.hex_ff.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_IsIntegralVecCoordsOfRatCoordsSingle
import Theorems.hex_b6.hex_4f.Thm_GroundTheory_Automorphic_ratCoords_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open Module Matrix TensorProduct NumberField NumberField.InfinitePlace
variable {K : Type*} [Field K] [NumberField K]
variable {E : Type*} [CommRing E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {κ : Type*} [Fintype κ] (b : Basis κ K E)
omit [Algebra.IsQuadraticExtension K E] [Fintype ι] [DecidableEq ι] [Fintype κ]
namespace GroundTheory.Automorphic
theorem _root_.solution (m : ℤ) (x : ι → K ⊗[K] E) :
    ratCoords b ((m : K) • x) = (m : ℚ) • ratCoords b x := by
  rw [← ratCoords_smul, Rat.cast_intCast]
end GroundTheory.Automorphic
