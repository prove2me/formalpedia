-- Prove2me | solution 1 for GroundTheory.Automorphic.ratForm_ratSmul_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:45:29.376132+00:00
-- url     : https://prove2.me/submissions/7e2a19d0-f4dd-4991-9603-e0cb6b9deb2b

import Mathlib
import Definitions.hex_bc.hex_da.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_AdelicLattice
import Definitions.hex_e8.hex_0a.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_GramReduction
import Definitions.hex_25.hex_ff.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_IsIntegralVecCoordsOfRatCoordsSingle
import Theorems.hex_d9.hex_ad.Thm_GroundTheory_Automorphic_ratForm_smul_left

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
variable (H : Matrix ι ι E)
variable {H}
omit [DecidableEq ι]
namespace GroundTheory.Automorphic
theorem _root_.solution (θ : K) (q : ℚ) (x y : ι → K ⊗[K] E) :
    ratForm H θ ((q : K) • x) y = q * ratForm H θ x y := by
  rw [ratForm_smul_left, mul_assoc, ← Rat.smul_def, map_smul, smul_eq_mul]
  rfl
end GroundTheory.Automorphic
