-- Prove2me | solution 1 for GroundTheory.Automorphic.hermTrace_smul_smul_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:14:36.438678+00:00
-- url     : https://prove2.me/submissions/9caf9553-7522-494d-b6aa-83cba9070b27

import Mathlib
import Definitions.hex_83.hex_75.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_Reconstruction
import Definitions.hex_64.hex_fc.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_Finiteness
import Theorems.hex_42.hex_39.Thm_GroundTheory_Automorphic_hermPair_smul_smul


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
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι E}
variable {κ : Type*} [Fintype κ] (b : Basis κ K E)
omit [NumberField K] [DecidableEq ι]
namespace GroundTheory.Automorphic
theorem _root_.solution {z : K ⊗[K] E} {n : K}
    (hz : conjBase K E K z * z = algebraMap K (K ⊗[K] E) n) (x : ι → K ⊗[K] E) :
    hermTrace K H K (z • x) (z • x) = n * hermTrace K H K x x := by
  rw [hermTrace, hermPair_smul_smul, hz, ← Algebra.smul_def, map_smul, smul_eq_mul]
  rfl
end GroundTheory.Automorphic
