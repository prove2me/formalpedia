-- Prove2me | solution 1 for GroundTheory.Automorphic.AutomorphicForm.complexCompM_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T07:53:05.239303+00:00
-- url     : https://prove2.me/submissions/221d8782-3b94-45d4-8703-2b33261d1a0f

import Mathlib
import Definitions.hex_f2.hex_27.Def_GroundTheory_AutomorphicForms_L2LocalComponents_ArchPolar
import Definitions.hex_90.hex_b3.Def_GroundTheory_AutomorphicForms_L2LocalComponents_ArchHaar
import Definitions.hex_0b.hex_03.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity_CartanBasis
import Definitions.hex_28.hex_15.Def_GroundTheory_AutomorphicForms_L2LocalComponents_ArchBump
import Theorems.hex_99.hex_27.Thm_GroundTheory_Automorphic_AutomorphicForm_complexCompM_mem_unitaryGroup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace Matrix MeasureTheory Topology Filter
open scoped NumberField.AdeleRing ContDiff Manifold
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.AutomorphicForm
open scoped Classical
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.AutomorphicForm
theorem _root_.solution {k : archGroup K n} (hk : k ∈ archCompact K n)
    (v : {w : InfinitePlace K // IsComplex w}) :
    complexCompM v (((k⁻¹ : archGroup K n) : (ArchMatrix K n)ˣ) : ArchMatrix K n) =
      star (complexCompM v ((k : (ArchMatrix K n)ˣ) : ArchMatrix K n)) := by
  set U := complexCompM v ((k : (ArchMatrix K n)ˣ) : ArchMatrix K n)
  set U' := complexCompM v (((k⁻¹ : archGroup K n) : (ArchMatrix K n)ˣ) : ArchMatrix K n)
  have h1 : U * U' = 1 := by
    rw [← map_mul, ← Units.val_mul, ← Subgroup.coe_mul, mul_inv_cancel, Subgroup.coe_one, Units.val_one,
      map_one]
  have h2 : star U * U = 1 := mem_unitaryGroup_iff'.1 (complexCompM_mem_unitaryGroup hk v)
  calc U' = star U * U * U' := by rw [h2, Matrix.one_mul]
    _ = star U := by rw [Matrix.mul_assoc, h1, Matrix.mul_one]
end GroundTheory.Automorphic.AutomorphicForm
