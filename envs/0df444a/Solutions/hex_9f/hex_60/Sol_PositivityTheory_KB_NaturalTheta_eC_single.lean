-- Prove2me | solution 1 for PositivityTheory.KB.NaturalTheta.eC_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:01:48.065142+00:00
-- url     : https://prove2.me/submissions/1ccf333b-4bcb-43d7-9633-9064bdb48e5f

import Definitions.hex_85.hex_6e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ActLPos
import Definitions.hex_a8.hex_64.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CycleBoundaryInjectivity_Chains

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.NaturalTheta
variable (G : Type) [Group G]
omit [Group G]
namespace PositivityTheory.KB.NaturalTheta
theorem _root_.solution (n : ℕ) (r : ℝ) (g : Fin n → G) (a : ℤ) :
    eC G n (r ⊗ₜ Finsupp.single g a) = Finsupp.single g ((a : ℝ) * r) := by
  letI := Classical.decEq (Fin n → G)
  ext i
  rw [eC, TensorProduct.finsuppScalarRight_apply_tmul_apply, zsmul_eq_mul]
  by_cases h : g = i
  · subst h; simp
  · simp [h]
end PositivityTheory.KB.NaturalTheta
