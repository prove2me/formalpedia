-- Prove2me | solution 1 for GlobalTheory.TypeSum.Elliptic.exists_le_of_mem_filt
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:42:35.76197+00:00
-- url     : https://prove2.me/submissions/70dd539e-4f9c-4133-9fc5-63b87cb8c6d7

import Mathlib
import Definitions.hex_2d.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_InvSqrtTwo
import Definitions.hex_50.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHermitianJmBracket
import Definitions.hex_58.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EllipticEstimateWordLeOnePlusLaplacianPow
import Theorems.hex_ec.hex_36.Thm_GlobalTheory_TypeSum_Elliptic_exists_le_wordNorm
import Theorems.hex_6c.hex_04.Thm_GlobalTheory_TypeSum_Elliptic_wordNorm_le
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.TypeSum GlobalTheory.TypeSum.CasBasis GlobalTheory.LowTypeDetermined
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.TypeSum GlobalTheory.TypeSum.Elliptic
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {ι : Type} [Fintype ι]
variable {D : ι → Module.End ℂ V}
theorem solution (hsk : ∀ i x y, ⟪x, D i y⟫_ℂ = -⟪D i x, y⟫_ℂ)
    (hbr : ∀ i j, D i * D j - D j * D i ∈ Submodule.span ℂ (Set.range D)) {m : ℕ} {T : Module.End ℂ V}
    (hT : T ∈ filt D m) : ∃ C : ℝ, ∀ v, ‖T v‖ ≤ C * ‖(lap D ^ m) v‖ := by
  obtain ⟨a, ha, h1⟩ := exists_le_wordNorm hT
  obtain ⟨b, -, h2⟩ := wordNorm_le hsk hbr m
  exact ⟨a * b, fun v => (h1 v).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (h2 v) ha)⟩
