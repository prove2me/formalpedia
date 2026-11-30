-- Prove2me | solution 1 for PositivityTheory.KB.BlockInvariants.trans_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:30:40.02394+00:00
-- url     : https://prove2.me/submissions/6e2865ce-8dd1-46a9-a2a7-593d0863810b

import Definitions.hex_e5.hex_19.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PadMHerm
import Definitions.hex_6e.hex_24.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_SimplexCompact
import Theorems.hex_73.hex_79.Thm_PositivityTheory_KB_BlockInvariants_sqrt_fac
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open NumberField Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
namespace PositivityTheory.KB.BlockInvariants
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
private theorem mat_actL_eq_conjTranspose_inv_mul_mul_inv (g : Gp L N) (h : HS L N) (w : InfinitePlace L) :
    mat (actL g h) w = ((g w : Matrix (Fin N) (Fin N) ℂ)⁻¹)ᴴ * mat h w * (g w : Matrix (Fin N) (Fin N) ℂ)⁻¹ := by
  simp [actL, actM, mat, mkHS]
  rfl
private theorem UpqT_mat_one' (w : InfinitePlace L) : mat (one L N).1 w = 1 := by
  simp [one, mat, mkHS]
  rfl
private theorem gl_coe_mul_coe_inv_eq_one (B : GL (Fin N) ℂ) :
    (B : Matrix (Fin N) (Fin N) ℂ) * (B : Matrix (Fin N) (Fin N) ℂ)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp B.isUnit)
end PositivityTheory.KB.BlockInvariants
end
end

set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.BlockInvariants
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
namespace PositivityTheory.KB.BlockInvariants
theorem _root_.solution {h : HS L N} (hh : h ∈ Pos L N) : ∃ g : Gp L N, actL g h = (one L N).1 := by
  simp only [Pos, Set.mem_setOf_eq] at hh
  choose B hB using fun w => sqrt_fac (hh w)
  refine ⟨B, HS_ext fun w => ?_⟩
  rw [mat_actL_eq_conjTranspose_inv_mul_mul_inv, UpqT_mat_one', hB w]
  calc _ = ((B w : Matrix (Fin N) (Fin N) ℂ) * (B w : Matrix (Fin N) (Fin N) ℂ)⁻¹)ᴴ *
        ((B w : Matrix (Fin N) (Fin N) ℂ) * (B w : Matrix (Fin N) (Fin N) ℂ)⁻¹) := by
          rw [Matrix.conjTranspose_mul]
          simp only [Matrix.mul_assoc]
    _ = 1 := by rw [gl_coe_mul_coe_inv_eq_one]; simp
end PositivityTheory.KB.BlockInvariants
