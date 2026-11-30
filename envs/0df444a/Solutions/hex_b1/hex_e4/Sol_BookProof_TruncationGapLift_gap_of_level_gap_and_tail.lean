-- Prove2me | solution 1 for BookProof.TruncationGapLift.gap_of_level_gap_and_tail
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-17T01:28:32.469487+00:00
-- url     : https://prove2.me/submissions/d7b5ae8c-da07-4a8e-ae0b-71c7dfba05b3

-- Generated from ChapterTruncationGapLift.lean — solution of BookProof.TruncationGapLift.gap_of_level_gap_and_tail
import Mathlib
import Definitions.hex_c0.hex_30.Def_ChapterTruncationGapLift
import Theorems.hex_cb.hex_3f.Thm_BookProof_TruncationGapLift_norm_add_sq_of_galerkin_tail
import Theorems.hex_9c.hex_1f.Thm_BookProof_TruncationGapLift_exists_galerkin_tail_decomp
import Theorems.hex_18.hex_a5.Thm_BookProof_TruncationGapLift_quadForm_add_of_symmetricOn
import Theorems.hex_ae.hex_3e.Thm_BookProof_HermiteGalerkin_galerkinSpan_le_finiteModeDomain
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_09.hex_60.Def_ChapterBandEnclosure
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
import Definitions.hex_3e.hex_5c.Def_ChapterFockOneParticleGap
import Definitions.hex_a7.hex_a1.Def_ChapterFockNumberPreservingGap
import Definitions.hex_d1.hex_58.Def_ChapterFockInteractionStability
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Definitions.hex_97.hex_57.Def_ChapterYangMillsFockGapChain
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_f5.hex_26.Def_ChapterHermiteGalerkinFriedrichs
open BookProof.TruncationGapLift



noncomputable section


open BookProof.FarisLavine BookProof.HermiteGalerkin BookProof.BandEnclosure
open BookProof.FockSecondQuantization BookProof.FockOneParticleGap
open BookProof.FockNumberPreservingGap BookProof.FockInteractionStability
open BookProof.YangMillsHermite BookProof.HermiteProductCore
open BookProof.YangMillsFriedrichs BookProof.YangMillsFockGapChain
open BookProof.HermiteGalerkin

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
variable {D : Submodule ℂ F}

set_option maxHeartbeats 1000000 in
theorem solution (b : HilbertBasis ℕ ℂ F)
    (H : finiteModeDomain b →ₗ[ℂ] F) (hsym : SymmetricOn _ H) {m : ℕ} {mu eps : ℝ}
    (heps : 0 ≤ eps)
    (htrunc : ∀ x : finiteModeDomain b, (x : F) ∈ galerkinSpan b m →
      mu * ‖(x : F)‖ ^ 2 ≤ quadForm H x)
    (htail : ∀ w : finiteModeDomain b, (w : F) ∈ tailSpan b m →
      mu * ‖(w : F)‖ ^ 2 ≤ quadForm H w)
    (hcoup : ∀ x w : finiteModeDomain b, (x : F) ∈ galerkinSpan b m →
      (w : F) ∈ tailSpan b m →
      |(inner ℂ (x : F) (H w) : ℂ).re| ≤ eps * ‖(x : F)‖ * ‖(w : F)‖)
    (v : finiteModeDomain b) : (mu - eps) * ‖(v : F)‖ ^ 2 ≤ quadForm H v := by

  obtain ⟨x, hx, w, hw, hxw⟩ := exists_galerkin_tail_decomp b m v.2
  let X : finiteModeDomain b := ⟨x, galerkinSpan_le_finiteModeDomain b m hx⟩
  let W : finiteModeDomain b := ⟨w, tailSpan_le_finiteModeDomain b m hw⟩
  have hXc : (X : F) = x := rfl
  have hWc : (W : F) = w := rfl
  have hv : v = X + W := Subtype.ext (by simpa [hXc, hWc] using hxw)
  have hqv : quadForm H v
      = quadForm H X + quadForm H W + 2 * (inner ℂ (X : F) (H W) : ℂ).re := by
    rw [hv]; exact quadForm_add_of_symmetricOn H hsym X W
  have hnorm : ‖(v : F)‖ ^ 2 = ‖x‖ ^ 2 + ‖w‖ ^ 2 := by
    rw [hxw]; exact norm_add_sq_of_galerkin_tail b hx hw
  have h1 : mu * ‖x‖ ^ 2 ≤ quadForm H X := htrunc X hx
  have h2 : mu * ‖w‖ ^ 2 ≤ quadForm H W := htail W hw
  have h3 : |(inner ℂ (X : F) (H W) : ℂ).re| ≤ eps * ‖x‖ * ‖w‖ := hcoup X W hx hw
  have hcross : -(eps * ‖x‖ * ‖w‖) ≤ (inner ℂ (X : F) (H W) : ℂ).re := (abs_le.mp h3).1
  have hsq : 0 ≤ eps * (‖x‖ - ‖w‖) ^ 2 := mul_nonneg heps (sq_nonneg _)
  rw [hqv, hnorm]
  nlinarith [hsq, hcross, h1, h2]
