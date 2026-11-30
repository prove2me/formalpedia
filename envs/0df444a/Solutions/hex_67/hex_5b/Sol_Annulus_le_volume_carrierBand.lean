-- Prove2me | solution 1 for Annulus.le_volume_carrierBand
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:23:36.037386+00:00
-- url     : https://prove2.me/submissions/ac4648c1-c076-4654-87a1-7868a574e88b

module
public import Definitions.hex_cd.hex_67.Def_PlanksLean_Overlap_Cells
public import Definitions.hex_f8.hex_7d.Def_PlanksLean_Overlap_Carrier
public import Theorems.hex_21.hex_3a.Thm_Annulus_sigma_sq
public import Theorems.hex_b7.hex_25.Thm_Annulus_abs_sigma
public import Theorems.hex_fd.hex_e5.Thm_Annulus_J_smul_J
public import Theorems.hex_22.hex_ce.Thm_Annulus_kRho_pos
public import Theorems.hex_b5.hex_c0.Thm_Annulus_le_volume_of_frame_rect
public import Theorems.hex_44.hex_e5.Thm_Annulus_norm_neg_smul_J


set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
namespace Annulus
theorem _root_.solution (Q : Plank) {σ h : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ENNReal.ofReal (6 / 5 * kRho * h) ≤ volume (carrierBand Q σ h) := by
  have hρ := kRho_pos
  have hnn : inner ℝ Q.n Q.n = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, Q.norm_n]; norm_num
  have hJJ : inner ℝ (J Q.n) (J Q.n) = (1 : ℝ) := by rw [inner_J_J, hnn]
  have h' := le_volume_of_frame_rect (c := Q.mid • Q.n) (norm_neg_smul_J hσ Q.norm_n)
    (S := carrierBand Q σ h) (a := -(3 / 5 * kRho)) (b := 3 / 5 * kRho) (a' := 0) (b' := h)
    (by linarith) (fun p hp1 hp2 => by
      simp only [frame, J_smul_J]
      have e1 : inner ℝ (Q.mid • Q.n + p.1 • -σ • J Q.n + p.2 • σ • Q.n) (J Q.n) =
          -σ * p.1 := by
        simp only [inner_add_left, inner_smul_left, inner_self_J, hJJ,
          RCLike.conj_to_real]
        ring
      have e2 : inner ℝ (Q.mid • Q.n + p.1 • -σ • J Q.n + p.2 • σ • Q.n) Q.n - Q.mid =
          σ * p.2 := by
        simp only [inner_add_left, inner_smul_left, inner_J_self, hnn,
          RCLike.conj_to_real]
        ring
      refine ⟨?_, ?_, ?_⟩
      · rw [e1, abs_mul, abs_neg, abs_sigma hσ, one_mul, abs_le]
        exact ⟨hp1.1, hp1.2⟩
      · rw [e2, ← mul_assoc, sigma_sq hσ, one_mul]; exact hp2.1
      · rw [e2, ← mul_assoc, sigma_sq hσ, one_mul]; exact hp2.2)
  refine le_trans (le_of_eq ?_) h'
  congr 1; ring
end Annulus
