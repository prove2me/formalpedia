-- Prove2me | solution 1 for exists_eigen_gap_below_two_pi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:23:56.193396+00:00
-- url     : https://prove2.me/submissions/1776779c-a2d2-4353-ad39-9e306731818f

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_2d.hex_11.Thm_IsAdmissiblePath_lintegral_posTrace_lt_top
public import Theorems.hex_e8.hex_bb.Thm_lower_eigenvalues_card_le
public import Theorems.hex_67.hex_99.Thm_exp_mul_I_injOn_Ico
public import Theorems.hex_27.hex_32.Thm_inner_eq_zero_of_eigen_unitary

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Module Set Metric Filter Topology Complex MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
theorem _root_.solution {b : ℝ} {U : ℝ → E →L[ℂ] E} (hU : IsAdmissiblePath b U)
    {t : ℝ} (ht : t ∈ Icc 0 b) :
    ∃ α₁ < 2 * Real.pi, ∀ θ ∈ Ioo α₁ (2 * Real.pi), ∀ x : E,
      U t x = exp (θ * I) • x → x = 0 := by
  classical
  by_contra H
  push_neg at H
  choose! g hg v hv hv0 using H
  -- a strictly increasing sequence of eigenphases in `(π, 2π)`
  set θs : ℕ → ℝ := fun n => Nat.rec (g Real.pi) (fun _ θ => g θ) n with hθs
  have hθs0 : θs 0 = g Real.pi := rfl
  have hθsS : ∀ n, θs (n + 1) = g (θs n) := fun n => rfl
  have hmem : ∀ n, θs n ∈ Ioo Real.pi (2 * Real.pi) ∧
      ∃ x : E, x ≠ 0 ∧ U t x = exp (θs n * I) • x := by
    intro n
    induction n with
    | zero =>
      have h := hg Real.pi (by linarith [Real.pi_pos])
      exact ⟨h, v Real.pi, hv0 _ (by linarith [Real.pi_pos]), hv _ (by linarith [Real.pi_pos])⟩
    | succ n ih =>
      rw [hθsS]
      have h := hg (θs n) ih.1.2
      exact ⟨⟨ih.1.1.trans h.1, h.2⟩, v (θs n), hv0 _ ih.1.2, hv _ ih.1.2⟩
  have hmono : StrictMono θs := strictMono_nat_of_lt_succ fun n => by
    rw [hθsS]; exact (hg (θs n) (hmem n).1.2).1
  choose w hw0 hw using fun n => (hmem n).2
  -- normalized eigenvectors are orthonormal
  set u : ℕ → E := fun n => ((‖w n‖ : ℂ)⁻¹) • w n with hu
  have hun : ∀ n, ‖u n‖ = 1 := fun n => by
    rw [hu, norm_smul, norm_inv, Complex.norm_real, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (hw0 n))]
  have hueig : ∀ n, U t (u n) = exp (θs n * I) • u n := fun n => by
    rw [hu, map_smul, hw, smul_comm]
  have huo : Orthonormal ℂ u := by
    refine ⟨hun, fun i j hij => ?_⟩
    refine inner_eq_zero_of_eigen_unitary (hU.unitary t ht) (by
      rw [Complex.norm_exp_ofReal_mul_I]) ?_ (hueig i) (hueig j)
    intro hexp
    have hI : ∀ n, θs n ∈ Ico Real.pi (Real.pi + 2 * Real.pi) := fun n =>
      ⟨(hmem n).1.1.le, by linarith [(hmem n).1.2, Real.pi_pos]⟩
    exact hij (hmono.injective (exp_mul_I_injOn_Ico Real.pi (hI i) (hI j) hexp))
  -- contradiction with `lower_eigenvalues_card_le`
  have hB := hU.lintegral_posTrace_lt_top
  set B := ∫⁻ s in Icc 0 b, posTrace (generator U b s) with hBdef
  obtain ⟨p, hp⟩ := exists_nat_gt (B.toReal / Real.pi)
  have hle := lower_eigenvalues_card_le hU ht (fun j : Fin p => u j)
    (huo.comp _ (Fin.val_injective)) (fun j => θs j) (fun j => (hmem j).1) (fun j => hueig j)
  have := (ENNReal.ofReal_le_iff_le_toReal hB.ne).1 hle
  rw [div_lt_iff₀ Real.pi_pos] at hp
  linarith
