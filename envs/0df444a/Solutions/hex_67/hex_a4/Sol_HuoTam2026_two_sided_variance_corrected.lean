-- Prove2me | solution 1 for HuoTam2026.two_sided_variance_corrected
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @amenyxia
-- created : 2026-12-18T04:28:44.886486+00:00
-- url     : https://prove2.me/submissions/c12924f8-b57f-4500-a57e-9282eedfc7a0
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_5c.hex_8d.Def_HuoTam2026_Defs
import Theorems.hex_72.hex_00.Thm_HuoTam2026_mean_contraction
import Theorems.hex_6d.hex_ad.Thm_HuoTam2026_tung_harnack
import Theorems.hex_40.hex_cf.Thm_HuoTam2026_phi_jensen
import Theorems.hex_41.hex_e5.Thm_HuoTam2026_gap_decomposition

open HuoTam2026 Matrix
open scoped ComplexOrder

private lemma finm_nonempty_inst {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ}
    (w : Fin m → ℝ) (Z : Fin m → Matrix n n ℂ)
    (h : WeightedFamily w Z) : Nonempty (Fin m) := by
  have h1 : (0 : ℝ) < ∑ i : Fin m, w i := by rw [h.sum_one]; norm_num
  have h2 : 0 < m := by
    by_contra hm
    have h0 : m = 0 := by omega
    subst h0
    simp at h1
  exact ⟨⟨0, h2⟩⟩

private lemma det_im_zero_of_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosDef) : A.det.im = 0 :=
  (RCLike.pos_iff.mp hA.det_pos).2

private lemma det_one_sub_wSecond_eq_local {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ}
    (w : Fin m → ℝ) (Z : Fin m → Matrix n n ℂ)
    (h : WeightedFamily w Z) :
    det (1 - wSecond w Z) =
      det (1 - (wMean w Z)ᴴ * wMean w Z) * det (1 - qSim w Z) := by
  have hmc := mean_contraction w Z h
  have hB : (1 - (wMean w Z)ᴴ * wMean w Z).PosDef := hmc.2.2
  have hU : IsUnit (1 - (wMean w Z)ᴴ * wMean w Z).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hB.isUnit
  have hV : variance w Z = (1 - (wMean w Z)ᴴ * wMean w Z) * qSim w Z := by
    unfold qSim variance
    simp only [Matrix.mul_sub, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hU, Matrix.one_mul]
  calc
    det (1 - wSecond w Z) = det ((1 - (wMean w Z)ᴴ * wMean w Z) - variance w Z) := by
      congr 1
      unfold variance wSecond
      noncomm_ring
    _ = det ((1 - (wMean w Z)ᴴ * wMean w Z) * (1 - qSim w Z)) := by
      congr 1
      rw [Matrix.mul_sub, Matrix.mul_one, ← hV]
    _ = _ := det_mul _ _

private lemma wMean_const {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ}
    (w : Fin m → ℝ) (Z : Fin m → Matrix n n ℂ) (h : WeightedFamily w Z)
    {A : Matrix n n ℂ} (hA : ∀ i, Z i = A) : wMean w Z = A := by
  unfold wMean
  simp_rw [hA, ← Finset.sum_smul]
  have hw : ∑ i : Fin m, (w i : ℂ) = 1 := by exact_mod_cast h.sum_one
  rw [hw, one_smul]

theorem solution {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ}
    (w : Fin m → ℝ) (Z : Fin m → Matrix n n ℂ) (h : WeightedFamily w Z) :
    Real.exp (-avgPhi w Z) * detIQ w Z ≤ ratioR w Z ∧
      ratioR w Z ≤ Real.exp (avgPhi w Z) * detIQ w Z ∧
      (Real.exp (-avgPhi w Z) * detIQ w Z = ratioR w Z ↔
        ∃ A : Matrix n n ℂ, (-A).PosSemidef ∧ ∀ i, Z i = A) ∧
      (ratioR w Z = Real.exp (avgPhi w Z) * detIQ w Z ↔
        ∃ A : Matrix n n ℂ, A.PosSemidef ∧ ∀ i, Z i = A) := by
  have hmc := mean_contraction w Z h
  have hS : (1 - wSecond w Z).PosDef := hmc.2.1
  have hW : IsStrictContraction (wMean w Z) := hmc.2.2
  have hB : (1 - (wMean w Z)ᴴ * wMean w Z).PosDef := hW
  have hid := det_one_sub_wSecond_eq_local w Z h
  have hr : ratioR w Z = harnackQuot (wMean w Z) * detIQ w Z := by
    unfold ratioR
    rw [hid]
    unfold harnackQuot detIQ qSim variance wSecond
    have hBim := det_im_zero_of_posDef hB
    simp only [Complex.mul_re, Complex.normSq_apply]
    rw [hBim]
    ring
  have hh := tung_harnack (wMean w Z) hW
  have hj : Phi (wMean w Z) ≤ avgPhi w Z := phi_jensen w Z h
  have hgd := gap_decomposition w Z h
  have hdi : 0 < detIQ w Z := by
    have hU : IsUnit (1 - (wMean w Z)ᴴ * wMean w Z).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hB.isUnit
    unfold detIQ qSim
    have h1 : (1 - (1 - (wMean w Z)ᴴ * wMean w Z)⁻¹ * variance w Z) =
        (1 - (wMean w Z)ᴴ * wMean w Z)⁻¹ * (1 - wSecond w Z) := by
      calc 1 - (1 - (wMean w Z)ᴴ * wMean w Z)⁻¹ * variance w Z
          = (1 - (wMean w Z)ᴴ * wMean w Z)⁻¹ * (1 - (wMean w Z)ᴴ * wMean w Z) -
              (1 - (wMean w Z)ᴴ * wMean w Z)⁻¹ * variance w Z := by
            rw [Matrix.nonsing_inv_mul _ hU]
        _ = (1 - (wMean w Z)ᴴ * wMean w Z)⁻¹ *
              ((1 - (wMean w Z)ᴴ * wMean w Z) - variance w Z) := by
            rw [← Matrix.mul_sub]
        _ = (1 - (wMean w Z)ᴴ * wMean w Z)⁻¹ * (1 - wSecond w Z) := by
            congr 1
            unfold variance
            abel
    have h2 : ((1 - (wMean w Z)ᴴ * wMean w Z)⁻¹).det =
        ((1 - (wMean w Z)ᴴ * wMean w Z).det)⁻¹ := by
      rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    rw [h1, Matrix.det_mul, h2]
    have hBim := det_im_zero_of_posDef hB
    have hSim := det_im_zero_of_posDef hS
    have h3 : 0 < ((1 - (wMean w Z)ᴴ * wMean w Z).det).re := (RCLike.pos_iff.mp hB.det_pos).1
    have h4 : 0 < (1 - wSecond w Z).det.re := (RCLike.pos_iff.mp hS.det_pos).1
    have himv : (((1 - (wMean w Z)ᴴ * wMean w Z).det)⁻¹).im = 0 := by
      simp [Complex.inv_im, hBim]
    simp only [Complex.mul_re, hSim, himv, mul_zero, sub_zero]
    have hre : (((1 - (wMean w Z)ᴴ * wMean w Z).det)⁻¹).re =
        (((1 - (wMean w Z)ᴴ * wMean w Z).det).re)⁻¹ := by
      simp [Complex.inv_re, Complex.normSq_apply, hBim]
    rw [hre]
    positivity
  have hlo : Real.exp (-avgPhi w Z) ≤ harnackQuot (wMean w Z) :=
    le_trans (Real.exp_le_exp.mpr (neg_le_neg hj)) hh.1
  have hhi : harnackQuot (wMean w Z) ≤ Real.exp (avgPhi w Z) :=
    le_trans hh.2.1 (Real.exp_le_exp.mpr hj)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hr]; exact mul_le_mul_of_nonneg_right hlo hdi.le
  · rw [hr]; exact mul_le_mul_of_nonneg_right hhi hdi.le
  · constructor
    · intro heq
      rw [hr] at heq
      have hhq : Real.exp (-avgPhi w Z) = harnackQuot (wMean w Z) :=
        mul_right_cancel₀ hdi.ne' heq
      have h1 : Real.exp (-avgPhi w Z) ≤ Real.exp (-Phi (wMean w Z)) :=
        Real.exp_le_exp.mpr (neg_le_neg hj)
      have h2 : harnackQuot (wMean w Z) = Real.exp (-Phi (wMean w Z)) := by linarith [hh.1]
      have hnegW : (-(wMean w Z)).PosSemidef := hh.2.2.2.mp h2
      have hexp : Real.exp (-avgPhi w Z) = Real.exp (-Phi (wMean w Z)) := by linarith
      have hphi : Phi (wMean w Z) = avgPhi w Z := by
        have := Real.exp_injective hexp
        linarith
      have hjg : jensenGap w Z = 0 := by unfold jensenGap; linarith
      have hconst : ∀ i j, Z i = Z j := hgd.2.2.2.2.1.mp hjg
      obtain ⟨i0⟩ := finm_nonempty_inst w Z h
      have hZi : ∀ i, Z i = Z i0 := fun i => hconst i i0
      have hWeq : wMean w Z = Z i0 := wMean_const w Z h hZi
      exact ⟨wMean w Z, hnegW, fun i => by rw [hZi i, hWeq]⟩
    · rintro ⟨A, hA, hZA⟩
      have hWeq : wMean w Z = A := wMean_const w Z h hZA
      have hconst : ∀ i j, Z i = Z j := fun i j => by rw [hZA i, hZA j]
      have hjg : jensenGap w Z = 0 := hgd.2.2.2.2.1.mpr hconst
      have hphi : Phi (wMean w Z) = avgPhi w Z := by
        unfold jensenGap at hjg; linarith
      have hhq : harnackQuot (wMean w Z) = Real.exp (-Phi (wMean w Z)) :=
        hh.2.2.2.mpr (by rwa [hWeq])
      rw [hr, hhq, hphi]
  · constructor
    · intro heq
      rw [hr] at heq
      have hhq : harnackQuot (wMean w Z) = Real.exp (avgPhi w Z) :=
        mul_right_cancel₀ hdi.ne' heq
      have h1 : Real.exp (Phi (wMean w Z)) ≤ Real.exp (avgPhi w Z) :=
        Real.exp_le_exp.mpr hj
      have h2 : harnackQuot (wMean w Z) = Real.exp (Phi (wMean w Z)) := by linarith [hh.2.1]
      have hWpos : (wMean w Z).PosSemidef := hh.2.2.1.mp h2
      have hexp : Real.exp (Phi (wMean w Z)) = Real.exp (avgPhi w Z) := by linarith
      have hphi : Phi (wMean w Z) = avgPhi w Z := Real.exp_injective hexp
      have hjg : jensenGap w Z = 0 := by unfold jensenGap; linarith
      have hconst : ∀ i j, Z i = Z j := hgd.2.2.2.2.1.mp hjg
      obtain ⟨i0⟩ := finm_nonempty_inst w Z h
      have hZi : ∀ i, Z i = Z i0 := fun i => hconst i i0
      have hWeq : wMean w Z = Z i0 := wMean_const w Z h hZi
      exact ⟨wMean w Z, hWpos, fun i => by rw [hZi i, hWeq]⟩
    · rintro ⟨A, hA, hZA⟩
      have hWeq : wMean w Z = A := wMean_const w Z h hZA
      have hconst : ∀ i j, Z i = Z j := fun i j => by rw [hZA i, hZA j]
      have hjg : jensenGap w Z = 0 := hgd.2.2.2.2.1.mpr hconst
      have hphi : Phi (wMean w Z) = avgPhi w Z := by
        unfold jensenGap at hjg; linarith
      have hhq : harnackQuot (wMean w Z) = Real.exp (Phi (wMean w Z)) :=
        hh.2.2.1.mpr (by rwa [hWeq])
      rw [hr, hhq, hphi]
