-- Prove2me | solution 1 for Auto.nrm4_sq_le_capFamily
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:36:37.573616+00:00
-- url     : https://prove2.me/submissions/b6319113-0f4f-42da-a073-355bb6af330b

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ
public import Theorems.hex_bc.hex_6b.Thm_Auto_orderedSuperorthogonal_of_coneSector
public import Theorems.hex_ec.hex_48.Thm_Auto_extraCancellation_of_capSector
public import Theorems.hex_c9.hex_ec.Thm_Auto_capSector_subset_coneSector
public import Theorems.hex_5b.hex_25.Thm_Auto_psiScaled_apply
public import Theorems.hex_e0.hex_5b.Thm_Auto_psiL1_nonneg
public import Theorems.hex_58.hex_0a.Thm_Auto_integral_bigU_mul_conj_bigU_eq_zero
public import Theorems.hex_bc.hex_48.Thm_Auto_sum_bigU_eq_bigUfull
public import Theorems.hex_4f.hex_d8.Thm_Auto_bigH_eq_two_re_bigUfull
public import Theorems.hex_d3.hex_20.Thm_Auto_integral_normSq_sum_bigU_le
public import Theorems.hex_4f.hex_bc.Thm_Auto_integrable_normSq_sum_bigU
public import Theorems.hex_e7.hex_79.Thm_Auto_e_zero
public import Theorems.hex_66.hex_f5.Thm_Auto_nrm2_le_of_sq_le
public import Theorems.hex_81.hex_9d.Thm_Auto_nrm4_sq_le_nrm2_bigH
public import Theorems.hex_4b.hex_4e.Thm_Auto_symForm_self
attribute [local simp] Auto.e_zero
attribute [local simp] Auto.symForm_self


attribute [local simp] Auto.psiScaled_apply

set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open EuclideanSpace
open SchwartzMap FourierTransform MeasureTheory
open scoped Pointwise SchwartzMap ComplexConjugate
namespace Auto
theorem _root_.solution {M : ℕ} {w : ℝ} (hw : 0 < w) {c : Fin M → ℝ}
    (hc : ∀ i j : Fin M, c j - c i = 11 * w * (((j : ℤ) - (i : ℤ) : ℤ) : ℝ))
    (f : Fin M → 𝓢(EuclideanSpace ℝ (Fin 3), ℂ))
    (hsupp : ∀ m, Function.support
      (fun ξ : EuclideanSpace ℝ (Fin 3) ↦ (FourierTransform.fourier (f m)) ξ)
      ⊆ capSector w (capInterval w (c m)))
    {n : ℕ} (hMn : (M : ℝ) ≤ 2 ^ n) :
    nrm4 (volume : Measure (EuclideanSpace ℝ (Fin 3))) (fun x ↦ ∑ m, f m x) ^ 2
      ≤ (1 + 4 * psiL1 * Real.sqrt (7 * ((n : ℝ) + 1)))
          * nrmS (volume : Measure (EuclideanSpace ℝ (Fin 3))) (fun m x ↦ f m x) ^ 2 := by
  have hmem : ∀ m : Fin M, MemLp (fun x ↦ f m x) 4
      (volume : Measure (EuclideanSpace ℝ (Fin 3))) := fun m ↦ (f m).memLp 4 _
  have hmono : ∀ i j : Fin M, i < j → 11 * w ≤ c j - c i := by
    intro i j hij
    have hlt : (i : ℕ) < (j : ℕ) := hij
    have hz : (1:ℤ) ≤ (j : ℤ) - (i : ℤ) := by omega
    have hr : (1:ℝ) ≤ (((j : ℤ) - (i : ℤ) : ℤ) : ℝ) := by exact_mod_cast hz
    rw [hc i j]
    nlinarith
  have hcone : ∀ m, Function.support
      (fun ξ : EuclideanSpace ℝ (Fin 3) ↦ (FourierTransform.fourier (f m)) ξ)
      ⊆ coneSector 1 w (capInterval w (c m)) :=
    fun m ↦ (hsupp m).trans (capSector_subset_coneSector _)
  have hgap : ∀ i j : Fin M, i < j →
      ∀ a ∈ capInterval w (c i), ∀ b ∈ capInterval w (c j), 2 * w ≤ b - a := by
    rintro i j hij a ⟨ha1, ha2⟩ b ⟨hb1, hb2⟩
    have := hmono i j hij
    linarith
  have h12 := orderedSuperorthogonal_of_coneSector (by norm_num : (0:ℝ) < 1) hw hgap f hcone
  have habs : ∀ i j : Fin M, i ≠ j → 11 * w ≤ |c i - c j| := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · have := hmono i j h
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have := hmono j i h
      rw [abs_of_nonneg (by linarith)]
      linarith
  have h29 := extraCancellation_of_capSector hw habs f hsupp
  have horth : ∀ s s' : ℕ, s + 4 ≤ s' →
      (∫ x, bigU (fun m x ↦ f m x) s x * conj (bigU (fun m x ↦ f m x) s' x)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 3)))) = 0 :=
    fun s s' h ↦ integral_bigU_mul_conj_bigU_eq_zero hw hc f hsupp h
  have hWsq := integral_normSq_sum_bigU_le h12 h29 (n + 1) horth
  push_cast at hWsq
  have hWint := integrable_normSq_sum_bigU hmem (n + 1)
  have hPnn : (0:ℝ) ≤ psiL1 := psiL1_nonneg
  have hSnn : (0:ℝ) ≤ nrmS (volume : Measure (EuclideanSpace ℝ (Fin 3)))
      (fun m x ↦ f m x) ^ 2 := sq_nonneg _
  have hBnn : (0:ℝ) ≤ 2 * psiL1 *
      nrmS (volume : Measure (EuclideanSpace ℝ (Fin 3))) (fun m x ↦ f m x) ^ 2 := by
    nlinarith
  have hHpt : ∀ x : EuclideanSpace ℝ (Fin 3),
      bigH (fun m x ↦ f m x) x
        = 2 * (∑ s ∈ Finset.range (n + 1), bigU (fun m x ↦ f m x) s x).re := by
    intro x
    rw [bigH_eq_two_re_bigUfull (fun m x ↦ f m x) x,
      ← sum_bigU_eq_bigUfull (fun m x ↦ f m x) hMn x]
  have hsqrt : Real.sqrt (7 * ((n : ℝ) + 1)) ^ 2 = 7 * ((n : ℝ) + 1) :=
    Real.sq_sqrt (by positivity)
  have hH : nrm2 (volume : Measure (EuclideanSpace ℝ (Fin 3))) (bigH (fun m x ↦ f m x))
      ≤ 2 * Real.sqrt (7 * ((n : ℝ) + 1)) *
          (2 * psiL1 * nrmS volume (fun m x ↦ f m x) ^ 2) := by
    refine nrm2_le_of_sq_le (by positivity) ?_
    have hbound : (∫ x, bigH (fun m x ↦ f m x) x ^ 2
          ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))))
        ≤ ∫ x, 4 * ‖∑ s ∈ Finset.range (n + 1), bigU (fun m x ↦ f m x) s x‖ ^ 2
            ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))) := by
      refine integral_mono_of_nonneg (ae_of_all _ fun x ↦ sq_nonneg _)
        (hWint.const_mul 4) (ae_of_all _ fun x ↦ ?_)
      simp only []
      rw [hHpt x]
      have hre := Complex.abs_re_le_norm
        (∑ s ∈ Finset.range (n + 1), bigU (fun m x ↦ f m x) s x)
      nlinarith [sq_abs (∑ s ∈ Finset.range (n + 1), bigU (fun m x ↦ f m x) s x).re,
        abs_nonneg (∑ s ∈ Finset.range (n + 1), bigU (fun m x ↦ f m x) s x).re,
        norm_nonneg (∑ s ∈ Finset.range (n + 1), bigU (fun m x ↦ f m x) s x)]
    calc (∫ x, bigH (fun m x ↦ f m x) x ^ 2
          ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))))
        ≤ ∫ x, 4 * ‖∑ s ∈ Finset.range (n + 1), bigU (fun m x ↦ f m x) s x‖ ^ 2
            ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))) := hbound
      _ = 4 * ∫ x, ‖∑ s ∈ Finset.range (n + 1), bigU (fun m x ↦ f m x) s x‖ ^ 2
            ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))) :=
          MeasureTheory.integral_const_mul _ _
      _ ≤ 4 * (7 * ((n : ℝ) + 1) *
            (2 * psiL1 * nrmS volume (fun m x ↦ f m x) ^ 2) ^ 2) := by linarith
      _ = (2 * Real.sqrt (7 * ((n : ℝ) + 1)) *
            (2 * psiL1 * nrmS volume (fun m x ↦ f m x) ^ 2)) ^ 2 := by
          have hexp : (2 * Real.sqrt (7 * ((n : ℝ) + 1)) *
              (2 * psiL1 * nrmS volume (fun m x ↦ f m x) ^ 2)) ^ 2
              = 4 * (Real.sqrt (7 * ((n : ℝ) + 1)) ^ 2) *
                (2 * psiL1 * nrmS volume (fun m x ↦ f m x) ^ 2) ^ 2 := by ring
          rw [hexp, hsqrt]
          ring
  have hstart := nrm4_sq_le_nrm2_bigH hmem
  calc nrm4 (volume : Measure (EuclideanSpace ℝ (Fin 3))) (fun x ↦ ∑ m, f m x) ^ 2
      ≤ nrmS volume (fun m x ↦ f m x) ^ 2
          + nrm2 volume (bigH (fun m x ↦ f m x)) := hstart
    _ ≤ nrmS volume (fun m x ↦ f m x) ^ 2
          + 2 * Real.sqrt (7 * ((n : ℝ) + 1)) *
            (2 * psiL1 * nrmS volume (fun m x ↦ f m x) ^ 2) := by linarith
    _ = (1 + 4 * psiL1 * Real.sqrt (7 * ((n : ℝ) + 1)))
          * nrmS volume (fun m x ↦ f m x) ^ 2 := by ring
end Auto
