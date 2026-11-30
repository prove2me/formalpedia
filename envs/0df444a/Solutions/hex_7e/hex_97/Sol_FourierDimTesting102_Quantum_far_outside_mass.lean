-- Prove2me | solution 1 for FourierDimTesting102.Quantum.far_outside_mass
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:30:47.792602+00:00
-- url     : https://prove2.me/submissions/7a0e8b03-c30f-4c88-95d6-d3459bb8902e

import Theorems.hex_60.hex_3b.Thm_FourierDimTesting102_Quantum_projection_coset_average
import Theorems.hex_9e.hex_be.Thm_FourierDimTesting102_Quantum_Supplement_fourier_support_iff_periodic

namespace FourierDimTesting102.Quantum
namespace F32

open QAlgorithms Classical

theorem coeff_eq {n : ℕ} (f : BoolFn n) (s : V n) :
    coeff f s = ((2 : ℝ) ^ n)⁻¹ * ∑ x, toSign f x * chi s x := rfl

theorem sum_mul_chi {n : ℕ} (f : BoolFn n) (s : V n) :
    ∑ x, toSign f x * chi s x = 2 ^ n * coeff f s := by
  rw [coeff_eq, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

theorem toSign_sq {n : ℕ} (f : BoolFn n) (x : V n) : toSign f x * toSign f x = 1 := by
  unfold toSign signOf; split_ifs <;> norm_num

theorem abs_toSign {n : ℕ} (f : BoolFn n) (x : V n) : |toSign f x| = 1 := by
  unfold toSign signOf; split_ifs <;> norm_num

theorem sum_toSign_mul_proj {n : ℕ} (U : Submodule (ZMod 2) (V n)) (f : BoolFn n) :
    ∑ x, toSign f x * proj U f x = 2 ^ n * wtIn f U := by
  unfold proj wtIn
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  have : ∑ x, toSign f x * (coeff f s * chi s x) = coeff f s * ∑ x, toSign f x * chi s x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  rw [this, sum_mul_chi]
  ring

theorem chi_perp {n : ℕ} {U : Submodule (ZMod 2) (V n)} {s h : V n} (hs : s ∈ U)
    (hh : h ∈ perp U) : chi s h = 1 := by
  have h0 : s ⬝ᵥ h = 0 := hh s hs
  simp [chi, h0]

theorem proj_periodic {n : ℕ} (U : Submodule (ZMod 2) (V n)) (f : BoolFn n) :
    ∀ h ∈ perp U, ∀ x, proj U f (x + h) = proj U f x := by
  intro h hh x
  unfold proj
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [chi_add_right, chi_perp (Finset.mem_filter.mp hs).2 hh, mul_one]

theorem abs_proj_le {n : ℕ} (U : Submodule (ZMod 2) (V n)) (f : BoolFn n) (x : V n) :
    |proj U f x| ≤ 1 := by
  rw [projection_coset_average]
  unfold cosetAverage
  set S := Finset.univ.filter (fun h => h ∈ perp U)
  have hS : 0 < (S.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨0, by simp [S, (perp U).zero_mem]⟩
  rw [abs_mul, abs_inv, abs_of_pos hS, inv_mul_le_iff₀ hS, mul_one]
  calc |∑ h ∈ S, toSign f (x + h)| ≤ ∑ h ∈ S, |toSign f (x + h)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ h ∈ S, (1 : ℝ) := Finset.sum_congr rfl fun h _ => abs_toSign f _
    _ = S.card := by simp

theorem sum_toSign_mul_periodic {n : ℕ} (U : Submodule (ZMod 2) (V n)) (f : BoolFn n)
    (φ : V n → ℝ) (hφ : ∀ h ∈ perp U, ∀ x, φ (x + h) = φ x) :
    ∑ x, toSign f x * φ x = ∑ x, proj U f x * φ x := by
  simp_rw [projection_coset_average]
  unfold cosetAverage
  set S := Finset.univ.filter (fun h => h ∈ perp U)
  have hS : (S.card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr ⟨0, by simp [S, (perp U).zero_mem]⟩).ne'
  have key : ∀ h ∈ S, ∑ x, toSign f (x + h) * φ x = ∑ x, toSign f x * φ x := by
    intro h hh
    have hh' : h ∈ perp U := (Finset.mem_filter.mp hh).2
    calc ∑ x, toSign f (x + h) * φ x = ∑ x, toSign f (x + h) * φ (x + h) :=
          Finset.sum_congr rfl fun x _ => by rw [hφ h hh' x]
      _ = ∑ x, toSign f x * φ x :=
          Equiv.sum_comp (Equiv.addRight h) (fun x => toSign f x * φ x)
  symm
  calc ∑ x, ((S.card : ℝ)⁻¹ * ∑ h ∈ S, toSign f (x + h)) * φ x
      = (S.card : ℝ)⁻¹ * ∑ h ∈ S, ∑ x, toSign f (x + h) * φ x := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [mul_assoc, Finset.sum_mul]
    _ = (S.card : ℝ)⁻¹ * ∑ h ∈ S, ∑ x, toSign f x * φ x := by
        rw [Finset.sum_congr rfl key]
    _ = ∑ x, toSign f x * φ x := by
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hS, one_mul]

theorem mem_perp_top {n : ℕ} (h : V n) : h ∈ perp (⊤ : Submodule (ZMod 2) (V n)) ↔ h = 0 := by
  constructor
  · intro hh
    ext i
    have := hh (Pi.single i 1) trivial
    simpa [single_dotProduct] using this
  · rintro rfl; exact (perp ⊤).zero_mem

theorem cosetAverage_top {n : ℕ} (f : BoolFn n) (x : V n) :
    cosetAverage ⊤ f x = toSign f x := by
  unfold cosetAverage
  simp [mem_perp_top, Finset.filter_eq']

theorem parseval {n : ℕ} (f : BoolFn n) : wtIn f ⊤ = 1 := by
  have h := sum_toSign_mul_proj ⊤ f
  simp_rw [projection_coset_average, cosetAverage_top, toSign_sq] at h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at h
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  push_cast at h
  exact (mul_left_cancel₀ h2 (h.symm.trans (mul_one _).symm))

theorem wtIn_add_wtOut {n : ℕ} (U : Submodule (ZMod 2) (V n)) (f : BoolFn n) :
    wtIn f U + wtOut f U = 1 := by
  rw [← parseval f]
  unfold wtIn wtOut
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : s ∈ U <;> simp [hs]

theorem sign_disagree (a b : Bool) :
    1 - signOf a * signOf b = if a ≠ b then 2 else 0 := by
  cases a <;> cases b <;> simp [signOf] <;> norm_num

theorem main {n : ℕ} (U : Submodule (ZMod 2) (V n)) (f : BoolFn n) :
    2 * deltaU U f ≤ wtOut f U := by
  set P := proj U f with hP
  let g : BoolFn n := fun x => decide (P x < 0)
  have hgCU : g ∈ CU U := (Supplement.fourier_support_iff_periodic U g).mpr fun h hh x => by
    simp only [g, P, proj_periodic U f h hh x]
  have hδ : deltaU U f ≤ boolDist f g := by
    refine csInf_le ⟨0, ?_⟩ ⟨g, hgCU, rfl⟩
    rintro _ ⟨g', -, rfl⟩; unfold boolDist; positivity
  have hσ : ∀ x, toSign g x = if P x < 0 then -1 else 1 := by
    intro x; by_cases h : P x < 0 <;> simp [toSign, signOf, g, h]
  have hσper : ∀ h ∈ perp U, ∀ x, toSign g (x + h) = toSign g x := by
    intro h hh x; rw [hσ, hσ, hP, proj_periodic U f h hh x]
  have h1 : ∑ x, toSign f x * toSign g x = ∑ x, |P x| := by
    rw [sum_toSign_mul_periodic U f _ hσper]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hσ]
    split_ifs with h
    · rw [abs_of_neg h]; ring
    · rw [abs_of_nonneg (not_lt.mp h)]; ring
  have h2 : ∑ x, P x * P x ≤ ∑ x, |P x| := Finset.sum_le_sum fun x _ => by
    have := abs_proj_le U f x
    have h0 := abs_nonneg (P x)
    rw [← abs_mul_abs_self (P x)]
    nlinarith
  have h3 : ∑ x, P x * P x = 2 ^ n * wtIn f U := by
    rw [← sum_toSign_mul_periodic U f P (proj_periodic U f)]
    exact sum_toSign_mul_proj U f
  have h4 := wtIn_add_wtOut U f
  have hcard : (Finset.univ : Finset (V n)).card = 2 ^ n := by
    simp [Finset.card_univ, ZMod.card]
  have h5 : 2 * ((Finset.univ.filter fun x => f x ≠ g x).card : ℝ) =
      (2 : ℝ) ^ n - ∑ x, toSign f x * toSign g x := by
    have : ∑ x, (1 - toSign f x * toSign g x) =
        ∑ x, (if f x ≠ g x then (2 : ℝ) else 0) :=
      Finset.sum_congr rfl fun x _ => sign_disagree (f x) (g x)
    rw [Finset.sum_sub_distrib, ← Finset.sum_filter] at this
    simp only [Finset.sum_const, hcard, nsmul_eq_mul, mul_one] at this
    push_cast at this
    linarith
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hfin : 2 * boolDist f g ≤ wtOut f U := by
    unfold boolDist
    rw [mul_div_assoc', div_le_iff₀ h2n, h5]
    nlinarith
  linarith

end F32
end FourierDimTesting102.Quantum

open FourierDimTesting102.Quantum in
theorem solution {n k : ℕ} {ε : ℝ} (f : BoolFn n)
    (hfar : ε ≤ distToSet f (Dk n k)) (U : Submodule (ZMod 2) (V n))
    (hU : Module.finrank (ZMod 2) U ≤ k) :
    2 * ε ≤ wtOut f U := by
  have hsub : CU U ⊆ Dk n k := fun g hg =>
    le_trans (Submodule.finrank_mono (Submodule.span_le.mpr hg)) hU
  obtain ⟨g, hg, hgd⟩ := exists_boolDist_eq_distToSet f (CU_nonempty U)
  have hle : distToSet f (Dk n k) ≤ deltaU U f := by
    unfold deltaU
    rw [← hgd]
    refine csInf_le ⟨0, ?_⟩ ⟨g, hsub hg, rfl⟩
    rintro _ ⟨g', -, rfl⟩; unfold boolDist; positivity
  have := FourierDimTesting102.Quantum.F32.main U f
  linarith
