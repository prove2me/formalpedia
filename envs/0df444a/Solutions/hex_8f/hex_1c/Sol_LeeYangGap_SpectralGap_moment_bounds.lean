-- Prove2me | solution 1 for LeeYangGap.SpectralGap.moment_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:17:59.731416+00:00
-- url     : https://prove2.me/submissions/ccd41107-e2ca-4814-80fc-2da98962bbaa

import Mathlib
import Theorems.hex_0c.hex_eb.Thm_LeeYangGap_SpectralGap_gibbs_two_insertion_le
import Theorems.hex_11.hex_aa.Thm_LeeYangGap_SpectralGap_trace_three_insertion_le
import Theorems.hex_c3.hex_21.Thm_LeeYangGap_SpectralGap_trotter_moments_sym
import Theorems.hex_62.hex_8e.Thm_LeeYangGap_SpectralGap_field_basic
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder
set_option autoImplicit false
noncomputable section
open LeeYangGap.SpectralGap

namespace MBAux

lemma inv_mul_norm_le (Z a : ℂ) (c d : ℝ) (hd : 0 ≤ d) (hdc : d ≤ c) (ha : ‖a‖ ≤ d * Z.re) :
    ‖Z⁻¹ * a‖ ≤ c := by
  by_cases hZ : Z = 0
  · simp [hZ]; linarith
  · have hZp : 0 < ‖Z‖ := norm_pos_iff.mpr hZ
    rw [norm_mul, norm_inv, inv_mul_le_iff₀ hZp]
    calc ‖a‖ ≤ d * Z.re := ha
      _ ≤ d * ‖Z‖ := mul_le_mul_of_nonneg_left (Complex.re_le_norm Z) hd
      _ ≤ c * ‖Z‖ := mul_le_mul_of_nonneg_right hdc (norm_nonneg _)
      _ = ‖Z‖ * c := by ring

lemma div_norm_le (a Z : ℂ) (c d : ℝ) (hd : 0 ≤ d) (hdc : d ≤ c) (ha : ‖a‖ ≤ d * Z.re) :
    ‖a / Z‖ ≤ c := by
  rw [div_eq_inv_mul]; exact inv_mul_norm_le Z a c d hd hdc ha

lemma zProduct_norm_le {n : ℕ} (S : Finset (Fin n)) : ‖zProduct S‖ ≤ 1 := by
  unfold zProduct
  rw [Matrix.l2_opNorm_diagonal]
  refine pi_norm_le_iff_of_nonneg zero_le_one |>.mpr ?_
  intro x
  rw [norm_prod]
  apply Finset.prod_le_one (fun _ _ => norm_nonneg _)
  intro i _
  split_ifs <;> simp

lemma smul_exp_mul_exp {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Operator ι) (a b : ℂ) :
    mexp (a • H) * mexp (b • H) = mexp ((a + b) • H) := by
  unfold mexp
  rw [add_smul, Matrix.exp_add_of_commute]
  exact (Commute.refl H).smul_left a |>.smul_right b

lemma twoPoint_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (H A B : Operator ι) (β t : ℝ) :
    twoPoint H A B β t = (partition H β)⁻¹ *
      Matrix.trace (A * mexp ((-t : ℂ) • H) * B * mexp ((-(β - t) : ℂ) • H)) := by
  unfold twoPoint gibbs
  simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  congr 1
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    smul_exp_mul_exp]
  rw [show ((t : ℂ) + -(β : ℂ)) = -((β : ℂ) - t) by ring]
  rw [Matrix.trace_mul_comm,
    show A * mexp (-(t : ℂ) • H) * B * mexp (-((β : ℂ) - t) • H) =
      (A * mexp (-(t : ℂ) • H) * B) * mexp (-((β : ℂ) - t) • H) by rfl,
    Matrix.trace_mul_comm _ (mexp (-((β : ℂ) - t) • H))]
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm B]
  simp only [Matrix.mul_assoc]

lemma mean_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (H A : Operator ι) (β : ℝ) :
    mean H A β = (partition H β)⁻¹ * Matrix.trace (A * mexp ((-β : ℂ) • H)) := by
  unfold mean gibbs
  simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  rw [Matrix.trace_mul_comm]

lemma fieldSum_herm (n : ℕ) : (fieldSum n).IsHermitian := by
  have h1 := (field_basic ([] : System n) 1).1
  have h2 : fieldSum n = -(fieldHamiltonian ([] : System n) 1) := by
    simp [fieldHamiltonian, hamiltonian]
  rw [h2]; exact h1.neg

lemma layerL_isUnit {n : ℕ} (B : System n) (ε : ℝ) : IsUnit (layerL B ε) := by
  unfold layerL
  induction B with
  | nil => simp
  | cons b B ih =>
    rw [List.map_cons, List.prod_cons]
    exact (Matrix.isUnit_exp _).mul ih

lemma trotterSym_posDef {n : ℕ} (B : System n) (h ε : ℝ) : (trotterSym B h ε).PosDef := by
  set E := mexp ((ε * h / 2 : ℂ) • fieldSum n) with hE
  have hEh : E.IsHermitian := by
    apply Matrix.IsHermitian.exp
    have hc : star ((ε : ℂ) * h / 2) = (ε : ℂ) * h / 2 := by
      simp [Complex.conj_ofReal]
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_smul, hc, (fieldSum_herm n).eq]
  have hK : IsUnit (layerL B ε * E) := (layerL_isUnit B ε).mul (Matrix.isUnit_exp _)
  have hR : trotterSym B h ε = (layerL B ε * E)ᴴ * (layerL B ε * E) := by
    unfold trotterSym
    rw [Matrix.conjTranspose_mul, hEh.eq, ← hE]
    simp only [Matrix.mul_assoc]
  rw [hR]
  exact Matrix.PosDef.conjTranspose_mul_self _ (Matrix.mulVec_injective_iff_isUnit.mpr hK)

end MBAux

open MBAux in
theorem solution {n : ℕ} (hn : 0 < n) (B : System n) (hLY : IsLeeYang B)
    (h : ℝ) (hh : 0 < h) (β : ℝ) (hβ : 0 < β) (S : Finset (Fin n)) (hS : S.Nonempty) (M : ℕ) (hM : 1 ≤ M) :
    ‖mean (fieldHamiltonian B h) (zProduct S) β‖ ≤ 1 ∧
    (∀ t : ℝ, 0 ≤ t → t ≤ β →
      ‖twoPoint (fieldHamiltonian B h) (zProduct S) (zProduct S) β t‖ ≤ 1) ∧
    ‖trotterMomentOne B h β M S‖ ≤ 1 ∧
    (∀ k : ℕ, 1 ≤ k → k < M → ‖trotterMomentTwo B h β M S k‖ ≤ 1) := by
  have hH := (field_basic B h).1
  have hZ := zProduct_norm_le S
  have hZ0 : 0 ≤ ‖zProduct S‖ := norm_nonneg _
  have hone : ‖(1 : QOp n)‖ = 1 := norm_one
  have hP := trotterSym_posDef B h (stepSize β M)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mean_eq]
    have key := gibbs_two_insertion_le _ hH (zProduct S) 1 0 β le_rfl hβ.le
    simp only [Complex.ofReal_zero, neg_zero, zero_smul, sub_zero, hone,
      mul_one] at key
    unfold mexp at key
    rw [NormedSpace.exp_zero, Matrix.mul_one] at key
    exact inv_mul_norm_le _ _ 1 _ hZ0 hZ key
  · intro t ht htβ
    rw [twoPoint_eq]
    have key := gibbs_two_insertion_le _ hH (zProduct S) (zProduct S) t β ht htβ
    exact inv_mul_norm_le _ _ 1 _ (mul_nonneg hZ0 hZ0) (mul_le_one₀ hZ hZ0 hZ) key
  · rw [(trotter_moments_sym B h β M hM S 0 (Nat.zero_le _)).1]
    have key := trace_three_insertion_le _ hP (zProduct S) 1 1 M 0 0
    simp only [pow_zero, Matrix.mul_one, add_zero, hone, mul_one] at key
    exact div_norm_le _ _ 1 _ hZ0 hZ key
  · intro k hk hkM
    rw [(trotter_moments_sym B h β M hM S k hkM.le).2]
    have key := trace_three_insertion_le _ hP (zProduct S) (zProduct S) 1 k (M - k) 0
    simp only [pow_zero, Matrix.mul_one, add_zero, hone, mul_one,
      Nat.add_sub_cancel' hkM.le] at key
    exact div_norm_le _ _ 1 _ (mul_nonneg hZ0 hZ0) (mul_le_one₀ hZ hZ0 hZ) key
