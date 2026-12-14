-- Prove2me | solution 1 for SutterCapApprox.claim_F_1
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:18:13.984319+00:00
-- url     : https://prove2.me/submissions/42b33a95-7741-4656-bf06-0aad8e9dc008

import Definitions.hex_2d.hex_da.Def_SuperaddPerm_QuantumBasics
import Definitions.hex_f7.hex_1f.Def_ShadowTomography_QuantumLB_vnEntropy
import Definitions.hex_f5.hex_95.Def_WildeQIT_EntBreaking_IsQuantumChannel
import Definitions.hex_99.hex_7b.Def_SutterCapApprox_Basic
import Definitions.hex_73.hex_02.Def_SutterCapApprox_Continuous
import Definitions.hex_95.hex_ae.Def_SutterCapApprox_HolevoEncoder

open SutterCapApprox

set_option autoImplicit false

private lemma change_mul {K : Type*} [NormedField K] {a b c d : K}
    (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) :
    ‖a * c - b * d‖ ≤ ‖a - b‖ + ‖c - d‖ := by
  rw [show a * c - b * d = (a - b) * c + b * (c - d) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) hc)
    (mul_le_of_le_one_left (norm_nonneg _) hb)

private noncomputable def sinPrefix {n : ℕ} (x : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∏ i ∈ Finset.range k, Real.sin (coordAt x i)

private lemma sinPrefix_bound {n : ℕ} (x : Fin n → ℝ) (k : ℕ) : ‖sinPrefix x k‖ ≤ 1 := by
  rw [sinPrefix, norm_prod]
  refine Finset.prod_le_one (fun _ _ => norm_nonneg _) ?_
  intro i _
  rw [Real.norm_eq_abs]
  exact Real.abs_sin_le_one _

private lemma sinPrefix_change {n : ℕ} (x y : Fin n → ℝ) (k : ℕ) :
    ‖sinPrefix x k - sinPrefix y k‖ ≤
      ∑ i ∈ Finset.range k, |coordAt x i - coordAt y i| := by
  induction k with
  | zero => simp [sinPrefix]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    simp only [sinPrefix, Finset.prod_range_succ]
    refine (change_mul (sinPrefix_bound y k) ?_).trans (add_le_add ih ?_)
    · rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _
    · rw [Real.norm_eq_abs]; exact Real.abs_sin_sub_sin_le _ _

private lemma prefix_le_total {n k : ℕ} (x y : Fin n → ℝ) (hk : k ≤ n) :
    ∑ i ∈ Finset.range k, |coordAt x i - coordAt y i| ≤ ∑ i, |x i - y i| := by
  calc
    _ ≤ ∑ i ∈ Finset.range n, |coordAt x i - coordAt y i| :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk) (fun _ _ _ => abs_nonneg _)
    _ = _ := by
      rw [← Fin.sum_univ_eq_sum_range]
      simp [coordAt]

private noncomputable def amplitude {N : ℕ} (j : Fin N) (x : Fin (N - 1) → ℝ) : ℝ :=
  sinPrefix x j * (if j.val + 1 < N then Real.cos (coordAt x j) else 1)

private lemma amplitude_bound {N : ℕ} (j : Fin N) (x : Fin (N - 1) → ℝ) :
    ‖amplitude j x‖ ≤ 1 := by
  rw [amplitude, norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (sinPrefix_bound x j)).trans ?_
  split
  · rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _
  · exact norm_one.le

private lemma amplitude_change {N : ℕ} (j : Fin N) (x y : Fin (N - 1) → ℝ) :
    ‖amplitude j x - amplitude j y‖ ≤ ∑ i, |x i - y i| := by
  by_cases h : j.val + 1 < N
  · simp only [amplitude, if_pos h]
    refine le_trans ?_ (prefix_le_total (k := j.val + 1) x y (by omega))
    rw [Finset.sum_range_succ]
    refine (change_mul (sinPrefix_bound y j) ?_).trans (add_le_add (sinPrefix_change x y j) ?_)
    · rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _
    · rw [Real.norm_eq_abs]; exact Real.abs_cos_sub_cos_le _ _
  · simp only [amplitude, if_neg h, mul_one]
    exact (sinPrefix_change x y j).trans (prefix_le_total x y (by omega))

private noncomputable def phase (j : ℕ) (x : ℝ) : ℂ :=
  if j = 0 then 1 else Complex.exp (Complex.I * (x : ℂ))

private lemma phase_bound (j : ℕ) (x : ℝ) : ‖phase j x‖ ≤ 1 := by
  unfold phase
  split
  · exact norm_one.le
  · exact (Complex.norm_exp_I_mul_ofReal x).le

private lemma phase_change (j : ℕ) (x y : ℝ) : ‖phase j x - phase j y‖ ≤ |x - y| := by
  by_cases h : j = 0
  · simp [phase, h]
  simp only [phase, if_neg h]
  calc
    _ = ‖(Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) - 1) *
          Complex.exp (Complex.I * (y : ℂ))‖ := by
      rw [sub_mul, one_mul, ← Complex.exp_add, ← mul_add, ← Complex.ofReal_add, sub_add_cancel]
    _ ≤ _ := by
      rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, ← Real.norm_eq_abs]
      exact Real.norm_exp_I_mul_ofReal_sub_one_le

theorem solution {N : ℕ} (hN : 2 ≤ N) :
    ∀ r1 ∈ encR N, ∀ r2 ∈ encR N, l1C (encV N r1 - encV N r2) ≤ (N : ℝ) * l1P (r1 - r2) := by
  intro r1 _ r2 _
  unfold l1C
  calc
    _ ≤ ∑ _j : Fin N, l1P (r1 - r2) := by
      refine Finset.sum_le_sum ?_
      intro j _
      have hj : j.val - 1 < N - 1 := by omega
      let i : Fin (N - 1) := ⟨j.val - 1, hj⟩
      have coord (x : Fin (N - 1) → ℝ) : coordAt x (j.val - 1) = x i := dif_pos hj
      change ‖(amplitude j r1.1 : ℂ) * phase j (coordAt r1.2 (j.val - 1)) -
          (amplitude j r2.1 : ℂ) * phase j (coordAt r2.2 (j.val - 1))‖ ≤
        (∑ k, |r1.1 k - r2.1 k|) + ∑ k, |r1.2 k - r2.2 k|
      rw [coord, coord]
      refine (change_mul ?_ (phase_bound j (r1.2 i))).trans (add_le_add ?_ ?_)
      · rw [Complex.norm_real]; exact amplitude_bound j _
      · rw [← Complex.ofReal_sub, Complex.norm_real]; exact amplitude_change j _ _
      · exact (phase_change j (r1.2 i) (r2.2 i)).trans
          (Finset.single_le_sum (f := fun k => |r1.2 k - r2.2 k|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
    _ = _ := by simp
