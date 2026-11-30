-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.prefix_parity_first_moment
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:47:30.307326+00:00
-- url     : https://prove2.me/submissions/ee75e58d-be23-43a3-b2b5-737b638fda08

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic
import Theorems.hex_68.hex_9c.Thm_QuantumOnePCA369_PauliPCA_pauli_eq_tensor_XYZ
open Matrix
namespace QuantumOnePCA369.PauliPCA.JMaux
open QuantumOnePCA369.PauliPCA
theorem sgn_add' (a b : ZMod 2) : sgn (a + b) = sgn a * sgn b := by
  have h2 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases h2 a with rfl | rfl <;> rcases h2 b with rfl | rfl <;>
    simp [sgn, h11, show (1 : ZMod 2).val = 1 from rfl, show (0 : ZMod 2).val = 0 from rfl]
theorem prod_sgn {ι : Type*} (S : Finset ι) (c : ι → ZMod 2) :
    ∏ j ∈ S, sgn (c j) = sgn (∑ j ∈ S, c j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [sgn, show (0 : ZMod 2).val = 0 from rfl]
  | insert j S hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, sgn_add']
lemma sum_zmod2 {β : Type*} [AddCommMonoid β] (f : ZMod 2 → β) : ∑ x : ZMod 2, f x = f 0 + f 1 :=
  Fin.sum_univ_two f
lemma h2 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
lemma h20 : (2 : ZMod 2) = 0 := by decide
lemma s0 : sgn 0 = 1 := by simp [sgn]
lemma s1 : sgn 1 = -1 := by simp [sgn, show (1 : ZMod 2).val = 1 from rfl]
def basisOf (a b : ZMod 2) : PauliBasis :=
  if a = 0 then PauliBasis.Z else if b = 0 then PauliBasis.X else PauliBasis.Y
def tau (a b : ZMod 2) : Matrix (ZMod 2) (ZMod 2) ℂ :=
  if a = 0 then (if b = 0 then 1 else pauliZ) else (if b = 0 then pauliX else pauliY)
def wt (a b c : ZMod 2) : ℂ := if a = 0 ∧ b = 0 then 1 else sgn c
lemma site (a b : ZMod 2) (u v : ZMod 2) :
    tau a b u v = ∑ c : ZMod 2, wt a b c * (basisOf a b).proj c u v := by
  rw [sum_zmod2]
  rcases h2 a with rfl | rfl <;> rcases h2 b with rfl | rfl <;>
  rcases h2 u with rfl | rfl <;> rcases h2 v with rfl | rfl <;>
  simp [tau, wt, basisOf, PauliBasis.proj, PauliBasis.obs, pauliX, pauliY, pauliZ, s0, s1,
    Matrix.one_apply] <;> (try split_ifs) <;>
    first | ring | (exact absurd (by decide) ‹_›) | norm_num
lemma prod_wt {n : ℕ} (x z y : Bits n) :
    ∏ j, wt (x j) (z j) (y j) = sgn (∑ j ∈ Finset.univ.filter (fun j => x j ≠ 0 ∨ z j ≠ 0), y j) := by
  rw [← prod_sgn, Finset.prod_filter]
  refine Finset.prod_congr rfl fun j _ => ?_
  unfold wt
  by_cases h : x j = 0 ∧ z j = 0
  · rw [if_pos h, if_neg (by tauto)]
  · rw [if_neg h, if_pos (by tauto)]
lemma tensor_expand {n : ℕ} (w : Fin n → ZMod 2 → ℂ) (P : Fin n → ZMod 2 → Matrix (ZMod 2) (ZMod 2) ℂ) :
    tensorQ (fun j => ∑ c, w j c • P j c) =
      ∑ y : Bits n, (∏ j, w j (y j)) • tensorQ (fun j => P j (y j)) := by
  ext a b
  simp only [tensorQ, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.prod_univ_sum, ← Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.prod_mul_distrib]
def pw {n ℓ : ℕ} (s : Bits ℓ) (j : Fin n) (c : ZMod 2) : ℂ :=
  if h : j.val < ℓ then (if c = s ⟨j.val, h⟩ then 1 else 0) else 1
lemma prod_pw {n ℓ : ℕ} (hℓ : ℓ ≤ n) (s : Bits ℓ) (y : Bits n) :
    ∏ j, pw s j (y j) = if prefixBits ℓ y = s then 1 else 0 := by
  have hpre : prefixBits ℓ y = s ↔ ∀ j : Fin n, ∀ h : j.val < ℓ, y j = s ⟨j.val, h⟩ := by
    constructor
    · intro hy j hj
      have := congrFun hy ⟨j.val, hj⟩
      have hjn : j.val < n := j.isLt
      simpa [prefixBits, hjn] using this
    · intro hy
      funext i
      have hin : i.val < n := by omega
      simp only [prefixBits, dif_pos hin]
      exact hy ⟨i.val, hin⟩ i.isLt
  have hw' : ∀ j, pw s j (y j) = if (∀ h : j.val < ℓ, y j = s ⟨j.val, h⟩) then 1 else 0 := by
    intro j
    simp only [pw]
    by_cases hj : j.val < ℓ
    · rw [dif_pos hj]
      by_cases hy : y j = s ⟨j.val, hj⟩
      · rw [if_pos hy, if_pos (fun _ => hy)]
      · rw [if_neg hy, if_neg (fun h => hy (h hj))]
    · rw [dif_neg hj, if_pos (fun h => absurd h hj)]
  simp_rw [hw']
  rw [Finset.prod_ite_zero]
  simp only [Finset.prod_const_one, Finset.mem_univ, true_implies]
  by_cases hc : ∀ j : Fin n, ∀ h : j.val < ℓ, y j = s ⟨j.val, h⟩
  · rw [if_pos hc, if_pos (hpre.2 hc)]
  · rw [if_neg hc, if_neg (fun h => hc (hpre.1 h))]
theorem first_moment {n ℓ : ℕ} (hℓ : ℓ ≤ n) (x z : Bits n) (ρ : Matrix (Bits n) (Bits n) ℂ)
    (s : Bits ℓ) (hxz : ∀ j : Fin n, j.val < ℓ → x j = 0 ∧ z j = 0) :
    ∑ y : Bits n, (if prefixBits ℓ y = s then (1 : ℝ) else 0) *
        (sgn (∑ j ∈ Finset.univ.filter (fun j => x j ≠ 0 ∨ z j ≠ 0), y j)).re *
        bornProb ρ (fun j => basisOf (x j) (z j)) y =
      (Matrix.trace (ρ * (Matrix.diagonal (fun a : Bits n => if prefixBits ℓ a = s then (1 : ℂ) else 0) *
        pauli x z))).re := by
  set W : Fin n → ZMod 2 → ℂ := fun j c => pw s j c * wt (x j) (z j) c with hW
  set par : Bits n → ZMod 2 := fun y => ∑ j ∈ Finset.univ.filter (fun j => x j ≠ 0 ∨ z j ≠ 0), y j
  have hprodW : ∀ y : Bits n, ∏ j, W j (y j) =
      (if prefixBits ℓ y = s then (1 : ℂ) else 0) * sgn (par y) := by
    intro y
    simp only [hW, Finset.prod_mul_distrib, prod_pw hℓ, prod_wt]
    rfl
  have hsgn : ∀ c : ZMod 2, sgn c = ((sgn c).re : ℂ) := by
    intro c; unfold sgn
    rcases neg_one_pow_eq_or ℂ c.val with h | h <;> rw [h] <;> simp
  have hop : Matrix.diagonal (fun a : Bits n => if prefixBits ℓ a = s then (1 : ℂ) else 0) * pauli x z =
      ∑ y : Bits n, (∏ j, W j (y j)) • tensorQ (fun j => (basisOf (x j) (z j)).proj (y j)) := by
    rw [← tensor_expand, pauli_eq_tensor_XYZ]
    ext a b
    rw [Matrix.diagonal_mul]
    simp only [tensorQ]
    rw [← prod_pw hℓ s a, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [hW, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases hj : j.val < ℓ
    · obtain ⟨hx, hz⟩ := hxz j hj
      rw [hx, hz]
      simp only [pw, dif_pos hj, wt, basisOf]
      rw [sum_zmod2]
      rcases h2 (a j) with ha | ha <;> rcases h2 (b j) with hb | hb <;>
        rcases h2 (s ⟨j.val, hj⟩) with hs | hs <;>
        simp [ha, hb, hs, PauliBasis.proj, PauliBasis.obs, pauliZ, s0, s1, Matrix.one_apply] <;> norm_num
    · simp only [pw, dif_neg hj, one_mul]
      exact site (x j) (z j) (a j) (b j)
  rw [hop, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [hprodW, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, hsgn (par y)]
  have hind : (if prefixBits ℓ y = s then (1 : ℂ) else 0) =
      (((if prefixBits ℓ y = s then (1 : ℝ) else 0) : ℝ) : ℂ) := by split_ifs <;> simp
  rw [hind, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
  rfl
end QuantumOnePCA369.PauliPCA.JMaux
open Matrix QuantumOnePCA369.PauliPCA in
theorem solution :
    ∀ {n ℓ : ℕ}, ℓ ≤ n → ∀ (x z : Bits n) (ρ : Matrix (Bits n) (Bits n) ℂ) (s : Bits ℓ), (∀ j : Fin n, j.val < ℓ → x j = 0 ∧ z j = 0) → ∑ y : Bits n, (if prefixBits ℓ y = s then (1 : ℝ) else 0) * (sgn (∑ j ∈ Finset.univ.filter (fun j => x j ≠ 0 ∨ z j ≠ 0), y j)).re * bornProb ρ (fun j => if x j = 0 then PauliBasis.Z else if z j = 0 then PauliBasis.X else PauliBasis.Y) y = (Matrix.trace (ρ * (Matrix.diagonal (fun a : Bits n => if prefixBits ℓ a = s then (1 : ℂ) else 0) * pauli x z))).re := by
  intro n ℓ hℓ x z ρ s hxz
  exact QuantumOnePCA369.PauliPCA.JMaux.first_moment hℓ x z ρ s hxz
