-- Prove2me | solution 1 for DepthOneCSS.q37_generators
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T08:06:39.902514+00:00
-- url     : https://prove2.me/submissions/45c0df33-dbb6-4683-a20e-5acdab87face

import Mathlib
import Definitions.hex_ed.hex_fb.Def_DepthOneCSS_CSSCode
import Definitions.hex_7e.hex_7d.Def_DepthOneCSS_Operators
import Definitions.hex_bf.hex_64.Def_DepthOneCSS_Coupling
import Definitions.hex_5a.hex_79.Def_DepthOneCSS_Clifford
import Definitions.hex_61.hex_1a.Def_DepthOneCSS_Q37
import Theorems.hex_40.hex_9d.Thm_ConstGapCircuits_CG_clifford_closure_rotations
import Theorems.hex_24.hex_a2.Thm_SuperconductingQC_closure_singleQubit_CNOT_eq_top
import Theorems.hex_e0.hex_4f.Thm_GL2QFT_Circuits_sk_cliffordT_isInstructionSet
import Theorems.hex_d1.hex_27.Thm_DepthOneCSS_q37_distance
import Theorems.hex_b7.hex_47.Thm_DepthOneCSS_q37_dpart
import Theorems.hex_93.hex_7e.Thm_DepthOneCSS_correctable
import Theorems.hex_40.hex_2e.Thm_DepthOneCSS_qrm15_props

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Finset Matrix Complex

open DepthOneCSS

namespace GenAux

variable {τ : Type} [Fintype τ] [DecidableEq τ]

lemma zc2 (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

lemma val_zero2 : (0 : ZMod 2).val = 0 := rfl
lemma val_one2 : (1 : ZMod 2).val = 1 := rfl
lemma one_add_one2 : (1 + 1 : ZMod 2) = 0 := rfl

lemma negpow_add (u v : ZMod 2) : (-1 : ℂ) ^ (u + v).val = (-1) ^ u.val * (-1) ^ v.val := by
  rcases zc2 u with rfl | rfl <;> rcases zc2 v with rfl | rfl <;>
    simp [val_zero2, val_one2, one_add_one2]

lemma negpow_sq (u : ZMod 2) : (-1 : ℂ) ^ u.val * (-1) ^ u.val = 1 := by
  rcases zc2 u with rfl | rfl <;> simp [val_zero2, val_one2]

lemma permOp_apply (f : BVec τ → BVec τ) (x y : BVec τ) :
    permOp f x y = if x = f y then 1 else 0 := rfl

lemma permOp_mul (f g : BVec τ → BVec τ) : permOp f * permOp g = permOp (f ∘ g) := by
  ext x y
  rw [Matrix.mul_apply, Finset.sum_eq_single (g y)]
  · simp [permOp_apply]
  · intro z _ hz
    simp [permOp_apply, hz]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma permOp_id : permOp (id : BVec τ → BVec τ) = 1 := by
  ext x y
  simp [permOp_apply, Matrix.one_apply]

lemma star_permOp_invol (f : BVec τ → BVec τ) (hf : ∀ x, f (f x) = x) :
    star (permOp f) = permOp f := by
  ext x y
  rw [Matrix.star_apply, permOp_apply, permOp_apply]
  by_cases h : y = f x
  · rw [if_pos h, if_pos (by rw [h, hf])]; simp
  · rw [if_neg h, if_neg (by intro h'; apply h; rw [h', hf])]; simp

/-- Conjugation by an involutive basis permutation. -/
lemma permOp_conj (f : BVec τ → BVec τ) (hf : ∀ x, f (f x) = x) (M : Op τ) :
    permOp f * M * star (permOp f) = Matrix.of fun x y => M (f x) (f y) := by
  rw [star_permOp_invol f hf]
  ext x y
  rw [Matrix.mul_apply, Finset.sum_eq_single (f y)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (f x)]
    · simp [permOp_apply, hf]
    · intro z _ hz
      rw [permOp_apply, if_neg (by intro h; apply hz; rw [h, hf])]; simp
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro z _ hz
    rw [permOp_apply, if_neg hz]; simp
  · intro h; exact absurd (Finset.mem_univ _) h

lemma pauliX_eq (a : BVec τ) : pauliX a = permOp (fun y => y + a) := rfl

lemma pauliX_mul (a c : BVec τ) : pauliX a * pauliX c = pauliX (a + c) := by
  rw [pauliX_eq, pauliX_eq, pauliX_eq, permOp_mul]
  congr 1; funext y; simp [add_assoc, add_comm c a]

lemma add_self2 (a : BVec τ) : a + a = 0 := by
  funext i; simp only [Pi.add_apply, Pi.zero_apply]; rcases zc2 (a i) with h | h <;> rw [h] <;> rfl

lemma pauliX_zero : pauliX (0 : BVec τ) = 1 := by
  rw [pauliX_eq]; convert permOp_id (τ := τ); funext y; simp

lemma pauliXZ_apply (a b : BVec τ) (x y : BVec τ) :
    pauliXZ a b x y = if x = y + a then (-1 : ℂ) ^ (b ⬝ᵥ y).val else 0 := by
  unfold pauliXZ pauliZ
  rw [Matrix.mul_diagonal]
  simp [pauliX]

lemma pauliZ_mul_pauliX (b c : BVec τ) :
    pauliZ b * pauliX c = ((-1 : ℂ) ^ (b ⬝ᵥ c).val) • (pauliX c * pauliZ b) := by
  ext x y
  unfold pauliZ
  rw [Matrix.diagonal_mul, Matrix.smul_apply, Matrix.mul_diagonal]
  simp only [pauliX, Matrix.of_apply, smul_eq_mul]
  by_cases h : x = y + c
  · subst h
    simp only [if_true, mul_one, one_mul]
    rw [dotProduct_add, negpow_add, mul_comm]
  · simp [h]

lemma star_pauliX (a : BVec τ) : star (pauliX a) = pauliX a := by
  rw [pauliX_eq]
  apply star_permOp_invol
  intro x; rw [add_assoc, add_self2, add_zero]

lemma star_pauliZ (b : BVec τ) : star (pauliZ b) = pauliZ b := by
  unfold pauliZ
  rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
  congr 1; funext x
  simp only [Pi.star_apply]
  rcases zc2 (b ⬝ᵥ x) with h | h <;> rw [h] <;> simp [val_zero2, val_one2]

/-! ### The generators -/

lemma onQubit_diag (j : τ) (d : ZMod 2 → ℂ) :
    onQubit j (Matrix.diagonal d) = Matrix.diagonal (fun x : BVec τ => d (x j)) := by
  ext x y
  simp only [onQubit, Matrix.of_apply, Matrix.diagonal_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h]
    by_cases h' : ∀ k, k ≠ j → x k = y k
    · rw [if_pos h', if_neg]
      intro hj; apply h; funext k
      by_cases hk : k = j
      · subst hk; exact hj
      · exact h' k hk
    · rw [if_neg h']

lemma sDag_eq (j : τ) :
    onQubit j sDagGate = Matrix.diagonal (fun x : BVec τ => if x j = 0 then (1 : ℂ) else -I) := by
  unfold sDagGate; rw [onQubit_diag]

lemma tDag_eq (j : τ) :
    onQubit j tDagGate = Matrix.diagonal (fun x : BVec τ =>
      if x j = 0 then (1 : ℂ) else Complex.exp (-(((Real.pi / 4 : ℝ) : ℂ)) * I)) := by
  unfold tDagGate; rw [onQubit_diag]

lemma single_ne (j : τ) (x y : BVec τ) (h : ∀ k, k ≠ j → x k = y k) (hj : x j ≠ y j) :
    x = y + Pi.single j 1 := by
  funext k
  by_cases hk : k = j
  · subst hk
    simp only [Pi.add_apply, Pi.single_eq_same]
    rcases zc2 (x k) with h1 | h1 <;> rcases zc2 (y k) with h2 | h2 <;> rw [h1, h2] at hj ⊢ <;>
      first | exact absurd rfl hj | rfl
  · simp [Pi.add_apply, Pi.single_eq_of_ne hk, h k hk]

lemma sqrtXDag_eq (j : τ) :
    onQubit j sqrtXDagGate =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ((1 : Op τ) + I • pauliX (Pi.single j 1)) := by
  ext x y
  simp only [onQubit, sqrtXDagGate, Matrix.of_apply, Matrix.smul_apply, Matrix.add_apply,
    Matrix.one_apply, pauliX, smul_eq_mul]
  by_cases h : ∀ k, k ≠ j → x k = y k
  · rw [if_pos h]
    by_cases hj : x j = y j
    · have hxy : x = y := by
        funext k; by_cases hk : k = j
        · subst hk; exact hj
        · exact h k hk
      subst hxy
      have : ¬ (x = x + Pi.single j 1) := by
        intro h2
        have := congrFun h2 j
        simp only [Pi.add_apply, Pi.single_eq_same] at this
        rcases zc2 (x j) with h1 | h1 <;> rw [h1] at this <;> exact absurd this (by decide)
      simp [this]
    · rw [if_neg hj]
      have hxy : x ≠ y := fun h2 => hj (h2 ▸ rfl)
      simp [hxy, single_ne j x y h hj]
  · rw [if_neg h]
    have hxy : x ≠ y := fun h2 => h (fun k _ => h2 ▸ rfl)
    have hxy' : ¬ (x = y + Pi.single j 1) := by
      intro h2; apply h; intro k hk; rw [h2]; simp [Pi.single_eq_of_ne hk]
    simp [hxy, hxy']

lemma cnot_eq (j k : τ) :
    cnotGate j k = permOp (fun x : BVec τ => x + x j • Pi.single k 1) := by
  unfold cnotGate
  congr 1
  funext x i
  by_cases hi : i = k
  · subst hi; simp
  · simp [Function.update_of_ne hi, Pi.single_eq_of_ne hi]

lemma cnot_invol (j k : τ) (hjk : j ≠ k) (x : BVec τ) :
    (x + x j • Pi.single k 1 : BVec τ) + (x + x j • Pi.single k 1 : BVec τ) j • Pi.single k 1 = x := by
  have : (x + x j • Pi.single k (1 : ZMod 2) : BVec τ) j = x j := by
    simp [Pi.single_eq_of_ne hjk]
  rw [this, add_assoc, ← add_smul]
  have : x j + x j = 0 := by rcases zc2 (x j) with h | h <;> rw [h] <;> rfl
  rw [this, zero_smul, add_zero]

/-! ### Conjugation formulas -/

lemma sDag_conj (j : τ) (a b : BVec τ) :
    onQubit j sDagGate * pauliXZ a b * star (onQubit j sDagGate) =
      (if a j = 0 then (1 : ℂ) else -I) • pauliXZ a (b + a j • Pi.single j 1) := by
  rw [sDag_eq, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
  ext x y
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, pauliXZ_apply, pauliXZ_apply]
  by_cases h : x = y + a
  · subst h
    simp only [if_true, Pi.star_apply, smul_eq_mul, add_dotProduct]
    have hd : (a j • Pi.single j (1 : ZMod 2)) ⬝ᵥ y = a j * y j := by
      simp [dotProduct, Pi.single_apply]
    rw [hd, negpow_add]
    simp only [Pi.add_apply]
    rcases zc2 (a j) with ha | ha <;> rcases zc2 (y j) with hy | hy <;>
      simp [ha, hy, val_zero2, val_one2, one_add_one2] <;> ring_nf <;> simp [Complex.I_sq] <;> ring_nf
  · simp [h]

lemma cnot_conj (j k : τ) (hjk : j ≠ k) (a b : BVec τ) :
    cnotGate j k * pauliXZ a b * star (cnotGate j k) =
      pauliXZ (a + a j • Pi.single k 1) (b + b k • Pi.single j 1) := by
  rw [cnot_eq, permOp_conj _ (cnot_invol j k hjk)]
  ext x y
  rw [Matrix.of_apply, pauliXZ_apply, pauliXZ_apply]
  set f : BVec τ → BVec τ := fun x => x + x j • Pi.single k 1 with hf
  have hadd : ∀ u v, f (u + v) = f u + f v := by
    intro u v; simp only [hf, Pi.add_apply, add_smul]; abel
  have hinv : ∀ u, f (f u) = u := cnot_invol j k hjk
  have hiff : f x = f y + a ↔ x = y + (a + a j • Pi.single k 1) := by
    constructor
    · intro h; have := congrArg f h; rw [hinv, hadd, hinv] at this; exact this
    · intro h; rw [h, hadd, hinv]
  by_cases h : f x = f y + a
  · rw [if_pos h, if_pos (hiff.mp h)]
    congr 2
    simp only [hf, dotProduct_add, add_dotProduct, dotProduct_smul, smul_eq_mul]
    simp [dotProduct, Pi.single_apply, mul_comm]
  · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]

lemma r2 : ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) = 1 / 2 := by
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  push_cast; ring

lemma star_sqrtXDag (j : τ) : star (onQubit j sqrtXDagGate) =
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ((1 : Op τ) - I • pauliX (Pi.single j 1)) := by
  rw [sqrtXDag_eq, star_smul, star_add, star_one, star_smul, star_pauliX]
  simp [sub_eq_add_neg]

lemma pauliX_mul_XZ (c a b : BVec τ) : pauliX c * pauliXZ a b = pauliXZ (a + c) b := by
  unfold pauliXZ; rw [← mul_assoc, pauliX_mul, add_comm]

lemma XZ_mul_pauliX (a b c : BVec τ) :
    pauliXZ a b * pauliX c = ((-1 : ℂ) ^ (b ⬝ᵥ c).val) • pauliXZ (a + c) b := by
  unfold pauliXZ; rw [mul_assoc, pauliZ_mul_pauliX, mul_smul_comm, ← mul_assoc, pauliX_mul]

lemma dot_single (b : BVec τ) (j : τ) : b ⬝ᵥ Pi.single j 1 = b j := by
  simp [dotProduct, Pi.single_apply]

lemma sqrtXDag_conj (j : τ) (a b : BVec τ) :
    onQubit j sqrtXDagGate * pauliXZ a b * star (onQubit j sqrtXDagGate) =
      (if b j = 0 then (1 : ℂ) else I) • pauliXZ (a + b j • Pi.single j 1) b := by
  rw [star_sqrtXDag, sqrtXDag_eq]
  set e : BVec τ := Pi.single j 1 with he
  set r : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) with hr
  have h1 : pauliX e * pauliXZ a b = pauliXZ (a + e) b := pauliX_mul_XZ e a b
  have h2 : pauliXZ a b * pauliX e = ((-1 : ℂ) ^ (b j).val) • pauliXZ (a + e) b := by
    rw [XZ_mul_pauliX, he, dot_single]
  have h3 : pauliX e * pauliXZ (a + e) b = pauliXZ a b := by
    rw [pauliX_mul_XZ, add_assoc, add_self2, add_zero]
  simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one,
    mul_assoc, smul_add, smul_sub]
  rw [h1, h2, mul_smul_comm, h3, smul_smul, smul_smul, smul_smul, smul_smul, smul_smul, smul_smul,
    smul_smul, r2]
  have hrr : r * r = 1 / 2 := by rw [hr]; exact r2
  have hr2 : r ^ 2 = 1 / 2 := by rw [sq]; exact hrr
  rcases zc2 (b j) with hb | hb
  · simp only [hb, val_zero2, pow_zero, zero_smul, add_zero, if_true, one_smul]
    match_scalars <;> (try ring_nf) <;> (try simp only [hr2, Complex.I_sq]) <;> (try ring_nf)
  · simp only [hb, val_one2, pow_one, one_smul, if_neg one_ne_zero]
    match_scalars <;> (try ring_nf) <;> (try simp only [hr2, Complex.I_sq]) <;> (try ring_nf)

/-! ### Unitarity of the generators -/

lemma diag_unitary (d : BVec τ → ℂ) (hd : ∀ x, d x * star (d x) = 1) :
    Matrix.diagonal d ∈ Matrix.unitaryGroup (BVec τ) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal]
  rw [← Matrix.diagonal_one]; congr 1; funext x; exact hd x

lemma sDag_mem (j : τ) : onQubit j sDagGate ∈ Matrix.unitaryGroup (BVec τ) ℂ := by
  rw [sDag_eq]; apply diag_unitary; intro x
  split_ifs <;> simp

lemma exp_mul_conj (θ : ℝ) : Complex.exp ((θ : ℂ) * I) * star (Complex.exp ((θ : ℂ) * I)) = 1 := by
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  simp

lemma tDag_mem (j : τ) : onQubit j tDagGate ∈ Matrix.unitaryGroup (BVec τ) ℂ := by
  rw [tDag_eq]; apply diag_unitary; intro x
  split_ifs
  · simp
  · have := exp_mul_conj (-(Real.pi / 4))
    push_cast at this ⊢
    simpa [neg_mul] using this

lemma sqrtXDag_mem (j : τ) : onQubit j sqrtXDagGate ∈ Matrix.unitaryGroup (BVec τ) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_sqrtXDag, sqrtXDag_eq]
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, r2]
  have hX : pauliX (Pi.single j (1 : ZMod 2)) * pauliX (Pi.single j 1) = (1 : Op τ) := by
    rw [pauliX_mul, add_self2, pauliX_zero]
  simp only [add_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, hX, smul_smul]
  match_scalars <;> (try ring_nf) <;> (try simp only [Complex.I_sq]) <;> (try ring_nf)

lemma permOp_invol_mem (f : BVec τ → BVec τ) (hf : ∀ x, f (f x) = x) :
    permOp f ∈ Matrix.unitaryGroup (BVec τ) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_permOp_invol f hf, permOp_mul]
  convert permOp_id (τ := τ)
  funext x; exact hf x

lemma cnot_mem (j k : τ) (hjk : j ≠ k) : cnotGate j k ∈ Matrix.unitaryGroup (BVec τ) ℂ := by
  rw [cnot_eq]; exact permOp_invol_mem _ (cnot_invol j k hjk)

/-! ### The generator set -/

section Gens

variable (N : ℕ)

noncomputable def sDagU (j : Fin N) : UGroup (Fin N) := ⟨onQubit j sDagGate, sDag_mem j⟩
noncomputable def sqrtXU (j : Fin N) : UGroup (Fin N) := ⟨onQubit j sqrtXDagGate, sqrtXDag_mem j⟩
noncomputable def cnotU (j k : Fin N) (h : j ≠ k) : UGroup (Fin N) := ⟨cnotGate j k, cnot_mem j k h⟩
noncomputable def tDagU (j : Fin N) : UGroup (Fin N) := ⟨onQubit j tDagGate, tDag_mem j⟩

lemma sDagU_mem (j : Fin N) : sDagU N j ∈ q37CliffordGens N := Or.inl ⟨j, rfl⟩
lemma sqrtXU_mem (j : Fin N) : sqrtXU N j ∈ q37CliffordGens N := Or.inr (Or.inl ⟨j, rfl⟩)
lemma cnotU_mem (j k : Fin N) (h : j ≠ k) : cnotU N j k h ∈ q37CliffordGens N :=
  Or.inr (Or.inr ⟨j, k, h, rfl⟩)

lemma conj_smul' {σ : Type} [Fintype σ] [DecidableEq σ] (U : Op σ) (c : ℂ) (M : Op σ) :
    U * (c • M) * star U = c • (U * M * star U) := by
  rw [mul_smul_comm, smul_mul_assoc]

lemma I_pow_three : I ^ 3 = -I := by rw [pow_succ, Complex.I_sq]; ring

lemma gens_clifford : q37CliffordGens N ⊆ cliffordSet := by
  intro U hU P hP
  obtain ⟨a, b, m, rfl⟩ := hP
  rw [conj_smul']
  rcases hU with ⟨j, hj⟩ | ⟨j, hj⟩ | ⟨j, k, hjk, hj⟩
  · rw [hj, sDag_conj]
    refine ⟨a, b + a j • Pi.single j 1, m + (if a j = 0 then 0 else 3), ?_⟩
    rw [smul_smul, pow_add]
    congr 1
    split_ifs <;> simp [I_pow_three, mul_comm]
  · rw [hj, sqrtXDag_conj]
    refine ⟨a + b j • Pi.single j 1, b, m + (if b j = 0 then 0 else 1), ?_⟩
    rw [smul_smul, pow_add]
    congr 1
    split_ifs <;> simp [mul_comm]
  · rw [hj, cnot_conj j k hjk]
    exact ⟨_, _, m, rfl⟩

lemma ne_zero_val (x : ZMod 2) : (if x ≠ 0 then 1 else 0) = x.val := by revert x; decide

lemma wt_eq_sum_val {σ : Type} [Fintype σ] [DecidableEq σ] (v : BVec σ) :
    wt v = ∑ i, (v i).val := by
  unfold wt supp; rw [Finset.card_filter]; exact Finset.sum_congr rfl fun i _ => ne_zero_val (v i)

lemma wt_add_single {σ : Type} [Fintype σ] [DecidableEq σ] (v : BVec σ) (j : σ) :
    wt (v + Pi.single j 1) + (v j).val = wt v + (v j + 1).val := by
  rw [wt_eq_sum_val, wt_eq_sum_val, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have : ∑ x ∈ univ.erase j, ((v + Pi.single j 1 : BVec σ) x).val = ∑ x ∈ univ.erase j, (v x).val := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Pi.add_apply, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi), add_zero]
  rw [this]
  simp only [Pi.add_apply, Pi.single_eq_same]
  ring

lemma conj_mul' (C D : UGroup (Fin N)) (P : Op (Fin N)) :
    ((C * D : UGroup (Fin N)) : Op (Fin N)) * P * star ((C * D : UGroup (Fin N)) : Op (Fin N)) =
      (C : Op (Fin N)) * ((D : Op (Fin N)) * P * star (D : Op (Fin N))) * star (C : Op (Fin N)) := by
  rw [Submonoid.coe_mul, star_mul]; simp only [mul_assoc]

lemma wt_zero_iff {σ : Type} [Fintype σ] [DecidableEq σ] (v : BVec σ) : wt v = 0 ↔ v = 0 := by
  unfold wt supp
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h; funext i; have := h (Finset.mem_univ i); push Not at this; exact this
  · intro h i _; rw [h]; simp

lemma reduce : ∀ (n : ℕ) (a b : BVec (Fin N)), 2 * wt a + wt b ≤ n → (a ≠ 0 ∨ b ≠ 0) →
    ∃ C ∈ Subgroup.closure (q37CliffordGens N), ∃ (j : Fin N) (c : ℂ),
      (C : Op (Fin N)) * pauliXZ a b * star (C : Op (Fin N)) = c • pauliXZ 0 (Pi.single j 1) := by
  intro n
  induction n with
  | zero =>
    intro a b h hab
    have ha : wt a = 0 := by omega
    have hb : wt b = 0 := by omega
    rw [wt_zero_iff] at ha hb
    rcases hab with h1 | h1 <;> contradiction
  | succ n ih =>
    intro a b h hab
    by_cases ha : a = 0
    · subst ha
      have hb : b ≠ 0 := hab.resolve_left (by simp)
      have hwb : wt b ≠ 0 := fun h' => hb ((wt_zero_iff b).mp h')
      obtain ⟨j, hj⟩ : ∃ j, b j ≠ 0 := by
        by_contra hc; push Not at hc; exact hb (funext hc)
      have hbj : b j = 1 := by rcases zc2 (b j) with h' | h' <;> simp_all
      by_cases hw : wt b = 1
      · have hsingle : b = Pi.single j 1 := by
          funext k
          by_cases hk : k = j
          · subst hk; simp [hbj]
          · rw [Pi.single_eq_of_ne hk]
            by_contra hbk
            have h2 : ({j, k} : Finset (Fin N)) ⊆ supp b := by
              intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              unfold supp; rw [Finset.mem_filter]
              rcases hx with rfl | rfl
              · exact ⟨Finset.mem_univ _, hj⟩
              · exact ⟨Finset.mem_univ _, hbk⟩
            have := Finset.card_le_card h2
            rw [Finset.card_pair (Ne.symm hk)] at this
            unfold wt at hw; omega
        exact ⟨1, Subgroup.one_mem _, j, 1, by simp [hsingle]⟩
      · obtain ⟨k, hk, hbk⟩ : ∃ k, k ≠ j ∧ b k ≠ 0 := by
          by_contra hc; push Not at hc
          apply hw
          have : supp b = {j} := by
            ext x; unfold supp; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_singleton]
            constructor
            · intro hx; by_contra hxj; exact hx (hc x hxj)
            · rintro rfl; exact hj
          unfold wt; rw [this]; rfl
        have hbk1 : b k = 1 := by rcases zc2 (b k) with h' | h' <;> simp_all
        have hjk : j ≠ k := Ne.symm hk
        have hc := cnot_conj j k hjk 0 b
        rw [hbk1, one_smul] at hc
        simp only [Pi.zero_apply, zero_smul, add_zero] at hc
        have hwt := wt_add_single b j
        rw [hbj, one_add_one2] at hwt
        simp only [val_one2, val_zero2] at hwt
        have hne : b + Pi.single j 1 ≠ 0 := by
          intro h0; have := congrFun h0 k
          simp [Pi.single_eq_of_ne hk, hbk1] at this
        obtain ⟨C, hC, j', c, hconj⟩ := ih 0 (b + Pi.single j 1) (by
          rw [wt_eq_sum_val (0 : BVec (Fin N))] at h ⊢; simp at h ⊢; omega) (Or.inr hne)
        refine ⟨C * cnotU N j k hjk, Subgroup.mul_mem _ hC
          (Subgroup.subset_closure (cnotU_mem N j k hjk)), j', c, ?_⟩
        rw [conj_mul']
        show (C : Op (Fin N)) * (cnotGate j k * pauliXZ 0 b * star (cnotGate j k)) *
          star (C : Op (Fin N)) = _
        rw [hc, hconj]
    · obtain ⟨j, hj⟩ : ∃ j, a j ≠ 0 := by
        by_contra hc; push Not at hc; exact ha (funext hc)
      have haj : a j = 1 := by rcases zc2 (a j) with h' | h' <;> simp_all
      have hwa := wt_add_single a j
      rw [haj, one_add_one2] at hwa
      simp only [val_one2, val_zero2] at hwa
      rcases zc2 (b j) with hbj | hbj
      · -- X on qubit j: S† then √X†
        have h1 := sDag_conj j a b
        rw [haj, one_smul, if_neg one_ne_zero] at h1
        have h2 := sqrtXDag_conj j a (b + Pi.single j 1)
        have hbj' : (b + Pi.single j (1 : ZMod 2) : BVec (Fin N)) j = 1 := by simp [hbj]
        rw [hbj', one_smul, if_neg one_ne_zero] at h2
        have hwb := wt_add_single b j
        rw [hbj, zero_add] at hwb
        simp only [val_one2, val_zero2] at hwb
        have hne : b + Pi.single j 1 ≠ 0 := by
          intro h0; have := congrFun h0 j; rw [hbj', Pi.zero_apply] at this; exact absurd this (by decide)
        obtain ⟨C, hC, j', c, hconj⟩ := ih (a + Pi.single j 1) (b + Pi.single j 1) (by omega)
          (Or.inr hne)
        refine ⟨C * (sqrtXU N j * sDagU N j), Subgroup.mul_mem _ hC (Subgroup.mul_mem _
          (Subgroup.subset_closure (sqrtXU_mem N j)) (Subgroup.subset_closure (sDagU_mem N j))),
          j', -I * I * c, ?_⟩
        rw [conj_mul', conj_mul']
        show (C : Op (Fin N)) * (onQubit j sqrtXDagGate * (onQubit j sDagGate * pauliXZ a b *
          star (onQubit j sDagGate)) * star (onQubit j sqrtXDagGate)) * star (C : Op (Fin N)) = _
        rw [h1, conj_smul', h2, smul_smul, conj_smul', hconj, smul_smul]
      · -- Y on qubit j: √X†
        have h2 := sqrtXDag_conj j a b
        rw [hbj, one_smul, if_neg one_ne_zero] at h2
        have hne : b ≠ 0 := by
          intro h0; have := congrFun h0 j; rw [hbj, Pi.zero_apply] at this; exact absurd this (by decide)
        obtain ⟨C, hC, j', c, hconj⟩ := ih (a + Pi.single j 1) b (by omega) (Or.inr hne)
        refine ⟨C * sqrtXU N j, Subgroup.mul_mem _ hC (Subgroup.subset_closure (sqrtXU_mem N j)),
          j', I * c, ?_⟩
        rw [conj_mul']
        show (C : Op (Fin N)) * (onQubit j sqrtXDagGate * pauliXZ a b *
          star (onQubit j sqrtXDagGate)) * star (C : Op (Fin N)) = _
        rw [h2, conj_smul', hconj, smul_smul]

end Gens

/-! ### Bridge to the `ConstGapCircuits` Pauli strings -/

section Bridge

variable {N : ℕ}

def axq (q : Fin 4) : ZMod 2 := if q = 1 ∨ q = 2 then 1 else 0
def bzq (q : Fin 4) : ZMod 2 := if q = 2 ∨ q = 3 then 1 else 0

lemma pauliSingle_eq (q : Fin 4) (u v : ZMod 2) :
    ConstGapCircuits.pauliSingle q u v =
      I ^ (if q = 2 then 1 else 0) * (if u = v + axq q then (1 : ℂ) else 0) *
        (-1 : ℂ) ^ (bzq q * v).val := by
  rcases zc2 u with rfl | rfl <;> rcases zc2 v with rfl | rfl <;> fin_cases q <;>
    simp [ConstGapCircuits.pauliSingle, axq, bzq, val_zero2, val_one2, one_add_one2] <;> rfl

def nY (p : Fin N → Fin 4) : ℕ := (univ.filter fun i => p i = 2).card
def axv (p : Fin N → Fin 4) : BVec (Fin N) := fun i => axq (p i)
def bzv (p : Fin N → Fin 4) : BVec (Fin N) := fun i => bzq (p i)

lemma val_sum_mod (s : Finset (Fin N)) (c : Fin N → ZMod 2) :
    (∑ i ∈ s, c i).val = (∑ i ∈ s, (c i).val) % 2 := by
  have : (∑ i ∈ s, c i) = (((∑ i ∈ s, (c i).val : ℕ)) : ZMod 2) := by
    push_cast; simp [ZMod.natCast_val]
  rw [this, ZMod.val_natCast]

lemma negpow_dot (b y : BVec (Fin N)) :
    ∏ i, (-1 : ℂ) ^ (b i * y i).val = (-1 : ℂ) ^ (b ⬝ᵥ y).val := by
  rw [Finset.prod_pow_eq_pow_sum, dotProduct, val_sum_mod, neg_one_pow_eq_pow_mod_two]

lemma pauli_apply (p : Fin N → Fin 4) (x y : BVec (Fin N)) :
    (ConstGapCircuits.pauli p : Op (Fin N)) x y = I ^ (nY p) * pauliXZ (axv p) (bzv p) x y := by
  rw [pauliXZ_apply]
  change ∏ i, ConstGapCircuits.pauliSingle (p i) (x i) (y i) = _
  simp only [pauliSingle_eq, Finset.prod_mul_distrib]
  rw [Finset.prod_pow_eq_pow_sum, Finset.prod_boole, negpow_dot]
  have hy : (∑ i, if p i = 2 then 1 else 0) = nY p := by
    unfold nY; rw [Finset.card_filter]
  rw [hy]
  have hx : (∀ i ∈ (univ : Finset (Fin N)), x i = y i + axq (p i)) ↔ x = y + axv p := by
    constructor
    · intro h; funext i; exact h i (Finset.mem_univ i)
    · intro h i _; rw [h]; rfl
  by_cases h : x = y + axv p
  · rw [if_pos (hx.mpr h), if_pos h]; simp only [one_mul, mul_one]; rfl
  · rw [if_neg (fun h' => h (hx.mp h')), if_neg h]; simp

lemma pauli_eq (p : Fin N → Fin 4) :
    (ConstGapCircuits.pauli p : Op (Fin N)) = I ^ (nY p) • pauliXZ (axv p) (bzv p) :=
  Matrix.ext fun x y => pauli_apply p x y

lemma pauliXZ_sq (a b : BVec (Fin N)) :
    pauliXZ a b * pauliXZ a b = ((-1 : ℂ) ^ (a ⬝ᵥ b).val) • (1 : Op (Fin N)) := by
  unfold pauliXZ
  have h0 : pauliX a * pauliZ b * (pauliX a * pauliZ b) =
      pauliX a * (pauliZ b * pauliX a) * pauliZ b := by simp only [mul_assoc]
  rw [h0, pauliZ_mul_pauliX, mul_smul_comm, smul_mul_assoc, ← mul_assoc, pauliX_mul, add_self2,
    pauliX_zero, one_mul]
  unfold pauliZ
  rw [Matrix.diagonal_mul_diagonal, dotProduct_comm]
  congr 1
  rw [← Matrix.diagonal_one]; congr 1; funext x
  exact negpow_sq _

lemma axbz_dot (p : Fin N → Fin 4) : (axv p ⬝ᵥ bzv p).val = nY p % 2 := by
  rw [dotProduct, val_sum_mod]
  congr 1
  unfold nY; rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i _
  simp only [axv, bzv, axq, bzq]
  generalize p i = q
  fin_cases q <;> rfl

lemma I_pow_two_mul (y : ℕ) : (I ^ y) * (I ^ y) * (-1 : ℂ) ^ (y % 2) = 1 := by
  have h1 : I ^ y * I ^ y = (-1 : ℂ) ^ y := by rw [← pow_add, ← two_mul, pow_mul, Complex.I_sq]
  rw [h1, neg_one_pow_eq_pow_mod_two (R := ℂ) (n := y), ← pow_add]
  rcases Nat.mod_two_eq_zero_or_one y with h | h <;> rw [h] <;> norm_num

noncomputable def cpauli (p : Fin N → Fin 4) : Op (Fin N) := ConstGapCircuits.pauli p

lemma cpauli_eq (p : Fin N → Fin 4) : cpauli p = I ^ (nY p) • pauliXZ (axv p) (bzv p) :=
  pauli_eq p

lemma cpauli_sq (p : Fin N → Fin 4) : cpauli p * cpauli p = 1 := by
  rw [cpauli_eq, smul_mul_assoc, mul_smul_comm, smul_smul, pauliXZ_sq, smul_smul, axbz_dot,
    I_pow_two_mul, one_smul]

end Bridge

/-! ### Pauli rotations lie in the generated group modulo phases -/

section Rot

variable (N : ℕ)

/-- The matrix set "phase times an element of the group generated by `G`". -/
def PhaseGen (G : Set (UGroup (Fin N))) (M : Op (Fin N)) : Prop :=
  ∃ g ∈ Subgroup.closure G, ∃ c : ℂ, ‖c‖ = 1 ∧ M = c • (g : Op (Fin N))

lemma star_mul_self_U (C : UGroup (Fin N)) : star (C : Op (Fin N)) * (C : Op (Fin N)) = 1 :=
  Unitary.star_mul_self_of_mem C.2

lemma mul_star_self_U (C : UGroup (Fin N)) : (C : Op (Fin N)) * star (C : Op (Fin N)) = 1 :=
  Unitary.mul_star_self_of_mem C.2

lemma Zj_eq (j : Fin N) : pauliXZ (0 : BVec (Fin N)) (Pi.single j 1) =
    Matrix.diagonal (fun x : BVec (Fin N) => (-1 : ℂ) ^ (x j).val) := by
  unfold pauliXZ; rw [pauliX_zero, one_mul]; unfold pauliZ
  congr 1; funext x; rw [dotProduct_comm, dot_single]

lemma smul_one_eq_one {c : ℂ} (h : c • (1 : Op (Fin N)) = 1) : c = 1 := by
  have := congrFun (congrFun h 0) 0
  simpa using this

lemma rsq : ((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ) = 1 / 2 := by
  rw [← Complex.ofReal_mul]
  have : Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) = 1 / 2 := by
    rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]; norm_num
  rw [this]; push_cast; ring

lemma norm_d (s : ℝ) (hs : s = 1 ∨ s = -1) :
    ‖((Real.sqrt 2 / 2 : ℝ) : ℂ) + (s * (Real.sqrt 2 / 2 : ℝ) : ℂ) * I‖ = 1 := by
  have h2 : Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) = 1 / 2 := by
    rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]; norm_num
  rw [← Complex.ofReal_mul, Complex.norm_add_mul_I]
  rw [Real.sqrt_eq_one]
  rcases hs with rfl | rfl <;> nlinarith

lemma sDag_pow (j : Fin N) (m : ℕ) : (onQubit j sDagGate : Op (Fin N)) ^ m =
    Matrix.diagonal (fun x : BVec (Fin N) => if x j = 0 then (1 : ℂ) else (-I) ^ m) := by
  rw [sDag_eq, Matrix.diagonal_pow]; congr 1; funext x; by_cases h : x j = 0 <;> simp [h]

lemma rot_diag (j : Fin N) (s : ℂ) (hs : s = 1 ∨ s = -1) :
    ∃ d : ℂ, ‖d‖ = 1 ∧ ∃ m : ℕ,
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) • (1 : Op (Fin N)) +
        (I * ((Real.sqrt 2 / 2 : ℝ) : ℂ)) • (s • pauliXZ (0 : BVec (Fin N)) (Pi.single j 1)) =
      d • (onQubit j sDagGate : Op (Fin N)) ^ m := by
  set r : ℂ := ((Real.sqrt 2 / 2 : ℝ) : ℂ) with hr
  rcases hs with rfl | rfl
  · refine ⟨r + r * I, ?_, 1, ?_⟩
    · have := norm_d 1 (Or.inl rfl); simpa [hr] using this
    · rw [sDag_pow, Zj_eq, ← Matrix.diagonal_one, one_smul, ← Matrix.diagonal_smul,
        ← Matrix.diagonal_smul, ← Matrix.diagonal_smul, Matrix.diagonal_add]
      congr 1; funext x
      rcases zc2 (x j) with h | h <;> simp [h, val_zero2, val_one2] <;> ring_nf <;>
        simp [Complex.I_sq] <;> ring
  · refine ⟨r - r * I, ?_, 3, ?_⟩
    · have := norm_d (-1) (Or.inr rfl); simpa [hr, sub_eq_add_neg] using this
    · rw [sDag_pow, Zj_eq, ← Matrix.diagonal_one, ← Matrix.diagonal_smul,
        ← Matrix.diagonal_smul, ← Matrix.diagonal_smul, ← Matrix.diagonal_smul, Matrix.diagonal_add]
      congr 1; funext x
      rcases zc2 (x j) with h | h <;> simp [h, val_zero2, val_one2] <;> ring_nf <;>
        simp [Complex.I_sq, I_pow_three] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

lemma hab_of_ne (p : Fin N → Fin 4) (hp : p ≠ 0) : axv p ≠ 0 ∨ bzv p ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, p i ≠ 0 := by
    by_contra h; push Not at h; exact hp (funext h)
  have : p i = 1 ∨ p i = 2 ∨ p i = 3 := by
    generalize p i = q at hi; fin_cases q <;> simp_all
  rcases this with h | h | h
  · left; intro h0; have := congrFun h0 i; simp [axv, axq, h] at this
  · left; intro h0; have := congrFun h0 i; simp [axv, axq, h] at this
  · right; intro h0; have := congrFun h0 i; simp [bzv, bzq, h] at this

noncomputable def crot (p : Fin N → Fin 4) : Op (Fin N) := ConstGapCircuits.rotation p (Real.pi / 4)

lemma rotation_eq (p : Fin N → Fin 4) :
    crot N p = ((Real.sqrt 2 / 2 : ℝ) : ℂ) • (1 : Op (Fin N)) +
        (I * ((Real.sqrt 2 / 2 : ℝ) : ℂ)) • cpauli p := by
  unfold crot ConstGapCircuits.rotation cpauli
  rw [Real.cos_pi_div_four, Real.sin_pi_div_four]
  rfl

lemma rot_mem (p : Fin N → Fin 4) (hp : p ≠ 0) :
    PhaseGen N (q37CliffordGens N) (crot N p) := by
  obtain ⟨C, hC, j, c, hconj⟩ := reduce N _ (axv p) (bzv p) le_rfl (hab_of_ne N p hp)
  have hP : (C : Op (Fin N)) * cpauli p * star (C : Op (Fin N)) =
      (I ^ (nY p) * c) • pauliXZ (0 : BVec (Fin N)) (Pi.single j 1) := by
    rw [cpauli_eq, conj_smul', hconj, smul_smul]
  set c' := I ^ (nY p) * c with hc'
  have h1 : ((C : Op (Fin N)) * cpauli p * star (C : Op (Fin N))) *
      ((C : Op (Fin N)) * cpauli p * star (C : Op (Fin N))) = 1 := by
    calc _ = (C : Op (Fin N)) * cpauli p * (star (C : Op (Fin N)) * (C : Op (Fin N))) *
          cpauli p * star (C : Op (Fin N)) := by simp only [mul_assoc]
      _ = (C : Op (Fin N)) * (cpauli p * cpauli p) * star (C : Op (Fin N)) := by
          rw [star_mul_self_U]; simp only [mul_one, mul_assoc]
      _ = 1 := by rw [cpauli_sq, mul_one, mul_star_self_U]
  rw [hP, smul_mul_assoc, mul_smul_comm, smul_smul, pauliXZ_sq] at h1
  simp only [zero_dotProduct, val_zero2, pow_zero, one_smul] at h1
  have hcc : c' * c' = 1 := smul_one_eq_one N h1
  have hs : c' = 1 ∨ c' = -1 := mul_self_eq_one_iff.mp hcc
  obtain ⟨d, hd, m, hdm⟩ := rot_diag N j c' hs
  refine ⟨C⁻¹ * (sDagU N j) ^ m * C, ?_, d, hd, ?_⟩
  · exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hC)
      (Subgroup.pow_mem _ (Subgroup.subset_closure (sDagU_mem N j)) m)) hC
  · have hconjR : (C : Op (Fin N)) * crot N p *
        star (C : Op (Fin N)) = d • (onQubit j sDagGate : Op (Fin N)) ^ m := by
      rw [rotation_eq, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one,
        mul_star_self_U, mul_smul_comm, smul_mul_assoc, hP]
      exact hdm
    have hinv : ((C⁻¹ : UGroup (Fin N)) : Op (Fin N)) = star (C : Op (Fin N)) := by
      rw [← Unitary.star_eq_inv, Unitary.coe_star]
    rw [Submonoid.coe_mul, Submonoid.coe_mul, hinv, SubmonoidClass.coe_pow]
    show _ = d • (star (C : Op (Fin N)) * (onQubit j sDagGate : Op (Fin N)) ^ m * (C : Op (Fin N)))
    calc crot N p
        = star (C : Op (Fin N)) * ((C : Op (Fin N)) * crot N p * star (C : Op (Fin N))) *
              (C : Op (Fin N)) := by
          simp only [← mul_assoc, star_mul_self_U, one_mul]
          rw [mul_assoc _ (star (C : Op (Fin N))), star_mul_self_U, mul_one]
      _ = _ := by rw [hconjR, mul_smul_comm, smul_mul_assoc]

/-! ### Phase normalisation, the Pauli group, the normaliser and the centre -/

lemma exists_phase_su (U : UGroup (Fin N)) : ∃ c : ℂ, ‖c‖ = 1 ∧
    c • (U : Op (Fin N)) ∈ Matrix.specialUnitaryGroup (BVec (Fin N)) ℂ := by
  have hdet : ‖(U : Op (Fin N)).det‖ = 1 :=
    CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary U.2)
  have hpos : 0 < Fintype.card (BVec (Fin N)) := Fintype.card_pos
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq ((U : Op (Fin N)).det)⁻¹ hpos
  have hcn : ‖c‖ = 1 := by
    have := congrArg norm hc
    rw [norm_pow, norm_inv, hdet, inv_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg c) hpos.ne').mp this
  refine ⟨c, hcn, ?_⟩
  rw [Matrix.mem_specialUnitaryGroup_iff]
  constructor
  · rw [Matrix.mem_unitaryGroup_iff, star_smul, smul_mul_smul_comm, mul_star_self_U]
    have : c * star c = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hcn]; norm_num
    rw [this, one_smul]
  · have hd0 : (U : Op (Fin N)).det ≠ 0 := by
      intro h; rw [h, norm_zero] at hdet; exact zero_ne_one hdet
    rw [Matrix.det_smul, hc, inv_mul_cancel₀ hd0]

def pOf (a b : BVec (Fin N)) : Fin N → Fin 4 := fun i =>
  if a i = 1 then (if b i = 1 then 2 else 1) else (if b i = 1 then 3 else 0)

lemma axv_pOf (a b : BVec (Fin N)) : axv (pOf N a b) = a := by
  funext i; simp only [axv, pOf]
  rcases zc2 (a i) with h | h <;> rcases zc2 (b i) with h' | h' <;> simp [h, h', axq]

lemma bzv_pOf (a b : BVec (Fin N)) : bzv (pOf N a b) = b := by
  funext i; simp only [bzv, pOf]
  rcases zc2 (a i) with h | h <;> rcases zc2 (b i) with h' | h' <;> simp [h, h', bzq]

lemma I_pow_mod (k : ℕ) : I ^ k = I ^ (k % 4) := by
  conv_lhs => rw [← Nat.mod_add_div k 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, mul_one]

lemma SP_iff (M : Op (Fin N)) :
    (∃ k : Fin 4, ∃ p : Fin N → Fin 4, M = I ^ (k : ℕ) • cpauli p) ↔
      M ∈ (pauliGroupSet : Set (Op (Fin N))) := by
  constructor
  · rintro ⟨k, p, rfl⟩
    refine ⟨axv p, bzv p, k + nY p, ?_⟩
    rw [cpauli_eq, smul_smul, pow_add]
  · rintro ⟨a, b, m, rfl⟩
    have h := cpauli_eq (pOf N a b)
    rw [axv_pOf, bzv_pOf] at h
    refine ⟨⟨(m + 3 * nY (pOf N a b)) % 4, Nat.mod_lt _ (by norm_num)⟩, pOf N a b, ?_⟩
    rw [h, smul_smul, ← I_pow_mod, ← pow_add]
    have : m + 3 * nY (pOf N a b) + nY (pOf N a b) = m + 4 * nY (pOf N a b) := by ring
    rw [this, pow_add, pow_mul, Complex.I_pow_four, one_pow, mul_one]

lemma PG_finite : (pauliGroupSet : Set (Op (Fin N))).Finite := by
  have : (pauliGroupSet : Set (Op (Fin N))) = Set.range
      (fun t : Fin 4 × BVec (Fin N) × BVec (Fin N) => I ^ (t.1 : ℕ) • pauliXZ t.2.1 t.2.2) := by
    ext M; constructor
    · rintro ⟨a, b, k, rfl⟩
      exact ⟨(⟨k % 4, Nat.mod_lt _ (by norm_num)⟩, a, b), by simp [I_pow_mod k]⟩
    · rintro ⟨t, rfl⟩; exact ⟨t.2.1, t.2.2, t.1, rfl⟩
  rw [this]; exact Set.finite_range _

lemma clifford_inv (U : UGroup (Fin N)) (hU : U ∈ cliffordSet) :
    ∀ Q ∈ (pauliGroupSet : Set (Op (Fin N))), star (U : Op (Fin N)) * Q * (U : Op (Fin N)) ∈
      (pauliGroupSet : Set (Op (Fin N))) := by
  set f : Op (Fin N) → Op (Fin N) := fun P => (U : Op (Fin N)) * P * star (U : Op (Fin N))
  have hm : Set.MapsTo f pauliGroupSet pauliGroupSet := fun P hP => hU P hP
  have hinj : Set.InjOn f pauliGroupSet := by
    intro P _ Q _ h
    have := congrArg (fun M => star (U : Op (Fin N)) * M * (U : Op (Fin N))) h
    simp only [f, ← mul_assoc, star_mul_self_U, one_mul] at this
    simpa only [mul_assoc, star_mul_self_U, mul_one] using this
  have hb := ((PG_finite N).injOn_iff_bijOn_of_mapsTo hm).mp hinj
  intro Q hQ
  obtain ⟨P, hP, rfl⟩ := hb.surjOn hQ
  simp only [f, ← mul_assoc, star_mul_self_U, one_mul]
  simpa only [mul_assoc, star_mul_self_U, mul_one] using hP

lemma permOp_mul_apply' (f : BVec (Fin N) → BVec (Fin N)) (hf : ∀ x, f (f x) = x) (M : Op (Fin N))
    (x y : BVec (Fin N)) : (permOp f * M) x y = M (f x) y := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (f x)]
  · simp [permOp_apply, hf]
  · intro w _ hw; rw [permOp_apply, if_neg (fun h => hw (by rw [h, hf]))]; simp
  · intro h; exact absurd (Finset.mem_univ _) h

lemma mul_permOp_apply' (f : BVec (Fin N) → BVec (Fin N)) (M : Op (Fin N))
    (x y : BVec (Fin N)) : (M * permOp f) x y = M x (f y) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (f y)]
  · simp [permOp_apply]
  · intro w _ hw; rw [permOp_apply, if_neg hw]; simp
  · intro h; exact absurd (Finset.mem_univ _) h

lemma pauliZ_mem (b : BVec (Fin N)) : pauliZ b ∈ Matrix.unitaryGroup (BVec (Fin N)) ℂ := by
  unfold pauliZ; apply diag_unitary; intro x
  rcases zc2 (b ⬝ᵥ x) with h | h <;> rw [h] <;> simp [val_zero2, val_one2]

lemma pauliX_mem (a : BVec (Fin N)) : pauliX a ∈ Matrix.unitaryGroup (BVec (Fin N)) ℂ := by
  rw [pauliX_eq]; apply permOp_invol_mem; intro x; rw [add_assoc, add_self2, add_zero]

def suM (z : ConstGapCircuits.SU N) : Op (Fin N) := z.1

lemma comm_all_unitary (z : ConstGapCircuits.SU N)
    (hz : z ∈ Subgroup.center (ConstGapCircuits.SU N)) (W : UGroup (Fin N)) :
    suM N z * (W : Op (Fin N)) = (W : Op (Fin N)) * suM N z := by
  obtain ⟨c, hc, hsu⟩ := exists_phase_su N W
  have h := congrArg Subtype.val (Subgroup.mem_center_iff.mp hz ⟨c • (W : Op (Fin N)), hsu⟩)
  change (c • (W : Op (Fin N))) * suM N z = suM N z * (c • (W : Op (Fin N))) at h
  rw [smul_mul_assoc, mul_smul_comm] at h
  have hc0 : c ≠ 0 := by intro h0; rw [h0, norm_zero] at hc; exact zero_ne_one hc
  exact (smul_right_injective _ hc0 h).symm

lemma center_scalar (z : ConstGapCircuits.SU N)
    (hz : z ∈ Subgroup.center (ConstGapCircuits.SU N)) :
    ∃ d : ℂ, ‖d‖ = 1 ∧ suM N z = d • (1 : Op (Fin N)) := by
  set M : Op (Fin N) := suM N z with hM
  have hoff : ∀ x y : BVec (Fin N), x ≠ y → M x y = 0 := by
    intro x y hxy
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra h; push Not at h; exact hxy (funext h)
    have h := comm_all_unitary N z hz ⟨pauliZ (Pi.single i 1), pauliZ_mem N _⟩
    have h2 := congrFun (congrFun h x) y
    change (M * pauliZ (Pi.single i 1)) x y = (pauliZ (Pi.single i 1) * M) x y at h2
    unfold pauliZ at h2
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, dotProduct_comm, dot_single, dotProduct_comm,
      dot_single] at h2
    rcases zc2 (x i) with h1 | h1 <;> rcases zc2 (y i) with h3 | h3 <;> rw [h1, h3] at h2 <;>
      simp only [val_zero2, val_one2, pow_zero, pow_one, mul_one, one_mul, mul_neg, neg_mul] at h2
    · exact absurd (h1.trans h3.symm) hi
    · linear_combination (-1/2 : ℂ) * h2
    · linear_combination (1/2 : ℂ) * h2
    · exact absurd (h1.trans h3.symm) hi
  have hdiag : ∀ x : BVec (Fin N), M x x = M 0 0 := by
    intro x
    have h := comm_all_unitary N z hz ⟨pauliX x, pauliX_mem N _⟩
    have h2 := congrFun (congrFun h 0) x
    change (M * pauliX x) 0 x = (pauliX x * M) 0 x at h2
    rw [pauliX_eq, mul_permOp_apply', permOp_mul_apply' N _ (fun w => by
      rw [add_assoc, add_self2, add_zero])] at h2
    simp only [add_self2, zero_add] at h2
    exact h2.symm
  have hMeq : M = M 0 0 • (1 : Op (Fin N)) := by
    ext x y
    rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hxy : x = y
    · subst hxy; rw [if_pos rfl, mul_one, hdiag]
    · rw [if_neg hxy, mul_zero, hoff x y hxy]
  refine ⟨M 0 0, ?_, hMeq⟩
  have hu : M * star M = 1 :=
    Unitary.mul_star_self_of_mem (Matrix.mem_specialUnitaryGroup_iff.mp z.2).1
  rw [hMeq, star_smul, star_one, smul_mul_smul_comm, mul_one] at hu
  have h00 := congrFun (congrFun hu 0) 0
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq] at h00
  have : ‖M 0 0‖ ^ 2 = 1 := by exact_mod_cast h00
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).mp this

lemma conj_phase (U : UGroup (Fin N)) (c : ℂ) (hc : ‖c‖ = 1) (M : Op (Fin N)) :
    (c • (U : Op (Fin N))) * M * star (c • (U : Op (Fin N))) =
      (U : Op (Fin N)) * M * star (U : Op (Fin N)) := by
  have hcc : c * star c = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]; norm_num
  rw [star_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, hcc, one_smul]

lemma V_mem_clifford (U : UGroup (Fin N)) (hU : U ∈ cliffordSet) (c : ℂ) (hc : ‖c‖ = 1)
    (hsu : c • (U : Op (Fin N)) ∈ Matrix.specialUnitaryGroup (BVec (Fin N)) ℂ) :
    (⟨c • (U : Op (Fin N)), hsu⟩ : ConstGapCircuits.SU N) ∈ ConstGapCircuits.clifford N := by
  show _ ∈ Subgroup.normalizer (ConstGapCircuits.specialPauliSet N)
  rw [Subgroup.mem_set_normalizer_iff]
  intro n
  set V : ConstGapCircuits.SU N := ⟨c • (U : Op (Fin N)), hsu⟩ with hV
  have hconj : suM N (V * n * V⁻¹) = (U : Op (Fin N)) * suM N n * star (U : Op (Fin N)) := by
    show (c • (U : Op (Fin N))) * suM N n * star (c • (U : Op (Fin N))) = _
    exact conj_phase N U c hc _
  have hSP : ∀ m : ConstGapCircuits.SU N, m ∈ ConstGapCircuits.specialPauliSet N ↔
      suM N m ∈ (pauliGroupSet : Set (Op (Fin N))) := fun m => SP_iff N (suM N m)
  constructor
  · intro hn
    rw [hSP, hconj]
    exact hU _ ((hSP n).mp hn)
  · intro hn
    rw [hSP, hconj] at hn
    have h := clifford_inv N U hU _ hn
    rw [hSP]
    simp only [← mul_assoc, star_mul_self_U, one_mul] at h
    simpa only [mul_assoc, star_mul_self_U, mul_one] using h

theorem clifford_gen (hN : 1 ≤ N) : GeneratesCliffordModPhase (q37CliffordGens N) := by
  refine ⟨gens_clifford N, ?_⟩
  intro U hU
  obtain ⟨c, hc, hsu⟩ := exists_phase_su N U
  set V : ConstGapCircuits.SU N := ⟨c • (U : Op (Fin N)), hsu⟩ with hV
  have hVc : V ∈ ConstGapCircuits.clifford N := V_mem_clifford N U hU c hc hsu
  set W : ConstGapCircuits.Cl N := ⟨V, hVc⟩ with hW
  have hWmem : W ∈ Subgroup.closure {U : ConstGapCircuits.Cl N |
      (∃ p : ConstGapCircuits.PauliIndex N,
        ((U : ConstGapCircuits.SU N) : ConstGapCircuits.Mat N) =
          ConstGapCircuits.rotation p.val (Real.pi / 4)) ∨
      (U : ConstGapCircuits.SU N) ∈ Subgroup.center (ConstGapCircuits.SU N)} := by
    rw [ConstGapCircuits.CG.clifford_closure_rotations N hN]; exact Subgroup.mem_top _
  have key : ∀ X ∈ Subgroup.closure {U : ConstGapCircuits.Cl N |
      (∃ p : ConstGapCircuits.PauliIndex N,
        ((U : ConstGapCircuits.SU N) : ConstGapCircuits.Mat N) =
          ConstGapCircuits.rotation p.val (Real.pi / 4)) ∨
      (U : ConstGapCircuits.SU N) ∈ Subgroup.center (ConstGapCircuits.SU N)},
      PhaseGen N (q37CliffordGens N) (suM N (X : ConstGapCircuits.SU N)) := by
    intro X hX
    induction hX using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with ⟨p, hp⟩ | hz
      · have : suM N (x : ConstGapCircuits.SU N) = crot N p.val := hp
        rw [this]; exact rot_mem N p.val p.property
      · obtain ⟨d, hd, hdz⟩ := center_scalar N _ hz
        exact ⟨1, Subgroup.one_mem _, d, hd, by rw [hdz]; rfl⟩
    | one => exact ⟨1, Subgroup.one_mem _, 1, norm_one, by rw [one_smul]; rfl⟩
    | mul x y _ _ hx hy =>
      obtain ⟨g, hg, d, hd, hxd⟩ := hx
      obtain ⟨g', hg', d', hd', hyd⟩ := hy
      refine ⟨g * g', Subgroup.mul_mem _ hg hg', d * d', by rw [norm_mul, hd, hd', one_mul], ?_⟩
      show suM N (x : ConstGapCircuits.SU N) * suM N (y : ConstGapCircuits.SU N) = _
      rw [hxd, hyd, smul_mul_smul_comm, Submonoid.coe_mul]
    | inv x _ hx =>
      obtain ⟨g, hg, d, hd, hxd⟩ := hx
      refine ⟨g⁻¹, Subgroup.inv_mem _ hg, star d, by rw [norm_star, hd], ?_⟩
      show star (suM N (x : ConstGapCircuits.SU N)) = _
      rw [hxd, star_smul, ← Unitary.coe_star, Unitary.star_eq_inv]
  obtain ⟨g, hg, d, hd, hVd⟩ := key W hWmem
  have hc0 : c ≠ 0 := by intro h0; rw [h0, norm_zero] at hc; exact zero_ne_one hc
  refine ⟨g, hg, c⁻¹ * d, by rw [norm_mul, norm_inv, hc, hd, inv_one, one_mul], ?_⟩
  have hV' : suM N (W : ConstGapCircuits.SU N) = c • (U : Op (Fin N)) := rfl
  rw [hV'] at hVd
  rw [← smul_smul, ← hVd, smul_smul, inv_mul_cancel₀ hc0, one_smul]

end Rot

end GenAux

namespace WAux

noncomputable def tD : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; 0, ((Real.sqrt 2 / 2 : ℝ) : ℂ) - ((Real.sqrt 2 / 2 : ℝ) : ℂ) * I]
noncomputable def vD : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((Real.sqrt 2 / 2 : ℝ) : ℂ), ((Real.sqrt 2 / 2 : ℝ) : ℂ) * I;
     ((Real.sqrt 2 / 2 : ℝ) : ℂ) * I, ((Real.sqrt 2 / 2 : ℝ) : ℂ)]
noncomputable def sD : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -I]

lemma exp_pi4 : Complex.exp (-(((Real.pi / 4 : ℝ) : ℂ)) * I) =
    ((Real.sqrt 2 / 2 : ℝ) : ℂ) - ((Real.sqrt 2 / 2 : ℝ) : ℂ) * I := by
  have : -(((Real.pi / 4 : ℝ) : ℂ)) * I = ((-(Real.pi / 4) : ℝ) : ℂ) * I := by push_cast; ring
  rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
    Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
  push_cast; ring

lemma exp_pi4' : Complex.exp (-(↑Real.pi / 4 * I)) =
    ((Real.sqrt 2 / 2 : ℝ) : ℂ) - ((Real.sqrt 2 / 2 : ℝ) : ℂ) * I := by
  rw [← exp_pi4]; congr 1; push_cast; ring

lemma inv_sqrt2 : ((Real.sqrt 2)⁻¹ : ℝ) = Real.sqrt 2 / 2 := by
  field_simp
  rw [Real.sq_sqrt (by norm_num)]

lemma tD_eq : (tDagGate : Matrix (Fin 2) (Fin 2) ℂ) = tD := by
  ext i j; fin_cases i <;> fin_cases j
  · rfl
  · rfl
  · rfl
  · show (if (1 : ZMod 2) = 0 then (1 : ℂ) else Complex.exp (-(((Real.pi / 4 : ℝ) : ℂ)) * I)) = _
    rw [if_neg (by decide), exp_pi4]; rfl

lemma vD_eq : (sqrtXDagGate : Matrix (Fin 2) (Fin 2) ℂ) = vD := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sqrtXDagGate, vD, inv_sqrt2] <;> rfl

lemma sD_eq : (sDagGate : Matrix (Fin 2) (Fin 2) ℂ) = sD := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sDagGate, sD] <;> rfl

noncomputable def g4m : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((2 + Real.sqrt 2) / 4 : ℝ) - ((Real.sqrt 2 / 4 : ℝ) : ℂ) * Complex.I,
     -(((Real.sqrt 2 - 2) / 4 : ℝ) : ℂ) + ((Real.sqrt 2 / 4 : ℝ) : ℂ) * Complex.I;
     (((Real.sqrt 2 - 2) / 4 : ℝ) : ℂ) + ((Real.sqrt 2 / 4 : ℝ) : ℂ) * Complex.I,
     ((2 + Real.sqrt 2) / 4 : ℝ) + ((Real.sqrt 2 / 4 : ℝ) : ℂ) * Complex.I]

noncomputable def g5m : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((2 + Real.sqrt 2) / 4 : ℝ) + ((Real.sqrt 2 / 4 : ℝ) : ℂ) * Complex.I,
     -(((2 - Real.sqrt 2) / 4 : ℝ) : ℂ) - ((Real.sqrt 2 / 4 : ℝ) : ℂ) * Complex.I;
     (((2 - Real.sqrt 2) / 4 : ℝ) : ℂ) - ((Real.sqrt 2 / 4 : ℝ) : ℂ) * Complex.I,
     ((2 + Real.sqrt 2) / 4 : ℝ) - ((Real.sqrt 2 / 4 : ℝ) : ℂ) * Complex.I]

lemma s2sq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; push_cast; ring

lemma g4_word : g4m = tD * vD * sD * sD * tD * vD * sD := by
  have h2 := s2sq
  have h3 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 3 = 2 * (Real.sqrt 2 : ℂ) := by rw [pow_succ, h2]
  have h4 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 4 = 4 := by rw [show 4 = 2 * 2 by rfl, pow_mul, h2]; norm_num
  have h5 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 5 = 4 * (Real.sqrt 2 : ℂ) := by rw [pow_succ, h4]
  have h6 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 6 = 8 := by rw [pow_succ, h5]; ring_nf; rw [h2]; norm_num
  have hI3 : I ^ 3 = -I := by rw [pow_succ, Complex.I_sq]; ring
  have hI4 : I ^ 4 = 1 := Complex.I_pow_four
  have hI5 : I ^ 5 = I := by rw [pow_succ, hI4, one_mul]
  have hI6 : I ^ 6 = -1 := by rw [pow_succ, hI5, Complex.I_mul_I]
  have hI7 : I ^ 7 = -I := by rw [pow_succ, hI6]; ring
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [g4m, tD, vD, sD, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;>
    simp only [h2, h3, h4, h5, h6, Complex.I_sq, hI3, hI4, hI5, hI6, hI7] <;> ring_nf

lemma g5_word : g5m = sD * vD * sD * tD * vD * sD * tD := by
  have h2 := s2sq
  have h3 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 3 = 2 * (Real.sqrt 2 : ℂ) := by rw [pow_succ, h2]
  have h4 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 4 = 4 := by rw [show 4 = 2 * 2 by rfl, pow_mul, h2]; norm_num
  have h5 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 5 = 4 * (Real.sqrt 2 : ℂ) := by rw [pow_succ, h4]
  have h6 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 6 = 8 := by rw [pow_succ, h5]; ring_nf; rw [h2]; norm_num
  have hI3 : I ^ 3 = -I := by rw [pow_succ, Complex.I_sq]; ring
  have hI4 : I ^ 4 = 1 := Complex.I_pow_four
  have hI5 : I ^ 5 = I := by rw [pow_succ, hI4, one_mul]
  have hI6 : I ^ 6 = -1 := by rw [pow_succ, hI5, Complex.I_mul_I]
  have hI7 : I ^ 7 = -I := by rw [pow_succ, hI6]; ring
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [g5m, tD, vD, sD, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;>
    simp only [h2, h3, h4, h5, h6, Complex.I_sq, hI3, hI4, hI5, hI6, hI7] <;> ring_nf


lemma sq_red : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 ∧ ((Real.sqrt 2 : ℝ) : ℂ) ^ 3 = 2 * (Real.sqrt 2 : ℂ) ∧
    ((Real.sqrt 2 : ℝ) : ℂ) ^ 4 = 4 := by
  have h2 := s2sq
  refine ⟨h2, by rw [pow_succ, h2], by rw [show 4 = 2 * 2 by rfl, pow_mul, h2]; norm_num⟩

lemma su_g4 : g4m ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  obtain ⟨h2, h3, h4⟩ := sq_red
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [g4m, Matrix.mul_apply, Fin.sum_univ_two, Complex.conj_ofReal, map_ofNat] <;> ring_nf <;>
      (try simp only [h2, h3, h4, Complex.I_sq]) <;> (try ring_nf)
  · simp [g4m, Matrix.det_fin_two]; ring_nf; (try simp only [h2, h3, h4, Complex.I_sq]); ring_nf

lemma su_g5 : g5m ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  obtain ⟨h2, h3, h4⟩ := sq_red
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [g5m, Matrix.mul_apply, Fin.sum_univ_two, Complex.conj_ofReal, map_ofNat] <;> ring_nf <;>
      (try simp only [h2, h3, h4, Complex.I_sq]) <;> (try ring_nf)
  · simp [g5m, Matrix.det_fin_two]; ring_nf; (try simp only [h2, h3, h4, Complex.I_sq]); ring_nf

lemma star_g4 : star g4m = g5m := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [g4m, g5m, Complex.conj_ofReal] <;> ring_nf

lemma star_g5 : star g5m = g4m := by
  rw [← star_g4, star_star]

noncomputable def m0 : Matrix (Fin 2) (Fin 2) ℂ := !![0, Complex.I; Complex.I, 0]
noncomputable def m1 : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; -Complex.I, 0]
noncomputable def m2 : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 0; 0, -Complex.I]
noncomputable def m3 : Matrix (Fin 2) (Fin 2) ℂ := !![-Complex.I, 0; 0, Complex.I]

lemma su_m0 : m0 ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;> simp [m0, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [m0, Matrix.det_fin_two]
lemma su_m1 : m1 ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;> simp [m1, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [m1, Matrix.det_fin_two]
lemma su_m2 : m2 ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;> simp [m2, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [m2, Matrix.det_fin_two]
lemma su_m3 : m3 ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;> simp [m3, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [m3, Matrix.det_fin_two]
lemma star_m0 : star m0 = m1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [m0, m1]
lemma star_m1 : star m1 = m0 := by rw [← star_m0, star_star]
lemma star_m2 : star m2 = m3 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [m2, m3]
lemma star_m3 : star m3 = m2 := by rw [← star_m2, star_star]

lemma m0_word : m0 = vD * vD := by
  obtain ⟨h2, h3, h4⟩ := sq_red
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [m0, vD, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;>
    simp only [h2, h3, h4, Complex.I_sq] <;> ring_nf
lemma m1_word : m1 = (-1 : ℂ) • (vD * vD) := by
  rw [← m0_word]; ext i j; fin_cases i <;> fin_cases j <;> simp [m0, m1]
lemma m2_word : m2 = I • (sD * sD) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [m2, sD, Matrix.mul_apply, Fin.sum_univ_two]
lemma m3_word : m3 = (-I) • (sD * sD) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [m3, sD, Matrix.mul_apply, Fin.sum_univ_two]

end WAux

namespace UnivAux

open GenAux WAux

variable (N : ℕ)

/-! ### `onQubit` is a continuous multiplicative embedding -/

lemma agree_iff' (k : Fin N) (x y : BVec (Fin N)) :
    (∀ j, j ≠ k → x j = y j) ↔ y = Function.update x k (y k) := by
  constructor
  · intro h; funext j; by_cases hj : j = k
    · subst hj; simp
    · rw [Function.update_of_ne hj]; exact (h j hj).symm
  · intro h j hj; rw [h, Function.update_of_ne hj]

lemma sum_off' {M : Type*} [AddCommMonoid M] (k : Fin N) (x : BVec (Fin N)) (f : BVec (Fin N) → M)
    (hf : ∀ z, ¬ (∀ j, j ≠ k → x j = z j) → f z = 0) :
    ∑ z, f z = ∑ b : ZMod 2, f (Function.update x k b) := by
  have hinj : Function.Injective (fun b : ZMod 2 => Function.update x k b) := by
    intro b b' h; have := congrFun h k; simpa using this
  rw [← Finset.sum_image (fun b _ b' _ h => hinj h)]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro z _ hz
  apply hf
  intro h
  apply hz
  rw [Finset.mem_image]
  exact ⟨z k, Finset.mem_univ _, ((agree_iff' N k x z).mp h).symm⟩

lemma onQubit_mul (k : Fin N) (A B : Gate1) :
    (onQubit k A : Op (Fin N)) * onQubit k B = onQubit k (A * B) := by
  ext x y
  rw [Matrix.mul_apply, sum_off' N k x]
  · have key : ∀ b : ZMod 2, (onQubit k A : Op (Fin N)) x (Function.update x k b) *
        (onQubit k B : Op (Fin N)) (Function.update x k b) y =
        A (x k) b * (if ∀ j, j ≠ k → x j = y j then B b (y k) else 0) := by
      intro b
      have h1 : ∀ j, j ≠ k → x j = Function.update x k b j :=
        fun j hj => (Function.update_of_ne hj _ _).symm
      have e1 : (onQubit k A : Op (Fin N)) x (Function.update x k b) = A (x k) b := by
        simp only [onQubit, Matrix.of_apply]; rw [if_pos h1, Function.update_self]
      have e2 : (onQubit k B : Op (Fin N)) (Function.update x k b) y =
          if (∀ j, j ≠ k → x j = y j) then B b (y k) else 0 := by
        simp only [onQubit, Matrix.of_apply, Function.update_self]
        congr 1; apply propext; constructor
        · intro h j hj; rw [← h j hj, Function.update_of_ne hj]
        · intro h j hj; rw [Function.update_of_ne hj]; exact h j hj
      rw [e1, e2]
    rw [Finset.sum_congr rfl (fun b _ => key b)]
    by_cases hxy : ∀ j, j ≠ k → x j = y j
    · simp only [if_pos hxy, onQubit, Matrix.of_apply, Matrix.mul_apply, mul_ite, mul_zero]
    · simp only [if_neg hxy, onQubit, Matrix.of_apply, mul_zero, Finset.sum_const_zero]
  · intro z hz; simp [onQubit, hz]

lemma onQubit_one (k : Fin N) : (onQubit k (1 : Gate1) : Op (Fin N)) = 1 := by
  ext x y
  simp only [onQubit, Matrix.of_apply, Matrix.one_apply]
  by_cases h : ∀ j, j ≠ k → x j = y j
  · rw [if_pos h]
    by_cases hk : x k = y k
    · have hxy : x = y := by
        funext j; by_cases hj : j = k
        · subst hj; exact hk
        · exact h j hj
      rw [if_pos hk, if_pos hxy]
    · rw [if_neg hk, if_neg]; intro hxy; exact hk (congrFun hxy k)
  · rw [if_neg h, if_neg]; rintro rfl; exact h fun _ _ => rfl

lemma onQubit_smul (k : Fin N) (c : ℂ) (A : Gate1) :
    (onQubit k (c • A) : Op (Fin N)) = c • onQubit k A := by
  ext x y; simp only [onQubit, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

lemma continuous_onQubit (k : Fin N) :
    Continuous (fun A : Matrix (Fin 2) (Fin 2) ℂ => (onQubit k A : Op (Fin N))) := by
  apply continuous_matrix
  intro x y
  simp only [onQubit, Matrix.of_apply]
  split_ifs
  · exact continuous_id.matrix_elem _ _
  · exact continuous_const

lemma sc_onQubit (k : Fin N) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (SuperconductingQC.onQubit k A : Op (Fin N)) = onQubit k A := by
  ext x y; simp only [SuperconductingQC.onQubit, onQubit, Matrix.of_apply]
  congr 1

lemma sc_onPair (i j : Fin N) (hij : i ≠ j) :
    (SuperconductingQC.onPair i j SuperconductingQC.CNOT : Op (Fin N)) = cnotGate i j := by
  ext x y
  change (if ∀ l, l ≠ i → l ≠ j → x l = y l then
      (if x i = y i ∧ x j = y j + y i then (1 : ℂ) else 0) else 0) =
    (if x = Function.update y j (y j + y i) then 1 else 0)
  by_cases h : x = Function.update y j (y j + y i)
  · rw [if_pos h]
    subst h
    have h1 : ∀ l, l ≠ i → l ≠ j → Function.update y j (y j + y i) l = y l :=
      fun l _ hl => Function.update_of_ne hl _ _
    rw [if_pos h1]
    simp [Function.update_of_ne hij, Function.update_self]
  · rw [if_neg h]
    by_cases h1 : ∀ l, l ≠ i → l ≠ j → x l = y l
    · rw [if_pos h1, if_neg]
      rintro ⟨hi, hj⟩
      apply h; funext l
      by_cases hl : l = j
      · subst hl; simp only [Function.update_self]; exact hj
      · rw [Function.update_of_ne hl]
        by_cases hli : l = i
        · subst hli; exact hi
        · exact h1 l hli hl
    · rw [if_neg h1]

lemma onQubit_mul' (k : Fin N) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    (onQubit k (A * B : Matrix (Fin 2) (Fin 2) ℂ) : Op (Fin N)) = onQubit k A * onQubit k B :=
  (onQubit_mul N k A B).symm

/-! ### The phase subgroup -/

def phaseSub (G : Set (UGroup (Fin N))) : Subgroup (UGroup (Fin N)) where
  carrier := generatedModPhase G
  one_mem' := ⟨1, Subgroup.one_mem _, 1, norm_one, by rw [one_smul]⟩
  mul_mem' := by
    rintro x y ⟨g, hg, c, hc, hx⟩ ⟨h, hh, d, hd, hy⟩
    refine ⟨g * h, Subgroup.mul_mem _ hg hh, c * d, by rw [norm_mul, hc, hd, one_mul], ?_⟩
    rw [Submonoid.coe_mul, Submonoid.coe_mul, hx, hy, smul_mul_smul_comm]
  inv_mem' := by
    rintro x ⟨g, hg, c, hc, hx⟩
    refine ⟨g⁻¹, Subgroup.inv_mem _ hg, star c, by rw [norm_star, hc], ?_⟩
    rw [← Unitary.star_eq_inv, Unitary.coe_star, hx, star_smul, ← Unitary.coe_star,
      Unitary.star_eq_inv]

def InH (G : Set (UGroup (Fin N))) (M : Op (Fin N)) : Prop := ∃ h ∈ phaseSub N G, (h : Op (Fin N)) = M

lemma InH_one (G : Set (UGroup (Fin N))) : InH N G 1 := ⟨1, Subgroup.one_mem _, rfl⟩

lemma InH_mul (G : Set (UGroup (Fin N))) {M M' : Op (Fin N)} (h1 : InH N G M) (h2 : InH N G M') :
    InH N G (M * M') := by
  obtain ⟨h, hh, rfl⟩ := h1; obtain ⟨h', hh', rfl⟩ := h2
  exact ⟨h * h', Subgroup.mul_mem _ hh hh', rfl⟩

lemma InH_gen (G : Set (UGroup (Fin N))) (g : UGroup (Fin N)) (hg : g ∈ G) :
    InH N G (g : Op (Fin N)) :=
  ⟨g, ⟨g, Subgroup.subset_closure hg, 1, norm_one, by rw [one_smul]⟩, rfl⟩

lemma InH_smul (G : Set (UGroup (Fin N))) {M : Op (Fin N)} (h1 : InH N G M) (d : ℂ) (hd : ‖d‖ = 1) :
    InH N G (d • M) := by
  obtain ⟨h, ⟨g, hg, c, hc, hhc⟩, rfl⟩ := h1
  have hdd : d * star d = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hd]; norm_num
  have hu : d • (h : Op (Fin N)) ∈ Matrix.unitaryGroup (BVec (Fin N)) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, star_smul, smul_mul_smul_comm, hdd, one_smul,
      GenAux.mul_star_self_U]
  refine ⟨⟨d • (h : Op (Fin N)), hu⟩, ⟨g, hg, d * c, by rw [norm_mul, hd, hc, one_mul], ?_⟩, rfl⟩
  show d • (h : Op (Fin N)) = _
  rw [hhc, smul_smul]

/-! ### The six generators of `GL2QFT` on one qubit -/

open Classical in
noncomputable def G6 : Finset (SKAlgorithm.Qudit.SU 2) :=
  {⟨m0, su_m0⟩, ⟨m1, su_m1⟩, ⟨m2, su_m2⟩, ⟨m3, su_m3⟩, ⟨g4m, su_g4⟩, ⟨g5m, su_g5⟩}

lemma inv_su (A B : Matrix (Fin 2) (Fin 2) ℂ) (hA : A ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (hB : B ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) (h : star A = B) :
    (⟨A, hA⟩ : SKAlgorithm.Qudit.SU 2)⁻¹ = ⟨B, hB⟩ := Subtype.ext h

lemma G6_inv : ∀ g ∈ G6, g⁻¹ ∈ G6 := by
  intro g hg
  simp only [G6, Finset.mem_insert, Finset.mem_singleton] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [inv_su _ _ _ su_m1 star_m0]; simp [G6]
  · rw [inv_su _ _ _ su_m0 star_m1]; simp [G6]
  · rw [inv_su _ _ _ su_m3 star_m2]; simp [G6]
  · rw [inv_su _ _ _ su_m2 star_m3]; simp [G6]
  · rw [inv_su _ _ _ su_g5 star_g4]; simp [G6]
  · rw [inv_su _ _ _ su_g4 star_g5]; simp [G6]

lemma G6_IS : SKAlgorithm.Qudit.IsInstructionSet G6 := by
  apply GL2QFT.Circuits.sk_cliffordT_isInstructionSet G6 G6_inv
  intro i
  fin_cases i
  · exact ⟨⟨m0, su_m0⟩, by simp [G6], rfl⟩
  · exact ⟨⟨m1, su_m1⟩, by simp [G6], rfl⟩
  · exact ⟨⟨m2, su_m2⟩, by simp [G6], rfl⟩
  · exact ⟨⟨m3, su_m3⟩, by simp [G6], rfl⟩
  · exact ⟨⟨g4m, su_g4⟩, by simp [G6], rfl⟩
  · exact ⟨⟨g5m, su_g5⟩, by simp [G6], rfl⟩

lemma onQubit_smul' (k : Fin N) (c : ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (onQubit k (c • A : Matrix (Fin 2) (Fin 2) ℂ) : Op (Fin N)) = c • onQubit k A :=
  onQubit_smul N k c A

abbrev Gp : Set (UGroup (Fin N)) := q37CliffordGens N ∪ q37TGens N

lemma InH_S (k : Fin N) : InH N (Gp N) (onQubit k sD) := by
  rw [← sD_eq]; exact InH_gen N _ (sDagU N k) (Or.inl (sDagU_mem N k))
lemma InH_V (k : Fin N) : InH N (Gp N) (onQubit k vD) := by
  rw [← vD_eq]; exact InH_gen N _ (sqrtXU N k) (Or.inl (sqrtXU_mem N k))
lemma InH_T (k : Fin N) : InH N (Gp N) (onQubit k tD) := by
  rw [← tD_eq]; exact InH_gen N _ (tDagU N k) (Or.inr ⟨k, rfl⟩)

lemma norm_negI : ‖-I‖ = 1 := by rw [norm_neg, Complex.norm_I]

lemma InH_G6 (k : Fin N) (g : SKAlgorithm.Qudit.SU 2) (hg : g ∈ G6) :
    InH N (Gp N) (onQubit k (g : Matrix (Fin 2) (Fin 2) ℂ)) := by
  simp only [G6, Finset.mem_insert, Finset.mem_singleton] at hg
  have hS := InH_S N k; have hV := InH_V N k; have hT := InH_T N k
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
  · show InH N (Gp N) (onQubit k m0)
    rw [m0_word, onQubit_mul']; exact InH_mul N _ hV hV
  · show InH N (Gp N) (onQubit k m1)
    rw [m1_word, onQubit_smul', onQubit_mul']
    exact InH_smul N _ (InH_mul N _ hV hV) (-1) (by simp)
  · show InH N (Gp N) (onQubit k m2)
    rw [m2_word, onQubit_smul', onQubit_mul']
    exact InH_smul N _ (InH_mul N _ hS hS) I Complex.norm_I
  · show InH N (Gp N) (onQubit k m3)
    rw [m3_word, onQubit_smul', onQubit_mul']
    exact InH_smul N _ (InH_mul N _ hS hS) (-I) norm_negI
  · show InH N (Gp N) (onQubit k g4m)
    rw [g4_word]; simp only [onQubit_mul']
    repeat' first | exact hS | exact hV | exact hT | apply InH_mul
  · show InH N (Gp N) (onQubit k g5m)
    rw [g5_word]; simp only [onQubit_mul']
    repeat' first | exact hS | exact hV | exact hT | apply InH_mul

lemma InH_seq (k : Fin N) (S : List (SKAlgorithm.Qudit.SU 2)) (hS : ∀ g ∈ S, g ∈ G6) :
    InH N (Gp N) (onQubit k ((SKAlgorithm.Qudit.seqUnitary S : SKAlgorithm.Qudit.SU 2) :
      Matrix (Fin 2) (Fin 2) ℂ)) := by
  induction S with
  | nil =>
    have : ((SKAlgorithm.Qudit.seqUnitary ([] : List (SKAlgorithm.Qudit.SU 2)) :
        SKAlgorithm.Qudit.SU 2) : Matrix (Fin 2) (Fin 2) ℂ) = 1 := rfl
    rw [this]; rw [show (onQubit k (1 : Matrix (Fin 2) (Fin 2) ℂ) : Op (Fin N)) = 1 from
      onQubit_one N k]; exact InH_one N _
  | cons g S ih =>
    have : ((SKAlgorithm.Qudit.seqUnitary (g :: S) : SKAlgorithm.Qudit.SU 2) :
        Matrix (Fin 2) (Fin 2) ℂ) = (g : Matrix (Fin 2) (Fin 2) ℂ) *
          ((SKAlgorithm.Qudit.seqUnitary S : SKAlgorithm.Qudit.SU 2) :
            Matrix (Fin 2) (Fin 2) ℂ) := by
      simp [SKAlgorithm.Qudit.seqUnitary, List.prod_cons]
    rw [this, onQubit_mul']
    exact InH_mul N _ (InH_G6 N k g (hS g List.mem_cons_self))
      (ih (fun h hh => hS h (List.mem_cons_of_mem _ hh)))

lemma dense_of_IS (G : Finset (SKAlgorithm.Qudit.SU 2)) (hG : SKAlgorithm.Qudit.IsInstructionSet G)
    (V : SKAlgorithm.Qudit.SU 2) :
    (V : Matrix (Fin 2) (Fin 2) ℂ) ∈ closure {M : Matrix (Fin 2) (Fin 2) ℂ |
      ∃ S : List (SKAlgorithm.Qudit.SU 2), (∀ g ∈ S, g ∈ G) ∧
        M = (SKAlgorithm.Qudit.seqUnitary S : Matrix (Fin 2) (Fin 2) ℂ)} := by
  letI : MetricSpace (Matrix (Fin 2) (Fin 2) ℂ) := Matrix.instL2OpMetricSpace
  letI : NormedAddCommGroup (Matrix (Fin 2) (Fin 2) ℂ) := Matrix.instL2OpNormedAddCommGroup
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨S, hS, hd⟩ := hG.2 V ε hε
  refine ⟨_, ⟨S, hS, rfl⟩, ?_⟩
  rw [dist_eq_norm]
  exact hd

lemma single_mem (W : UGroup (Fin N)) (k : Fin N) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hW : (W : Op (Fin N)) = SuperconductingQC.onQubit k U) :
    W ∈ (phaseSub N (Gp N)).topologicalClosure := by
  rw [← SetLike.mem_coe, Subgroup.topologicalClosure_coe, closure_subtype]
  obtain ⟨c, hc2⟩ := IsAlgClosed.exists_pow_nat_eq U.det (by norm_num : 0 < 2)
  have hdet : ‖U.det‖ = 1 := CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary hU)
  have hcn : ‖c‖ = 1 := by
    have := congrArg norm hc2; rw [norm_pow, hdet] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg c) (by norm_num)).mp this
  have hc0 : c ≠ 0 := by intro h0; rw [h0, norm_zero] at hcn; exact zero_ne_one hcn
  have hcc : c⁻¹ * star c⁻¹ = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_inv, hcn]; norm_num
  have hV : c⁻¹ • U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_specialUnitaryGroup_iff]
    constructor
    · rw [Matrix.mem_unitaryGroup_iff, star_smul, smul_mul_smul_comm, hcc, one_smul,
        Unitary.mul_star_self_of_mem hU]
    · rw [Matrix.det_smul, Fintype.card_fin, ← hc2, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hc0)]
  have hcl := dense_of_IS G6 G6_IS ⟨c⁻¹ • U, hV⟩
  have hφ : Continuous (fun M : Matrix (Fin 2) (Fin 2) ℂ => c • (onQubit k M : Op (Fin N))) :=
    (continuous_onQubit N k).const_smul c
  have hmaps : Set.MapsTo (fun M : Matrix (Fin 2) (Fin 2) ℂ => c • (onQubit k M : Op (Fin N)))
      {M : Matrix (Fin 2) (Fin 2) ℂ | ∃ S : List (SKAlgorithm.Qudit.SU 2), (∀ g ∈ S, g ∈ G6) ∧
        M = (SKAlgorithm.Qudit.seqUnitary S : Matrix (Fin 2) (Fin 2) ℂ)}
      (Subtype.val '' (phaseSub N (Gp N) : Set (UGroup (Fin N)))) := by
    rintro M ⟨S, hS, rfl⟩
    obtain ⟨h, hh, he⟩ := InH_smul N _ (InH_seq N k S hS) c hcn
    exact ⟨h, hh, he⟩
  have := map_mem_closure hφ hcl hmaps
  convert this using 1
  show (W : Op (Fin N)) = c • (onQubit k (c⁻¹ • U : Matrix (Fin 2) (Fin 2) ℂ) : Op (Fin N))
  rw [hW, sc_onQubit, onQubit_smul', smul_smul, mul_inv_cancel₀ hc0, one_smul]

theorem universal (hN : 1 ≤ N) : IsUniversal (q37CliffordGens N ∪ q37TGens N) := by
  have hSC : Subgroup.closure (SuperconductingQC.singleQubitGates N ∪
      SuperconductingQC.twoQubitGateInstances N SuperconductingQC.CNOT) =
        (⊤ : Subgroup (UGroup (Fin N))) := SuperconductingQC.closure_singleQubit_CNOT_eq_top N hN
  have hK : (phaseSub N (Gp N)).topologicalClosure = ⊤ := by
    rw [eq_top_iff, ← hSC]
    refine (Subgroup.closure_le (phaseSub N (Gp N)).topologicalClosure).mpr ?_
    rintro W (⟨k, U, hU, hW⟩ | ⟨i, j, hij, hW⟩)
    · exact single_mem N W k U hU hW
    · apply Subgroup.le_topologicalClosure
      have hWe : W = cnotU N i j hij := Subtype.ext (by rw [hW]; exact sc_onPair N i j hij)
      rw [hWe]
      exact ⟨cnotU N i j hij, Subgroup.subset_closure (Or.inl (cnotU_mem N i j hij)), 1,
        norm_one, by rw [one_smul]⟩
  unfold IsUniversal
  rw [dense_iff_closure_eq]
  have h1 : closure (generatedModPhase (q37CliffordGens N ∪ q37TGens N)) =
      ((phaseSub N (Gp N)).topologicalClosure : Set (UGroup (Fin N))) := by
    rw [Subgroup.topologicalClosure_coe]; rfl
  rw [h1, hK]; rfl

end UnivAux

namespace Q37Aux

abbrev V := BVec (Fin 37)

def vecOf (m : ℕ) : V := fun i => if m.testBit i.val then 1 else 0

def pcR : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, m => m % 2 + pcR k (m / 2)

lemma vecOf_xor (a b : ℕ) : vecOf (a ^^^ b) = vecOf a + vecOf b := by
  funext i
  simp only [vecOf, Nat.testBit_xor, Pi.add_apply]
  cases a.testBit i.val <;> cases b.testBit i.val <;> decide

lemma vecOf_zero : vecOf 0 = 0 := by
  funext i; simp [vecOf]

lemma pcR_eq (k m : ℕ) : pcR k m = ∑ i : Fin k, (if m.testBit i.val then 1 else 0) := by
  induction k generalizing m with
  | zero => simp [pcR]
  | succ k ih =>
    rw [pcR, ih, Fin.sum_univ_succ]
    congr 1
    · simp only [Fin.val_zero, Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [h]
    · apply Finset.sum_congr rfl
      intro i _
      simp only [Fin.val_succ, Nat.testBit_succ]

lemma wt_vecOf (m : ℕ) : wt (vecOf m) = pcR 37 m := by
  rw [pcR_eq]
  unfold wt supp
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i _
  unfold vecOf
  cases m.testBit i.val <;> simp

lemma dot_vecOf (a b : ℕ) : vecOf a ⬝ᵥ vecOf b = ((pcR 37 (a &&& b) : ℕ) : ZMod 2) := by
  rw [pcR_eq]
  unfold dotProduct vecOf
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  simp only [Nat.testBit_land]
  cases a.testBit i.val <;> cases b.testBit i.val <;> simp

lemma natCast_zmod2_eq_one (n : ℕ) : ((n : ℕ) : ZMod 2) = 1 ↔ n % 2 = 1 := by
  rw [← ZMod.natCast_mod n 2]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> rw [h] <;> decide

def XL : List ℕ := [393216, 4294968320, 8589936640, 17179873280, 68719493120, 1179654, 2129929, 33620001, 117440528, 142606416, 3221226240, 34896617600, 276299840, 35458654464, 12885246128, 21485324806, 2215797824, 705960192]
def ZL : List ℕ := [6, 32776, 65568, 4718592, 268959744, 142607104, 167772208, 2684363008, 3305111552, 20979920, 68550736, 94404672, 103809027, 5368718976, 34946973697, 42949675904, 53150224896, 106300457088]
def XbarN : ℕ := 2162806
def ZbarN : ℕ := 1610711425

def getN (l : List ℕ) (i : ℕ) : ℕ := l.getD i 0

lemma mem_perp_iff (Y : Submodule (ZMod 2) V) (v : V) :
    v ∈ perp Y ↔ ∀ y ∈ Y, y ⬝ᵥ v = 0 := Iff.rfl

lemma mem_perp_span {ι : Type*} [Fintype ι] (S : Set (BVec ι)) (v : BVec ι) :
    v ∈ perp (Submodule.span (ZMod 2) S) ↔ ∀ y ∈ S, y ⬝ᵥ v = 0 := by
  constructor
  · intro h y hy
    exact h y (Submodule.subset_span hy)
  · intro h y hy
    induction hy using Submodule.span_induction with
    | mem x hx => exact h x hx
    | zero => exact zero_dotProduct v
    | add x y _ _ hx hy =>
      show (x + y) ⬝ᵥ v = 0
      rw [add_dotProduct]
      rw [show x ⬝ᵥ v = 0 from hx, show y ⬝ᵥ v = 0 from hy, add_zero]
    | smul a x _ hx =>
      show (a • x) ⬝ᵥ v = 0
      rw [smul_dotProduct, show x ⬝ᵥ v = 0 from hx, smul_zero]


lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide


lemma dot_zero_of (a b : ℕ) (h : pcR 37 (a &&& b) % 2 = 0) : vecOf a ⬝ᵥ vecOf b = 0 := by
  rw [dot_vecOf, ← ZMod.natCast_mod, h]; rfl

lemma dot_one_of (a b : ℕ) (h : pcR 37 (a &&& b) % 2 = 1) : vecOf a ⬝ᵥ vecOf b = 1 := by
  rw [dot_vecOf, natCast_zmod2_eq_one]; exact h

def xc (k : Fin 18) : V := vecOf (getN XL k)
def zc (k : Fin 18) : V := vecOf (getN ZL k)

lemma xlist : q37XChecks.map lab = List.ofFn xc := by decide +kernel
lemma zlist : q37ZChecks.map lab = List.ofFn zc := by decide +kernel

lemma SX_eq : q37.SX = Submodule.span (ZMod 2) (Set.range xc) := by
  show Submodule.span (ZMod 2) {v | v ∈ q37XChecks.map lab} = _
  rw [xlist]
  congr 1
  ext v
  exact List.mem_ofFn' xc v

lemma SZ_eq : q37.SZ = Submodule.span (ZMod 2) (Set.range zc) := by
  show Submodule.span (ZMod 2) {v | v ∈ q37ZChecks.map lab} = _
  rw [zlist]
  congr 1
  ext v
  exact List.mem_ofFn' zc v

lemma Xbar_eq : q37Xbar = vecOf XbarN := by decide +kernel
lemma Zbar_eq : q37Zbar = vecOf ZbarN := by decide +kernel

lemma mem_perp_SZ (v : V) : v ∈ perp q37.SZ ↔ ∀ k, zc k ⬝ᵥ v = 0 := by
  rw [SZ_eq, mem_perp_span]
  simp

lemma mem_perp_SX (v : V) : v ∈ perp q37.SX ↔ ∀ k, xc k ⬝ᵥ v = 0 := by
  rw [SX_eq, mem_perp_span]
  simp

lemma xc_mem (k : Fin 18) : xc k ∈ q37.SX := by
  rw [SX_eq]; exact Submodule.subset_span ⟨k, rfl⟩

lemma zc_mem (k : Fin 18) : zc k ∈ q37.SZ := by
  rw [SZ_eq]; exact Submodule.subset_span ⟨k, rfl⟩

lemma valid_nat : ∀ k k' : Fin 18, pcR 37 (getN ZL k &&& getN XL k') % 2 = 0 := by decide +kernel

lemma q37_valid : q37.IsValid := by
  unfold CSSCode.IsValid
  rw [SX_eq, Submodule.span_le]
  rintro _ ⟨k', rfl⟩
  rw [SetLike.mem_coe, mem_perp_SZ]
  intro k
  exact dot_zero_of _ _ (valid_nat k k')

lemma Xbar_perp_nat : ∀ k : Fin 18, pcR 37 (getN ZL k &&& XbarN) % 2 = 0 := by decide +kernel
lemma Zbar_perp_nat : ∀ k : Fin 18, pcR 37 (getN XL k &&& ZbarN) % 2 = 0 := by decide +kernel
lemma XZ_nat : pcR 37 (XbarN &&& ZbarN) % 2 = 1 := by decide +kernel

lemma Xbar_perp : q37Xbar ∈ perp q37.SZ := by
  rw [mem_perp_SZ, Xbar_eq]; intro k; exact dot_zero_of _ _ (Xbar_perp_nat k)

lemma Zbar_perp : q37Zbar ∈ perp q37.SX := by
  rw [mem_perp_SX, Zbar_eq]; intro k; exact dot_zero_of _ _ (Zbar_perp_nat k)

lemma XZ_dot : q37Xbar ⬝ᵥ q37Zbar = 1 := by
  rw [Xbar_eq, Zbar_eq]; exact dot_one_of _ _ XZ_nat


lemma perpSZ_of (a : ℕ) (h : ∀ k : Fin 18, pcR 37 (getN ZL k &&& a) % 2 = 0) :
    vecOf a ∈ perp q37.SZ := by
  rw [mem_perp_SZ]; intro k; exact dot_zero_of _ _ (h k)

lemma perpSX_of (a : ℕ) (h : ∀ k : Fin 18, pcR 37 (getN XL k &&& a) % 2 = 0) :
    vecOf a ∈ perp q37.SX := by
  rw [mem_perp_SX]; intro k; exact dot_zero_of _ _ (h k)


lemma Xbar_notin : q37Xbar ∉ q37.SX := by
  intro h
  have : q37Xbar ⬝ᵥ q37Zbar = 0 := (mem_perp_iff _ _).mp Zbar_perp q37Xbar h
  rw [XZ_dot] at this
  exact absurd this (by decide)

lemma Zbar_notin : q37Zbar ∉ q37.SZ := by
  intro h
  have : q37Zbar ⬝ᵥ q37Xbar = 0 := (mem_perp_iff _ _).mp Xbar_perp q37Zbar h
  rw [dotProduct_comm, XZ_dot] at this
  exact absurd this (by decide)

lemma Xbar_LX : q37Xbar ∈ q37.LX := ⟨Xbar_perp, Xbar_notin⟩
lemma Zbar_LZ : q37Zbar ∈ q37.LZ := ⟨Zbar_perp, Zbar_notin⟩

def xorSel (N : ℕ → ℕ) (κ : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => xorSel N κ k ^^^ (if κ.testBit k then N k else 0)

lemma xorSel_mem (N : ℕ → ℕ) (κ : ℕ) (Y : Submodule (ZMod 2) V) (K : ℕ)
    (hN : ∀ k < K, vecOf (N k) ∈ Y) : ∀ k ≤ K, vecOf (xorSel N κ k) ∈ Y := by
  intro k
  induction k with
  | zero => intro _; rw [xorSel, vecOf_zero]; exact Y.zero_mem
  | succ k ih =>
    intro hk
    rw [xorSel, vecOf_xor]
    apply Y.add_mem (ih (by omega))
    split_ifs
    · exact hN k (by omega)
    · rw [vecOf_zero]; exact Y.zero_mem


/-! ## The code space of `Q37` -/

lemma perpSZ_eq : perp q37.SZ = q37.SX ⊔ Submodule.span (ZMod 2) {q37Xbar} := by
  have hle : q37.SX ⊔ Submodule.span (ZMod 2) {q37Xbar} ≤ perp q37.SZ := by
    apply sup_le q37_valid
    rw [Submodule.span_le, Set.singleton_subset_iff]
    exact Xbar_perp
  have hinf : q37.SX ⊓ Submodule.span (ZMod 2) {q37Xbar} = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_inf, Submodule.mem_span_singleton] at hx
    obtain ⟨hx1, c, rfl⟩ := hx
    rw [Submodule.mem_bot]
    rcases zmod2_cases c with h | h
    · rw [h, zero_smul]
    · rw [h, one_smul] at hx1; exact absurd hx1 Xbar_notin
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq q37.SX (Submodule.span (ZMod 2) {q37Xbar})
  rw [hinf, finrank_bot, add_zero, finrank_span_singleton] at h1
  · have hk := q37_distance.2.1
    unfold CSSCode.numLogical at hk
    symm
    apply Submodule.eq_of_le_of_finrank_eq hle
    omega
  · intro h; apply Xbar_notin; rw [h]; exact q37.SX.zero_mem

lemma perpSZ_cases (x : V) (hx : x ∈ perp q37.SZ) : x ∈ q37.SX ∨ x - q37Xbar ∈ q37.SX := by
  rw [perpSZ_eq, Submodule.mem_sup] at hx
  obtain ⟨s, hs, t, ht, rfl⟩ := hx
  rw [Submodule.mem_span_singleton] at ht
  obtain ⟨c, rfl⟩ := ht
  rcases zmod2_cases c with h | h
  · left; rw [h, zero_smul, add_zero]; exact hs
  · right; rw [h, one_smul, add_sub_cancel_right]; exact hs

lemma add_self_V (g : V) : g + g = 0 := by
  funext i; simp only [Pi.add_apply, Pi.zero_apply]
  rcases zmod2_cases (g i) with h' | h' <;> rw [h'] <;> rfl

lemma mulVec_pauliX (g : V) (ψ : Vec (Fin 37)) : pauliX g *ᵥ ψ = fun x => ψ (x + g) := by
  funext x
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (x + g)]
  · simp [pauliX, add_assoc, add_self_V]
  · intro y _ hy
    simp only [pauliX, Matrix.of_apply]
    rw [if_neg]; · simp
    intro h; apply hy; rw [h, add_assoc, add_self_V, add_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma mulVec_pauliZ (h : V) (ψ : Vec (Fin 37)) :
    pauliZ h *ᵥ ψ = fun x => (-1 : ℂ) ^ (h ⬝ᵥ x).val * ψ x := by
  funext x; unfold pauliZ; rw [Matrix.mulVec_diagonal]

lemma mem_codeSpace (ψ : Vec (Fin 37)) : ψ ∈ codeSpace q37 ↔
    (∀ g ∈ q37.SX, ∀ x, ψ (x + g) = ψ x) ∧
      (∀ h ∈ q37.SZ, ∀ x, (-1 : ℂ) ^ (h ⬝ᵥ x).val * ψ x = ψ x) := by
  unfold codeSpace
  simp only [Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.id_apply, Matrix.mulVecLin_apply, sub_eq_zero, mulVec_pauliX, mulVec_pauliZ]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun g hg x => congrFun (h1 g hg) x, fun h hh x => congrFun (h2 h hh) x⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun g hg => funext (h1 g hg), fun h hh => funext (h2 h hh)⟩

/-- The logical basis state `|μ̄⟩` of `Q37`. -/
noncomputable def ls (μ : ZMod 2) : Vec (Fin 37) := logicalState q37 (fun _ : Fin 1 => q37Xbar) (fun _ => μ)

open Classical in
lemma ls_apply (μ : ZMod 2) (x : V) : ls μ x = if x - μ • q37Xbar ∈ q37.SX then 1 else 0 := by
  unfold ls logicalState
  simp only [Fin.sum_univ_one]

lemma ls_mem (μ : ZMod 2) : ls μ ∈ codeSpace q37 := by
  rw [mem_codeSpace]
  constructor
  · intro g hg x
    rw [ls_apply, ls_apply]
    congr 1
    apply propext
    have : x + g - μ • q37Xbar = (x - μ • q37Xbar) + g := by abel
    rw [this]
    exact ⟨fun h => by have := q37.SX.sub_mem h hg; rwa [add_sub_cancel_right] at this,
      fun h => q37.SX.add_mem h hg⟩
  · intro h hh x
    rw [ls_apply]
    split_ifs with hx
    · have hxp : x ∈ perp q37.SZ := by
        have : x = (x - μ • q37Xbar) + μ • q37Xbar := by abel
        rw [this]
        exact (perp q37.SZ).add_mem (q37_valid hx) ((perp q37.SZ).smul_mem _ Xbar_perp)
      have : h ⬝ᵥ x = 0 := hxp h hh
      rw [this]; simp
    · simp

lemma val_one2_aux : (1 : ZMod 2).val = 1 := rfl
lemma val_zero2_aux : (0 : ZMod 2).val = 0 := rfl

lemma r2_aux : ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) = 1 / 2 := by
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  push_cast; ring

open Classical in
lemma ls0_apply (x : V) : ls 0 x = if x ∈ q37.SX then 1 else 0 := by
  unfold ls logicalState; simp

open Classical in
lemma ls1_apply (x : V) : ls 1 x = if x - q37Xbar ∈ q37.SX then 1 else 0 := by
  unfold ls logicalState; simp

lemma code_decomp (ψ : Vec (Fin 37)) (hψ : ψ ∈ codeSpace q37) :
    ψ = ψ 0 • ls 0 + ψ q37Xbar • ls 1 := by
  rw [mem_codeSpace] at hψ
  obtain ⟨hX, hZ⟩ := hψ
  funext x
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ls0_apply, ls1_apply]
  by_cases hx : x ∈ perp q37.SZ
  · rcases perpSZ_cases x hx with h | h
    · have h' : x - q37Xbar ∉ q37.SX := by
        intro h2; apply Xbar_notin
        have := q37.SX.sub_mem h h2; rwa [sub_sub_cancel] at this
      rw [if_pos h, if_neg h', mul_one, mul_zero, add_zero]
      have := hX x h 0; rwa [zero_add] at this
    · have h' : x ∉ q37.SX := by
        intro h2; apply Xbar_notin
        have := q37.SX.sub_mem h2 h; rwa [sub_sub_cancel] at this
      rw [if_neg h', if_pos h, mul_one, mul_zero, zero_add]
      have := hX (x - q37Xbar) h q37Xbar
      rwa [add_sub_cancel] at this
  · have h0 : ψ x = 0 := by
      rw [mem_perp_SZ] at hx
      push Not at hx
      obtain ⟨k, hk⟩ := hx
      have hk1 : zc k ⬝ᵥ x = 1 := by rcases zmod2_cases (zc k ⬝ᵥ x) with h | h <;> simp_all
      have := hZ (zc k) (zc_mem k) x
      rw [hk1] at this
      simp only [val_one2_aux, pow_one, neg_one_mul] at this
      have h2 : (2 : ℂ) * ψ x = 0 := by linear_combination -this
      simpa using h2
    have h1 : x ∉ q37.SX := fun h => hx (q37_valid h)
    have h2 : x - q37Xbar ∉ q37.SX := by
      intro h; apply hx
      have : x = (x - q37Xbar) + q37Xbar := by abel
      rw [this]; exact (perp q37.SZ).add_mem (q37_valid h) Xbar_perp
    rw [h0, if_neg h1, if_neg h2]; simp

lemma preserves_of (U : Op (Fin 37)) (h : ∀ μ, U *ᵥ ls μ ∈ codeSpace q37) :
    PreservesCode q37 U := by
  intro ψ hψ
  rw [code_decomp ψ hψ, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  exact (codeSpace q37).add_mem ((codeSpace q37).smul_mem _ (h 0)) ((codeSpace q37).smul_mem _ (h 1))

lemma sum_zmod2 {M : Type*} [AddCommMonoid M] (f : ZMod 2 → M) : ∑ m, f m = f 0 + f 1 :=
  Fin.sum_univ_two f

lemma impl_fin1 (U : Op (Fin 37)) (g : Gate1) (c : ℂ) (hc : ‖c‖ = 1)
    (h : ∀ l : ZMod 2, U *ᵥ ls l = c • (g 0 l • ls 0 + g 1 l • ls 1)) :
    ImplementsUpToPhase q37 (fun _ : Fin 1 => q37Xbar) U (onQubit 0 g) := by
  refine ⟨c, hc, fun lam => ?_⟩
  have hls : ∀ mu : BVec (Fin 1), logicalState q37 (fun _ : Fin 1 => q37Xbar) mu = ls (mu 0) := by
    intro mu
    have : mu = fun _ => mu 0 := by funext i; rw [Subsingleton.elim i 0]
    rw [this]; rfl
  have hq : ∀ mu : BVec (Fin 1), onQubit 0 g mu lam = g (mu 0) (lam 0) := by
    intro mu; simp only [onQubit, Matrix.of_apply]
    rw [if_pos (fun k hk => absurd (Subsingleton.elim k 0) hk)]
  simp only [hls, hq]
  rw [h (lam 0)]
  congr 1
  rw [← (Equiv.funUnique (Fin 1) (ZMod 2)).symm.sum_comp, sum_zmod2]
  rfl

/-! ## The parity layer -/

lemma list_prod_diag {ι : Type*} (l : List ι) (d : ι → V → ℂ) :
    (l.map fun i => (Matrix.diagonal (d i) : Op (Fin 37))).prod =
      Matrix.diagonal (fun x => (l.map fun i => d i x).prod) := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.map_cons, List.prod_cons, ih, Matrix.diagonal_mul_diagonal]

noncomputable def parPhase (x : V) : ℂ :=
  ∏ i : Fin 15, Complex.exp (-(((Real.pi / 8 : ℝ) : ℂ)) * I *
    (if parity (f37 i) x = 0 then 1 else -1))

lemma parityLayer_eq : q37ParityLayer = Matrix.diagonal parPhase := by
  unfold q37ParityLayer tParity
  rw [list_prod_diag]
  rfl

def pvecL : V →ₗ[ZMod 2] BVec (Fin 15) where
  toFun x := fun i => parity (f37 i) x
  map_add' x y := by funext i; simp [parity, Finset.sum_add_distrib]
  map_smul' c x := by funext i; simp [parity, Finset.mul_sum]

lemma cMu_mem (μ : Fin 4 → ZMod 2) : cMu μ ∈ qrm15.SX := Submodule.subset_span ⟨μ, rfl⟩

def muL : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 6, 2, 10]
def muOf (m : ℕ) : Fin 4 → ZMod 2 := fun j => if m.testBit j.val then 1 else 0

lemma pvec_checks : ∀ k : Fin 18, pvecL (xc k) = cMu (muOf (getN muL k)) := by decide +kernel
lemma pvec_Xbar : pvecL q37Xbar = allOnes15 + cMu (muOf 8) := by decide +kernel

lemma pvec_SX (x : V) (hx : x ∈ q37.SX) : pvecL x ∈ qrm15.SX := by
  rw [SX_eq] at hx
  have : Submodule.span (ZMod 2) (Set.range xc) ≤ qrm15.SX.comap pvecL := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    show pvecL (xc k) ∈ qrm15.SX
    rw [pvec_checks]; exact cMu_mem _
  exact this hx

open Classical in
lemma wt_pvec (x : V) (hx : x ∈ perp q37.SZ) :
    (wt (pvecL x) : ZMod 8) = 7 * (if x ∈ q37.SX then (0 : ZMod 2) else 1).val := by
  have hq := q37_distance
  have hprops := qrm15_props.2.2.2.2.2.2.2.2.2.2.2.1
  rcases perpSZ_cases x hx with h | h
  · rw [if_pos h]
    apply hprops
    rw [zero_smul, sub_zero]; exact pvec_SX x h
  · have h' : x ∉ q37.SX := by
      intro h2; apply Xbar_notin
      have := q37.SX.sub_mem h2 h; rwa [sub_sub_cancel] at this
    rw [if_neg h']
    apply hprops
    have : pvecL x - (1 : ZMod 2) • allOnes15 = pvecL (x - q37Xbar) + cMu (muOf 8) := by
      rw [map_sub, pvec_Xbar, one_smul]
      have : cMu (muOf 8) + cMu (muOf 8) = 0 := by
        funext i; simp only [Pi.add_apply, Pi.zero_apply]
        rcases zmod2_cases (cMu (muOf 8) i) with h3 | h3 <;> rw [h3] <;> rfl
      have hA : allOnes15 + allOnes15 = 0 := by funext i; rfl
      calc pvecL x - allOnes15 = pvecL x - (allOnes15 + cMu (muOf 8)) + cMu (muOf 8) := by
            rw [sub_add_eq_sub_sub, sub_add_cancel]
        _ = _ := rfl
    rw [this]
    exact qrm15.SX.add_mem (pvec_SX _ h) (cMu_mem _)

lemma sum_signs (p : BVec (Fin 15)) :
    ∑ i, (if p i = 0 then (1 : ℂ) else -1) = 15 - 2 * (wt p : ℂ) := by
  have hw : (wt p : ℂ) = ∑ i, (if p i ≠ 0 then (1 : ℂ) else 0) := by
    unfold wt supp; rw [Finset.card_filter]; push_cast; rfl
  rw [hw, Finset.mul_sum]
  have : ∀ i, (if p i = 0 then (1 : ℂ) else -1) = 1 - 2 * (if p i ≠ 0 then (1 : ℂ) else 0) := by
    intro i; by_cases h : p i = 0 <;> simp [h]; norm_num
  simp only [this, Finset.sum_sub_distrib]
  simp

noncomputable def om0 : ℂ := Complex.exp (-(((15 * Real.pi / 8 : ℝ) : ℂ)) * I)

lemma norm_exp_I (θ : ℝ) : ‖Complex.exp ((θ : ℂ) * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ

lemma om0_norm : ‖om0‖ = 1 := by
  unfold om0
  have : -(((15 * Real.pi / 8 : ℝ) : ℂ)) * I = ((-(15 * Real.pi / 8) : ℝ) : ℂ) * I := by push_cast; ring
  rw [this]; exact norm_exp_I _

lemma parPhase_eq (x : V) : parPhase x =
    om0 * Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * I * (wt (pvecL x) : ℂ)) := by
  unfold parPhase om0
  rw [← Complex.exp_sum, ← Finset.mul_sum]
  have : (∑ i : Fin 15, (if parity (f37 i) x = 0 then (1 : ℂ) else -1)) =
      15 - 2 * (wt (pvecL x) : ℂ) := sum_signs (pvecL x)
  rw [this, ← Complex.exp_add]
  congr 1; push_cast; ring

lemma exp_wt (w : ℕ) : Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * I * (w : ℂ)) =
    Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * I * ((w % 8 : ℕ) : ℂ)) := by
  conv_lhs => rw [← Nat.mod_add_div w 8]
  have : ((Real.pi / 4 : ℝ) : ℂ) * I * (((w % 8 + 8 * (w / 8) : ℕ)) : ℂ) =
      ((Real.pi / 4 : ℝ) : ℂ) * I * ((w % 8 : ℕ) : ℂ) + ((w / 8 : ℕ) : ℂ) * (2 * Real.pi * I) := by
    push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

open Classical in
lemma parPhase_perp (x : V) (hx : x ∈ perp q37.SZ) :
    parPhase x = om0 * (if x ∈ q37.SX then 1 else Complex.exp (-(((Real.pi / 4 : ℝ) : ℂ)) * I)) := by
  rw [parPhase_eq, exp_wt]
  have hw := wt_pvec x hx
  congr 1
  split_ifs with h
  · rw [if_pos h, val_zero2_aux, Nat.cast_zero, mul_zero] at hw
    have : wt (pvecL x) % 8 = 0 := by
      have := congrArg ZMod.val hw
      rw [ZMod.val_natCast] at this; exact this
    rw [this]; simp
  · rw [if_neg h, val_one2_aux, Nat.cast_one, mul_one] at hw
    have : wt (pvecL x) % 8 = 7 := by
      have := congrArg ZMod.val hw
      rw [ZMod.val_natCast] at this; exact this
    rw [this]
    have : ((Real.pi / 4 : ℝ) : ℂ) * I * ((7 : ℕ) : ℂ) =
        -(((Real.pi / 4 : ℝ) : ℂ)) * I + ((1 : ℕ) : ℂ) * (2 * Real.pi * I) := by push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

noncomputable def tph (l : ZMod 2) : ℂ :=
  if l = 0 then 1 else Complex.exp (-(((Real.pi / 4 : ℝ) : ℂ)) * I)

lemma parity_ls (l : ZMod 2) : q37ParityLayer *ᵥ ls l = (om0 * tph l) • ls l := by
  rw [parityLayer_eq]
  funext x
  rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  rw [ls_apply]
  split_ifs with h
  · have hx : x ∈ perp q37.SZ := by
      have : x = (x - l • q37Xbar) + l • q37Xbar := by abel
      rw [this]; exact (perp q37.SZ).add_mem (q37_valid h) ((perp q37.SZ).smul_mem _ Xbar_perp)
    rw [parPhase_perp x hx, mul_one, mul_one]
    congr 1
    unfold tph
    rcases zmod2_cases l with hl | hl
    · subst hl; rw [zero_smul, sub_zero] at h; rw [if_pos h, if_pos rfl]
    · subst hl
      rw [one_smul] at h
      have h' : x ∉ q37.SX := by
        intro h2; apply Xbar_notin
        have := q37.SX.sub_mem h2 h; rwa [sub_sub_cancel] at this
      rw [if_neg h', if_neg (by decide)]
  · simp

lemma parity_preserves : PreservesCode q37 q37ParityLayer := by
  apply preserves_of; intro μ; rw [parity_ls]; exact (codeSpace q37).smul_mem _ (ls_mem μ)

lemma parity_impl : ImplementsUpToPhase q37 (fun _ : Fin 1 => q37Xbar) q37ParityLayer
    (onQubit 0 tDagGate) := by
  apply impl_fin1 _ _ om0 om0_norm
  intro l
  rw [parity_ls]
  rcases zmod2_cases l with rfl | rfl
  · simp [tDagGate, tph, Matrix.diagonal_apply]
  · simp [tDagGate, tph, Matrix.diagonal_apply, mul_comm, smul_smul]

lemma exp_pi4_sq : Complex.exp (-(((Real.pi / 4 : ℝ) : ℂ)) * I) *
    Complex.exp (-(((Real.pi / 4 : ℝ) : ℂ)) * I) = -I := by
  rw [← Complex.exp_add]
  have : -(((Real.pi / 4 : ℝ) : ℂ)) * I + -(((Real.pi / 4 : ℝ) : ℂ)) * I = -(Real.pi / 2 * I) := by
    push_cast; ring
  rw [this, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]

lemma parity_sq_impl : ImplementsUpToPhase q37 (fun _ : Fin 1 => q37Xbar)
    (q37ParityLayer * q37ParityLayer) (onQubit 0 sDagGate) := by
  apply impl_fin1 _ _ (om0 * om0) (by rw [norm_mul, om0_norm, one_mul])
  intro l
  rw [← Matrix.mulVec_mulVec, parity_ls, Matrix.mulVec_smul, parity_ls, smul_smul]
  rcases zmod2_cases l with rfl | rfl
  · simp [sDagGate, tph]
  · have h := exp_pi4_sq
    have ht : tph 1 = Complex.exp (-(((Real.pi / 4 : ℝ) : ℂ)) * I) := by
      unfold tph; rw [if_neg (by decide)]
    have e1 : sDagGate 0 1 = 0 := by simp [sDagGate]
    have e2 : sDagGate 1 1 = -I := by simp [sDagGate]
    rw [ht, e1, e2, zero_smul, zero_add, smul_smul]
    congr 1
    rw [show om0 * Complex.exp (-(((Real.pi / 4 : ℝ) : ℂ)) * I) *
      (om0 * Complex.exp (-(((Real.pi / 4 : ℝ) : ℂ)) * I)) = om0 * om0 * (Complex.exp
        (-(((Real.pi / 4 : ℝ) : ℂ)) * I) * Complex.exp (-(((Real.pi / 4 : ℝ) : ℂ)) * I)) by ring, h]

/-! ## The line layer -/

noncomputable def rr : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)

noncomputable def Aop (a : V) : Op (Fin 37) := rr • (1 - I • pauliX a)

lemma Aop_mulVec (a : V) (ψ : Vec (Fin 37)) (x : V) :
    (Aop a *ᵥ ψ) x = rr * (ψ x - I * ψ (x + a)) := by
  unfold Aop
  rw [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, mulVec_pauliX]
  simp [Pi.smul_apply, Pi.sub_apply]

lemma xorSel_high (N : ℕ → ℕ) (κ n : ℕ) : ∀ k ≤ n, xorSel N (2 ^ n + κ) k = xorSel N κ k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    rw [xorSel, xorSel, ih (by omega), Nat.testBit_two_pow_add_gt (by omega)]

lemma pcR_succ_low (n m : ℕ) (hm : m < 2 ^ n) : pcR (n + 1) m = pcR n m := by
  rw [pcR_eq, pcR_eq, Fin.sum_univ_castSucc]
  simp [Nat.testBit_lt_two_pow hm]

lemma pcR_succ_high (n m : ℕ) (hm : m < 2 ^ n) : pcR (n + 1) (2 ^ n + m) = pcR n m + 1 := by
  rw [pcR_eq, pcR_eq, Fin.sum_univ_castSucc]
  simp only [Fin.coe_castSucc, Fin.val_last, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hm]
  simp only [Bool.not_false, if_true]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [Nat.testBit_two_pow_add_gt i.isLt]

lemma expand (N : ℕ → ℕ) : ∀ (n : ℕ) (ψ : Vec (Fin 37)) (x : V),
    (((List.range n).map fun j => Aop (vecOf (N j))).prod *ᵥ ψ) x =
      rr ^ n * ∑ m ∈ Finset.range (2 ^ n), (-I) ^ (pcR n m) * ψ (x + vecOf (xorSel N m n)) := by
  intro n
  induction n with
  | zero => intro ψ x; simp [pcR, xorSel, vecOf_zero]
  | succ n ih =>
    intro ψ x
    rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
      ← Matrix.mulVec_mulVec, ih]
    rw [show 2 ^ (n + 1) = 2 ^ n + 2 ^ n by rw [pow_succ]; ring, Finset.sum_range_add]
    have h1 : ∀ m ∈ Finset.range (2 ^ n), (-I) ^ (pcR (n + 1) m) *
        ψ (x + vecOf (xorSel N m (n + 1))) = (-I) ^ (pcR n m) * ψ (x + vecOf (xorSel N m n)) := by
      intro m hm
      rw [Finset.mem_range] at hm
      rw [pcR_succ_low n m hm, xorSel, Nat.testBit_lt_two_pow hm]
      simp
    have h2 : ∀ m ∈ Finset.range (2 ^ n), (-I) ^ (pcR (n + 1) (2 ^ n + m)) *
        ψ (x + vecOf (xorSel N (2 ^ n + m) (n + 1))) =
          (-I) * ((-I) ^ (pcR n m) * ψ (x + vecOf (xorSel N m n) + vecOf (N n))) := by
      intro m hm
      rw [Finset.mem_range] at hm
      rw [pcR_succ_high n m hm, xorSel, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hm,
        xorSel_high N m n n le_rfl]
      simp only [Bool.not_false, if_true, vecOf_xor, add_assoc]
      ring
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2]
    simp only [Aop_mulVec]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro m _; ring

def LNL : List ℕ := [7, 32792, 65632, 35782656, 142868480, 273154048, 84934656]

lemma ind_line : ∀ j : Fin 7, ind (lineTriple j) = vecOf (getN LNL j) := by decide +kernel

lemma lineLayer_eq : q37LineLayer = ((List.range 7).map fun j => Aop (vecOf (getN LNL j))).prod := by
  unfold q37LineLayer
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_finRange, List.getElem_range]
    unfold sqrtXParity Aop rr
    rw [ind_line]
    rfl

noncomputable def sL (m : ℕ) : V := vecOf (xorSel (getN LNL) m 7)

lemma line_apply (ψ : Vec (Fin 37)) (x : V) :
    (q37LineLayer *ᵥ ψ) x = rr ^ 7 * ∑ m ∈ Finset.range 128, (-I) ^ (pcR 7 m) * ψ (x + sL m) := by
  rw [lineLayer_eq, expand]; rfl

lemma memSX_iff (v : V) : v ∈ q37.SX ↔ (∀ k, zc k ⬝ᵥ v = 0) ∧ v ⬝ᵥ q37Zbar = 0 := by
  rw [← mem_perp_SZ]
  constructor
  · intro h; exact ⟨q37_valid h, (mem_perp_iff _ _).mp Zbar_perp v h⟩
  · rintro ⟨h1, h2⟩
    rcases perpSZ_cases v h1 with h | h
    · exact h
    · exfalso
      have h3 : (v - q37Xbar) ⬝ᵥ q37Zbar = 0 := (mem_perp_iff _ _).mp Zbar_perp _ h
      rw [sub_dotProduct, h2, XZ_dot] at h3
      exact absurd h3 (by decide)

def inSXn (n : ℕ) : Prop :=
  (∀ k : Fin 18, pcR 37 (getN ZL k &&& n) % 2 = 0) ∧ pcR 37 (n &&& ZbarN) % 2 = 0

instance (n : ℕ) : Decidable (inSXn n) := by unfold inSXn; infer_instance

lemma dot_zero_iff (a b : ℕ) : vecOf a ⬝ᵥ vecOf b = 0 ↔ pcR 37 (a &&& b) % 2 = 0 := by
  rw [dot_vecOf, ← ZMod.natCast_mod]
  rcases Nat.mod_two_eq_zero_or_one (pcR 37 (a &&& b)) with h | h <;> rw [h] <;> decide

lemma memSX_vecOf (n : ℕ) : vecOf n ∈ q37.SX ↔ inSXn n := by
  rw [memSX_iff, inSXn, Zbar_eq]
  simp only [zc, dot_zero_iff]

def Klist : List ℕ := [0, 30, 45, 51, 75, 85, 102, 120]
def Mlist : List ℕ := [7, 25, 42, 52, 76, 82, 97, 127]

lemma K_check : ∀ m < 128, (inSXn (xorSel (getN LNL) m 7) ↔ m ∈ Klist) := by decide +kernel
lemma M_check : ∀ m < 128, (inSXn (xorSel (getN LNL) m 7 ^^^ XbarN) ↔ m ∈ Mlist) := by
  decide +kernel

lemma xorSel_xor (N : ℕ → ℕ) (a b : ℕ) : ∀ n, xorSel N (a ^^^ b) n = xorSel N a n ^^^ xorSel N b n := by
  intro n
  induction n with
  | zero => simp [xorSel]
  | succ n ih =>
    rw [xorSel, xorSel, xorSel, ih, Nat.testBit_xor]
    cases a.testBit n <;> cases b.testBit n <;> simp [Nat.xor_assoc, Nat.xor_comm, Nat.xor_left_comm]

lemma xor_lt (a b : ℕ) (ha : a < 128) (hb : b < 128) : a ^^^ b < 128 := by
  have := Nat.xor_lt_two_pow (n := 7) ha hb; simpa using this

def gr (k : ℕ) : ℤ := if k % 4 = 0 then 1 else if k % 4 = 2 then -1 else 0
def gi (k : ℕ) : ℤ := if k % 4 = 1 then -1 else if k % 4 = 3 then 1 else 0

lemma negI_pow (k : ℕ) : (-I) ^ k = (gr k : ℂ) + (gi k : ℂ) * I := by
  rw [← Nat.mod_add_div k 4, pow_add, pow_mul]
  have h4 : (-I) ^ 4 = (1 : ℂ) := by rw [neg_pow, Complex.I_pow_four]; norm_num
  rw [h4, one_pow, mul_one]
  have hk : k % 4 < 4 := Nat.mod_lt _ (by norm_num)
  unfold gr gi
  simp only [Nat.add_mul_mod_self_left, Nat.mod_mod]
  interval_cases (k % 4) <;> simp [pow_succ, Complex.I_sq]

lemma gauss_check : ∀ m0 < 128,
    (∑ m ∈ Finset.range 128, (if m ^^^ m0 ∈ Klist then gr (pcR 7 m) else 0)) =
        (if m0 ∈ Klist then 8 else 0) ∧
      (∑ m ∈ Finset.range 128, (if m ^^^ m0 ∈ Klist then gi (pcR 7 m) else 0)) =
        (if m0 ∈ Mlist then 8 else 0) := by decide +kernel

lemma sub_eq_add_V (u w : V) : u - w = u + w := by
  funext i; simp only [Pi.sub_apply, Pi.add_apply, sub_eq_add_neg]
  congr 1
  rcases zmod2_cases (w i) with h | h <;> rw [h] <;> decide

lemma sL_xor (a b : ℕ) : sL (a ^^^ b) = sL a + sL b := by unfold sL; rw [xorSel_xor, vecOf_xor]
lemma sL_zero : sL 0 = 0 := by
  unfold sL; rw [show xorSel (getN LNL) 0 7 = 0 by decide, vecOf_zero]

lemma memSX_sL (m : ℕ) (hm : m < 128) : sL m ∈ q37.SX ↔ m ∈ Klist := by
  unfold sL; rw [memSX_vecOf]; exact K_check m hm
lemma memSX_sLX (m : ℕ) (hm : m < 128) : sL m + q37Xbar ∈ q37.SX ↔ m ∈ Mlist := by
  unfold sL; rw [Xbar_eq, ← vecOf_xor, memSX_vecOf]; exact M_check m hm

lemma gsum (c : ℕ → Prop) [DecidablePred c] :
    ∑ m ∈ Finset.range 128, (-I) ^ (pcR 7 m) * (if c m then (1 : ℂ) else 0) =
      ((∑ m ∈ Finset.range 128, if c m then gr (pcR 7 m) else 0 : ℤ) : ℂ) +
        ((∑ m ∈ Finset.range 128, if c m then gi (pcR 7 m) else 0 : ℤ) : ℂ) * I := by
  push_cast
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  split_ifs <;> simp [negI_pow]

lemma shift_mem (y u w : V) (hu : y + u ∈ q37.SX) : y + w ∈ q37.SX ↔ w + u ∈ q37.SX := by
  have key : y + w = (y + u) + (w + u) := by
    have h0 := add_self_V u
    calc y + w = y + w + 0 := by rw [add_zero]
      _ = y + w + (u + u) := by rw [h0]
      _ = _ := by abel
  rw [key, Submodule.add_mem_iff_right _ hu]

open Classical in
lemma Kid (y : V) :
    ∑ m ∈ Finset.range 128, (-I) ^ (pcR 7 m) * (if y + sL m ∈ q37.SX then (1 : ℂ) else 0) =
      (if y ∈ q37.SX then 8 else 0) + (if y - q37Xbar ∈ q37.SX then 8 * I else 0) := by
  by_cases hT : ∃ m0 ∈ Finset.range 128, y + sL m0 ∈ q37.SX
  · obtain ⟨m0, hm0, hy⟩ := hT
    rw [Finset.mem_range] at hm0
    have hc : ∀ m ∈ Finset.range 128,
        (if y + sL m ∈ q37.SX then (1 : ℂ) else 0) = (if m ^^^ m0 ∈ Klist then 1 else 0) := by
      intro m hm
      rw [Finset.mem_range] at hm
      have : y + sL m ∈ q37.SX ↔ m ^^^ m0 ∈ Klist := by
        rw [shift_mem y (sL m0) (sL m) hy, ← sL_xor, memSX_sL _ (xor_lt _ _ hm hm0)]
      by_cases h : y + sL m ∈ q37.SX
      · rw [if_pos h, if_pos (this.mp h)]
      · rw [if_neg h, if_neg (fun h' => h (this.mpr h'))]
    rw [Finset.sum_congr rfl (fun m hm => by rw [hc m hm]), gsum]
    obtain ⟨g1, g2⟩ := gauss_check m0 hm0
    rw [g1, g2]
    have hyK : y ∈ q37.SX ↔ m0 ∈ Klist := by
      have := shift_mem y (sL m0) 0 hy
      rw [add_zero, zero_add] at this
      rw [this, memSX_sL _ hm0]
    have hyM : y - q37Xbar ∈ q37.SX ↔ m0 ∈ Mlist := by
      have := shift_mem y (sL m0) q37Xbar hy
      rw [sub_eq_add_V, this, add_comm, memSX_sLX _ hm0]
    by_cases h1 : m0 ∈ Klist <;> by_cases h2 : m0 ∈ Mlist
    · rw [if_pos h1, if_pos h2, if_pos (hyK.mpr h1), if_pos (hyM.mpr h2)]; push_cast; ring
    · rw [if_pos h1, if_neg h2, if_pos (hyK.mpr h1), if_neg (fun h => h2 (hyM.mp h))]
      push_cast; ring
    · rw [if_neg h1, if_pos h2, if_neg (fun h => h1 (hyK.mp h)), if_pos (hyM.mpr h2)]
      push_cast; ring
    · rw [if_neg h1, if_neg h2, if_neg (fun h => h1 (hyK.mp h)), if_neg (fun h => h2 (hyM.mp h))]
      push_cast; ring
  · push Not at hT
    rw [Finset.sum_eq_zero (fun m hm => by rw [if_neg (hT m hm), mul_zero])]
    have h1 : y ∉ q37.SX := by
      intro h; apply hT 0 (by simp); rw [sL_zero, add_zero]; exact h
    have h2 : y - q37Xbar ∉ q37.SX := by
      intro h; apply hT 7 (by simp)
      have h7 : sL 7 + q37Xbar ∈ q37.SX := (memSX_sLX 7 (by norm_num)).mpr (by decide)
      have : y + sL 7 = (y - q37Xbar) + (sL 7 + q37Xbar) := by
        rw [sub_eq_add_V]
        have h0 := add_self_V q37Xbar
        calc y + sL 7 = y + sL 7 + 0 := by rw [add_zero]
          _ = y + sL 7 + (q37Xbar + q37Xbar) := by rw [h0]
          _ = _ := by abel
      rw [this]; exact q37.SX.add_mem h h7
    rw [if_neg h1, if_neg h2]; simp

lemma rr7 : rr ^ 7 * 8 = rr := by
  have h2 : rr * rr = 1 / 2 := by unfold rr; exact r2_aux
  have : rr ^ 7 = rr * (rr * rr) ^ 3 := by ring
  rw [this, h2]; ring

open Classical in
lemma line_ls (l : ZMod 2) : q37LineLayer *ᵥ ls l = rr • (ls l + I • ls (l + 1)) := by
  funext x
  rw [line_apply]
  have hs : ∀ m, ls l (x + sL m) = if (x - l • q37Xbar) + sL m ∈ q37.SX then 1 else 0 := by
    intro m; rw [ls_apply]
    congr 2; abel
  simp only [hs]
  rw [Kid]
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, ls_apply]
  have e : x - (l + 1) • q37Xbar = x - l • q37Xbar - q37Xbar := by rw [add_smul, one_smul]; abel
  rw [e]
  have hrr : rr ^ 7 = rr / 8 := by rw [eq_div_iff (by norm_num : (8 : ℂ) ≠ 0)]; exact rr7
  rw [hrr]
  split_ifs <;> simp <;> ring

lemma line_preserves : PreservesCode q37 q37LineLayer := by
  apply preserves_of; intro μ; rw [line_ls]
  exact (codeSpace q37).smul_mem _ ((codeSpace q37).add_mem (ls_mem μ)
    ((codeSpace q37).smul_mem _ (ls_mem (μ + 1))))

lemma line_impl : ImplementsUpToPhase q37 (fun _ : Fin 1 => q37Xbar) q37LineLayer
    (onQubit 0 sqrtXDagGate) := by
  apply impl_fin1 _ _ 1 norm_one
  intro l
  rw [line_ls, one_smul]
  rcases zmod2_cases l with rfl | rfl
  · simp only [sqrtXDagGate, Matrix.of_apply, zero_add]
    simp [rr, smul_add, smul_smul]
  · have h11 : (1 + 1 : ZMod 2) = 0 := rfl
    simp only [sqrtXDagGate, Matrix.of_apply, h11]
    simp [rr, smul_add, smul_smul, add_comm]

/-! ## Bitwise CNOT -/

section CNOT

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def cnotF (v : BVec (ι ⊕ ι)) : BVec (ι ⊕ ι) :=
  joinVec (fun i => v (Sum.inl i)) (fun i => v (Sum.inr i) + v (Sum.inl i))

lemma add_self_gen (a : ZMod 2) : a + a = 0 := by rcases zmod2_cases a with h | h <;> rw [h] <;> rfl

lemma cnotF_invol (v : BVec (ι ⊕ ι)) : cnotF (cnotF v) = v := by
  funext j; cases j <;> simp [cnotF, joinVec, add_assoc, add_self_gen]

lemma cnotF_add (u v : BVec (ι ⊕ ι)) : cnotF (u + v) = cnotF u + cnotF v := by
  funext j; cases j <;> simp [cnotF, joinVec] <;> abel

lemma mulVec_permOp_invol {κ : Type} [Fintype κ] [DecidableEq κ] (f : BVec κ → BVec κ)
    (hf : ∀ x, f (f x) = x) (ψ : Vec κ) : permOp f *ᵥ ψ = fun x => ψ (f x) := by
  funext x
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (f x)]
  · simp [permOp, hf]
  · intro y _ hy; simp only [permOp, Matrix.of_apply]
    rw [if_neg (fun h => hy (by rw [h, hf]))]; simp
  · intro h; exact absurd (Finset.mem_univ _) h

lemma mem_codeSpace_gen {κ : Type} [Fintype κ] [DecidableEq κ] (C : CSSCode κ) (ψ : Vec κ) :
    ψ ∈ codeSpace C ↔ (∀ g ∈ C.SX, ∀ x, ψ (x + g) = ψ x) ∧
      (∀ h ∈ C.SZ, ∀ x, (-1 : ℂ) ^ (h ⬝ᵥ x).val * ψ x = ψ x) := by
  have hX : ∀ (g : BVec κ) (φ : Vec κ), pauliX g *ᵥ φ = fun x => φ (x + g) := by
    intro g φ
    have hf : ∀ x : BVec κ, x + g + g = x := by
      intro x; funext i; simp [add_assoc, add_self_gen]
    have : pauliX g = permOp (fun y => y + g) := rfl
    rw [this, mulVec_permOp_invol _ hf]
  have hZ : ∀ (h : BVec κ) (φ : Vec κ), pauliZ h *ᵥ φ = fun x => (-1 : ℂ) ^ (h ⬝ᵥ x).val * φ x := by
    intro h φ; funext x; unfold pauliZ; rw [Matrix.mulVec_diagonal]
  unfold codeSpace
  simp only [Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.id_apply, Matrix.mulVecLin_apply, sub_eq_zero, hX, hZ]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun g hg x => congrFun (h1 g hg) x, fun h hh x => congrFun (h2 h hh) x⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun g hg => funext (h1 g hg), fun h hh => funext (h2 h hh)⟩

lemma mem_prodSub_gen (A B : Submodule (ZMod 2) (BVec ι)) (x : BVec (ι ⊕ ι)) :
    x ∈ prodSub A B ↔ (fun i => x (Sum.inl i)) ∈ A ∧ (fun q => x (Sum.inr q)) ∈ B := by
  simp only [prodSub, Submodule.mem_inf, Submodule.mem_comap]
  rfl

lemma cnot_preserves (C : CSSCode ι) : PreservesCode (C.prod C) bitwiseCNOT := by
  intro ψ hψ
  have hP : (bitwiseCNOT : Op (ι ⊕ ι)) = permOp cnotF := rfl
  rw [hP, mulVec_permOp_invol _ cnotF_invol]
  rw [mem_codeSpace_gen] at hψ ⊢
  obtain ⟨hX, hZ⟩ := hψ
  constructor
  · intro g hg x
    show ψ (cnotF (x + g)) = ψ (cnotF x)
    rw [cnotF_add]
    apply hX
    show cnotF g ∈ prodSub C.SX C.SX
    change g ∈ prodSub C.SX C.SX at hg
    rw [mem_prodSub_gen] at hg ⊢
    exact ⟨hg.1, C.SX.add_mem hg.2 hg.1⟩
  · intro h hh x
    show (-1 : ℂ) ^ (h ⬝ᵥ x).val * ψ (cnotF x) = ψ (cnotF x)
    set h' : BVec (ι ⊕ ι) := joinVec (fun i => h (Sum.inl i) + h (Sum.inr i)) (fun i => h (Sum.inr i))
    have hdot : h ⬝ᵥ x = h' ⬝ᵥ cnotF x := by
      simp only [h', cnotF, joinVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      have h2 : (2 : ZMod 2) = 0 := rfl
      linear_combination (-(x (Sum.inl i) * h (Sum.inr i))) * h2
    have hh' : h' ∈ (C.prod C).SZ := by
      show h' ∈ prodSub C.SZ C.SZ
      change h ∈ prodSub C.SZ C.SZ at hh
      rw [mem_prodSub_gen] at hh ⊢
      exact ⟨C.SZ.add_mem hh.1 hh.2, hh.2⟩
    rw [hdot]; exact hZ h' hh' (cnotF x)

end CNOT

section CNOT2

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma neg_gen (v : BVec ι) : -v = v := by
  funext i; simp only [Pi.neg_apply]; rcases zmod2_cases (v i) with h | h <;> rw [h] <;> decide

lemma cnot_impl (C : CSSCode ι) (L : BVec ι) :
    ImplementsUpToPhase (C.prod C) ![inlVec L, inrVec L] bitwiseCNOT (cnotGate 0 1) := by
  refine ⟨1, norm_one, fun lam => ?_⟩
  have hP : (bitwiseCNOT : Op (ι ⊕ ι)) = permOp cnotF := rfl
  rw [hP, mulVec_permOp_invol _ cnotF_invol, one_smul]
  set g : BVec (Fin 2) → BVec (Fin 2) := fun x => Function.update x 1 (x 1 + x 0) with hg
  have hsum : ∑ mu, (cnotGate 0 1 : Matrix (BVec (Fin 2)) (BVec (Fin 2)) ℂ) mu lam •
      logicalState (C.prod C) ![inlVec L, inrVec L] mu =
        logicalState (C.prod C) ![inlVec L, inrVec L] (g lam) := by
    simp only [cnotGate, permOp, Matrix.of_apply, ite_smul, one_smul, zero_smul]
    rw [Finset.sum_ite_eq']; simp [hg]
  rw [hsum]
  funext x
  classical
  simp only [logicalState, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h0 : g lam 0 = lam 0 := by simp [hg, Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide)]
  have h1 : g lam 1 = lam 1 + lam 0 := by simp [hg]
  rw [h0, h1]
  congr 1
  apply propext
  change cnotF x - (lam 0 • inlVec L + lam 1 • inrVec L) ∈ prodSub C.SX C.SX ↔
    x - (lam 0 • inlVec L + (lam 1 + lam 0) • inrVec L) ∈ prodSub C.SX C.SX
  rw [mem_prodSub_gen, mem_prodSub_gen]
  simp only [cnotF, joinVec, inlVec, inrVec, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
    Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, smul_zero, add_zero, zero_add, add_smul]
  constructor
  · rintro ⟨hA, hB⟩
    refine ⟨hA, ?_⟩
    have := C.SX.sub_mem hB hA
    convert this using 1
    funext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h2 : (2 : ZMod 2) = 0 := rfl
    linear_combination (-(lam 0 * L i)) * h2
  · rintro ⟨hA, hB⟩
    refine ⟨hA, ?_⟩
    have := C.SX.add_mem hB hA
    convert this using 1
    funext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h2 : (2 : ZMod 2) = 0 := rfl
    linear_combination (lam 0 * L i) * h2

end CNOT2

/-! ## Hadamard, finite facts, correctability -/

lemma had_eq : hadGate = (1 : ℂ) • (sDagGate * sqrtXDagGate * sDagGate) := by
  rw [one_smul]
  ext a b
  simp only [Matrix.mul_apply, sum_zmod2]
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [hadGate, sDagGate, sqrtXDagGate, Matrix.diagonal_apply, val_one2_aux] <;> ring_nf <;>
    simp [Complex.I_sq]

lemma fact_f37_card : ∀ i, (f37 i).card = 3 ∨ (f37 i).card = 2 := by decide +kernel
lemma fact_f37_seven : (univ.filter fun i => (f37 i).card = 3).card = 7 := by decide +kernel
lemma fact_lt_card : ∀ j, (lineTriple j).card = 3 := by decide +kernel
lemma fact_lt_disj : ∀ j j', j ≠ j' → Disjoint (lineTriple j) (lineTriple j') := by decide +kernel
lemma fact_lt_image : ∀ j, (lineTriple j).image f37Part = lineSeed j ∧ IsRMLine (lineSeed j) ∧
    lineSeed j ⊆ fanoPlane := by unfold IsRMLine; decide +kernel
lemma fact_ls_inj : Function.Injective lineSeed := by decide +kernel

lemma prod_valid : (q37.prod q37).IsValid := by
  unfold CSSCode.IsValid
  intro x hx
  change x ∈ prodSub q37.SX q37.SX at hx
  rw [mem_prodSub_gen] at hx
  have hpx : ∀ y ∈ (q37.prod q37).SZ, y ⬝ᵥ x = 0 := by
    intro y hy
    change y ∈ prodSub q37.SZ q37.SZ at hy
    rw [mem_prodSub_gen] at hy
    have h1 : (fun i => y (Sum.inl i)) ⬝ᵥ (fun i => x (Sum.inl i)) = 0 :=
      (mem_perp_iff _ _).mp (q37_valid hx.1) _ hy.1
    have h2 : (fun i => y (Sum.inr i)) ⬝ᵥ (fun i => x (Sum.inr i)) = 0 :=
      (mem_perp_iff _ _).mp (q37_valid hx.2) _ hy.2
    simp only [dotProduct] at h1 h2
    simp only [dotProduct, Fintype.sum_sum_type]
    rw [h1, h2, add_zero]
  exact hpx

lemma kl_of {ι' : Type} [Fintype ι'] [DecidableEq ι'] (C : CSSCode ι') (hC : C.IsValid)
    {β : Type} [DecidableEq β] (B : ι' → β) (d : ℕ) (hd : C.partDist B = d) (h3 : 3 ≤ d) :
    KLCorrectable C (errorsOnParts B 1) := by
  rw [(correctable C hC B).1 1, hd]
  exact_mod_cast h3

end Q37Aux

theorem solution :
    (PreservesCode q37 q37ParityLayer ∧
      ImplementsUpToPhase q37 (fun _ : Fin 1 => q37Xbar) q37ParityLayer (onQubit 0 tDagGate)) ∧
    ImplementsUpToPhase q37 (fun _ : Fin 1 => q37Xbar) (q37ParityLayer * q37ParityLayer)
      (onQubit 0 sDagGate) ∧
    (PreservesCode q37 q37LineLayer ∧
      ImplementsUpToPhase q37 (fun _ : Fin 1 => q37Xbar) q37LineLayer (onQubit 0 sqrtXDagGate)) ∧
    (PreservesCode (q37.prod q37) bitwiseCNOT ∧
      ImplementsUpToPhase (q37.prod q37) ![inlVec q37Xbar, inrVec q37Xbar] bitwiseCNOT
        (cnotGate 0 1)) ∧
    (∃ c : ℂ, ‖c‖ = 1 ∧ hadGate = c • (sDagGate * sqrtXDagGate * sDagGate)) ∧
    (∀ N : ℕ, 1 ≤ N →
      GeneratesCliffordModPhase (q37CliffordGens N) ∧
        IsUniversal (q37CliffordGens N ∪ q37TGens N)) ∧
    (∀ i, (f37 i).card = 3 ∨ (f37 i).card = 2) ∧
    (univ.filter fun i => (f37 i).card = 3).card = 7 ∧
    (∀ j, (lineTriple j).card = 3) ∧ (∀ j j', j ≠ j' → Disjoint (lineTriple j) (lineTriple j')) ∧
    (∀ j, (lineTriple j).image f37Part = lineSeed j ∧ IsRMLine (lineSeed j) ∧
      lineSeed j ⊆ fanoPlane) ∧ Function.Injective lineSeed ∧
    q37.partDist f37Part = 3 ∧ q37.partDist linePart = 3 ∧
    (q37.prod q37).partDist blockPairPart = 7 ∧
    KLCorrectable q37 (errorsOnParts f37Part 1) ∧ KLCorrectable q37 (errorsOnParts linePart 1) ∧
    KLCorrectable (q37.prod q37) (errorsOnParts blockPairPart 1) := by
  have hd := q37_dpart
  refine ⟨⟨Q37Aux.parity_preserves, Q37Aux.parity_impl⟩, Q37Aux.parity_sq_impl,
    ⟨Q37Aux.line_preserves, Q37Aux.line_impl⟩,
    ⟨Q37Aux.cnot_preserves q37, Q37Aux.cnot_impl q37 q37Xbar⟩,
    ⟨1, norm_one, Q37Aux.had_eq⟩, ?_, Q37Aux.fact_f37_card, Q37Aux.fact_f37_seven,
    Q37Aux.fact_lt_card, Q37Aux.fact_lt_disj, Q37Aux.fact_lt_image, Q37Aux.fact_ls_inj,
    hd.1, hd.2.1, hd.2.2.1, ?_, ?_, ?_⟩
  · intro N hN; exact ⟨GenAux.clifford_gen N hN, UnivAux.universal N hN⟩
  · exact Q37Aux.kl_of q37 Q37Aux.q37_valid f37Part 3 hd.1 le_rfl
  · exact Q37Aux.kl_of q37 Q37Aux.q37_valid linePart 3 hd.2.1 le_rfl
  · exact Q37Aux.kl_of (q37.prod q37) Q37Aux.prod_valid blockPairPart 7 hd.2.2.1 (by norm_num)
