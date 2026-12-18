-- Prove2me | solution 1 for SuperaddPerm.lemma_3_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T00:30:47.07768+00:00
-- url     : https://prove2.me/submissions/d76d381f-34f8-4ef9-9170-4aaa5685cad2

import Mathlib
import Definitions.hex_78.hex_8b.Def_SuperaddPerm_Construction

set_option autoImplicit false
set_option linter.unusedSectionVars false

open SuperaddPerm
open Matrix
open scoped Kronecker

namespace L33Proof

variable {n : ℕ}

lemma zeta_prim (n : ℕ) (hn : n ≠ 0) : IsPrimitiveRoot (rootOfUnity n) n := by
  unfold rootOfUnity
  exact Complex.isPrimitiveRoot_exp n hn

lemma zeta_pow_eq (n : ℕ) (hn : n ≠ 0) (x y : ℕ) (h : (x : ZMod n) = (y : ZMod n)) :
    rootOfUnity n ^ x = rootOfUnity n ^ y := by
  have hp := zeta_prim n hn
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rw [← Nat.div_add_mod x n, ← Nat.div_add_mod y n, pow_add, pow_add, pow_mul, pow_mul,
    hp.pow_eq_one, one_pow, one_pow, h]

lemma zeta_pow_ne_zero (n : ℕ) (x : ℕ) : rootOfUnity n ^ x ≠ 0 := by
  unfold rootOfUnity
  exact pow_ne_zero _ (Complex.exp_ne_zero _)

lemma star_zeta_pow (n : ℕ) (hn : n ≠ 0) (x y : ℕ) (h : (x : ZMod n) + (y : ZMod n) = 0) :
    star (rootOfUnity n ^ x) = rootOfUnity n ^ y := by
  have hp := zeta_prim n hn
  have hnorm : ‖rootOfUnity n ^ x‖ = 1 := by
    rw [norm_pow, hp.norm'_eq_one hn, one_pow]
  have hz : rootOfUnity n ^ x * rootOfUnity n ^ y = 1 := by
    rw [← pow_add, ← one_pow 1]
    have : ((x + y : ℕ) : ZMod n) = ((0 : ℕ) : ZMod n) := by push_cast; exact h
    rw [zeta_pow_eq n hn (x + y) 0 this, pow_zero, one_pow]
  have hstar : star (rootOfUnity n ^ x) * rootOfUnity n ^ x = 1 := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hnorm]
    simp
  calc star (rootOfUnity n ^ x) = star (rootOfUnity n ^ x) * (rootOfUnity n ^ x * rootOfUnity n ^ y) := by
        rw [hz, mul_one]
    _ = rootOfUnity n ^ y := by rw [← mul_assoc, hstar, one_mul]

lemma cast_val_add (a b : Fin n) :
    (((a + b : Fin n).val : ℕ) : ZMod n) = ((a.val : ℕ) : ZMod n) + ((b.val : ℕ) : ZMod n) := by
  rw [Fin.val_add, ZMod.natCast_mod]
  push_cast
  ring

lemma cast_val_neg (a : Fin n) :
    (((-a : Fin n).val : ℕ) : ZMod n) = -((a.val : ℕ) : ZMod n) := by
  rw [Fin.val_neg', ZMod.natCast_mod, Nat.cast_sub a.isLt.le, ZMod.natCast_self, zero_sub]

lemma weyl_mul (hn : n ≠ 0) (a b a' b' : Fin n) :
    weyl n a b * weyl n a' b' = rootOfUnity n ^ (b.val * a'.val) • weyl n (a + a') (b + b') := by
  ext i j
  rw [Matrix.mul_apply, Matrix.smul_apply]
  simp only [weyl]
  rw [Finset.sum_eq_single (j + a')]
  · have hc : (i = j + a' + a) ↔ (i = j + (a + a')) := by
      rw [add_assoc, add_comm a' a]
    by_cases hi : i = j + (a + a')
    · rw [if_pos (hc.mpr hi), if_pos rfl, if_pos hi, smul_eq_mul, ← pow_add, ← pow_add]
      apply zeta_pow_eq n hn
      push_cast
      rw [cast_val_add, cast_val_add]
      ring
    · rw [if_neg (fun h => hi (hc.mp h)), if_neg hi, zero_mul, smul_zero]
  · intro k _ hk
    rw [if_neg hk, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma weyl_star (hn : n ≠ 0) [NeZero n] (a b : Fin n) :
    star (weyl n a b) = rootOfUnity n ^ (a.val * b.val) • weyl n (-a) (-b) := by
  ext i j
  rw [Matrix.star_apply, Matrix.smul_apply]
  simp only [weyl]
  have hc : (j = i + a) ↔ (i = j + -a) := by
    constructor
    · intro h
      rw [h, add_neg_cancel_right]
    · intro h
      rw [h, neg_add_cancel_right]
  by_cases hi : i = j + -a
  · rw [if_pos (hc.mpr hi), if_pos hi, smul_eq_mul, ← pow_add]
    apply star_zeta_pow n hn
    have hj : j = i + a := hc.mpr hi
    push_cast
    rw [cast_val_neg, hj, cast_val_add]
    ring
  · rw [if_neg (fun h => hi (hc.mp h)), if_neg hi, star_zero, smul_zero]

lemma weyl_zero (n : ℕ) [NeZero n] : weyl n 0 0 = 1 := by
  ext i j
  simp only [weyl, add_zero, Fin.val_zero, zero_mul, pow_zero, Matrix.one_apply]

lemma weyl_unitary (hn : n ≠ 0) [NeZero n] (a b : Fin n) :
    weyl n a b ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, weyl_star hn, Matrix.mul_smul, weyl_mul hn, smul_smul,
    add_neg_cancel, add_neg_cancel, weyl_zero, ← pow_add]
  have : rootOfUnity n ^ (a.val * b.val + b.val * (-a).val) = 1 := by
    rw [← pow_zero (rootOfUnity n)]
    apply zeta_pow_eq n hn
    push_cast
    rw [cast_val_neg]
    ring
  rw [this, one_smul]

lemma weyl_unitary' (hn : n ≠ 0) [NeZero n] (a b : Fin n) :
    star (weyl n a b) * weyl n a b = 1 := by
  have h := weyl_unitary hn a b
  rw [Matrix.mem_unitaryGroup_iff'] at h
  exact h

lemma weyl_unitary'' (hn : n ≠ 0) [NeZero n] (a b : Fin n) :
    weyl n a b * star (weyl n a b) = 1 := by
  have h := weyl_unitary hn a b
  rw [Matrix.mem_unitaryGroup_iff] at h
  exact h

/-- The trace of a Weyl matrix. -/
lemma trace_weyl (hn : 1 < n) [NeZero n] (a b : Fin n) :
    (weyl n a b).trace = if a = 0 ∧ b = 0 then (n : ℂ) else 0 := by
  have hn0 : n ≠ 0 := by omega
  unfold Matrix.trace
  simp only [Matrix.diag, weyl]
  by_cases ha : a = 0
  · subst ha
    simp only [add_zero, if_true, true_and]
    have hsum : ∑ j : Fin n, rootOfUnity n ^ (b.val * j.val) =
        ∑ j ∈ Finset.range n, (rootOfUnity n ^ b.val) ^ j := by
      rw [← Fin.sum_univ_eq_sum_range (fun j => (rootOfUnity n ^ b.val) ^ j)]
      apply Finset.sum_congr rfl
      intro j _
      rw [← pow_mul]
    rw [hsum]
    by_cases hb : b = 0
    · subst hb
      simp
    · rw [if_neg hb]
      have hp := zeta_prim n hn0
      have hne : rootOfUnity n ^ b.val ≠ 1 := by
        apply hp.pow_ne_one_of_pos_of_lt
        · exact fun h => hb (Fin.ext h)
        · exact b.isLt
      have h1 : (rootOfUnity n ^ b.val) ^ n = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, hp.pow_eq_one, one_pow]
      rw [geom_sum_eq hne, h1, sub_self, zero_div]
  · have : ∀ j : Fin n, ¬ (j = j + a) := by
      intro j h
      apply ha
      have := congrArg (fun x => x - j) h
      simpa using this.symm
    simp only [this, if_false, Finset.sum_const_zero]
    rw [if_neg (fun h => ha h.1)]


/-! ### Bell vectors -/

/-- The matrix whose columns are the Weyl–Bell vectors. -/
noncomputable def BM (n : ℕ) : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ :=
  fun x α => bellVec n α x

lemma sqrt_inv_sq (n : ℕ) (hn : n ≠ 0) :
    ((Real.sqrt n : ℝ) : ℂ)⁻¹ * ((Real.sqrt n : ℝ) : ℂ)⁻¹ = ((n : ℂ))⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg n)]
  push_cast
  rfl

lemma star_sqrt_inv (n : ℕ) : star (((Real.sqrt n : ℝ) : ℂ)⁻¹) = ((Real.sqrt n : ℝ) : ℂ)⁻¹ := by
  rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]

lemma trace_conj_mul {ι : Type} [Fintype ι] (M N : Matrix ι ι ℂ) :
    (Mᴴ * N).trace = ∑ i, ∑ j, star (M j i) * N j i := by
  unfold Matrix.trace
  simp only [Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]

lemma bell_orth (n : ℕ) (hn : 1 < n) [NeZero n] : (BM n)ᴴ * BM n = 1 := by
  have hn0 : n ≠ 0 := by omega
  ext ⟨a, b⟩ ⟨a', b'⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.conjTranspose_apply, BM, bellVec, star_mul', star_sqrt_inv]
  have e : ∀ x y : Fin n, ((Real.sqrt n : ℝ) : ℂ)⁻¹ * star (weyl n a b x y) *
      (((Real.sqrt n : ℝ) : ℂ)⁻¹ * weyl n a' b' x y) =
      ((n : ℂ))⁻¹ * (star (weyl n a b x y) * weyl n a' b' x y) := by
    intro x y
    rw [← sqrt_inv_sq n hn0]
    ring
  simp_rw [e, ← Finset.mul_sum]
  have htr : ∑ x : Fin n, ∑ y : Fin n, star (weyl n a b x y) * weyl n a' b' x y =
      ((weyl n a b)ᴴ * weyl n a' b').trace := by
    rw [trace_conj_mul]
    rw [Finset.sum_comm]
  rw [htr]
  by_cases h : (a, b) = (a', b')
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rw [show (weyl n a b)ᴴ = star (weyl n a b) from rfl, weyl_unitary' hn0, Matrix.trace_one,
      Fintype.card_fin, Matrix.one_apply_eq, inv_mul_cancel₀ (by exact_mod_cast hn0)]
  · rw [Matrix.one_apply_ne h]
    rw [show (weyl n a b)ᴴ = star (weyl n a b) from rfl, weyl_star hn0, Matrix.smul_mul,
      weyl_mul hn0, Matrix.trace_smul, Matrix.trace_smul, trace_weyl hn]
    rw [if_neg]
    · simp
    · rintro ⟨h1, h2⟩
      apply h
      have e1 : a = a' := by
        have := congrArg (fun x => a + x) h1
        simpa using this.symm
      have e2 : b = b' := by
        have := congrArg (fun x => b + x) h2
        simpa using this.symm
      rw [e1, e2]

lemma bell_compl (n : ℕ) (hn : 1 < n) [NeZero n] : BM n * (BM n)ᴴ = 1 :=
  mul_eq_one_comm.mp (bell_orth n hn)


/-- `(Bᴴ M B)_{αα'} = ⟨α|M|α'⟩`. -/
lemma hat_apply (n : ℕ) (M : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) (α α' : Fin n × Fin n) :
    ((BM n)ᴴ * M * BM n) α α' = ∑ x, ∑ y, star (bellVec n α x) * M x y * bellVec n α' y := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, BM, Finset.sum_mul]
  rw [Finset.sum_comm]

lemma hat_diag (n : ℕ) (hn : 1 < n) [NeZero n] (A : Matrix (Fin n) (Fin n) ℂ) (α : Fin n × Fin n) :
    ((BM n)ᴴ * (A ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * BM n) α α = A.trace / n := by
  have hn0 : n ≠ 0 := by omega
  rw [hat_apply]
  obtain ⟨a, b⟩ := α
  simp only [Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, bellVec,
    star_mul', star_sqrt_inv, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have e : ∀ x y z : Fin n, ((Real.sqrt n : ℝ) : ℂ)⁻¹ * star (weyl n a b x y) * A x z *
      (((Real.sqrt n : ℝ) : ℂ)⁻¹ * weyl n a b z y) =
      ((n : ℂ))⁻¹ * (star (weyl n a b x y) * (A x z * weyl n a b z y)) := by
    intro x y z
    rw [← sqrt_inv_sq n hn0]
    ring
  simp_rw [e, ← Finset.mul_sum]
  have htr : ∑ x : Fin n, ∑ y : Fin n, star (weyl n a b x y) * ∑ z, A x z * weyl n a b z y =
      ((weyl n a b)ᴴ * (A * weyl n a b)).trace := by
    rw [trace_conj_mul, Finset.sum_comm]
    simp only [Matrix.mul_apply]
  rw [htr, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    show (weyl n a b)ᴴ = star (weyl n a b) from rfl, weyl_unitary'' hn0, Matrix.one_mul,
    div_eq_inv_mul]

lemma trace_hat_mul (n : ℕ) (hn : 1 < n) [NeZero n] (M M' : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) :
    ((BM n)ᴴ * M * BM n * ((BM n)ᴴ * M' * BM n)).trace = (M * M').trace := by
  have h := bell_compl n hn
  calc ((BM n)ᴴ * M * BM n * ((BM n)ᴴ * M' * BM n)).trace
      = ((BM n)ᴴ * (M * (BM n * (BM n)ᴴ) * M' * BM n)).trace := by
        simp only [Matrix.mul_assoc]
    _ = ((BM n)ᴴ * (M * M' * BM n)).trace := by rw [h, Matrix.mul_one]
    _ = (M * M' * BM n * (BM n)ᴴ).trace := by rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
    _ = (M * M').trace := by rw [Matrix.mul_assoc, h, Matrix.mul_one]

/-- The projection `p_q` onto the first `q` basis vectors. -/
noncomputable def pq (m q : ℕ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.diagonal fun j => if j.val < q then 1 else 0

lemma pq_sq (m q : ℕ) : pq m q * pq m q = pq m q := by
  unfold pq
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext j
  split_ifs <;> simp

lemma trace_pq (m q : ℕ) (hq : q ≤ m) : (pq m q).trace = q := by
  unfold pq
  rw [Matrix.trace_diagonal]
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < q then (1 : ℂ) else 0)]
  rw [← Finset.sum_range_add_sum_Ico _ hq]
  have h1 : ∑ j ∈ Finset.range q, (if j < q then (1 : ℂ) else 0) = q := by
    rw [Finset.sum_congr rfl (fun j hj => if_pos (Finset.mem_range.mp hj))]
    simp
  have h2 : ∑ j ∈ Finset.Ico q m, (if j < q then (1 : ℂ) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [Finset.mem_Ico] at hj
    rw [if_neg (by omega)]
  rw [h1, h2, add_zero]


/-! ### The space `V ⊗ W` -/

abbrev VV (k m : ℕ) := (Fin k × Fin k) × (Fin m × Fin m)
abbrev WW (N ℓ : ℕ) := Fin N × Fin ℓ

/-- Regrouping `H = ℂ^k ⊗ ℂ^k ⊗ ℂ^m ⊗ ℂ^m ⊗ ℂ^N ⊗ ℂ^ℓ` as `V ⊗ W`. -/
def eH (k m N ℓ : ℕ) : HI k m N ℓ ≃ VV k m × WW N ℓ where
  toFun x := (((x.1, x.2.1), (x.2.2.1, x.2.2.2.1)), (x.2.2.2.2.1, x.2.2.2.2.2))
  invFun y := (y.1.1.1, y.1.1.2, y.1.2.1, y.1.2.2, y.2.1, y.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

lemma eH_symm_apply (k m N ℓ : ℕ) (i₁ i₂ : Fin k) (j₁ j₂ : Fin m) (p : Fin N) (s : Fin ℓ) :
    (eH k m N ℓ).symm (((i₁, i₂), (j₁, j₂)), (p, s)) = (i₁, i₂, j₁, j₂, p, s) := rfl

variable {k m N ℓ : ℕ}

/-- The product vector `x ⊗ y`. -/
def kv {α β : Type} (x : α → ℂ) (y : β → ℂ) : α × β → ℂ := fun p => x p.1 * y p.2

/-- `|ξ⟩ = |α⟩_k ⊗ |β⟩_m`. -/
noncomputable def bv (ξ : Theta k m) : VV k m → ℂ := kv (bellVec k ξ.1) (bellVec m ξ.2)

/-- `|ξ⟩⟨ξ|`. -/
noncomputable def Pr (ξ : Theta k m) : Matrix (VV k m) (VV k m) ℂ := vecMulVec (bv ξ) (star (bv ξ))

/-- `U_ξ = P_{σ_ξ} ⊗ R_ξ`. -/
noncomputable def Ux (R : Theta k m → Matrix (Fin ℓ) (Fin ℓ) ℂ) (σ : Theta k m → Equiv.Perm (Fin N))
    (ξ : Theta k m) : Matrix (WW N ℓ) (WW N ℓ) ℂ :=
  permMat (σ ξ) ⊗ₖ R ξ

noncomputable def Dt (R : Theta k m → Matrix (Fin ℓ) (Fin ℓ) ℂ) (σ : Theta k m → Equiv.Perm (Fin N)) :
    Matrix (VV k m × WW N ℓ) (VV k m × WW N ℓ) ℂ :=
  ∑ ξ, Pr ξ ⊗ₖ Ux R σ ξ

noncomputable def Q0 (k m q : ℕ) : Matrix (VV k m) (VV k m) ℂ :=
  (1 : Matrix (Fin k × Fin k) (Fin k × Fin k) ℂ) ⊗ₖ (pq m q ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ))

noncomputable def PiP (N ℓ : ℕ) : Matrix (WW N ℓ) (WW N ℓ) ℂ :=
  projK N ⊗ₖ (1 : Matrix (Fin ℓ) (Fin ℓ) ℂ)

noncomputable def Qt (k m N ℓ q : ℕ) : Matrix (VV k m × WW N ℓ) (VV k m × WW N ℓ) ℂ :=
  Q0 k m q ⊗ₖ PiP N ℓ

noncomputable def Ahat (A : Matrix (Fin k) (Fin k) ℂ) : Matrix (VV k m) (VV k m) ℂ :=
  (A ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) ⊗ₖ (1 : Matrix (Fin m × Fin m) (Fin m × Fin m) ℂ)

noncomputable def piT (N ℓ : ℕ) (A : Matrix (Fin k) (Fin k) ℂ) :
    Matrix (VV k m × WW N ℓ) (VV k m × WW N ℓ) ℂ :=
  Ahat (m := m) A ⊗ₖ (1 : Matrix (WW N ℓ) (WW N ℓ) ℂ)

lemma Dmat_reindex (R : Theta k m → Matrix (Fin ℓ) (Fin ℓ) ℂ) (σ : Theta k m → Equiv.Perm (Fin N)) :
    (Dmat R σ).submatrix (eH k m N ℓ).symm (eH k m N ℓ).symm = Dt R σ := by
  ext ⟨⟨⟨i₁, i₂⟩, ⟨j₁, j₂⟩⟩, ⟨p, s⟩⟩ ⟨⟨⟨i₁', i₂'⟩, ⟨j₁', j₂'⟩⟩, ⟨p', s'⟩⟩
  rw [Matrix.submatrix_apply, eH_symm_apply, eH_symm_apply, Dt, Matrix.sum_apply]
  unfold Dmat
  apply Finset.sum_congr rfl
  intro ξ _
  simp only [Matrix.kroneckerMap_apply, Pr, vecMulVec_apply, bv, kv, Ux, bellProj, Pi.star_apply,
    star_mul']
  ring

lemma Qmat_reindex (q : ℕ) :
    (Qmat k m N ℓ q).submatrix (eH k m N ℓ).symm (eH k m N ℓ).symm = Qt k m N ℓ q := by
  ext ⟨⟨⟨i₁, i₂⟩, ⟨j₁, j₂⟩⟩, ⟨p, s⟩⟩ ⟨⟨⟨i₁', i₂'⟩, ⟨j₁', j₂'⟩⟩, ⟨p', s'⟩⟩
  rw [Matrix.submatrix_apply, eH_symm_apply, eH_symm_apply]
  simp only [Qmat, Qt, Q0, PiP, pq, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.diagonal_apply, Prod.mk.injEq]
  by_cases h1 : i₁ = i₁' <;> by_cases h2 : i₂ = i₂' <;> by_cases h3 : j₁ = j₁' <;>
    by_cases h4 : j₂ = j₂' <;> by_cases h5 : s = s' <;> by_cases h6 : j₁.val < q <;>
    simp [h1, h2, h3, h4, h5, h6]

lemma piK_reindex (A : Matrix (Fin k) (Fin k) ℂ) :
    (piK N ℓ m A).submatrix (eH k m N ℓ).symm (eH k m N ℓ).symm = piT N ℓ A := by
  ext ⟨⟨⟨i₁, i₂⟩, ⟨j₁, j₂⟩⟩, ⟨p, s⟩⟩ ⟨⟨⟨i₁', i₂'⟩, ⟨j₁', j₂'⟩⟩, ⟨p', s'⟩⟩
  rw [Matrix.submatrix_apply, eH_symm_apply, eH_symm_apply]
  simp only [piK, piT, Ahat, Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h2 : i₂ = i₂' <;> by_cases h3 : j₁ = j₁' <;>
    by_cases h4 : j₂ = j₂' <;> by_cases h5 : p = p' <;> by_cases h6 : s = s' <;>
    simp [h2, h3, h4, h5, h6]


/-! ### Projector and unitarity facts -/

lemma bell_ip (n : ℕ) (hn : 1 < n) [NeZero n] (α α' : Fin n × Fin n) :
    star (bellVec n α) ⬝ᵥ bellVec n α' = if α = α' then 1 else 0 := by
  have h := congrFun (congrFun (bell_orth n hn) α) α'
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  rw [dotProduct, ← h]
  rfl

lemma bell_sum (n : ℕ) (hn : 1 < n) [NeZero n] :
    ∑ α : Fin n × Fin n, vecMulVec (bellVec n α) (star (bellVec n α)) = 1 := by
  rw [← bell_compl n hn]
  ext x y
  rw [Matrix.sum_apply, Matrix.mul_apply]
  rfl

lemma bv_ip (hk : 1 < k) (hm : 1 < m) [NeZero k] [NeZero m] (ξ η : Theta k m) :
    star (bv ξ) ⬝ᵥ bv η = if ξ = η then 1 else 0 := by
  have e : star (bv ξ) ⬝ᵥ bv η = (star (bellVec k ξ.1) ⬝ᵥ bellVec k η.1) *
      (star (bellVec m ξ.2) ⬝ᵥ bellVec m η.2) := by
    rw [dotProduct, dotProduct, dotProduct, Fintype.sum_prod_type, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    simp only [bv, kv, Pi.star_apply, star_mul']
    ring
  rw [e, bell_ip k hk, bell_ip m hm]
  by_cases h1 : ξ.1 = η.1 <;> by_cases h2 : ξ.2 = η.2
  · rw [if_pos h1, if_pos h2, if_pos (Prod.ext h1 h2), mul_one]
  · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 (congrArg Prod.snd h)), mul_zero]
  · rw [if_neg h1, if_neg (fun h => h1 (congrArg Prod.fst h)), zero_mul]
  · rw [if_neg h1, if_neg (fun h => h1 (congrArg Prod.fst h)), zero_mul]

lemma vv_mul_vv {ι : Type} [Fintype ι] (a b c d : ι → ℂ) :
    vecMulVec a (star b) * vecMulVec c (star d) = (star b ⬝ᵥ c) • vecMulVec a (star d) := by
  ext i j
  simp only [Matrix.mul_apply, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, dotProduct,
    Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  ring

lemma Pr_mul (hk : 1 < k) (hm : 1 < m) [NeZero k] [NeZero m] (ξ η : Theta k m) :
    Pr ξ * Pr η = if ξ = η then Pr ξ else 0 := by
  unfold Pr
  rw [vv_mul_vv, bv_ip hk hm]
  split_ifs with h
  · subst h; rw [one_smul]
  · rw [zero_smul]

lemma Pr_sum (hk : 1 < k) (hm : 1 < m) [NeZero k] [NeZero m] :
    ∑ ξ : Theta k m, Pr ξ = 1 := by
  have e : ∀ ξ : Theta k m, Pr ξ = vecMulVec (bellVec k ξ.1) (star (bellVec k ξ.1)) ⊗ₖ
      vecMulVec (bellVec m ξ.2) (star (bellVec m ξ.2)) := by
    intro ξ
    ext ⟨x, y⟩ ⟨x', y'⟩
    simp only [Pr, bv, kv, vecMulVec_apply, Matrix.kroneckerMap_apply, Pi.star_apply, star_mul']
    ring
  simp_rw [e]
  rw [Fintype.sum_prod_type]
  have e2 : ∀ α : Ak k, ∑ β : Bm m, vecMulVec (bellVec k α) (star (bellVec k α)) ⊗ₖ
      vecMulVec (bellVec m β) (star (bellVec m β)) =
      vecMulVec (bellVec k α) (star (bellVec k α)) ⊗ₖ
        ∑ β : Bm m, vecMulVec (bellVec m β) (star (bellVec m β)) := by
    intro α
    ext ⟨x, y⟩ ⟨x', y'⟩
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.mul_sum]
  simp_rw [e2, bell_sum m hm]
  have e3 : ∑ α : Ak k, vecMulVec (bellVec k α) (star (bellVec k α)) ⊗ₖ
      (1 : Matrix (Fin m × Fin m) (Fin m × Fin m) ℂ) =
      (∑ α : Ak k, vecMulVec (bellVec k α) (star (bellVec k α))) ⊗ₖ
        (1 : Matrix (Fin m × Fin m) (Fin m × Fin m) ℂ) := by
    ext ⟨x, y⟩ ⟨x', y'⟩
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]
  rw [e3, bell_sum k hk, Matrix.one_kronecker_one]

lemma Pr_herm (ξ : Theta k m) : (Pr ξ)ᴴ = Pr ξ := by
  unfold Pr
  ext i j
  simp [Matrix.conjTranspose_apply, vecMulVec_apply, mul_comm]

lemma permMat_unitary (σ : Equiv.Perm (Fin N)) : permMat σ * (permMat σ)ᴴ = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, permMat, Matrix.one_apply]
  rw [Finset.sum_eq_single (σ.symm i)]
  · simp only [Equiv.apply_symm_apply, if_true, one_mul]
    by_cases h : i = j
    · subst h; simp
    · rw [if_neg (fun h' => h h'.symm), if_neg h, star_zero]
  · intro x _ hx
    rw [if_neg]
    · simp
    · intro h
      apply hx
      rw [h, Equiv.symm_apply_apply]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma Ux_unitary (R : Theta k m → Matrix (Fin ℓ) (Fin ℓ) ℂ) (hR : IsPhaseFamily R)
    (σ : Theta k m → Equiv.Perm (Fin N)) (ξ : Theta k m) :
    Ux R σ ξ * (Ux R σ ξ)ᴴ = 1 := by
  unfold Ux
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, permMat_unitary]
  have h := hR.1 ξ
  rw [Matrix.mem_unitaryGroup_iff] at h
  rw [show (R ξ)ᴴ = star (R ξ) from rfl, h, Matrix.one_kronecker_one]

lemma Dt_conj (R : Theta k m → Matrix (Fin ℓ) (Fin ℓ) ℂ) (σ : Theta k m → Equiv.Perm (Fin N)) :
    (Dt R σ)ᴴ = ∑ ξ, Pr ξ ⊗ₖ (Ux R σ ξ)ᴴ := by
  unfold Dt
  rw [Matrix.conjTranspose_sum]
  apply Finset.sum_congr rfl
  intro ξ _
  rw [Matrix.conjTranspose_kronecker, Pr_herm]

lemma sum_kron_mul_sum {V W ι : Type} [Fintype V] [Fintype W] [Fintype ι]
    (X X' : ι → Matrix V V ℂ) (Y Y' : ι → Matrix W W ℂ) :
    (∑ i, X i ⊗ₖ Y i) * (∑ j, X' j ⊗ₖ Y' j) = ∑ i, ∑ j, (X i * X' j) ⊗ₖ (Y i * Y' j) := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.mul_kronecker_mul]

lemma Dt_unitary (hk : 1 < k) (hm : 1 < m) [NeZero k] [NeZero m]
    (R : Theta k m → Matrix (Fin ℓ) (Fin ℓ) ℂ) (hR : IsPhaseFamily R)
    (σ : Theta k m → Equiv.Perm (Fin N)) : Dt R σ * (Dt R σ)ᴴ = 1 := by
  rw [Dt_conj]
  unfold Dt
  rw [sum_kron_mul_sum]
  have e : ∀ ξ : Theta k m, ∑ η, (Pr ξ * Pr η) ⊗ₖ (Ux R σ ξ * (Ux R σ η)ᴴ) =
      Pr ξ ⊗ₖ (1 : Matrix (WW N ℓ) (WW N ℓ) ℂ) := by
    intro ξ
    simp_rw [Pr_mul hk hm]
    rw [Finset.sum_eq_single ξ]
    · rw [if_pos rfl, Ux_unitary R hR]
    · intro η _ hη
      rw [if_neg (Ne.symm hη), Matrix.zero_kronecker]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [e]
  have e2 : ∑ ξ : Theta k m, Pr ξ ⊗ₖ (1 : Matrix (WW N ℓ) (WW N ℓ) ℂ) =
      (∑ ξ : Theta k m, Pr ξ) ⊗ₖ (1 : Matrix (WW N ℓ) (WW N ℓ) ℂ) := by
    ext ⟨x, y⟩ ⟨x', y'⟩
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]
  rw [e2, Pr_sum hk hm, Matrix.one_kronecker_one]

lemma projK_sq (N : ℕ) (hN : N ≠ 0) : projK N * projK N = projK N := by
  ext i j
  simp only [Matrix.mul_apply, projK]
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

lemma Qt_sq (q : ℕ) (hN : N ≠ 0) : Qt k m N ℓ q * Qt k m N ℓ q = Qt k m N ℓ q := by
  unfold Qt Q0 PiP
  simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul, pq_sq, projK_sq N hN]

lemma Pmat_reindex (q : ℕ) (R : Theta k m → Matrix (Fin ℓ) (Fin ℓ) ℂ)
    (σ : Theta k m → Equiv.Perm (Fin N)) :
    (Pmat q R σ).submatrix (eH k m N ℓ).symm (eH k m N ℓ).symm =
      Dt R σ * Qt k m N ℓ q * (Dt R σ)ᴴ := by
  unfold Pmat
  rw [← Matrix.submatrix_mul_equiv _ _ _ (eH k m N ℓ).symm _,
    ← Matrix.submatrix_mul_equiv _ _ _ (eH k m N ℓ).symm _, ← Matrix.conjTranspose_submatrix,
    Dmat_reindex, Qmat_reindex]

lemma trace_reindex {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (M : Matrix ι ι ℂ) :
    (M.submatrix e.symm e.symm).trace = M.trace := by
  unfold Matrix.trace
  simp only [Matrix.diag, Matrix.submatrix_apply]
  exact e.symm.sum_comp (fun i => M i i)


/-! ### Expansion of the trace -/

/-- `⟨u|M|v⟩`. -/
noncomputable def ip {ι : Type} [Fintype ι] (u : ι → ℂ) (M : Matrix ι ι ℂ) (v : ι → ℂ) : ℂ :=
  star u ⬝ᵥ (M *ᵥ v)

lemma vv_sandwich {ι : Type} [Fintype ι] (a b c d : ι → ℂ) (M : Matrix ι ι ℂ) :
    vecMulVec a (star b) * M * vecMulVec c (star d) = ip b M c • vecMulVec a (star d) := by
  ext i j
  simp only [Matrix.mul_apply, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, ip, dotProduct,
    Matrix.mulVec, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

lemma trace_mul_vv {ι : Type} [Fintype ι] (a d : ι → ℂ) (M : Matrix ι ι ℂ) :
    (M * vecMulVec a (star d)).trace = ip d M a := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, vecMulVec_apply, ip, dotProduct,
    Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

lemma kron_mulVec_kv {α β : Type} [Fintype α] [Fintype β] (x' : α → ℂ) (y' : β → ℂ)
    (M : Matrix α α ℂ) (M' : Matrix β β ℂ) :
    (M ⊗ₖ M') *ᵥ kv x' y' = kv (M *ᵥ x') (M' *ᵥ y') := by
  funext ⟨a, b⟩
  simp only [Matrix.mulVec, dotProduct, kv, Fintype.sum_prod_type, Matrix.kroneckerMap_apply]
  rw [Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro d _
  ring

lemma star_kv_dot {α β : Type} [Fintype α] [Fintype β] (x u : α → ℂ) (y v : β → ℂ) :
    star (kv x y) ⬝ᵥ kv u v = (star x ⬝ᵥ u) * (star y ⬝ᵥ v) := by
  rw [dotProduct, dotProduct, dotProduct, Fintype.sum_prod_type, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  simp only [kv, Pi.star_apply, star_mul']
  ring

lemma ip_kv {α β : Type} [Fintype α] [Fintype β] (x x' : α → ℂ) (y y' : β → ℂ)
    (M : Matrix α α ℂ) (M' : Matrix β β ℂ) :
    ip (kv x y) (M ⊗ₖ M') (kv x' y') = ip x M x' * ip y M' y' := by
  rw [ip, kron_mulVec_kv, star_kv_dot]
  rfl

lemma ip_bell (n : ℕ) (M : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) (α α' : Fin n × Fin n) :
    ip (bellVec n α) M (bellVec n α') = ((BM n)ᴴ * M * BM n) α α' := by
  rw [hat_apply]
  simp only [ip, dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

lemma ip_bell_one (n : ℕ) (hn : 1 < n) [NeZero n] (α α' : Fin n × Fin n) :
    ip (bellVec n α) 1 (bellVec n α') = if α = α' then 1 else 0 := by
  rw [ip, Matrix.one_mulVec, bell_ip n hn]

/-- `â = Bᴴ (A ⊗ I) B`. -/
noncomputable def ahat (k : ℕ) (A : Matrix (Fin k) (Fin k) ℂ) : Matrix (Ak k) (Ak k) ℂ :=
  (BM k)ᴴ * (A ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * BM k

/-- `q̂ = Bᴴ (p_q ⊗ I) B`. -/
noncomputable def qhat (m q : ℕ) : Matrix (Bm m) (Bm m) ℂ :=
  (BM m)ᴴ * (pq m q ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * BM m

lemma ip_Ahat (hm : 1 < m) [NeZero m] (A : Matrix (Fin k) (Fin k) ℂ) (ξ η : Theta k m) :
    ip (bv ξ) (Ahat A) (bv η) = ahat k A ξ.1 η.1 * (if ξ.2 = η.2 then 1 else 0) := by
  unfold bv Ahat
  rw [ip_kv, ip_bell, ip_bell_one m hm]
  rfl

lemma ip_Q0 (hk : 1 < k) [NeZero k] (q : ℕ) (ξ η : Theta k m) :
    ip (bv ξ) (Q0 k m q) (bv η) = (if ξ.1 = η.1 then 1 else 0) * qhat m q ξ.2 η.2 := by
  unfold bv Q0
  rw [ip_kv, ip_bell_one k hk, ip_bell]
  rfl

lemma Pr_sandwich (ξ η : Theta k m) (M : Matrix (VV k m) (VV k m) ℂ) :
    Pr ξ * M * Pr η = ip (bv ξ) M (bv η) • vecMulVec (bv ξ) (star (bv η)) := by
  unfold Pr
  exact vv_sandwich _ _ _ _ _

/-- The expansion of `π(A) P`. -/
noncomputable def MA (q : ℕ) (R : Theta k m → Matrix (Fin ℓ) (Fin ℓ) ℂ)
    (σ : Theta k m → Equiv.Perm (Fin N)) (A : Matrix (Fin k) (Fin k) ℂ) :
    Matrix (VV k m × WW N ℓ) (VV k m × WW N ℓ) ℂ :=
  ∑ ξ, ∑ η, (ip (bv ξ) (Q0 k m q) (bv η) • (Ahat A * vecMulVec (bv ξ) (star (bv η)))) ⊗ₖ
    (Ux R σ ξ * PiP N ℓ * (Ux R σ η)ᴴ)

lemma piT_Pt (q : ℕ) (R : Theta k m → Matrix (Fin ℓ) (Fin ℓ) ℂ) (σ : Theta k m → Equiv.Perm (Fin N))
    (A : Matrix (Fin k) (Fin k) ℂ) :
    piT N ℓ A * (Dt R σ * Qt k m N ℓ q * (Dt R σ)ᴴ) = MA q R σ A := by
  rw [Dt_conj]
  unfold piT Dt Qt MA
  simp only [Matrix.mul_sum, Matrix.sum_mul, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ξ _
  apply Finset.sum_congr rfl
  intro η _
  congr 1
  rw [Matrix.mul_assoc (Ahat A), Matrix.mul_assoc (Ahat A), Pr_sandwich, Matrix.mul_smul]


lemma trace_X {ι : Type} [Fintype ι] (c c' : ℂ) (M M' : Matrix ι ι ℂ) (v1 v2 v3 v4 : ι → ℂ) :
    ((c • (M * vecMulVec v1 (star v2))) * (c' • (M' * vecMulVec v3 (star v4)))).trace =
      c * c' * ip v2 M' v3 * ip v4 M v1 := by
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul]
  have e : M * vecMulVec v1 (star v2) * (M' * vecMulVec v3 (star v4)) =
      M * (vecMulVec v1 (star v2) * M' * vecMulVec v3 (star v4)) := by
    simp only [Matrix.mul_assoc]
  rw [e, vv_sandwich, Matrix.mul_smul, Matrix.trace_smul, trace_mul_vv, smul_eq_mul, smul_eq_mul]
  ring

lemma trace_W (R : Theta k m → Matrix (Fin ℓ) (Fin ℓ) ℂ) (σ : Theta k m → Equiv.Perm (Fin N))
    (ξ1 ξ2 ξ3 ξ4 : Theta k m) :
    (Ux R σ ξ1 * PiP N ℓ * (Ux R σ ξ2)ᴴ * (Ux R σ ξ3 * PiP N ℓ * (Ux R σ ξ4)ᴴ)).trace =
      (permMat (σ ξ1) * projK N * (permMat (σ ξ2))ᴴ *
        (permMat (σ ξ3) * projK N * (permMat (σ ξ4))ᴴ)).trace *
      (R ξ1 * (R ξ2)ᴴ * (R ξ3 * (R ξ4)ᴴ)).trace := by
  unfold Ux PiP
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker]
  simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  rw [Matrix.trace_kronecker]

/-- The summand of the expanded trace. -/
noncomputable def Fsum (q : ℕ) (R : Theta k m → Matrix (Fin ℓ) (Fin ℓ) ℂ)
    (σ : Theta k m → Equiv.Perm (Fin N)) (A₁ A₂ : Matrix (Fin k) (Fin k) ℂ)
    (ξ1 ξ2 ξ3 ξ4 : Theta k m) : ℂ :=
  ip (bv ξ1) (Q0 k m q) (bv ξ2) * ip (bv ξ3) (Q0 k m q) (bv ξ4) * ip (bv ξ2) (Ahat A₂) (bv ξ3) *
    ip (bv ξ4) (Ahat A₁) (bv ξ1) *
    ((permMat (σ ξ1) * projK N * (permMat (σ ξ2))ᴴ *
        (permMat (σ ξ3) * projK N * (permMat (σ ξ4))ᴴ)).trace *
      (R ξ1 * (R ξ2)ᴴ * (R ξ3 * (R ξ4)ᴴ)).trace)

lemma sum_swap_blocks {α : Type} [Fintype α] (g : α → α → α → α → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, g a b c d = ∑ c, ∑ d, ∑ a, ∑ b, g a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, g a b c d = ∑ a, ∑ c, ∑ b, ∑ d, g a b c d := by
        apply Finset.sum_congr rfl; intro a _; exact Finset.sum_comm
    _ = ∑ a, ∑ c, ∑ d, ∑ b, g a b c d := by
        apply Finset.sum_congr rfl; intro a _
        apply Finset.sum_congr rfl; intro c _; exact Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, g a b c d := Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ b, g a b c d := by
        apply Finset.sum_congr rfl; intro c _; exact Finset.sum_comm

lemma trace_MA (q : ℕ) (R : Theta k m → Matrix (Fin ℓ) (Fin ℓ) ℂ)
    (σ : Theta k m → Equiv.Perm (Fin N)) (A₁ A₂ : Matrix (Fin k) (Fin k) ℂ) :
    (MA q R σ A₁ * MA q R σ A₂).trace =
      ∑ ξ1, ∑ ξ2, ∑ ξ3, ∑ ξ4, Fsum q R σ A₁ A₂ ξ1 ξ2 ξ3 ξ4 := by
  rw [sum_swap_blocks (fun ξ1 ξ2 ξ3 ξ4 => Fsum q R σ A₁ A₂ ξ1 ξ2 ξ3 ξ4)]
  unfold MA
  simp only [Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum, ← Matrix.mul_kronecker_mul,
    Matrix.trace_kronecker]
  apply Finset.sum_congr rfl
  intro ξ1 _
  apply Finset.sum_congr rfl
  intro ξ2 _
  apply Finset.sum_congr rfl
  intro ξ3 _
  apply Finset.sum_congr rfl
  intro ξ4 _
  rw [trace_X, trace_W]
  rfl

lemma collapse {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (F : A × B → A × B → A × B → A × B → ℂ)
    (h2 : ∀ ξ1 ξ2 ξ3 ξ4, ξ2 ≠ (ξ1.1, ξ3.2) → F ξ1 ξ2 ξ3 ξ4 = 0)
    (h4 : ∀ ξ1 ξ2 ξ3 ξ4, ξ4 ≠ (ξ3.1, ξ1.2) → F ξ1 ξ2 ξ3 ξ4 = 0) :
    ∑ ξ1, ∑ ξ2, ∑ ξ3, ∑ ξ4, F ξ1 ξ2 ξ3 ξ4 =
      ∑ ξ1, ∑ ξ3, F ξ1 (ξ1.1, ξ3.2) ξ3 (ξ3.1, ξ1.2) := by
  apply Finset.sum_congr rfl
  intro ξ1 _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ξ3 _
  rw [Finset.sum_eq_single (ξ1.1, ξ3.2)]
  · rw [Finset.sum_eq_single (ξ3.1, ξ1.2)]
    · intro ξ4 _ hne
      exact h4 _ _ _ _ hne
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro ξ2 _ hne
    apply Finset.sum_eq_zero
    intro ξ4 _
    exact h2 _ _ _ _ hne
  · intro h; exact absurd (Finset.mem_univ _) h

lemma Fsum_h2 (hk : 1 < k) (hm : 1 < m) [NeZero k] [NeZero m] (q : ℕ)
    (R : Theta k m → Matrix (Fin ℓ) (Fin ℓ) ℂ) (σ : Theta k m → Equiv.Perm (Fin N))
    (A₁ A₂ : Matrix (Fin k) (Fin k) ℂ) (ξ1 ξ2 ξ3 ξ4 : Theta k m) (h : ξ2 ≠ (ξ1.1, ξ3.2)) :
    Fsum q R σ A₁ A₂ ξ1 ξ2 ξ3 ξ4 = 0 := by
  unfold Fsum
  rw [ip_Q0 hk, ip_Ahat hm]
  by_cases h1 : ξ1.1 = ξ2.1
  · by_cases h3 : ξ2.2 = ξ3.2
    · exact absurd (Prod.ext h1.symm h3 : ξ2 = (ξ1.1, ξ3.2)) h
    · rw [if_neg h3]; ring
  · rw [if_neg h1]; ring

lemma Fsum_h4 (hk : 1 < k) (hm : 1 < m) [NeZero k] [NeZero m] (q : ℕ)
    (R : Theta k m → Matrix (Fin ℓ) (Fin ℓ) ℂ) (σ : Theta k m → Equiv.Perm (Fin N))
    (A₁ A₂ : Matrix (Fin k) (Fin k) ℂ) (ξ1 ξ2 ξ3 ξ4 : Theta k m) (h : ξ4 ≠ (ξ3.1, ξ1.2)) :
    Fsum q R σ A₁ A₂ ξ1 ξ2 ξ3 ξ4 = 0 := by
  unfold Fsum
  rw [ip_Q0 hk (q := q) ξ3 ξ4, ip_Ahat hm A₁ ξ4 ξ1]
  by_cases h1 : ξ3.1 = ξ4.1
  · by_cases h3 : ξ4.2 = ξ1.2
    · exact absurd (Prod.ext h1.symm h3 : ξ4 = (ξ3.1, ξ1.2)) h
    · rw [if_neg h3]; ring
  · rw [if_neg h1]; ring


/-! ### Values -/

lemma permMat_unitary' (σ : Equiv.Perm (Fin N)) : (permMat σ)ᴴ * permMat σ = 1 :=
  mul_eq_one_comm.mp (permMat_unitary σ)

lemma perm_projK_comm (σ : Equiv.Perm (Fin N)) : permMat σ * projK N = projK N * permMat σ := by
  ext i j
  have hL : (permMat σ * projK N) i j = projK N (σ.symm i) j := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (σ.symm i)]
    · simp [permMat]
    · intro x _ hx
      simp only [permMat]
      rw [if_neg]
      · ring
      · intro hc
        apply hx
        rw [hc, Equiv.symm_apply_apply]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hR : (projK N * permMat σ) i j = projK N i (σ j) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (σ j)]
    · simp [permMat]
    · intro x _ hx
      simp only [permMat]
      rw [if_neg hx]
      ring
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hL, hR]
  simp only [projK]
  congr 1
  by_cases h : i = σ j
  · subst h; simp
  · rw [if_neg h, if_neg]
    intro hc
    apply h
    rw [← hc, Equiv.apply_symm_apply]

lemma perm_projK_conj (σ : Equiv.Perm (Fin N)) : permMat σ * projK N * (permMat σ)ᴴ = projK N := by
  rw [perm_projK_comm, Matrix.mul_assoc, permMat_unitary, Matrix.mul_one]

lemma trace_projK (N : ℕ) (hN : N ≠ 0) : (projK N).trace = (N : ℂ) - 1 := by
  unfold Matrix.trace projK
  simp only [Matrix.diag, if_true, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  field_simp

lemma tN_rect (hN : N ≠ 0) (σ : Theta k m → Equiv.Perm (Fin N)) (ξ1 ξ3 : Theta k m)
    (h : ξ3.1 = ξ1.1 ∨ ξ1.2 = ξ3.2) :
    (permMat (σ ξ1) * projK N * (permMat (σ (ξ1.1, ξ3.2)))ᴴ *
        (permMat (σ ξ3) * projK N * (permMat (σ (ξ3.1, ξ1.2)))ᴴ)).trace = (N : ℂ) - 1 := by
  rcases h with h | h
  · have e2 : ((ξ1.1, ξ3.2) : Theta k m) = ξ3 := Prod.ext h.symm rfl
    have e4 : ((ξ3.1, ξ1.2) : Theta k m) = ξ1 := Prod.ext h rfl
    rw [e2, e4]
    have : permMat (σ ξ1) * projK N * (permMat (σ ξ3))ᴴ *
        (permMat (σ ξ3) * projK N * (permMat (σ ξ1))ᴴ) =
        permMat (σ ξ1) * (projK N * ((permMat (σ ξ3))ᴴ * permMat (σ ξ3)) * projK N) *
          (permMat (σ ξ1))ᴴ := by
      simp only [Matrix.mul_assoc]
    rw [this, permMat_unitary', Matrix.mul_one, projK_sq N hN, perm_projK_conj, trace_projK N hN]
  · have e2 : ((ξ1.1, ξ3.2) : Theta k m) = ξ1 := Prod.ext rfl h.symm
    have e4 : ((ξ3.1, ξ1.2) : Theta k m) = ξ3 := Prod.ext rfl h
    rw [e2, e4, perm_projK_conj, perm_projK_conj, projK_sq N hN, trace_projK N hN]

lemma ell_ne_zero (R : Theta k m → Matrix (Fin ℓ) (Fin ℓ) ℂ) (hR : IsPhaseFamily R)
    (hk : 1 < k) (hm : 1 < m) : ℓ ≠ 0 := by
  intro hℓ
  subst hℓ
  have hk0 : 0 < k := by omega
  have hm0 : 0 < m := by omega
  have h := hR.2 (⟨0, hk0⟩, ⟨0, hk0⟩) (⟨0, hk0⟩, ⟨0, hk0⟩) (⟨0, hm0⟩, ⟨0, hm0⟩) (⟨0, hm0⟩, ⟨0, hm0⟩)
  rw [if_pos (Or.inl rfl)] at h
  unfold ntr at h
  simp at h

lemma tl_rect (R : Theta k m → Matrix (Fin ℓ) (Fin ℓ) ℂ) (hR : IsPhaseFamily R) (hℓ : ℓ ≠ 0)
    (ξ1 ξ3 : Theta k m) :
    (R ξ1 * (R (ξ1.1, ξ3.2))ᴴ * (R ξ3 * (R (ξ3.1, ξ1.2))ᴴ)).trace =
      (ℓ : ℂ) * (if ξ3.1 = ξ1.1 ∨ ξ1.2 = ξ3.2 then 1 else 0) := by
  have h := hR.2 ξ3.1 ξ1.1 ξ1.2 ξ3.2
  have hℓ' : (ℓ : ℂ) ≠ 0 := by exact_mod_cast hℓ
  rw [← h]
  unfold ntr
  rw [mul_div_cancel₀ _ hℓ']
  have e1 : ((ξ1.1, ξ1.2) : Theta k m) = ξ1 := rfl
  have e3 : ((ξ3.1, ξ3.2) : Theta k m) = ξ3 := rfl
  rw [e1, e3]
  simp only [Matrix.mul_assoc]
  rfl

lemma W_val (hN : N ≠ 0) (R : Theta k m → Matrix (Fin ℓ) (Fin ℓ) ℂ) (hR : IsPhaseFamily R)
    (hℓ : ℓ ≠ 0) (σ : Theta k m → Equiv.Perm (Fin N)) (ξ1 ξ3 : Theta k m) :
    (permMat (σ ξ1) * projK N * (permMat (σ (ξ1.1, ξ3.2)))ᴴ *
        (permMat (σ ξ3) * projK N * (permMat (σ (ξ3.1, ξ1.2)))ᴴ)).trace *
      (R ξ1 * (R (ξ1.1, ξ3.2))ᴴ * (R ξ3 * (R (ξ3.1, ξ1.2))ᴴ)).trace =
    ((N : ℂ) - 1) * ℓ * (if ξ3.1 = ξ1.1 ∨ ξ1.2 = ξ3.2 then 1 else 0) := by
  rw [tl_rect R hR hℓ]
  by_cases h : ξ3.1 = ξ1.1 ∨ ξ1.2 = ξ3.2
  · rw [tN_rect hN σ ξ1 ξ3 h, if_pos h]
    ring
  · rw [if_neg h]
    ring


lemma G_val (hk : 1 < k) (hm : 1 < m) [NeZero k] [NeZero m] (hN : N ≠ 0) (q : ℕ)
    (R : Theta k m → Matrix (Fin ℓ) (Fin ℓ) ℂ) (hR : IsPhaseFamily R) (hℓ : ℓ ≠ 0)
    (σ : Theta k m → Equiv.Perm (Fin N)) (A₁ A₂ : Matrix (Fin k) (Fin k) ℂ) (ξ1 ξ3 : Theta k m) :
    Fsum q R σ A₁ A₂ ξ1 (ξ1.1, ξ3.2) ξ3 (ξ3.1, ξ1.2) =
      ((N : ℂ) - 1) * ℓ * (qhat m q ξ1.2 ξ3.2 * qhat m q ξ3.2 ξ1.2 *
        (ahat k A₂ ξ1.1 ξ3.1 * ahat k A₁ ξ3.1 ξ1.1) *
        (if ξ3.1 = ξ1.1 ∨ ξ1.2 = ξ3.2 then 1 else 0)) := by
  unfold Fsum
  rw [W_val hN R hR hℓ σ ξ1 ξ3, ip_Q0 hk q ξ1, ip_Q0 hk q ξ3, ip_Ahat hm A₂, ip_Ahat hm A₁]
  simp only [if_true]
  ring

lemma sum4_split {A B : Type} [Fintype A] [Fintype B] (X : A → A → ℂ) (Y : B → B → ℂ)
    (P : A → A → Prop) (Q : B → B → Prop) [∀ a a', Decidable (P a a')] [∀ b b', Decidable (Q b b')] :
    ∑ a1, ∑ b1, ∑ a3, ∑ b3, Y b1 b3 * X a1 a3 * (if P a1 a3 ∨ Q b1 b3 then 1 else 0) =
      (∑ a1, ∑ a3, (if P a1 a3 then X a1 a3 else 0)) * (∑ b1, ∑ b3, Y b1 b3) +
      (∑ a1, ∑ a3, X a1 a3) * (∑ b1, ∑ b3, (if Q b1 b3 then Y b1 b3 else 0)) -
      (∑ a1, ∑ a3, (if P a1 a3 then X a1 a3 else 0)) *
        (∑ b1, ∑ b3, (if Q b1 b3 then Y b1 b3 else 0)) := by
  have hprod : ∀ (f : A → A → ℂ) (g : B → B → ℂ),
      (∑ a1, ∑ a3, f a1 a3) * (∑ b1, ∑ b3, g b1 b3) =
        ∑ a1, ∑ b1, ∑ a3, ∑ b3, f a1 a3 * g b1 b3 := by
    intro f g
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a1 _
    rw [Finset.sum_mul]
    have e : ∀ a3, f a1 a3 * (∑ b1, ∑ b3, g b1 b3) = ∑ b1, ∑ b3, f a1 a3 * g b1 b3 := by
      intro a3
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b1 _
      rw [Finset.mul_sum]
    simp_rw [e]
    exact Finset.sum_comm
  rw [hprod, hprod, hprod]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a1 _
  apply Finset.sum_congr rfl
  intro b1 _
  apply Finset.sum_congr rfl
  intro a3 _
  apply Finset.sum_congr rfl
  intro b3 _
  by_cases hP : P a1 a3 <;> by_cases hQ : Q b1 b3 <;> simp [hP, hQ] <;> ring


lemma card_sq (n : ℕ) : (Finset.univ : Finset (Fin n × Fin n)).card = n * n := by
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]

lemma SA_val (hk : 1 < k) [NeZero k] (A₁ A₂ : Matrix (Fin k) (Fin k) ℂ) :
    ∑ a1 : Ak k, ∑ a3 : Ak k, (if a3 = a1 then ahat k A₂ a1 a3 * ahat k A₁ a3 a1 else 0) =
      ((k : ℂ) * k) * (A₂.trace / k * (A₁.trace / k)) := by
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  unfold ahat
  simp only [hat_diag k hk]
  rw [Finset.sum_const, card_sq, nsmul_eq_mul]
  push_cast
  ring

lemma trace_hat_sq (n : ℕ) (M M' : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) :
    ∑ b1, ∑ b3, ((BM n)ᴴ * M * BM n) b1 b3 * ((BM n)ᴴ * M' * BM n) b3 b1 =
      ((BM n)ᴴ * M * BM n * ((BM n)ᴴ * M' * BM n)).trace := by
  unfold Matrix.trace
  simp only [Matrix.diag, Matrix.mul_apply]

lemma SY_val (hm : 1 < m) [NeZero m] (q : ℕ) (hq : q ≤ m) :
    ∑ b1 : Bm m, ∑ b3 : Bm m, qhat m q b1 b3 * qhat m q b3 b1 = (q : ℂ) * m := by
  unfold qhat
  rw [trace_hat_sq, trace_hat_mul m hm, ← Matrix.mul_kronecker_mul, pq_sq, Matrix.one_mul,
    Matrix.trace_kronecker, trace_pq m q hq, Matrix.trace_one, Fintype.card_fin]

lemma SX_val (hk : 1 < k) [NeZero k] (A₁ A₂ : Matrix (Fin k) (Fin k) ℂ) :
    ∑ a1 : Ak k, ∑ a3 : Ak k, ahat k A₂ a1 a3 * ahat k A₁ a3 a1 = (A₂ * A₁).trace * k := by
  unfold ahat
  rw [trace_hat_sq, trace_hat_mul k hk, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    Matrix.trace_kronecker, Matrix.trace_one, Fintype.card_fin]

lemma SB_val (hm : 1 < m) [NeZero m] (q : ℕ) (hq : q ≤ m) :
    ∑ b1 : Bm m, ∑ b3 : Bm m, (if b1 = b3 then qhat m q b1 b3 * qhat m q b3 b1 else 0) =
      ((m : ℂ) * m) * ((q : ℂ) / m * ((q : ℂ) / m)) := by
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  unfold qhat
  simp only [hat_diag m hm, trace_pq m q hq]
  rw [Finset.sum_const, card_sq, nsmul_eq_mul]
  push_cast
  ring

lemma trace_final (hk : 1 < k) (hm : 1 < m) [NeZero k] [NeZero m] (hN : N ≠ 0) (q : ℕ)
    (hq : q ≤ m) (R : Theta k m → Matrix (Fin ℓ) (Fin ℓ) ℂ) (hR : IsPhaseFamily R)
    (σ : Theta k m → Equiv.Perm (Fin N)) (A₁ A₂ : Matrix (Fin k) (Fin k) ℂ) :
    (MA q R σ A₁ * MA q R σ A₂).trace =
      ((N : ℂ) - 1) * ℓ * (((k : ℂ) * k) * (A₂.trace / k * (A₁.trace / k)) * ((q : ℂ) * m) +
        (A₂ * A₁).trace * k * (((m : ℂ) * m) * ((q : ℂ) / m * ((q : ℂ) / m))) -
        ((k : ℂ) * k) * (A₂.trace / k * (A₁.trace / k)) *
          (((m : ℂ) * m) * ((q : ℂ) / m * ((q : ℂ) / m)))) := by
  have hℓ := ell_ne_zero R hR hk hm
  rw [trace_MA, collapse _ (Fsum_h2 hk hm q R σ A₁ A₂) (Fsum_h4 hk hm q R σ A₁ A₂)]
  simp_rw [G_val hk hm hN q R hR hℓ σ A₁ A₂]
  simp_rw [← Finset.mul_sum]
  congr 1
  rw [Fintype.sum_prod_type]
  have e : ∀ (a1 : Ak k) (b1 : Bm m), ∑ ξ3 : Theta k m,
      qhat m q (a1, b1).2 ξ3.2 * qhat m q ξ3.2 (a1, b1).2 *
        (ahat k A₂ (a1, b1).1 ξ3.1 * ahat k A₁ ξ3.1 (a1, b1).1) *
        (if ξ3.1 = (a1, b1).1 ∨ (a1, b1).2 = ξ3.2 then 1 else 0) =
      ∑ a3 : Ak k, ∑ b3 : Bm m, qhat m q b1 b3 * qhat m q b3 b1 *
        (ahat k A₂ a1 a3 * ahat k A₁ a3 a1) * (if a3 = a1 ∨ b1 = b3 then 1 else 0) := by
    intro a1 b1
    rw [Fintype.sum_prod_type]
  simp_rw [e]
  rw [sum4_split (fun a1 a3 => ahat k A₂ a1 a3 * ahat k A₁ a3 a1)
    (fun b1 b3 => qhat m q b1 b3 * qhat m q b3 b1) (fun a1 a3 => a3 = a1) (fun b1 b3 => b1 = b3)]
  rw [SA_val hk, SY_val hm q hq, SX_val hk, SB_val hm q hq]

end L33Proof

open L33Proof

/-- **Lemma 3.3** (Lovitz–Wu, arXiv:2608.25961v2, p. 19). -/
theorem solution (k m q ℓ : ℕ) (hk : 2 ≤ k) (hm : 2 ≤ m) (hq : 1 ≤ q) (hqm : q < m)
    (R : Theta k m → Matrix (Fin ℓ) (Fin ℓ) ℂ) (hR : IsPhaseFamily R)
    (N : ℕ) (hN : 2 ≤ N) (σ : Theta k m → Equiv.Perm (Fin N))
    (A₁ A₂ : Matrix (Fin k) (Fin k) ℂ) :
    phiN k m N ℓ (piK N ℓ m A₁ * Pmat q R σ * piK N ℓ m A₂ * Pmat q R σ) =
        ((q : ℂ) / m) ^ 2 * ntr (A₁ * A₂) + ((q : ℂ) / m) * (1 - (q : ℂ) / m) * ntr A₁ * ntr A₂ ∧
    tauN k m N ℓ q (GammaN q R σ A₁ * GammaN q R σ A₂) =
        ((q : ℂ) / m) * ntr (A₁ * A₂) + (1 - (q : ℂ) / m) * ntr A₁ * ntr A₂ := by
  haveI : NeZero k := ⟨by omega⟩
  haveI : NeZero m := ⟨by omega⟩
  have hk1 : 1 < k := by omega
  have hm1 : 1 < m := by omega
  have hN0 : N ≠ 0 := by omega
  have hℓ := ell_ne_zero R hR hk1 hm1
  have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hℓC : (ℓ : ℂ) ≠ 0 := by exact_mod_cast hℓ
  have hN1 : (N : ℂ) - 1 ≠ 0 := by
    have e : (N : ℂ) - 1 = ((N - 1 : ℕ) : ℂ) := by
      push_cast [Nat.cast_sub (show 1 ≤ N by omega)]
      ring
    rw [e]
    exact_mod_cast (show N - 1 ≠ 0 by omega)
  set Pt := Dt R σ * Qt k m N ℓ q * (Dt R σ)ᴴ with hPt
  have hDD : (Dt R σ)ᴴ * Dt R σ = 1 := mul_eq_one_comm.mp (Dt_unitary hk1 hm1 R hR σ)
  have hPP : Pt * Pt = Pt := by
    calc Pt * Pt = Dt R σ * Qt k m N ℓ q * ((Dt R σ)ᴴ * Dt R σ) * Qt k m N ℓ q * (Dt R σ)ᴴ := by
          rw [hPt]; simp only [Matrix.mul_assoc]
      _ = Dt R σ * (Qt k m N ℓ q * Qt k m N ℓ q) * (Dt R σ)ᴴ := by
          rw [hDD, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Pt := by rw [Qt_sq q hN0]
  have hT : (piK N ℓ m A₁ * Pmat q R σ * piK N ℓ m A₂ * Pmat q R σ).trace =
      (MA q R σ A₁ * MA q R σ A₂).trace := by
    rw [← trace_reindex (eH k m N ℓ)]
    rw [← Matrix.submatrix_mul_equiv _ _ _ (eH k m N ℓ).symm _,
      ← Matrix.submatrix_mul_equiv _ _ _ (eH k m N ℓ).symm _,
      ← Matrix.submatrix_mul_equiv _ _ _ (eH k m N ℓ).symm _]
    rw [piK_reindex, piK_reindex, Pmat_reindex]
    rw [← piT_Pt q R σ A₁, ← piT_Pt q R σ A₂]
    simp only [Matrix.mul_assoc]
  have hT2 : (GammaN q R σ A₁ * GammaN q R σ A₂).trace = (MA q R σ A₁ * MA q R σ A₂).trace := by
    unfold GammaN
    rw [← trace_reindex (eH k m N ℓ)]
    rw [← Matrix.submatrix_mul_equiv _ _ _ (eH k m N ℓ).symm _,
      ← Matrix.submatrix_mul_equiv _ _ _ (eH k m N ℓ).symm _,
      ← Matrix.submatrix_mul_equiv _ _ _ (eH k m N ℓ).symm _,
      ← Matrix.submatrix_mul_equiv _ _ _ (eH k m N ℓ).symm _,
      ← Matrix.submatrix_mul_equiv _ _ _ (eH k m N ℓ).symm _]
    rw [piK_reindex, piK_reindex, Pmat_reindex]
    rw [← hPt]
    have e1 : Pt * piT N ℓ A₁ * Pt * (Pt * piT N ℓ A₂ * Pt) =
        Pt * (piT N ℓ A₁ * Pt * piT N ℓ A₂ * Pt) := by
      calc Pt * piT N ℓ A₁ * Pt * (Pt * piT N ℓ A₂ * Pt)
          = Pt * piT N ℓ A₁ * (Pt * Pt) * piT N ℓ A₂ * Pt := by simp only [Matrix.mul_assoc]
        _ = Pt * (piT N ℓ A₁ * Pt * piT N ℓ A₂ * Pt) := by
          rw [hPP]; simp only [Matrix.mul_assoc]
    rw [e1, Matrix.trace_mul_comm]
    have e2 : piT N ℓ A₁ * Pt * piT N ℓ A₂ * Pt * Pt = piT N ℓ A₁ * Pt * (piT N ℓ A₂ * Pt) := by
      rw [Matrix.mul_assoc _ Pt Pt, hPP]; simp only [Matrix.mul_assoc]
    rw [e2, ← piT_Pt q R σ A₁, ← piT_Pt q R σ A₂]
  have htr : (A₂ * A₁).trace = (A₁ * A₂).trace := Matrix.trace_mul_comm A₂ A₁
  constructor
  · unfold phiN
    rw [hT, trace_final hk1 hm1 hN0 q hqm.le R hR σ A₁ A₂, htr]
    unfold ntr
    push_cast
    field_simp
    ring
  · unfold tauN
    rw [hT2, trace_final hk1 hm1 hN0 q hqm.le R hR σ A₁ A₂, htr]
    unfold ntr
    push_cast
    field_simp
    ring
