-- Prove2me | solution 1 for NestedCollisionTS.lemma_4_9
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:10:16.071217+00:00
-- url     : https://prove2.me/submissions/1f218071-f1e0-4648-b36b-85326cdcebef

import Mathlib
import Definitions.hex_72.hex_d2.Def_NestedCollisionTS_Basic
import Definitions.hex_cf.hex_84.Def_NestedCollisionTS_Compressed

set_option autoImplicit false

open NestedCollisionTS

namespace N49

open Matrix

section walsh
variable {k : ℕ}

lemma bxor_val (a b : Fin (2 ^ k)) : (bxor a b).val = a.val ^^^ b.val := by
  simp [bxor]

lemma testBit_bxor (a b : Fin (2 ^ k)) (i : ℕ) :
    (bxor a b).val.testBit i = (a.val.testBit i ^^ b.val.testBit i) := by
  rw [bxor_val, Nat.testBit_xor]

/-- The number of common one-bits. -/
def bcount (a z : Fin (2 ^ k)) : ℕ :=
  ∑ i : Fin k, (if (a.val.testBit i.val && z.val.testBit i.val) then 1 else 0)

lemma bdot_eq (a z : Fin (2 ^ k)) : bdot a z = bcount a z % 2 := rfl

lemma bcount_add (u v z : Fin (2 ^ k)) :
    bcount u z + bcount v z = bcount (bxor v u) z +
      2 * ∑ i : Fin k, (if (u.val.testBit i.val && v.val.testBit i.val && z.val.testBit i.val)
        then 1 else 0) := by
  unfold bcount
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [testBit_bxor]
  cases u.val.testBit i.val <;> cases v.val.testBit i.val <;> cases z.val.testBit i.val <;> simp

lemma neg_one_pow_mod2 (n : ℕ) : (-1 : ℂ) ^ n = (-1 : ℂ) ^ (n % 2) := by
  conv_lhs => rw [← Nat.div_add_mod n 2, pow_add, pow_mul]
  simp

lemma sgn_mul_left (u v z : Fin (2 ^ k)) : sgn u z * sgn v z = sgn (bxor v u) z := by
  unfold sgn
  rw [← pow_add, bdot_eq, bdot_eq, bdot_eq, neg_one_pow_mod2 (bcount u z % 2 + bcount v z % 2)]
  congr 1
  have := bcount_add u v z
  omega

lemma bdot_comm (a b : Fin (2 ^ k)) : bdot a b = bdot b a := by
  unfold bdot
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Bool.and_comm]

lemma sgn_comm (a b : Fin (2 ^ k)) : sgn a b = sgn b a := by
  unfold sgn; rw [bdot_comm]

lemma sgn_mul_right (w z e : Fin (2 ^ k)) : sgn w z * sgn w e = sgn w (bxor z e) := by
  rw [sgn_comm w z, sgn_comm w e, sgn_comm w (bxor z e), mul_comm, sgn_mul_left]

lemma sgn_zero_left (z : Fin (2 ^ k)) : sgn (0 : Fin (2 ^ k)) z = 1 := by
  unfold sgn bdot
  simp

lemma star_sgn (a b : Fin (2 ^ k)) : star (sgn a b) = sgn a b := by
  unfold sgn
  simp

lemma walsh_sum (w : Fin (2 ^ k)) :
    ∑ z : Fin (2 ^ k), sgn w z = if w = 0 then ((2 : ℂ) ^ k) else 0 := by
  by_cases hw : w = 0
  · subst hw
    simp [sgn_zero_left]
  · rw [if_neg hw]
    have hwv : w.val ≠ 0 := by
      intro h; apply hw; exact Fin.ext (by simpa using h)
    obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero hwv
    have hik : i < k := by
      by_contra h
      push_neg at h
      have : w.val < 2 ^ i := lt_of_lt_of_le w.isLt (Nat.pow_le_pow_right (by norm_num) h)
      rw [Nat.testBit_lt_two_pow this] at hi
      exact absurd hi (by simp)
    let e : Fin (2 ^ k) := ⟨2 ^ i, Nat.pow_lt_pow_right (by norm_num) hik⟩
    have hse : sgn w e = -1 := by
      unfold sgn bdot
      have : ∑ j : Fin k, (if (w.val.testBit j.val && e.val.testBit j.val) then 1 else 0) = 1 := by
        rw [Finset.sum_eq_single ⟨i, hik⟩]
        · simp [e, Nat.testBit_two_pow, hi]
        · intro j _ hj
          have hij : i ≠ j.val := by
            intro h; apply hj; exact Fin.ext h.symm
          simp [e, Nat.testBit_two_pow, hij]
        · simp
      rw [this]; norm_num
    have hinv : Function.Involutive (fun z : Fin (2 ^ k) => bxor z e) := by
      intro z; apply Fin.ext; simp only [bxor_val, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    have key : ∑ z, sgn w z = ∑ z, sgn w (bxor z e) :=
      (Equiv.sum_comp hinv.toPerm (sgn w)).symm
    have key2 : ∑ z, sgn w (bxor z e) = -∑ z, sgn w z := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro z _
      rw [← sgn_mul_right, hse]; ring
    have h3 := key.trans key2
    linear_combination h3 / 2

end walsh

section entry
variable {k : ℕ}

lemma c_sq : invSqrtPow k * invSqrtPow k * (2 : ℂ) ^ k = 1 := by
  unfold invSqrtPow
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by positivity)]
  push_cast
  field_simp

lemma star_c : star (invSqrtPow k) = invSqrtPow k := by
  unfold invSqrtPow; rw [Complex.star_def, Complex.conj_ofReal]

lemma inv_two_pow_eq : (((((2 : ℝ) ^ k)⁻¹ : ℝ)) : ℂ) = invSqrtPow k * invSqrtPow k := by
  unfold invSqrtPow
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by positivity)]

/-- The isometry `V` on one entry: `|0̂⟩ ↦ |⊥⟩`, `|v̂⟩ ↦ |χ_v⟩` for `v ≠ 0`. -/
noncomputable def colV (v : Fin (2 ^ k)) : Option (Fin (2 ^ k)) → ℂ := fun o =>
  match o with
  | none => if v = 0 then 1 else 0
  | some y => if v = 0 then 0 else sgn v y * invSqrtPow k

/-- `|χ_v⟩ = 2^{-k/2} ∑_y (-1)^{⟨v,y⟩} |y⟩`. -/
noncomputable def chi (v : Fin (2 ^ k)) : Option (Fin (2 ^ k)) → ℂ := fun o =>
  match o with
  | none => 0
  | some y => sgn v y * invSqrtPow k

/-- The phase of `CPhO'` on one entry. -/
noncomputable def phaseV (u : Fin (2 ^ k)) (o : Option (Fin (2 ^ k))) : ℂ :=
  match o with
  | none => 1
  | some v => sgn u v

lemma E1 (v : Fin (2 ^ k)) : sdMat k *ᵥ colV v = chi v := by
  funext o
  simp only [mulVec, dotProduct, Fintype.sum_option]
  rcases o with _ | z
  · simp only [sdMat, Matrix.of_apply, colV, chi, zero_mul, zero_add]
    by_cases hv : v = 0
    · simp [hv]
    · simp only [hv, if_false]
      have : ∑ y : Fin (2 ^ k), invSqrtPow k * (sgn v y * invSqrtPow k) =
          invSqrtPow k * invSqrtPow k * ∑ y, sgn v y := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _; ring
      rw [this, walsh_sum, if_neg hv, mul_zero]
  · simp only [sdMat, Matrix.of_apply, colV, chi]
    by_cases hv : v = 0
    · subst hv
      simp [sgn_zero_left]
    · simp only [hv, if_false, mul_zero, zero_add]
      have : ∑ y : Fin (2 ^ k), ((if z = y then (1 : ℂ) else 0) - ((((2 : ℝ) ^ k)⁻¹ : ℝ) : ℂ)) *
          (sgn v y * invSqrtPow k) =
          sgn v z * invSqrtPow k - (((2 : ℝ) ^ k)⁻¹ : ℝ) * invSqrtPow k * ∑ y, sgn v y := by
        simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl; intro y _; ring
      rw [this, walsh_sum, if_neg hv, mul_zero, sub_zero]

lemma E2 (u v : Fin (2 ^ k)) : (fun o => phaseV u o * chi v o) = chi (bxor v u) := by
  funext o
  rcases o with _ | z
  · simp [phaseV, chi]
  · simp only [phaseV, chi]
    rw [← mul_assoc, sgn_mul_left]

lemma E3 (w : Fin (2 ^ k)) : sdMat k *ᵥ chi w = colV w := by
  funext o
  simp only [mulVec, dotProduct, Fintype.sum_option]
  have hsum : ∑ y : Fin (2 ^ k), sgn w y = if w = 0 then ((2 : ℂ) ^ k) else 0 := walsh_sum w
  rcases o with _ | z
  · simp only [sdMat, Matrix.of_apply, colV, chi, mul_zero, zero_add]
    have : ∑ y : Fin (2 ^ k), invSqrtPow k * (sgn w y * invSqrtPow k) =
        invSqrtPow k * invSqrtPow k * ∑ y, sgn w y := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _; ring
    rw [this, hsum]
    by_cases hw : w = 0
    · rw [if_pos hw, if_pos hw, c_sq]
    · rw [if_neg hw, if_neg hw, mul_zero]
  · simp only [sdMat, Matrix.of_apply, colV, chi, mul_zero, zero_add]
    have : ∑ y : Fin (2 ^ k), ((if z = y then (1 : ℂ) else 0) - ((((2 : ℝ) ^ k)⁻¹ : ℝ) : ℂ)) *
        (sgn w y * invSqrtPow k) =
        sgn w z * invSqrtPow k - (((2 : ℝ) ^ k)⁻¹ : ℝ) * invSqrtPow k * ∑ y, sgn w y := by
      simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl; intro y _; ring
    rw [this, hsum]
    by_cases hw : w = 0
    · subst hw
      rw [if_pos rfl, if_pos rfl, sgn_zero_left, inv_two_pow_eq]
      have := c_sq (k := k)
      linear_combination (-(invSqrtPow k)) * this
    · rw [if_neg hw, if_neg hw, mul_zero, sub_zero]

lemma colV_orth (v v' : Fin (2 ^ k)) :
    ∑ o : Option (Fin (2 ^ k)), star (colV v o) * colV v' o = if v = v' then 1 else 0 := by
  rw [Fintype.sum_option]
  simp only [colV]
  by_cases hv : v = 0 <;> by_cases hv' : v' = 0
  · subst hv; subst hv'; simp
  · subst hv; simp [hv', Ne.symm hv']
  · subst hv'; simp [hv]
  · simp only [hv, hv', if_false, star_zero, zero_mul, zero_add, star_mul', star_sgn, star_c]
    have : ∑ y : Fin (2 ^ k), sgn v y * invSqrtPow k * (sgn v' y * invSqrtPow k) =
        invSqrtPow k * invSqrtPow k * ∑ y, sgn v y * sgn v' y := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _; ring
    rw [this]
    simp only [sgn_mul_left]
    rw [walsh_sum]
    by_cases hvv : v = v'
    · have : bxor v' v = 0 := by
        rw [hvv]; apply Fin.ext; simp [bxor_val]
      rw [if_pos this, if_pos hvv, c_sq]
    · have : bxor v' v ≠ 0 := by
        intro h
        apply hvv
        apply Fin.ext
        have h2 : (bxor v' v).val = 0 := by rw [h]; rfl
        rw [bxor_val] at h2
        have h3 : ∀ i, v'.val.testBit i = v.val.testBit i := by
          intro i
          have := congrArg (fun n => Nat.testBit n i) h2
          simp only [Nat.testBit_xor, Nat.zero_testBit] at this
          revert this
          cases v'.val.testBit i <;> cases v.val.testBit i <;> simp
        exact (Nat.eq_of_testBit_eq h3).symm
      rw [if_neg this, if_neg hvv, mul_zero]

end entry

section db
variable {M W R : Type} [Fintype M] [DecidableEq M] [Fintype W] [DecidableEq W] [Fintype R]
  [DecidableEq R] {k : ℕ}

/-- A product vector `|a⟩ ⊗ ⊗_b f_b` on the algorithm registers and the compressed database. -/
def prodVec (a : AReg M W R k) (f : M → Option (Fin (2 ^ k)) → ℂ) :
    AReg M W R k × CDB M k → ℂ :=
  fun i => if i.1 = a then ∏ b, f b (i.2 b) else 0

lemma sum_agree (x : M) (D : CDB M k) (F : CDB M k → ℂ) :
    ∑ D2 : CDB M k, (if (∀ b, b ≠ x → D b = D2 b) then F D2 else 0) =
      ∑ o : Option (Fin (2 ^ k)), F (Function.update D x o) := by
  rw [← Finset.sum_filter]
  have hli : ∀ D2 ∈ Finset.univ.filter (fun D2 : CDB M k => ∀ b, b ≠ x → D b = D2 b),
      Function.update D x (D2 x) = D2 := by
    intro D2 hD2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hD2
    funext b
    by_cases hb : b = x
    · subst hb; simp
    · rw [Function.update_of_ne hb]; exact hD2 b hb
  apply Finset.sum_nbij' (fun D2 => D2 x) (fun o => Function.update D x o)
  · intro D2 _; simp
  · intro o _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro b hb
    rw [Function.update_of_ne hb]
  · exact hli
  · intro o _; simp
  · intro D2 hD2
    rw [hli D2 hD2]

lemma prod_update_eval (f : M → Option (Fin (2 ^ k)) → ℂ) (D : CDB M k) (x : M)
    (o : Option (Fin (2 ^ k))) :
    ∏ b, f b (Function.update D x o b) = f x o * ∏ b ∈ Finset.univ.erase x, f b (D b) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ x), Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro b hb
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hb)]

lemma prod_update_fun (f : M → Option (Fin (2 ^ k)) → ℂ) (D : CDB M k) (x : M)
    (g : Option (Fin (2 ^ k)) → ℂ) :
    ∏ b, (Function.update f x g) b (D b) = g (D x) * ∏ b ∈ Finset.univ.erase x, f b (D b) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ x), Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro b hb
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hb)]

lemma SD (a : AReg M W R k) (f : M → Option (Fin (2 ^ k)) → ℂ) :
    stdDecomp (X := M) (W := W) (R := R) (k := k) (some : M → Option M) *ᵥ prodVec a f =
      prodVec a (Function.update f a.1 (sdMat k *ᵥ f a.1)) := by
  funext i
  obtain ⟨a1, D⟩ := i
  simp only [mulVec, dotProduct]
  rw [Fintype.sum_prod_type]
  simp only [stdDecomp, prodVec, Matrix.of_apply]
  rw [Finset.sum_eq_single a]
  · by_cases ha : a1 = a
    · subst ha
      simp only [if_true]
      have h1 : ∀ D2 : CDB M k, (if (∀ b, b ≠ a1.1 → D b = D2 b) then sdMat k (D a1.1) (D2 a1.1)
          else 0) * ∏ b, f b (D2 b) = if (∀ b, b ≠ a1.1 → D b = D2 b) then
            sdMat k (D a1.1) (D2 a1.1) * ∏ b, f b (D2 b) else 0 := by
        intro D2; split_ifs <;> simp
      simp only [h1]
      rw [sum_agree a1.1 D (fun D2 => sdMat k (D a1.1) (D2 a1.1) * ∏ b, f b (D2 b)),
        prod_update_fun]
      simp only [Function.update_self, prod_update_eval, mulVec, dotProduct, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro o _
      ring
    · simp [ha]
  · intro a2 _ ha2
    simp [ha2]
  · simp

lemma CP (a : AReg M W R k) (f : M → Option (Fin (2 ^ k)) → ℂ) :
    cphoPrime (X := M) (W := W) (R := R) (k := k) (some : M → Option M) *ᵥ prodVec a f =
      prodVec a (Function.update f a.1 (fun o => phaseV a.2.1 o * f a.1 o)) := by
  funext i
  obtain ⟨a1, D⟩ := i
  rw [cphoPrime, Matrix.mulVec_diagonal]
  unfold prodVec
  dsimp only
  by_cases ha : a1 = a
  · subst ha
    rw [if_pos rfl, if_pos rfl, prod_update_fun, ← Finset.mul_prod_erase _ _ (Finset.mem_univ a1.1)]
    rcases hD : D a1.1 with _ | v
    · simp only [phaseV]; ring
    · simp only [phaseV]; ring
  · rw [if_neg ha, if_neg ha, mul_zero]

lemma col_cPhO (j : AReg M W R k × SDB M k) :
    cPhO (W := W) (R := R) (k := k) (some : M → Option M) *ᵥ prodVec j.1 (fun b => colV (j.2 b)) =
      prodVec j.1 (fun b => colV (Function.update j.2 j.1.1 (bxor (j.2 j.1.1) j.1.2.1) b)) := by
  rw [cPhO, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, SD, CP, SD]
  congr 1
  funext b
  by_cases hb : b = j.1.1
  · subst hb
    simp only [Function.update_self]
    rw [E1, E2, E3]
  · simp only [Function.update_of_ne hb]

/-- The isometry `𝒱 = I ⊗ V^{⊗M}` from the Hadamard-basis databases to compressed databases. -/
noncomputable def Vbig :
    Matrix (AReg M W R k × CDB M k) (AReg M W R k × SDB M k) ℂ :=
  Matrix.of fun i j => prodVec j.1 (fun b => colV (j.2 b)) i

lemma cPhO_V (ψ : AReg M W R k × SDB M k → ℂ) :
    cPhO (W := W) (R := R) (k := k) (some : M → Option M) *ᵥ (Vbig *ᵥ ψ) =
      Vbig *ᵥ (haO (W := W) (R := R) (k := k) (some : M → Option M) *ᵥ ψ) := by
  funext i
  have lhs : (cPhO (W := W) (R := R) (k := k) (some : M → Option M) *ᵥ (Vbig *ᵥ ψ)) i =
      ∑ j, ψ j * (cPhO (W := W) (R := R) (k := k) (some : M → Option M) *ᵥ
        prodVec j.1 (fun b => colV (j.2 b))) i := by
    simp only [mulVec, dotProduct, Vbig, Matrix.of_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro l _
    ring
  rw [lhs]
  simp only [col_cPhO]
  have hh : haO (W := W) (R := R) (k := k) (some : M → Option M) *ᵥ ψ =
      fun l => ψ ((haoEquiv (W := W) (R := R) (k := k) (some : M → Option M)).symm l) := by
    funext l
    simp only [mulVec, dotProduct, haO, permMat, Matrix.of_apply, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single ((haoEquiv (W := W) (R := R) (k := k) (some : M → Option M)).symm l)]
    · simp
    · intro j _ hj
      rw [if_neg]
      intro h; apply hj; rw [h, Equiv.symm_apply_apply]
    · simp
  rw [hh]
  simp only [mulVec, dotProduct, Vbig, Matrix.of_apply]
  apply Fintype.sum_equiv (haoEquiv (W := W) (R := R) (k := k) (some : M → Option M))
  intro j
  rw [Equiv.symm_apply_apply, mul_comm]
  rfl

lemma liftA_apply {Dr : Type} [Fintype Dr] [DecidableEq Dr]
    (U : Matrix (AReg M W R k) (AReg M W R k) ℂ) (φ : AReg M W R k × Dr → ℂ)
    (a : AReg M W R k) (d : Dr) :
    (liftA (Dr := Dr) U *ᵥ φ) (a, d) = ∑ a1, U a a1 * φ (a1, d) := by
  simp only [mulVec, dotProduct, liftA, Matrix.of_apply]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a1 _
  rw [Finset.sum_eq_single d]
  · simp
  · intro d1 _ hd1; simp [Ne.symm hd1]
  · simp

lemma Vbig_apply (φ : AReg M W R k × SDB M k → ℂ) (a : AReg M W R k) (Dc : CDB M k) :
    (Vbig *ᵥ φ) (a, Dc) = ∑ Dh : SDB M k, (∏ b, colV (Dh b) (Dc b)) * φ (a, Dh) := by
  simp only [mulVec, dotProduct, Vbig, prodVec, Matrix.of_apply]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
  · simp
  · intro a1 _ ha1; simp [Ne.symm ha1]
  · simp

lemma liftA_V (U : Matrix (AReg M W R k) (AReg M W R k) ℂ) (ψ : AReg M W R k × SDB M k → ℂ) :
    liftA (Dr := CDB M k) U *ᵥ (Vbig *ᵥ ψ) = Vbig *ᵥ (liftA (Dr := SDB M k) U *ᵥ ψ) := by
  funext i
  obtain ⟨a, Dc⟩ := i
  rw [liftA_apply, Vbig_apply]
  simp only [Vbig_apply, liftA_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro Dh _
  apply Finset.sum_congr rfl; intro a1 _
  ring

lemma prod_colV_zero (Dc : CDB M k) :
    ∏ b, colV (0 : Fin (2 ^ k)) (Dc b) = if Dc = (fun _ => none) then 1 else 0 := by
  by_cases h : Dc = fun _ => none
  · subst h; simp [colV]
  · rw [if_neg h]
    have : ∃ b, Dc b ≠ none := by
      by_contra hc; push_neg at hc; exact h (funext hc)
    obtain ⟨b, hb⟩ := this
    apply Finset.prod_eq_zero (Finset.mem_univ b)
    rcases hD : Dc b with _ | y
    · exact absurd hD hb
    · simp [colV]

lemma init_eq (φ0 : AReg M W R k → ℂ) :
    (fun z : AReg M W R k × CDB M k => φ0 z.1 * ket (fun _ => none) z.2) =
      Vbig *ᵥ (fun z : AReg M W R k × SDB M k => φ0 z.1 * ket (fun _ => (0 : Fin (2 ^ k))) z.2) := by
  funext z
  obtain ⟨a, Dc⟩ := z
  simp only [mulVec, dotProduct]
  rw [Fintype.sum_prod_type]
  simp only [Vbig, prodVec, Matrix.of_apply, ket]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single (fun _ => (0 : Fin (2 ^ k)))]
    · simp only [if_true, mul_one, prod_colV_zero]
      split_ifs <;> simp
    · intro D1 _ hD1; simp [hD1]
    · simp
  · intro a1 _ ha1; simp [Ne.symm ha1]
  · simp

lemma W_orth (Dh Dh' : SDB M k) :
    ∑ Dc : CDB M k, star (∏ b, colV (Dh b) (Dc b)) * ∏ b, colV (Dh' b) (Dc b) =
      if Dh = Dh' then 1 else 0 := by
  have h1 : ∀ Dc : CDB M k, star (∏ b, colV (Dh b) (Dc b)) * ∏ b, colV (Dh' b) (Dc b) =
      ∏ b, (star (colV (Dh b) (Dc b)) * colV (Dh' b) (Dc b)) := by
    intro Dc
    rw [star_prod, ← Finset.prod_mul_distrib]
  simp only [h1]
  rw [← Fintype.prod_sum (fun b (o : Option (Fin (2 ^ k))) => star (colV (Dh b) o) * colV (Dh' b) o)]
  simp only [colV_orth]
  rw [Finset.prod_boole]
  by_cases h : Dh = Dh'
  · subst h; simp
  · rw [if_neg h, if_neg]
    intro hall
    apply h
    funext b
    exact hall b (Finset.mem_univ b)

lemma W_iso (g : SDB M k → ℂ) :
    ∑ Dc : CDB M k, Complex.normSq (∑ Dh : SDB M k, (∏ b, colV (Dh b) (Dc b)) * g Dh) =
      ∑ Dh : SDB M k, Complex.normSq (g Dh) := by
  apply Complex.ofReal_injective
  push_cast
  have hn : ∀ z : ℂ, (Complex.normSq z : ℂ) = star z * z := by
    intro z; rw [Complex.normSq_eq_conj_mul_self]; rfl
  simp only [hn, star_sum, star_mul', Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  have h2 : ∀ Dh : SDB M k, ∑ Dc : CDB M k, ∑ Dh' : SDB M k,
      star (∏ b, colV (Dh b) (Dc b)) * star (g Dh) * ((∏ b, colV (Dh' b) (Dc b)) * g Dh') =
      star (g Dh) * g Dh := by
    intro Dh
    rw [Finset.sum_comm]
    have h3 : ∀ Dh' : SDB M k, ∑ Dc : CDB M k,
        star (∏ b, colV (Dh b) (Dc b)) * star (g Dh) * ((∏ b, colV (Dh' b) (Dc b)) * g Dh') =
        (star (g Dh) * g Dh') * ∑ Dc : CDB M k,
          star (∏ b, colV (Dh b) (Dc b)) * ∏ b, colV (Dh' b) (Dc b) := by
      intro Dh'
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro Dc _; ring
    simp only [h3, W_orth, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  exact Finset.sum_congr rfl (fun Dh _ => h2 Dh)

lemma outProb_split {Dr : Type} [Fintype Dr] (ψ : AReg M W R k × Dr → ℂ) (r : R) :
    outProb ψ r = ∑ a : AReg M W R k,
      (if a.2.2.2 = r then ∑ d : Dr, Complex.normSq (ψ (a, d)) else 0) := by
  unfold outProb
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : a.2.2.2 = r
  · simp [h]
  · simp [h]

lemma outProb_V (ψ : AReg M W R k × SDB M k → ℂ) (r : R) :
    outProb (Vbig *ᵥ ψ) r = outProb ψ r := by
  rw [outProb_split, outProb_split]
  apply Finset.sum_congr rfl
  intro a _
  split_ifs
  · simp only [Vbig_apply]
    exact W_iso (fun Dh => ψ (a, Dh))
  · rfl

lemma run_zero_eq {T : ℕ} {Dr : Type} [Fintype Dr] [DecidableEq Dr] (A : UAlg M W R k T)
    (O : Matrix (AReg M W R k × Dr) (AReg M W R k × Dr) ℂ) (d0 : Dr) (h : 0 < T + 1) :
    A.run O d0 ⟨0, h⟩ = liftA (A.U 0) *ᵥ (fun z => A.φ0 z.1 * ket d0 z.2) := rfl

lemma run_succ_eq {T : ℕ} {Dr : Type} [Fintype Dr] [DecidableEq Dr] (A : UAlg M W R k T)
    (O : Matrix (AReg M W R k × Dr) (AReg M W R k × Dr) ℂ) (d0 : Dr) (m : ℕ) (h : m + 1 < T + 1) :
    A.run O d0 ⟨m + 1, h⟩ =
      liftA (A.U ⟨min (m + 1) T, by omega⟩) *ᵥ (O *ᵥ A.run O d0 ⟨m, by omega⟩) := rfl

lemma run_V {T : ℕ} (A : UAlg M W R k T) : ∀ (m : ℕ) (hm : m < T + 1),
    A.run (cPhO (W := W) (R := R) (k := k) (some : M → Option M)) (fun _ => none) ⟨m, hm⟩ =
      Vbig *ᵥ A.run (haO (W := W) (R := R) (k := k) (some : M → Option M))
        (fun _ => (0 : Fin (2 ^ k))) ⟨m, hm⟩ := by
  intro m
  induction m with
  | zero =>
    intro hm
    rw [run_zero_eq, run_zero_eq, init_eq, liftA_V]
  | succ m ih =>
    intro hm
    rw [run_succ_eq, run_succ_eq, ih (by omega), cPhO_V, liftA_V]

end db

end N49

open N49

theorem solution {M W R : Type} [Fintype M] [DecidableEq M] [Fintype W] [DecidableEq W]
    [Fintype R] [DecidableEq R] {k T : ℕ} (A : UAlg M W R k T) (r : R) :
    outProb (A.final (cPhO (W := W) (R := R) (k := k) (some : M → Option M)) (fun _ => none)) r =
      outProb (A.final (haO (W := W) (R := R) (k := k) (some : M → Option M)) (fun _ => 0)) r := by
  unfold UAlg.final
  rw [show Fin.last T = ⟨T, by omega⟩ from rfl, run_V A T (by omega), outProb_V]
