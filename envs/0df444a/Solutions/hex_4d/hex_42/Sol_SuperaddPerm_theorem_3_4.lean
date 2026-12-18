-- Prove2me | solution 1 for SuperaddPerm.theorem_3_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T01:47:52.870506+00:00
-- url     : https://prove2.me/submissions/6d0526f9-9938-4ece-8392-10d10260a9d3

import Definitions.hex_78.hex_8b.Def_SuperaddPerm_Construction
import Theorems.hex_74.hex_7c.Thm_SuperaddPerm_lemma_3_3

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

open SuperaddPerm
open Matrix
open scoped Kronecker

namespace T34Aux

/-! ### Roots of unity -/

lemma prim (n : ℕ) (hn : n ≠ 0) : IsPrimitiveRoot (rootOfUnity n) n := by
  unfold rootOfUnity
  exact Complex.isPrimitiveRoot_exp n hn

lemma norm_root (n : ℕ) (hn : n ≠ 0) (a : ℕ) : ‖rootOfUnity n ^ a‖ = 1 := by
  rw [norm_pow, (prim n hn).norm'_eq_one hn, one_pow]

lemma star_mul_self_root (n : ℕ) (hn : n ≠ 0) (a : ℕ) :
    star (rootOfUnity n ^ a) * rootOfUnity n ^ a = 1 := by
  rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_root n hn]
  simp

lemma geom_root (n : ℕ) (w : ℂ) (hw : w ^ n = 1) :
    ∑ j : Fin n, w ^ j.val = if w = 1 then (n : ℂ) else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => w ^ j) n]
  split_ifs with h
  · subst h; simp
  · rw [geom_sum_eq h, hw, sub_self, zero_div]

/-- `∑_j conj(ζ^{aj}) ζ^{bj} = n [a = b]` for `a, b < n`. -/
lemma orth_root (n : ℕ) (hn : n ≠ 0) (a b : ℕ) (ha : a < n) (hb : b < n) :
    ∑ j : Fin n, star (rootOfUnity n ^ a) ^ j.val * (rootOfUnity n ^ b) ^ j.val =
      if a = b then (n : ℂ) else 0 := by
  have hp := prim n hn
  simp only [← mul_pow]
  rw [geom_root n]
  · congr 1
    apply propext
    constructor
    · intro h
      have h1 : rootOfUnity n ^ a = rootOfUnity n ^ b := by
        have e := star_mul_self_root n hn a
        calc rootOfUnity n ^ a = rootOfUnity n ^ a * (star (rootOfUnity n ^ a) * rootOfUnity n ^ b) := by
              rw [h, mul_one]
          _ = (star (rootOfUnity n ^ a) * rootOfUnity n ^ a) * rootOfUnity n ^ b := by ring
          _ = rootOfUnity n ^ b := by rw [e, one_mul]
      exact hp.pow_inj ha hb h1
    · intro h; subst h; exact star_mul_self_root n hn a
  · rw [mul_pow, ← star_pow, ← pow_mul, ← pow_mul, mul_comm a n, mul_comm b n, pow_mul, pow_mul,
      hp.pow_eq_one, one_pow, one_pow, star_one, one_mul]

/-! ### The isometry onto `K_N = |+⟩^⊥` -/

/-- `V_N e_s = N^{-1/2} ∑_n ζ_N^{(s+1)n} e_n`, `s < N − 1`. -/
noncomputable def VN (N : ℕ) : Matrix (Fin N) (Fin (N - 1)) ℂ :=
  fun n s => ((Real.sqrt N : ℝ) : ℂ)⁻¹ * rootOfUnity N ^ ((s.val + 1) * n.val)

lemma sqrt_inv_sq (N : ℕ) (hN : N ≠ 0) :
    star (((Real.sqrt N : ℝ) : ℂ)⁻¹) * ((Real.sqrt N : ℝ) : ℂ)⁻¹ = ((N : ℂ))⁻¹ := by
  rw [RCLike.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (Nat.cast_nonneg _)]
  simp

lemma VN_isom (N : ℕ) (hN : 2 ≤ N) : (VN N)ᴴ * VN N = 1 := by
  have hN0 : N ≠ 0 := by omega
  ext s s'
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.conjTranspose_apply, VN, star_mul', pow_mul]
  have e : ∀ n : Fin N, star (((Real.sqrt N : ℝ) : ℂ)⁻¹) * star ((rootOfUnity N ^ (s.val + 1)) ^ n.val) *
      (((Real.sqrt N : ℝ) : ℂ)⁻¹ * (rootOfUnity N ^ (s'.val + 1)) ^ n.val) =
      ((N : ℂ))⁻¹ * (star (rootOfUnity N ^ (s.val + 1)) ^ n.val * (rootOfUnity N ^ (s'.val + 1)) ^ n.val) := by
    intro n
    rw [← sqrt_inv_sq N hN0, star_pow]
    ring
  rw [Finset.sum_congr rfl (fun n _ => e n), ← Finset.mul_sum,
    orth_root N hN0 _ _ (by omega) (by omega)]
  have hs : (s.val + 1 = s'.val + 1) ↔ s = s' := by
    constructor
    · intro h; exact Fin.ext (by omega)
    · intro h; rw [h]
  by_cases h : s = s'
  · rw [if_pos (hs.mpr h), if_pos h]
    field_simp
  · rw [if_neg (fun h' => h (hs.mp h')), if_neg h, mul_zero]

lemma VN_proj (N : ℕ) (hN : 2 ≤ N) : VN N * (VN N)ᴴ = projK N := by
  have hN0 : N ≠ 0 := by omega
  ext n n'
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, VN, star_mul', projK]
  set w := rootOfUnity N ^ n.val * star (rootOfUnity N ^ n'.val) with hw
  have e : ∀ s : Fin (N - 1), ((Real.sqrt N : ℝ) : ℂ)⁻¹ * rootOfUnity N ^ ((s.val + 1) * n.val) *
      (star (((Real.sqrt N : ℝ) : ℂ)⁻¹) * star (rootOfUnity N ^ ((s.val + 1) * n'.val))) =
      ((N : ℂ))⁻¹ * w ^ (s.val + 1) := by
    intro s
    rw [← sqrt_inv_sq N hN0, hw, mul_pow, ← star_pow, ← pow_mul, ← pow_mul, mul_comm n.val, mul_comm n'.val]
    ring
  rw [Finset.sum_congr rfl (fun s _ => e s), ← Finset.mul_sum]
  have hsum : ∑ s : Fin (N - 1), w ^ (s.val + 1) = (∑ t : Fin N, w ^ t.val) - 1 := by
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    rw [Fin.sum_univ_eq_sum_range (fun t => w ^ t) (M + 1), Finset.sum_range_succ']
    simp only [pow_zero, add_sub_cancel_right]
    rw [Fin.sum_univ_eq_sum_range (fun t => w ^ (t + 1)) (M + 1 - 1)]
    simp
  have hw1 : w ^ N = 1 := by
    rw [hw, mul_pow, ← star_pow, ← pow_mul, ← pow_mul, mul_comm n.val, mul_comm n'.val, pow_mul, pow_mul,
      (prim N hN0).pow_eq_one, one_pow, one_pow, star_one, one_mul]
  rw [hsum, geom_root N w hw1]
  have hiff : w = 1 ↔ n = n' := by
    constructor
    · intro h
      have h1 : rootOfUnity N ^ n.val = rootOfUnity N ^ n'.val := by
        have e2 := star_mul_self_root N hN0 n'.val
        calc rootOfUnity N ^ n.val = w * rootOfUnity N ^ n'.val := by
              rw [hw, mul_assoc, e2, mul_one]
          _ = rootOfUnity N ^ n'.val := by rw [h, one_mul]
      exact Fin.ext ((prim N hN0).pow_inj n.isLt n'.isLt h1)
    · intro h; rw [hw, h, mul_comm]; exact star_mul_self_root N hN0 n'.val
  by_cases h : n = n'
  · rw [if_pos (hiff.mpr h), if_pos h]
    field_simp
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]
    ring

/-! ### The embedding `ℂ^q → ℂ^m` -/

noncomputable def Eq' (m q : ℕ) (h : q ≤ m) : Matrix (Fin m) (Fin q) ℂ :=
  fun i j => if i = Fin.castLE h j then 1 else 0

lemma Eq_isom (m q : ℕ) (h : q ≤ m) : (Eq' m q h)ᴴ * Eq' m q h = 1 := by
  ext j j'
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.conjTranspose_apply, Eq']
  rw [Finset.sum_eq_single (Fin.castLE h j)]
  · simp only [if_true, star_one, one_mul]
    by_cases hj : j = j'
    · subst hj; simp
    · rw [if_neg (fun e => hj (Fin.castLE_injective h e)), if_neg hj]
  · intro i _ hi
    rw [if_neg hi, star_zero, zero_mul]
  · intro h'; exact absurd (Finset.mem_univ _) h'

lemma Eq_proj (m q : ℕ) (h : q ≤ m) (i i' : Fin m) :
    (Eq' m q h * (Eq' m q h)ᴴ) i i' = if i = i' ∧ i.val < q then 1 else 0 := by
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, Eq']
  by_cases hi : i.val < q
  · rw [Finset.sum_eq_single ⟨i.val, hi⟩]
    · have : i = Fin.castLE h ⟨i.val, hi⟩ := Fin.ext rfl
      rw [if_pos this]
      by_cases hii : i = i'
      · subst hii; rw [if_pos this, if_pos ⟨rfl, hi⟩]; simp
      · rw [if_neg (fun e => hii (this.trans e.symm)), if_neg (fun e => hii e.1)]; simp
    · intro j _ hj
      rw [if_neg]
      · simp
      · intro e
        apply hj
        apply Fin.ext
        have := congrArg Fin.val e
        simp only [Fin.coe_castLE] at this
        simp [this]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · rw [if_neg (fun e => hi e.2)]
    apply Finset.sum_eq_zero
    intro j _
    rw [if_neg]
    · simp
    · intro e; exact hi (by rw [e]; exact j.isLt)

/-! ### Weyl–Bell bases -/

lemma bellVec_apply (n : ℕ) (α : Fin n × Fin n) (x : Fin n × Fin n) :
    bellVec n α x = if x.1 = x.2 + α.1 then ((Real.sqrt n : ℝ) : ℂ)⁻¹ *
      (rootOfUnity n ^ α.2.val) ^ x.2.val else 0 := by
  unfold bellVec weyl
  split_ifs <;> simp [pow_mul]

lemma bell_orth (n : ℕ) (hn : 2 ≤ n) (α α' : Fin n × Fin n) :
    ∑ x, star (bellVec n α x) * bellVec n α' x = if α = α' then 1 else 0 := by
  haveI : NeZero n := ⟨by omega⟩
  have hn0 : n ≠ 0 := by omega
  simp only [bellVec_apply]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have e : ∀ j : Fin n, (∑ i : Fin n, star (if i = j + α.1 then ((Real.sqrt n : ℝ) : ℂ)⁻¹ *
        (rootOfUnity n ^ α.2.val) ^ j.val else 0) *
      (if i = j + α'.1 then ((Real.sqrt n : ℝ) : ℂ)⁻¹ * (rootOfUnity n ^ α'.2.val) ^ j.val else 0)) =
      if α.1 = α'.1 then ((n : ℂ))⁻¹ *
        (star (rootOfUnity n ^ α.2.val) ^ j.val * (rootOfUnity n ^ α'.2.val) ^ j.val) else 0 := by
    intro j
    rw [Finset.sum_eq_single (j + α.1)]
    · rw [if_pos rfl]
      by_cases h : α.1 = α'.1
      · rw [if_pos (by rw [h]), if_pos h, star_mul', ← sqrt_inv_sq n hn0, star_pow]; ring
      · rw [if_neg (fun e => h (add_left_cancel e)), if_neg h, mul_zero]
    · intro i _ hi
      rw [if_neg hi, star_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Finset.sum_congr rfl (fun j _ => e j)]
  by_cases h1 : α.1 = α'.1
  · simp only [if_pos h1]
    rw [← Finset.mul_sum, orth_root n hn0 _ _ α.2.isLt α'.2.isLt]
    by_cases h2 : α.2 = α'.2
    · rw [if_pos (congrArg Fin.val h2), if_pos (Prod.ext h1 h2)]
      field_simp
    · rw [if_neg (fun e => h2 (Fin.ext e)), if_neg (fun e => h2 (congrArg Prod.snd e)), mul_zero]
  · simp only [if_neg h1, Finset.sum_const_zero]
    rw [if_neg (fun e => h1 (congrArg Prod.fst e))]

lemma bell_compl (n : ℕ) (hn : 2 ≤ n) (x y : Fin n × Fin n) :
    ∑ α, bellVec n α x * star (bellVec n α y) = if x = y then 1 else 0 := by
  haveI : NeZero n := ⟨by omega⟩
  have hn0 : n ≠ 0 := by omega
  simp only [bellVec_apply]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (x.1 - x.2)]
  · have hx : x.1 = x.2 + (x.1 - x.2) := by abel
    simp only [if_pos hx]
    by_cases hy : y.1 = y.2 + (x.1 - x.2)
    · simp only [if_pos hy]
      have e : ∀ b : Fin n, ((Real.sqrt n : ℝ) : ℂ)⁻¹ * (rootOfUnity n ^ b.val) ^ x.2.val *
          star (((Real.sqrt n : ℝ) : ℂ)⁻¹ * (rootOfUnity n ^ b.val) ^ y.2.val) =
          ((n : ℂ))⁻¹ * (star (rootOfUnity n ^ y.2.val) ^ b.val * (rootOfUnity n ^ x.2.val) ^ b.val) := by
        intro b
        rw [star_mul', ← sqrt_inv_sq n hn0]
        simp only [star_pow, ← pow_mul]
        rw [mul_comm b.val x.2.val, mul_comm b.val y.2.val]
        ring
      rw [Finset.sum_congr rfl (fun b _ => e b), ← Finset.mul_sum,
        orth_root n hn0 _ _ y.2.isLt x.2.isLt]
      by_cases h2 : y.2 = x.2
      · rw [if_pos (congrArg Fin.val h2)]
        have hxy : x = y := by
          apply Prod.ext
          · rw [hy, h2]; abel
          · exact h2.symm
        rw [if_pos hxy]
        field_simp
      · rw [if_neg (fun e => h2 (Fin.ext e)), if_neg (fun e => h2 (congrArg Prod.snd e).symm),
          mul_zero]
    · simp only [if_neg hy, star_zero, mul_zero, Finset.sum_const_zero]
      rw [if_neg]
      intro hxy
      apply hy
      rw [← hxy]; abel
  · intro a _ ha
    apply Finset.sum_eq_zero
    intro b _
    rw [if_neg, zero_mul]
    intro hx
    apply ha
    rw [hx]; abel
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### `D` is unitary -/

section DU

variable {k m N ℓ : ℕ}

abbrev UU (k m : ℕ) := Fin k × Fin k × Fin m × Fin m
abbrev VV (N ℓ : ℕ) := Fin N × Fin ℓ

noncomputable def Xi (ξ : Theta k m) (u : UU k m) : ℂ :=
  bellVec k ξ.1 (u.1, u.2.1) * bellVec m ξ.2 (u.2.2.1, u.2.2.2)

lemma Xi_orth (hk : 2 ≤ k) (hm : 2 ≤ m) (ξ ξ' : Theta k m) :
    star (Xi ξ) ⬝ᵥ Xi ξ' = if ξ = ξ' then 1 else 0 := by
  unfold dotProduct Xi
  simp only [Pi.star_apply, star_mul']
  have : ∑ u : UU k m, star (bellVec k ξ.1 (u.1, u.2.1)) * star (bellVec m ξ.2 (u.2.2.1, u.2.2.2)) *
      (bellVec k ξ'.1 (u.1, u.2.1) * bellVec m ξ'.2 (u.2.2.1, u.2.2.2)) =
      (∑ x : Fin k × Fin k, star (bellVec k ξ.1 x) * bellVec k ξ'.1 x) *
      (∑ y : Fin m × Fin m, star (bellVec m ξ.2 y) * bellVec m ξ'.2 y) := by
    rw [Finset.sum_mul_sum]
    simp only [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro c _
    apply Finset.sum_congr rfl; intro d _
    ring
  rw [this, bell_orth k hk, bell_orth m hm]
  by_cases h1 : ξ.1 = ξ'.1 <;> by_cases h2 : ξ.2 = ξ'.2 <;> simp [h1, h2, Prod.ext_iff]

lemma Xi_compl (hk : 2 ≤ k) (hm : 2 ≤ m) (u u' : UU k m) :
    ∑ ξ : Theta k m, Xi ξ u * star (Xi ξ u') = if u = u' then 1 else 0 := by
  unfold Xi
  simp only [star_mul']
  have : ∑ ξ : Theta k m, bellVec k ξ.1 (u.1, u.2.1) * bellVec m ξ.2 (u.2.2.1, u.2.2.2) *
      (star (bellVec k ξ.1 (u'.1, u'.2.1)) * star (bellVec m ξ.2 (u'.2.2.1, u'.2.2.2))) =
      (∑ α : Ak k, bellVec k α (u.1, u.2.1) * star (bellVec k α (u'.1, u'.2.1))) *
      (∑ β : Bm m, bellVec m β (u.2.2.1, u.2.2.2) * star (bellVec m β (u'.2.2.1, u'.2.2.2))) := by
    rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    ring
  rw [this, bell_compl k hk, bell_compl m hm]
  obtain ⟨u1, u2, u3, u4⟩ := u
  obtain ⟨v1, v2, v3, v4⟩ := u'
  by_cases h1 : u1 = v1 <;> by_cases h2 : u2 = v2 <;> by_cases h3 : u3 = v3 <;>
    by_cases h4 : u4 = v4 <;> simp [h1, h2, h3, h4]

noncomputable def Bmat (ξ : Theta k m) : Matrix (UU k m) (UU k m) ℂ := vecMulVec (Xi ξ) (star (Xi ξ))

noncomputable def Mmat (R : Theta k m → Matrix (Fin ℓ) (Fin ℓ) ℂ) (σ : Theta k m → Equiv.Perm (Fin N))
    (ξ : Theta k m) : Matrix (VV N ℓ) (VV N ℓ) ℂ :=
  permMat (σ ξ) ⊗ₖ R ξ

noncomputable def Dk (R : Theta k m → Matrix (Fin ℓ) (Fin ℓ) ℂ) (σ : Theta k m → Equiv.Perm (Fin N)) :
    Matrix (UU k m × VV N ℓ) (UU k m × VV N ℓ) ℂ :=
  ∑ ξ : Theta k m, Bmat ξ ⊗ₖ Mmat R σ ξ

def eHI (k m N ℓ : ℕ) : HI k m N ℓ ≃ UU k m × VV N ℓ where
  toFun x := ((x.1, x.2.1, x.2.2.1, x.2.2.2.1), (x.2.2.2.2.1, x.2.2.2.2.2))
  invFun p := (p.1.1, p.1.2.1, p.1.2.2.1, p.1.2.2.2, p.2.1, p.2.2)
  left_inv x := rfl
  right_inv p := rfl

lemma D_eq (R : Theta k m → Matrix (Fin ℓ) (Fin ℓ) ℂ) (σ : Theta k m → Equiv.Perm (Fin N)) :
    Dmat R σ = (Dk R σ).submatrix (eHI k m N ℓ) (eHI k m N ℓ) := by
  ext x y
  simp only [Dmat, Dk, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply, Bmat, Mmat,
    vecMulVec_apply, Pi.star_apply, Xi, bellProj, eHI, Equiv.coe_fn_mk, star_mul']
  apply Finset.sum_congr rfl
  intro ξ _
  ring

lemma permMat_unitary {N : ℕ} (τ : Equiv.Perm (Fin N)) : (permMat τ)ᴴ * permMat τ = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.conjTranspose_apply, permMat]
  rw [Finset.sum_eq_single (τ i)]
  · simp only [if_true, star_one, one_mul]
    by_cases h : i = j
    · subst h; simp
    · rw [if_neg (fun e => h (τ.injective e)), if_neg h]
  · intro n _ hn
    rw [if_neg hn, star_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma Bmat_mul (hk : 2 ≤ k) (hm : 2 ≤ m) (ξ ξ' : Theta k m) :
    (Bmat ξ)ᴴ * Bmat ξ' = if ξ = ξ' then Bmat ξ else 0 := by
  unfold Bmat
  rw [conjTranspose_vecMulVec, star_star, vecMulVec_mul_vecMulVec, Xi_orth hk hm]
  split_ifs with h
  · subst h; rw [one_smul]
  · rw [zero_smul]
    ext i j; simp [vecMulVec_apply]

lemma Dk_unitary (hk : 2 ≤ k) (hm : 2 ≤ m) (R : Theta k m → Matrix (Fin ℓ) (Fin ℓ) ℂ)
    (hR : ∀ ξ, R ξ ∈ Matrix.unitaryGroup (Fin ℓ) ℂ) (σ : Theta k m → Equiv.Perm (Fin N)) :
    (Dk R σ)ᴴ * Dk R σ = 1 := by
  have hM : ∀ ξ, (Mmat R σ ξ)ᴴ * Mmat R σ ξ = 1 := by
    intro ξ
    unfold Mmat
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, permMat_unitary]
    have := (Matrix.mem_unitaryGroup_iff'.mp (hR ξ))
    rw [Matrix.star_eq_conjTranspose] at this
    rw [this, one_kronecker_one]
  unfold Dk
  rw [conjTranspose_sum, Finset.sum_mul]
  simp only [Finset.mul_sum, conjTranspose_kronecker, ← mul_kronecker_mul, Bmat_mul hk hm]
  have e : ∀ ξ : Theta k m, (∑ ξ' : Theta k m, (if ξ = ξ' then Bmat ξ else 0) ⊗ₖ
      ((Mmat R σ ξ)ᴴ * Mmat R σ ξ')) = Bmat ξ ⊗ₖ (1 : Matrix (VV N ℓ) (VV N ℓ) ℂ) := by
    intro ξ
    rw [Finset.sum_eq_single ξ]
    · rw [if_pos rfl, hM]
    · intro ξ' _ h
      rw [if_neg (Ne.symm h), zero_kronecker]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Finset.sum_congr rfl (fun ξ _ => e ξ)]
  ext ⟨u, v⟩ ⟨u', v'⟩
  rw [Matrix.sum_apply, Matrix.one_apply]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Bmat, vecMulVec_apply, Pi.star_apply]
  rw [← Finset.sum_mul, Xi_compl hk hm]
  by_cases h1 : u = u' <;> by_cases h2 : v = v' <;> simp [h1, h2]

lemma D_unitary (hk : 2 ≤ k) (hm : 2 ≤ m) (R : Theta k m → Matrix (Fin ℓ) (Fin ℓ) ℂ)
    (hR : ∀ ξ, R ξ ∈ Matrix.unitaryGroup (Fin ℓ) ℂ) (σ : Theta k m → Equiv.Perm (Fin N)) :
    (Dmat R σ)ᴴ * Dmat R σ = 1 := by
  rw [D_eq, conjTranspose_submatrix, submatrix_mul_equiv, Dk_unitary hk hm R hR σ, submatrix_one_equiv]

end DU

/-! ### An isometry onto the range of `Q` -/

section JQ

variable {k m N ℓ : ℕ}

abbrev CC (k m q N ℓ : ℕ) := Fin k × Fin k × Fin q × Fin m × Fin (N - 1) × Fin ℓ

noncomputable def JQ0 (k m q N ℓ : ℕ) (h : q ≤ m) : Matrix (HI k m N ℓ) (CC k m q N ℓ) ℂ :=
  (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (Eq' m q h ⊗ₖ
    ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ (VN N ⊗ₖ (1 : Matrix (Fin ℓ) (Fin ℓ) ℂ)))))

lemma JQ0_isom (k m q N ℓ : ℕ) (h : q ≤ m) (hN : 2 ≤ N) : (JQ0 k m q N ℓ h)ᴴ * JQ0 k m q N ℓ h = 1 := by
  unfold JQ0
  simp only [conjTranspose_kronecker, ← mul_kronecker_mul, conjTranspose_one, Matrix.one_mul,
    Eq_isom, VN_isom N hN, one_kronecker_one]

lemma JQ0_proj (k m q N ℓ : ℕ) (h : q ≤ m) (hN : 2 ≤ N) :
    JQ0 k m q N ℓ h * (JQ0 k m q N ℓ h)ᴴ = Qmat k m N ℓ q := by
  unfold JQ0
  simp only [conjTranspose_kronecker, ← mul_kronecker_mul, conjTranspose_one, Matrix.one_mul,
    VN_proj N hN]
  ext x y
  obtain ⟨x1, x2, x3, x4, x5, x6⟩ := x
  obtain ⟨y1, y2, y3, y4, y5, y6⟩ := y
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Eq_proj, Qmat]
  by_cases h1 : x1 = y1 <;> by_cases h2 : x2 = y2 <;> by_cases h3 : x3 = y3 <;>
    by_cases h4 : x4 = y4 <;> by_cases h6 : x6 = y6 <;> by_cases h5 : x3.val < q <;>
    simp [h1, h2, h3, h4, h5, h6]

end JQ

end T34Aux

theorem T34Aux.part1 (k m q ℓ : ℕ) (hk : 2 ≤ k) (hm : 2 ≤ m) (hq : 1 ≤ q) (hqm : q < m)
    (R : Theta k m → Matrix (Fin ℓ) (Fin ℓ) ℂ) (hR : IsPhaseFamily R)
    (N : ℕ) (hN : 2 ≤ N) (σ : Theta k m → Equiv.Perm (Fin N)) :
    ∃ J : Matrix (HI k m N ℓ) (Fin (k ^ 2 * q * m * (N - 1) * ℓ)) ℂ,
        Jᴴ * J = 1 ∧ J * Jᴴ = Pmat q R σ := by
  have hcard : Fintype.card (Fin (k ^ 2 * q * m * (N - 1) * ℓ)) =
      Fintype.card (T34Aux.CC k m q N ℓ) := by
    simp only [Fintype.card_fin, Fintype.card_prod]
    ring
  set ec := Fintype.equivOfCardEq hcard with hec
  set JQ := (T34Aux.JQ0 k m q N ℓ hqm.le).submatrix id ec with hJQ
  have hJQi : JQᴴ * JQ = 1 := by
    ext c c'
    rw [hJQ, conjTranspose_submatrix]
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id]
    have := congrFun (congrFun (T34Aux.JQ0_isom k m q N ℓ hqm.le hN) (ec c)) (ec c')
    rw [Matrix.mul_apply] at this
    rw [this, Matrix.one_apply, Matrix.one_apply]
    simp only [ec.injective.eq_iff]
  have hJQp : JQ * JQᴴ = Qmat k m N ℓ q := by
    rw [← T34Aux.JQ0_proj k m q N ℓ hqm.le hN, hJQ, conjTranspose_submatrix]
    ext x y
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id]
    exact Equiv.sum_comp ec (fun c => T34Aux.JQ0 k m q N ℓ hqm.le x c *
      (T34Aux.JQ0 k m q N ℓ hqm.le)ᴴ c y)
  refine ⟨Dmat R σ * JQ, ?_, ?_⟩
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Dmat R σ)ᴴ,
      T34Aux.D_unitary hk hm R hR.1 σ, Matrix.one_mul, hJQi]
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc JQ, hJQp, Pmat, Matrix.mul_assoc]


namespace T34Aux

variable {k m N ℓ : ℕ}

lemma out_entry (r : ℕ) (J : Matrix (HI k m N ℓ) (Fin r) ℂ) (a b : Fin k × Fin k) :
    stinespring (isoTensor J (conjMat J)) (maxEnt (Fin r)) a b =
      ((r : ℂ))⁻¹ * ∑ e : Env k m N ℓ × Env k m N ℓ,
        (J * Jᴴ) (a.1, e.1) (a.2, e.2) * star ((J * Jᴴ) (b.1, e.1) (b.2, e.2)) := by
  unfold stinespring ptrace2
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, maxEnt, Fintype.card_fin]
  have h1 : ∀ c' : Fin r × Fin r, (∑ c : Fin r × Fin r, isoTensor J (conjMat J) (a, e) c *
      (if c.1 = c.2 ∧ c'.1 = c'.2 then ((r : ℂ))⁻¹ else 0)) =
      if c'.1 = c'.2 then ((r : ℂ))⁻¹ * ∑ i : Fin r, J (a.1, e.1) i * star (J (a.2, e.2) i) else 0 := by
    intro c'
    split_ifs with hc
    · rw [Finset.mul_sum, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_eq_single i]
      · simp [hc, isoTensor, conjMat, mul_comm]
      · intro j _ hj
        simp [Ne.symm hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    · apply Finset.sum_eq_zero
      intro c _
      simp [hc]
  simp only [h1]
  rw [Fintype.sum_prod_type]
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_congr rfl (fun i _ => Finset.sum_ite_eq (Finset.univ) i _)]
  simp only [Finset.mem_univ, if_true]
  rw [← Finset.mul_sum, star_sum, mul_assoc]
  congr 2

lemma piK_single_mul (i j : Fin k) (P : Matrix (HI k m N ℓ) (HI k m N ℓ) ℂ) (x y : HI k m N ℓ) :
    (piK N ℓ m (Matrix.single i j (1 : ℂ)) * P) x y = if x.1 = i then P (j, x.2) y else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [piK]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single x.2]
    · simp only [if_true, Matrix.single_apply]
      by_cases h : x.1 = i
      · simp [h]
      · simp [h, Ne.symm h]
    · intro e _ he
      rw [if_neg (Ne.symm he), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro z _ hz
    apply Finset.sum_eq_zero
    intro e _
    split_ifs <;> simp [Matrix.single_apply, Ne.symm hz]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma trace_mul' {n : Type} [Fintype n] (X Y : Matrix n n ℂ) :
    (X * Y).trace = ∑ x, ∑ y, X x y * Y y x := by
  simp [Matrix.trace, Matrix.mul_apply]

lemma trace_formula (P : Matrix (HI k m N ℓ) (HI k m N ℓ) ℂ) (a1 a2 b1 b2 : Fin k) :
    (piK N ℓ m (Matrix.single b1 a1 (1 : ℂ)) * P * piK N ℓ m (Matrix.single a2 b2 (1 : ℂ)) * P).trace =
      ∑ e : Env k m N ℓ × Env k m N ℓ, P (a1, e.1) (a2, e.2) * P (b2, e.2) (b1, e.1) := by
  rw [mul_assoc (piK N ℓ m (Matrix.single b1 a1 (1 : ℂ)) * P), trace_mul']
  simp only [piK_single_mul]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single b1]
  · simp only [if_true]
    apply Finset.sum_congr rfl
    intro e _
    rw [Fintype.sum_prod_type, Finset.sum_eq_single a2]
    · simp only [if_true]
    · intro z _ hz
      apply Finset.sum_eq_zero
      intro f _
      rw [if_neg hz, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro z _ hz
    apply Finset.sum_eq_zero
    intro e _
    apply Finset.sum_eq_zero
    intro y _
    rw [if_neg hz, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma alg (k m q ℓ Nm A B C X Y : ℂ) (hk : k ≠ 0) (hm : m ≠ 0) (hq : q ≠ 0) (hℓ : ℓ ≠ 0)
    (hN : Nm ≠ 0) (hA : A = X / k) (hBC : B * C = Y / k ^ 2) :
    (k ^ 2 * q * m * Nm * ℓ)⁻¹ * (((q / m) ^ 2 * A + q / m * (1 - q / m) * B * C) *
      (k ^ 2 * m ^ 2 * ℓ * Nm)) = q / m * (X / k) + (1 - q / m) / k ^ 2 * Y := by
  rw [hA, show q / m * (1 - q / m) * B * C = q / m * (1 - q / m) * (B * C) by ring, hBC]
  field_simp

lemma ntr_single (i j : Fin k) : ntr (Matrix.single i j (1 : ℂ)) = (if i = j then 1 else 0) / k := by
  rw [ntr]
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.single_apply]
  by_cases h : i = j
  · subst h; simp
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro x _
    rw [if_neg]
    rintro ⟨h1, h2⟩
    exact h (h1.trans h2.symm)

end T34Aux

theorem T34Aux.part2 (k m q ℓ : ℕ) (hk : 2 ≤ k) (hm : 2 ≤ m) (hq : 1 ≤ q) (hqm : q < m)
    (R : Theta k m → Matrix (Fin ℓ) (Fin ℓ) ℂ) (hR : IsPhaseFamily R)
    (N : ℕ) (hN : 2 ≤ N) (σ : Theta k m → Equiv.Perm (Fin N))
    (J : Matrix (HI k m N ℓ) (Fin (k ^ 2 * q * m * (N - 1) * ℓ)) ℂ)
    (hJP : J * Jᴴ = Pmat q R σ) :
    stinespring (isoTensor J (conjMat J)) (maxEnt (Fin (k ^ 2 * q * m * (N - 1) * ℓ))) =
      rhoKT k ((q : ℝ) / m) := by
  set P := Pmat q R σ with hP
  have hPsa : ∀ u v, star (P u v) = P v u := by
    intro u v
    rw [← hJP]
    have : (J * Jᴴ)ᴴ = J * Jᴴ := by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [← Matrix.conjTranspose_apply, this]
  ext ⟨a1, a2⟩ ⟨b1, b2⟩
  rw [T34Aux.out_entry, hJP]
  simp only [hPsa]
  have h33 := (SuperaddPerm.lemma_3_3 k m q ℓ hk hm hq hqm R hR N hN σ
    (Matrix.single b1 a1 (1 : ℂ)) (Matrix.single a2 b2 (1 : ℂ))).1
  rw [phiN, T34Aux.trace_formula] at h33
  have hN1 : ((N - 1 : ℕ) : ℂ) = (N : ℂ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  have hNc : (N : ℂ) - 1 ≠ 0 := by
    rw [← hN1]; exact_mod_cast (by omega : N - 1 ≠ 0)
  have hkc : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hqc : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hℓ : 0 < ℓ := by
    rcases Nat.eq_zero_or_pos ℓ with h | h
    · exfalso
      have k0 : 0 < k := by omega
      have m0 : 0 < m := by omega
      have h0 := hR.2 (⟨0, k0⟩, ⟨0, k0⟩) (⟨0, k0⟩, ⟨0, k0⟩) (⟨0, m0⟩, ⟨0, m0⟩) (⟨0, m0⟩, ⟨0, m0⟩)
      rw [if_pos (Or.inl rfl), ntr] at h0
      subst h
      simp at h0
    · exact h
  have hlc : (ℓ : ℂ) ≠ 0 := by exact_mod_cast hℓ.ne'
  have hS := h33
  rw [div_eq_iff (by push_cast; exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hkc)
    (pow_ne_zero 2 hmc)) hlc) hNc)] at hS
  rw [hS]
  have hprod : Matrix.single b1 a1 (1 : ℂ) * Matrix.single a2 b2 (1 : ℂ) =
      if a1 = a2 then Matrix.single b1 b2 (1 : ℂ) else 0 := by
    split_ifs with h
    · subst h; rw [Matrix.single_mul_single_same, one_mul]
    · ext x y
      simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.zero_apply]
      apply Finset.sum_eq_zero
      intro z _
      by_cases hz1 : a1 = z
      · by_cases hz2 : a2 = z
        · exact absurd (hz1.trans hz2.symm) h
        · simp [hz2]
      · simp [hz1]
  rw [hprod]
  have hA : ntr (if a1 = a2 then Matrix.single b1 b2 (1 : ℂ) else 0) =
      (if a1 = a2 ∧ b1 = b2 then 1 else 0) / k := by
    by_cases h1 : a1 = a2
    · rw [if_pos h1, T34Aux.ntr_single]
      by_cases h2 : b1 = b2 <;> simp [h1, h2]
    · rw [if_neg h1, if_neg (fun h => h1 h.1)]
      simp [ntr]
  have hBC : ntr (Matrix.single b1 a1 (1 : ℂ)) * ntr (Matrix.single a2 b2 (1 : ℂ)) =
      (if a1 = b1 ∧ a2 = b2 then 1 else 0) / (k : ℂ) ^ 2 := by
    rw [T34Aux.ntr_single, T34Aux.ntr_single]
    by_cases h1 : a1 = b1 <;> by_cases h2 : a2 = b2 <;> simp [h1, h2, eq_comm] <;> field_simp
  have hRHS : rhoKT k ((q : ℝ) / m) (a1, a2) (b1, b2) =
      (q / m : ℂ) * ((if a1 = a2 ∧ b1 = b2 then 1 else 0) / k) +
        ((1 - q / m) / (k : ℂ) ^ 2) * (if a1 = b1 ∧ a2 = b2 then 1 else 0) := by
    simp only [rhoKT, maxEnt, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Fintype.card_fin,
      smul_eq_mul, Prod.mk.injEq]
    push_cast
    congr 1
    split_ifs <;> simp
  rw [hRHS]
  push_cast
  rw [hN1]
  exact T34Aux.alg (k : ℂ) m q ℓ ((N : ℂ) - 1) _ _ _ _ _ hkc hmc hqc hlc hNc hA hBC


/-- Theorem 3.4 (Exact Bell-state phenomenon), arXiv:2608.25961v2, p. 20. Let `k, m ≥ 2`,
`1 ≤ q < m`, `t = q/m`, and let `(R_ξ) ⊆ U(ℓ)` satisfy the rectangle trace identity (the clock
family (88) is one such family). For every `N ≥ 2` and every permutation tuple `σ_N`, the
projection `P^σ_N` has an isometry `J_N : ℂ^{r_N} → ℂ^k ⊗ E_N` with `J_N J_N* = P^σ_N`,
`r_N = k²qm(N − 1)ℓ`, and for every such `J_N` the channel `Φ^σ_N(X) = Tr_{E_N}(J_N X J_N*)` and its
conjugate `Φ̄^σ_N` (isometry `J̄_N`) satisfy
`(Φ^σ_N ⊗ Φ̄^σ_N)(ψ⁺_{r_N}) = t ψ⁺_k + (1 − t) I_{k²}/k²` (126). -/
theorem solution (k m q ℓ : ℕ) (hk : 2 ≤ k) (hm : 2 ≤ m) (hq : 1 ≤ q) (hqm : q < m)
    (R : Theta k m → Matrix (Fin ℓ) (Fin ℓ) ℂ) (hR : IsPhaseFamily R)
    (N : ℕ) (hN : 2 ≤ N) (σ : Theta k m → Equiv.Perm (Fin N)) :
    (∃ J : Matrix (HI k m N ℓ) (Fin (k ^ 2 * q * m * (N - 1) * ℓ)) ℂ,
        Jᴴ * J = 1 ∧ J * Jᴴ = Pmat q R σ) ∧
    ∀ J : Matrix (HI k m N ℓ) (Fin (k ^ 2 * q * m * (N - 1) * ℓ)) ℂ,
      Jᴴ * J = 1 → J * Jᴴ = Pmat q R σ →
        stinespring (isoTensor J (conjMat J)) (maxEnt (Fin (k ^ 2 * q * m * (N - 1) * ℓ))) =
          rhoKT k ((q : ℝ) / m) := by
  exact ⟨T34Aux.part1 k m q ℓ hk hm hq hqm R hR N hN σ,
    fun J _ hJP => T34Aux.part2 k m q ℓ hk hm hq hqm R hR N hN σ J hJP⟩
