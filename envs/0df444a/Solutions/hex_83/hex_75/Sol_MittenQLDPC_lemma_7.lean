-- Prove2me | solution 1 for MittenQLDPC.lemma_7
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T07:12:31.625368+00:00
-- url     : https://prove2.me/submissions/2aad2860-c608-480f-98b2-e2a554317aae

import Mathlib
import Definitions.hex_a4.hex_fa.Def_MittenQLDPC_LiftedProduct

set_option autoImplicit false

open Matrix Kronecker

noncomputable section

open MittenQLDPC
open ZSZLPCodes

namespace P2M_837548ea

set_option linter.unusedSectionVars false

variable {G : Type*} [Group G]

/-- Coefficients of the involution: `(a*)_g = a_{g⁻¹}`. -/
lemma coeff_star (a : GA G) (g : G) : (MittenQLDPC.star a).coeff g = a.coeff g⁻¹ := by
  simp only [MittenQLDPC.star, antipode, MonoidAlgebra.coeff_mapDomain]
  conv_lhs => rw [← inv_inv g]
  exact Finsupp.mapDomain_apply inv_injective _ _

lemma star_zero' : MittenQLDPC.star (0 : GA G) = 0 := by
  ext g
  rw [coeff_star]
  rfl

lemma star_star' (a : GA G) : MittenQLDPC.star (MittenQLDPC.star a) = a := by
  ext g
  rw [coeff_star, coeff_star, inv_inv]

lemma conjT_conjT {m n : Type*} (M : Matrix m n (GA G)) : conjT (conjT M) = M := by
  funext i j
  exact star_star' (M i j)

/-- `(A ⊗ I)* = A* ⊗ I`. -/
lemma conjT_kron_one {a b n : Type*} [DecidableEq n] (A : Matrix a b (GA G)) :
    conjT (A ⊗ₖ (1 : Matrix n n (GA G))) = conjT A ⊗ₖ (1 : Matrix n n (GA G)) := by
  funext ⟨k, l⟩ ⟨i, j⟩
  simp only [conjT, kronecker_apply, one_apply]
  by_cases h : j = l
  · subst h; simp
  · simp [h, Ne.symm h, star_zero']

/-- `(I ⊗ N)* = I ⊗ N*`. -/
lemma conjT_one_kron {a b n : Type*} [DecidableEq n] (N : Matrix a b (GA G)) :
    conjT ((1 : Matrix n n (GA G)) ⊗ₖ N) = (1 : Matrix n n (GA G)) ⊗ₖ conjT N := by
  funext ⟨k, l⟩ ⟨i, j⟩
  simp only [conjT, kronecker_apply, one_apply]
  by_cases h : i = k
  · subst h; simp
  · simp [h, Ne.symm h, star_zero']

/-- The binary expansion is injective. -/
lemma bvec_injective {κ : Type*} : Function.Injective (bvec : (κ → GA G) → κ × G → ZMod 2) := by
  intro u u' h
  funext i
  ext g
  exact congrFun h (i, g)

lemma bvec_vecM_add {m n : Type*} (X Y : Matrix m n (GA G)) :
    bvec (vecM (X + Y)) = bvec (vecM X) + bvec (vecM Y) := by
  funext p
  simp [bvec, vecM]

lemma bvec_vecM_eq_zero {m n : Type*} (X : Matrix m n (GA G)) :
    bvec (vecM X) = 0 ↔ X = 0 := by
  constructor
  · intro h
    funext i j
    ext g
    exact congrFun h ((i, j), g)
  · rintro rfl
    funext p
    simp [bvec, vecM]

/-- `y L(M) = L(M*) y`, i.e. `L(M)ᵀ = L(M*)`. -/
lemma vecMul_matL {ι κ : Type*} [Fintype ι] [Fintype G] (M : Matrix ι κ (GA G))
    (y : ι × G → ZMod 2) : y ᵥ* matL M = matL (conjT M) *ᵥ y := by
  funext q
  simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, matL, conjT, coeff_star]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [mul_comm]
  simp [_root_.mul_inv_rev]

/-- `y R(M) = R(M*) y`, i.e. `R(M)ᵀ = R(M*)`. -/
lemma vecMul_matR {ι κ : Type*} [Fintype ι] [Fintype G] (M : Matrix ι κ (GA G))
    (y : ι × G → ZMod 2) : y ᵥ* matR M = matR (conjT M) *ᵥ y := by
  funext q
  simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, matR, conjT, coeff_star]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [mul_comm]
  simp [_root_.mul_inv_rev]

/-- `(M ⊗ I) vec V = vec (M V)`. -/
lemma kron_one_mulVec_vecM {a b n : Type*} [Fintype b] [Fintype n] [DecidableEq n]
    (M : Matrix a b (GA G)) (V : Matrix b n (GA G)) :
    (M ⊗ₖ (1 : Matrix n n (GA G))) *ᵥ vecM V = vecM (M * V) := by
  funext ⟨i, j⟩
  simp [Matrix.mulVec, dotProduct, vecM, Matrix.mul_apply, one_apply, Fintype.sum_prod_type]

/-- `vec W (I ⊗ N)* = vec (W N*)`. -/
lemma vecM_vecMul_conjT_one_kron {a b n : Type*} [Fintype b] [Fintype n] [DecidableEq n]
    (N : Matrix a b (GA G)) (W : Matrix n b (GA G)) :
    vecM W ᵥ* conjT ((1 : Matrix n n (GA G)) ⊗ₖ N) = vecM (W * conjT N) := by
  funext ⟨i, j⟩
  simp [Matrix.vecMul, dotProduct, vecM, Matrix.mul_apply, conjT, one_apply,
    Fintype.sum_prod_type, apply_ite, star_zero']

variable [Fintype G]

/-- The binary expansion is surjective. -/
lemma bvec_surjective {κ : Type*} :
    Function.Surjective (bvec : (κ → GA G) → κ × G → ZMod 2) := by
  intro f
  refine ⟨fun i => ofBin (fun g => f (i, g)), ?_⟩
  funext p
  simp [bvec, ofBin]

lemma bvec_vecM_surjective {m n : Type*} (y : (m × n) × G → ZMod 2) :
    ∃ S : Matrix m n (GA G), bvec (vecM S) = y := by
  obtain ⟨u, hu⟩ := bvec_surjective y
  exact ⟨fun i j => u (i, j), hu⟩

/-- Coefficient of a product as a convolution sum (summing over the right factor). -/
lemma coeff_mul_eq_sum (x y : GA G) (g : G) :
    (x * y).coeff g = ∑ h, x.coeff (g * h⁻¹) * y.coeff h := by
  rw [MonoidAlgebra.coeff_mul_apply_right, Finsupp.sum_fintype]
  intro h
  simp

/-- Coefficient of a product as a convolution sum (summing over the left factor). -/
lemma coeff_mul_eq_sum' (x y : GA G) (g : G) :
    (x * y).coeff g = ∑ h, x.coeff h * y.coeff (h⁻¹ * g) := by
  rw [MonoidAlgebra.coeff_mul_apply_left, Finsupp.sum_fintype]
  intro h
  simp

/-- `L(M) b(u) = b(M u)`. -/
lemma matL_mulVec_bvec {ι κ : Type*} [Fintype κ] (M : Matrix ι κ (GA G)) (u : κ → GA G) :
    matL M *ᵥ bvec u = bvec (M *ᵥ u) := by
  funext p
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, matL, bvec]
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [coeff_mul_eq_sum]

/-- `R(M) b(v) = b(v M*)`. -/
lemma matR_mulVec_bvec {ι κ : Type*} [Fintype κ] (M : Matrix ι κ (GA G)) (v : κ → GA G) :
    matR M *ᵥ bvec v = bvec (v ᵥ* conjT M) := by
  funext p
  simp only [Matrix.mulVec, Matrix.vecMul, dotProduct, Fintype.sum_prod_type, matR, bvec, conjT]
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [coeff_mul_eq_sum']
  refine Finset.sum_congr rfl (fun h _ => ?_)
  rw [coeff_star, mul_comm]
  simp [_root_.mul_inv_rev]

/-- Proposition 2 (A29), left: `L(M ⊗ I) b(vec V) = b(vec (M V))`. -/
lemma matL_kron_one_bvec {a b n : Type*} [Fintype b] [Fintype n] [DecidableEq n]
    (M : Matrix a b (GA G)) (V : Matrix b n (GA G)) :
    matL (M ⊗ₖ (1 : Matrix n n (GA G))) *ᵥ bvec (vecM V) = bvec (vecM (M * V)) := by
  rw [matL_mulVec_bvec, kron_one_mulVec_vecM]

/-- Proposition 2 (A29), right: `R(I ⊗ N) b(vec W) = b(vec (W N*))`. -/
lemma matR_one_kron_bvec {a b n : Type*} [Fintype b] [Fintype n] [DecidableEq n]
    (N : Matrix a b (GA G)) (W : Matrix n b (GA G)) :
    matR ((1 : Matrix n n (GA G)) ⊗ₖ N) *ᵥ bvec (vecM W) = bvec (vecM (W * conjT N)) := by
  rw [matR_mulVec_bvec, vecM_vecMul_conjT_one_kron]

/-- Membership in the row space: `x ∈ rs H ↔ x = y H` for some `y`. -/
lemma mem_rowSpace_iff {ι κ : Type*} [Fintype ι] [Fintype κ] (H : Matrix ι κ (ZMod 2))
    (x : κ → ZMod 2) : x ∈ rowSpace H ↔ ∃ y, y ᵥ* H = x := by
  have h : rowSpace H = LinearMap.range H.vecMulLinear := (range_vecMulLinear H).symm
  rw [h, LinearMap.mem_range]
  rfl

variable {m₁ n₁ m₂ n₂ : Type*} [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂]
  [DecidableEq m₁] [DecidableEq n₁] [DecidableEq m₂] [DecidableEq n₂]

lemma lpHX_mulVec_qvec (A : Matrix m₁ n₁ (GA G)) (B : Matrix m₂ n₂ (GA G))
    (V : Matrix n₁ n₂ (GA G)) (U : Matrix m₁ m₂ (GA G)) :
    lpHX A B *ᵥ qvec V U = bvec (vecM (A * V + U * B)) := by
  unfold lpHX qvec
  rw [fromCols_mulVec_sumElim, matL_kron_one_bvec, matR_one_kron_bvec, conjT_conjT,
    bvec_vecM_add]

lemma lpHZ_mulVec_qvec (A : Matrix m₁ n₁ (GA G)) (B : Matrix m₂ n₂ (GA G))
    (V : Matrix n₁ n₂ (GA G)) (U : Matrix m₁ m₂ (GA G)) :
    lpHZ A B *ᵥ qvec V U = bvec (vecM (V * conjT B + conjT A * U)) := by
  unfold lpHZ qvec
  rw [fromCols_mulVec_sumElim, matR_one_kron_bvec, matL_kron_one_bvec, bvec_vecM_add]

lemma bvec_vecMul_lpHX (A : Matrix m₁ n₁ (GA G)) (B : Matrix m₂ n₂ (GA G))
    (S : Matrix m₁ n₂ (GA G)) :
    bvec (vecM S) ᵥ* lpHX A B = qvec (conjT A * S) (S * conjT B) := by
  unfold lpHX qvec
  rw [vecMul_fromCols, vecMul_matL, vecMul_matR, conjT_kron_one, conjT_one_kron, conjT_conjT,
    matL_kron_one_bvec, matR_one_kron_bvec]

lemma bvec_vecMul_lpHZ (A : Matrix m₁ n₁ (GA G)) (B : Matrix m₂ n₂ (GA G))
    (T : Matrix n₁ m₂ (GA G)) :
    bvec (vecM T) ᵥ* lpHZ A B = qvec (T * B) (A * T) := by
  unfold lpHZ qvec
  rw [vecMul_fromCols, vecMul_matR, vecMul_matL, conjT_one_kron, conjT_kron_one, conjT_conjT,
    matR_one_kron_bvec, matL_kron_one_bvec, conjT_conjT]

lemma qvec_bijective :
    Function.Bijective (fun p : Matrix n₁ n₂ (GA G) × Matrix m₁ m₂ (GA G) =>
      (qvec p.1 p.2 : LPQubit m₁ n₁ m₂ n₂ G → ZMod 2)) := by
  constructor
  · rintro ⟨V, U⟩ ⟨V', U'⟩ h
    simp only at h
    have hV : V = V' := by
      funext i j
      ext g
      exact congrFun h (Sum.inl ((i, j), g))
    have hU : U = U' := by
      funext i j
      ext g
      exact congrFun h (Sum.inr ((i, j), g))
    rw [hV, hU]
  · intro x
    obtain ⟨V, hV⟩ := bvec_vecM_surjective (fun p => x (Sum.inl p))
    obtain ⟨U, hU⟩ := bvec_vecM_surjective (fun p => x (Sum.inr p))
    refine ⟨(V, U), ?_⟩
    funext q
    rcases q with q | q
    · exact congrFun hV q
    · exact congrFun hU q

lemma qvec_add (V V' : Matrix n₁ n₂ (GA G)) (U U' : Matrix m₁ m₂ (GA G)) :
    (qvec (V + V') (U + U') : LPQubit m₁ n₁ m₂ n₂ G → ZMod 2) = qvec V U + qvec V' U' := by
  funext q
  rcases q with q | q
  · simp [qvec, bvec, vecM]
  · simp [qvec, bvec, vecM]

end P2M_837548ea

theorem solution {G : Type*} [Group G] [Fintype G] [DecidableEq G] {r₁ c₁ r₂ c₂ : ℕ}
    (A : Matrix (Fin r₁) (Fin c₁) (GA G)) (B : Matrix (Fin r₂) (Fin c₂) (GA G)) :
    Function.Bijective (fun p : Matrix (Fin c₁) (Fin c₂) (GA G) × Matrix (Fin r₁) (Fin r₂) (GA G) =>
      qvec p.1 p.2) ∧
    (∀ (V V' : Matrix (Fin c₁) (Fin c₂) (GA G)) (U U' : Matrix (Fin r₁) (Fin r₂) (GA G)),
      qvec (V + V') (U + U') = qvec V U + qvec V' U') ∧
    (∀ (V : Matrix (Fin c₁) (Fin c₂) (GA G)) (U : Matrix (Fin r₁) (Fin r₂) (GA G)),
      lpHX A B *ᵥ qvec V U = 0 ↔ A * V + U * B = 0) ∧
    (∀ (V : Matrix (Fin c₁) (Fin c₂) (GA G)) (U : Matrix (Fin r₁) (Fin r₂) (GA G)),
      lpHZ A B *ᵥ qvec V U = 0 ↔ V * conjT B + conjT A * U = 0) ∧
    (∀ x, x ∈ rowSpace (lpHX A B) ↔
      ∃ S : Matrix (Fin r₁) (Fin c₂) (GA G), x = qvec (conjT A * S) (S * conjT B)) ∧
    (∀ x, x ∈ rowSpace (lpHZ A B) ↔
      ∃ T : Matrix (Fin c₁) (Fin r₂) (GA G), x = qvec (T * B) (A * T)) := by
  refine ⟨P2M_837548ea.qvec_bijective, fun V V' U U' => P2M_837548ea.qvec_add V V' U U',
    fun V U => ?_, fun V U => ?_, fun x => ?_, fun x => ?_⟩
  · rw [P2M_837548ea.lpHX_mulVec_qvec, P2M_837548ea.bvec_vecM_eq_zero]
  · rw [P2M_837548ea.lpHZ_mulVec_qvec, P2M_837548ea.bvec_vecM_eq_zero]
  · rw [P2M_837548ea.mem_rowSpace_iff]
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨S, rfl⟩ := P2M_837548ea.bvec_vecM_surjective (n := Fin c₂) (m := Fin r₁) y
      exact ⟨S, P2M_837548ea.bvec_vecMul_lpHX A B S⟩
    · rintro ⟨S, rfl⟩
      exact ⟨bvec (vecM S), P2M_837548ea.bvec_vecMul_lpHX A B S⟩
  · rw [P2M_837548ea.mem_rowSpace_iff]
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨T, rfl⟩ := P2M_837548ea.bvec_vecM_surjective (n := Fin r₂) (m := Fin c₁) y
      exact ⟨T, P2M_837548ea.bvec_vecMul_lpHZ A B T⟩
    · rintro ⟨T, rfl⟩
      exact ⟨bvec (vecM T), P2M_837548ea.bvec_vecMul_lpHZ A B T⟩

