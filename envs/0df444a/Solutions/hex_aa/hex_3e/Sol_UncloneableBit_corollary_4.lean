-- Prove2me | solution 1 for UncloneableBit.corollary_4
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T11:07:11.352557+00:00
-- url     : https://prove2.me/submissions/8141c3df-74dd-4fbf-975d-afd8c57a3bd3
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_3c.hex_b6.Def_UncloneableBit_Cloning
import Theorems.hex_2e.hex_75.Thm_UncloneableBit_theorem_3

open UncloneableBit Matrix
open scoped Matrix ComplexOrder Kronecker

namespace W63C4

noncomputable section


/-! ### Kraus operators of a channel -/

section Kraus

variable {A R B : Type} [Fintype A] [DecidableEq A] [Fintype R] [Fintype B] [DecidableEq B]

theorem of_kraus_apply (K : R → Matrix B A ℂ) (X : Matrix A A ℂ) :
    MatrixMap.of_kraus K K X = ∑ r, K r * X * (K r)ᴴ := by
  unfold MatrixMap.of_kraus
  rw [LinearMap.sum_apply]
  rfl

theorem kraus_tp (K : R → Matrix B A ℂ) (h : (MatrixMap.of_kraus K K).IsTracePreserving) :
    ∑ r, (K r)ᴴ * K r = 1 := by
  ext i j
  have h1 := h (Matrix.single j i (1 : ℂ))
  rw [of_kraus_apply, Matrix.trace_sum] at h1
  have h2 : ∀ r, (K r * Matrix.single j i (1 : ℂ) * (K r)ᴴ).trace = ((K r)ᴴ * K r) i j := by
    intro r
    rw [Matrix.trace_mul_cycle, Matrix.trace_mul_single]
    simp
  simp only [h2] at h1
  rw [Matrix.sum_apply, h1]
  by_cases hij : i = j
  · subst hij
    rw [Matrix.trace_single_eq_same, Matrix.one_apply_eq]
  · rw [Matrix.trace_single_eq_of_ne _ _ _ (Ne.symm hij), Matrix.one_apply_ne hij]

end Kraus

/-! ### Naimark dilation of a two-outcome measurement -/

section Naimark

variable {B : Type} [Fintype B] [DecidableEq B]

theorem spec {P : Matrix B B ℂ} (hP : P.IsHermitian) :
    P = (hP.eigenvectorUnitary : Matrix B B ℂ) * diagonal (RCLike.ofReal ∘ hP.eigenvalues) *
      star (hP.eigenvectorUnitary : Matrix B B ℂ) := by
  conv_lhs => rw [hP.spectral_theorem]
  rfl

theorem eV_star_mul (P : Matrix B B ℂ) (hP : P.IsHermitian) :
    star (hP.eigenvectorUnitary : Matrix B B ℂ) * (hP.eigenvectorUnitary : Matrix B B ℂ) = 1 :=
  Unitary.coe_star_mul_self _

theorem eV_mul_star (P : Matrix B B ℂ) (hP : P.IsHermitian) :
    (hP.eigenvectorUnitary : Matrix B B ℂ) * star (hP.eigenvectorUnitary : Matrix B B ℂ) = 1 :=
  Unitary.coe_mul_star_self _

theorem eig_le_one {P : Matrix B B ℂ} (hP : P.PosSemidef) (hP1 : (1 - P).PosSemidef) (j : B) :
    hP.1.eigenvalues j ≤ 1 := by
  set V := (hP.1.eigenvectorUnitary : Matrix B B ℂ) with hV
  have h2 := hP1.conjTranspose_mul_mul_same V
  have h3 : Vᴴ * (1 - P) * V = 1 - diagonal (RCLike.ofReal ∘ hP.1.eigenvalues) := by
    have hs := spec hP.1
    rw [← hV] at hs
    have hVV : Vᴴ * V = 1 := eV_star_mul P hP.1
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hVV]
    conv_lhs => rw [hs]
    rw [← Matrix.star_eq_conjTranspose]
    have : star V * (V * diagonal (RCLike.ofReal ∘ hP.1.eigenvalues) * star V) * V =
        (star V * V) * diagonal (RCLike.ofReal ∘ hP.1.eigenvalues) * (star V * V) := by
      simp only [Matrix.mul_assoc]
    rw [this, ← Matrix.star_eq_conjTranspose] at *
    rw [show star V * V = 1 from eV_star_mul P hP.1, Matrix.one_mul, Matrix.mul_one]
  have h4 := h2.diag_nonneg (i := j)
  rw [h3] at h4
  simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.diagonal_apply_eq,
    Function.comp_apply] at h4
  have h5 : (0 : ℂ) ≤ ((1 - hP.1.eigenvalues j : ℝ) : ℂ) := by
    push_cast
    simpa using h4
  have := Complex.zero_le_real.mp h5
  linarith

/-- The off-diagonal block `√(P(1-P))` of the Naimark projector. -/
def nS {P : Matrix B B ℂ} (hP : P.PosSemidef) : Matrix B B ℂ :=
  (hP.1.eigenvectorUnitary : Matrix B B ℂ) *
    diagonal (fun j => ((Real.sqrt (hP.1.eigenvalues j * (1 - hP.1.eigenvalues j)) : ℝ) : ℂ)) *
      star (hP.1.eigenvectorUnitary : Matrix B B ℂ)

/-- The Naimark projector `[[P, √(P(1-P))], [√(P(1-P)), 1 - P]]`. -/
def nQ {P : Matrix B B ℂ} (hP : P.PosSemidef) : Matrix (B ⊕ B) (B ⊕ B) ℂ :=
  fromBlocks P (nS hP) (nS hP) (1 - P)

theorem nQ_toBlocks₁₁ {P : Matrix B B ℂ} (hP : P.PosSemidef) : (nQ hP).toBlocks₁₁ = P := by
  simp [nQ]

theorem nQ_proj {P : Matrix B B ℂ} (hP : P.PosSemidef) (hP1 : (1 - P).PosSemidef) :
    nQ hP * nQ hP = nQ hP ∧ (nQ hP).IsHermitian := by
  set V := (hP.1.eigenvectorUnitary : Matrix B B ℂ) with hV
  set d : B → ℂ := fun j => ((hP.1.eigenvalues j : ℝ) : ℂ) with hd
  set e : B → ℂ := fun j => ((Real.sqrt (hP.1.eigenvalues j * (1 - hP.1.eigenvalues j)) : ℝ) : ℂ)
    with he
  have hee : ∀ j, e j * e j = d j * (1 - d j) := by
    intro j
    simp only [he, hd]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt]
    · push_cast; ring
    · exact mul_nonneg (hP.eigenvalues_nonneg j) (by linarith [eig_le_one hP hP1 j])
  have hs : P = V * diagonal d * star V := spec hP.1
  have hS : nS hP = V * diagonal e * star V := rfl
  have hVV : star V * V = 1 := eV_star_mul P hP.1
  have hVV' : V * star V = 1 := eV_mul_star P hP.1
  have h1P : 1 - P = V * diagonal (fun j => 1 - d j) * star V := by
    rw [hs, ← diagonal_one, ← diagonal_sub]
    rw [Matrix.mul_sub, Matrix.sub_mul, diagonal_one, Matrix.mul_one, hVV']
  -- conjugate a block-diagonal-in-`V` matrix
  set W : Matrix (B ⊕ B) (B ⊕ B) ℂ := fromBlocks V 0 0 V with hW
  have hWs : star W = fromBlocks (star V) 0 0 (star V) := by
    rw [hW, Matrix.star_eq_conjTranspose, fromBlocks_conjTranspose]
    simp [Matrix.star_eq_conjTranspose]
  have hWW : star W * W = 1 := by
    rw [hWs, hW, fromBlocks_multiply]
    simp [hVV, fromBlocks_one]
  set F : Matrix (B ⊕ B) (B ⊕ B) ℂ :=
    fromBlocks (diagonal d) (diagonal e) (diagonal e) (diagonal (fun j => 1 - d j)) with hF
  have hQ : nQ hP = W * F * star W := by
    rw [nQ, hWs, hW, hF, fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    rw [← hs, ← hS, ← h1P]
  have hFF : F * F = F := by
    rw [hF, fromBlocks_multiply]
    simp only [diagonal_mul_diagonal, diagonal_add]
    congr 1
    · congr 1; funext j; rw [hee]; ring
    · congr 1; funext j; ring
    · congr 1; funext j; ring
    · congr 1; funext j; rw [hee]; ring
  have hFh : F.IsHermitian := by
    rw [hF]
    apply IsHermitian.fromBlocks
    · simp [IsHermitian, diagonal_conjTranspose, hd]
    · simp [diagonal_conjTranspose, he]
    · simp [IsHermitian, diagonal_conjTranspose, hd]
  constructor
  · rw [hQ]
    calc W * F * star W * (W * F * star W) = W * F * (star W * W) * F * star W := by
          simp only [Matrix.mul_assoc]
      _ = W * (F * F) * star W := by rw [hWW, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = W * F * star W := by rw [hFF]
  · rw [hQ]
    unfold IsHermitian
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hFh.eq, ← Matrix.star_eq_conjTranspose,
      star_star, Matrix.mul_assoc, Matrix.star_eq_conjTranspose]

end Naimark

/-! ### Block embeddings -/

section Blocks

/-- The embedding `ℂ^B → ℂ^{B ⊕ B}` onto the first summand. -/
def E (B : Type) [DecidableEq B] : Matrix (B ⊕ B) B ℂ :=
  Matrix.of fun s j => Sum.elim (fun i => if i = j then (1 : ℂ) else 0) (fun _ => 0) s

variable {B : Type} [Fintype B] [DecidableEq B]

theorem E_conj_E : (E B)ᴴ * E B = 1 := by
  ext i j
  simp [E, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, Matrix.of_apply, eq_comm]

theorem E_compress (M : Matrix (B ⊕ B) (B ⊕ B) ℂ) : (E B)ᴴ * M * E B = M.toBlocks₁₁ := by
  ext i j
  simp [E, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.toBlocks₁₁, Matrix.of_apply]

theorem blk_E (X : Matrix B B ℂ) : fromBlocks X 0 0 X * E B = E B * X := by
  ext s j
  rcases s with i | i <;> simp [E, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.of_apply]

theorem E_blk (X : Matrix B B ℂ) : (E B)ᴴ * fromBlocks X 0 0 X = X * (E B)ᴴ := by
  have h := congrArg Matrix.conjTranspose (blk_E Xᴴ)
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, fromBlocks_conjTranspose] at h
  simpa using h

omit [Fintype B] [DecidableEq B] in
theorem blk_conj (X : Matrix B B ℂ) : (fromBlocks X 0 0 X)ᴴ = fromBlocks Xᴴ 0 0 Xᴴ := by
  rw [fromBlocks_conjTranspose]
  simp

/-- Compression of a dilated, conjugated operator. -/
theorem compress {R S : Type} [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]
    (F : Matrix R S ℂ) (hF : Fᴴ * F = 1) (X : Matrix B B ℂ) (M : Matrix (B ⊕ B) (B ⊕ B) ℂ) :
    (E B ⊗ₖ F)ᴴ *
        ((fromBlocks X 0 0 X ⊗ₖ (1 : Matrix R R ℂ)) * (M ⊗ₖ (1 : Matrix R R ℂ)) *
          star (fromBlocks X 0 0 X ⊗ₖ (1 : Matrix R R ℂ))) * (E B ⊗ₖ F) =
      (X * M.toBlocks₁₁ * star X) ⊗ₖ (1 : Matrix S S ℂ) := by
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, blk_conj]
  simp only [← Matrix.mul_assoc]
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul]
  simp only [Matrix.mul_one]
  rw [hF, E_blk]
  have h2 : X * (E B)ᴴ * M * fromBlocks Xᴴ 0 0 Xᴴ * E B = X * ((E B)ᴴ * M * E B) * Xᴴ := by
    rw [Matrix.mul_assoc _ (fromBlocks Xᴴ 0 0 Xᴴ), blk_E]
    simp only [Matrix.mul_assoc]
  rw [h2, E_compress, Matrix.star_eq_conjTranspose]

end Blocks

/-! ### The Stinespring isometry -/

section Stinespring

variable {A : Type} [Fintype A] [DecidableEq A] {B : Type} [Fintype B] [DecidableEq B]

/-- Kraus operators extended by `0` at `none`. -/
def Kx (K : (B × B) × A → Matrix (B × B) A ℂ) (r : Option ((B × B) × A)) : Matrix (B × B) A ℂ :=
  r.elim 0 K

/-- The Stinespring isometry `|a⟩ ↦ Σ_r K_r|a⟩ ⊗ |r⟩`, with Bob holding the environment. -/
def Wst (K : (B × B) × A → Matrix (B × B) A ℂ) :
    Matrix ((B × Option ((B × B) × A)) × (B × Unit)) A ℂ :=
  Matrix.of fun β a => Kx K β.1.2 (β.1.1, β.2.1) a

/-- The vector `|none⟩` of the environment. -/
def c₀ : Matrix (Option ((B × B) × A)) Unit ℂ := Matrix.of fun r _ => if r = none then 1 else 0

theorem c₀_conj : (c₀ (A := A) (B := B))ᴴ * (c₀ (A := A) (B := B)) = (1 : Matrix Unit Unit ℂ) := by
  ext u v
  simp [c₀, Matrix.mul_apply, Fintype.sum_option, Matrix.of_apply]

theorem Wst_conj (K : (B × B) × A → Matrix (B × B) A ℂ) :
    (Wst K)ᴴ * Wst K = ∑ r, (K r)ᴴ * K r := by
  ext a a'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sum_apply, Fintype.sum_prod_type,
    Wst, Matrix.of_apply, Fintype.sum_option, Kx, Option.elim, Matrix.zero_apply, star_zero,
    zero_mul, Finset.sum_const_zero, zero_add, Finset.univ_unique, Finset.sum_singleton]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  exact Finset.sum_comm

/-- The dilated isometry `V = (ι ⊗ κ) W`. -/
def Vd (K : (B × B) × A → Matrix (B × B) A ℂ) :
    Matrix (((B ⊕ B) × Option ((B × B) × A)) × ((B ⊕ B) × Option ((B × B) × A))) A ℂ :=
  ((E B ⊗ₖ (1 : Matrix (Option ((B × B) × A)) (Option ((B × B) × A)) ℂ)) ⊗ₖ
    (E B ⊗ₖ (c₀ (A := A) (B := B)))) * Wst K

theorem Vd_conj (K : (B × B) × A → Matrix (B × B) A ℂ) (hK : ∑ r, (K r)ᴴ * K r = 1) :
    (Vd K)ᴴ * Vd K = 1 := by
  unfold Vd
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_kronecker]
  have h1 : ((E B)ᴴ ⊗ₖ (1 : Matrix (Option ((B × B) × A)) (Option ((B × B) × A)) ℂ)ᴴ) ⊗ₖ
      ((E B)ᴴ ⊗ₖ (c₀ (A := A) (B := B))ᴴ) *
      ((E B ⊗ₖ (1 : Matrix (Option ((B × B) × A)) (Option ((B × B) × A)) ℂ)) ⊗ₖ
        (E B ⊗ₖ (c₀ (A := A) (B := B)))) = 1 := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      E_conj_E, Matrix.conjTranspose_one, Matrix.mul_one, c₀_conj, Matrix.one_kronecker_one,
      Matrix.one_kronecker_one, Matrix.one_kronecker_one]
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (Wst K), h1, Matrix.one_mul, Wst_conj, hK]

theorem WρW (K : (B × B) × A → Matrix (B × B) A ℂ) (ρ : Matrix A A ℂ) :
    Wst K * ρ * (Wst K)ᴴ = Matrix.of fun β α =>
      (Kx K β.1.2 * ρ * (Kx K α.1.2)ᴴ) (β.1.1, β.2.1) (α.1.1, α.2.1) := by
  ext β α
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Wst, Matrix.of_apply]

theorem trace_dil (K : (B × B) × A → Matrix (B × B) A ℂ) (M N : Matrix B B ℂ) (ρ : Matrix A A ℂ) :
    (((M ⊗ₖ (1 : Matrix (Option ((B × B) × A)) (Option ((B × B) × A)) ℂ)) ⊗ₖ
        (N ⊗ₖ (1 : Matrix Unit Unit ℂ))) * (Wst K * ρ * (Wst K)ᴴ)).trace =
      ∑ r, ((M ⊗ₖ N) * (Kx K r * ρ * (Kx K r)ᴴ)).trace := by
  rw [WρW]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.of_apply, Matrix.one_apply, Finset.univ_unique,
    Finset.sum_singleton, if_true, mul_one, mul_ite, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single r (fun y _ hy => by simp [Ne.symm hy]) (by simp)]
  simp

end Stinespring

/-! ### The key trace identity -/

section KeyTrace

variable {A : Type} [Fintype A] [DecidableEq A] {B : Type} [Fintype B] [DecidableEq B]

/-- The environment `R` and the dilated register `(B ⊕ B) × R`. -/
abbrev Env (A B : Type) := Option ((B × B) × A)

theorem key_trace (K : (B × B) × A → Matrix (B × B) A ℂ) (X : Matrix B B ℂ)
    (M : Matrix (B ⊕ B) (B ⊕ B) ℂ) (σ : Matrix A A ℂ) :
    ((((fromBlocks X 0 0 X ⊗ₖ (1 : Matrix (Env A B) (Env A B) ℂ)) *
        (M ⊗ₖ (1 : Matrix (Env A B) (Env A B) ℂ)) *
        star (fromBlocks X 0 0 X ⊗ₖ (1 : Matrix (Env A B) (Env A B) ℂ))) ⊗ₖ
      ((fromBlocks X 0 0 X ⊗ₖ (1 : Matrix (Env A B) (Env A B) ℂ)) *
        (M ⊗ₖ (1 : Matrix (Env A B) (Env A B) ℂ)) *
        star (fromBlocks X 0 0 X ⊗ₖ (1 : Matrix (Env A B) (Env A B) ℂ)))) *
      (Vd K * σ * (Vd K)ᴴ)).trace =
    (((X * M.toBlocks₁₁ * star X) ⊗ₖ (X * M.toBlocks₁₁ * star X)) *
      MatrixMap.of_kraus K K σ).trace := by
  set Bdd := (fromBlocks X 0 0 X ⊗ₖ (1 : Matrix (Env A B) (Env A B) ℂ)) *
        (M ⊗ₖ (1 : Matrix (Env A B) (Env A B) ℂ)) *
        star (fromBlocks X 0 0 X ⊗ₖ (1 : Matrix (Env A B) (Env A B) ℂ)) with hBdd
  set Y := (E B ⊗ₖ (1 : Matrix (Env A B) (Env A B) ℂ)) ⊗ₖ (E B ⊗ₖ (c₀ (A := A) (B := B)))
    with hY
  have h1 : Vd K * σ * (Vd K)ᴴ = Y * (Wst K * σ * (Wst K)ᴴ) * Yᴴ := by
    unfold Vd
    rw [← hY, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [h1]
  have h2 : ((Bdd ⊗ₖ Bdd) * (Y * (Wst K * σ * (Wst K)ᴴ) * Yᴴ)).trace =
      ((Yᴴ * (Bdd ⊗ₖ Bdd) * Y) * (Wst K * σ * (Wst K)ᴴ)).trace := by
    rw [show (Bdd ⊗ₖ Bdd) * (Y * (Wst K * σ * (Wst K)ᴴ) * Yᴴ) =
        ((Bdd ⊗ₖ Bdd) * Y * (Wst K * σ * (Wst K)ᴴ)) * Yᴴ by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [h2, hY, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, hBdd,
    compress (1 : Matrix (Env A B) (Env A B) ℂ) (by simp) X M,
    compress (c₀ (A := A) (B := B)) c₀_conj X M, trace_dil, of_kraus_apply, Matrix.mul_sum,
    Matrix.trace_sum, Fintype.sum_option]
  simp [Kx]

end KeyTrace

/-! ### The dilated attack -/

section Attack

variable {A : Type} [Fintype A] [DecidableEq A] {B : Type} [Fintype B] [DecidableEq B]

/-- The two Naimark projectors. -/
def Qn {P : Matrix B B ℂ} (hP : P.PosSemidef) (x : Fin 2) : Matrix (B ⊕ B) (B ⊕ B) ℂ :=
  if x = 0 then nQ hP else 1 - nQ hP

theorem Qn_proj {P : Matrix B B ℂ} (hP : P.PosSemidef) (hP1 : (1 - P).PosSemidef) (x : Fin 2) :
    Qn hP x * Qn hP x = Qn hP x ∧ (Qn hP x).IsHermitian := by
  obtain ⟨h1, h2⟩ := nQ_proj hP hP1
  fin_cases x
  · exact ⟨h1, h2⟩
  · show (1 - nQ hP) * (1 - nQ hP) = 1 - nQ hP ∧ (1 - nQ hP).IsHermitian
    refine ⟨?_, isHermitian_one.sub h2⟩
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, h1, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul]
    abel

theorem Qn_psd {P : Matrix B B ℂ} (hP : P.PosSemidef) (hP1 : (1 - P).PosSemidef) (x : Fin 2) :
    (Qn hP x).PosSemidef := by
  obtain ⟨h1, h2⟩ := Qn_proj hP hP1 x
  have : Qn hP x = (Qn hP x)ᴴ * Qn hP x := by rw [h2.eq, h1]
  rw [this]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem Qn_sum {P : Matrix B B ℂ} (hP : P.PosSemidef) : ∑ x, Qn hP x = 1 := by
  simp [Fin.sum_univ_two, Qn]

theorem Qn_blk {P : Matrix B B ℂ} (hP : P.PosSemidef) (x : Fin 2) :
    (Qn hP x).toBlocks₁₁ = if x = 0 then P else 1 - P := by
  fin_cases x
  · simp [Qn, nQ]
  · ext i j
    simp [Qn, nQ, Matrix.toBlocks₁₁, Matrix.one_apply]

/-- The dilated representation `(π ⊕ π) ⊗ 1`. -/
def πD (π : Matrix.unitaryGroup A ℂ → Matrix B B ℂ) (U : Matrix.unitaryGroup A ℂ) :
    Matrix ((B ⊕ B) × Env A B) ((B ⊕ B) × Env A B) ℂ :=
  fromBlocks (π U) 0 0 (π U) ⊗ₖ (1 : Matrix (Env A B) (Env A B) ℂ)

theorem blk_mul (X Y : Matrix B B ℂ) :
    fromBlocks X 0 0 X * fromBlocks Y 0 0 Y = fromBlocks (X * Y) 0 0 (X * Y) := by
  rw [fromBlocks_multiply]
  simp

theorem rep_one {π : Matrix.unitaryGroup A ℂ → Matrix B B ℂ} (hπ : IsUnitaryRep π) : π 1 = 1 := by
  have h1 := hπ.2.1 1 1
  rw [mul_one] at h1
  have hu := Matrix.mem_unitaryGroup_iff.mp (hπ.2.2 1)
  calc π 1 = π 1 * (π 1 * star (π 1)) := by rw [hu, Matrix.mul_one]
    _ = (π 1 * π 1) * star (π 1) := by rw [Matrix.mul_assoc]
    _ = 1 := by rw [← h1, hu]

theorem πD_star (π : Matrix.unitaryGroup A ℂ → Matrix B B ℂ) (U : Matrix.unitaryGroup A ℂ) :
    star (πD π U) = fromBlocks (star (π U)) 0 0 (star (π U)) ⊗ₖ
      (1 : Matrix (Env A B) (Env A B) ℂ) := by
  rw [πD, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    blk_conj, ← Matrix.star_eq_conjTranspose]

theorem πD_mul_star {π : Matrix.unitaryGroup A ℂ → Matrix B B ℂ} (hπ : IsUnitaryRep π)
    (U : Matrix.unitaryGroup A ℂ) : πD π U * star (πD π U) = 1 := by
  rw [πD_star, πD, ← Matrix.mul_kronecker_mul, blk_mul, Matrix.mem_unitaryGroup_iff.mp (hπ.2.2 U),
    Matrix.mul_one, fromBlocks_one, Matrix.one_kronecker_one]

theorem πD_star_mul {π : Matrix.unitaryGroup A ℂ → Matrix B B ℂ} (hπ : IsUnitaryRep π)
    (U : Matrix.unitaryGroup A ℂ) : star (πD π U) * πD π U = 1 := by
  rw [πD_star, πD, ← Matrix.mul_kronecker_mul, blk_mul, Matrix.mem_unitaryGroup_iff'.mp (hπ.2.2 U),
    Matrix.mul_one, fromBlocks_one, Matrix.one_kronecker_one]

theorem πD_one {π : Matrix.unitaryGroup A ℂ → Matrix B B ℂ} (hπ : IsUnitaryRep π) : πD π 1 = 1 := by
  rw [πD, rep_one hπ, fromBlocks_one, Matrix.one_kronecker_one]

theorem πD_mul' {π : Matrix.unitaryGroup A ℂ → Matrix B B ℂ} (hπ : IsUnitaryRep π)
    (U V : Matrix.unitaryGroup A ℂ) : πD π (U * V) = πD π U * πD π V := by
  rw [πD, πD, πD, ← Matrix.mul_kronecker_mul, blk_mul, hπ.2.1, Matrix.mul_one]

theorem πD_cont {π : Matrix.unitaryGroup A ℂ → Matrix B B ℂ} (hπ : IsUnitaryRep π) :
    Continuous (πD π) := by
  refine continuous_pi fun α => continuous_pi fun β => ?_
  simp only [πD, Matrix.kroneckerMap_apply]
  refine Continuous.mul ?_ continuous_const
  rcases α with ⟨i | i, r⟩ <;> rcases β with ⟨j | j, r'⟩ <;>
    simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      Matrix.zero_apply] <;>
    first
    | exact continuous_const
    | exact (continuous_apply j).comp ((continuous_apply i).comp hπ.1)

theorem πD_isRep {π : Matrix.unitaryGroup A ℂ → Matrix B B ℂ} (hπ : IsUnitaryRep π) :
    IsUnitaryRep (πD π) :=
  ⟨πD_cont hπ, πD_mul' hπ, fun U => Matrix.mem_unitaryGroup_iff.mpr (πD_mul_star hπ U)⟩

/-- The dilated measurement `π_D(U) (Q_x ⊗ 1) π_D(U)†`. -/
def Bd (π : Matrix.unitaryGroup A ℂ → Matrix B B ℂ) {P : Matrix B B ℂ} (hP : P.PosSemidef)
    (U : Matrix.unitaryGroup A ℂ) (x : Fin 2) : Matrix ((B ⊕ B) × Env A B) ((B ⊕ B) × Env A B) ℂ :=
  πD π U * (Qn hP x ⊗ₖ (1 : Matrix (Env A B) (Env A B) ℂ)) * star (πD π U)

theorem Bd_psd (π : Matrix.unitaryGroup A ℂ → Matrix B B ℂ) {P : Matrix B B ℂ} (hP : P.PosSemidef)
    (hP1 : (1 - P).PosSemidef) (U : Matrix.unitaryGroup A ℂ) (x : Fin 2) :
    (Bd π hP U x).PosSemidef := by
  unfold Bd
  rw [Matrix.star_eq_conjTranspose]
  exact ((Qn_psd hP hP1 x).kronecker Matrix.PosSemidef.one).mul_mul_conjTranspose_same _

theorem Bd_sum {π : Matrix.unitaryGroup A ℂ → Matrix B B ℂ} (hπ : IsUnitaryRep π)
    {P : Matrix B B ℂ} (hP : P.PosSemidef) (U : Matrix.unitaryGroup A ℂ) :
    ∑ x, Bd π hP U x = 1 := by
  unfold Bd
  rw [← Finset.sum_mul, ← Finset.mul_sum, Fin.sum_univ_two, ← Matrix.add_kronecker,
    ← Fin.sum_univ_two (f := fun x => Qn hP x), Qn_sum, Matrix.one_kronecker_one, Matrix.mul_one,
    πD_mul_star hπ]

theorem Bd_cont {π : Matrix.unitaryGroup A ℂ → Matrix B B ℂ} (hπ : IsUnitaryRep π)
    {P : Matrix B B ℂ} (hP : P.PosSemidef) (x : Fin 2) : Continuous fun U => Bd π hP U x := by
  unfold Bd
  exact ((πD_cont hπ).matrix_mul continuous_const).matrix_mul (πD_cont hπ).star

theorem Bd_inv {π : Matrix.unitaryGroup A ℂ → Matrix B B ℂ} (hπ : IsUnitaryRep π)
    {P : Matrix B B ℂ} (hP : P.PosSemidef) (U : Matrix.unitaryGroup A ℂ) (x : Fin 2) :
    Bd π hP U x = πD π U * Bd π hP 1 x * star (πD π U) := by
  unfold Bd
  rw [πD_one hπ, star_one, Matrix.one_mul, Matrix.mul_one]

theorem Bd_one_proj {π : Matrix.unitaryGroup A ℂ → Matrix B B ℂ} (hπ : IsUnitaryRep π)
    {P : Matrix B B ℂ} (hP : P.PosSemidef) (hP1 : (1 - P).PosSemidef) :
    IsProjector (Bd π hP 1 0) := by
  unfold Bd
  rw [πD_one hπ, star_one, Matrix.one_mul, Matrix.mul_one]
  obtain ⟨h1, h2⟩ := Qn_proj hP hP1 0
  refine ⟨?_, ?_⟩
  · rw [← Matrix.mul_kronecker_mul, h1, Matrix.mul_one]
  · unfold IsHermitian
    rw [Matrix.conjTranspose_kronecker, h2.eq, Matrix.conjTranspose_one]

end Attack

/-! ### Assembling the dilated attack -/

section Build

variable {A : Type} [Fintype A] [DecidableEq A] {B : Type} [Fintype B] [DecidableEq B]
  {Q : QECM (Matrix.unitaryGroup A ℂ) (Fin 2) A}

/-- The pure, symmetric, unitarily-invariant dilation of a symmetric invariant attack. -/
def dil (π : Matrix.unitaryGroup A ℂ → Matrix B B ℂ) (hπ : IsUnitaryRep π) {P : Matrix B B ℂ}
    (hP : P.PosSemidef) (hP1 : (1 - P).PosSemidef) (K : (B × B) × A → Matrix (B × B) A ℂ)
    (hK : ∑ r, (K r)ᴴ * K r = 1) :
    CloningAttack Q ((B ⊕ B) × Env A B) ((B ⊕ B) × Env A B) where
  Bm U x := Bd π hP U x
  Cm U x := Bd π hP U x
  Φ := MatrixMap.conj (Vd K)
  povmB U := ⟨fun x => Bd_psd π hP hP1 U x, Bd_sum hπ hP U⟩
  povmC U := ⟨fun x => Bd_psd π hP hP1 U x, Bd_sum hπ hP U⟩
  measB x i j :=
    ((continuous_apply j).comp ((continuous_apply i).comp (Bd_cont hπ hP x))).measurable
  measC x i j :=
    ((continuous_apply j).comp ((continuous_apply i).comp (Bd_cont hπ hP x))).measurable
  channel := ⟨MatrixMap.conj_isCompletelyPositive _, fun ρ => by
    show (Vd K * ρ * (Vd K)ᴴ).trace = ρ.trace
    rw [Matrix.trace_mul_cycle, Vd_conj K hK, Matrix.one_mul]⟩

theorem dil_sym (π : Matrix.unitaryGroup A ℂ → Matrix B B ℂ) (hπ : IsUnitaryRep π)
    {P : Matrix B B ℂ} (hP : P.PosSemidef) (hP1 : (1 - P).PosSemidef)
    (K : (B × B) × A → Matrix (B × B) A ℂ) (hK : ∑ r, (K r)ᴴ * K r = 1) :
    (dil (Q := Q) π hπ hP hP1 K hK).IsSymmetricUnitarilyInvariant :=
  ⟨πD π, πD_isRep hπ, fun _ => rfl, fun U x => ⟨Bd_inv hπ hP U x, Bd_inv hπ hP U x⟩⟩

theorem dil_pure (π : Matrix.unitaryGroup A ℂ → Matrix B B ℂ) (hπ : IsUnitaryRep π)
    {P : Matrix B B ℂ} (hP : P.PosSemidef) (hP1 : (1 - P).PosSemidef)
    (K : (B × B) × A → Matrix (B × B) A ℂ) (hK : ∑ r, (K r)ᴴ * K r = 1) :
    (dil (Q := Q) π hπ hP hP1 K hK).IsPure 0 :=
  ⟨Bd_one_proj hπ hP hP1, Vd K, Vd_conj K hK, fun _ => rfl⟩

theorem dil_succ (att : CloningAttack Q B B) (π : Matrix.unitaryGroup A ℂ → Matrix B B ℂ)
    (hπ : IsUnitaryRep π) (hsym : ∀ x, att.Cm 1 x = att.Bm 1 x) (hinv : att.IsInvariantWith π π)
    (hP : (att.Bm 1 0).PosSemidef) (hP1 : (1 - att.Bm 1 0).PosSemidef)
    (K : (B × B) × A → Matrix (B × B) A ℂ) (hK : ∑ r, (K r)ᴴ * K r = 1)
    (hKΦ : att.Φ = MatrixMap.of_kraus K K) :
    successProb (dil (Q := Q) π hπ hP hP1 K hK) = successProb att := by
  unfold successProb
  congr 1
  funext U
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  have hsum : att.Bm 1 0 + att.Bm 1 1 = 1 := by
    have := (att.povmB 1).2
    rwa [Fin.sum_univ_two] at this
  have hB : att.Bm U x = π U * (Qn hP x).toBlocks₁₁ * star (π U) := by
    rw [(hinv U x).1, Qn_blk]
    fin_cases x
    · rfl
    · show _ = π U * (if (1 : Fin 2) = 0 then att.Bm 1 0 else 1 - att.Bm 1 0) * star (π U)
      rw [if_neg (by decide), ← hsum, add_sub_cancel_left]
      rfl
  have hC : att.Cm U x = π U * (Qn hP x).toBlocks₁₁ * star (π U) := by
    rw [(hinv U x).2, hsym, ← (hinv U x).1, hB]
  show ((Bd π hP U x ⊗ₖ Bd π hP U x) * (Vd K * Q.σ U x * (Vd K)ᴴ)).trace =
    ((att.Bm U x ⊗ₖ att.Cm U x) * att.Φ (Q.σ U x)).trace
  rw [hB, hC, hKΦ]
  exact key_trace K (π U) (Qn hP x) (Q.σ U x)

end Build

/-! ### Relabelling the registers as `Fin n` -/

section Reindex

variable {A : Type} [Fintype A] [DecidableEq A] {T : Type} [Fintype T] [DecidableEq T]
  {Q : QECM (Matrix.unitaryGroup A ℂ) (Fin 2) A} {n : ℕ}

theorem trace_submatrix_equiv' {m l : Type} [Fintype m] [Fintype l] (M : Matrix m m ℂ) (e : l ≃ m) :
    (M.submatrix e e).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  exact Equiv.sum_comp e (fun i => M i i)

theorem submatrix_sum' {X : Type} [Fintype X] (f : X → Matrix T T ℂ) (e : Fin n ≃ T) :
    (∑ x, f x).submatrix e e = ∑ x, (f x).submatrix e e := by
  ext i j
  simp [Matrix.sum_apply]

/-- The attack with registers relabelled along `e : T ≃ Fin n`. -/
def reAttack (e : T ≃ Fin n) (att : CloningAttack Q T T) : CloningAttack Q (Fin n) (Fin n) where
  Bm U x := (att.Bm U x).submatrix e.symm e.symm
  Cm U x := (att.Cm U x).submatrix e.symm e.symm
  Φ := (MatrixMap.submatrix ℂ (Prod.map e.symm e.symm)) ∘ₗ att.Φ
  povmB U := ⟨fun x => ((att.povmB U).1 x).submatrix _, by
    rw [← submatrix_sum', (att.povmB U).2, Matrix.submatrix_one_equiv]⟩
  povmC U := ⟨fun x => ((att.povmC U).1 x).submatrix _, by
    rw [← submatrix_sum', (att.povmC U).2, Matrix.submatrix_one_equiv]⟩
  measB x i j := att.measB x (e.symm i) (e.symm j)
  measC x i j := att.measC x (e.symm i) (e.symm j)
  channel := ⟨MatrixMap.IsCompletelyPositive.comp att.channel.1
      (MatrixMap.IsCompletelyPositive.submatrix _), fun ρ => by
    show ((att.Φ ρ).submatrix (Prod.map e.symm e.symm) (Prod.map e.symm e.symm)).trace = ρ.trace
    rw [show (Prod.map e.symm e.symm : Fin n × Fin n → T × T) = ⇑(e.symm.prodCongr e.symm) from rfl,
      trace_submatrix_equiv', att.channel.2]⟩

theorem reAttack_succ (e : T ≃ Fin n) (att : CloningAttack Q T T) :
    successProb (reAttack e att) = successProb att := by
  unfold successProb
  congr 1
  funext U
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  show (((att.Bm U x).submatrix e.symm e.symm ⊗ₖ (att.Cm U x).submatrix e.symm e.symm) *
      (att.Φ (Q.σ U x)).submatrix (Prod.map e.symm e.symm) (Prod.map e.symm e.symm)).trace = _
  have hk : (att.Bm U x).submatrix e.symm e.symm ⊗ₖ (att.Cm U x).submatrix e.symm e.symm =
      (att.Bm U x ⊗ₖ att.Cm U x).submatrix (e.symm.prodCongr e.symm) (e.symm.prodCongr e.symm) := by
    ext i j
    rfl
  rw [hk, show (Prod.map e.symm e.symm : Fin n × Fin n → T × T) = ⇑(e.symm.prodCongr e.symm) from rfl,
    Matrix.submatrix_mul_equiv, trace_submatrix_equiv']

theorem reAttack_sym (e : T ≃ Fin n) (att : CloningAttack Q T T)
    (h : att.IsSymmetricUnitarilyInvariant) : (reAttack e att).IsSymmetricUnitarilyInvariant := by
  obtain ⟨π, hπ, hsym, hinv⟩ := h
  refine ⟨fun U => (π U).submatrix e.symm e.symm, ⟨?_, ?_, ?_⟩, fun x => ?_, fun U x => ⟨?_, ?_⟩⟩
  · exact hπ.1.matrix_submatrix _ _
  · intro U V
    show (π (U * V)).submatrix e.symm e.symm =
      (π U).submatrix e.symm e.symm * (π V).submatrix e.symm e.symm
    rw [hπ.2.1, Matrix.submatrix_mul_equiv]
  · intro U
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix,
      Matrix.submatrix_mul_equiv, ← Matrix.star_eq_conjTranspose,
      Matrix.mem_unitaryGroup_iff.mp (hπ.2.2 U), Matrix.submatrix_one_equiv]
  · show (att.Cm 1 x).submatrix e.symm e.symm = (att.Bm 1 x).submatrix e.symm e.symm
    rw [hsym]
  · show (att.Bm U x).submatrix e.symm e.symm = (π U).submatrix e.symm e.symm *
      (att.Bm 1 x).submatrix e.symm e.symm * star ((π U).submatrix e.symm e.symm)
    rw [(hinv U x).1]
    simp only [Matrix.star_eq_conjTranspose]
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  · show (att.Cm U x).submatrix e.symm e.symm = (π U).submatrix e.symm e.symm *
      (att.Cm 1 x).submatrix e.symm e.symm * star ((π U).submatrix e.symm e.symm)
    rw [(hinv U x).2]
    simp only [Matrix.star_eq_conjTranspose]
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]

theorem reAttack_pure (e : T ≃ Fin n) (att : CloningAttack Q T T) (h : att.IsPure 0) :
    (reAttack e att).IsPure 0 := by
  obtain ⟨⟨h1, h2⟩, V, hV, hΦ⟩ := h
  refine ⟨⟨?_, h2.submatrix _⟩, V.submatrix (e.symm.prodCongr e.symm) id, ?_, fun ρ => ?_⟩
  · show (att.Bm 1 0).submatrix e.symm e.symm * (att.Bm 1 0).submatrix e.symm e.symm =
      (att.Bm 1 0).submatrix e.symm e.symm
    rw [Matrix.submatrix_mul_equiv, h1]
  · rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, hV, Matrix.submatrix_id_id]
  · show (att.Φ ρ).submatrix (Prod.map e.symm e.symm) (Prod.map e.symm e.symm) = _
    rw [hΦ, Matrix.conjTranspose_submatrix]
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, id]
    rfl

end Reindex

end

end W63C4

open W63C4 in
/-- Corollary 4 (p. 8): the unitarily-invariant strategy of Theorem 3 can be chosen to be
finite-dimensional and pure (`B^I_0` is a projector and `Φ` is an isometry). -/
theorem solution (k : ℕ) (hk : 1 ≤ k) (ε : ℝ) (hε : 0 < ε) :
    ∃ (b : ℕ) (att : CloningAttack (haarQECM k) (Fin b) (Fin b)),
      att.IsSymmetricUnitarilyInvariant ∧ att.IsPure 0 ∧
        cloningValue (haarQECM k) - ε ≤ successProb att := by
  obtain ⟨b, att, ⟨π, hπ, hsym, hinv⟩, hval⟩ := theorem_3 k hk ε hε
  obtain ⟨K, hKΦ⟩ := MatrixMap.IsCompletelyPositive.exists_kraus att.Φ att.channel.1
  have hK : ∑ r, (K r)ᴴ * K r = 1 := kraus_tp K (hKΦ ▸ att.channel.2)
  have hP : (att.Bm 1 0).PosSemidef := (att.povmB 1).1 0
  have hsum : att.Bm 1 0 + att.Bm 1 1 = 1 := by
    have := (att.povmB 1).2
    rwa [Fin.sum_univ_two] at this
  have hP1 : (1 - att.Bm 1 0).PosSemidef := by
    rw [← hsum, add_sub_cancel_left]
    exact (att.povmB 1).1 1
  let D := dil (Q := haarQECM k) π hπ hP hP1 K hK
  let e := Fintype.equivFin ((Fin b ⊕ Fin b) × Env (Fin 2 × Fin k) (Fin b))
  refine ⟨_, reAttack e D, reAttack_sym e D (dil_sym π hπ hP hP1 K hK),
    reAttack_pure e D (dil_pure π hπ hP hP1 K hK), ?_⟩
  rw [reAttack_succ, dil_succ att π hπ hsym hinv hP hP1 K hK hKΦ]
  exact hval
