-- Prove2me | solution 1 for PrettyGoodCriterion.lemma_10
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T06:59:27.286635+00:00
-- url     : https://prove2.me/submissions/15262f47-d9b6-49de-9396-d8d8329cd3b0

import Mathlib
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_77.hex_eb.Def_PrettyGoodCriterion_pgmError
import Definitions.hex_f5.hex_95.Def_WildeQIT_EntBreaking_IsQuantumChannel
import Theorems.hex_28.hex_16.Thm_WildeQIT_EntBreaking_choi_kraus

open scoped ComplexOrder
open Matrix
open PrettyGoodCriterion

set_option autoImplicit false

namespace L10

set_option linter.unusedSectionVars false


section CFCPart
variable {n : Type} [Fintype n] [DecidableEq n]

lemma cfc_mul_cfc {A : Matrix n n ℂ} (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    cfc f A * cfc g A = cfc (fun t => f t * g t) A := by
  rw [hA.cfc_eq, hA.cfc_eq, hA.cfc_eq]
  simp only [Matrix.IsHermitian.cfc, ← map_mul, Matrix.diagonal_mul_diagonal]
  congr 2
  funext i
  simp

lemma cfc_id_eq {A : Matrix n n ℂ} (hA : A.IsHermitian) : cfc (fun t : ℝ => t) A = A :=
  cfc_id' ℝ A (hA : IsSelfAdjoint A)

lemma cfc_congr_psd {A : Matrix n n ℂ} (hA : A.PosSemidef) {f g : ℝ → ℝ}
    (h : ∀ t, 0 ≤ t → f t = g t) : cfc f A = cfc g A := by
  rw [hA.1.cfc_eq, hA.1.cfc_eq]
  simp only [Matrix.IsHermitian.cfc]
  congr 2
  funext i
  simp [h _ (hA.eigenvalues_nonneg i)]

lemma cfc_herm (A : Matrix n n ℂ) (f : ℝ → ℝ) : (cfc f A).IsHermitian :=
  (cfc_predicate f A : IsSelfAdjoint (cfc f A))

lemma trace_cfc {A : Matrix n n ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (cfc f A).trace = ∑ i, ((f (hA.eigenvalues i) : ℝ) : ℂ) := by
  rw [hA.cfc_eq]
  simp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  rw [Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul, Matrix.trace_diagonal]
  simp

open scoped MatrixOrder in
lemma cfc_psd (A : Matrix n n ℂ) {f : ℝ → ℝ} (hf : ∀ t, 0 ≤ f t) : (cfc f A).PosSemidef := by
  rw [← Matrix.nonneg_iff_posSemidef]
  exact cfc_nonneg (fun x _ => hf x)

end CFCPart


lemma re_star_mul_self (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
  rw [Complex.star_def, Complex.conj_mul']
  norm_cast

lemma AL {K : Type} [Fintype K] [DecidableEq K] (G : Matrix K K ℂ) (hG : G.IsHermitian)
    (a b : K → ℝ) (ha : ∀ k, 0 < a k) (hb : ∀ k, 0 < b k)
    (hyp : ∀ v w : K → ℂ,
      2 * (star v ⬝ᵥ (G *ᵥ w)).re ≤ ∑ k, a k * ‖v k‖ ^ 2 + ∑ k, b k * ‖w k‖ ^ 2)
    (v : K → ℂ) : (star v ⬝ᵥ (G *ᵥ v)).re ≤ ∑ k, Real.sqrt (a k * b k) * ‖v k‖ ^ 2 := by
  set d : K → ℝ := fun k => Real.sqrt (a k * b k) with hd
  set D : Matrix K K ℂ := Matrix.diagonal (fun k => ((d k : ℝ) : ℂ)) with hD
  have hDh : D.IsHermitian := by
    rw [hD]; exact Matrix.isHermitian_diagonal_of_self_adjoint _
      (by ext k; simp [Pi.star_apply])
  set X := D - G with hX
  have hXh : X.IsHermitian := hDh.sub hG
  have hXpsd : X.PosSemidef := by
    rw [hXh.posSemidef_iff_eigenvalues_nonneg]
    intro i
    by_contra hneg
    rw [not_le] at hneg
    set lam := hXh.eigenvalues i with hlam
    set u : K → ℂ := ⇑(hXh.eigenvectorBasis i) with hu
    have hXu : X *ᵥ u = lam • u := hXh.mulVec_eigenvectorBasis i
    have hGu : G *ᵥ u = D *ᵥ u - lam • u := by
      have : G = D - X := by rw [hX]; abel
      rw [this, Matrix.sub_mulVec, hXu]
    set e : K → ℝ := fun k => Real.sqrt (b k / a k) with he
    have he_pos : ∀ k, 0 < e k := fun k => Real.sqrt_pos.mpr (div_pos (hb k) (ha k))
    have hed : ∀ k, e k * d k = b k := by
      intro k
      simp only [he, hd]
      rw [← Real.sqrt_mul (div_pos (hb k) (ha k)).le]
      have : b k / a k * (a k * b k) = b k ^ 2 := by
        field_simp [(ha k).ne']
      rw [this, Real.sqrt_sq (hb k).le]
    have hae : ∀ k, a k * e k ^ 2 = b k := by
      intro k
      simp only [he]
      rw [Real.sq_sqrt (div_pos (hb k) (ha k)).le]
      field_simp [(ha k).ne']
    set w : K → ℂ := fun k => ((e k : ℝ) : ℂ) * u k with hw
    have h1 := hyp w u
    have hlhs : (star w ⬝ᵥ (G *ᵥ u)).re = ∑ k, e k * (d k - lam) * ‖u k‖ ^ 2 := by
      rw [hGu]
      simp only [dotProduct, hw, hD, Pi.sub_apply, Matrix.mulVec_diagonal,
        Pi.smul_apply, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      have : star (((e k : ℝ) : ℂ) * u k) * (((d k : ℝ) : ℂ) * u k - lam • u k)
          = (((e k * (d k - lam) : ℝ)) : ℂ) * (star (u k) * u k) := by
        simp only [star_mul', Complex.star_def, Complex.conj_ofReal, Complex.real_smul]
        push_cast; ring
      rw [this, Complex.re_ofReal_mul, re_star_mul_self]
    have hw2 : ∀ k, ‖w k‖ ^ 2 = e k ^ 2 * ‖u k‖ ^ 2 := by
      intro k
      simp only [hw, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [hlhs] at h1
    simp only [hw2] at h1
    have key : ∑ k, e k * (d k - lam) * ‖u k‖ ^ 2
        = ∑ k, b k * ‖u k‖ ^ 2 + (-lam) * ∑ k, e k * ‖u k‖ ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      have := hed k
      linear_combination (‖u k‖ ^ 2) * this
    have key2 : ∑ k, a k * (e k ^ 2 * ‖u k‖ ^ 2) = ∑ k, b k * ‖u k‖ ^ 2 := by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [← mul_assoc, hae k]
    rw [key, key2] at h1
    have hpos : 0 < ∑ k, e k * ‖u k‖ ^ 2 := by
      have hnn : ∀ k ∈ Finset.univ, 0 ≤ e k * ‖u k‖ ^ 2 :=
        fun k _ => mul_nonneg (he_pos k).le (sq_nonneg _)
      rcases (Finset.sum_nonneg hnn).lt_or_eq with h | h
      · exact h
      · exfalso
        have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h.symm
        have hu0 : u = 0 := by
          funext k
          have := hz k (Finset.mem_univ k)
          have hk : ‖u k‖ ^ 2 = 0 := by
            rcases mul_eq_zero.mp this with h' | h'
            · exact absurd h' (he_pos k).ne'
            · exact h'
          simpa using hk
        have hn : ‖hXh.eigenvectorBasis i‖ = 1 := (hXh.eigenvectorBasis).orthonormal.1 i
        have : hXh.eigenvectorBasis i = 0 := by
          ext k
          have := congrFun hu0 k
          simpa [hu] using this
        rw [this, norm_zero] at hn
        exact zero_ne_one hn
    have hneg' : lam < 0 := by simpa using hneg
    nlinarith
  have h0 := hXpsd.re_dotProduct_nonneg v
  have hsplit : star v ⬝ᵥ (X *ᵥ v) = star v ⬝ᵥ (D *ᵥ v) - star v ⬝ᵥ (G *ᵥ v) := by
    rw [hX, Matrix.sub_mulVec, dotProduct_sub]
  have hDv : (star v ⬝ᵥ (D *ᵥ v)).re = ∑ k, d k * ‖v k‖ ^ 2 := by
    simp only [dotProduct, hD, Matrix.mulVec_diagonal, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [show star (v k) * (((d k : ℝ) : ℂ) * v k) = ((d k : ℝ) : ℂ) * (star (v k) * v k) by ring,
      Complex.re_ofReal_mul, re_star_mul_self]
  rw [hsplit, RCLike.re_to_complex, Complex.sub_re, hDv] at h0
  linarith

section KrausPart



variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {d : ℕ}

/-- Kraus form of the channel. -/
noncomputable def NK (V : Fin d → Matrix B A ℂ) (X : Matrix A A ℂ) : Matrix B B ℂ :=
  ∑ l, V l * (X * (V l)ᴴ)

/-- Trace dual (Heisenberg picture). -/
noncomputable def NKs (V : Fin d → Matrix B A ℂ) (Y : Matrix B B ℂ) : Matrix A A ℂ :=
  ∑ l, (V l)ᴴ * (Y * V l)

lemma NK_trace_dual (V : Fin d → Matrix B A ℂ) (X : Matrix A A ℂ) (Y : Matrix B B ℂ) :
    (NK V X * Y).trace = (X * NKs V Y).trace := by
  simp only [NK, NKs, Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc]

lemma NKs_conjTranspose (V : Fin d → Matrix B A ℂ) (Y : Matrix B B ℂ) :
    (NKs V Y)ᴴ = NKs V Yᴴ := by
  simp only [NKs, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

lemma NKs_add (V : Fin d → Matrix B A ℂ) (Y Z : Matrix B B ℂ) :
    NKs V (Y + Z) = NKs V Y + NKs V Z := by
  simp only [NKs, Matrix.add_mul, Matrix.mul_add, Finset.sum_add_distrib]

lemma NKs_smul (V : Fin d → Matrix B A ℂ) (c : ℂ) (Y : Matrix B B ℂ) :
    NKs V (c • Y) = c • NKs V Y := by
  simp only [NKs, Matrix.smul_mul, Matrix.mul_smul, Finset.smul_sum]

lemma NK_psd (V : Fin d → Matrix B A ℂ) {X : Matrix A A ℂ} (hX : X.PosSemidef) :
    (NK V X).PosSemidef := by
  unfold NK
  refine Matrix.posSemidef_sum _ (fun l _ => ?_)
  rw [← Matrix.mul_assoc]
  exact hX.mul_mul_conjTranspose_same (V l)

lemma KS_identity (V : Fin d → Matrix B A ℂ) (hV : ∑ l, (V l)ᴴ * V l = 1) (Z : Matrix B B ℂ) :
    NKs V (Zᴴ * Z) - (NKs V Z)ᴴ * NKs V Z =
      ∑ l, (Z * V l - V l * NKs V Z)ᴴ * (Z * V l - V l * NKs V Z) := by
  set M := NKs V Z with hM
  have e1 : ∀ l, (Z * V l - V l * M)ᴴ * (Z * V l - V l * M) =
      (V l)ᴴ * ((Zᴴ * Z) * V l) - ((V l)ᴴ * (Zᴴ * V l)) * M
        - (Mᴴ * ((V l)ᴴ * (Z * V l)) - Mᴴ * ((V l)ᴴ * V l) * M) := by
    intro l
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    simp only [Matrix.mul_assoc]
  simp only [e1, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hV]
  have h2 : ∑ l, (V l)ᴴ * (Zᴴ * V l) = Mᴴ := by
    rw [hM, NKs_conjTranspose]; rfl
  have h3 : ∑ l, (V l)ᴴ * (Z * V l) = M := rfl
  have h4 : ∑ l, (V l)ᴴ * ((Zᴴ * Z) * V l) = NKs V (Zᴴ * Z) := rfl
  rw [h2, h3, h4, Matrix.mul_one]
  abel

lemma re_trace_mul_psd_nonneg {S P : Matrix A A ℂ} (hS : S.PosSemidef)
    (R : Fin d → Matrix B A ℂ) (hP : P = ∑ l, (R l)ᴴ * R l) :
    0 ≤ (P * S).trace.re := by
  rw [hP, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_nonneg (fun l _ => ?_)
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  have h := (hS.mul_mul_conjTranspose_same (R l))
  rw [Matrix.mul_assoc] at h
  exact (RCLike.nonneg_iff.mp h.trace_nonneg).1

/-- Kadison–Schwarz in trace form (right version). -/
lemma KS_R (V : Fin d → Matrix B A ℂ) (hV : ∑ l, (V l)ᴴ * V l = 1) {S : Matrix A A ℂ}
    (hS : S.PosSemidef) (Z : Matrix B B ℂ) :
    ((NKs V Z)ᴴ * NKs V Z * S).trace.re ≤ (Zᴴ * Z * NK V S).trace.re := by
  have h0 := re_trace_mul_psd_nonneg hS (fun l => Z * V l - V l * NKs V Z)
    (KS_identity V hV Z)
  rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re] at h0
  have : (NKs V (Zᴴ * Z) * S).trace = (Zᴴ * Z * NK V S).trace := by
    rw [Matrix.trace_mul_comm, ← NK_trace_dual, Matrix.trace_mul_comm]
  rw [this] at h0
  linarith

/-- Kadison–Schwarz in trace form (left version). -/
lemma KS_L (V : Fin d → Matrix B A ℂ) (hV : ∑ l, (V l)ᴴ * V l = 1) {S : Matrix A A ℂ}
    (hS : S.PosSemidef) (Y : Matrix B B ℂ) :
    ((NKs V Y)ᴴ * S * NKs V Y).trace.re ≤ (Yᴴ * NK V S * Y).trace.re := by
  have h := KS_R V hV hS Yᴴ
  rw [← NKs_conjTranspose] at h
  simp only [Matrix.conjTranspose_conjTranspose] at h
  have e1 : ((NKs V Y)ᴴ * S * NKs V Y).trace = (NKs V Y * (NKs V Y)ᴴ * S).trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  have e2 : (Yᴴ * NK V S * Y).trace = (Y * Yᴴ * NK V S).trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  rw [e1, e2]
  exact h

/-- The block inequality for a Hermitian square root `s` of `S`. -/
lemma block_ineq {S s : Matrix A A ℂ} (hs : s.IsHermitian) (hss : s * s = S)
    (X₁ X₂ : Matrix A A ℂ) :
    2 * (X₁ᴴ * s * X₂ * s).trace.re ≤ (X₁ᴴ * S * X₁).trace.re + (X₂ᴴ * X₂ * S).trace.re := by
  have h0 : 0 ≤ ((s * X₁ - X₂ * s)ᴴ * (s * X₁ - X₂ * s)).trace.re := by
    have := (RCLike.nonneg_iff.mp
      (Matrix.posSemidef_conjTranspose_mul_self (s * X₁ - X₂ * s)).trace_nonneg).1
    simpa using this
  have hsH : sᴴ = s := hs
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hsH,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub] at h0
  simp only [Matrix.trace_sub, Complex.sub_re] at h0
  have t1 : (X₁ᴴ * s * (s * X₁)).trace = (X₁ᴴ * S * X₁).trace := by
    rw [← hss]; simp only [Matrix.mul_assoc]
  have t2 : (X₁ᴴ * s * (X₂ * s)).trace = (X₁ᴴ * s * X₂ * s).trace := by
    simp only [Matrix.mul_assoc]
  have t3 : (s * X₂ᴴ * (s * X₁)).trace = star (X₁ᴴ * s * X₂ * s).trace := by
    rw [← Matrix.trace_conjTranspose]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hsH,
      Matrix.mul_assoc]
  have t4 : (s * X₂ᴴ * (X₂ * s)).trace = (X₂ᴴ * X₂ * S).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, ← hss]
    simp only [Matrix.mul_assoc]
  rw [t1, t2, t3, t4, Complex.star_def, Complex.conj_re] at h0
  linarith

end KrausPart

section DIPart
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {d : ℕ}

/-- The sesquilinear form `β(Y, Z) = Tr(N*(Y)ᴴ s N*(Z) s)`. -/
noncomputable def beta (V : Fin d → Matrix B A ℂ) (s : Matrix A A ℂ) (Y Z : Matrix B B ℂ) : ℂ :=
  ((NKs V Y)ᴴ * s * NKs V Z * s).trace

lemma beta_ineq (V : Fin d → Matrix B A ℂ) (hV : ∑ l, (V l)ᴴ * V l = 1) {S s : Matrix A A ℂ}
    (hS : S.PosSemidef) (hs : s.IsHermitian) (hss : s * s = S) (Y Z : Matrix B B ℂ) :
    2 * (beta V s Y Z).re ≤ (Yᴴ * NK V S * Y).trace.re + (Zᴴ * Z * NK V S).trace.re := by
  have h1 := block_ineq hs hss (NKs V Y) (NKs V Z)
  have h2 := KS_L V hV hS Y
  have h3 := KS_R V hV hS Z
  unfold beta
  linarith

lemma beta_conj (V : Fin d → Matrix B A ℂ) {s : Matrix A A ℂ} (hs : s.IsHermitian)
    (Y Z : Matrix B B ℂ) : star (beta V s Z Y) = beta V s Y Z := by
  unfold beta
  rw [← Matrix.trace_conjTranspose]
  have hsH : sᴴ = s := hs
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hsH]
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

noncomputable def NKsL (V : Fin d → Matrix B A ℂ) : Matrix B B ℂ →ₗ[ℂ] Matrix A A ℂ where
  toFun := NKs V
  map_add' := NKs_add V
  map_smul' := fun c Y => by simpa using NKs_smul V c Y

lemma quad_expand {K : Type} [Fintype K] (P : K → Matrix A A ℂ) (s : Matrix A A ℂ)
    (v w : K → ℂ) :
    ((∑ k, v k • P k)ᴴ * s * (∑ k, w k • P k) * s).trace
      = ∑ k, star (v k) * ∑ k', ((P k)ᴴ * s * P k' * s).trace * w k' := by
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Finset.sum_mul,
    Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
    smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun k' _ => ?_))
  ring

lemma trace_conj4 {U : Matrix B B ℂ} (hU1 : Uᴴ * U = 1) (M₁ D₁ M₂ D₂ : Matrix B B ℂ) :
    ((U * M₁ * Uᴴ)ᴴ * (U * D₁ * Uᴴ) * (U * M₂ * Uᴴ) * (U * D₂ * Uᴴ)).trace
      = (M₁ᴴ * D₁ * M₂ * D₂).trace := by
  have hc : ∀ X : Matrix B B ℂ, Uᴴ * (U * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hU1, Matrix.one_mul]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, hc]
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc, hU1, Matrix.mul_one]

lemma trace_diag_sandwich (M : Matrix B B ℂ) (f g : B → ℝ) :
    (Mᴴ * diagonal (fun i => (f i : ℂ)) * M * diagonal (fun i => (g i : ℂ))).trace.re
      = ∑ i, ∑ j, f i * g j * ‖M i j‖ ^ 2 := by
  have h1 : ∀ j, (Mᴴ * diagonal (fun i => (f i : ℂ)) * M * diagonal (fun i => (g i : ℂ))) j j
      = ∑ i, ((f i * g j : ℝ) : ℂ) * (star (M i j) * M i j) := by
    intro j
    rw [Matrix.mul_diagonal, Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
    push_cast; ring
  simp only [Matrix.trace, Matrix.diag_apply, h1, Complex.re_sum, Complex.re_ofReal_mul,
    re_star_mul_self]
  rw [Finset.sum_comm]

lemma rot_quad {U : Matrix B B ℂ} (hU1 : Uᴴ * U = 1) (X : Matrix B B ℂ) (f g : B → ℝ) :
    ((U * X * Uᴴ)ᴴ * (U * diagonal (fun i => (f i : ℂ)) * Uᴴ) * (U * X * Uᴴ) *
      (U * diagonal (fun i => (g i : ℂ)) * Uᴴ)).trace.re
      = ∑ i, ∑ j, f i * g j * ‖X i j‖ ^ 2 := by
  rw [trace_conj4 hU1, trace_diag_sandwich]

/-- The key "dual" inequality (transformer inequality for the geometric mean). -/
lemma DI (V : Fin d → Matrix B A ℂ) (hV : ∑ l, (V l)ᴴ * V l = 1) {S s : Matrix A A ℂ}
    (hS : S.PosSemidef) (hs : s.IsHermitian) (hss : s * s = S) (Y : Matrix B B ℂ) :
    (beta V s Y Y).re ≤
      (Yᴴ * cfc Real.sqrt (NK V S) * Y * cfc Real.sqrt (NK V S)).trace.re := by
  set T := NK V S with hTdef
  have hTpsd : T.PosSemidef := NK_psd V hS
  have hT : T.IsHermitian := hTpsd.1
  set U : Matrix B B ℂ := (hT.eigenvectorUnitary : Matrix B B ℂ) with hUdef
  have hU1 : Uᴴ * U = 1 := by
    rw [hUdef, ← Matrix.star_eq_conjTranspose, Unitary.coe_star_mul_self]
  have hU2 : U * Uᴴ = 1 := by
    rw [hUdef, ← Matrix.star_eq_conjTranspose]
    exact Unitary.mul_star_self_of_mem (hT.eigenvectorUnitary).2
  set t := hT.eigenvalues with htdef
  have ht : ∀ i, 0 ≤ t i := hTpsd.eigenvalues_nonneg
  have hTeq : T = U * diagonal (fun i => (t i : ℂ)) * Uᴴ := by
    conv_lhs => rw [hT.spectral_theorem]
    simp only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
    rfl
  have hsqrt : cfc Real.sqrt T = U * diagonal (fun i => ((Real.sqrt (t i) : ℝ) : ℂ)) * Uᴴ := by
    rw [hT.cfc_eq]
    simp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
      Matrix.star_eq_conjTranspose]
    rfl
  have hone : U * diagonal (fun _ : B => (((1 : ℝ)) : ℂ)) * Uᴴ = 1 := by
    simp only [Complex.ofReal_one]
    rw [show (diagonal fun _ : B => (1 : ℂ)) = 1 from rfl, Matrix.mul_one, hU2]
  -- the linear map in rotated coordinates
  let F : Matrix B B ℂ →ₗ[ℂ] Matrix A A ℂ :=
    (NKsL V).comp ((LinearMap.mulLeft ℂ U).comp (LinearMap.mulRight ℂ Uᴴ))
  have hF : ∀ X, F X = NKs V (U * X * Uᴴ) := by
    intro X
    simp only [F, LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
      Matrix.mul_assoc]
    rfl
  let P : B × B → Matrix A A ℂ := fun k => F (single k.1 k.2 1)
  let G : Matrix (B × B) (B × B) ℂ := fun k k' => ((P k)ᴴ * s * P k' * s).trace
  have hdecomp : ∀ X : Matrix B B ℂ, F X = ∑ k : B × B, X k.1 k.2 • P k := by
    intro X
    conv_lhs => rw [Matrix.matrix_eq_sum_single X]
    rw [map_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [map_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [show single i j (X i j) = X i j • single i j (1 : ℂ) by
      rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul]
  have hGbeta : ∀ k k' : B × B, G k k' = beta V s (U * single k.1 k.2 (1 : ℂ) * Uᴴ)
      (U * single k'.1 k'.2 (1 : ℂ) * Uᴴ) := by
    intro k k'
    show ((F (single k.1 k.2 1))ᴴ * s * F (single k'.1 k'.2 1) * s).trace = _
    rw [hF, hF]
    rfl
  have hquad : ∀ v w : B × B → ℂ, star v ⬝ᵥ (G *ᵥ w) =
      beta V s (U * Matrix.of (fun i j => v (i, j)) * Uᴴ)
        (U * Matrix.of (fun i j => w (i, j)) * Uᴴ) := by
    intro v w
    unfold beta
    rw [← hF, ← hF, hdecomp, hdecomp]
    simp only [Matrix.of_apply]
    rw [quad_expand]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
    rfl
  have hGh : G.IsHermitian := by
    refine Matrix.IsHermitian.ext (fun k k' => ?_)
    rw [hGbeta, hGbeta]
    exact beta_conj V hs _ _
  -- the rotated coordinates of Y
  set M := Uᴴ * Y * U with hMdef
  have hY : U * M * Uᴴ = Y := by
    rw [hMdef, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU2, Matrix.one_mul, Matrix.mul_assoc,
      hU2, Matrix.mul_one]
  have hl : ∀ X : Matrix B B ℂ, ((U * X * Uᴴ)ᴴ * T * (U * X * Uᴴ)).trace.re
      = ∑ i, ∑ j, t i * 1 * ‖X i j‖ ^ 2 := by
    intro X
    rw [← rot_quad hU1 X t (fun _ => 1), hone, hTeq, Matrix.mul_one]
  have hr : ∀ X : Matrix B B ℂ, ((U * X * Uᴴ)ᴴ * (U * X * Uᴴ) * T).trace.re
      = ∑ i, ∑ j, 1 * t j * ‖X i j‖ ^ 2 := by
    intro X
    rw [← rot_quad hU1 X (fun _ => 1) t, hone, hTeq, Matrix.mul_one]
  have hε : ∀ ε : ℝ, 0 < ε → (beta V s Y Y).re ≤
      ∑ k : B × B, Real.sqrt ((t k.1 + ε) * (t k.2 + ε)) * ‖M k.1 k.2‖ ^ 2 := by
    intro ε hε
    have hAL := AL G hGh (fun k => t k.1 + ε) (fun k => t k.2 + ε)
      (fun k => by linarith [ht k.1]) (fun k => by linarith [ht k.2])
      (by
        intro v w
        rw [hquad]
        have h1 := beta_ineq V hV hS hs hss (U * Matrix.of (fun i j => v (i, j)) * Uᴴ)
          (U * Matrix.of (fun i j => w (i, j)) * Uᴴ)
        rw [← hTdef, hl, hr] at h1
        simp only [Matrix.of_apply] at h1
        have e1 : ∑ i, ∑ j, t i * 1 * ‖v (i, j)‖ ^ 2 ≤ ∑ k : B × B, (t k.1 + ε) * ‖v k‖ ^ 2 := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
          nlinarith [sq_nonneg ‖v (i, j)‖]
        have e2 : ∑ i, ∑ j, 1 * t j * ‖w (i, j)‖ ^ 2 ≤ ∑ k : B × B, (t k.2 + ε) * ‖w k‖ ^ 2 := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
          nlinarith [sq_nonneg ‖w (i, j)‖]
        linarith)
      (fun k => M k.1 k.2)
    rw [hquad] at hAL
    have hMof : Matrix.of (fun i j => (fun k : B × B => M k.1 k.2) (i, j)) = M := by
      ext i j; rfl
    rw [hMof, hY] at hAL
    exact hAL
  -- pass to the limit ε → 0
  have hcont : Continuous (fun ε : ℝ =>
      ∑ k : B × B, Real.sqrt ((t k.1 + ε) * (t k.2 + ε)) * ‖M k.1 k.2‖ ^ 2) := by
    fun_prop
  have hlim := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hle := ge_of_tendsto hlim (eventually_nhdsWithin_of_forall (fun e he => hε e he))
  simp only [add_zero] at hle
  have hfin : (Yᴴ * cfc Real.sqrt T * Y * cfc Real.sqrt T).trace.re
      = ∑ k : B × B, Real.sqrt (t k.1 * t k.2) * ‖M k.1 k.2‖ ^ 2 := by
    rw [hsqrt, ← hY, rot_quad hU1, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [Real.sqrt_mul (ht i)]
  rw [hfin]
  exact hle

end DIPart

section MainPart
variable {n : Type} [Fintype n] [DecidableEq n]

lemma cfc_const_one' {M : Matrix n n ℂ} (hM : M.IsHermitian) :
    cfc (fun _ : ℝ => (1 : ℝ)) M = 1 := by
  rw [hM.cfc_eq]
  simp only [Matrix.IsHermitian.cfc]
  have : (diagonal (RCLike.ofReal ∘ (fun _ : ℝ => (1 : ℝ)) ∘ hM.eigenvalues) : Matrix n n ℂ)
      = 1 := by
    ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
  rw [this, map_one]

lemma sqrt_mul_sqrt_psd {S : Matrix n n ℂ} (hS : S.PosSemidef) :
    cfc Real.sqrt S * cfc Real.sqrt S = S := by
  rw [cfc_mul_cfc hS.1, cfc_congr_psd hS (g := fun t => t) (fun t ht => Real.mul_self_sqrt ht),
    cfc_id_eq hS.1]

lemma isq_sq_isq {S : Matrix n n ℂ} (hS : S.IsHermitian) :
    invSqrt S * cfc Real.sqrt S * invSqrt S = invSqrt S := by
  unfold invSqrt
  rw [cfc_mul_cfc hS, cfc_mul_cfc hS]
  congr 1
  funext t
  by_cases h : Real.sqrt t = 0
  · simp [h]
  · rw [inv_mul_cancel₀ h, one_mul]

lemma S_isq_S_isq {S : Matrix n n ℂ} (hS : S.PosSemidef) :
    S * invSqrt S * S * invSqrt S = S := by
  have h : cfc (fun t : ℝ => t) S * invSqrt S * cfc (fun t : ℝ => t) S * invSqrt S
      = cfc (fun t : ℝ => t) S := by
    unfold invSqrt
    rw [cfc_mul_cfc hS.1, cfc_mul_cfc hS.1, cfc_mul_cfc hS.1]
    apply cfc_congr_psd hS
    intro t ht
    rcases ht.lt_or_eq with ht' | ht'
    · have hs : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht
      have h2 : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht').ne'
      calc t * (Real.sqrt t)⁻¹ * t * (Real.sqrt t)⁻¹
          = (Real.sqrt t * Real.sqrt t) * (Real.sqrt t)⁻¹ * (Real.sqrt t * Real.sqrt t)
              * (Real.sqrt t)⁻¹ := by rw [hs]
        _ = Real.sqrt t * Real.sqrt t := by field_simp
        _ = t := hs
    · subst ht'; simp
  rw [cfc_id_eq hS.1] at h
  exact h

lemma r_mul_r {S : Matrix n n ℂ} (hS : S.PosSemidef) :
    cfc (fun t => Real.sqrt (Real.sqrt t)) S * cfc (fun t => Real.sqrt (Real.sqrt t)) S
      = cfc Real.sqrt S := by
  rw [cfc_mul_cfc hS.1]
  apply cfc_congr_psd hS
  intro t _
  exact Real.mul_self_sqrt (Real.sqrt_nonneg t)

lemma support_lemma {S A₀ : Matrix n n ℂ} (hS : S.PosSemidef) (hA : A₀.PosSemidef)
    (hSA : (S - A₀).PosSemidef) :
    cfc Real.sqrt S * invSqrt S * A₀ * (invSqrt S * cfc Real.sqrt S) = A₀ := by
  set P := cfc (fun t => Real.sqrt t * (Real.sqrt t)⁻¹) S with hPdef
  have hP1 : cfc Real.sqrt S * invSqrt S = P := by
    unfold invSqrt; rw [cfc_mul_cfc hS.1]
  have hP2 : invSqrt S * cfc Real.sqrt S = P := by
    unfold invSqrt; rw [cfc_mul_cfc hS.1, hPdef]
    congr 1; funext t; ring
  have hPh : P.IsHermitian := cfc_herm S _
  have hPS : P * S = S := by
    have h : P * cfc (fun t : ℝ => t) S = cfc (fun t : ℝ => t) S := by
      rw [hPdef, cfc_mul_cfc hS.1]
      apply cfc_congr_psd hS
      intro t ht
      rcases ht.lt_or_eq with ht' | ht'
      · rw [mul_inv_cancel₀ (Real.sqrt_pos.mpr ht').ne', one_mul]
      · subst ht'; simp
    rw [cfc_id_eq hS.1] at h; exact h
  have hSP : S * P = S := by
    have h := congrArg Matrix.conjTranspose hPS
    rw [Matrix.conjTranspose_mul, hPh.eq, hS.1.eq] at h
    exact h
  set Q := 1 - P with hQdef
  have hQh : Q.IsHermitian := Matrix.isHermitian_one.sub hPh
  have hQSQ : Q * S * Q = 0 := by
    have : Q * S * Q = S - P * S - S * P + P * S * P := by rw [hQdef]; noncomm_ring
    rw [this, hPS, hSP]; abel
  have hQAQ_psd : (Q * A₀ * Q).PosSemidef := by
    have := hA.conjTranspose_mul_mul_same Q
    rwa [hQh.eq] at this
  have hQSAQ : (Q * (S - A₀) * Q).PosSemidef := by
    have := hSA.conjTranspose_mul_mul_same Q
    rwa [hQh.eq] at this
  have hneg : Q * (S - A₀) * Q = -(Q * A₀ * Q) := by
    rw [Matrix.mul_sub Q S A₀, Matrix.sub_mul (Q * S) (Q * A₀) Q, hQSQ, zero_sub]
  have hQAQ : Q * A₀ * Q = 0 := by
    rw [← hQAQ_psd.trace_eq_zero_iff]
    have h1 := hQAQ_psd.trace_nonneg
    have h2 := hQSAQ.trace_nonneg
    rw [hneg, Matrix.trace_neg] at h2
    exact le_antisymm (neg_nonneg.mp h2) h1
  set sA := cfc Real.sqrt A₀ with hsA
  have hsAh : sA.IsHermitian := cfc_herm A₀ _
  have hsA2 : sA * sA = A₀ := sqrt_mul_sqrt_psd hA
  have hsAQ : sA * Q = 0 := by
    rw [← Matrix.conjTranspose_mul_self_eq_zero]
    rw [Matrix.conjTranspose_mul, hsAh.eq, hQh.eq, Matrix.mul_assoc, ← Matrix.mul_assoc sA,
      hsA2, ← Matrix.mul_assoc]
    exact hQAQ
  have hAQ : A₀ * Q = 0 := by rw [← hsA2, Matrix.mul_assoc, hsAQ, Matrix.mul_zero]
  have hQA : Q * A₀ = 0 := by
    have h := congrArg Matrix.conjTranspose hAQ
    rw [Matrix.conjTranspose_mul, hQh.eq, hA.1.eq, Matrix.conjTranspose_zero] at h
    exact h
  rw [hP1, hP2]
  have hPQ : P = 1 - Q := by rw [hQdef]; abel
  rw [hPQ]
  have : (1 - Q) * A₀ * (1 - Q) = A₀ - Q * A₀ - A₀ * Q + Q * A₀ * Q := by noncomm_ring
  rw [this, hQA, hAQ]; simp

/-- Variational upper bound (completing the square). -/
lemma var_upper {S A₀ X : Matrix n n ℂ} (hS : S.PosSemidef) (hA : A₀.PosSemidef)
    (hSA : (S - A₀).PosSemidef) (hX : X.IsHermitian) :
    2 * (A₀ * X).trace.re - (X * cfc Real.sqrt S * X * cfc Real.sqrt S).trace.re
      ≤ (A₀ * invSqrt S * A₀ * invSqrt S).trace.re := by
  set s := cfc Real.sqrt S with hs
  set i := invSqrt S with hi
  set r := cfc (fun t => Real.sqrt (Real.sqrt t)) S with hr
  have hrh : r.IsHermitian := cfc_herm S _
  have hrr : r * r = s := r_mul_r hS
  have hih : i.IsHermitian := cfc_herm S _
  have hAh : A₀.IsHermitian := hA.1
  set X₀ := i * A₀ * i with hX₀
  have hX₀h : X₀.IsHermitian := by
    rw [hX₀, Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hih.eq,
      hAh.eq, Matrix.mul_assoc]
  set M := X - X₀ with hM
  have hMh : M.IsHermitian := hX.sub hX₀h
  have h0 : 0 ≤ (M * s * M * s).trace.re := by
    have hK : (r * M * r)ᴴ = r * M * r := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hrh.eq, hMh.eq, Matrix.mul_assoc]
    have h1 := (RCLike.nonneg_iff.mp
      (Matrix.posSemidef_conjTranspose_mul_self (r * M * r)).trace_nonneg).1
    rw [hK] at h1
    have e : (M * s * M * s).trace = (r * M * r * (r * M * r)).trace := by
      rw [← hrr]
      rw [show M * (r * r) * M * (r * r) = (M * (r * r) * M * r) * r by
        simp only [Matrix.mul_assoc]]
      rw [Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [e]; simpa using h1
  have hsupp := support_lemma hS hA hSA
  have hF2 := isq_sq_isq hS.1
  have e1 : (X₀ * s * X * s).trace = (A₀ * X).trace := by
    have : X₀ * s * X * s = (i * A₀ * i * s * X) * s := by rw [hX₀]
    rw [this, Matrix.trace_mul_comm]
    rw [show s * (i * A₀ * i * s * X) = (s * i * A₀ * (i * s)) * X by simp only [Matrix.mul_assoc]]
    rw [hsupp]
  have e2 : (X * s * X₀ * s).trace = (X₀ * s * X * s).trace := by
    rw [show X * s * X₀ * s = (X * s) * (X₀ * s) by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm, show (X₀ * s) * (X * s) = X₀ * s * X * s by
        simp only [Matrix.mul_assoc]]
  have e3 : (X₀ * s * X₀ * s).trace = (A₀ * i * A₀ * i).trace := by
    have : X₀ * s * X₀ * s = i * (A₀ * (i * s * i) * A₀ * i * s) := by
      rw [hX₀]; simp only [Matrix.mul_assoc]
    rw [this, hF2, Matrix.trace_mul_comm]
    rw [show A₀ * i * A₀ * i * s * i = A₀ * i * A₀ * (i * s * i) by simp only [Matrix.mul_assoc],
      hF2]
  have hexp : (M * s * M * s).trace = (X * s * X * s).trace - (X * s * X₀ * s).trace
      - (X₀ * s * X * s).trace + (X₀ * s * X₀ * s).trace := by
    rw [hM]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub]
    ring
  rw [hexp, e2, e1, e3] at h0
  simp only [Complex.add_re, Complex.sub_re] at h0
  linarith

end MainPart

section Assembly
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {d : ℕ}

lemma MI (V : Fin d → Matrix B A ℂ) (hV : ∑ l, (V l)ᴴ * V l = 1) {S A₀ : Matrix A A ℂ}
    (hS : S.PosSemidef) (hA : A₀.PosSemidef) (hSA : (S - A₀).PosSemidef) :
    (NK V A₀ * invSqrt (NK V S) * NK V A₀ * invSqrt (NK V S)).trace.re ≤
      (A₀ * invSqrt S * A₀ * invSqrt S).trace.re := by
  set T := NK V S with hT
  have hTpsd : T.PosSemidef := NK_psd V hS
  set Bm := NK V A₀ with hBm
  have hBmh : Bm.IsHermitian := (NK_psd V hA).1
  set iT := invSqrt T with hiT
  have hiTh : iT.IsHermitian := cfc_herm T _
  set sT := cfc Real.sqrt T with hsT
  set Ys := iT * Bm * iT with hYs
  have hYsh : Ys.IsHermitian := by
    rw [hYs, Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hiTh.eq,
      hBmh.eq, Matrix.mul_assoc]
  set Xs := NKs V Ys with hXs
  have hXsh : Xs.IsHermitian := by
    rw [hXs, Matrix.IsHermitian, NKs_conjTranspose, hYsh.eq]
  set s := cfc Real.sqrt S with hs
  have hsh : s.IsHermitian := cfc_herm S _
  have hss : s * s = S := sqrt_mul_sqrt_psd hS
  -- (a)
  have ea1 : (Bm * iT * Bm * iT).trace = (Bm * Ys).trace := by
    rw [hYs]; simp only [Matrix.mul_assoc]
  have ea2 : (Ys * sT * Ys * sT).trace = (Bm * iT * Bm * iT).trace := by
    have hF2 := isq_sq_isq hTpsd.1
    have : Ys * sT * Ys * sT = iT * (Bm * (iT * sT * iT) * Bm * iT * sT) := by
      rw [hYs]; simp only [Matrix.mul_assoc]
    rw [this, hF2, Matrix.trace_mul_comm]
    rw [show Bm * iT * Bm * iT * sT * iT = Bm * iT * Bm * (iT * sT * iT) by
      simp only [Matrix.mul_assoc], hF2]
  -- (b)
  have hb := DI V hV hS hsh hss Ys
  rw [← hT, ← hsT, hYsh.eq] at hb
  have hbeta : beta V s Ys Ys = (Xs * s * Xs * s).trace := by
    unfold beta; rw [← hXs, hXsh.eq]
  rw [hbeta] at hb
  -- (c)
  have hc : (Bm * Ys).trace = (A₀ * Xs).trace := by
    rw [hBm, NK_trace_dual]
  -- (d)
  have hd := var_upper hS hA hSA hXsh
  rw [← hs] at hd
  have hL1 : (Bm * iT * Bm * iT).trace.re = (A₀ * Xs).trace.re := by rw [ea1, hc]
  have hL2 : (Ys * sT * Ys * sT).trace.re = (Bm * iT * Bm * iT).trace.re := by rw [ea2]
  linarith

end Assembly

section Final

lemma pgmError_eq {X ι : Type} [Fintype X] [DecidableEq X] [Fintype ι] [DecidableEq ι]
    (p : X → ℝ) (σ : X → Matrix ι ι ℂ) (hS : (HolevoCQ.avgState σ p).PosSemidef)
    (htr : (HolevoCQ.avgState σ p).trace = 1) :
    pgmError p σ = 1 - ∑ x, (((p x : ℂ) • σ x) * invSqrt (HolevoCQ.avgState σ p) *
      ((p x : ℂ) • σ x) * invSqrt (HolevoCQ.avgState σ p)).trace.re := by
  set S := HolevoCQ.avgState σ p with hSdef
  set i := invSqrt S with hi
  have hpgm : ∀ xh, pgm p σ xh = (p xh : ℂ) • (i * σ xh * i) := fun xh => rfl
  have hsum_pgm : ∑ xh, pgm p σ xh = i * S * i := by
    simp only [hpgm, hSdef, HolevoCQ.avgState, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul,
      Matrix.smul_mul]
  have e1 : ∀ x, ∑ xh, p x * (σ x * pgm p σ xh).trace.re
      = (((p x : ℂ) • σ x) * (i * S * i)).trace.re := by
    intro x
    rw [← Finset.mul_sum, ← Complex.re_sum, ← Matrix.trace_sum, ← Finset.mul_sum, hsum_pgm,
      Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  have hfull : ∑ x, ∑ xh, p x * (σ x * pgm p σ xh).trace.re = 1 := by
    simp only [e1]
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul]
    have : ∑ x, (p x : ℂ) • σ x = S := rfl
    rw [this, ← Matrix.mul_assoc, ← Matrix.mul_assoc, S_isq_S_isq hS, htr, Complex.one_re]
  have e2 : ∀ x, p x * (σ x * pgm p σ x).trace.re
      = (((p x : ℂ) • σ x) * i * ((p x : ℂ) • σ x) * i).trace.re := by
    intro x
    rw [hpgm]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_assoc,
      Complex.re_ofReal_mul]
  unfold pgmError
  simp only [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  rw [Finset.sum_sub_distrib, hfull]
  congr 1
  exact Finset.sum_congr rfl (fun x _ => e2 x)

end Final

end L10

open L10 in
theorem solution {X A B : Type} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (p : X → ℝ) (σ : X → Matrix A A ℂ) (hp : ∀ x, 0 ≤ p x)
    (hsum : ∑ x, p x = 1) (hσ : ∀ x, QAlgorithms.IsDensityMatrix (σ x)) (N : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)
    (hN : WildeQIT.EntBreaking.IsQuantumChannel N) :
    pgmError p σ ≤ pgmError p (fun x => N (σ x)) := by
  obtain ⟨d, V, hVN, hV1⟩ := (WildeQIT.EntBreaking.choi_kraus N).1.mp hN
  have hNK : ∀ Y, N Y = L10.NK V Y := by
    intro Y; rw [hVN Y]; unfold L10.NK; simp only [Matrix.mul_assoc]
  set S := HolevoCQ.avgState σ p with hSdef
  have hAx_psd : ∀ x, ((p x : ℂ) • σ x).PosSemidef := fun x =>
    (hσ x).1.smul (Complex.zero_le_real.mpr (hp x))
  have hSpsd : S.PosSemidef := by
    rw [hSdef]; unfold HolevoCQ.avgState
    exact Matrix.posSemidef_sum _ (fun x _ => hAx_psd x)
  have hStr : S.trace = 1 := by
    rw [hSdef]; unfold HolevoCQ.avgState
    rw [Matrix.trace_sum]
    simp only [Matrix.trace_smul, (hσ _).2, smul_eq_mul, mul_one]
    exact_mod_cast hsum
  have hS' : HolevoCQ.avgState (fun x => N (σ x)) p = L10.NK V S := by
    rw [← hNK, hSdef]; unfold HolevoCQ.avgState; rw [map_sum]; simp only [map_smul]
  have hSA : ∀ x, (S - (p x : ℂ) • σ x).PosSemidef := by
    intro x
    have : S - (p x : ℂ) • σ x = ∑ y ∈ Finset.univ.erase x, (p y : ℂ) • σ y := by
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ x)]; rfl
    rw [this]; exact Matrix.posSemidef_sum _ (fun y _ => hAx_psd y)
  rw [L10.pgmError_eq p σ hSpsd hStr,
    L10.pgmError_eq p (fun x => N (σ x)) (by rw [hS']; exact L10.NK_psd V hSpsd)
      (by rw [hS', ← hNK, hN.2]; exact hStr), hS']
  apply sub_le_sub_left
  apply Finset.sum_le_sum
  intro x _
  have hAx : (p x : ℂ) • N (σ x) = L10.NK V ((p x : ℂ) • σ x) := by rw [← map_smul, hNK]
  rw [hAx]
  exact L10.MI V hV1 hSpsd (hAx_psd x) (hSA x)
