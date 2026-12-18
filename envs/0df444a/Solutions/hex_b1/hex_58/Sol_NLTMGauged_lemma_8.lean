-- Prove2me | solution 1 for NLTMGauged.lemma_8
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:43:58.397485+00:00
-- url     : https://prove2.me/submissions/bf6b2852-3168-48ce-9c08-29828db1c6ef

import Mathlib
import Definitions.hex_d2.hex_0a.Def_NLTMGauged_Code
import Theorems.hex_c9.hex_f6.Thm_NLTMGauged_fact_1
import Theorems.hex_86.hex_84.Thm_NLTMGauged_lemma_7

open Matrix
open scoped ComplexOrder

namespace NLTMGauged.Aux9

open NLTMGauged

/-- The pre-inner product induced by a positive semidefinite matrix. -/
noncomputable def psdCore {n : Type} [Fintype n] (M : Matrix n n ℂ) (hM : M.PosSemidef) :
    PreInnerProductSpace.Core ℂ (n → ℂ) where
  inner x y := (M *ᵥ y) ⬝ᵥ star x
  conj_inner_symm x y := by
    rw [dotProduct_comm, star_dotProduct, starRingEnd_apply, star_star,
      star_mulVec, dotProduct_comm (M *ᵥ y), dotProduct_mulVec, hM.isHermitian.eq]
  re_inner_nonneg x := dotProduct_comm _ (star x) ▸ hM.re_dotProduct_nonneg x
  add_left := by simp only [star_add, dotProduct_add, forall_const]
  smul_left _ _ _ := by rw [← smul_eq_mul, ← dotProduct_smul, starRingEnd_apply, ← star_smul]

/-- Cauchy–Schwarz for a positive semidefinite matrix. -/
theorem cs_psd {n : Type} [Fintype n] (M : Matrix n n ℂ) (hM : M.PosSemidef) (v w : n → ℂ) :
    ‖star v ⬝ᵥ (M *ᵥ w)‖ ^ 2 ≤ (star v ⬝ᵥ (M *ᵥ v)).re * (star w ⬝ᵥ (M *ᵥ w)).re := by
  have h := @InnerProductSpace.Core.inner_mul_inner_self_le ℂ (n → ℂ) _ _ _ (psdCore M hM) v w
  have hsym := (psdCore M hM).conj_inner_symm w v
  change ‖(M *ᵥ w) ⬝ᵥ star v‖ * ‖(M *ᵥ v) ⬝ᵥ star w‖ ≤
    RCLike.re ((M *ᵥ v) ⬝ᵥ star v) * RCLike.re ((M *ᵥ w) ⬝ᵥ star w) at h
  change (starRingEnd ℂ) ((M *ᵥ w) ⬝ᵥ star v) = (M *ᵥ v) ⬝ᵥ star w at hsym
  rw [← hsym, Complex.norm_conj, dotProduct_comm (M *ᵥ w), dotProduct_comm (M *ᵥ v),
    dotProduct_comm (M *ᵥ w)] at h
  rw [sq]
  exact h

theorem re_dot_self {n : Type} [Fintype n] (v : n → ℂ) :
    (star v ⬝ᵥ v).re = ∑ i, ‖v i‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

theorem re_dot_self_nonneg {n : Type} [Fintype n] (v : n → ℂ) : 0 ≤ (star v ⬝ᵥ v).re := by
  rw [re_dot_self]; positivity

theorem dot_self_eq_zero {n : Type} [Fintype n] (v : n → ℂ) (h : (star v ⬝ᵥ v).re = 0) :
    v = 0 := by
  rw [re_dot_self] at h
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).mp h
  funext i
  have hi := this i (Finset.mem_univ i)
  simpa using hi

/-- The quadratic form is controlled by the operator norm. -/
theorem quad_le_opNorm {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (y : n → ℂ) :
    ‖star y ⬝ᵥ (A *ᵥ y)‖ ≤ opNorm A * (star y ⬝ᵥ y).re := by
  set Y : EuclideanSpace ℂ n := WithLp.toLp 2 y with hY
  have h1 : star y ⬝ᵥ (A *ᵥ y) = inner ℂ Y (Matrix.toEuclideanCLM (𝕜 := ℂ) A Y) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rfl
  have h2 : (star y ⬝ᵥ y).re = ‖Y‖ ^ 2 := by
    rw [re_dot_self, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  rw [h1, h2]
  calc ‖inner ℂ Y (Matrix.toEuclideanCLM (𝕜 := ℂ) A Y)‖
      ≤ ‖Y‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A Y‖ := norm_inner_le_norm _ _
    _ ≤ ‖Y‖ * (‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ * ‖Y‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ = opNorm A * ‖Y‖ ^ 2 := by unfold opNorm; ring

/-- Two subspaces meeting trivially have dimensions adding to at most the ambient dimension. -/
theorem finrank_add_le_of_inf {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (A C : Submodule ℂ V) (h : ∀ x ∈ A, x ∈ C → x = 0) :
    Module.finrank ℂ A + Module.finrank ℂ C ≤ Module.finrank ℂ V := by
  have hinf : A ⊓ C = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    exact h x (Submodule.mem_inf.mp hx).1 (Submodule.mem_inf.mp hx).2
  have := Submodule.finrank_sup_add_finrank_inf_eq A C
  rw [hinf, finrank_bot, add_zero] at this
  rw [← this]
  exact Submodule.finrank_le _

/-- A dot-orthonormal family is linearly independent. -/
theorem linIndep_of_orthonormal {n J : Type} [Fintype n] [Fintype J] [DecidableEq J]
    (v : J → n → ℂ) (hv : ∀ j j', star (v j) ⬝ᵥ v j' = if j = j' then 1 else 0) :
    LinearIndependent ℂ v := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have := congrArg (fun w => star (v j) ⬝ᵥ w) hc
  simp only [dotProduct_sum, dotProduct_smul, hv, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, dotProduct_zero] at this
  exact this

/-- Quadratic forms of a combination of a dot-orthonormal eigenfamily. -/
theorem quad_expand {n J : Type} [Fintype n] [Fintype J] [DecidableEq J] (M : Matrix n n ℂ)
    (v : J → n → ℂ) (hv : ∀ j j', star (v j) ⬝ᵥ v j' = if j = j' then 1 else 0)
    (μ : J → ℝ) (hM : ∀ j, M *ᵥ v j = (μ j : ℂ) • v j) (c : J → ℂ) :
    star (∑ j, c j • v j) ⬝ᵥ (M *ᵥ ∑ j, c j • v j) =
        ∑ j, (μ j : ℂ) * (star (c j) * c j) ∧
      star (∑ j, c j • v j) ⬝ᵥ (∑ j, c j • v j) = ∑ j, star (c j) * c j := by
  have hMx : M *ᵥ ∑ j, c j • v j = ∑ j, (c j * μ j) • v j := by
    rw [Matrix.mulVec_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Matrix.mulVec_smul, hM j, smul_smul]
  have hstar : star (∑ j, c j • v j) = ∑ j, star (c j) • star (v j) := by
    rw [star_sum]
    simp only [star_smul]
  constructor
  · rw [hMx, hstar, sum_dotProduct]
    apply Finset.sum_congr rfl
    intro j _
    rw [smul_dotProduct, dotProduct_sum]
    simp only [dotProduct_smul, hv, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
    ring
  · rw [hstar, sum_dotProduct]
    apply Finset.sum_congr rfl
    intro j _
    rw [smul_dotProduct, dotProduct_sum]
    simp only [dotProduct_smul, hv, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]

/-- On the span of eigenvectors with eigenvalues `> a` the form exceeds `a`. -/
theorem quad_gt {n J : Type} [Fintype n] [Fintype J] [DecidableEq J] (M : Matrix n n ℂ)
    (v : J → n → ℂ) (hv : ∀ j j', star (v j) ⬝ᵥ v j' = if j = j' then 1 else 0)
    (μ : J → ℝ) (hM : ∀ j, M *ᵥ v j = (μ j : ℂ) • v j) (a : ℝ) (hμ : ∀ j, a < μ j)
    (x : n → ℂ) (hx : x ∈ Submodule.span ℂ (Set.range v)) (hx0 : x ≠ 0) :
    a * (star x ⬝ᵥ x).re < (star x ⬝ᵥ (M *ᵥ x)).re := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hx
  obtain ⟨h1, h2⟩ := quad_expand M v hv μ hM c
  rw [h1, h2]
  have hc : ∃ j, c j ≠ 0 := by
    by_contra hall
    push_neg at hall
    apply hx0
    simp [hall]
  obtain ⟨j0, hj0⟩ := hc
  have e : ∀ j, star (c j) * c j = ((Complex.normSq (c j) : ℝ) : ℂ) := by
    intro j
    rw [Complex.star_def, mul_comm, Complex.mul_conj]
  simp only [e, Complex.re_sum, ← Complex.ofReal_mul, Complex.ofReal_re, Finset.mul_sum]
  apply Finset.sum_lt_sum
  · intro j _
    exact mul_le_mul_of_nonneg_right (hμ j).le (Complex.normSq_nonneg _)
  · exact ⟨j0, Finset.mem_univ _, mul_lt_mul_of_pos_right (hμ j0) (Complex.normSq_pos.mpr hj0)⟩

/-- On the span of eigenvectors with eigenvalues `≤ a` the form is at most `a`. -/
theorem quad_le {n J : Type} [Fintype n] [Fintype J] [DecidableEq J] (M : Matrix n n ℂ)
    (v : J → n → ℂ) (hv : ∀ j j', star (v j) ⬝ᵥ v j' = if j = j' then 1 else 0)
    (μ : J → ℝ) (hM : ∀ j, M *ᵥ v j = (μ j : ℂ) • v j) (a : ℝ) (hμ : ∀ j, μ j ≤ a)
    (x : n → ℂ) (hx : x ∈ Submodule.span ℂ (Set.range v)) :
    (star x ⬝ᵥ (M *ᵥ x)).re ≤ a * (star x ⬝ᵥ x).re := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hx
  obtain ⟨h1, h2⟩ := quad_expand M v hv μ hM c
  rw [h1, h2]
  have e : ∀ j, star (c j) * c j = ((Complex.normSq (c j) : ℝ) : ℂ) := by
    intro j
    rw [Complex.star_def, mul_comm, Complex.mul_conj]
  simp only [e, Complex.re_sum, ← Complex.ofReal_mul, Complex.ofReal_re, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  exact mul_le_mul_of_nonneg_right (hμ j) (Complex.normSq_nonneg _)

section KronEig

variable {K : ℕ} {G : Type} [Fintype G] [DecidableEq G] {B : Matrix G G ℂ}

/-- The eigenvectors `e_k ⊗ b_i` of `I_K ⊗ B`. -/
noncomputable def kv (hB : B.IsHermitian) (j : Fin K × G) : Fin K × G → ℂ :=
  fun p => if p.1 = j.1 then (hB.eigenvectorBasis j.2).ofLp p.2 else 0

theorem kv_orth (hB : B.IsHermitian) (j j' : Fin K × G) :
    star (kv hB j) ⬝ᵥ kv hB j' = if j = j' then 1 else 0 := by
  have hb := (orthonormal_iff_ite.mp hB.eigenvectorBasis.orthonormal) j.2 j'.2
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at hb
  have key : star (kv hB j) ⬝ᵥ kv hB j' = (if j.1 = j'.1 then 1 else 0) *
      (star (hB.eigenvectorBasis j.2).ofLp ⬝ᵥ (hB.eigenvectorBasis j'.2).ofLp) := by
    simp only [dotProduct, kv, Pi.star_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single j.1]
    · by_cases h1 : j.1 = j'.1
      · simp [h1]
      · simp [h1, Ne.symm h1]
    · intro k _ hk
      simp [hk]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [key, hb]
  by_cases h1 : j.1 = j'.1 <;> by_cases h2 : j.2 = j'.2 <;> simp [h1, h2, Prod.ext_iff]

theorem kv_eig (hB : B.IsHermitian) (j : Fin K × G) :
    (Matrix.kronecker (1 : Matrix (Fin K) (Fin K) ℂ) B) *ᵥ kv hB j =
      ((hB.eigenvalues j.2 : ℝ) : ℂ) • kv hB j := by
  have hbB := hB.mulVec_eigenvectorBasis j.2
  funext p
  obtain ⟨k, l⟩ := p
  have hl := congrFun hbB l
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply] at hl
  have e : ∀ x x1, (Matrix.kronecker (1 : Matrix (Fin K) (Fin K) ℂ) B) (k, l) (x, x1) =
      (1 : Matrix (Fin K) (Fin K) ℂ) k x * B l x1 := fun x x1 => Matrix.kronecker_apply _ _ _ _ _ _
  change ∑ p : Fin K × G, Matrix.kronecker (1 : Matrix (Fin K) (Fin K) ℂ) B (k, l) p *
      kv hB j p = ((hB.eigenvalues j.2 : ℝ) : ℂ) * kv hB j (k, l)
  rw [Fintype.sum_prod_type]
  simp only [e, Matrix.one_apply, kv]
  by_cases hk : k = j.1
  · subst hk
    rw [Finset.sum_eq_single j.1]
    · simp only [if_true, one_mul]
      rw [hl, Complex.real_smul]
    · intro x _ hx
      simp [Ne.symm hx]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · simp [hk]

end KronEig

theorem dot_adj {m n : Type} [Fintype m] [Fintype n] (A : Matrix m n ℂ) (u : n → ℂ)
    (v : m → ℂ) : star (A *ᵥ u) ⬝ᵥ v = star u ⬝ᵥ (Aᴴ *ᵥ v) := by
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec]

theorem mat_ext_mulVec {m n : Type} [Fintype n] [DecidableEq n] (A B : Matrix m n ℂ)
    (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B := by
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa [Matrix.mulVec_single] using this

theorem main9 {ι : Type} [Fintype ι] [DecidableEq ι] (P Q F : Matrix ι ι ℂ)
    (hP : IsOrthProj P) (hQ : IsOrthProj Q)
    (a : ℝ) (ha0 : 0 < a) (ha : a < 1 / 2) (hFP : opNorm (F - P) ≤ a)
    (K : ℕ) {G : Type} [Fintype G] [DecidableEq G] (hdiv : ¬ K ∣ P.rank)
    (B : Matrix G G ℂ) (hB : B.IsHermitian)
    (U : Matrix ι (Fin K × G) ℂ) (hU : Uᴴ * U = 1) (hQU : Q * U = U) (hUUQ : U * Uᴴ * Q = Q)
    (hcomp : Uᴴ * (Q * F * Q) * U = Matrix.kronecker (1 : Matrix (Fin K) (Fin K) ℂ) B) :
    1 - 2 * a ≤ opNorm (P * (1 - Q) * P) := by
  by_contra hcon
  push_neg at hcon
  set M := Matrix.kronecker (1 : Matrix (Fin K) (Fin K) ℂ) B with hM
  have hPP : P * P = P := hP.1
  have hPh : Pᴴ = P := hP.2.eq
  have hQQ : Q * Q = Q := hQ.1
  have hQh : Qᴴ = Q := hQ.2.eq
  have hUQ : Uᴴ * Q = Uᴴ := by
    have := congrArg Matrix.conjTranspose hQU
    rwa [Matrix.conjTranspose_mul, hQh] at this
  have hMF : M = Uᴴ * F * U := by
    rw [← hcomp]
    calc Uᴴ * (Q * F * Q) * U = (Uᴴ * Q) * F * (Q * U) := by simp only [Matrix.mul_assoc]
      _ = Uᴴ * F * U := by rw [hUQ, hQU]
  have hUUh : (U * Uᴴ)ᴴ = U * Uᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  -- quadratic forms transported by `Uᴴ`
  have hz1 : ∀ x : ι → ℂ, star (Uᴴ *ᵥ (Q *ᵥ x)) ⬝ᵥ (Uᴴ *ᵥ (Q *ᵥ x)) =
      star (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x) := by
    intro x
    rw [dot_adj, Matrix.conjTranspose_conjTranspose, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      hUUQ]
  have hz2 : ∀ x : ι → ℂ, star (Uᴴ *ᵥ (Q *ᵥ x)) ⬝ᵥ (M *ᵥ (Uᴴ *ᵥ (Q *ᵥ x))) =
      star (Q *ᵥ x) ⬝ᵥ (F *ᵥ (Q *ᵥ x)) := by
    intro x
    obtain ⟨y, hy⟩ : ∃ y, y = Q *ᵥ x := ⟨_, rfl⟩
    have hUUy : (U * Uᴴ) *ᵥ y = y := by rw [hy, Matrix.mulVec_mulVec, hUUQ]
    rw [← hy]
    have h1 : M *ᵥ (Uᴴ *ᵥ y) = Uᴴ *ᵥ (F *ᵥ y) := by
      rw [hMF, Matrix.mulVec_mulVec, show Uᴴ * F * U * Uᴴ = (Uᴴ * F) * (U * Uᴴ) by
        simp only [Matrix.mul_assoc], ← Matrix.mulVec_mulVec, hUUy, ← Matrix.mulVec_mulVec]
    calc star (Uᴴ *ᵥ y) ⬝ᵥ (M *ᵥ (Uᴴ *ᵥ y)) = star (Uᴴ *ᵥ y) ⬝ᵥ (Uᴴ *ᵥ (F *ᵥ y)) := by rw [h1]
      _ = star y ⬝ᵥ ((U * Uᴴ) *ᵥ (F *ᵥ y)) := by
          rw [dot_adj Uᴴ y, Matrix.conjTranspose_conjTranspose, Matrix.mulVec_mulVec]
      _ = star ((U * Uᴴ)ᴴ *ᵥ y) ⬝ᵥ (F *ᵥ y) := by
          rw [dot_adj (U * Uᴴ)ᴴ y, Matrix.conjTranspose_conjTranspose]
      _ = star y ⬝ᵥ (F *ᵥ y) := by rw [hUUh, hUUy]
  -- Steps A/B: on the range of `P`, `Q` keeps more than `2a` of the norm and `F` exceeds `a`
  have hPdotG : ∀ x z : ι → ℂ, P *ᵥ x = x → star x ⬝ᵥ (P *ᵥ z) = star x ⬝ᵥ z := by
    intro x z hPx
    rw [← hPh, ← dot_adj, hPx]
  have hPyG : ∀ v : ι → ℂ, star v ⬝ᵥ (P *ᵥ v) = star (P *ᵥ v) ⬝ᵥ (P *ᵥ v) := by
    intro v
    rw [dot_adj P v (P *ᵥ v), hPh, Matrix.mulVec_mulVec, hPP]
  have hRB : ∀ x ∈ LinearMap.range P.mulVecLin, x ≠ 0 →
      0 < (star (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x)).re ∧
        a * (star (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x)).re < (star (Q *ᵥ x) ⬝ᵥ (F *ᵥ (Q *ᵥ x))).re := by
    intro x hx hx0
    have hPx : P *ᵥ x = x := by
      obtain ⟨y0, rfl⟩ := hx
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hPP]
    have hPdot : ∀ z, star x ⬝ᵥ (P *ᵥ z) = star x ⬝ᵥ z := fun z => hPdotG x z hPx
    have hn2pos : 0 < (star x ⬝ᵥ x).re := by
      rcases (re_dot_self_nonneg x).lt_or_eq with h | h
      · exact h
      · exact absurd (dot_self_eq_zero x h.symm) hx0
    have hQdot : star (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x) = star x ⬝ᵥ (Q *ᵥ x) := by
      rw [dot_adj Q x (Q *ᵥ x), hQh, Matrix.mulVec_mulVec, hQQ]
    have hleak : (star x ⬝ᵥ x).re - (star (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x)).re <
        (1 - 2 * a) * (star x ⬝ᵥ x).re := by
      have h1 := quad_le_opNorm (P * (1 - Q) * P) x
      have h2 : (P * (1 - Q) * P) *ᵥ x = x - P *ᵥ (Q *ᵥ x) := by
        rw [← Matrix.mulVec_mulVec, hPx, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec,
          Matrix.one_mulVec, Matrix.mulVec_sub, hPx]
      rw [h2, dotProduct_sub, hPdot, ← hQdot] at h1
      have h3 : (star x ⬝ᵥ x - star (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x)).re ≤
          ‖star x ⬝ᵥ x - star (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x)‖ := Complex.re_le_norm _
      rw [Complex.sub_re] at h3
      have h4 : opNorm (P * (1 - Q) * P) * (star x ⬝ᵥ x).re < (1 - 2 * a) * (star x ⬝ᵥ x).re :=
        mul_lt_mul_of_pos_right hcon hn2pos
      linarith
    obtain ⟨y, hy⟩ : ∃ y, y = Q *ᵥ x := ⟨_, rfl⟩
    rw [← hy] at hQdot hleak ⊢
    set n2 := (star x ⬝ᵥ x).re with hn2
    set t := (star y ⬝ᵥ y).re with ht
    have htpos : 2 * a * n2 < t := by linarith
    have ht0 : 0 < t := lt_trans (by positivity) htpos
    refine ⟨ht0, ?_⟩
    have hR : t ^ 2 ≤ n2 * (star (P *ᵥ y) ⬝ᵥ (P *ᵥ y)).re := by
      have hcs := cs_psd (1 : Matrix ι ι ℂ) Matrix.PosSemidef.one x (P *ᵥ y)
      simp only [Matrix.one_mulVec] at hcs
      rw [hPdot, ← hQdot] at hcs
      have h1 : t ≤ ‖star y ⬝ᵥ y‖ := Complex.re_le_norm _
      calc t ^ 2 ≤ ‖star y ⬝ᵥ y‖ ^ 2 := pow_le_pow_left₀ ht0.le h1 2
        _ ≤ _ := hcs
    have hFy : (star y ⬝ᵥ (F *ᵥ y)).re = (star y ⬝ᵥ (P *ᵥ y)).re +
        (star y ⬝ᵥ ((F - P) *ᵥ y)).re := by
      rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]
      ring
    have hFP' : -(a * t) ≤ (star y ⬝ᵥ ((F - P) *ᵥ y)).re := by
      have h1 := quad_le_opNorm (F - P) y
      have h2 : -(star y ⬝ᵥ ((F - P) *ᵥ y)).re ≤ ‖star y ⬝ᵥ ((F - P) *ᵥ y)‖ := by
        rw [← Complex.neg_re]
        exact (Complex.re_le_norm _).trans (by rw [norm_neg])
      have h3 : opNorm (F - P) * t ≤ a * t := mul_le_mul_of_nonneg_right hFP ht0.le
      rw [← ht] at h1
      linarith
    rw [hFy, hPyG]
    set R := (star (P *ᵥ y) ⬝ᵥ (P *ᵥ y)).re with hRdef
    have hR2 : 2 * a * t < R := by
      by_contra hle
      push_neg at hle
      have : n2 * R ≤ n2 * (2 * a * t) := mul_le_mul_of_nonneg_left hle hn2pos.le
      nlinarith
    linarith
  -- Step D: `rank P ≤ #{eigenvalues of B ⊗ 1 above a}`
  set Rp := LinearMap.range P.mulVecLin with hRp
  set f : Rp →ₗ[ℂ] (Fin K × G → ℂ) := (Uᴴ * Q).mulVecLin ∘ₗ Rp.subtype with hf
  have hfinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    rw [Submodule.mem_bot]
    by_contra hx0
    have hx0' : (x : ι → ℂ) ≠ 0 := fun h => hx0 (Subtype.ext h)
    obtain ⟨hpos, _⟩ := hRB x x.2 hx0'
    have hz : Uᴴ *ᵥ (Q *ᵥ (x : ι → ℂ)) = 0 := by
      have : f x = (Uᴴ * Q) *ᵥ (x : ι → ℂ) := rfl
      rw [Matrix.mulVec_mulVec, ← this, hx]
    have := hz1 x
    rw [hz, star_zero, zero_dotProduct] at this
    rw [← this] at hpos
    simp at hpos
  have horthK : ∀ j j' : Fin K × G, star (kv hB j) ⬝ᵥ kv hB j' = if j = j' then 1 else 0 :=
    kv_orth hB
  set Cs := Submodule.span ℂ (Set.range (fun j : {j : Fin K × G // ¬ a < hB.eigenvalues j.2} =>
    kv hB j.1)) with hCs
  set Ws := Submodule.span ℂ (Set.range (fun j : {j : Fin K × G // a < hB.eigenvalues j.2} =>
    kv hB j.1)) with hWs
  have hli := linIndep_of_orthonormal (kv hB) horthK
  have hCdim : Module.finrank ℂ Cs = Fintype.card {j : Fin K × G // ¬ a < hB.eigenvalues j.2} :=
    finrank_span_eq_card (hli.comp Subtype.val Subtype.val_injective)
  have hWdim : Module.finrank ℂ Ws = Fintype.card {j : Fin K × G // a < hB.eigenvalues j.2} :=
    finrank_span_eq_card (hli.comp Subtype.val Subtype.val_injective)
  have hsubC : ∀ j j' : {j : Fin K × G // ¬ a < hB.eigenvalues j.2},
      star (kv hB j.1) ⬝ᵥ kv hB j'.1 = if j = j' then 1 else 0 := by
    intro j j'
    rw [horthK]
    simp only [Subtype.ext_iff]
  have hsubW : ∀ j j' : {j : Fin K × G // a < hB.eigenvalues j.2},
      star (kv hB j.1) ⬝ᵥ kv hB j'.1 = if j = j' then 1 else 0 := by
    intro j j'
    rw [horthK]
    simp only [Subtype.ext_iff]
  have hD : P.rank + Fintype.card {j : Fin K × G // ¬ a < hB.eigenvalues j.2} ≤ K * Fintype.card G := by
    have h1 := finrank_add_le_of_inf (LinearMap.range f) Cs (by
      intro z hz hzC
      obtain ⟨x, rfl⟩ := hz
      by_contra hne
      have hx0 : (x : ι → ℂ) ≠ 0 := by
        intro h
        apply hne
        have : x = 0 := Subtype.ext h
        rw [this, map_zero]
      obtain ⟨_, hgt⟩ := hRB x x.2 hx0
      have hfx : f x = Uᴴ *ᵥ (Q *ᵥ (x : ι → ℂ)) := by
        show (Uᴴ * Q) *ᵥ (x : ι → ℂ) = _
        rw [Matrix.mulVec_mulVec]
      have hle := quad_le M (fun j : {j : Fin K × G // ¬ a < hB.eigenvalues j.2} => kv hB j.1)
        hsubC (fun j => hB.eigenvalues j.1.2) (fun j => kv_eig hB j.1) a
        (fun j => not_lt.mp j.2) (f x) hzC
      rw [hfx, hz1, hz2] at hle
      linarith)
    rw [LinearMap.finrank_range_of_inj hfinj, hCdim] at h1
    have hrk : Module.finrank ℂ Rp = P.rank := rfl
    rw [hrk, Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin] at h1
    exact h1
  -- Step E: `#{eigenvalues above a} ≤ rank P`
  have hUinj : Function.Injective U.mulVecLin := by
    intro w w' h
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply] at h
    have := congrArg (fun v => Uᴴ *ᵥ v) h
    simp only [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec] at this
    exact this
  have hE : Fintype.card {j : Fin K × G // a < hB.eigenvalues j.2} +
      Module.finrank ℂ (LinearMap.ker P.mulVecLin) ≤ Fintype.card ι := by
    have h1 := finrank_add_le_of_inf (Ws.map U.mulVecLin) (LinearMap.ker P.mulVecLin) (by
      intro y hy hyK
      obtain ⟨w, hw, rfl⟩ := hy
      simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hyK
      rw [Matrix.mulVecLin_apply]
      by_contra hne
      have hw0 : w ≠ 0 := by
        intro h; apply hne; rw [h, Matrix.mulVec_zero]
      have hgt := quad_gt M (fun j : {j : Fin K × G // a < hB.eigenvalues j.2} => kv hB j.1)
        hsubW (fun j => hB.eigenvalues j.1.2) (fun j => kv_eig hB j.1) a (fun j => j.2) w hw hw0
      have e1 : star w ⬝ᵥ (M *ᵥ w) = star (U *ᵥ w) ⬝ᵥ (F *ᵥ (U *ᵥ w)) := by
        rw [hMF, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dot_adj]
      have e2 : star w ⬝ᵥ w = star (U *ᵥ w) ⬝ᵥ (U *ᵥ w) := by
        rw [dot_adj, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
      set y := U *ᵥ w with hy
      have hFy : (star y ⬝ᵥ (F *ᵥ y)).re = (star y ⬝ᵥ ((F - P) *ᵥ y)).re := by
        rw [Matrix.sub_mulVec, dotProduct_sub, hyK, dotProduct_zero, sub_zero]
      have h2 := quad_le_opNorm (F - P) y
      have h3 : (star y ⬝ᵥ ((F - P) *ᵥ y)).re ≤ ‖star y ⬝ᵥ ((F - P) *ᵥ y)‖ := Complex.re_le_norm _
      have h4 : opNorm (F - P) * (star y ⬝ᵥ y).re ≤ a * (star y ⬝ᵥ y).re :=
        mul_le_mul_of_nonneg_right hFP (re_dot_self_nonneg y)
      rw [e1, e2] at hgt
      linarith)
    rw [(Submodule.equivMapOfInjective _ hUinj Ws).finrank_eq.symm, hWdim,
      Module.finrank_fintype_fun_eq_card] at h1
    exact h1
  have hrn := LinearMap.finrank_range_add_finrank_ker P.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at hrn
  have hrk : Module.finrank ℂ (LinearMap.range P.mulVecLin) = P.rank := rfl
  rw [hrk] at hrn
  have hcompl := Fintype.card_subtype_compl (fun j : Fin K × G => a < hB.eigenvalues j.2)
  have hle := Fintype.card_subtype_le (fun j : Fin K × G => a < hB.eigenvalues j.2)
  rw [Fintype.card_prod, Fintype.card_fin] at hcompl hle
  have heq : P.rank = Fintype.card {j : Fin K × G // a < hB.eigenvalues j.2} := by
    have h1 : Fintype.card {j : Fin K × G // ¬ a < hB.eigenvalues j.2} =
        K * Fintype.card G - Fintype.card {j : Fin K × G // a < hB.eigenvalues j.2} := hcompl
    omega
  have hcard : Fintype.card {j : Fin K × G // a < hB.eigenvalues j.2} =
      K * Fintype.card {i : G // a < hB.eigenvalues i} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    rw [show (Finset.univ.filter fun j : Fin K × G => a < hB.eigenvalues j.2) =
        (Finset.univ : Finset (Fin K)) ×ˢ (Finset.univ.filter fun i => a < hB.eigenvalues i) by
      ext ⟨k, i⟩
      simp]
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
  exact hdiv ⟨_, heq.trans hcard⟩

end NLTMGauged.Aux9

namespace NLTMGauged.Aux8

open NLTMGauged

section Supp

variable {V : Type} [Fintype V] [DecidableEq V]

/-- An elementwise form of "supported within `R`". -/
def Loc (O : QOp V) (R : Finset V) : Prop :=
  (∀ x y : V → Fin 2, (∃ v, v ∉ R ∧ x v ≠ y v) → O x y = 0) ∧
  (∀ x y x' y' : V → Fin 2, (∀ v ∈ R, x v = x' v) → (∀ v ∈ R, y v = y' v) →
     (∀ v, v ∉ R → x v = y v) → (∀ v, v ∉ R → x' v = y' v) → O x y = O x' y')

theorem supp_iff (O : QOp V) (R : Finset V) :
    SupportedOn (d := fun _ : V => 2) O R ↔ Loc O R := by
  constructor
  · rintro ⟨A, rfl⟩
    constructor
    · rintro x y ⟨v, hv, hne⟩
      simp only [embedOp, Matrix.of_apply]
      rw [if_neg]
      intro h
      exact hne (h v hv)
    · intro x y x' y' hx hy h1 h2
      simp only [embedOp, Matrix.of_apply]
      rw [if_pos h1, if_pos h2]
      congr 1
      · funext ⟨v, hv⟩; exact hx v hv
      · funext ⟨v, hv⟩; exact hy v hv
  · rintro ⟨h1, h2⟩
    let ext : (∀ v : R, Fin ((fun _ : V => 2) v)) → V → Fin 2 :=
      fun a v => if h : v ∈ R then a ⟨v, h⟩ else 0
    refine ⟨fun a b => O (ext a) (ext b), ?_⟩
    ext x y
    simp only [embedOp, Matrix.of_apply]
    split_ifs with h
    · apply h2
      · intro v hv; simp [ext, hv]
      · intro v hv; simp [ext, hv]
      · exact h
      · intro v hv; simp [ext, hv]
    · push_neg at h
      obtain ⟨v, hv, hne⟩ := h
      exact h1 x y ⟨v, hv, hne⟩

theorem loc_univ (O : QOp V) : Loc O Finset.univ := by
  constructor
  · rintro x y ⟨v, hv, _⟩
    exact absurd (Finset.mem_univ v) hv
  · intro x y x' y' hx hy _ _
    have e1 : x = x' := funext fun v => hx v (Finset.mem_univ v)
    have e2 : y = y' := funext fun v => hy v (Finset.mem_univ v)
    rw [e1, e2]

theorem loc_mono {O : QOp V} {R R' : Finset V} (h : Loc O R) (hRR : R ⊆ R') : Loc O R' := by
  obtain ⟨h1, h2⟩ := h
  constructor
  · rintro x y ⟨v, hv, hne⟩
    exact h1 x y ⟨v, fun hvR => hv (hRR hvR), hne⟩
  · intro x y x' y' hx hy hxy hxy'
    by_cases hc : ∃ v, v ∉ R ∧ x v ≠ y v
    · obtain ⟨v, hv, hne⟩ := hc
      have hvR' : v ∈ R' := by
        by_contra hvR'
        exact hne (hxy v hvR')
      rw [h1 x y ⟨v, hv, hne⟩, h1 x' y' ⟨v, hv, by rw [← hx v hvR', ← hy v hvR']; exact hne⟩]
    · push_neg at hc
      apply h2 x y x' y' (fun v hv => hx v (hRR hv)) (fun v hv => hy v (hRR hv)) hc
      intro v hv
      by_cases hvR' : v ∈ R'
      · rw [← hx v hvR', ← hy v hvR']; exact hc v hv
      · exact hxy' v hvR'

theorem loc_inter {O : QOp V} {R₁ R₂ : Finset V} (h₁ : Loc O R₁) (h₂ : Loc O R₂) :
    Loc O (R₁ ∩ R₂) := by
  constructor
  · rintro x y ⟨v, hv, hne⟩
    rw [Finset.mem_inter, not_and_or] at hv
    rcases hv with hv | hv
    · exact h₁.1 x y ⟨v, hv, hne⟩
    · exact h₂.1 x y ⟨v, hv, hne⟩
  · intro x y x' y' hx hy hxy hxy'
    -- intermediate pair: agree with `(x, y)` on `R₂`, with `(x', y')` off `R₂`
    let x'' : V → Fin 2 := fun v => if v ∈ R₂ then x v else x' v
    let y'' : V → Fin 2 := fun v => if v ∈ R₂ then y v else y' v
    have hxy2 : ∀ v, v ∉ R₂ → x v = y v := fun v hv =>
      hxy v (fun h => hv (Finset.mem_inter.mp h).2)
    have hxy2' : ∀ v, v ∉ R₂ → x' v = y' v := fun v hv =>
      hxy' v (fun h => hv (Finset.mem_inter.mp h).2)
    have hxy1' : ∀ v, v ∉ R₁ → x' v = y' v := fun v hv =>
      hxy' v (fun h => hv (Finset.mem_inter.mp h).1)
    have e1 : O x y = O x'' y'' := by
      apply h₂.2 x y x'' y''
      · intro v hv; simp [x'', hv]
      · intro v hv; simp [y'', hv]
      · exact hxy2
      · intro v hv; simp [x'', y'', hv, hxy2' v hv]
    have e2 : O x'' y'' = O x' y' := by
      apply h₁.2 x'' y'' x' y'
      · intro v hv
        by_cases hv2 : v ∈ R₂
        · simp only [x'', hv2, if_true]; exact hx v (Finset.mem_inter.mpr ⟨hv, hv2⟩)
        · simp [x'', hv2]
      · intro v hv
        by_cases hv2 : v ∈ R₂
        · simp only [y'', hv2, if_true]; exact hy v (Finset.mem_inter.mpr ⟨hv, hv2⟩)
        · simp [y'', hv2]
      · intro v hv
        by_cases hv2 : v ∈ R₂
        · simp only [x'', y'', hv2, if_true]
          exact hxy v (fun h => hv (Finset.mem_inter.mp h).1)
        · simp only [x'', y'', hv2, if_false]; exact hxy2' v hv2
      · exact hxy1'
    rw [e1, e2]

theorem loc_conjTranspose {O : QOp V} {R : Finset V} (h : Loc O R) : Loc Oᴴ R := by
  constructor
  · rintro x y ⟨v, hv, hne⟩
    rw [Matrix.conjTranspose_apply, h.1 y x ⟨v, hv, Ne.symm hne⟩, star_zero]
  · intro x y x' y' hx hy hxy hxy'
    rw [Matrix.conjTranspose_apply, Matrix.conjTranspose_apply,
      h.2 y x y' x' hy hx (fun v hv => (hxy v hv).symm) (fun v hv => (hxy' v hv).symm)]

theorem loc_eq {E : QOp V} {R : Finset V} (h : Loc E R) {x z x' z' : V → Fin 2}
    (hx : ∀ v ∈ R, x v = x' v) (hz : ∀ v ∈ R, z v = z' v)
    (hiff : ∀ v, v ∉ R → (x v = z v ↔ x' v = z' v)) : E x z = E x' z' := by
  by_cases hc : ∃ v, v ∉ R ∧ x v ≠ z v
  · obtain ⟨v, hv, hne⟩ := hc
    rw [h.1 x z ⟨v, hv, hne⟩, h.1 x' z' ⟨v, hv, fun he => hne ((hiff v hv).mpr he)⟩]
  · push_neg at hc
    exact h.2 x z x' z' hx hz hc (fun v hv => (hiff v hv).mp (hc v hv))

theorem loc_mul {E F : QOp V} {R R' : Finset V} (hE : Loc E R) (hF : Loc F R') :
    Loc (E * F) (R ∪ R') := by
  constructor
  · rintro x y ⟨v, hv, hne⟩
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro z _
    rw [Finset.mem_union, not_or] at hv
    by_cases hxz : x v = z v
    · have : z v ≠ y v := by rw [← hxz]; exact hne
      rw [hF.1 z y ⟨v, hv.2, this⟩, mul_zero]
    · rw [hE.1 x z ⟨v, hv.1, hxz⟩, zero_mul]
  · intro x y x' y' hx hy hxy hxy'
    rw [Matrix.mul_apply, Matrix.mul_apply]
    set U := R ∪ R' with hU
    let φ : (V → Fin 2) → (V → Fin 2) := fun z v =>
      if v ∈ U then z v else Equiv.swap (x v) (x' v) (z v)
    have hinv : Function.Involutive φ := by
      intro z
      funext v
      by_cases hv : v ∈ U
      · simp [φ, hv]
      · simp [φ, hv, Equiv.swap_apply_self]
    have hterm : ∀ z, E x z * F z y = E x' (φ z) * F (φ z) y' := by
      intro z
      have hswap : ∀ v, v ∉ U → (x v = z v ↔ x' v = φ z v) := by
        intro v hv
        simp only [φ, hv, if_false]
        constructor
        · intro h; rw [← h, Equiv.swap_apply_left]
        · intro h
          have := congrArg (Equiv.swap (x v) (x' v)) h
          rw [Equiv.swap_apply_right, Equiv.swap_apply_self] at this
          exact this
      congr 1
      · apply loc_eq hE
        · intro v hv; exact hx v (Finset.mem_union_left _ hv)
        · intro v hv
          have hvU : v ∈ U := Finset.mem_union_left R' hv
          simp [φ, hvU]
        · intro v hv
          by_cases hvU : v ∈ U
          · simp only [φ, hvU, if_true]
            rw [hx v hvU]
          · exact hswap v hvU
      · apply loc_eq hF
        · intro v hv
          have hvU : v ∈ U := Finset.mem_union_right R hv
          simp [φ, hvU]
        · intro v hv; exact hy v (Finset.mem_union_right _ hv)
        · intro v hv
          by_cases hvU : v ∈ U
          · simp only [φ, hvU, if_true]
            rw [hy v hvU]
          · rw [← hxy v hvU, ← hxy' v hvU]
            constructor
            · intro h; exact ((hswap v hvU).mp h.symm).symm
            · intro h; exact ((hswap v hvU).mpr h.symm).symm
    rw [Finset.sum_congr rfl (fun z _ => hterm z)]
    exact Equiv.sum_comp (hinv.toPerm φ) (fun z => E x' z * F z y')

theorem opSupport_subset {O : QOp V} {R : Finset V} (h : Loc O R) :
    opSupport (d := fun _ : V => 2) O ⊆ R := by
  intro v hv
  by_contra hvR
  simp only [opSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hv
  apply hv
  rw [supp_iff]
  apply loc_mono h
  intro w hw
  rw [Finset.mem_erase]
  exact ⟨fun h' => hvR (h' ▸ hw), Finset.mem_univ w⟩

theorem loc_zero (R : Finset V) : Loc (0 : QOp V) R :=
  ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl⟩

theorem loc_add {A B : QOp V} {R : Finset V} (hA : Loc A R) (hB : Loc B R) : Loc (A + B) R := by
  constructor
  · intro x y h
    rw [Matrix.add_apply, hA.1 x y h, hB.1 x y h, add_zero]
  · intro x y x' y' h1 h2 h3 h4
    rw [Matrix.add_apply, Matrix.add_apply, hA.2 x y x' y' h1 h2 h3 h4, hB.2 x y x' y' h1 h2 h3 h4]

theorem loc_smul {A : QOp V} {R : Finset V} (c : ℂ) (hA : Loc A R) : Loc (c • A) R := by
  constructor
  · intro x y h
    rw [Matrix.smul_apply, hA.1 x y h, smul_zero]
  · intro x y x' y' h1 h2 h3 h4
    rw [Matrix.smul_apply, Matrix.smul_apply, hA.2 x y x' y' h1 h2 h3 h4]

theorem loc_sub {A B : QOp V} {R : Finset V} (hA : Loc A R) (hB : Loc B R) : Loc (A - B) R := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ B]
  exact loc_add hA (loc_smul _ hB)

theorem loc_sum {J : Type} (s : Finset J) (A : J → QOp V) {R : Finset V}
    (h : ∀ j ∈ s, Loc (A j) R) : Loc (∑ j ∈ s, A j) R := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact loc_zero R
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact loc_add (h j (Finset.mem_insert_self j s))
      (ih (fun j' hj' => h j' (Finset.mem_insert_of_mem hj')))

end Supp

section Proj

theorem mat_ext_mulVec' {m k : Type} [Fintype k] [DecidableEq k] (A B : Matrix m k ℂ)
    (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B := by
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa [Matrix.mulVec_single] using this

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The projector onto `C` fixes `C` and is Hermitian. -/
theorem projOnto_fix (C : Submodule ℂ (V → ℂ)) (c : V → ℂ) (hc : c ∈ C) :
    projOnto C *ᵥ c = c := by
  set L : (V → ℂ) →ₗ[ℂ] EuclideanSpace ℂ V :=
    (WithLp.linearEquiv 2 ℂ (V → ℂ)).symm.toLinearMap with hL
  set K := C.map L with hK
  have h1 : Matrix.toEuclideanCLM (𝕜 := ℂ) (projOnto C) = K.starProjection := by
    simp only [projOnto]
    exact StarAlgEquiv.apply_symm_apply _ _
  have h2 : K.starProjection (WithLp.toLp 2 c) = WithLp.toLp 2 c := by
    rw [Submodule.starProjection_eq_self_iff, hK, Submodule.mem_map]
    exact ⟨c, hc, rfl⟩
  have h3 := congrArg WithLp.ofLp h2
  rw [← h1, Matrix.ofLp_toEuclideanCLM] at h3
  exact h3

theorem projOnto_herm (C : Submodule ℂ (V → ℂ)) : (projOnto C)ᴴ = projOnto C := by
  set L : (V → ℂ) →ₗ[ℂ] EuclideanSpace ℂ V :=
    (WithLp.linearEquiv 2 ℂ (V → ℂ)).symm.toLinearMap with hL
  set K := C.map L with hK
  have h1 : Matrix.toEuclideanCLM (𝕜 := ℂ) (projOnto C) = K.starProjection := by
    simp only [projOnto]
    exact StarAlgEquiv.apply_symm_apply _ _
  have h2 : Matrix.toEuclideanCLM (𝕜 := ℂ) (projOnto C)ᴴ =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (projOnto C) := by
    rw [← Matrix.star_eq_conjTranspose, map_star, h1]
    exact isSelfAdjoint_starProjection K
  exact (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := V)).injective h2


theorem projOnto_mem' (S : Submodule ℂ (V → ℂ)) (z : V → ℂ) : projOnto S *ᵥ z ∈ S := by
  set L : (V → ℂ) →ₗ[ℂ] EuclideanSpace ℂ V :=
    (WithLp.linearEquiv 2 ℂ (V → ℂ)).symm.toLinearMap with hL
  set K := S.map L with hK
  have h1 : Matrix.toEuclideanCLM (𝕜 := ℂ) (projOnto S) = K.starProjection := by
    simp only [projOnto]
    exact StarAlgEquiv.apply_symm_apply _ _
  have h2 : K.starProjection (WithLp.toLp 2 z) ∈ K := Submodule.starProjection_apply_mem K _
  obtain ⟨y, hy, hy'⟩ := Submodule.mem_map.mp h2
  have h3 : projOnto S *ᵥ z = (K.starProjection (WithLp.toLp 2 z)).ofLp := by
    rw [← h1, Matrix.ofLp_toEuclideanCLM]
  rw [h3, ← hy']
  exact hy

theorem projOnto_idem (S : Submodule ℂ (V → ℂ)) : projOnto S * projOnto S = projOnto S := by
  apply mat_ext_mulVec'
  intro z
  rw [← Matrix.mulVec_mulVec, projOnto_fix S _ (projOnto_mem' S z)]

theorem projOnto_rank (S : Submodule ℂ (V → ℂ)) : (projOnto S).rank = Module.finrank ℂ S := by
  have h : LinearMap.range (projOnto S).mulVecLin = S := by
    apply le_antisymm
    · rintro y ⟨z, rfl⟩
      rw [Matrix.mulVecLin_apply]
      exact projOnto_mem' S z
    · intro y hy
      exact ⟨y, by rw [Matrix.mulVecLin_apply, projOnto_fix S y hy]⟩
  unfold Matrix.rank
  rw [h]

end Proj

section Blocks

variable {n dA : ℕ}

/-- The `(α, β)` block of an operator on qubits ⊗ auxiliary system. -/
def blk (Y : Matrix ((Fin n → Fin 2) × Fin dA) ((Fin n → Fin 2) × Fin dA) ℂ) (α β : Fin dA) :
    QOp (Fin n) := Matrix.of fun x y => Y (x, α) (y, β)

def BlockLoc (Y : Matrix ((Fin n → Fin 2) × Fin dA) ((Fin n → Fin 2) × Fin dA) ℂ)
    (R : Finset (Fin n)) : Prop :=
  ∀ α β, Loc (blk Y α β) R

theorem blockLoc_of_supp {Y : Matrix ((Fin n → Fin 2) × Fin dA) ((Fin n → Fin 2) × Fin dA) ℂ}
    {R : Finset (Fin n)} (h : SupportedWithAux Y R) : BlockLoc Y R := by
  obtain ⟨A, rfl⟩ := h
  intro α β
  constructor
  · rintro x y ⟨v, hv, hne⟩
    simp only [blk, Matrix.of_apply]
    rw [if_neg]
    intro h
    exact hne (h v hv)
  · intro x y x' y' hx hy h1 h2
    simp only [blk, Matrix.of_apply]
    rw [if_pos h1, if_pos h2]
    congr 1
    · exact Prod.ext (funext fun v => hx v v.2) rfl
    · exact Prod.ext (funext fun v => hy v v.2) rfl

theorem blockLoc_one : BlockLoc (1 : Matrix ((Fin n → Fin 2) × Fin dA)
    ((Fin n → Fin 2) × Fin dA) ℂ) ∅ := by
  intro α β
  constructor
  · rintro x y ⟨v, _, hne⟩
    simp only [blk, Matrix.of_apply, Matrix.one_apply]
    rw [if_neg]
    intro h
    exact hne (by rw [(Prod.mk.inj h).1])
  · intro x y x' y' _ _ hxy hxy'
    have e1 : x = y := funext fun v => hxy v (Finset.notMem_empty v)
    have e2 : x' = y' := funext fun v => hxy' v (Finset.notMem_empty v)
    simp only [blk, Matrix.of_apply, Matrix.one_apply, e1, e2, Prod.mk.injEq, true_and]

theorem blockLoc_mono {Y : Matrix ((Fin n → Fin 2) × Fin dA) ((Fin n → Fin 2) × Fin dA) ℂ}
    {R R' : Finset (Fin n)} (h : BlockLoc Y R) (hRR : R ⊆ R') : BlockLoc Y R' :=
  fun α β => loc_mono (h α β) hRR

theorem blockLoc_sub {Y Z : Matrix ((Fin n → Fin 2) × Fin dA) ((Fin n → Fin 2) × Fin dA) ℂ}
    {R : Finset (Fin n)} (hY : BlockLoc Y R) (hZ : BlockLoc Z R) : BlockLoc (Y - Z) R := by
  intro α β
  have : blk (Y - Z) α β = blk Y α β - blk Z α β := by
    ext x y; simp [blk]
  rw [this]
  exact loc_sub (hY α β) (hZ α β)

theorem blk_mul (Y Z : Matrix ((Fin n → Fin 2) × Fin dA) ((Fin n → Fin 2) × Fin dA) ℂ)
    (α β : Fin dA) : blk (Y * Z) α β = ∑ γ, blk Y α γ * blk Z γ β := by
  ext x y
  simp only [blk, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]
  rw [Finset.sum_comm]

theorem blockLoc_mul {Y Z : Matrix ((Fin n → Fin 2) × Fin dA) ((Fin n → Fin 2) × Fin dA) ℂ}
    {R R' : Finset (Fin n)} (hY : BlockLoc Y R) (hZ : BlockLoc Z R') :
    BlockLoc (Y * Z) (R ∪ R') := by
  intro α β
  rw [blk_mul]
  exact loc_sum _ _ (fun γ _ => loc_mul (hY α γ) (hZ γ β))

theorem U_entry {K g' : ℕ} (W : Matrix (Fin n → Fin 2) (Fin K × Fin g') ℂ)
    (Y : Matrix ((Fin n → Fin 2) × Fin dA) ((Fin n → Fin 2) × Fin dA) ℂ)
    (i : Fin K) (r : Fin g') (α : Fin dA) (j : Fin K) (r' : Fin g') (β : Fin dA) :
    ((Matrix.of fun (p : (Fin n → Fin 2) × Fin dA) (q : Fin K × (Fin g' × Fin dA)) =>
        if p.2 = q.2.2 then W p.1 (q.1, q.2.1) else 0)ᴴ * Y *
      (Matrix.of fun (p : (Fin n → Fin 2) × Fin dA) (q : Fin K × (Fin g' × Fin dA)) =>
        if p.2 = q.2.2 then W p.1 (q.1, q.2.1) else 0)) (i, (r, α)) (j, (r', β)) =
      (Wᴴ * blk Y α β * W) (i, r) (j, r') := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, blk,
    Fintype.sum_prod_type, apply_ite star, star_zero, ite_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

end Blocks

theorem aeval_herm {ι : Type} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℂ) (hH : H.IsHermitian)
    (p : Polynomial ℝ) : (Polynomial.aeval H p).IsHermitian := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | monomial k c =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_pow, hH.eq]

theorem main8 (a : ℝ) (ha0 : 0 < a) (ha : a < 1 / 2) :
    ∃ ca : ℝ, 0 < ca ∧
      ∀ (n : ℕ) (C : Submodule ℂ ((Fin n → Fin 2) → ℂ)) (dA t s w : ℕ)
        (g : Fin s → Matrix ((Fin n → Fin 2) × Fin dA) ((Fin n → Fin 2) × Fin dA) ℂ),
        C ≠ ⊥ → t ≤ n → (∀ j, IsOrthProj (g j)) → (∀ j j', g j * g j' = g j' * g j) →
        (∀ j, ∃ R : Finset (Fin n), R.card ≤ w ∧ SupportedWithAux (g j) R) →
        matKer (∑ j, g j) ≠ ⊥ →
        opNorm (projOnto (matKer (∑ j, g j)) *
            (1 - Matrix.kronecker (projOnto (errorSpace C t)) (1 : Matrix (Fin dA) (Fin dA) ℂ)) *
            projOnto (matKer (∑ j, g j))) < 1 - 2 * a →
        ENNReal.ofReal (2 * t + ca * w * Real.sqrt (max 1 s)) <
          ((codeDistance C : ℕ∞) : ENNReal) →
        Module.finrank ℂ C ∣ Module.finrank ℂ (matKer (∑ j, g j)) := by
  have hlog : 0 < Real.log (2 / a) := Real.log_pos (by rw [lt_div_iff₀ ha0]; linarith)
  refine ⟨Real.log (2 / a) / 2 + 1, by positivity, ?_⟩
  intro n C dA t s w g hC ht hgp hcomm hsupp _hker hleak hdist
  classical
  set K := Module.finrank ℂ C with hK
  -- the support budget
  set D := ⌈Real.sqrt s / 2 * Real.log (2 / a)⌉₊ with hD
  have hbud : ((2 * t + D * w : ℕ) : ℕ∞) < codeDistance C := by
    have hDle : (D : ℝ) < Real.sqrt s / 2 * Real.log (2 / a) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hsq1 : Real.sqrt s ≤ Real.sqrt (max 1 s) := Real.sqrt_le_sqrt (le_max_right _ _)
    have hsq2 : 1 ≤ Real.sqrt (max 1 s) :=
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (max 1 s) := Real.sqrt_le_sqrt (le_max_left _ _)
    have hw0 : (0 : ℝ) ≤ w := Nat.cast_nonneg w
    have hDb : (D : ℝ) ≤ (Real.log (2 / a) / 2 + 1) * Real.sqrt (max 1 s) := by
      nlinarith [Real.sqrt_nonneg (s : ℝ)]
    have hreal : ((2 * t + D * w : ℕ) : ℝ) ≤
        2 * t + (Real.log (2 / a) / 2 + 1) * w * Real.sqrt (max 1 s) := by
      push_cast
      nlinarith
    have h1 : (((2 * t + D * w : ℕ) : ℕ∞) : ENNReal) < ((codeDistance C : ℕ∞) : ENNReal) := by
      calc (((2 * t + D * w : ℕ) : ℕ∞) : ENNReal) = ENNReal.ofReal ((2 * t + D * w : ℕ) : ℝ) := by
            rw [ENNReal.ofReal_natCast]
            rfl
        _ ≤ ENNReal.ofReal (2 * t + (Real.log (2 / a) / 2 + 1) * w * Real.sqrt (max 1 s)) :=
            ENNReal.ofReal_le_ofReal hreal
        _ < _ := hdist
    exact ENat.toENNReal_lt.mp h1
  have hd2 : ((2 * t : ℕ) : ℕ∞) < codeDistance C :=
    lt_of_le_of_lt (by exact_mod_cast (Nat.le_add_right _ _)) hbud
  obtain ⟨g', W, hWW, hWr, hWO⟩ := NLTMGauged.lemma_7 n C hC t ht hd2
  -- Fact 1 for the projectors `1 - g_j`
  set Pr : Fin s → Matrix ((Fin n → Fin 2) × Fin dA) ((Fin n → Fin 2) × Fin dA) ℂ :=
    fun j => 1 - g j with hPr
  have hPrproj : ∀ j, IsOrthProj (Pr j) := by
    intro j
    constructor
    · simp only [hPr]
      rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, (hgp j).1]
      abel
    · simp only [hPr]
      unfold Matrix.IsHermitian
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, (hgp j).2.eq]
  have hPrcomm : ∀ j j', Pr j * Pr j' = Pr j' * Pr j := by
    intro j j'
    simp only [hPr, sub_mul, mul_sub, one_mul, mul_one]
    rw [hcomm j j']
    abel
  obtain ⟨f, _hfdeg, _hf0, hfnorm, hfspan⟩ := NLTMGauged.fact_1 s Pr hPrproj hPrcomm a ha0 ha
  have hsumPr : ∑ j, (1 - Pr j) = ∑ j, g j := by simp [hPr]
  rw [hsumPr] at hfnorm hfspan
  set H := ∑ j, g j with hH
  set F := Polynomial.aeval H f with hF
  set P := projOnto (matKer H) with hP
  set PE := projOnto (errorSpace C t) with hPE
  set Q := Matrix.kronecker PE (1 : Matrix (Fin dA) (Fin dA) ℂ) with hQ
  have hQent : ∀ x α y γ, Q (x, α) (y, γ) = PE x y * (1 : Matrix (Fin dA) (Fin dA) ℂ) α γ :=
    fun _ _ _ _ => Matrix.kronecker_apply _ _ _ _ _ _
  set U : Matrix ((Fin n → Fin 2) × Fin dA) (Fin K × (Fin g' × Fin dA)) ℂ :=
    Matrix.of fun p q => if p.2 = q.2.2 then W p.1 (q.1, q.2.1) else 0 with hU
  -- `U` is an isometry
  have hUU : Uᴴ * U = 1 := by
    rw [show Uᴴ * U = Uᴴ * (1 : Matrix ((Fin n → Fin 2) × Fin dA) ((Fin n → Fin 2) × Fin dA) ℂ) * U
      by rw [Matrix.mul_one]]
    ext ⟨i, r, α⟩ ⟨j, r', β⟩
    rw [hU, U_entry]
    have hb1 : blk (1 : Matrix ((Fin n → Fin 2) × Fin dA) ((Fin n → Fin 2) × Fin dA) ℂ) α β =
        if α = β then 1 else 0 := by
      ext x y
      by_cases h : α = β
      · subst h; simp [blk, Matrix.one_apply]
      · simp [blk, Matrix.one_apply, h]
    rw [hb1]
    by_cases h : α = β
    · subst h
      simp only [if_true, Matrix.mul_one, hWW]
      simp [Matrix.one_apply, Prod.ext_iff]
    · simp [h, Matrix.one_apply, Prod.ext_iff]
  -- `QU = U`
  have hPW : PE * W = W := by
    ext x p
    have hcol : (fun y => W y p) ∈ errorSpace C t := by
      rw [← hWr]
      refine ⟨Pi.single p 1, ?_⟩
      rw [Matrix.toLin'_apply]
      ext y
      simp [Matrix.mulVec_single]
    have := congrFun (projOnto_fix (errorSpace C t) _ hcol) x
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
  have hQU : Q * U = U := by
    ext ⟨x, α⟩ ⟨i, r, β⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [hQent, hU, Matrix.of_apply, Matrix.one_apply]
    have hinner : ∀ y, (∑ γ : Fin dA, PE x y * (if α = γ then 1 else 0) *
        (if γ = β then W y (i, r) else 0)) = if α = β then PE x y * W y (i, r) else 0 := by
      intro y
      rw [Finset.sum_eq_single α]
      · by_cases h : α = β <;> simp [h]
      · intro γ _ hγ
        simp [Ne.symm hγ]
      · intro h'; exact absurd (Finset.mem_univ α) h'
    rw [Finset.sum_congr rfl (fun y _ => hinner y)]
    by_cases h : α = β
    · simp only [h, if_true]
      have := congrFun (congrFun hPW x) (i, r)
      rw [Matrix.mul_apply] at this
      exact this
    · simp [h]
  -- `UUᴴQ = Q`
  have hWWP : W * Wᴴ * PE = PE := by
    apply mat_ext_mulVec'
    intro z
    have hz : PE *ᵥ z ∈ matRange W := by rw [hWr]; exact projOnto_mem' _ z
    obtain ⟨b, hb⟩ := hz
    rw [Matrix.toLin'_apply] at hb
    rw [← Matrix.mulVec_mulVec, ← hb, Matrix.mulVec_mulVec, Matrix.mul_assoc, hWW, Matrix.mul_one]
  have hUUt : U * Uᴴ = Matrix.kronecker (W * Wᴴ) (1 : Matrix (Fin dA) (Fin dA) ℂ) := by
    ext ⟨x, α⟩ ⟨y, β⟩
    have e : Matrix.kronecker (W * Wᴴ) (1 : Matrix (Fin dA) (Fin dA) ℂ) (x, α) (y, β) =
        (W * Wᴴ) x y * (1 : Matrix (Fin dA) (Fin dA) ℂ) α β := Matrix.kronecker_apply _ _ _ _ _ _
    rw [e, Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [hU, Matrix.conjTranspose_apply, Matrix.of_apply, Fintype.sum_prod_type,
      Matrix.one_apply]
    by_cases h : α = β
    · subst h
      simp only [if_true, mul_one]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.sum_eq_single α]
      · simp
      · intro γ _ hγ
        simp [Ne.symm hγ]
      · intro h'; exact absurd (Finset.mem_univ α) h'
    · simp only [h, if_false, mul_zero]
      apply Finset.sum_eq_zero
      intro i _
      apply Finset.sum_eq_zero
      intro r _
      apply Finset.sum_eq_zero
      intro γ _
      by_cases hγ : α = γ
      · subst hγ
        simp [h, Ne.symm h]
      · simp [hγ]
  have hUUQ : U * Uᴴ * Q = Q := by
    have e : Matrix.kronecker (W * Wᴴ) (1 : Matrix (Fin dA) (Fin dA) ℂ) *
        Matrix.kronecker PE (1 : Matrix (Fin dA) (Fin dA) ℂ) =
        Matrix.kronecker (W * Wᴴ * PE) ((1 : Matrix (Fin dA) (Fin dA) ℂ) * 1) :=
      (Matrix.mul_kronecker_mul _ _ _ _).symm
    rw [hUUt, hQ, e, hWWP, Matrix.mul_one]
  -- block structure of products of the projectors
  choose Rj hRj using hsupp
  have hBLPr : ∀ j, BlockLoc (Pr j) (Rj j) := fun j =>
    blockLoc_sub (blockLoc_mono blockLoc_one (Finset.empty_subset _)) (blockLoc_of_supp (hRj j).2)
  have hBLprod : ∀ l : List (Fin s), ∃ R : Finset (Fin n), R.card ≤ w * l.length ∧
      BlockLoc ((l.map Pr).prod) R := by
    intro l
    induction l with
    | nil => exact ⟨∅, by simp, by simpa using blockLoc_one⟩
    | cons j l ih =>
      obtain ⟨R, hRc, hRl⟩ := ih
      refine ⟨Rj j ∪ R, ?_, ?_⟩
      · have h1 := Finset.card_union_le (Rj j) R
        have h2 := (hRj j).1
        simp only [List.length_cons]
        nlinarith
      · simp only [List.map_cons, List.prod_cons]
        exact blockLoc_mul (hBLPr j) hRl
  have hgen : ∀ Y ∈ Submodule.span ℂ {X | ∃ l : List (Fin s), l.length ≤ D ∧ X = (l.map Pr).prod},
      ∃ B' : Matrix (Fin g' × Fin dA) (Fin g' × Fin dA) ℂ,
        Uᴴ * Y * U = Matrix.kronecker (1 : Matrix (Fin K) (Fin K) ℂ) B' := by
    intro Y hY
    induction hY using Submodule.span_induction with
    | mem Y hY =>
      obtain ⟨l, hl, rfl⟩ := hY
      obtain ⟨R, hRc, hRl⟩ := hBLprod l
      have hblk : ∀ α β, ∃ B : Matrix (Fin g') (Fin g') ℂ,
          Wᴴ * blk ((l.map Pr).prod) α β * W = Matrix.kronecker (1 : Matrix (Fin K) (Fin K) ℂ) B := by
        intro α β
        apply hWO
        have hsub := opSupport_subset (hRl α β)
        have hc : (opSupport (d := fun _ : Fin n => 2) (blk ((l.map Pr).prod) α β)).card ≤ D * w := by
          calc _ ≤ R.card := Finset.card_le_card hsub
            _ ≤ w * l.length := hRc
            _ ≤ w * D := Nat.mul_le_mul_left _ hl
            _ = D * w := mul_comm _ _
        exact lt_of_le_of_lt (by exact_mod_cast (show 2 * t + _ ≤ 2 * t + D * w by omega)) hbud
      choose Bf hBf using hblk
      refine ⟨Matrix.of fun p q => Bf p.2 q.2 p.1 q.1, ?_⟩
      ext ⟨i, r, α⟩ ⟨j, r', β⟩
      have e1 : Matrix.kronecker (1 : Matrix (Fin K) (Fin K) ℂ)
          (Matrix.of fun (p q : Fin g' × Fin dA) => Bf p.2 q.2 p.1 q.1) (i, (r, α)) (j, (r', β)) =
          (1 : Matrix (Fin K) (Fin K) ℂ) i j * Bf α β r r' := Matrix.kronecker_apply _ _ _ _ _ _
      have e2 : Matrix.kronecker (1 : Matrix (Fin K) (Fin K) ℂ) (Bf α β) (i, r) (j, r') =
          (1 : Matrix (Fin K) (Fin K) ℂ) i j * Bf α β r r' := Matrix.kronecker_apply _ _ _ _ _ _
      rw [e1, hU, U_entry, hBf α β, e2]
    | zero =>
      exact ⟨0, by rw [Matrix.mul_zero, Matrix.zero_mul]; exact (Matrix.kronecker_zero _).symm⟩
    | add Y Y' _ _ h1 h2 =>
      obtain ⟨B1, hB1⟩ := h1
      obtain ⟨B2, hB2⟩ := h2
      exact ⟨B1 + B2, by
        rw [Matrix.mul_add, Matrix.add_mul, hB1, hB2]
        exact (Matrix.kronecker_add _ _ _).symm⟩
    | smul c Y _ h =>
      obtain ⟨B1, hB1⟩ := h
      exact ⟨c • B1, by
        rw [Matrix.mul_smul, Matrix.smul_mul, hB1]
        exact (Matrix.kronecker_smul _ _ _).symm⟩
  obtain ⟨B', hB'⟩ := hgen F hfspan
  -- Hermiticity
  have hHherm : H.IsHermitian := by
    unfold Matrix.IsHermitian
    rw [hH, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl (fun j _ => (hgp j).2.eq)
  have hFherm : F.IsHermitian := aeval_herm H hHherm f
  have hKpos : 0 < K := Nat.pos_of_ne_zero (fun h => hC (Submodule.finrank_eq_zero.mp h))
  have hB'herm : B'.IsHermitian := by
    have hk : (Matrix.kronecker (1 : Matrix (Fin K) (Fin K) ℂ) B')ᴴ =
        Matrix.kronecker (1 : Matrix (Fin K) (Fin K) ℂ) B' := by
      rw [← hB', Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hFherm.eq, Matrix.mul_assoc]
    ext p q
    have := congrFun (congrFun hk (⟨0, hKpos⟩, p)) (⟨0, hKpos⟩, q)
    rw [Matrix.conjTranspose_apply] at this
    have e1 : Matrix.kronecker (1 : Matrix (Fin K) (Fin K) ℂ) B' (⟨0, hKpos⟩, q) (⟨0, hKpos⟩, p) =
        (1 : Matrix (Fin K) (Fin K) ℂ) ⟨0, hKpos⟩ ⟨0, hKpos⟩ * B' q p := Matrix.kronecker_apply _ _ _ _ _ _
    have e2 : Matrix.kronecker (1 : Matrix (Fin K) (Fin K) ℂ) B' (⟨0, hKpos⟩, p) (⟨0, hKpos⟩, q) =
        (1 : Matrix (Fin K) (Fin K) ℂ) ⟨0, hKpos⟩ ⟨0, hKpos⟩ * B' p q := Matrix.kronecker_apply _ _ _ _ _ _
    rw [e1, e2, Matrix.one_apply_eq, one_mul, one_mul] at this
    rw [Matrix.conjTranspose_apply]
    exact this
  have hQproj : IsOrthProj Q := by
    constructor
    · have e : Matrix.kronecker PE (1 : Matrix (Fin dA) (Fin dA) ℂ) *
          Matrix.kronecker PE (1 : Matrix (Fin dA) (Fin dA) ℂ) =
          Matrix.kronecker (PE * PE) ((1 : Matrix (Fin dA) (Fin dA) ℂ) * 1) :=
        (Matrix.mul_kronecker_mul _ _ _ _).symm
      rw [hQ, e, hPE, projOnto_idem, Matrix.mul_one]
    · unfold Matrix.IsHermitian
      have e : (Matrix.kronecker PE (1 : Matrix (Fin dA) (Fin dA) ℂ))ᴴ =
          Matrix.kronecker PEᴴ (1 : Matrix (Fin dA) (Fin dA) ℂ)ᴴ :=
        Matrix.conjTranspose_kronecker _ _
      rw [hQ, e, hPE, projOnto_herm, Matrix.conjTranspose_one]
  have hPproj : IsOrthProj P := ⟨projOnto_idem _, projOnto_herm _⟩
  have hUQ : Uᴴ * Q = Uᴴ := by
    have := congrArg Matrix.conjTranspose hQU
    rwa [Matrix.conjTranspose_mul, hQproj.2.eq] at this
  have hcomp : Uᴴ * (Q * F * Q) * U = Matrix.kronecker (1 : Matrix (Fin K) (Fin K) ℂ) B' := by
    calc Uᴴ * (Q * F * Q) * U = (Uᴴ * Q) * F * (Q * U) := by simp only [Matrix.mul_assoc]
      _ = Uᴴ * F * U := by rw [hUQ, hQU]
      _ = _ := hB'
  by_contra hndiv
  have hrank : P.rank = Module.finrank ℂ (matKer H) := projOnto_rank _
  have hndiv' : ¬ K ∣ P.rank := by rw [hrank]; exact hndiv
  have := NLTMGauged.Aux9.main9 P Q F hPproj hQproj a ha0 ha hfnorm K hndiv' B' hB'herm U hUU hQU
    hUUQ hcomp
  linarith

end NLTMGauged.Aux8

open NLTMGauged

theorem solution (a : ℝ) (ha0 : 0 < a) (ha : a < 1 / 2) :
    ∃ ca : ℝ, 0 < ca ∧
      ∀ (n : ℕ) (C : Submodule ℂ ((Fin n → Fin 2) → ℂ)) (dA t s w : ℕ)
        (g : Fin s → Matrix ((Fin n → Fin 2) × Fin dA) ((Fin n → Fin 2) × Fin dA) ℂ),
        C ≠ ⊥ → t ≤ n → (∀ j, IsOrthProj (g j)) → (∀ j j', g j * g j' = g j' * g j) →
        (∀ j, ∃ R : Finset (Fin n), R.card ≤ w ∧ SupportedWithAux (g j) R) →
        matKer (∑ j, g j) ≠ ⊥ →
        opNorm (projOnto (matKer (∑ j, g j)) *
            (1 - Matrix.kronecker (projOnto (errorSpace C t)) (1 : Matrix (Fin dA) (Fin dA) ℂ)) *
            projOnto (matKer (∑ j, g j))) < 1 - 2 * a →
        ENNReal.ofReal (2 * t + ca * w * Real.sqrt (max 1 s)) < ((codeDistance C : ℕ∞) : ENNReal) →
        Module.finrank ℂ C ∣ Module.finrank ℂ (matKer (∑ j, g j)) :=
  NLTMGauged.Aux8.main8 a ha0 ha
