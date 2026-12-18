-- Prove2me | solution 1 for QaryBPQM.lemma_9
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:42:35.510883+00:00
-- url     : https://prove2.me/submissions/c45fc978-37b1-4432-9a31-de42e3826dfc

import Mathlib
import Definitions.hex_16.hex_a0.Def_QaryBPQM_Basic
import Definitions.hex_d9.hex_f9.Def_QaryBPQM_Measures
import Theorems.hex_c4.hex_1f.Thm_QaryBPQM_lemma_7

open QaryBPQM
open Finset
open scoped Kronecker Matrix InnerProductSpace ComplexConjugate MatrixOrder ComplexOrder

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace L9

section general

variable {n : Type} [Fintype n] [DecidableEq n]

/-- The rank-one matrix `|u⟩⟨v|`. -/
noncomputable def kb (u v : EuclideanSpace ℂ n) : Matrix n n ℂ := fun i j => u i * conj (v j)

lemma kb_mul_kb (u v w z : EuclideanSpace ℂ n) : kb u v * kb w z = ⟪v, w⟫_ℂ • kb u z := by
  ext i j
  simp only [kb, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, PiLp.inner_apply,
    RCLike.inner_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  ring

lemma kb_psd (u : EuclideanSpace ℂ n) : (kb u u).PosSemidef := by
  have := Matrix.posSemidef_vecMulVec_self_star (WithLp.ofLp u)
  convert this using 1
  ext i j
  simp [kb, Matrix.vecMulVec_apply]

lemma trace_kb (u : EuclideanSpace ℂ n) : (kb u u).trace = ⟪u, u⟫_ℂ := by
  simp only [Matrix.trace, Matrix.diag, kb, PiLp.inner_apply, RCLike.inner_apply]

variable {X : Type} [Fintype X] [DecidableEq X]

lemma blk_mul (A B C D : X → EuclideanSpace ℂ n) (a b : X → ℂ)
    (h : ∀ x y, x ≠ y → ⟪B x, C y⟫_ℂ = 0) :
    (∑ x, a x • kb (A x) (B x)) * (∑ y, b y • kb (C y) (D y)) =
      ∑ x, (a x * b x * ⟪B x, C x⟫_ℂ) • kb (A x) (D x) := by
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.sum_eq_single x]
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, kb_mul_kb, smul_smul]
  · intro y _ hyx
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, kb_mul_kb, h x y (Ne.symm hyx), zero_smul,
      smul_zero]
  · intro hx
    exact absurd (Finset.mem_univ x) hx


lemma og_nonneg (V : X → EuclideanSpace ℂ n) (c : X → ℝ) (hc : ∀ x, 0 ≤ c x) :
    0 ≤ ∑ x, ((c x : ℝ) : ℂ) • kb (V x) (V x) := by
  apply Finset.sum_nonneg
  intro x _
  rw [Matrix.nonneg_iff_posSemidef]
  exact (kb_psd (V x)).smul (by exact_mod_cast hc x)

lemma kb_zero_left (v : EuclideanSpace ℂ n) : kb (0 : EuclideanSpace ℂ n) v = 0 := by
  ext i j
  simp [kb]


lemma pureDM_eq_kb (a : EuclideanSpace ℂ n) : pureDM a = kb a a := rfl

lemma trace_kb' (u v : EuclideanSpace ℂ n) : (kb u v).trace = ⟪v, u⟫_ℂ := by
  simp only [Matrix.trace, Matrix.diag, kb, PiLp.inner_apply, RCLike.inner_apply]

lemma mul_kb (R : Matrix n n ℂ) (u v : EuclideanSpace ℂ n) :
    R * kb u v = kb (WithLp.toLp 2 (R *ᵥ u.ofLp)) v := by
  ext i j
  simp only [kb, Matrix.mul_apply, PiLp.toLp_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  ring

/-- Functional calculus on an eigenvector. -/
lemma cfc_eigvec {A : Matrix n n ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) (v : n → ℂ) (μ : ℝ)
    (hv : A *ᵥ v = (μ : ℂ) • v) : cfc f A *ᵥ v = (f μ : ℂ) • v := by
  rw [hA.cfc_eq f]
  unfold Matrix.IsHermitian.cfc
  rw [Unitary.conjStarAlgAut_apply]
  set U : Matrix n n ℂ := (hA.eigenvectorUnitary : Matrix n n ℂ) with hU
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hUU' : U * star U = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hspec : A = U * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) * star U := by
    have := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  set w := star U *ᵥ v with hw
  have hDw : Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) *ᵥ w = (μ : ℂ) • w := by
    have h1 : star U *ᵥ (A *ᵥ v) = star U *ᵥ ((μ : ℂ) • v) := by rw [hv]
    rw [Matrix.mulVec_smul, ← hw] at h1
    rw [hspec, Matrix.mulVec_mulVec] at h1
    have e : star U * (U * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) * star U) =
        Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) * star U := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
    rw [e, ← Matrix.mulVec_mulVec, ← hw] at h1
    exact h1
  have hcoord : ∀ i, ((f (hA.eigenvalues i) : ℝ) : ℂ) * w i = (f μ : ℂ) * w i := by
    intro i
    have h2 := congrFun hDw i
    simp only [Matrix.mulVec_diagonal, Function.comp_apply, Pi.smul_apply, smul_eq_mul] at h2
    by_cases hwi : w i = 0
    · rw [hwi, mul_zero, mul_zero]
    · have h3 : (RCLike.ofReal (hA.eigenvalues i) : ℂ) = (μ : ℂ) := mul_right_cancel₀ hwi h2
      have h4 : hA.eigenvalues i = μ := Complex.ofReal_injective h3
      rw [h4]
  have hDf : Matrix.diagonal (RCLike.ofReal ∘ f ∘ hA.eigenvalues) *ᵥ w = (f μ : ℂ) • w := by
    ext i
    simp only [Matrix.mulVec_diagonal, Function.comp_apply, Pi.smul_apply, smul_eq_mul]
    exact hcoord i
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hw, hDf, Matrix.mulVec_smul, hw,
    Matrix.mulVec_mulVec, hUU', Matrix.one_mulVec]

end general

section pgm

variable {q : ℕ} [NeZero q]

lemma rou_eq (q : ℕ) (k : ZMod q) :
    rou q k = Complex.exp (2 * Real.pi * Complex.I / q) ^ k.val := by
  rw [rou, ← Complex.exp_nat_mul]
  congr 1
  ring

lemma prim (q : ℕ) [NeZero q] : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / q)) q :=
  Complex.isPrimitiveRoot_exp q (NeZero.ne q)

lemma rou_add (q : ℕ) [NeZero q] (a b : ZMod q) : rou q (a + b) = rou q a * rou q b := by
  rw [rou_eq, rou_eq, rou_eq, ZMod.val_add, ← pow_add]
  exact (pow_eq_pow_mod _ (prim q).pow_eq_one).symm

lemma rou_zero (q : ℕ) [NeZero q] : rou q 0 = 1 := by
  rw [rou_eq, ZMod.val_zero, pow_zero]

lemma rou_ne_one (q : ℕ) [NeZero q] (c : ZMod q) (hc : c ≠ 0) : rou q c ≠ 1 := by
  rw [rou_eq]
  intro h
  have hdvd := (prim q).pow_eq_one_iff_dvd c.val |>.mp h
  have hlt := ZMod.val_lt c
  have hpos : 0 < c.val := by
    rcases Nat.eq_zero_or_pos c.val with h0 | h0
    · exact absurd ((ZMod.val_eq_zero c).mp h0) hc
    · exact h0
  exact absurd (Nat.le_of_dvd hpos hdvd) (by omega)

/-- the additive character `j ↦ ω^{c j}` -/
noncomputable def qbChar (q : ℕ) [NeZero q] (c : ZMod q) : AddChar (ZMod q) ℂ where
  toFun j := rou q (c * j)
  map_zero_eq_one' := by simp [rou_zero]
  map_add_eq_mul' a b := by rw [mul_add, rou_add]

lemma sum_rou (q : ℕ) [NeZero q] (c : ZMod q) :
    ∑ j : ZMod q, rou q (c * j) = if c = 0 then (q : ℂ) else 0 := by
  split_ifs with hc
  · subst hc; simp [rou_zero]
  · have hne : qbChar q c ≠ 1 := by
      intro h
      have := congrArg (fun χ : AddChar (ZMod q) ℂ => χ 1) h
      simp only [qbChar, AddChar.coe_mk, mul_one, AddChar.one_apply] at this
      exact rou_ne_one q c hc this
    have := AddChar.sum_eq_zero_of_ne_one hne
    simpa [qbChar] using this

lemma rou_conj (q : ℕ) [NeZero q] (a : ZMod q) : conj (rou q a) = rou q (-a) := by
  have h1 : rou q a * rou q (-a) = 1 := by rw [← rou_add, add_neg_cancel, rou_zero]
  have hn : ‖rou q a‖ = 1 := by
    rw [rou, show 2 * (Real.pi : ℂ) * Complex.I * ((a.val : ℕ) : ℂ) / (q : ℂ)
      = ((2 * Real.pi * a.val / q : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have h2 : rou q a * conj (rou q a) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]; norm_num
  have hne : rou q a ≠ 0 := by intro h; rw [h] at hn; simp at hn
  exact mul_left_cancel₀ hne (h2.trans h1.symm)



variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The unnormalised Fourier vectors `u_m = Σ_b ω^{bm} ψ_b`. -/
noncomputable def uv (ψ : ZMod q → EuclideanSpace ℂ ι) (m : ZMod q) : EuclideanSpace ℂ ι :=
  ∑ b, rou q (b * m) • ψ b

lemma inner_psi_u (ψ : ZMod q → EuclideanSpace ℂ ι) (lam : ZMod q → ℝ) (hψ : IsSymPSC ψ)
    (hlam : HasEigenList ψ lam) (j m : ZMod q) :
    ⟪ψ j, uv ψ m⟫_ℂ = rou q (j * m) * ((lam m : ℝ) : ℂ) := by
  have hcirc : ∀ a b, ⟪ψ a, ψ b⟫_ℂ = gram ψ 0 (b - a) := fun a b => hψ.2 a b
  unfold uv
  rw [inner_sum]
  simp_rw [inner_smul_right, hcirc]
  rw [hlam m, eigenList, Finset.mul_sum]
  rw [← Fintype.sum_equiv (Equiv.addRight j) (fun c => rou q ((c + j) * m) * gram ψ 0 c) _
    (fun c => by simp)]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [show (c + j) * m = j * m + c * m by ring, rou_add]
  ring

lemma fourier_inv (ψ : ZMod q → EuclideanSpace ℂ ι) (j : ZMod q) :
    ψ j = (1 / (q : ℂ)) • ∑ m, rou q (-(j * m)) • uv ψ m := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have inner : ∑ m, rou q (-(j * m)) • uv ψ m = (q : ℂ) • ψ j := by
    unfold uv
    simp_rw [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul]
    have h : ∀ b : ZMod q, ∑ m : ZMod q, rou q (-(j * m)) * rou q (b * m) =
        if b - j = 0 then (q : ℂ) else 0 := by
      intro b
      rw [← sum_rou q (b - j)]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      rw [← rou_add]
      congr 1
      ring
    simp_rw [h]
    rw [Finset.sum_eq_single j]
    · rw [sub_self, if_pos rfl]
    · intro b _ hb
      rw [if_neg (sub_ne_zero.mpr hb), zero_smul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [inner, smul_smul, one_div, inv_mul_cancel₀ hq0, one_smul]

lemma pureDM_mulVec (a : EuclideanSpace ℂ ι) (x : ι → ℂ) :
    pureDM a *ᵥ x = ⟪a, WithLp.toLp 2 x⟫_ℂ • a.ofLp := by
  ext i
  simp only [pureDM, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, PiLp.inner_apply,
    PiLp.toLp_apply, RCLike.inner_apply, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  ring

lemma avg_u (ψ : ZMod q → EuclideanSpace ℂ ι) (lam : ZMod q → ℝ) (hψ : IsSymPSC ψ)
    (hlam : HasEigenList ψ lam) (m : ZMod q) :
    avgOut (pureChan ψ) *ᵥ (uv ψ m).ofLp = ((lam m / q : ℝ) : ℂ) • (uv ψ m).ofLp := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  unfold avgOut pureChan
  rw [Matrix.smul_mulVec, Matrix.sum_mulVec]
  simp_rw [pureDM_mulVec, WithLp.toLp_ofLp, inner_psi_u ψ lam hψ hlam]
  conv_rhs => rw [uv, WithLp.ofLp_sum]
  rw [Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [WithLp.ofLp_smul, smul_smul, smul_smul]
  congr 1
  push_cast
  ring

lemma avg_herm (ψ : ZMod q → EuclideanSpace ℂ ι) : (avgOut (pureChan ψ)).IsHermitian := by
  have h : avgOut (pureChan ψ) = ∑ j, (((1 / (q : ℝ)) : ℝ) : ℂ) • kb (ψ j) (ψ j) := by
    unfold avgOut pureChan
    rw [Finset.smul_sum]
    push_cast
    rfl
  rw [h]
  have := og_nonneg (X := ZMod q) ψ (fun _ => 1 / (q : ℝ)) (fun _ => by positivity)
  rw [Matrix.nonneg_iff_posSemidef] at this
  exact this.isHermitian

lemma R_u (ψ : ZMod q → EuclideanSpace ℂ ι) (lam : ZMod q → ℝ) (hψ : IsSymPSC ψ)
    (hlam : HasEigenList ψ lam) (m : ZMod q) :
    invSqrtOnSupport (avgOut (pureChan ψ)) *ᵥ (uv ψ m).ofLp =
      (((Real.sqrt (lam m / q))⁻¹ : ℝ) : ℂ) • (uv ψ m).ofLp := by
  unfold invSqrtOnSupport
  exact cfc_eigvec (avg_herm ψ) _ _ _ (avg_u ψ lam hψ hlam m)

lemma R_psi (ψ : ZMod q → EuclideanSpace ℂ ι) (lam : ZMod q → ℝ) (hψ : IsSymPSC ψ)
    (hlam : HasEigenList ψ lam) (j : ZMod q) :
    invSqrtOnSupport (avgOut (pureChan ψ)) *ᵥ (ψ j).ofLp =
      ∑ m, ((1 / (q : ℂ)) * rou q (-(j * m)) * (((Real.sqrt (lam m / q))⁻¹ : ℝ) : ℂ)) •
        (uv ψ m).ofLp := by
  conv_lhs => rw [fourier_inv ψ j]
  rw [WithLp.ofLp_smul, WithLp.ofLp_sum, Matrix.mulVec_smul, Matrix.mulVec_sum]
  simp_rw [WithLp.ofLp_smul, Matrix.mulVec_smul, R_u ψ lam hψ hlam, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl (fun m _ => by rw [mul_assoc])

lemma z_val (ψ : ZMod q → EuclideanSpace ℂ ι) (lam : ZMod q → ℝ) (hψ : IsSymPSC ψ)
    (hlam : HasEigenList ψ lam) (j : ZMod q) :
    ⟪ψ j, WithLp.toLp 2 (invSqrtOnSupport (avgOut (pureChan ψ)) *ᵥ (ψ j).ofLp)⟫_ℂ =
      (((1 / (q : ℝ)) * ∑ m, (Real.sqrt (lam m / q))⁻¹ * lam m : ℝ) : ℂ) := by
  rw [R_psi ψ lam hψ hlam, WithLp.toLp_sum, inner_sum]
  simp_rw [WithLp.toLp_smul, WithLp.toLp_ofLp, inner_smul_right, inner_psi_u ψ lam hψ hlam]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  have e : rou q (-(j * m)) * rou q (j * m) = 1 := by
    rw [← rou_add, neg_add_cancel, rou_zero]
  calc 1 / (q : ℂ) * rou q (-(j * m)) * ((Real.sqrt (lam m / q) : ℂ))⁻¹ *
        (rou q (j * m) * (lam m : ℂ))
      = 1 / (q : ℂ) * (rou q (-(j * m)) * rou q (j * m)) * ((Real.sqrt (lam m / q) : ℂ))⁻¹ *
          (lam m : ℂ) := by ring
    _ = _ := by rw [e]; ring

lemma fl (x qq : ℝ) (hx : 0 ≤ x) (hq : 0 < qq) :
    (Real.sqrt (x / qq))⁻¹ * x = Real.sqrt qq * Real.sqrt x := by
  rcases hx.eq_or_lt with h | h
  · rw [← h]; simp
  · rw [Real.sqrt_div' x hq.le, inv_div]
    have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr h
    have hsx : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx
    field_simp
    nlinarith [hsx]

lemma trace_term (ψ : ZMod q → EuclideanSpace ℂ ι) (j : ZMod q) :
    (pgmOp (pureChan ψ) j * pureChan ψ j).trace =
      (1 / (q : ℂ)) * (⟪ψ j, WithLp.toLp 2 (invSqrtOnSupport (avgOut (pureChan ψ)) *ᵥ (ψ j).ofLp)⟫_ℂ *
        ⟪ψ j, WithLp.toLp 2 (invSqrtOnSupport (avgOut (pureChan ψ)) *ᵥ (ψ j).ofLp)⟫_ℂ) := by
  unfold pgmOp
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  congr 1
  set R := invSqrtOnSupport (avgOut (pureChan ψ)) with hR
  show (R * pureDM (ψ j) * R * pureDM (ψ j)).trace = _
  rw [pureDM_eq_kb, Matrix.mul_assoc (R * kb (ψ j) (ψ j)), mul_kb, kb_mul_kb, Matrix.trace_smul,
    trace_kb', smul_eq_mul]

end pgm

end L9

open L9 in
/-- arXiv:2601.21330v1, Lemma 9 (PDF pp. 2–3; proof Appendix D-A, PDF pp. 11–12): for a symmetric q-ary
PSC with eigen list `λ` and uniform input, the error probability of the pretty good measurement is
`P_err(W) = 1 − ((1/q) Σ_{u ∈ [q]} √λ_u)²`. -/
theorem solution {q : ℕ} [NeZero q] (hq : 2 ≤ q) {ι : Type} [Fintype ι] [DecidableEq ι]
    (ψ : ZMod q → EuclideanSpace ℂ ι) (lam : ZMod q → ℝ)
    (hψ : IsSymPSC ψ) (hlam : HasEigenList ψ lam) :
    pgmErr (pureChan ψ) = 1 - ((1 / (q : ℝ)) * ∑ u : ZMod q, Real.sqrt (lam u)) ^ 2 := by
  have hqpos : (0 : ℝ) < q := by
    have := Nat.pos_of_ne_zero (NeZero.ne q)
    exact_mod_cast this
  have hq0 : (q : ℝ) ≠ 0 := hqpos.ne'
  obtain ⟨⟨hl0, -⟩, -, -⟩ := (QaryBPQM.lemma_7 hq).2 ψ ψ lam hψ hψ hlam hlam
  set t : ℝ := (1 / (q : ℝ)) * ∑ m, (Real.sqrt (lam m / q))⁻¹ * lam m with ht
  have htv : t = (1 / (q : ℝ)) * Real.sqrt q * ∑ u, Real.sqrt (lam u) := by
    rw [ht, mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun m _ => fl (lam m) q (hl0 m) hqpos)
  have hj : ∀ j, (pgmOp (pureChan ψ) j * pureChan ψ j).trace.re = (1 / (q : ℝ)) * t ^ 2 := by
    intro j
    rw [trace_term, z_val ψ lam hψ hlam]
    rw [← ht]
    have : (1 / (q : ℂ)) * ((t : ℂ) * (t : ℂ)) = (((1 / (q : ℝ)) * t ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [this, Complex.ofReal_re]
  unfold pgmErr
  simp_rw [hj]
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, htv]
  have hsq : Real.sqrt (q : ℝ) ^ 2 = q := Real.sq_sqrt hqpos.le
  field_simp
  rw [hsq]
  ring
