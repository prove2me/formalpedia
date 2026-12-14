-- Prove2me | solution 1 for PurifMetrology.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-14T05:07:08.381837+00:00
-- url     : https://prove2.me/submissions/1ba70e5f-4816-4f50-b50c-66a551e9ad2d

import Mathlib
import Definitions.hex_ad.hex_ee.Def_PurifMetrology_Regularity
import Definitions.hex_15.hex_ee.Def_PurifMetrology_hcrb
import Definitions.hex_07.hex_6e.Def_PurifMetrology_asymUnbiased
import Definitions.hex_f7.hex_71.Def_PurifMetrology_Protocol
import Definitions.hex_32.hex_60.Def_PurifMetrology_paramC
import Definitions.hex_51.hex_10.Def_PurifMetrology_Cf

/-!
# Quantum metrology of mixed states via purification, Theorem 2

The protocol chooses a nearby purified model point by single-copy tomography.
At this center a finite POVM realizes a suitable covariance completion of
the Gram matrix of lifted mixed-state observables. A projector identity
controls the bias quadratically without any smooth choice of optimizers.
The two conclusions use the same statistical argument with different
covariance completions. All outcomes of a transcript share the same Haar
unitary. Only definitions are imported from the platform.
-/

section
namespace ZhouDer
open Matrix PurifMetrology
lemma d_proj {ι n : Type*} [Fintype ι] [DecidableEq ι]
    {v : EuclideanSpace ℝ ι → n → ℂ} {w : n → ℂ} {z : EuclideanSpace ℝ ι} {i : ι}
    (hd : ∀ a, HasLineDerivAt ℝ (fun x => v x a) (w a) z (EuclideanSpace.single i 1))
    (a b : n) :
    HasLineDerivAt ℝ (fun x => proj (v x) a b)
      ((vecMulVec w (star (v z)) + vecMulVec (v z) (star w)) a b)
      z (EuclideanSpace.single i 1) := by
  unfold HasLineDerivAt at *
  simpa only [zero_smul, add_zero] using! (hd a).fun_mul (hd b).star
end ZhouDer

namespace ZhouEnv
open Matrix
lemma outer_times {n : Type*} [Fintype n] (u v w : n → ℂ) :
    vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
  rw [vecMulVec_mulVec]
  funext j
  exact mul_comm _ _
end ZhouEnv

namespace ZhouKernel
open Matrix PurifMetrology Filter
open scoped Topology ComplexOrder

/-- Every vector in the kernel of a positive sum of rank-one operators is
orthogonal to each of the generating vectors. -/
lemma orth {n κ : Type*} [Fintype n] [Fintype κ] (V : κ → n → ℂ) (u : n → ℂ)
    (hu : (∑ k, proj (V k)) *ᵥ u = 0) (k : κ) : star (V k) ⬝ᵥ u = 0 := by
  have hz : (∑ j, star u ⬝ᵥ (proj (V j) *ᵥ u)) = 0 := by
    rw [← dotProduct_sum, ← Matrix.sum_mulVec, hu, dotProduct_zero]
  have hnn (j : κ) (_ : j ∈ Finset.univ) : 0 ≤ star u ⬝ᵥ (proj (V j) *ᵥ u) :=
    (Matrix.posSemidef_vecMulVec_self_star (V j)).dotProduct_mulVec_nonneg _
  have he := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hz k (Finset.mem_univ k)
  rw [proj, ZhouEnv.outer_times, dotProduct_smul, smul_eq_mul, Matrix.star_dotProduct u] at he
  exact (mul_eq_zero.mp he).elim id (fun h => star_eq_zero.mp h)

/-- Differentiating a local Gram factorization gives a Hermitian variation
whose compression to the kernel vanishes. -/
lemma local_gram {ι n κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [Fintype κ]
    {A : EuclideanSpace ℝ ι → Matrix n n ℂ} {x : EuclideanSpace ℝ ι}
    (V : κ → EuclideanSpace ℝ ι → n → ℂ)
    (heq : ∀ᶠ y in 𝓝 x, A y = ∑ k, proj (V k y))
    (hd : ∀ k a, DifferentiableAt ℝ (fun y => V k y a) x) :
    (A x).PosSemidef ∧ (∀ i, (pderiv A x i).IsHermitian) ∧
      (∀ i (u v : n → ℂ), A x *ᵥ u = 0 → A x *ᵥ v = 0 →
        star u ⬝ᵥ (pderiv A x i *ᵥ v) = 0) := by
  have he := heq.self_of_nhds
  let W (i : ι) (k : κ) := pderivVec (V k) x i
  have hD (i : ι) : pderiv A x i = ∑ k,
      (vecMulVec (W i k) (star (V k x)) + vecMulVec (V k x) (star (W i k))) := by
    ext a b : 1
    rw [Matrix.sum_apply, pderiv, Matrix.of_apply]
    apply HasLineDerivAt.lineDeriv
    have hsum : HasLineDerivAt ℝ (fun y => ∑ k, proj (V k y) a b)
        (∑ k, (vecMulVec (W i k) (star (V k x)) + vecMulVec (V k x) (star (W i k))) a b)
        x (EuclideanSpace.single i 1) := by
      unfold HasLineDerivAt
      apply HasDerivAt.fun_sum
      intro k _
      exact ZhouDer.d_proj (v := V k) (w := W i k) (i := i) (z := x)
        (fun c => (hd k c).lineDifferentiableAt.hasLineDerivAt) a b
    apply hsum.congr_of_eventuallyEq
    filter_upwards [heq] with y hy
    rw [hy, Matrix.sum_apply]
  refine ⟨?_, ?_, ?_⟩
  · rw [he]
    exact Matrix.posSemidef_sum _ fun k _ => posSemidef_vecMulVec_self_star (V k x)
  · intro i
    rw [hD, IsHermitian, conjTranspose_sum]
    exact Finset.sum_congr rfl fun k _ => by
      simp only [conjTranspose_add, conjTranspose_vecMulVec, star_star, add_comm]
  · intro i u v hu hv
    rw [he] at hu hv
    rw [hD, sum_mulVec, dotProduct_sum]
    apply Finset.sum_eq_zero
    intro k _
    have h₁ := orth (fun j => V j x) u hu k
    have h₂ := orth (fun j => V j x) v hv k
    rw [add_mulVec, ZhouEnv.outer_times, ZhouEnv.outer_times, h₂, zero_smul, zero_add,
      dotProduct_smul, Matrix.star_dotProduct u, h₁, star_zero, smul_zero]

variable {m d r : ℕ}
    {Θ : Set (EuclideanSpace ℝ (Fin m))}
    {ρ : EuclideanSpace ℝ (Fin m) → Matrix (Fin d) (Fin d) ℂ}
    {lam : Fin d → EuclideanSpace ℝ (Fin m) → ℝ}
    {e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ)}
    {Ω : Set (EuclideanSpace ℝ (Fin (r ^ 2 - 1)))}
    {f : Fin r → EuclideanSpace ℝ (Fin (r ^ 2 - 1)) → (Fin r → ℂ)}
    {H : Fin (r ^ 2 - 1) → EuclideanSpace ℝ (Fin (r ^ 2 - 1)) → Matrix (Fin r) (Fin r) ℂ}
    {θ : EuclideanSpace ℝ (Fin m)} {φ : EuclideanSpace ℝ (Fin (r ^ 2 - 1))}

theorem mixed (hΘo : IsOpen Θ) (hS : SpectralOn Θ ρ r lam e) (hθ : θ ∈ Θ) :
    (ρ θ).PosSemidef ∧ (∀ i, (pderiv ρ θ i).IsHermitian) ∧
      (∀ i (u v : Fin d → ℂ), ρ θ *ᵥ u = 0 → ρ θ *ᵥ v = 0 →
        star u ⬝ᵥ (pderiv ρ θ i *ᵥ v) = 0) := by
  let V (k : Fin d) (x : EuclideanSpace ℝ (Fin m)) :=
    if k.val < r then (Real.sqrt (lam k x) : ℂ) • e k x else 0
  apply local_gram V
  · filter_upwards [hΘo.eventually_mem hθ] with y hy
    rw [hS.decomp y hy]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k.val < r
    · have hsq : (Real.sqrt (lam k y) : ℂ) ^ 2 = lam k y := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (hS.pos y hy k hk).le]
      simp only [V, if_pos hk, proj, star_smul, Complex.star_def, Complex.conj_ofReal,
        smul_vecMulVec, vecMulVec_smul, smul_smul, ← sq, hsq]
    · simp [V, hk, proj, hS.zero y hy k (le_of_not_gt hk)]
  · intro k a
    by_cases hk : k.val < r
    · have hl := ((hS.smooth_lam k).contDiffAt (hΘo.mem_nhds hθ)).differentiableAt (by norm_num)
      have he := ((hS.smooth_e k a).contDiffAt (hΘo.mem_nhds hθ)).differentiableAt (by norm_num)
      simp only [V, if_pos hk]
      exact (Complex.ofRealCLM.differentiableAt.comp θ (hl.sqrt (hS.pos θ hθ k hk).ne')).mul he
    · simp only [V, if_neg hk]
      exact differentiableAt_const _

end ZhouKernel

namespace ZhouWeight
open Matrix PurifMetrology
open scoped MatrixOrder

lemma sqrt_spectral {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Matrix ι ι ℝ}
    (hW : W.PosSemidef) : CFC.sqrt W = hW.isHermitian.cfc Real.sqrt := by
  rw [CFC.sqrt_eq_cfc, cfc_nnreal_eq_real _ W hW.nonneg, hW.isHermitian.cfc_eq]
  congr 1
  funext x
  simp [Real.coe_sqrt]
  rcases le_total 0 x with h|h
  · rw [max_eq_left h]
  rw [max_eq_right h, Real.sqrt_zero, Real.sqrt_eq_zero_of_nonpos h]

lemma sum_sqrt {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Matrix ι ι ℝ}
    (hW : W.PosSemidef) : (CFC.sqrt W).trace =
      ∑ i, Real.sqrt (hW.isHermitian.eigenvalues i) := by
  rw [sqrt_spectral hW, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    Matrix.trace_mul_cycle, hW.isHermitian.eigenvectorUnitary.2.1, Matrix.one_mul]
  simp [trace]

lemma sqrt_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Matrix ι ι ℝ}
    (hW : W.PosSemidef) : psdSqrt W = CFC.sqrt W := by
  rw [psdSqrt, dif_pos hW.isHermitian, sqrt_spectral hW, Matrix.IsHermitian.cfc,
    Unitary.conjStarAlgAut_apply]
  rfl

lemma norm_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    traceNorm A = (CFC.sqrt (Aᵀ * A)).trace := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial, sum_sqrt (posSemidef_conjTranspose_mul_self A)]
  rfl

end ZhouWeight

namespace ZhouSLD
open Matrix PurifMetrology
open scoped ComplexOrder

set_option maxHeartbeats 800000 in
/-- A Hermitian tangent with zero kernel-kernel block admits a symmetric
logarithmic derivative. Its pairing with any other derivative recovers
the corresponding spectral QFIM entry. -/
theorem exists_sld {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
    {A : EuclideanSpace ℝ ι → Matrix n n ℂ} {x : EuclideanSpace ℝ ι}
    (hpos : (A x).PosSemidef) (hD : ∀ i, (pderiv A x i).IsHermitian)
    (hker : ∀ i (u v : n → ℂ), A x *ᵥ u = 0 → A x *ᵥ v = 0 →
      star u ⬝ᵥ (pderiv A x i *ᵥ v) = 0) :
    ∃ L : ι → Matrix n n ℂ, (∀ i, (L i).IsHermitian) ∧
      (∀ i, A x * L i + L i * A x = (2 : ℕ) • pderiv A x i) ∧
      (∀ i j, (L i * pderiv A x j).trace = (qfim A x i j : ℂ)) := by
  let h := hpos.isHermitian
  let T := Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) (star h.eigenvectorUnitary)
  have he (M : Matrix n n ℂ) (k l : n) :
      star (WithLp.ofLp (h.eigenvectorBasis k)) ⬝ᵥ (M *ᵥ WithLp.ofLp (h.eigenvectorBasis l)) =
        T M k l := by
    unfold T
    rw [Unitary.conjStarAlgAut_star_apply, Matrix.mul_assoc]
    rfl
  have ht (M : Matrix n n ℂ) : (T M).trace = M.trace := by
    unfold T
    rw [Unitary.conjStarAlgAut_star_apply, Matrix.trace_mul_cycle, h.eigenvectorUnitary.2.2,
      Matrix.one_mul]
  have hd : T (A x) = diagonal (RCLike.ofReal ∘ h.eigenvalues) :=
    h.conjStarAlgAut_star_eigenvectorUnitary
  have hn (k : n) : 0 ≤ h.eigenvalues k := hpos.eigenvalues_nonneg k
  have hz (i : ι) (k l : n) (heq : h.eigenvalues k + h.eigenvalues l = 0) :
      T (pderiv A x i) k l = 0 := by
    have hk : h.eigenvalues k = 0 := by linarith [hn k, hn l]
    have hl : h.eigenvalues l = 0 := by linarith [hn k, hn l]
    rw [← he]
    exact hker i _ _ (by rw [h.mulVec_eigenvectorBasis, hk, zero_smul])
      (by rw [h.mulVec_eigenvectorBasis, hl, zero_smul])
  let B (i : ι) := Matrix.of fun k l =>
    2 * T (pderiv A x i) k l / ((h.eigenvalues k + h.eigenvalues l : ℝ) : ℂ)
  let L (i : ι) := T.symm (B i)
  have hL (i : ι) : (L i).IsHermitian := by
    have hTD : (T (pderiv A x i)).IsHermitian := by
      change star (T (pderiv A x i)) = _
      rw [← map_star, Matrix.star_eq_conjTranspose, (hD i).eq]
    have hB : (B i).IsHermitian := by
      apply Matrix.IsHermitian.ext
      intro k l
      simp only [B, of_apply, star_div₀, star_mul, hTD.apply]
      rw [add_comm (h.eigenvalues l), mul_comm]
      simp
    change star (T.symm (B i)) = _
    rw [← map_star, Matrix.star_eq_conjTranspose, hB.eq]
  refine ⟨L, hL, ?_, ?_⟩
  · intro i
    apply (show Function.Injective (fun M => T M) from T.injective)
    simp only [map_add, map_mul, map_nsmul, hd, L, StarAlgEquiv.apply_symm_apply]
    ext k l : 1
    simp only [Matrix.add_apply, diagonal_mul, mul_diagonal, RCLike.ofReal_eq_complex_ofReal,
      Function.comp_apply, B, of_apply, Matrix.smul_apply, nsmul_eq_mul, Nat.cast_ofNat]
    by_cases heq : h.eigenvalues k + h.eigenvalues l = 0
    · simp [hz i k l heq]
    have hu : ((h.eigenvalues k + h.eigenvalues l : ℝ) : ℂ) ≠ 0 := by exact_mod_cast heq
    rw [mul_comm _ (h.eigenvalues l : ℂ), ← add_mul, ← Complex.ofReal_add,
      mul_div_cancel₀ _ hu]
  intro i j
  have hs : (((L i * pderiv A x j).trace.re : ℝ) : ℂ) = (L i * pderiv A x j).trace := by
    apply Complex.conj_eq_iff_re.mp
    rw [← Complex.star_def, ← trace_conjTranspose, conjTranspose_mul,
      (hL i).eq, (hD j).eq, trace_mul_comm]
  rw [← hs]
  apply congrArg Complex.ofReal
  rw [qfim, dif_pos h, of_apply, ← ht (L i * pderiv A x j), map_mul]
  simp only [L, StarAlgEquiv.apply_symm_apply, he, trace, diag_apply, Matrix.mul_apply,
    Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  by_cases hp : 0 < h.eigenvalues k + h.eigenvalues l
  · simp only [if_pos hp, B, of_apply, div_mul_eq_mul_div, mul_assoc, Complex.div_ofReal_re]
    simp [Complex.mul_re, mul_div_assoc]
  · have heq : h.eigenvalues k + h.eigenvalues l = 0 :=
      le_antisymm (not_lt.mp hp) (add_nonneg (hn k) (hn l))
    rw [if_neg hp]
    simp [B, hz i k l heq]

end ZhouSLD

namespace ZhouVar
open Matrix PurifMetrology
open scoped ComplexOrder

variable {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]

/-- Attainable second moments of Hermitian observables having prescribed responses. -/
noncomputable def costs (A : EuclideanSpace ℝ ι → Matrix n n ℂ) (x : EuclideanSpace ℝ ι)
    (t : ι → ℝ) : Set ℝ :=
  {z | ∃ X : Matrix n n ℂ, X.IsHermitian ∧
    (∀ j, (X * pderiv A x j).trace = (t j : ℂ)) ∧ z = (A x * X * X).trace.re}

variable {A : EuclideanSpace ℝ ι → Matrix n n ℂ} {x : EuclideanSpace ℝ ι}

/-- The optimal observable combines the symmetric logarithmic derivatives with
coefficients J⁻¹t. Every other feasible observable has excess cost equal to the
second moment of its difference from this one. -/
theorem opt (hp : (A x).PosSemidef) (hq : (qfim A x).PosDef)
    (hL : ∃ L : ι → Matrix n n ℂ, (∀ i, (L i).IsHermitian) ∧
      (∀ i, A x * L i + L i * A x = (2 : ℕ) • pderiv A x i) ∧
      (∀ i j, (L i * pderiv A x j).trace = (qfim A x i j : ℂ)))
    (t : ι → ℝ) :
    IsLeast (costs A x t) (t ⬝ᵥ ((qfim A x)⁻¹ *ᵥ t)) := by
  obtain ⟨L,hherm,hsld,hgram⟩ := hL
  let c := (qfim A x)⁻¹ *ᵥ t
  let Y := ∑ i, c i • L i
  have hY : Y.IsHermitian := by
    simp [IsHermitian, Y, Matrix.conjTranspose_sum, fun i => (hherm i).eq]
  have hc : qfim A x *ᵥ c = t := by
    rw [show c = (qfim A x)⁻¹ *ᵥ t from rfl, mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hq.isUnit), one_mulVec]
  have hresp (j : ι) : (Y * pderiv A x j).trace = (t j : ℂ) := by
    rw [← congrFun hc j]
    simp only [Y, Matrix.sum_mul, Matrix.smul_mul, trace_sum, trace_smul, hgram,
      Complex.real_smul, mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]
    refine Fintype.sum_congr _ _ fun i => ?_
    have he : qfim A x i j = qfim A x j i := by
      simpa only [star_trivial] using hq.isHermitian.apply j i
    rw [he, mul_comm]
  have cross (X : Matrix n n ℂ) (hX : ∀ j, (X * pderiv A x j).trace = (t j : ℂ)) :
      (A x * Y * X).trace.re + (A x * X * Y).trace.re = 2 * (t ⬝ᵥ c) := by
    have hi (i : ι) : (A x * L i * X).trace.re + (A x * X * L i).trace.re = 2 * t i := by
      rw [← Complex.add_re, trace_mul_cycle (A x) X (L i), ← trace_add,
        ← add_mul, hsld, two_smul, add_mul, trace_add, trace_mul_comm (pderiv A x i) X, hX]
      simp [two_mul]
    simp only [Y, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, trace_sum,
      trace_smul, Complex.re_sum, Complex.smul_re, smul_eq_mul, ← Finset.sum_add_distrib,
      dotProduct, Finset.mul_sum]
    refine Fintype.sum_congr _ _ fun i => ?_
    rw [← mul_add, hi]
    ring
  have hv : (A x * Y * Y).trace.re = t ⬝ᵥ c := by linarith [cross Y hresp]
  refine ⟨⟨Y,hY,hresp,hv.symm⟩, ?_⟩
  rintro _ ⟨X,hX,hrespX,rfl⟩
  have hn := (Complex.nonneg_iff.mp (hp.mul_mul_conjTranspose_same (X - Y)).trace_nonneg).1
  rw [(hX.sub hY).eq, Matrix.mul_assoc, trace_mul_comm] at hn
  simp only [Matrix.mul_sub, Matrix.sub_mul, trace_sub, Complex.sub_re] at hn
  change t ⬝ᵥ c ≤ _
  linarith [cross X hrespX]

end ZhouVar

namespace ZhouSupp
open PurifMetrology Matrix

variable {m d r : ℕ}
    {Θ : Set (EuclideanSpace ℝ (Fin m))}
    {ρ : EuclideanSpace ℝ (Fin m) → Matrix (Fin d) (Fin d) ℂ}
    {lam : Fin d → EuclideanSpace ℝ (Fin m) → ℝ}
    {e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ)}
    {θ : EuclideanSpace ℝ (Fin m)}

/-- Projector onto the kernel, expressed in the smooth eigenframe. -/
noncomputable def K (r : ℕ) (e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ))
    (θ : EuclideanSpace ℝ (Fin m)) : Matrix (Fin d) (Fin d) ℂ :=
  ∑ i : Fin d, if r ≤ i.val then proj (e i θ) else 0

theorem cont (hS : SpectralOn Θ ρ r lam e) : ContinuousOn (K r e) Θ := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply continuous_matrix
  intro a b
  simp only [Set.domRestrict_apply, K, Matrix.sum_apply]
  apply continuous_finsetSum
  intro i _
  by_cases h : r ≤ i.val
  · simp only [if_pos h, proj, vecMulVec_apply, Pi.star_apply]
    have he (j) := continuousOn_iff_continuous_domRestrict.mp (hS.smooth_e i j).continuousOn
    exact (he a).mul (he b).star
  · simp only [if_neg h]
    exact continuous_const

theorem herm (_hS : SpectralOn Θ ρ r lam e) (_hθ : θ ∈ Θ) :
    (K r e θ).IsHermitian := by
  rw [K, IsHermitian, conjTranspose_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split <;> simp [proj]

lemma frame_ext {n : Type*} (hS : SpectralOn Θ ρ r lam e) (hθ : θ ∈ Θ)
    {X Y : Matrix n (Fin d) ℂ} (h : ∀ i, X *ᵥ e i θ = Y *ᵥ e i θ) : X = Y := by
  let E : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun a j => e j θ a
  have hu : E ∈ Matrix.unitaryGroup (Fin d) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j : 1
    rw [Matrix.one_apply]
    exact hS.orthonormal θ hθ i j
  have hxy : X * E = Y * E := by
    ext a j : 1
    exact congrFun (h j) a
  have ht := congrArg (fun A => A * star E) hxy
  simpa only [Matrix.mul_assoc, Matrix.mem_unitaryGroup_iff.mp hu, Matrix.mul_one] using ht

lemma eigen_K (hS : SpectralOn Θ ρ r lam e) (hθ : θ ∈ Θ) (j : Fin d) :
    K r e θ *ᵥ e j θ = if r ≤ j.val then e j θ else 0 := by
  unfold K
  rw [sum_mulVec, Finset.sum_eq_single j]
  · split
    · rw [proj, ZhouEnv.outer_times, hS.orthonormal θ hθ, if_pos rfl, one_smul]
    · rw [zero_mulVec]
  · intro i _ hij
    split
    · rw [proj, ZhouEnv.outer_times, hS.orthonormal θ hθ, if_neg hij, zero_smul]
    · rw [zero_mulVec]
  · simp

lemma eigen_rho (hS : SpectralOn Θ ρ r lam e) (hθ : θ ∈ Θ) (j : Fin d) :
    ρ θ *ᵥ e j θ = (lam j θ : ℂ) • e j θ := by
  rw [hS.decomp θ hθ, sum_mulVec, Finset.sum_eq_single j]
  · rw [smul_mulVec, ZhouEnv.outer_times, hS.orthonormal θ hθ, if_pos rfl, one_smul]
  · intro i _ hij
    rw [smul_mulVec, ZhouEnv.outer_times, hS.orthonormal θ hθ, if_neg hij, zero_smul, smul_zero]
  · simp

theorem idemp (hS : SpectralOn Θ ρ r lam e) (hθ : θ ∈ Θ) :
    K r e θ * K r e θ = K r e θ := by
  apply frame_ext hS hθ
  intro j
  rw [← mulVec_mulVec, eigen_K hS hθ]
  split
  · exact (eigen_K hS hθ j).trans (if_pos ‹_›)
  · exact mulVec_zero _

theorem zero (hS : SpectralOn Θ ρ r lam e) (hθ : θ ∈ Θ) :
    ρ θ * K r e θ = 0 := by
  apply frame_ext hS hθ
  intro j
  rw [← mulVec_mulVec, eigen_K hS hθ, zero_mulVec]
  split
  · rw [eigen_rho hS hθ, hS.zero θ hθ j ‹_›, Complex.ofReal_zero, zero_smul]
  · exact mulVec_zero _

theorem fix {n : Type*} (hS : SpectralOn Θ ρ r lam e) (hθ : θ ∈ Θ)
    (X : Matrix n (Fin d) ℂ) (hx : X * ρ θ = 0) : X * K r e θ = X := by
  apply frame_ext hS hθ
  intro j
  rw [← mulVec_mulVec, eigen_K hS hθ]
  split
  · rfl
  · rename_i hj
    have hv : (X * ρ θ) *ᵥ e j θ = 0 := by rw [hx, zero_mulVec]
    rw [← mulVec_mulVec, eigen_rho hS hθ, mulVec_smul] at hv
    rw [mulVec_zero]
    exact ((smul_eq_zero.mp hv).resolve_left
      (Complex.ofReal_ne_zero.mpr (hS.pos θ hθ j (lt_of_not_ge hj)).ne')).symm

theorem compress (hΘo : IsOpen Θ) (hS : SpectralOn Θ ρ r lam e) (hθ : θ ∈ Θ) (i : Fin m) :
    K r e θ * pderiv ρ θ i * K r e θ = 0 := by
  have hz (j) : ρ θ *ᵥ (K r e θ).col j = 0 := by
    rw [← mulVec_single_one, mulVec_mulVec, zero hS hθ, zero_mulVec]
  ext a b : 1
  have hv := (ZhouKernel.mixed hΘo hS hθ).2.2 i _ _ (hz a) (hz b)
  have ha : star ((K r e θ).col a) = K r e θ a := by
    funext k
    exact congrArg (fun A => A a k) (herm hS hθ).eq
  rw [ha] at hv
  rw [Matrix.mul_assoc]
  exact hv

end ZhouSupp

namespace ZhouFeas
open Matrix PurifMetrology Filter
open scoped Topology

variable {m d r : ℕ}
    {Θ : Set (EuclideanSpace ℝ (Fin m))}
    {ρ : EuclideanSpace ℝ (Fin m) → Matrix (Fin d) (Fin d) ℂ}
    {lam : Fin d → EuclideanSpace ℝ (Fin m) → ℝ}
    {e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ)}

lemma entries {A R n : Type} [TopologicalSpace A] [TopologicalSpace R] {x : A}
    {f : A → Matrix n n R} (h : ∀ i j, ContinuousAt (fun y => f y i j) x) :
    ContinuousAt f x :=
  continuousAt_pi.mpr fun _ => continuousAt_pi.mpr fun _ => h _ _

lemma smooth (ho : IsOpen Θ) (hS : SpectralOn Θ ρ r lam e) {θ} (hθ : θ ∈ Θ)
    (a b : Fin d) : ContDiffAt ℝ 1 (fun x => ρ x a b) θ := by
  have hc : ContDiffAt ℝ 1 (fun x => ∑ i,
      (lam i x : ℂ) * (e i x a * star (e i x b))) θ := by
    apply ContDiffAt.sum
    intro i _
    have hl : ContDiffAt ℝ 1 (lam i) θ :=
      ((hS.smooth_lam i).contDiffAt (ho.mem_nhds hθ)).of_le (by norm_num)
    have he (j) : ContDiffAt ℝ 1 (fun x => e i x j) θ :=
      ((hS.smooth_e i j).contDiffAt (ho.mem_nhds hθ)).of_le (by norm_num)
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp θ hl).mul
      ((he a).mul (Complex.conjCLE.contDiff.contDiffAt.comp θ (he b)))
  apply hc.congr_of_eventuallyEq
  filter_upwards [ho.eventually_mem hθ] with x hx
  rw [hS.decomp x hx, Matrix.sum_apply]
  rfl

theorem rho (ho : IsOpen Θ) (hS : SpectralOn Θ ρ r lam e) : ContinuousOn ρ Θ := by
  intro θ hθ
  exact (entries (f := ρ) fun a b => (smooth ho hS hθ a b).continuousAt).continuousWithinAt

theorem der (ho : IsOpen Θ) (hS : SpectralOn Θ ρ r lam e) (i : Fin m) :
    ContinuousOn (fun θ => pderiv ρ θ i) Θ := by
  intro θ hθ
  apply ContinuousAt.continuousWithinAt
  apply entries
  intro a b
  let F := fun x => ρ x a b
  let v := EuclideanSpace.single i (1 : ℝ)
  have hc : ContinuousAt (fun x => fderiv ℝ F x v) θ :=
    ((smooth ho hS hθ a b).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
  apply hc.congr
  filter_upwards [ho.eventually_mem hθ] with x hx
  exact ((smooth ho hS hx a b).differentiableAt one_ne_zero).lineDeriv_eq_fderiv.symm

theorem closed (ho : IsOpen Θ) (hS : SpectralOn Θ ρ r lam e) :
    ∀ θ ∈ Θ, ∀ X, ∀ u : ℕ → EuclideanSpace ℝ (Fin m),
      ∀ v : ℕ → (Fin m → Matrix (Fin d) (Fin d) ℂ),
        Tendsto u atTop (𝓝 θ) → Tendsto v atTop (𝓝 X) → (∀ i, u i ∈ Θ) →
        (∀ i, IsHolevoFeasible ρ (u i) (v i)) → IsHolevoFeasible ρ θ X := by
  intro θ hθ X u v hu hv _ hf
  have hX := tendsto_pi_nhds.mp hv
  constructor
  · intro i
    have he : (fun k => star (v k i)) = (fun k => v k i) := funext fun k => (hf k).1 i
    have hh := (hX i).star
    rw [he] at hh
    exact tendsto_nhds_unique hh (hX i)
  · intro i j
    have hd := ((der ho hS j).continuousAt (ho.mem_nhds hθ)).tendsto.comp hu
    have hc : Continuous (fun M : Matrix (Fin d) (Fin d) ℂ => M.trace) :=
      continuous_id.matrix_trace
    have hh : Tendsto (fun k => (v k i * pderiv ρ (u k) j).trace) atTop
        (𝓝 (X i * pderiv ρ θ j).trace) := (hc.tendsto _).comp ((hX i).mul hd)
    exact tendsto_nhds_unique hh (tendsto_const_nhds.congr'
      (Eventually.of_forall fun k => ((hf k).2 i j).symm))

lemma real_pair {X D : Matrix (Fin d) (Fin d) ℂ} (hX : X.IsHermitian) (hD : D.IsHermitian) :
    ((X * D).trace.re : ℂ) = (X * D).trace := by
  apply Complex.conj_eq_iff_re.mp
  change star (X * D).trace = _
  rw [← Matrix.trace_conjTranspose, conjTranspose_mul, hX.eq, hD.eq, trace_mul_comm]

/-- The response matrix of a fixed feasible tuple is the identity at the base
point. Nearby its inverse supplies continuous real coefficients that enforce
all the response constraints without changing Hermiticity. -/
theorem track (ho : IsOpen Θ) (hS : SpectralOn Θ ρ r lam e) :
    ∀ θ ∈ Θ, ∀ X, IsHolevoFeasible ρ θ X →
      ∃ g : EuclideanSpace ℝ (Fin m) → (Fin m → Matrix (Fin d) (Fin d) ℂ),
        ContinuousAt g θ ∧ g θ = X ∧ ∀ᶠ y in 𝓝 θ, IsHolevoFeasible ρ y (g y) := by
  intro θ hθ X hX
  let R : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ :=
    fun y => Matrix.of fun i j => (X i * pderiv ρ y j).trace.re
  let G : Matrix (Fin m) (Fin m) ℝ → Fin m → Matrix (Fin d) (Fin d) ℂ :=
    fun A i => ∑ k, A i k • X k
  have hr : R θ = 1 := by
    ext i j
    simp only [R, Matrix.of_apply, hX.2 i j, Matrix.one_apply]
    split <;> simp
  have hc : ContinuousAt R θ := by
    apply entries
    intro i j
    have hf : Continuous (fun D : Matrix (Fin d) (Fin d) ℂ => (X i * D).trace.re) :=
      Complex.continuous_re.comp (continuous_const.mul continuous_id).matrix_trace
    exact hf.continuousAt.comp ((der ho hS j).continuousAt (ho.mem_nhds hθ))
  have hdet : (R θ).det ≠ 0 := by simp [hr]
  have hi : ContinuousAt Inv.inv (R θ) := by
    apply continuousAt_matrix_inv
    rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ hdet
  have hg : Continuous G := by
    apply continuous_pi
    intro i
    apply continuous_finsetSum
    intro k _
    exact (continuous_id.matrix_elem i k).smul continuous_const
  refine ⟨fun y => G (R y)⁻¹, hg.continuousAt.comp (hi.comp hc), ?_, ?_⟩
  · funext i
    simp [hr, G, Matrix.one_apply, ite_smul]
  · have hd : ContinuousAt (fun y => (R y).det) θ :=
      continuous_id.matrix_det.continuousAt.comp hc
    filter_upwards [ho.eventually_mem hθ, hd.eventually_ne hdet] with y hy hne
    constructor
    · intro i
      simp [IsHermitian, G, Matrix.conjTranspose_sum, fun k => (hX.1 k).eq]
    · intro i j
      have hv := (ZhouKernel.mixed ho hS hy).2.1 j
      have hs (k) : (X k * pderiv ρ y j).trace = (R y k j : ℂ) :=
        (real_pair (hX.1 k) hv).symm
      calc
        _ = (((R y)⁻¹ * R y) i j : ℂ) := by
          simp only [G, Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul,
            Complex.real_smul, hs, Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]
        _ = _ := by
          rw [Matrix.nonsing_inv_mul (R y) (isUnit_iff_ne_zero.mpr hne), Matrix.one_apply]
          split <;> simp

end ZhouFeas

namespace ZhouObj
open Matrix PurifMetrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {m d : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin m))}
    {ρ : EuclideanSpace ℝ (Fin m) → Matrix (Fin d) (Fin d) ℂ}
    {θ : EuclideanSpace ℝ (Fin m)}
    {W : Matrix (Fin m) (Fin m) ℝ}
    {X : Fin m → Matrix (Fin d) (Fin d) ℂ}

lemma trace_abs (M : Matrix (Fin m) (Fin m) ℝ) :
    traceNorm M = (CFC.abs M).trace := by
  rw [ZhouWeight.norm_eq, CFC.abs, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial]

lemma trace_nonneg (M : Matrix (Fin m) (Fin m) ℝ) : 0 ≤ traceNorm M := by
  rw [trace_abs]
  exact (CFC.abs_nonneg M).posSemidef.trace_nonneg

lemma contTrace : Continuous (traceNorm : Matrix (Fin m) (Fin m) ℝ → ℝ) := by
  simp_rw [funext (trace_abs (m := m))]
  exact CFC.continuous_abs.matrix_trace

lemma cont (hρ : ContinuousOn ρ Θ) (W : Matrix (Fin m) (Fin m) ℝ) :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin m) × (Fin m → Matrix (Fin d) (Fin d) ℂ) =>
      holevoObjective ρ p.1 W p.2) (Θ ×ˢ Set.univ) := by
  let T := ↥(Θ ×ˢ (Set.univ : Set (Fin m → Matrix (Fin d) (Fin d) ℂ)))
  have hρ' : Continuous (fun p : T => ρ p.val.1) := by
    have h : ContinuousOn (fun p : EuclideanSpace ℝ (Fin m) × (Fin m → Matrix (Fin d) (Fin d) ℂ) =>
        ρ p.1) (Θ ×ˢ Set.univ) := hρ.comp continuous_fst.continuousOn (fun _ h => h.1)
    exact continuousOn_iff_continuous_domRestrict.mp h
  have hx (i : Fin m) : Continuous (fun p : T => p.val.2 i) :=
    (continuous_apply i).comp (continuous_snd.comp continuous_subtype_val)
  have cz : Continuous (fun p : T => Zmat ρ p.val.1 p.val.2) := by
    apply continuous_matrix
    intro i j
    exact ((hρ'.mul (hx i)).mul (hx j)).matrix_trace
  have cre := cz.matrix_map Complex.continuous_re
  have cim := cz.matrix_map Complex.continuous_im
  have cw := continuous_const (X := T) (y := psdSqrt W)
  rw [continuousOn_iff_continuous_domRestrict]
  exact (continuous_const.mul cre).matrix_trace.add
    (contTrace.comp ((cw.mul cim).mul cw))

lemma scale (ρ : EuclideanSpace ℝ (Fin m) → Matrix (Fin d) (Fin d) ℂ)
    (θ : EuclideanSpace ℝ (Fin m)) (W : Matrix (Fin m) (Fin m) ℝ)
    (X : Fin m → Matrix (Fin d) (Fin d) ℂ) (c : ℝ) :
    holevoObjective ρ θ W (c • X) = c ^ 2 * holevoObjective ρ θ W X := by
  have hz : Zmat ρ θ (c • X) = c ^ 2 • Zmat ρ θ X := by
    ext i j : 1
    simp only [Zmat, Matrix.of_apply, Pi.smul_apply, Matrix.smul_apply, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.trace_smul, smul_smul, sq]
  rw [holevoObjective, holevoObjective, hz, Matrix.map_smul _ _ (Complex.smul_re _),
    Matrix.map_smul _ _ (Complex.smul_im _), Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
    trace_abs, CFC.abs_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg c), trace_abs,
    Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, mul_add]

lemma gram (hρ : (ρ θ).PosSemidef) (hX : ∀ i, (X i).IsHermitian) :
    ((Zmat ρ θ X).map Complex.re).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · apply Matrix.IsHermitian.ext
    intro i j
    have he : star ((ρ θ * X j * X i).trace) = (ρ θ * X i * X j).trace := by
      rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_mul, (hX i).eq,
        (hX j).eq, hρ.isHermitian.eq, ← Matrix.mul_assoc, Matrix.trace_mul_cycle]
    simpa [Zmat, Complex.star_def] using congrArg Complex.re he
  intro x
  let A := ∑ i, x i • X i
  have ha : A.IsHermitian := by
    have h (i) := (hX i).eq
    simp [IsHermitian, A, conjTranspose_sum, h]
  have hh := (hρ.mul_mul_conjTranspose_same A).trace_nonneg
  rw [ha.eq, Matrix.trace_mul_cycle, Matrix.trace_mul_cycle] at hh
  have he : star x ⬝ᵥ ((Zmat ρ θ X).map Complex.re *ᵥ x) =
      (ρ θ * A * A).trace.re := by
    simp only [A, dotProduct, Matrix.mulVec, Zmat, Matrix.map_apply, of_apply, star_trivial,
      Matrix.sum_mul, Matrix.trace_sum, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_smul, Complex.re_sum, Complex.smul_re, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [he]
  exact (Complex.nonneg_iff.mp hh).1

lemma wt (hW : W.PosDef) {Z : Matrix (Fin m) (Fin m) ℝ} (hZ : Z.PosSemidef) :
    0 ≤ (W * Z).trace ∧ ((W * Z).trace = 0 → Z = 0) := by
  have hs := (CFC.sqrt_nonneg W).posSemidef
  have h := hZ.mul_mul_conjTranspose_same (CFC.sqrt W)
  rw [hs.isHermitian.eq] at h
  have he : (CFC.sqrt W * Z * CFC.sqrt W).trace = (W * Z).trace := by
    rw [Matrix.trace_mul_cycle, CFC.sqrt_mul_sqrt_self W hW.posSemidef.nonneg]
  rw [← he]
  refine ⟨h.trace_nonneg, fun hz => ?_⟩
  have hu := (CFC.isUnit_sqrt_iff W hW.posSemidef.nonneg).mpr hW.isUnit
  apply hu.mul_left_cancel
  apply hu.mul_right_cancel
  rw [h.trace_eq_zero_iff.mp hz, Matrix.mul_zero, Matrix.zero_mul]

lemma nonneg (hW : W.PosDef) (hρ : (ρ θ).PosSemidef) (hX : ∀ i, (X i).IsHermitian) :
    0 ≤ holevoObjective ρ θ W X :=
  add_nonneg (wt hW (gram hρ hX)).1 (trace_nonneg _)

lemma zero (hW : W.PosDef) (hρ : (ρ θ).PosSemidef) (hX : ∀ i, (X i).IsHermitian)
    (hz : holevoObjective ρ θ W X = 0) : ∀ i, X i * ρ θ = 0 := by
  intro i
  have hh := wt hW (gram hρ hX)
  unfold holevoObjective at hz
  have hg := hh.2 ((add_eq_zero_iff_of_nonneg hh.1 (trace_nonneg _)).mp hz).1
  have hi : (ρ θ * X i * X i).trace.re = 0 := congrArg (fun Z => Z i i) hg
  let S := CFC.sqrt (ρ θ)
  have hs : S * S = ρ θ := CFC.sqrt_mul_sqrt_self (ρ θ) hρ.nonneg
  have ht : (X i * S) * (X i * S)ᴴ = X i * ρ θ * X i := by
    have he : Sᴴ = S := (CFC.sqrt_nonneg (ρ θ)).posSemidef.isHermitian.eq
    rw [conjTranspose_mul, he, (hX i).eq, ← Matrix.mul_assoc, Matrix.mul_assoc (X i) S,
      hs]
  have hx : X i * S = 0 := by
    rw [← trace_mul_conjTranspose_self_eq_zero_iff, ht]
    have hp := (hρ.mul_mul_conjTranspose_same (X i)).trace_nonneg
    rw [(hX i).eq, Matrix.trace_mul_cycle, Matrix.trace_mul_cycle] at hp
    rw [Matrix.trace_mul_cycle, Matrix.trace_mul_cycle]
    exact Complex.ext hi (Complex.nonneg_iff.mp hp).2.symm
  rw [← hs, ← Matrix.mul_assoc, hx, Matrix.zero_mul]

end ZhouObj

namespace ZhouReduce
open Matrix PurifMetrology Filter
open scoped Topology ComplexOrder

variable {m d r : ℕ}
    {Θ : Set (EuclideanSpace ℝ (Fin m))}
    {ρ : EuclideanSpace ℝ (Fin m) → Matrix (Fin d) (Fin d) ℂ}
    {lam : Fin d → EuclideanSpace ℝ (Fin m) → ℝ}
    {e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ)}
    {θ : EuclideanSpace ℝ (Fin m)}
    {X : Fin m → Matrix (Fin d) (Fin d) ℂ}

/-- Subtracting the kernel block preserves all derivative pairings
and all entries of the complex Gram matrix. -/
lemma project {P : Matrix (Fin d) (Fin d) ℂ} (hP : P.IsHermitian)
    (hP2 : P * P = P) (hρ : (ρ θ).IsHermitian) (h0 : ρ θ * P = 0)
    (hd : ∀ i, P * pderiv ρ θ i * P = 0)
    (X : Fin m → Matrix (Fin d) (Fin d) ℂ) (hX : IsHolevoFeasible ρ θ X) :
    ∃ V, IsHolevoFeasible ρ θ V ∧ (∀ i, P * V i * P = 0) ∧ Zmat ρ θ V = Zmat ρ θ X := by
  let V (i : Fin m) := X i - P * X i * P
  have h0' : P * ρ θ = 0 := by
    simpa only [conjTranspose_mul, hP.eq, hρ.eq, conjTranspose_zero] using
      congrArg Matrix.conjTranspose h0
  have hv (i) : (V i).IsHermitian :=
    (hX.1 i).sub (by simpa only [hP.eq] using isHermitian_conjTranspose_mul_mul P (hX.1 i))
  have hL (i) : ρ θ * V i = ρ θ * X i := by
    unfold V
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h0, Matrix.zero_mul,
      Matrix.zero_mul, sub_zero]
  have hR (i) : V i * ρ θ = X i * ρ θ := by
    unfold V
    rw [Matrix.sub_mul, Matrix.mul_assoc (P * X i) P, h0', Matrix.mul_zero, sub_zero]
  refine ⟨V, ⟨hv, ?_⟩, ?_, ?_⟩
  · intro i j
    have hz : (P * X i * P * pderiv ρ θ j).trace = 0 := by
      rw [Matrix.mul_assoc (P * X i), trace_mul_comm, ← Matrix.mul_assoc, hd,
        Matrix.zero_mul, trace_zero]
    unfold V
    rw [Matrix.sub_mul, trace_sub, hz, sub_zero, hX.2]
  · intro i
    unfold V
    rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc P (P * X i),
      ← Matrix.mul_assoc P P, hP2, Matrix.mul_assoc (P * X i), hP2, sub_self]
  · ext i j : 1
    rw [Zmat, Zmat, Matrix.of_apply, Matrix.of_apply, hL, trace_mul_cycle, hR,
      ← trace_mul_cycle]

lemma limit {u : ℕ → Matrix (Fin d) (Fin d) ℂ} {P : Matrix (Fin d) (Fin d) ℂ}
    {v : ℕ → (Fin m → Matrix (Fin d) (Fin d) ℂ)}
    (hu : Tendsto u atTop (𝓝 P)) (hv : Tendsto v atTop (𝓝 X))
    (hh : ∀ n i, (v n i).IsHermitian) (hq : ∀ n i, u n * v n i * u n = 0) :
    (∀ i, (X i).IsHermitian) ∧ ∀ i, P * X i * P = 0 := by
  have h (i) : Tendsto (fun n => v n i) atTop (𝓝 (X i)) :=
    (tendsto_pi_nhds.mp hv) i
  constructor
  · intro i
    exact tendsto_nhds_unique_of_eventuallyEq (h i).star (h i)
      (Eventually.of_forall fun n => (hh n i).eq)
  · intro i
    exact tendsto_nhds_unique_of_eventuallyEq ((hu.mul (h i)).mul hu) tendsto_const_nhds
      (Eventually.of_forall fun n => hq n i)

/-- Fix the freedom of an observable on the kernel of the state. -/
def q (r : ℕ) (e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ))
    (θ : EuclideanSpace ℝ (Fin m)) (X : Fin m → Matrix (Fin d) (Fin d) ℂ) : Prop :=
  (∀ i, (X i).IsHermitian) ∧ ∀ i, ZhouSupp.K r e θ * X i * ZhouSupp.K r e θ = 0

theorem reduce (hΘo : IsOpen Θ) (hS : SpectralOn Θ ρ r lam e) (hθ : θ ∈ Θ)
    (W : Matrix (Fin m) (Fin m) ℝ) (X : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (hX : IsHolevoFeasible ρ θ X) :
    ∃ V, IsHolevoFeasible ρ θ V ∧ q r e θ V ∧
      holevoObjective ρ θ W V = holevoObjective ρ θ W X := by
  obtain ⟨V, hv, hq, he⟩ := project (ZhouSupp.herm hS hθ) (ZhouSupp.idemp hS hθ)
    (ZhouKernel.mixed hΘo hS hθ).1.isHermitian (ZhouSupp.zero hS hθ)
    (ZhouSupp.compress hΘo hS hθ) X hX
  refine ⟨V, hv, ⟨hv.1, hq⟩, ?_⟩
  unfold holevoObjective
  rw [he]

theorem zero (hS : SpectralOn Θ ρ r lam e) (hθ : θ ∈ Θ)
    (hq : q r e θ X) (hz : ∀ i, X i * ρ θ = 0) : X = 0 := by
  funext i
  have hR := ZhouSupp.fix hS hθ (X i) (hz i)
  have hL : ZhouSupp.K r e θ * X i = X i := by
    simpa only [conjTranspose_mul, (ZhouSupp.herm hS hθ).eq, (hq.1 i).eq] using
      congrArg Matrix.conjTranspose hR
  simpa only [hL, hR, Pi.zero_apply] using hq.2 i

theorem smul (hq : q r e θ X) (c : ℝ) : q r e θ (c • X) := by
  refine ⟨fun i => (hq.1 i).smul (show IsSelfAdjoint c from star_trivial c), ?_⟩
  intro i
  rw [Pi.smul_apply, Matrix.mul_smul, Matrix.smul_mul, hq.2, smul_zero]

theorem closed (hS : SpectralOn Θ ρ r lam e) (θ : EuclideanSpace ℝ (Fin m)) (hθ : θ ∈ Θ)
    (X : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (u : ℕ → EuclideanSpace ℝ (Fin m)) (v : ℕ → (Fin m → Matrix (Fin d) (Fin d) ℂ))
    (hu : Tendsto u atTop (𝓝 θ)) (hv : Tendsto v atTop (𝓝 X)) (huΘ : ∀ i, u i ∈ Θ)
    (hq : ∀ i, q r e (u i) (v i)) : q r e θ X := by
  have hu' : Tendsto u atTop (𝓝[Θ] θ) :=
    tendsto_nhdsWithin_iff.mpr ⟨hu, Eventually.of_forall huΘ⟩
  have hk : Tendsto (fun i => ZhouSupp.K r e (u i)) atTop (𝓝 (ZhouSupp.K r e θ)) :=
    ((ZhouSupp.cont hS) θ hθ).tendsto.comp hu'
  exact limit hk hv (fun i => (hq i).1) (fun i => (hq i).2)

end ZhouReduce

namespace ZhouMin
open Filter Topology Metric

variable {X Y : Type*} [MetricSpace X] [NormedAddCommGroup Y]
    {S : Set X} {p q : X → Y → Prop} {f : X → Y → ℝ}

/-- A strict lower bound on the admissible points of a compact set holds with
a positive margin for all nearby parameters, even if some fibers are empty. -/
private theorem compact_bound {K : Set Y} (hK : IsCompact K)
    {x : X} (hx : x ∈ S) (ho : IsOpen S)
    (hf : ContinuousOn (fun z : X × Y => f z.1 z.2) (S ×ˢ Set.univ))
    (hc : ∀ y : Y, ∀ u : ℕ → X, ∀ v : ℕ → Y,
      Tendsto u atTop (𝓝 x) → Tendsto v atTop (𝓝 y) → (∀ i, u i ∈ S) →
        (∀ i, q (u i) (v i)) → q x y)
    {b : ℝ} (h : ∀ y ∈ K, q x y → b < f x y) :
    ∃ a : ℝ, b < a ∧ ∀ᶠ z in 𝓝 x, ∀ y ∈ K, q z y → a ≤ f z y := by
  refine hK.induction_on (p := fun T => ∃ a : ℝ, b < a ∧
    ∀ᶠ z in 𝓝 x, ∀ y ∈ T, q z y → a ≤ f z y) ?_ ?_ ?_ ?_
  · exact ⟨b + 1, by linarith, by simp⟩
  · rintro s t hst ⟨a,ha,he⟩
    exact ⟨a,ha,he.mono fun _ hz y hy => hz y (hst hy)⟩
  · rintro s t ⟨a,ha,he⟩ ⟨c,hc',he'⟩
    refine ⟨min a c, lt_min ha hc', ?_⟩
    filter_upwards [he, he'] with z hz hz'
    rintro y (hy | hy) hq
    · exact (min_le_left _ _).trans (hz y hy hq)
    · exact (min_le_right _ _).trans (hz' y hy hq)
  · intro y hy
    have aux : ∃ a : ℝ, b < a ∧ ∀ᶠ z in 𝓝 (x,y), q z.1 z.2 → a ≤ f z.1 z.2 := by
      by_cases hq : q x y
      · obtain ⟨a,hba,haf⟩ := exists_between (h y hy hq)
        have ht := hf.continuousAt ((ho.prod isOpen_univ).mem_nhds
          (show (x,y) ∈ S ×ˢ Set.univ from ⟨hx,Set.mem_univ _⟩))
        exact ⟨a,hba, (ht.eventually (lt_mem_nhds haf)).mono fun _ hz _ => hz.le⟩
      · refine ⟨b + 1, by linarith, ?_⟩
        by_contra hh
        have he : ∀ᶠ z in 𝓝 (x,y), z.1 ∈ S :=
          continuousAt_fst.eventually (ho.eventually_mem hx)
        obtain ⟨w,hw,hmem⟩ := frequently_iff_seq_forall.mp ((not_eventually.mp hh).and_eventually he)
        exact hq (hc y _ _ hw.fst_nhds hw.snd_nhds (fun i => (hmem i).2)
          (fun i => (Classical.not_imp.mp (hmem i).1).1))
    obtain ⟨a,ha,hs⟩ := aux
    obtain ⟨δ,hδ,hδ'⟩ := Metric.eventually_nhds_iff.mp hs
    refine ⟨ball y δ, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds y hδ), a,ha, ?_⟩
    filter_upwards [ball_mem_nhds x hδ] with z hz
    intro w hw
    exact hδ' (y := (z,w)) (max_lt hz hw)

variable [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- Continuity of the infimum with continuously trackable feasible points and
a normalized representative for each attainable value. -/
theorem cont (ho : IsOpen S)
    (hf : ContinuousOn (fun z : X × Y => f z.1 z.2) (S ×ˢ Set.univ))
    (hp : ∀ x ∈ S, ∀ y : Y, ∀ u : ℕ → X, ∀ v : ℕ → Y,
      Tendsto u atTop (𝓝 x) → Tendsto v atTop (𝓝 y) → (∀ i, u i ∈ S) →
        (∀ i, p (u i) (v i)) → p x y)
    (hq : ∀ x ∈ S, ∀ y : Y, ∀ u : ℕ → X, ∀ v : ℕ → Y,
      Tendsto u atTop (𝓝 x) → Tendsto v atTop (𝓝 y) → (∀ i, u i ∈ S) →
        (∀ i, q (u i) (v i)) → q x y)
    (hn : ∀ x ∈ S, ∀ y, p x y → 0 ≤ f x y)
    (hr : ∀ x ∈ S, ∀ y, p x y → ∃ v, p x v ∧ q x v ∧ f x v = f x y)
    (hs : ∀ x ∈ S, ∀ y, q x y → ∀ c : ℝ, 0 < c →
      q x (c • y) ∧ f x (c • y) = c ^ 2 * f x y)
    (hpos : ∀ x ∈ S, ∀ y, q x y → y ≠ 0 → 0 < f x y)
    (hne : ∀ x ∈ S, ∃ y, p x y)
    (ht : ∀ x ∈ S, ∀ y, p x y → ∃ g : X → Y, ContinuousAt g x ∧ g x = y ∧
      ∀ᶠ z in 𝓝 x, p z (g z)) :
    ContinuousOn (fun x => sInf (f x '' {y | p x y})) S := by
  let V (x : X) := f x '' {y | p x y}
  have ne (x : X) (hx : x ∈ S) : (V x).Nonempty := by
    obtain ⟨y,hy⟩ := hne x hx
    exact ⟨_,y,hy,rfl⟩
  have bd (x : X) (hx : x ∈ S) : BddBelow (V x) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact hn x hx y hy
  refine ho.continuousOn_iff.mpr ?_
  intro x hx
  change Tendsto (fun x => sInf (V x)) (𝓝 x) (𝓝 (sInf (V x)))
  apply tendsto_order.mpr
  constructor
  · intro b hb
    obtain ⟨c,hc,he⟩ := compact_bound (isCompact_sphere (0 : Y) 1) hx ho hf (hq x hx)
      (b := 0) (by
        intro y hy hqy
        apply hpos x hx y hqy
        rintro rfl
        simp at hy)
    let R := Real.sqrt (sInf (V x) / c)
    obtain ⟨a,ha,ha'⟩ := compact_bound (isCompact_closedBall (0 : Y) R) hx ho hf
      (q := p) (hp x hx) (b := b) (fun y _ hy => hb.trans_le (csInf_le (bd x hx) ⟨y,hy,rfl⟩))
    filter_upwards [ho.eventually_mem hx,he,ha'] with z hz hcz haz
    refine (lt_min ha hb).trans_le (le_csInf (ne z hz) ?_)
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨v,hpv,hqv,hv⟩ := hr z hz y hy
    rw [← hv]
    by_cases hvR : ‖v‖ ≤ R
    · exact (min_le_left _ _).trans
        (haz v (by rwa [mem_closedBall, dist_zero_right]) hpv)
    have hv0 : 0 < ‖v‖ := (Real.sqrt_nonneg _).trans_lt (lt_of_not_ge hvR)
    obtain ⟨hqu,hu⟩ := hs z hz v hqv ‖v‖⁻¹ (inv_pos.mpr hv0)
    have hunit : ‖v‖⁻¹ • v ∈ sphere (0 : Y) 1 := by
      rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv0),
        inv_mul_cancel₀ hv0.ne']
    have H := hcz _ hunit hqu
    rw [hu, inv_pow, inv_mul_eq_div] at H
    have hR : sInf (V x) / c ≤ ‖v‖ ^ 2 :=
      (Real.sqrt_le_iff.mp (lt_of_not_ge hvR).le).2
    exact (min_le_right _ _).trans (((div_le_iff₀ hc).mp hR).trans
      (by rw [mul_comm]; exact (le_div_iff₀ (pow_pos hv0 _)).mp H))
  · intro b hb
    obtain ⟨_,⟨y,hy,rfl⟩,hb'⟩ := exists_lt_of_csInf_lt (ne x hx) hb
    obtain ⟨g,hg,rfl,he⟩ := ht x hx y hy
    have H := hf.continuousAt ((ho.prod isOpen_univ).mem_nhds
      (show (x,g x) ∈ S ×ˢ Set.univ from ⟨hx,Set.mem_univ _⟩))
    have hc : ContinuousAt (fun z => f z (g z)) x := H.tendsto.comp (tendsto_id.prodMk_nhds hg.tendsto)
    filter_upwards [ho.eventually_mem hx, he, hc.eventually (gt_mem_nhds hb')] with z hz hz' hlt
    exact (csInf_le (bd z hz) ⟨_,hz',rfl⟩).trans_lt hlt

end ZhouMin

namespace ZhouCF
open Matrix PurifMetrology
open scoped ComplexOrder

variable {m d r : ℕ}
    {Θ : Set (EuclideanSpace ℝ (Fin m))}
    {ρ : EuclideanSpace ℝ (Fin m) → Matrix (Fin d) (Fin d) ℂ}
    {lam : Fin d → EuclideanSpace ℝ (Fin m) → ℝ}
    {e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ)}

noncomputable def frame (e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ))
    (θ : EuclideanSpace ℝ (Fin m)) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun a k => e k θ a

noncomputable def D (ρ : EuclideanSpace ℝ (Fin m) → Matrix (Fin d) (Fin d) ℂ)
    (e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ))
    (θ : EuclideanSpace ℝ (Fin m)) (i : Fin m) : Matrix (Fin d) (Fin d) ℂ :=
  (frame e θ)ᴴ * pderiv ρ θ i * frame e θ

set_option maxHeartbeats 800000 in
/-- Computing the SLD pairing in the prescribed smooth eigenframe removes
the arbitrary eigenbasis choice in the definition of the QFIM. -/
theorem entry (ho : IsOpen Θ) (hS : SpectralOn Θ ρ r lam e)
    {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) (i j : Fin m) :
    qfim ρ θ i j = ∑ k : Fin d, ∑ l : Fin d,
      if k.val < r ∨ l.val < r then
        (2 * (D ρ e θ i k l * D ρ e θ j l k)).re / (lam k θ + lam l θ)
      else 0 := by
  obtain ⟨hp, hh, hk⟩ := ZhouKernel.mixed ho hS hθ
  obtain ⟨L, _, hs, ht⟩ := ZhouSLD.exists_sld hp hh hk
  let U := frame e θ
  have hu : Uᴴ * U = 1 := by
    ext k l : 1
    rw [Matrix.one_apply]
    exact hS.orthonormal θ hθ k l
  have hu' : U * Uᴴ = 1 := mul_eq_one_comm.mp hu
  let T := fun M : Matrix (Fin d) (Fin d) ℂ => Uᴴ * M * U
  have hm (M N : Matrix (Fin d) (Fin d) ℂ) : T (M * N) = T M * T N := by
    unfold T
    rw [Matrix.mul_assoc (Uᴴ * M), ← Matrix.mul_assoc U,
      ← Matrix.mul_assoc U, hu', Matrix.one_mul]
    simp only [Matrix.mul_assoc]
  have he : T (ρ θ) = diagonal (fun k => (lam k θ : ℂ)) := by
    have hd : ρ θ = U * diagonal (fun k => (lam k θ : ℂ)) * Uᴴ := by
      rw [hS.decomp θ hθ]
      ext a b : 1
      rw [Matrix.sum_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.mul_diagonal, Matrix.smul_apply, Matrix.vecMulVec_apply]
      change (lam k θ : ℂ) * (e k θ a * star (e k θ b)) =
        e k θ a * (lam k θ : ℂ) * star (e k θ b)
      ring
    unfold T
    rw [hd, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hu, Matrix.one_mul,
      Matrix.mul_assoc, hu, Matrix.mul_one]
  have heq (a : Fin m) (k l : Fin d) :
      ((lam k θ + lam l θ : ℝ) : ℂ) * T (L a) k l = 2 * D ρ e θ a k l := by
    have hh' : T (ρ θ * L a) + T (L a * ρ θ) = T (pderiv ρ θ a) + T (pderiv ρ θ a) := by
      have hep := congrArg T (hs a)
      simpa only [T, two_smul, Matrix.mul_add, Matrix.add_mul] using hep
    rw [hm, hm, he] at hh'
    have hf := congrArg (fun M => M k l) hh'
    rw [Complex.ofReal_add, add_mul, mul_comm (lam l θ : ℂ), two_mul]
    simp only [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal] at hf
    exact hf
  have hc : (T (L i) * D ρ e θ j).trace = (qfim ρ θ i j : ℂ) := by
    change (T (L i) * T (pderiv ρ θ j)).trace = _
    rw [← hm]
    unfold T
    rw [trace_mul_cycle, hu', Matrix.one_mul, ht]
  rw [← Complex.ofReal_re (qfim ρ θ i j), ← hc]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  by_cases hkl : k.val < r ∨ l.val < r
  · have hn (k : Fin d) : 0 ≤ lam k θ := by
      by_cases h : k.val < r
      · exact (hS.pos θ hθ k h).le
      · exact (hS.zero θ hθ k (le_of_not_gt h)).ge
    have hp' : 0 < lam k θ + lam l θ := hkl.elim
      (fun h => add_pos_of_pos_of_nonneg (hS.pos θ hθ k h) (hn l))
      (fun h => add_pos_of_nonneg_of_pos (hn k) (hS.pos θ hθ l h))
    rw [if_pos hkl, ← Complex.div_ofReal_re, ← mul_assoc, ← heq i k l, mul_assoc,
      mul_div_cancel_left₀ _ (by exact_mod_cast hp'.ne')]
  · rw [if_neg hkl]
    push Not at hkl
    have hf := heq j l k
    rw [hS.zero θ hθ l hkl.2, hS.zero θ hθ k hkl.1, add_zero, Complex.ofReal_zero,
      zero_mul] at hf
    have hz : D ρ e θ j l k = 0 := (mul_eq_zero.mp hf.symm).resolve_left (by norm_num)
    rw [hz, mul_zero, Complex.zero_re]

/-- Only pairs with at least one support index contribute on the entire
parameter domain. Each retained denominator stays positive there. -/
theorem qfim_cont (ho : IsOpen Θ) (hS : SpectralOn Θ ρ r lam e)
    (hd : ∀ i, ContinuousOn (fun θ => pderiv ρ θ i) Θ) :
    ContinuousOn (qfim ρ) Θ := by
  have hu : Continuous (fun θ : Θ => frame e θ.val) := by
    apply continuous_matrix
    intro a k
    exact continuousOn_iff_continuous_domRestrict.mp (hS.smooth_e k a).continuousOn
  have hc (i : Fin m) : Continuous (fun θ : Θ => D ρ e θ.val i) :=
    (hu.matrix_conjTranspose.matrix_mul
      (continuousOn_iff_continuous_domRestrict.mp (hd i))).matrix_mul hu
  have hl (k : Fin d) : Continuous (fun θ : Θ => lam k θ.val) :=
    continuousOn_iff_continuous_domRestrict.mp (hS.smooth_lam k).continuousOn
  rw [continuousOn_iff_continuous_domRestrict]
  apply continuous_matrix
  intro i j
  change Continuous (fun θ : Θ => qfim ρ θ.val i j)
  simp_rw [fun θ : Θ => entry ho hS θ.property i j]
  apply continuous_finsetSum
  intro k _
  apply continuous_finsetSum
  intro l _
  by_cases hkl : k.val < r ∨ l.val < r
  · simp only [if_pos hkl]
    refine Continuous.div ?_ ((hl k).add (hl l)) ?_
    · exact Complex.continuous_re.comp (continuous_const.mul
        (((hc i).matrix_elem k l).mul ((hc j).matrix_elem l k)))
    intro θ
    have hn (a : Fin d) : 0 ≤ lam a θ.val := by
      by_cases h : a.val < r
      · exact (hS.pos _ θ.property a h).le
      · exact (hS.zero _ θ.property a (le_of_not_gt h)).ge
    exact ne_of_gt (hkl.elim
      (fun h => add_pos_of_pos_of_nonneg (hS.pos _ θ.property k h) (hn l))
      (fun h => add_pos_of_nonneg_of_pos (hn k) (hS.pos _ θ.property l h)))
  · simp only [if_neg hkl]
    exact continuous_const

theorem cont (hA : AppendixA Θ ρ r lam e) (W : Matrix (Fin m) (Fin m) ℝ) :
    ContinuousOn (fun θ => Cf ρ θ W) Θ := by
  have hd := ZhouFeas.der hA.isOpen hA.regular.spectral
  have hc : Continuous (fun θ : Θ => qfim ρ θ.val) :=
    continuousOn_iff_continuous_domRestrict.mp (qfim_cont hA.isOpen hA.regular.spectral hd)
  have hi : Continuous (fun θ : Θ => (qfim ρ θ.val)⁻¹) := by
    rw [continuous_iff_continuousAt]
    intro θ
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp
      (hA.regular.qfim_posDef _ θ.property).isUnit
    have hri : ContinuousAt Ring.inverse (qfim ρ θ.val).det := by
      rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
      exact continuousAt_inv₀ hdet.ne_zero
    exact (continuousAt_matrix_inv _ hri).comp (f := fun y : Θ => qfim ρ y.val) hc.continuousAt
  rw [continuousOn_iff_continuous_domRestrict]
  exact (continuous_const.matrix_mul hi).matrix_trace

end ZhouCF

open Matrix PurifMetrology
open scoped ComplexOrder Matrix.Norms.L2Operator

theorem ZhouF1.cont {m d r : ℕ}
    (Θ : Set (EuclideanSpace ℝ (Fin m)))
    (ρ : EuclideanSpace ℝ (Fin m) → Matrix (Fin d) (Fin d) ℂ)
    (lam : Fin d → EuclideanSpace ℝ (Fin m) → ℝ)
    (e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ))
    (hA : AppendixA Θ ρ r lam e)
    (W : Matrix (Fin m) (Fin m) ℝ) (hW : W.PosDef) :
    ContinuousOn (fun θ => Cf ρ θ W) Θ ∧ ContinuousOn (fun θ => hcrb ρ θ W) Θ := by
  have ho := hA.isOpen
  have hS := hA.regular.spectral
  refine ⟨ZhouCF.cont hA W, ?_⟩
  have nonempty (θ) (ht : θ ∈ Θ) : ∃ X, IsHolevoFeasible ρ θ X := by
    obtain ⟨ha, da, ka⟩ := ZhouKernel.mixed ho hS ht
    have opt := ZhouVar.opt ha (hA.regular.qfim_posDef θ ht) (ZhouSLD.exists_sld ha da ka)
    choose X hX hresp _ using fun i : Fin m => (opt (fun j => if i = j then 1 else 0)).1
    refine ⟨X,hX,fun i j => ?_⟩
    simpa only [apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero] using hresp i j
  exact ZhouMin.cont (q := ZhouReduce.q r e) (p := IsHolevoFeasible ρ)
    (f := fun θ => holevoObjective ρ θ W) ho
    (ZhouObj.cont (ZhouFeas.rho ho hS) W) (ZhouFeas.closed ho hS) (ZhouReduce.closed hS)
    (fun θ ht X hX => ZhouObj.nonneg hW (ZhouKernel.mixed ho hS ht).1 hX.1)
    (fun θ ht => ZhouReduce.reduce ho hS ht W)
    (fun θ _ X hX c _ => ⟨ZhouReduce.smul hX c, ZhouObj.scale ρ θ W X c⟩)
    (fun θ ht X hX hn => by
      have hp := (ZhouKernel.mixed ho hS ht).1
      exact lt_of_le_of_ne (ZhouObj.nonneg hW hp hX.1) fun hz =>
        hn (ZhouReduce.zero hS ht hX (ZhouObj.zero hW hp hX.1 hz.symm)))
    nonempty (ZhouFeas.track ho hS)
end

section
namespace ZhouMin
open Metric
/-- A compact slice meeting every strict sublevel above the infimum
contains an exact minimizer. -/
theorem slice {Y : Type} [MetricSpace Y] [ProperSpace Y] {S : Set Y} {f : Y → ℝ}
    (hS : IsSeqClosed S) (hf : Continuous f) (hb : ∀ x ∈ S, 0 ≤ f x)
    (hne : S.Nonempty) (y : Y) (C : ℝ)
    (hs : ∀ x ∈ S, f x < sInf (f '' S) + 1 → ∃ z ∈ S, dist z y ≤ C ∧ f z = f x) :
    ∃ z ∈ S, dist z y ≤ C ∧ f z = sInf (f '' S) := by
  let T := closedBall y C ∩ S
  have hk : IsCompact T := (isCompact_closedBall _ _).inter_right hS.isClosed
  have ha : ∀ b, sInf (f '' S) < b → ∃ z ∈ T, f z < b := by
    intro b h
    obtain ⟨_,⟨x,hx,rfl⟩,hlt⟩ := exists_lt_of_csInf_lt (hne.image f) (lt_min h (lt_add_one _))
    obtain ⟨z,hz,hc,he⟩ := hs x hx (lt_min_iff.mp hlt).2
    exact ⟨z, ⟨mem_closedBall.mpr hc,hz⟩, he.trans_lt (lt_min_iff.mp hlt).1⟩
  obtain ⟨x,hx,_⟩ := ha _ (lt_add_one _)
  obtain ⟨z,hz,hm⟩ := hk.exists_isMinOn ⟨x,hx⟩ hf.continuousOn
  have hd : BddBelow (f '' S) := by
    refine ⟨0,?_⟩
    rintro _ ⟨v,hv,rfl⟩
    exact hb v hv
  refine ⟨z,hz.2,mem_closedBall.mp hz.1, le_antisymm ?_ (csInf_le hd ⟨z,hz.2,rfl⟩)⟩
  by_contra! hh
  obtain ⟨w,hw,hW⟩ := ha _ hh
  exact hW.not_ge (hm hw)
end ZhouMin
end

section
namespace ZhouMinimizer
open Matrix PurifMetrology Filter Metric Topology
open scoped ComplexOrder Matrix.Norms.Elementwise
variable {m d r : ℕ} {Θ Θd : Set (EuclideanSpace ℝ (Fin m))}
    {ρ : EuclideanSpace ℝ (Fin m) → Matrix (Fin d) (Fin d) ℂ}
    {lam : Fin d → EuclideanSpace ℝ (Fin m) → ℝ}
    {e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ)}
    {W : Matrix (Fin m) (Fin m) ℝ}
    (hA : AppendixA_Thm2 Θ Θd ρ r lam e)
    (hW : W.PosDef)

open scoped MatrixOrder Matrix.Norms.L2Operator in
lemma gram_zero {t} {X : Fin m → Matrix (Fin d) (Fin d) ℂ} (hp : (ρ t).PosSemidef)
    (hx : ∀ i, (X i).IsHermitian) (he : (Zmat ρ t X).map Complex.re = 0) : ∀ i, X i * ρ t = 0 := by
  intro i
  have aux : X i * ρ t * (X i)ᴴ = 0 := by
    have hps := hp.mul_mul_conjTranspose_same (X i)
    apply hps.trace_eq_zero_iff.mp
    apply Complex.ext
    · rw [(hx i).eq, Matrix.trace_mul_cycle, Matrix.trace_mul_cycle]
      exact congrArg (fun Z => Z i i) he
    · exact (Complex.nonneg_iff.mp hps.trace_nonneg).2.symm
  let R := CFC.sqrt (ρ t)
  have hR : R * R = ρ t := CFC.sqrt_mul_sqrt_self (ρ t) hp.nonneg
  have hRh : Rᴴ = R := (CFC.sqrt_nonneg (ρ t)).posSemidef.isHermitian.eq
  have hzero : X i * R = 0 := by
    rw [← trace_mul_conjTranspose_self_eq_zero_iff, conjTranspose_mul, hRh,
      ← Matrix.mul_assoc, Matrix.mul_assoc (X i) R, hR, aux, trace_zero]
  rw [← hR, ← Matrix.mul_assoc, hzero, zero_mul]

include hA
theorem extA : AppendixA Θd ρ r lam e :=
  ⟨hA.isOpen_ext, hA.isBounded_ext, hA.regular⟩

theorem feasible (t) (ht : t ∈ Θd) : ∃ X, IsHolevoFeasible ρ t X := by
  obtain ⟨ha, da, ka⟩ := ZhouKernel.mixed hA.isOpen_ext hA.regular.spectral ht
  have opt := ZhouVar.opt ha (hA.regular.qfim_posDef t ht) (ZhouSLD.exists_sld ha da ka)
  choose X hX hresp _ using fun i : Fin m => (opt (fun j => if i = j then 1 else 0)).1
  refine ⟨X,hX,fun i j => ?_⟩
  simpa only [apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero] using hresp i j

theorem invCont : ContinuousOn (fun t => (qfim ρ t)⁻¹) (closure Θ) := by
  have hd := ZhouFeas.der hA.isOpen_ext hA.regular.spectral
  have hc : Continuous (fun t : Θd => qfim ρ t.val) :=
    continuousOn_iff_continuous_domRestrict.mp
      (ZhouCF.qfim_cont hA.isOpen_ext hA.regular.spectral hd)
  apply ContinuousOn.mono _ hA.closure_subset
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
  intro t
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (hA.regular.qfim_posDef _ t.property).isUnit
  have hri : ContinuousAt Ring.inverse (qfim ρ t.val).det := by
    rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ hdet.ne_zero
  exact (continuousAt_matrix_inv _ hri).comp (f := fun y : Θd => qfim ρ y.val) hc.continuousAt

theorem projected {t} (ht : t ∈ Θd) (X) (hx : IsHolevoFeasible ρ t X) :
    ∃ Y, IsHolevoFeasible ρ t Y ∧ ZhouReduce.q r e t Y ∧ Zmat ρ t Y = Zmat ρ t X := by
  have hs := hA.regular.spectral
  obtain ⟨V,hv,hq,he⟩ := ZhouReduce.project (ZhouSupp.herm hs ht) (ZhouSupp.idemp hs ht)
    (ZhouKernel.mixed hA.isOpen_ext hs ht).1.isHermitian (ZhouSupp.zero hs ht)
    (ZhouSupp.compress hA.isOpen_ext hs ht) X hx
  exact ⟨V,hv,⟨hv.1,hq⟩,he⟩

include hW in
theorem bound (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ closure Θ, ∀ X, ZhouReduce.q r e t X →
    (W * (Zmat ρ t X).map Complex.re).trace ≤ B → ‖X‖ ≤ C := by
  let Y := Fin m → Matrix (Fin d) (Fin d) ℂ
  let K := {z : EuclideanSpace ℝ (Fin m) × Y |
    z.1 ∈ closure Θ ∧ z.2 ∈ sphere (0 : Y) 1 ∧ ZhouReduce.q r e z.1 z.2}
  have hk : IsCompact K := by
    refine (hA.isBounded.isCompact_closure.prod (isCompact_sphere (0 : Y) 1)).of_isClosed_subset
      (IsSeqClosed.isClosed ?_) (fun _ hz => ⟨hz.1,hz.2.1⟩)
    intro u z hu h
    have ht := isClosed_closure.isSeqClosed (fun i => (hu i).1) h.fst_nhds
    exact ⟨ht, isClosed_sphere.isSeqClosed (fun i => (hu i).2.1) h.snd_nhds,
      ZhouReduce.closed hA.regular.spectral _ (hA.closure_subset ht) _ _ _ h.fst_nhds h.snd_nhds
        (fun i => hA.closure_subset (hu i).1) (fun i => (hu i).2.2)⟩
  let f (z : EuclideanSpace ℝ (Fin m) × Y) := (W * (Zmat ρ z.1 z.2).map Complex.re).trace
  have hc : ContinuousOn f K := by
    rw [continuousOn_iff_continuous_domRestrict]
    have cp : Continuous (fun z : K => ρ z.val.1) :=
      (ZhouFeas.rho hA.isOpen_ext hA.regular.spectral).comp_continuous
        continuous_subtype_val.fst (fun z => hA.closure_subset z.property.1)
    have cx (i : Fin m) : Continuous (fun z : K => z.val.2 i) :=
      (continuous_apply i).comp continuous_subtype_val.snd
    have cz : Continuous (fun z : K => Zmat ρ z.val.1 z.val.2) := by
      apply continuous_matrix
      intro i j
      exact ((cp.matrix_mul (cx i)).matrix_mul (cx j)).matrix_trace
    exact (continuous_const.matrix_mul (cz.matrix_map Complex.continuous_re)).matrix_trace
  obtain ⟨a,ha,ha'⟩ := hk.exists_forall_le' hc (a := 0) (by
    rintro ⟨t,X⟩ ⟨ht,hn,hq⟩
    have hp := (ZhouKernel.mixed hA.isOpen_ext hA.regular.spectral (hA.closure_subset ht)).1
    obtain ⟨h1,h2⟩ := ZhouObj.wt hW (ZhouObj.gram hp hq.1)
    refine lt_of_le_of_ne h1 fun hz => ?_
    have he := h2 hz.symm
    have hh : ∀ i, X i * ρ t = 0 := by
      exact gram_zero hp hq.1 he
    have hz' : X = 0 := ZhouReduce.zero hA.regular.spectral (hA.closure_subset ht) hq hh
    change X ∈ sphere (0 : Y) 1 at hn
    simp [hz'] at hn)
  refine ⟨Real.sqrt (B/a) + 1, by positivity, ?_⟩
  intro t ht X hX hb
  by_cases hx : X = 0
  · rw [hx, norm_zero]; positivity
  have hn := norm_pos_iff.mpr hx
  have hk' : (t, ‖X‖⁻¹ • X) ∈ K := by
    refine ⟨ht,?_,ZhouReduce.smul hX _⟩
    rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn),
      inv_mul_cancel₀ hn.ne']
  have hn' := ha' _ hk'
  have hz : Zmat ρ t (‖X‖⁻¹ • X) = (‖X‖⁻¹)^2 • Zmat ρ t X := by
    ext i j : 1
    simp only [Zmat, Matrix.of_apply, Pi.smul_apply, Matrix.smul_apply, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.trace_smul, smul_smul, sq]
  change a ≤ (W * (Zmat ρ t (‖X‖⁻¹ • X)).map Complex.re).trace at hn'
  rw [hz, Matrix.map_smul _ _ (Complex.smul_re _), Matrix.mul_smul, Matrix.trace_smul,
    smul_eq_mul, inv_pow, inv_mul_eq_div] at hn'
  have hq := ((le_div_iff₀ (pow_pos hn _)).mp hn').trans hb
  exact (Real.le_sqrt_of_sq_le ((le_div_iff₀ ha).mpr (by rwa [mul_comm]))).trans
    (le_add_of_nonneg_right zero_le_one)
end ZhouMinimizer
end

section
namespace ZhouOptimal
open PurifMetrology Matrix ZhouMinimizer Filter Topology Metric
open scoped Matrix.Norms.Elementwise ComplexOrder
variable {m d r : ℕ} {Θ Θd : Set (EuclideanSpace ℝ (Fin m))}
    {ρ : EuclideanSpace ℝ (Fin m) → Matrix (Fin d) (Fin d) ℂ}
    {lam : Fin d → EuclideanSpace ℝ (Fin m) → ℝ}
    {e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ)}
    {W : Matrix (Fin m) (Fin m) ℝ}
    (hA : AppendixA_Thm2 Θ Θd ρ r lam e)

include hA
set_option maxHeartbeats 800000 in
/-- A minimizer can be selected with a single uniform bound. Only the
kernel-reduced representatives are needed in this optimization. -/
theorem weighted (hW : W.PosDef) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ closure Θ, ∃ X, IsHolevoFeasible ρ t X ∧ ‖X‖ ≤ C ∧
      holevoObjective ρ t W X = hcrb ρ t W := by
  have hc := (ZhouF1.cont Θd ρ lam e (extA hA) W hW).2.mono hA.closure_subset
  obtain ⟨B,hB⟩ := hA.isBounded.isCompact_closure.exists_bound_of_continuousOn hc
  obtain ⟨C,hC,hC'⟩ := bound hA hW (B+1)
  refine ⟨C,hC,?_⟩
  intro t ht
  have ht' := hA.closure_subset ht
  let f := holevoObjective ρ t W
  let S := {X | IsHolevoFeasible ρ t X}
  have hs : IsSeqClosed S := by
    intro u y hu h
    exact ZhouFeas.closed hA.isOpen_ext hA.regular.spectral t ht' y (fun _ => t) u
      tendsto_const_nhds h (fun _ => ht') hu
  have hf : Continuous f := by
    have h := ZhouObj.cont (ZhouFeas.rho hA.isOpen_ext hA.regular.spectral) W
    exact h.comp_continuous (f := fun X => (t,X)) (continuous_const.prodMk continuous_id)
      (fun _ => ⟨ht',Set.mem_univ _⟩)
  have hb (Z) (hz : Z ∈ S) : 0 ≤ f Z :=
    ZhouObj.nonneg hW (ZhouKernel.mixed hA.isOpen_ext hA.regular.spectral ht').1 hz.1
  have ha : ∀ X ∈ S, f X < sInf (f '' S) + 1 → ∃ Y ∈ S, dist Y 0 ≤ C ∧ f Y = f X := by
    intro X hx hlt
    obtain ⟨Y,hy,hq,he⟩ := projected hA ht' X hx
    have he' : f Y = f X := by unfold f holevoObjective; rw [he]
    refine ⟨Y,hy,?_,he'⟩
    rw [dist_zero_right]
    apply hC' t ht Y hq
    have hB' : hcrb ρ t W ≤ B := (le_abs_self _).trans (hB t ht)
    have hh : (W * (Zmat ρ t Y).map Complex.re).trace ≤ f Y :=
      le_add_of_nonneg_right (ZhouObj.trace_nonneg _)
    exact hh.trans (he'.le.trans (hlt.le.trans (add_le_add_left hB' 1)))
  obtain ⟨Y,hy,hyc,he⟩ := ZhouMin.slice hs hf hb (feasible hA t ht') 0 C ha
  exact ⟨Y,hy,by rwa [dist_zero_right] at hyc,he⟩

/-- The SLD dual family realizes all entries of the inverse Fisher matrix
in a single complex Gram matrix. -/
theorem dual (t) (ht : t ∈ Θd) : ∃ X, IsHolevoFeasible ρ t X ∧
    (Zmat ρ t X).map Complex.re = (qfim ρ t)⁻¹ := by
  obtain ⟨ha,da,ka⟩ := ZhouKernel.mixed hA.isOpen_ext hA.regular.spectral ht
  obtain ⟨L,hherm,hsld,hgram⟩ := ZhouSLD.exists_sld ha da ka
  have hq := hA.regular.qfim_posDef t ht
  let J := (qfim ρ t)⁻¹
  let X (i : Fin m) := ∑ k, J i k • L k
  have hX (i) : (X i).IsHermitian := by
    simp [IsHermitian, X, Matrix.conjTranspose_sum, fun k => (hherm k).eq]
  have hresp (i j) : (X i * pderiv ρ t j).trace = if i = j then 1 else 0 := by
    have hc : J * qfim ρ t = 1 :=
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hq.isUnit)
    have hij := congrArg (fun M => M i j) hc
    change (J * qfim ρ t) i j = (1 : Matrix (Fin m) (Fin m) ℝ) i j at hij
    simp only [X, Matrix.sum_mul, Matrix.smul_mul, trace_sum, trace_smul, hgram, Complex.real_smul]
    simpa [Matrix.mul_apply, Matrix.one_apply, apply_ite Complex.ofReal] using
      congrArg Complex.ofReal hij
  refine ⟨X,⟨hX,hresp⟩,?_⟩
  ext i j
  have he : star (ρ t * X i * X j).trace = (ρ t * X j * X i).trace := by
    rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_mul, (hX i).eq,
      (hX j).eq, ha.isHermitian.eq, ← Matrix.mul_assoc, Matrix.trace_mul_cycle]
  have hc : (ρ t * X i * X j).trace.re = (ρ t * X j * X i).trace.re := by
    rw [← he]; simp
  have hi (k : Fin m) : (ρ t * L k * X j).trace.re + (ρ t * X j * L k).trace.re =
      2 * (if j = k then (1 : ℝ) else 0) := by
    rw [← Complex.add_re, trace_mul_cycle (ρ t) (X j) (L k), ← trace_add, ← Matrix.add_mul,
        hsld, two_smul, Matrix.add_mul, trace_add, trace_mul_comm (pderiv ρ t k) (X j), hresp]
    split <;> norm_num
  have hc' : (ρ t * X i * X j).trace.re + (ρ t * X j * X i).trace.re = 2 * J i j := by
    conv_lhs => lhs; arg 1; arg 1; lhs; rhs; unfold X
    conv_lhs => rhs; arg 1; arg 1; rhs; unfold X
    simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.mul_smul, Matrix.smul_mul,
      trace_sum, trace_smul, Complex.re_sum, Complex.smul_re, smul_eq_mul,
      ← Finset.sum_add_distrib, ← mul_add, hi]
    simp [mul_comm]
  change (ρ t * X i * X j).trace.re = J i j
  linarith

theorem independent :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ closure Θ, ∃ X, IsHolevoFeasible ρ t X ∧ ‖X‖ ≤ C ∧
      (Zmat ρ t X).map Complex.re = (qfim ρ t)⁻¹ := by
  have hc := (ZhouCF.cont (extA hA) 1).mono hA.closure_subset
  obtain ⟨B,hB⟩ := hA.isBounded.isCompact_closure.exists_bound_of_continuousOn hc
  obtain ⟨C,hC,hC'⟩ := bound hA Matrix.PosDef.one B
  refine ⟨C,hC,?_⟩
  intro t ht
  have ht' := hA.closure_subset ht
  obtain ⟨X,hx,hz⟩ := dual hA t ht'
  obtain ⟨Y,hy,hq,he⟩ := projected hA ht' X hx
  rw [← he] at hz
  refine ⟨Y,hy,hC' t ht Y hq ?_,hz⟩
  rw [hz]
  exact (le_abs_self _).trans (hB t ht)

end ZhouOptimal
end

section
/-! Real covariance completions for the two versions of Theorem 2.
The skew part of the weighted Gram matrix determines the extra covariance. -/

namespace ZhouSlack
open Matrix PurifMetrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
variable {m : ℕ}
variable {Z : Matrix (Fin m) (Fin m) ℂ} {W : Matrix (Fin m) (Fin m) ℝ}

/-- The unweighted measurement target is twice the real Gram matrix. The
slack is the transpose of the original Gram matrix. -/
lemma twice (hZ : Z.PosSemidef) :
    (((2 : ℝ) • Z.map Complex.re).map Complex.ofReal - Z).PosSemidef := by
  suffices (((2 : ℝ) • Z.map Complex.re).map Complex.ofReal - Z) = Zᵀ by
    rw [this]
    exact hZ.transpose
  ext i j : 1
  change (↑((2 : ℝ) * (Z i j).re) : ℂ) - Z i j = Z j i
  have he : star (Z i j) = Z j i := hZ.isHermitian.apply j i
  rw [← he, Complex.star_def, ← Complex.add_conj, add_sub_cancel_left]

lemma cast_mul (A B : Matrix (Fin m) (Fin m) ℝ) : (A * B).map Complex.ofReal =
    A.map Complex.ofReal * B.map Complex.ofReal :=
  Matrix.map_mul (f := Complex.ofRealHom)

lemma cast_adjoint (A : Matrix (Fin m) (Fin m) ℝ) : Aᴴ.map Complex.ofReal = (A.map Complex.ofReal)ᴴ :=
  Matrix.conjTranspose_map _ (fun a => by simp)

lemma cast_nonneg {A : Matrix (Fin m) (Fin m) ℝ} (h : 0 ≤ A) : 0 ≤ A.map Complex.ofReal := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h
  rw [Matrix.star_eq_conjTranspose, cast_mul, cast_adjoint]
  exact (posSemidef_conjTranspose_mul_self _).nonneg

/-- Multiplying a real matrix by i preserves its modulus, including for singular matrices. -/
lemma abs_imag (A : Matrix (Fin m) (Fin m) ℝ) :
    CFC.abs (Complex.I • A.map Complex.ofReal) = (CFC.abs A).map Complex.ofReal := by
  rw [CFC.abs, CFC.sqrt_eq_iff _ _ (star_mul_self_nonneg _) (cast_nonneg (CFC.abs_nonneg _)),
    ← cast_mul, CFC.abs_mul_abs, Matrix.star_eq_conjTranspose, cast_mul, cast_adjoint,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, Complex.star_def, Complex.conj_I, neg_mul, Complex.I_mul_I, neg_neg, one_smul]

/-- For skew-symmetric A, |A| minus iA is positive semidefinite. -/
lemma abs_slack (A : Matrix (Fin m) (Fin m) ℝ) (hA : Aᴴ = -A) :
    ((CFC.abs A).map Complex.ofReal - Complex.I • A.map Complex.ofReal).PosSemidef := by
  have hh : IsSelfAdjoint (Complex.I • A.map Complex.ofReal) := by
    change (Complex.I • A.map Complex.ofReal)ᴴ = _
    rw [Matrix.conjTranspose_smul, ← cast_adjoint, hA, Matrix.map_neg _ Complex.ofReal_neg,
      Complex.star_def, Complex.conj_I, neg_smul, smul_neg, neg_neg]
  rw [← abs_imag, CFC.abs_sub_self _ hh, two_smul]
  exact (add_nonneg (CFC.negPart_nonneg _) (CFC.negPart_nonneg _)).posSemidef

lemma skew (hZ : Z.IsHermitian) : (Z.map Complex.im)ᴴ = -Z.map Complex.im := by
  ext i j
  have he : star (Z i j) = Z j i := hZ.apply j i
  simp only [Matrix.conjTranspose_apply, Matrix.map_apply, star_trivial,
    Matrix.neg_apply, ← he, Complex.star_def, Complex.conj_im]

lemma split (Z : Matrix (Fin m) (Fin m) ℂ) :
    Z = (Z.map Complex.re).map Complex.ofReal + Complex.I • (Z.map Complex.im).map Complex.ofReal := by
  ext i j : 1
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
    mul_comm Complex.I, Complex.re_add_im]

/-- The expression involves no choice of eigenframe for the input Z. -/
def target (Z : Matrix (Fin m) (Fin m) ℂ) (W : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  let S := CFC.sqrt W
  Z.map Complex.re + S⁻¹ * CFC.abs (S * Z.map Complex.im * S) * S⁻¹

lemma continuous_target (W : Matrix (Fin m) (Fin m) ℝ) : Continuous (fun Z : Matrix (Fin m) (Fin m) ℂ => target Z W) := by
  have hc := continuous_const (X := Matrix (Fin m) (Fin m) ℂ) (y := CFC.sqrt W)
  have hi := continuous_const (X := Matrix (Fin m) (Fin m) ℂ) (y := (CFC.sqrt W)⁻¹)
  exact (continuous_id.matrix_map Complex.continuous_re).add
    ((hi.mul (CFC.continuous_abs.comp
      ((hc.mul (continuous_id.matrix_map Complex.continuous_im)).mul hc))).mul hi)

lemma sqrt_spectral {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Matrix ι ι ℝ}
    (hW : W.PosSemidef) : CFC.sqrt W = hW.isHermitian.cfc Real.sqrt := by
  rw [CFC.sqrt_eq_cfc, cfc_nnreal_eq_real _ W hW.nonneg, hW.isHermitian.cfc_eq]
  congr 1
  funext x
  simp [Real.coe_sqrt]
  rcases le_total 0 x with h|h
  · rw [max_eq_left h]
  rw [max_eq_right h, Real.sqrt_zero, Real.sqrt_eq_zero_of_nonpos h]

lemma sum_sqrt {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Matrix ι ι ℝ}
    (hW : W.PosSemidef) : (CFC.sqrt W).trace =
      ∑ i, Real.sqrt (hW.isHermitian.eigenvalues i) := by
  rw [sqrt_spectral hW, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    Matrix.trace_mul_cycle, hW.isHermitian.eigenvectorUnitary.2.1, Matrix.one_mul]
  simp [trace]

lemma sqrt_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Matrix ι ι ℝ}
    (hW : W.PosSemidef) : psdSqrt W = CFC.sqrt W := by
  rw [psdSqrt, dif_pos hW.isHermitian, sqrt_spectral hW, Matrix.IsHermitian.cfc,
    Unitary.conjStarAlgAut_apply]
  rfl

lemma norm_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    traceNorm A = (CFC.sqrt (Aᵀ * A)).trace := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial, sum_sqrt (posSemidef_conjTranspose_mul_self A)]
  rfl

lemma sqrt_unit (hW : W.PosDef) : IsUnit (CFC.sqrt W).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp
    ((CFC.isUnit_sqrt_iff W hW.posSemidef.nonneg).mpr hW.isUnit)

lemma target_slack (hZ : Z.IsHermitian) (hW : W.PosDef) :
    ((target Z W).map Complex.ofReal - Z).PosSemidef := by
  let S := CFC.sqrt W
  let A := S * Z.map Complex.im * S
  have hs : S.IsHermitian := (CFC.sqrt_nonneg W).posSemidef.isHermitian
  have hu : IsUnit S.det := sqrt_unit hW
  have ha : Aᴴ = -A := by
    unfold A
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hs.eq, skew hZ, neg_mul, mul_neg, Matrix.mul_assoc]
  have huA : S⁻¹ * A * S⁻¹ = Z.map Complex.im := by
    unfold A
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu,
      Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
  have hp := (abs_slack A ha).mul_mul_conjTranspose_same (S⁻¹.map Complex.ofReal)
  rw [← cast_adjoint, hs.inv.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
    Matrix.smul_mul, ← cast_mul, ← cast_mul, ← cast_mul, ← cast_mul, huA] at hp
  change ((Z.map Complex.re + S⁻¹ * CFC.abs A * S⁻¹).map Complex.ofReal - Z).PosSemidef
  rw [Matrix.map_add _ Complex.ofReal_add]
  convert hp using 1
  conv_lhs => rhs; rw [split Z]
  abel

lemma trace_target (Z : Matrix (Fin m) (Fin m) ℂ) (hW : W.PosDef) :
    (W * target Z W).trace = (W * Z.map Complex.re).trace +
      traceNorm (psdSqrt W * Z.map Complex.im * psdSqrt W) := by
  let S := CFC.sqrt W
  let A := S * Z.map Complex.im * S
  have hu : IsUnit S.det := sqrt_unit hW
  have hs : S * S = W := CFC.sqrt_mul_sqrt_self W hW.posSemidef.nonneg
  have hh : S * (S⁻¹ * CFC.abs A * S⁻¹) * S = CFC.abs A := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu,
      Matrix.one_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]
  rw [sqrt_eq hW.posSemidef]
  change (W * (Z.map Complex.re + S⁻¹ * CFC.abs A * S⁻¹)).trace =
    (W * Z.map Complex.re).trace + traceNorm A
  rw [Matrix.mul_add, Matrix.trace_add, ← hs, ← Matrix.trace_mul_cycle S (S⁻¹ * CFC.abs A * S⁻¹) S, hh, norm_eq,
    CFC.abs, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]

theorem weighted (hZ : Z.IsHermitian) (hW : W.PosDef) :
    ∃ V : Matrix (Fin m) (Fin m) ℝ, (V.map Complex.ofReal - Z).PosSemidef ∧
      (W * V).trace = (W * Z.map Complex.re).trace +
        traceNorm (psdSqrt W * Z.map Complex.im * psdSqrt W) :=
  ⟨target Z W, target_slack hZ hW, trace_target Z hW⟩

end
end ZhouSlack
end

section
namespace ZhouTrace
open Matrix
variable {m d r : ℕ}

/-- Summing over the environment contracts the two columns of the unitary. -/
theorem traceColumns (U : Matrix.unitaryGroup (Fin r) ℂ) (X Y : Fin r → ℂ) :
    (∑ c, (∑ j, X j * U.val c j) * star (∑ k, Y k * U.val c k)) =
    ∑ j, X j * star (Y j) := by
  simp only [star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Fintype.sum_congr _ _ fun j => ?_
  rw [Finset.sum_comm]
  trans ∑ k, (X k * star (Y j)) * ((1 : Matrix (Fin r) (Fin r) ℂ) j k)
  · rw [← Matrix.UnitaryGroup.star_mul_self U]
    refine Fintype.sum_congr _ _ fun k => ?_
    simp only [Matrix.mul_apply, Matrix.star_apply, Finset.mul_sum]
    refine Fintype.sum_congr _ _ fun c => ?_
    ring
  · simp [Matrix.one_apply]

open PurifMetrology
variable {S : Set (EuclideanSpace ℝ (Fin m))}
    {ρ : EuclideanSpace ℝ (Fin m) → Matrix (Fin d) (Fin d) ℂ}
    {lam : Fin d → EuclideanSpace ℝ (Fin m) → ℝ}
    {e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ)}
    {θ : EuclideanSpace ℝ (Fin m)}

/-- The marginal of the purification is independent of the environmental unitary. -/
theorem partialTrace (hrd : r ≤ d) (hS : SpectralOn S ρ r lam e) (hθ : θ ∈ S)
    (U : Matrix.unitaryGroup (Fin r) ℂ) (a b : Fin d) :
    (∑ c, purU hrd lam e θ U (a,c) * star (purU hrd lam e θ U (b,c))) = ρ θ a b := by
  let X (x : Fin d) (j : Fin r) :=
    (Real.sqrt (lam (Fin.castLE hrd j) θ) : ℂ) * e (Fin.castLE hrd j) θ x
  refine (traceColumns U (X a) (X b)).trans ?_
  rw [hS.decomp θ hθ, Matrix.sum_apply]
  apply Fintype.sum_of_injective (Fin.castLE hrd) (Fin.castLE_injective hrd)
  · intro i hi
    have hz : r ≤ i.val := by
      by_contra! h
      exact hi ⟨⟨i.val,h⟩,rfl⟩
    simp [hS.zero θ hθ i hz]
  · intro j
    have hpos := hS.pos θ hθ (Fin.castLE hrd j) j.isLt
    have hs : (Real.sqrt (lam (Fin.castLE hrd j) θ) : ℂ) ^ 2 = lam (Fin.castLE hrd j) θ := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hpos.le]
    simp only [X, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul,
      star_mul, Complex.star_def, Complex.conj_ofReal]
    rw [← hs]
    ring

/-- The trace condition normalizes the purified vector. -/
theorem norm (hrd : r ≤ d) (hS : SpectralOn S ρ r lam e) (hθ : θ ∈ S)
    (U : Matrix.unitaryGroup (Fin r) ℂ) :
    star (purU hrd lam e θ U) ⬝ᵥ purU hrd lam e θ U = 1 := by
  rw [dotProduct, Fintype.sum_prod_type]
  refine Eq.trans ?_ (hS.trace_one θ hθ)
  refine Fintype.sum_congr _ _ fun a => ?_
  refine Eq.trans ?_ (partialTrace hrd hS hθ U a a)
  refine Fintype.sum_congr _ _ fun c => ?_
  exact mul_comm _ _

end ZhouTrace
end

section
namespace ZhouLift
open Matrix PurifMetrology
variable {d r : ℕ}

/-- Act on the system and leave the environment untouched. -/
noncomputable def lift (X : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d × Fin r) (Fin d × Fin r) ℂ :=
  Matrix.kronecker X (1 : Matrix (Fin r) (Fin r) ℂ)

theorem herm {X : Matrix (Fin d) (Fin d) ℂ} (hX : X.IsHermitian) :
    (lift (r := r) X).IsHermitian := by
  rw [IsHermitian, lift, Matrix.kronecker, Matrix.conjTranspose_kronecker, hX.eq, Matrix.conjTranspose_one]

theorem mulVec (X : Matrix (Fin d) (Fin d) ℂ) (v : Fin d × Fin r → ℂ)
    (a : Fin d) (b : Fin r) :
    (lift X *ᵥ v) (a,b) = ∑ j, X a j * v (j,b) := by
  simp [lift, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply,
    mul_ite, ite_mul]

theorem mul (X Y : Matrix (Fin d) (Fin d) ℂ) :
    lift (r := r) X * lift Y = lift (X * Y) := by
  unfold lift Matrix.kronecker
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]

/-- Pairing a lifted observable against a bipartite matrix only needs the
partial trace over the second register. -/
theorem contract (X : Matrix (Fin d) (Fin d) ℂ)
    (A : Matrix (Fin d × Fin r) (Fin d × Fin r) ℂ) :
    (lift X * A).trace = ∑ i, ∑ j, X i j * ∑ k, A (j,k) (i,k) := by
  rw [Matrix.trace, Fintype.sum_prod_type]
  refine Fintype.sum_congr _ _ fun i => ?_
  trans ∑ k, ∑ j, X i j * A (j,k) (i,k)
  · refine Fintype.sum_congr _ _ fun k => ?_
    exact mulVec X (fun p => A p (i,k)) i k
  · rw [Finset.sum_comm]
    simp only [Finset.mul_sum]

end ZhouLift
end

section
namespace ZhouAvg
open Filter Topology MeasureTheory

variable {G : Type*} [MeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ]

/-- A uniform bound on the conditional error survives probability averaging.
The score may have either sign and may include an arbitrary deterministic scale. -/
theorem bound {Ω : Type*} [Fintype Ω] (p : G → Ω → ℝ) (f : Ω → ℝ) (L ε : ℝ)
    (hp : ∀ o, Integrable (fun g => p g o) μ)
    (hu : ∀ g, |(∑ o, p g o * f o) - L| ≤ ε) :
    |(∑ o, (∫ g, p g o ∂μ) * f o) - L| ≤ ε := by
  have hterm : ∀ o ∈ Finset.univ, Integrable (fun g => p g o * f o) μ :=
    fun o _ => (hp o).mul_const (f o)
  have h : ∀ᵐ g ∂μ, ‖(∑ o, p g o * f o) - L‖ ≤ ε :=
    Eventually.of_forall fun g => by simpa only [Real.norm_eq_abs] using hu g
  have hn := norm_integral_le_of_norm_le_const h
  rw [integral_sub (integrable_finsetSum _ hterm) (integrable_const L),
    integral_finsetSum _ hterm] at hn
  simpa [integral_mul_const, Real.norm_eq_abs] using hn

/-- Uniform conditional convergence implies convergence for the averaged
outcome weights, even if the finite outcome space changes with n. -/
theorem average (Ω : ℕ → Type*) [∀ n, Fintype (Ω n)] (p : ∀ n, G → Ω n → ℝ)
    (f : ∀ n, Ω n → ℝ) (L : ℝ) (hp : ∀ n o, Integrable (fun g => p n g o) μ)
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ g, |(∑ o, p n g o * f n o) - L| < ε) :
    Tendsto (fun n => ∑ o, (∫ g, p n g o ∂μ) * f n o) atTop (𝓝 L) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hu (ε / 2) (half_pos hε)] with n hn
  rw [Real.dist_eq]
  exact (bound μ (p n) (f n) L (ε / 2) (hp n) (fun g => (hn g).le)).trans_lt (half_lt_self hε)

end ZhouAvg
end

section
namespace ZhouTensor
open Matrix PurifMetrology MixedCloning.Optimal

variable {a : Type}

lemma adj (n : ℕ) (A : Op a) : (tensorPower n A)ᴴ = tensorPower n Aᴴ := by
  ext i j : 1
  simp [tensorPower, Matrix.conjTranspose_apply]

variable [Fintype a] {n : ℕ}

lemma mulProd (X : Op a) (M : Fin n → Op a) :
    tensorPower n X * tensorProd M = tensorProd (fun i => X * M i) := by
  ext i j : 1
  simp only [Matrix.mul_apply, tensorPower, tensorProd, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (κ := fun _ : Fin n => a) (fun t b => X (i t) b * M t b (j t))).symm

lemma mul (n : ℕ) (A B : Op a) :
    tensorPower n A * tensorPower n B = tensorPower n (A * B) :=
  mulProd A (fun _ : Fin n => B)

lemma traceProd (M : Fin n → Op a) :
    (tensorProd M).trace = ∏ i, (M i).trace := by
  exact (Fintype.prod_sum (κ := fun _ : Fin n => a) (fun t b => M t b b)).symm

lemma trace (X : Op a) (M : Fin n → Op a) :
    (tensorPower n X * tensorProd M).trace = ∏ i, (X * M i).trace := by
  rw [mulProd, traceProd]

lemma conjPure (A : Op a) (u : a → ℂ) :
    A * MixedCloning.Optimal.pure u * Aᴴ = MixedCloning.Optimal.pure (A *ᵥ u) := by
  change A * vecMulVec u (star u) * Aᴴ = vecMulVec (A *ᵥ u) (star (A *ᵥ u))
  rw [mul_vecMulVec, vecMulVec_mul, star_mulVec]

/-- A common unitary on every copy takes the product input to the
product of the transformed rank-one projectors. -/
lemma conjPower (n : ℕ) (A : Op a) (u : a → ℂ) :
    tensorPower n A * tensorPower n (MixedCloning.Optimal.pure u) * (tensorPower n A)ᴴ =
    tensorPower n (MixedCloning.Optimal.pure (A *ᵥ u)) := by
  rw [adj, mul, mul, conjPure]

end ZhouTensor
end

section
namespace ZhouState
open Matrix PurifMetrology MixedCloning.Optimal
open scoped ComplexOrder
variable {m d r : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin m))}
    {ρ : EuclideanSpace ℝ (Fin m) → Matrix (Fin d) (Fin d) ℂ}
    {lam : Fin d → EuclideanSpace ℝ (Fin m) → ℝ}
    {e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ)}
    {θ : EuclideanSpace ℝ (Fin m)}

/-- Write the reduced state as the Gram matrix of the rows of the canonical
purification. The factor has exactly as many columns as the ancilla dimension. -/
theorem factor (hrd : r ≤ d) (hS : SpectralOn S ρ r lam e) (hθ : θ ∈ S) :
    ∃ A : Matrix (Fin d) (Fin r) ℂ, ρ θ = A * Aᴴ := by
  refine ⟨Matrix.of (fun a b => purU hrd lam e θ 1 (a,b)), ?_⟩
  ext a b : 1
  exact (ZhouTrace.partialTrace hrd hS hθ 1 a b).symm

theorem rank_le (hrd : r ≤ d) (hS : SpectralOn S ρ r lam e) (hθ : θ ∈ S) :
    (ρ θ).rank ≤ r := by
  obtain ⟨A, hA⟩ := factor hrd hS hθ
  rw [hA]
  exact (Matrix.rank_mul_le_left A Aᴴ).trans A.rank_le_width

theorem unit_norm (hrd : r ≤ d) (hS : SpectralOn S ρ r lam e) (hθ : θ ∈ S) :
    ‖WithLp.toLp 2 (purU hrd lam e θ 1)‖ = 1 := by
  let u := purU hrd lam e θ 1
  have hn : star u ⬝ᵥ u = 1 := ZhouTrace.norm hrd hS hθ 1
  have h : ‖WithLp.toLp 2 u‖ ^ 2 = 1 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    change Complex.re (star u ⬝ᵥ u) = 1
    rw [hn, Complex.one_re]
  change ‖WithLp.toLp 2 u‖ = 1
  nlinarith [norm_nonneg (WithLp.toLp 2 u)]

theorem density (hrd : r ≤ d) (hS : SpectralOn S ρ r lam e) (hθ : θ ∈ S) :
    QAlgorithms.IsDensityMatrix (ρ θ) := by
  obtain ⟨A, hA⟩ := factor hrd hS hθ
  refine ⟨?_, hS.trace_one θ hθ⟩
  rw [hA]
  exact Matrix.posSemidef_self_mul_conjTranspose A

theorem marginal (hrd : r ≤ d) (hS : SpectralOn S ρ r lam e) (hθ : θ ∈ S) :
    (fun i j => ∑ z : Fin r, MixedCloning.Optimal.pure
      (WithLp.toLp 2 (purU hrd lam e θ 1)) (i,z) (j,z)) = ρ θ := by
  funext i j
  exact ZhouTrace.partialTrace hrd hS hθ 1 i j

/-- An ancilla unitary acts on the environmental Schmidt vectors. -/
theorem action (hrd : r ≤ d)
    (lam : Fin d → EuclideanSpace ℝ (Fin m) → ℝ)
    (e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ))
    (θ : EuclideanSpace ℝ (Fin m)) (U : Matrix.unitaryGroup (Fin r) ℂ) :
    auxAction (d := d) U *ᵥ purU hrd lam e θ 1 = purU hrd lam e θ U := by
  funext p
  obtain ⟨a,b⟩ := p
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply, purU,
    auxAction, mul_ite, ite_mul, mul_comm]

end ZhouState
end

section
namespace ZhouLaw
open MixedCloning.Optimal PurifMetrology Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.Elementwise ComplexOrder
noncomputable section

lemma real_pair {a : Type} [Fintype a] {A B : Op a}
    (hA : A.IsHermitian) (hB : B.IsHermitian) : ((A * B).trace.re : ℂ) = (A * B).trace := by
  apply Complex.conj_eq_iff_re.mp
  change star (A * B).trace = _
  rw [← trace_conjTranspose, conjTranspose_mul, hA.eq, hB.eq, trace_mul_comm]

lemma intCompact {E : Type} [NormedAddCommGroup E] {G : Type} [TopologicalSpace G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsFiniteMeasure μ]
    (A : G → E) (hA : Continuous A) : Integrable A μ :=
  hA.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace A)

lemma average_pair {a : Type} [Fintype a] {G : Type} [TopologicalSpace G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsFiniteMeasure μ]
    (A : G → Op a) (hA : Continuous A) (B : Op a) :
    ((∫ u, A u ∂μ) * B).trace.re = ∫ u, (A u * B).trace.re ∂μ := by
  let L : Op a →ₗ[ℝ] ℂ := {
    toFun := fun X => (X * B).trace
    map_add' := fun X Y => by rw [Matrix.add_mul, trace_add]
    map_smul' := fun z X => by simp [Matrix.smul_mul] }
  have hi :=
    intCompact μ A hA
  exact ((Complex.reCLM.comp L.toContinuousLinearMap).integral_comp_comm hi).symm

variable {m d r : ℕ} {S : Set (EuclideanSpace ℝ (Fin m))}
    {ρ : EuclideanSpace ℝ (Fin m) → Matrix (Fin d) (Fin d) ℂ}
    {lam : Fin d → EuclideanSpace ℝ (Fin m) → ℝ}
    {e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ)}
    {θ : EuclideanSpace ℝ (Fin m)}

lemma copyHerm (P : TwoStageProtocol m d r) (n : ℕ) (o : P.Outcome n) (i : Fin n) :
    (P.copyOp n o i).IsHermitian := by
  unfold TwoStageProtocol.copyOp
  split
  · exact ((P.povm1 n _).1 _).isHermitian
  · exact ((P.povm2 n _ _).1 _).isHermitian

def condLaw (P : TwoStageProtocol m d r) (n : ℕ) (v : Fin d × Fin r → ℂ)
    (o : P.Outcome n) : ℝ :=
  ∏ i : Fin n, (proj v * P.copyOp n o i).trace.re

lemma cond_trace (P : TwoStageProtocol m d r) (n : ℕ) (v : Fin d × Fin r → ℂ)
    (o : P.Outcome n) :
    (tensorPower n (proj v) * tensorProd (P.copyOp n o)).trace.re =
      condLaw P n v o := by
  have hv : (proj v).IsHermitian := by simp [IsHermitian, proj]
  rw [ZhouTensor.trace, condLaw]
  conv_rhs => rw [← Complex.ofReal_re (∏ i : Fin n, (proj v * P.copyOp n o i).trace.re),
    Complex.ofReal_prod]
  exact congrArg Complex.re (Finset.prod_congr rfl fun i _ => (real_pair hv (copyHerm P n o i)).symm)

lemma contTensor (hrd : r ≤ d) (n : ℕ)
    (lam : Fin d → EuclideanSpace ℝ (Fin m) → ℝ)
    (e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ))
    (θ : EuclideanSpace ℝ (Fin m)) :
    Continuous (fun U : Matrix.unitaryGroup (Fin r) ℂ =>
      tensorPower n (proj (purU hrd lam e θ U))) := by
  have h (a : Fin d × Fin r) :
      Continuous (fun U : Matrix.unitaryGroup (Fin r) ℂ => purU hrd lam e θ U a) := by
    apply continuous_finsetSum
    intro i _
    exact continuous_const.mul (continuous_subtype_val.matrix_elem a.2 i)
  apply continuous_matrix
  intro i j
  exact continuous_finsetProd _ fun k _ => (h (i k)).mul (h (j k)).star

/-- For a fixed complete transcript the second-stage POVMs are determined.
Integrate the product of single-copy probabilities over one common unitary. -/
theorem law (hrd : r ≤ d) (hS : SpectralOn S ρ r lam e) (hθ : θ ∈ S)
    (P : TwoStageProtocol m d r) (n : ℕ)
    {R : QAlgorithms.Superop (Word (Fin d) n) (Word (Fin d × Fin r) n)}
    (hR : IsRPC d r n R) (o : P.Outcome n) :
    P.law n R (ρ θ) o = ∫ U, condLaw P n (purU hrd lam e θ U) o ∂haar r := by
  have he := hR.2 (ρ θ) (ZhouState.density hrd hS hθ) (ZhouState.rank_le hrd hS hθ)
    _ (ZhouState.unit_norm hrd hS hθ) (ZhouState.marginal hrd hS hθ)
  simp only [ZhouTensor.conjPower, ZhouState.action] at he
  unfold TwoStageProtocol.law
  rw [he]
  refine (average_pair (haar r) _ (contTensor hrd n lam e θ) _).trans ?_
  exact integral_congr_ae (Eventually.of_forall fun U => cond_trace P n _ o)

/-- A single uniform pure-model estimate controls every channel satisfying
the RPC specification. Scores can depend on sample size and transcript. -/
theorem transfer (hrd : r ≤ d) (hS : SpectralOn S ρ r lam e) (hθ : θ ∈ S)
    (P : TwoStageProtocol m d r)
    (R : (n : ℕ) → QAlgorithms.Superop (Word (Fin d) n) (Word (Fin d × Fin r) n))
    (hR : ∀ n, IsRPC d r n (R n))
    (score : ∀ n, P.Outcome n → ℝ) (L : ℝ)
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ U : Matrix.unitaryGroup (Fin r) ℂ,
      |(∑ o, condLaw P n (purU hrd lam e θ U) o * score n o) - L| < ε) :
    Tendsto (fun n => ∑ o, P.law n (R n) (ρ θ) o * score n o) atTop (𝓝 L) := by
  simp_rw [law hrd hS hθ P _ (hR _)]
  refine ZhouAvg.average (haar r) P.Outcome
    (fun n U => condLaw P n (purU hrd lam e θ U)) score L ?_ hu
  intro n o
  simp_rw [← cond_trace]
  exact (Complex.continuous_re.comp
    ((contTensor hrd n lam e θ).matrix_mul continuous_const).matrix_trace).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

end
end ZhouLaw
end

section
namespace ZhouLaw
open MixedCloning.Optimal PurifMetrology Matrix Filter Topology
noncomputable section
variable {m d r : ℕ} {S : Set (EuclideanSpace ℝ (Fin m))}
    {ρ : EuclideanSpace ℝ (Fin m) → Matrix (Fin d) (Fin d) ℂ}
    {lam : Fin d → EuclideanSpace ℝ (Fin m) → ℝ}
    {e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ)}
    {θ : EuclideanSpace ℝ (Fin m)}
    (hrd : r ≤ d) (hS : SpectralOn S ρ r lam e)
    (P : TwoStageProtocol m d r)
    (R : (n : ℕ) → QAlgorithms.Superop (Word (Fin d) n) (Word (Fin d × Fin r) n))
    (hR : ∀ n, IsRPC d r n (R n))
include hS hR

/-- Coordinatewise estimates, uniform over the ancillary unitary for each
parameter, imply asymptotic unbiasedness for every sequence of RPCs. -/
theorem unbiased (hu : ∀ t ∈ S, ∀ i : Fin m, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n in atTop, ∀ U : Matrix.unitaryGroup (Fin r) ℂ,
    |(∑ o, condLaw P n (purU hrd lam e t U) o * P.est n o i) - t i| < ε) :
    AsymptoticallyUnbiased S (fun n t => P.mean n (R n) (ρ t)) := by
  intro t ht
  have h : Tendsto (fun n => (P.mean n (R n) (ρ t)).ofLp) atTop (𝓝 t.ofLp) := by
    apply tendsto_pi_nhds.mpr
    intro i
    simpa only [TwoStageProtocol.mean, estMean, WithLp.ofLp_sum, Finset.sum_apply,
      PiLp.smul_apply, smul_eq_mul] using
      transfer hrd hS ht P R hR (fun n o => P.est n o i) (t i) (hu t ht i)
  exact ((PiLp.continuous_toLp 2 (fun _ : Fin m => ℝ)).tendsto t.ofLp).comp h

omit hS hR in
def loss (n : ℕ) (t : EuclideanSpace ℝ (Fin m)) (o : P.Outcome n) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => (P.est n o i - t i) * (P.est n o j - t j)

omit hS hR in
lemma mse_sum (n : ℕ) (t : EuclideanSpace ℝ (Fin m)) (σ : Op (Fin d)) :
    P.mse n (R n) σ t = ∑ o, P.law n (R n) σ o • loss P n t o := by
  ext i j
  simp only [TwoStageProtocol.mse, msem, Matrix.sum_apply, Matrix.smul_apply, loss,
    Matrix.of_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end
end ZhouLaw
end

section
/-!
# Moments of finite i.i.d. experiments

All expectations use finite sums of real weights. Peeling off the first draw
gives exact formulas for means, cross moments and centered fourth moments.
-/

namespace ZhouIID
noncomputable section
variable {O : Type*} [Fintype O] {p : O → ℝ} {N : ℕ}

omit [Fintype O] in
def law (p : O → ℝ) (s : Fin N → O) : ℝ := ∏ i, p (s i)

omit [Fintype O] in
def avg (f : O → ℝ) (s : Fin N → O) : ℝ := (∑ i, f (s i)) / (N : ℝ)

omit [Fintype O] in
lemma nonneg (hp0 : ∀ o, 0 ≤ p o) (s : Fin N → O) : 0 ≤ law p s :=
  Finset.prod_nonneg fun i _ => hp0 (s i)

lemma total (hp : ∑ o, p o = 1) (N : ℕ) : ∑ s : Fin N → O, law p s = 1 := by
  rw [show (∑ s : Fin N → O, law p s) = ∏ _ : Fin N, ∑ o, p o from
    (Fintype.prod_sum (κ := fun _ : Fin N => O) fun _ => p).symm]
  simp [hp]

lemma peel (p : O → ℝ) (F : (Fin (N+1) → O) → ℝ) :
    (∑ s : Fin (N+1) → O, law p s * F s) =
      ∑ t : Fin N → O, law p t * ∑ o, p o * F (Fin.cons o t) := by
  rw [← (Fin.consEquiv (fun _ : Fin (N+1) => O)).sum_comp
    (fun s => law p s * F s), Fintype.sum_prod_type, Finset.sum_comm]
  refine Fintype.sum_congr _ _ fun t => ?_
  rw [Finset.mul_sum]
  refine Fintype.sum_congr _ _ fun o => ?_
  change law p (Fin.cons (α := fun _ : Fin (N+1) => O) o t) * F (Fin.cons o t) = _
  rw [law, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, law]
  ring

private lemma shift_one (hp : ∑ o, p o = 1) (f : O → ℝ) (a : ℝ) :
    (∑ o, p o * (f o + a)) = (∑ o, p o * f o) + a := by
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hp, one_mul]

private lemma shift_pair (hp : ∑ o, p o = 1) (f g : O → ℝ) (a b : ℝ) :
    (∑ o, p o * ((f o + a) * (g o + b))) =
      (∑ o, p o * (f o * g o)) + (∑ o, p o * f o) * b +
      (∑ o, p o * g o) * a + a * b := by
  conv_rhs => arg 2; rw [← one_mul (a * b), ← hp]
  simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Fintype.sum_congr _ _ fun o => by ring

private lemma shift_four (hp : ∑ o, p o = 1) (f : O → ℝ)
    (h : ∑ o, p o * f o = 0) (a : ℝ) :
    (∑ o, p o * (f o + a)^4) =
      (∑ o, p o * f o^4) + (∑ o, p o * f o^3) * 4 * a +
      (∑ o, p o * (f o * f o)) * 6 * (a * a) + a^4 := by
  conv_rhs => arg 2; rw [← one_mul (a^4), ← hp]
  rw [← add_zero ((∑ o, p o * f o^4) + _ + _ + _),
      show (0 : ℝ) = (∑ o, p o * f o) * 4 * a^3 by rw [h, zero_mul, zero_mul]]
  simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Fintype.sum_congr _ _ fun o => by ring

private lemma shift_sum (hp : ∑ o, p o = 1) (u v w : O → ℝ) (a b c : ℝ) :
    (∑ o, p o * (a + b * u o + c * v o + w o)) =
      a + b * (∑ o, p o * u o) + c * (∑ o, p o * v o) + (∑ o, p o * w o) := by
  conv_rhs => arg 1; arg 1; arg 1; rw [← one_mul a, ← hp]
  rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
  simp only [← Finset.sum_add_distrib]
  exact Fintype.sum_congr _ _ fun o => by ring

lemma sum_mean (hp : ∑ o, p o = 1) (N : ℕ) (f : O → ℝ) :
    (∑ s : Fin N → O, law p s * ∑ i, f (s i)) = N * ∑ o, p o * f o := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [peel p (fun s : Fin (n+1) → O => ∑ i, f (s i))]
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, shift_one hp f]
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, total hp n, ih, Nat.cast_succ]
    ring

lemma sum_cross (hp : ∑ o, p o = 1) (N : ℕ) (f g : O → ℝ) :
    (∑ s : Fin N → O, law p s * ((∑ i, f (s i)) * (∑ i, g (s i)))) =
      N * (∑ o, p o * (f o * g o)) +
        (N : ℝ) * (N - 1 : ℝ) * (∑ o, p o * f o) * (∑ o, p o * g o) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [peel p (fun s : Fin (n+1) → O => (∑ i, f (s i)) * (∑ i, g (s i)))]
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, shift_pair hp f g]
    rw [shift_sum (total hp n) (fun t => ∑ i, g (t i)) (fun t => ∑ i, f (t i))
      (fun t => (∑ i, f (t i)) * (∑ i, g (t i))) _ _ _]
    rw [ih, sum_mean hp n g, sum_mean hp n f, Nat.cast_succ]
    ring

lemma mean (hp : ∑ o, p o = 1) (hN : 0 < N) (f : O → ℝ) :
    (∑ s : Fin N → O, law p s * avg f s) = ∑ o, p o * f o := by
  have hn : (N : ℝ) ≠ 0 := by positivity
  simp only [avg, ← mul_div_assoc, ← Finset.sum_div, sum_mean hp]
  field_simp

/-- The covariance of a mean has the inverse sample size factor. The extra
term gives the bias product about any pair of reference values. -/
lemma cross (hp : ∑ o, p o = 1) (hN : 0 < N) (f g : O → ℝ) (a b : ℝ) :
    (∑ s : Fin N → O, law p s * ((avg f s - a) * (avg g s - b))) =
      ((∑ o, p o * (f o * g o)) - (∑ o, p o * f o) * (∑ o, p o * g o)) / (N : ℝ) +
        ((∑ o, p o * f o) - a) * ((∑ o, p o * g o) - b) := by
  have hn : (N : ℝ) ≠ 0 := by positivity
  simp only [sub_eq_add_neg]
  rw [shift_pair (total hp N) (avg f) (avg g) (-a) (-b), mean hp hN f, mean hp hN g]
  simp only [avg, div_mul_div_comm]
  simp only [← mul_div_assoc, ← Finset.sum_div, sum_cross hp]
  field_simp
  ring

/-- Exact fourth moment of a sum of independent centered scores. -/
lemma sum_fourth (hp : ∑ o, p o = 1) (N : ℕ) (f : O → ℝ) (h : ∑ o, p o * f o = 0) :
    (∑ s : Fin N → O, law p s * (∑ i, f (s i))^4) =
      N * (∑ o, p o * f o^4) +
        3 * (N : ℝ) * (N - 1 : ℝ) * (∑ o, p o * (f o * f o))^2 := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [peel p (fun s : Fin (n+1) → O => (∑ i, f (s i))^4)]
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, shift_four hp f h]
    rw [shift_sum (total hp n) (fun t => ∑ i, f (t i))
      (fun t => (∑ i, f (t i)) * (∑ i, f (t i))) (fun t => (∑ i, f (t i))^4) _ _ _]
    rw [ih, sum_mean hp n f, sum_cross hp n f f, h, Nat.cast_succ]
    ring

omit [Fintype O] in
lemma avg_sub (hN : 0 < N) (f : O → ℝ) (a : ℝ) (s : Fin N → O) :
    avg f s - a = avg (fun o => f o - a) s := by
  have hn : (N : ℝ) ≠ 0 := by positivity
  simp only [avg, div_sub' hn, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

lemma centered_fourth (hp : ∑ o, p o = 1) (hN : 0 < N) (hp0 : ∀ o, 0 ≤ p o)
    (f : O → ℝ) (h : ∑ o, p o * f o = 0) {B : ℝ} (hb : ∀ o, |f o| ≤ B) :
    (∑ s : Fin N → O, law p s * (avg f s)^4) ≤ 3 * B^4 / (N : ℝ)^2 := by
  have h4 : (∑ o, p o * f o^4) ≤ B^4 := by
    have h4' : ∀ o, f o^4 ≤ B^4 := by
      intro o
      simpa only [← abs_pow, abs_of_nonneg (show 0 ≤ (f o)^4 by positivity)] using
        pow_le_pow_left₀ (abs_nonneg _) (hb o) 4
    calc
      _ ≤ ∑ o, p o * B^4 := Finset.sum_le_sum fun o _ => mul_le_mul_of_nonneg_left (h4' o) (hp0 o)
      _ = B^4 := by rw [← Finset.sum_mul, hp, one_mul]
  have h2 : (∑ o, p o * (f o * f o)) ≤ B^2 := by
    have h2' : ∀ o, f o * f o ≤ B^2 := by
      intro o
      simpa only [sq_abs, ← sq] using pow_le_pow_left₀ (abs_nonneg _) (hb o) 2
    calc
      _ ≤ ∑ o, p o * B^2 := Finset.sum_le_sum fun o _ => mul_le_mul_of_nonneg_left (h2' o) (hp0 o)
      _ = B^2 := by rw [← Finset.sum_mul, hp, one_mul]
  have h2sq : (∑ o, p o * (f o * f o))^2 ≤ B^4 := by
    have h2nn : 0 ≤ ∑ o, p o * (f o * f o) :=
      Finset.sum_nonneg fun o _ => mul_nonneg (hp0 o) (mul_self_nonneg _)
    rw [show B^4 = (B^2)^2 by ring]
    exact pow_le_pow_left₀ h2nn h2 2
  have h1 : 1 ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  have hn : (0 : ℝ) < N := by positivity
  simp only [avg, div_pow, ← mul_div_assoc, ← Finset.sum_div, sum_fourth hp N f h]
  calc
    _ ≤ ((N : ℝ) * B^4 + 3 * (N : ℝ) * (N - 1 : ℝ) * B^4) / (N : ℝ)^4 := by
      have hsub : 0 ≤ (N - 1 : ℝ) := sub_nonneg.mpr h1
      gcongr
    _ ≤ _ := by
      field_simp
      nlinarith [mul_nonneg hn.le (show 0 ≤ B^4 by positivity)]

lemma fourth (hp : ∑ o, p o = 1) (hN : 0 < N) (hp0 : ∀ o, 0 ≤ p o)
    (f : O → ℝ) {B : ℝ} (hb : ∀ o, |f o - ∑ y, p y * f y| ≤ B) :
    (∑ s : Fin N → O, law p s * (avg f s - ∑ o, p o * f o)^4) ≤ 3 * B^4 / (N : ℝ)^2 := by
  simp only [avg_sub hN]
  refine centered_fourth hp hN hp0 _ ?_ hb
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp, one_mul, sub_self]

end
end ZhouIID
end

section
/-!
# Two-stage protocols and product probabilities

The first-stage transcript determines the entire second-stage design.
Conditionally on a purification, the complete transcript probability factors
exactly. This allows moments of the second-stage estimate to be computed
using a single repeated measurement for each pilot transcript.
-/
namespace ZhouAdaptive
open MixedCloning.Optimal PurifMetrology Matrix ZhouLaw
open scoped ComplexOrder
noncomputable section

section Born
variable {α O : Type*} [Fintype α] [DecidableEq α] [Fintype O]
    {M : O → Matrix α α ℂ}

/-- The Born probabilities of a normalized vector sum to one. -/
theorem born_total (hM : IsPOVM M) {v : α → ℂ} (hv : star v ⬝ᵥ v = 1) :
    ∑ o, outcomeLaw (proj v) M o = 1 := by
  unfold outcomeLaw proj
  rw [← Complex.re_sum, ← trace_sum, ← Matrix.mul_sum, hM.2, Matrix.mul_one,
      trace_vecMulVec, dotProduct_comm, hv, Complex.one_re]

/-- Positivity of every probability, including for a non-normalized vector. -/
theorem born_nonneg (hM : IsPOVM M) (v : α → ℂ) (o : O) :
    0 ≤ outcomeLaw (proj v) M o := by
  unfold outcomeLaw proj
  rw [vecMulVec_mul, trace_vecMulVec, dotProduct_comm, ← dotProduct_mulVec]
  exact (Complex.nonneg_iff.mp ((hM.1 o).dotProduct_mulVec_nonneg v)).1

end Born

variable {m d r : ℕ}

/-- Product rule for both stages, allowing different POVMs on different copies. -/
theorem split_law (P : TwoStageProtocol m d r) (n : ℕ) (v : Fin d × Fin r → ℂ)
    (o : P.Outcome n) :
    condLaw P n v o =
      (∏ i, outcomeLaw (proj v) (P.M1 n i) (o.1 i)) *
      ∏ j, outcomeLaw (proj v) (P.M2 n o.1 j) (o.2 j) := by
  let e : Fin (P.n1 n + (n - P.n1 n)) ≃ Fin n := finCongr (Nat.add_sub_of_le (P.n1_le n))
  let g (i : Fin n) := (proj v * P.copyOp n o i).trace.re
  have he : condLaw P n v o = ∏ i, g (e i) :=
    (Fintype.prod_equiv e _ g fun _ => rfl).symm
  rw [he, Fin.prod_univ_add]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    have hi : (e (i.castAdd (n - P.n1 n))).val < P.n1 n := i.isLt
    unfold g TwoStageProtocol.copyOp
    rw [dif_pos hi]
    rfl
  · refine Finset.prod_congr rfl fun i _ => ?_
    have hi : ¬ (e (i.natAdd (P.n1 n))).val < P.n1 n := Nat.not_lt.mpr (Nat.le_add_right _ _)
    have heq : ∀ h : (e (i.natAdd (P.n1 n))).val - P.n1 n < n - P.n1 n,
        (⟨(e (i.natAdd (P.n1 n))).val - P.n1 n, h⟩ : Fin (n - P.n1 n)) = i := by
      intro h
      apply Fin.ext
      exact Nat.add_sub_cancel_left (P.n1 n) i.val
    unfold g TwoStageProtocol.copyOp
    rw [dif_neg hi, heq]
    rfl

theorem nonneg (P : TwoStageProtocol m d r) (n : ℕ) (v : Fin d × Fin r → ℂ)
    (o : P.Outcome n) : 0 ≤ condLaw P n v o := by
  rw [split_law]
  exact mul_nonneg
    (Finset.prod_nonneg fun i _ => born_nonneg (P.povm1 n i) v _)
    (Finset.prod_nonneg fun i _ => born_nonneg (P.povm2 n o.1 i) v _)

private theorem independent_total {α O I : Type} [Fintype α] [DecidableEq α]
    [Fintype O] [Fintype I] [DecidableEq I] {M : I → O → Op α}
    (hM : ∀ i, IsPOVM (M i)) {v : α → ℂ} (hv : star v ⬝ᵥ v = 1) :
    (∑ s : I → O, ∏ i, outcomeLaw (proj v) (M i) (s i)) = 1 := by
  rw [← Fintype.prod_sum (fun i o => outcomeLaw (proj v) (M i) o)]
  exact Finset.prod_eq_one fun i _ => born_total (hM i) hv

/-- Summing out the second transcript leaves the pilot distribution. -/
theorem marginal (P : TwoStageProtocol m d r) (n : ℕ) {v : Fin d × Fin r → ℂ}
    (hv : star v ⬝ᵥ v = 1) (s : Fin (P.n1 n) → Fin (P.K1 n)) :
    (∑ t, condLaw P n v (s,t)) = ∏ i, outcomeLaw (proj v) (P.M1 n i) (s i) := by
  simp_rw [split_law]
  rw [← Finset.mul_sum, independent_total (P.povm2 n s) hv, mul_one]

theorem total (P : TwoStageProtocol m d r) (n : ℕ) {v : Fin d × Fin r → ℂ}
    (hv : star v ⬝ᵥ v = 1) : ∑ o, condLaw P n v o = 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [marginal P n hv]
  exact independent_total (P.povm1 n) hv

section Construction
variable (n1 : ℕ → ℕ) (hle : ∀ n, n1 n ≤ n) {k : ℕ}
    (M : Fin k → Op (Fin d × Fin r)) (hM : IsPOVM M) {K : ℕ → ℕ}
    (N : ∀ n, (Fin (n1 n) → Fin k) → Fin (K n) → Op (Fin d × Fin r))
    (hN : ∀ n s, IsPOVM (N n s))
    (f : ∀ n, (Fin (n1 n) → Fin k) → Fin (K n) → Fin m → ℝ)

/-- Repeated pilot measurement followed by an adaptive repeated second
measurement. The final estimate is the sample mean of second-stage scores. -/
abbrev protocol : TwoStageProtocol m d r where
  n1 := n1
  n1_le := hle
  K1 := fun _ => k
  K2 := K
  M1 := fun _ _ => M
  M2 := fun n s _ => N n s
  est := fun n o => WithLp.toLp 2 fun i =>
    (∑ j, f n o.1 (o.2 j) i) / ((n - n1 n : ℕ) : ℝ)
  povm1 := fun _ _ => hM
  povm2 := fun n s _ => hN n s

theorem est_apply (n : ℕ) (s : Fin (n1 n) → Fin k) (t : Fin (n - n1 n) → Fin (K n))
    (i : Fin m) :
    (protocol n1 hle M hM N hN f).est n (s,t) i =
      (∑ j, f n s (t j) i) / ((n - n1 n : ℕ) : ℝ) := rfl

theorem factor (n : ℕ) (v : Fin d × Fin r → ℂ) (s : Fin (n1 n) → Fin k)
    (t : Fin (n - n1 n) → Fin (K n)) :
    condLaw (protocol n1 hle M hM N hN f) n v (s,t) =
      (∏ i, outcomeLaw (proj v) M (s i)) * ∏ j, outcomeLaw (proj v) (N n s) (t j) :=
  split_law (protocol n1 hle M hM N hN f) n v (s,t)

theorem expectation (n : ℕ) (v : Fin d × Fin r → ℂ)
    (g : (protocol n1 hle M hM N hN f).Outcome n → ℝ) :
    (∑ o, condLaw (protocol n1 hle M hM N hN f) n v o * g o) =
      ∑ s : Fin (n1 n) → Fin k, (∏ i, outcomeLaw (proj v) M (s i)) *
        ∑ t : Fin (n - n1 n) → Fin (K n),
          (∏ j, outcomeLaw (proj v) (N n s) (t j)) * g (s,t) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => by rw [factor, mul_assoc]

end Construction
end
end ZhouAdaptive
end

section
/-!
# Conditional risk of the pilot-dependent estimator

The identities below reduce full transcript means and risks to expectations
over the pilot, with exact single-copy covariances and no asymptotic error.
-/
namespace ZhouAdaptive
open MixedCloning.Optimal PurifMetrology Matrix ZhouLaw
noncomputable section
variable {m d r : ℕ}

section OneCopy
variable {O : Type*} [Fintype O]

def mu (p : O → ℝ) (g : O → Fin m → ℝ) (i : Fin m) : ℝ :=
  ∑ o, p o * g o i

def cov (p : O → ℝ) (g : O → Fin m → ℝ) (i j : Fin m) : ℝ :=
  (∑ o, p o * (g o i * g o j)) - mu p g i * mu p g j

end OneCopy

section Construction
variable (n1 : ℕ → ℕ) (hle : ∀ n, n1 n ≤ n) {k : ℕ}
    (M : Fin k → Op (Fin d × Fin r)) (hM : IsPOVM M) {K : ℕ → ℕ}
    (N : ∀ n, (Fin (n1 n) → Fin k) → Fin (K n) → Op (Fin d × Fin r))
    (hN : ∀ n s, IsPOVM (N n s))
    (f : ∀ n, (Fin (n1 n) → Fin k) → Fin (K n) → Fin m → ℝ)
    (n : ℕ) {v : Fin d × Fin r → ℂ} (hv : star v ⬝ᵥ v = 1)
    (hn : 0 < n - n1 n)

include hv hn

theorem mean (i : Fin m) :
    (∑ o, condLaw (protocol n1 hle M hM N hN f) n v o *
      (protocol n1 hle M hM N hN f).est n o i) =
    ∑ s : Fin (n1 n) → Fin k, ZhouIID.law (outcomeLaw (proj v) M) s *
      mu (outcomeLaw (proj v) (N n s)) (f n s) i := by
  rw [expectation n1 hle M hM N hN f n v (fun o => (protocol n1 hle M hM N hN f).est n o i)]
  exact Finset.sum_congr rfl fun s _ => congrArg (fun x => ZhouIID.law (outcomeLaw (proj v) M) s * x)
    (ZhouIID.mean (born_total (hN n s) hv) hn (fun a => f n s a i))

theorem mse (θ : Fin m → ℝ) (i j : Fin m) :
    (∑ o, condLaw (protocol n1 hle M hM N hN f) n v o *
      (((protocol n1 hle M hM N hN f).est n o i - θ i) *
       ((protocol n1 hle M hM N hN f).est n o j - θ j))) =
    ∑ s : Fin (n1 n) → Fin k, ZhouIID.law (outcomeLaw (proj v) M) s *
      (cov (outcomeLaw (proj v) (N n s)) (f n s) i j / ((n - n1 n : ℕ) : ℝ) +
      (mu (outcomeLaw (proj v) (N n s)) (f n s) i - θ i) *
      (mu (outcomeLaw (proj v) (N n s)) (f n s) j - θ j)) := by
  rw [expectation n1 hle M hM N hN f n v (fun o =>
    ((protocol n1 hle M hM N hN f).est n o i - θ i) *
    ((protocol n1 hle M hM N hN f).est n o j - θ j))]
  exact Finset.sum_congr rfl fun s _ => congrArg (fun x => ZhouIID.law (outcomeLaw (proj v) M) s * x)
    (ZhouIID.cross (born_total (hN n s) hv) hn (fun a => f n s a i) (fun a => f n s a j)
      (θ i) (θ j))

theorem scaled_mse (θ : EuclideanSpace ℝ (Fin m)) (i j : Fin m) :
    (∑ o, condLaw (protocol n1 hle M hM N hN f) n v o *
      (n * loss (protocol n1 hle M hM N hN f) n θ o i j)) =
    ∑ s : Fin (n1 n) → Fin k, ZhouIID.law (outcomeLaw (proj v) M) s *
      ((n : ℝ) / ((n - n1 n : ℕ) : ℝ) * cov (outcomeLaw (proj v) (N n s)) (f n s) i j +
      n * ((mu (outcomeLaw (proj v) (N n s)) (f n s) i - θ i) *
        (mu (outcomeLaw (proj v) (N n s)) (f n s) j - θ j))) := by
  have h := congrArg (fun z : ℝ => (n : ℝ) * z) (mse n1 hle M hM N hN f n hv hn θ i j)
  dsimp only at h
  rw [Finset.mul_sum, Finset.mul_sum] at h
  refine Eq.trans ?_ (h.trans ?_)
  · exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  · exact Finset.sum_congr rfl fun _ _ => by ring

end Construction
end
end ZhouAdaptive
end

section
namespace ZhouBias
open Matrix PurifMetrology Filter Topology
open scoped Matrix.Norms.Elementwise NNReal ComplexOrder

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F}

/-- An injective strict derivative gives a uniform lower bound on secants in some ball. -/
private theorem localBound {x : E} (hg : ContDiffAt ℝ 1 g x)
    (hi : Function.Injective (fderiv ℝ g x)) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∀ u ∈ Metric.ball x δ, ∀ v ∈ Metric.ball x δ,
      ‖v - u‖ ≤ C * ‖g v - g u‖ := by
  obtain ⟨M, hM, hL⟩ := (fderiv ℝ g x).toLinearMap.injective_iff_antilipschitz.mp hi
  have hd : HasStrictFDerivAt g (fderiv ℝ g x) x := hg.hasStrictFDerivAt one_ne_zero
  obtain ⟨s, hs, hlin⟩ := hd.approximates_deriv_on_nhds
    (Or.inr (show 0 < M⁻¹ / 2 by positivity))
  have hlt : M⁻¹ / 2 < M⁻¹ := NNReal.half_lt_self (by positivity)
  have hbound : AntilipschitzWith (M⁻¹ - M⁻¹ / 2)⁻¹ (s.domRestrict g) := by
    convert! (hL.domRestrict s).add_lipschitzWith hlin.lipschitz_sub hlt
    simp [Set.domRestrict]
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hs
  have hpos : 0 < M⁻¹ - M⁻¹ / 2 := tsub_pos_of_lt hlt
  refine ⟨δ, hδ, ((M⁻¹ - M⁻¹ / 2)⁻¹ : ℝ≥0), by positivity, ?_⟩
  intro u hu v hv
  simpa only [Subtype.dist_eq, Set.domRestrict_apply, dist_eq_norm] using
    hbound.le_mul_dist ⟨v, hsub hv⟩ ⟨u, hsub hu⟩

/-- On the diagonal we use the mean value theorem on a short segment.
C² regularity makes the derivative Lipschitz there. -/
private theorem localQuadratic {x : E} (hg : ContDiffAt ℝ 2 g x)
    (hi : Function.Injective (fderiv ℝ g x)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ p : E × E in 𝓝 (x,x),
      ‖g p.1 - g p.2 - fderiv ℝ g p.2 (p.1 - p.2)‖ ≤ C * ‖g p.1 - g p.2‖ ^ 2 := by
  obtain ⟨δ,hδ,B,hB,hb⟩ := localBound (hg.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)) hi
  have hD : ContDiffAt ℝ 1 (fderiv ℝ g) x := hg.fderiv_right (by norm_num)
  obtain ⟨L,S,hS,hL⟩ := hD.exists_lipschitzOnWith
  have hd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y := by
    filter_upwards [hg.eventually (by norm_num)] with y hy
    exact hy.differentiableAt (by norm_num)
  obtain ⟨a,ha,hsub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (Metric.ball_mem_nhds x hδ) (inter_mem hS hd))
  have hs : Tendsto Prod.fst (𝓝 (x,x)) (𝓝 x) := continuous_fst.continuousAt
  have ht : Tendsto Prod.snd (𝓝 (x,x)) (𝓝 x) := continuous_snd.continuousAt
  refine ⟨(L + 1 : ℝ) * B^2, by positivity, ?_⟩
  filter_upwards [hs (Metric.ball_mem_nhds _ ha), ht (Metric.ball_mem_nhds _ ha)] with p hv hu
  have hbound := hb p.2 (hsub hu).1 p.1 (hsub hv).1
  have hseg : segment ℝ p.2 p.1 ⊆ Metric.ball x a :=
    (convex_ball x a).segment_subset hu hv
  have hder (z : E) (hz : z ∈ segment ℝ p.2 p.1) : DifferentiableAt ℝ g z :=
    (hsub (hseg hz)).2.2
  have hlip (z : E) (hz : z ∈ segment ℝ p.2 p.1) :
      ‖fderiv ℝ g z - fderiv ℝ g p.2‖ ≤ L * ‖p.1 - p.2‖ :=
    (lipschitzOnWith_iff_norm_sub_le.mp hL (hsub (hseg hz)).2.1 (hsub hu).2.1).trans
      (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hz) L.coe_nonneg)
  calc
    _ ≤ L * ‖p.1 - p.2‖ * ‖p.1 - p.2‖ :=
      (convex_segment p.2 p.1).norm_image_sub_le_of_norm_fderiv_le' hder hlip
        (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
    _ = L * ‖p.1 - p.2‖ ^ 2 := by ring
    _ ≤ (L + 1 : ℝ) * (B * ‖g p.1 - g p.2‖) ^ 2 :=
      mul_le_mul (le_add_of_nonneg_right zero_le_one)
        (pow_le_pow_left₀ (norm_nonneg _) hbound 2) (sq_nonneg _) (by positivity)
    _ = _ := by ring

/-- The quadratic estimate holds on all pairs, even if the compact set
has many components. Off the diagonal the image secant stays nonzero
locally by injectivity. -/
theorem quadratic_remainder {K : Set E} (hK : IsCompact K) (hinj : Set.InjOn g K)
    (hg : ∀ x ∈ K, ContDiffAt ℝ 2 g x)
    (hi : ∀ x ∈ K, Function.Injective (fderiv ℝ g x)) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ K, ∀ s ∈ K,
      ‖g s - g t - fderiv ℝ g t (s - t)‖ ≤ C * ‖g s - g t‖ ^ 2 := by
  let F (p : E × E) := ‖g p.1 - g p.2 - fderiv ℝ g p.2 (p.1 - p.2)‖
  let G (p : E × E) := ‖g p.1 - g p.2‖ ^ 2
  have hl (p : E × E) (hp : p ∈ K ×ˢ K) :
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ q in 𝓝 p, F q ≤ C * G q := by
    by_cases he : p.1 = p.2
    · obtain ⟨s,t⟩ := p
      change s = t at he
      subst s
      exact localQuadratic (hg t hp.2) (hi t hp.2)
    have hG : 0 < G p := pow_pos
      (norm_pos_iff.mpr (sub_ne_zero.mpr fun ha => he (hinj hp.1 hp.2 ha))) _
    have hf : 0 ≤ F p := norm_nonneg _
    let C := F p / G p + 1
    have hc : F p < C * G p := (div_lt_iff₀ hG).mp (lt_add_one _)
    have hdiff : ContinuousAt (fun q : E × E => g q.1 - g q.2) p :=
      ((hg _ hp.1).continuousAt.comp continuousAt_fst).sub
        ((hg _ hp.2).continuousAt.comp continuousAt_snd)
    have hD : ContinuousAt (fun q : E × E => fderiv ℝ g q.2) p :=
      ((hg _ hp.2).continuousAt_fderiv (by norm_num)).comp continuousAt_snd
    have hF : ContinuousAt F p :=
      (hdiff.sub (hD.clm_apply (continuousAt_fst.sub continuousAt_snd))).norm
    have hG' : ContinuousAt G p := hdiff.norm.pow 2
    refine ⟨C, by unfold C; positivity, ?_⟩
    exact (hF.eventually_lt (continuousAt_const.mul hG') hc).mono fun _ h => h.le
  suffices h : ∃ C : ℝ, 0 < C ∧ ∀ p ∈ K ×ˢ K, F p ≤ C * G p by
    obtain ⟨C,hC,h⟩ := h
    exact ⟨C,hC,fun t ht s hs => h (s,t) ⟨hs,ht⟩⟩
  refine (hK.prod hK).induction_on
    (p := fun U => ∃ C : ℝ, 0 < C ∧ ∀ p ∈ U, F p ≤ C * G p) ?_ ?_ ?_ ?_
  · exact ⟨1,one_pos,by simp⟩
  · rintro s t hst ⟨C,hC,h⟩
    exact ⟨C,hC,fun p hp => h p (hst hp)⟩
  · rintro s t ⟨C,hC,h⟩ ⟨D,_,h'⟩
    refine ⟨max C D,lt_max_of_lt_left hC,?_⟩
    rintro p (hp | hp)
    · exact (h p hp).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
    · exact (h' p hp).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  · intro p hp
    obtain ⟨C,hC,h⟩ := hl p hp
    exact ⟨{q | F q ≤ C * G q},mem_nhdsWithin_of_mem_nhds h,C,hC,fun _ hq => hq⟩

end

section
variable {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
    {A : EuclideanSpace ℝ ι → Matrix n n ℂ} {x : EuclideanSpace ℝ ι}

/-- No rank condition is needed in this direction. A linear dependence of
the state derivatives is also a dependence of the columns of the QFIM. -/
private theorem qfi_injective (hp : (qfim A x).PosDef) (c : ι → ℝ)
    (hc : (∑ i, c i • pderiv A x i) = 0) : c = 0 := by
  by_contra hn
  apply (hp.dotProduct_mulVec_pos hn).ne'
  suffices hz : qfim A x *ᵥ c = 0 by rw [hz, dotProduct_zero]
  by_cases h : (A x).IsHermitian
  · let v := fun k => WithLp.ofLp (h.eigenvectorBasis k)
    have he (k l : n) :
        (∑ j, c j • (star (v l) ⬝ᵥ (pderiv A x j *ᵥ v k))) = 0 := by
      have heq := congrArg (fun M => star (v l) ⬝ᵥ (M *ᵥ v k)) hc
      simpa only [Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul,
        zero_mulVec, dotProduct_zero] using heq
    ext i
    rw [qfim, dif_pos h, mulVec, dotProduct]
    simp only [of_apply, Pi.zero_apply,
      mul_assoc, Finset.sum_mul, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    apply mul_eq_zero_of_right
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hs : 0 < h.eigenvalues k + h.eigenvalues l
    · simp only [if_pos hs, div_mul_eq_mul_div, ← Finset.sum_div]
      refine div_eq_zero_iff.mpr (Or.inl ?_)
      have hz := congrArg (fun z => ((star (v k) ⬝ᵥ (pderiv A x i *ᵥ v l)) * z).re) (he k l)
      simp only [Finset.mul_sum, mul_smul_comm, Complex.re_sum, Complex.smul_re,
        smul_eq_mul, mul_zero, Complex.zero_re] at hz
      simpa only [v, mul_comm] using hz
    · simp [hs]
  · simp [qfim, h]

end

variable {m d r : ℕ}
    {Θ Θd : Set (EuclideanSpace ℝ (Fin m))}
    {ρ : EuclideanSpace ℝ (Fin m) → Matrix (Fin d) (Fin d) ℂ}
    {lam : Fin d → EuclideanSpace ℝ (Fin m) → ℝ}
    {e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ)}
    {t : EuclideanSpace ℝ (Fin m)}

private lemma smooth_entry (ho : IsOpen Θ) (hS : SpectralOn Θ ρ r lam e) {θ} (hθ : θ ∈ Θ)
    (a b : Fin d) : ContDiffAt ℝ 2 (fun x => ρ x a b) θ := by
  have hc : ContDiffAt ℝ 2 (fun x => ∑ i,
      (lam i x : ℂ) * (e i x a * star (e i x b))) θ := by
    apply ContDiffAt.sum
    intro i _
    have hl : ContDiffAt ℝ 2 (lam i) θ :=
      ((hS.smooth_lam i).contDiffAt (ho.mem_nhds hθ)).of_le (by norm_num)
    have he (j) : ContDiffAt ℝ 2 (fun x => e i x j) θ :=
      ((hS.smooth_e i j).contDiffAt (ho.mem_nhds hθ)).of_le (by norm_num)
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp θ hl).mul
      ((he a).mul (Complex.conjCLE.contDiff.contDiffAt.comp θ (he b)))
  apply hc.congr_of_eventuallyEq
  filter_upwards [ho.eventually_mem hθ] with x hx
  rw [hS.decomp x hx, Matrix.sum_apply]
  rfl

private theorem matrix_ct {E n : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype n] [DecidableEq n] {A : E → Matrix n n ℂ} {p : E}
    (h : ∀ a b, ContDiffAt ℝ 2 (fun q => A q a b) p) : ContDiffAt ℝ 2 A p := by
  have he : A = fun q => ∑ a : n, ∑ b : n, Matrix.single a b (A q a b) :=
    funext fun q => Matrix.matrix_eq_sum_single (A q)
  rw [he]
  apply ContDiffAt.sum
  intro a _
  apply ContDiffAt.sum
  intro b _
  exact (Matrix.singleLinearMap (α := ℂ) ℝ a b).toContinuousLinearMap.contDiff.contDiffAt.comp p
    (h a b)

theorem smooth₂ (hA : AppendixA_Thm2 Θ Θd ρ r lam e) (ht : t ∈ Θd) :
    ContDiffAt ℝ 2 ρ t :=
  matrix_ct (smooth_entry hA.isOpen_ext hA.regular.spectral ht)

theorem smooth (hA : AppendixA_Thm2 Θ Θd ρ r lam e) (ht : t ∈ Θd) :
    ContDiffAt ℝ 1 ρ t :=
  (smooth₂ hA ht).of_le (by norm_num)

theorem derivative (h : ContDiffAt ℝ 1 ρ t) (v : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ ρ t v = ∑ i, v i • pderiv ρ t i := by
  have he (i : Fin m) : pderiv ρ t i = fderiv ℝ ρ t (EuclideanSpace.single i 1) := by
    ext a b : 1
    let L := (Matrix.entryLinearMap ℝ ℂ a b).toContinuousLinearMap
    exact ((L.hasFDerivAt.comp t (h.differentiableAt one_ne_zero).hasFDerivAt).hasLineDerivAt
      (EuclideanSpace.single i (1 : ℝ))).lineDeriv
  have hv : (∑ i, v i • EuclideanSpace.single i (1 : ℝ)) = v := by
    ext j
    simp [WithLp.ofLp_sum, Pi.single_apply]
  simp only [he, ← map_smul, ← map_sum, hv]

theorem immersion (hA : AppendixA_Thm2 Θ Θd ρ r lam e) (ht : t ∈ Θd) :
    Function.Injective (fderiv ℝ ρ t) := by
  intro u v huv
  have h := sub_eq_zero.mpr huv
  rw [← map_sub, derivative (smooth hA ht)] at h
  exact sub_eq_zero.mp (WithLp.ofLp_injective 2
    (qfi_injective (hA.regular.qfim_posDef _ ht) _ h))

theorem trace_bound {α : Type*} [Fintype α] (X Y : Matrix α α ℂ) :
    |(X * Y).trace.re| ≤ (Fintype.card α : ℝ)^2 * ‖X‖ * ‖Y‖ := by
  apply (Complex.abs_re_le_norm _).trans
  rw [Matrix.trace]
  calc
    _ ≤ ∑ _ : α, ∑ _ : α, ‖X‖ * ‖Y‖ := by
      refine norm_sum_le_of_le _ fun i _ => ?_
      rw [Matrix.diag_apply, Matrix.mul_apply]
      refine norm_sum_le_of_le _ fun j _ => ?_
      rw [norm_mul]
      exact mul_le_mul (Matrix.norm_entry_le_entrywise_sup_norm X)
        (Matrix.norm_entry_le_entrywise_sup_norm Y) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp; ring

theorem response (h : ContDiffAt ℝ 1 ρ t) (v : EuclideanSpace ℝ (Fin m))
    (X : Matrix (Fin d) (Fin d) ℂ) (i : Fin m)
    (hX : ∀ j, (X * pderiv ρ t j).trace = if i = j then 1 else 0) :
    (X * fderiv ℝ ρ t v).trace.re = v i := by
  rw [derivative h, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  simp only [Matrix.mul_smul, Matrix.trace_smul, hX, Complex.smul_re, smul_eq_mul]
  simp [apply_ite Complex.re]

/-- Global second-order bias bound for all locally unbiased observables.
No continuity of the chosen dual observable in the center is required. -/
theorem quadratic (hA : AppendixA_Thm2 Θ Θd ρ r lam e) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ closure Θ, ∀ s ∈ closure Θ,
      ∀ X : Matrix (Fin d) (Fin d) ℂ, ∀ i : Fin m,
      (∀ j, (X * pderiv ρ t j).trace = if i = j then 1 else 0) →
      |(X * (ρ s - ρ t)).trace.re - (s i - t i)| ≤ C * ‖X‖ * ‖ρ s - ρ t‖ ^ 2 := by
  obtain ⟨C,hC,hr⟩ := quadratic_remainder hA.isBounded.isCompact_closure
    (hA.regular.injective.mono hA.closure_subset)
    (fun _ h => smooth₂ hA (hA.closure_subset h))
    (fun _ h => immersion hA (hA.closure_subset h))
  let B := (Fintype.card (Fin d) : ℝ)^2
  have hB : 0 ≤ B := sq_nonneg _
  refine ⟨(B + 1) * C,by positivity,?_⟩
  intro t ht s hs X i hX
  have hresp : (X * fderiv ℝ ρ t (s - t)).trace.re = s i - t i :=
    response (smooth hA (hA.closure_subset ht)) _ X i hX
  rw [← hresp, ← Complex.sub_re, ← Matrix.trace_sub, ← Matrix.mul_sub]
  calc
    _ ≤ B * ‖X‖ * ‖ρ s - ρ t - fderiv ℝ ρ t (s - t)‖ := trace_bound _ _
    _ ≤ (B + 1) * ‖X‖ * (C * ‖ρ s - ρ t‖ ^ 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
        (hr t ht s hs) (norm_nonneg _) (by positivity)
    _ = _ := by ring

end ZhouBias
end

section
/-!
# Uniform control of the pure-state correction
A Hermitian operator killing a unit vector has zero value and zero derivative
on its projector. Its value on any other pure state is exactly a quadratic
function of the difference of the projectors.
-/

namespace ZhouResidual
open Matrix PurifMetrology
open scoped MatrixOrder Matrix.Norms.Elementwise ComplexOrder
noncomputable section

variable {α : Type} [Fintype α] [DecidableEq α] {K : ℕ}

private theorem gram_norm {A : Matrix α α ℂ}
    (ha : (1 - Aᴴ * A).PosSemidef) : ‖A‖ ≤ 1 := by
  refine (Matrix.norm_le_iff (by norm_num : (0 : ℝ) ≤ 1)).mpr fun i j => ?_
  have ht : 0 ≤ (1 - Aᴴ * A) j j := ha.diag_nonneg
  have he : (Aᴴ * A) j j = ∑ k, ((‖A k j‖^2 : ℝ) : ℂ) := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [conjTranspose_apply, mul_comm, Complex.sq_norm, ← Complex.mul_conj]
    rfl
  rw [Matrix.sub_apply, Matrix.one_apply_eq, he, ← Complex.ofReal_sum] at ht
  have hb : ∑ k, ‖A k j‖^2 ≤ 1 := by
    simpa only [Complex.sub_re, Complex.one_re, Complex.ofReal_re, sub_nonneg] using (Complex.nonneg_iff.mp ht).1
  have hi := (Finset.single_le_sum (f := fun k => ‖A k j‖^2)
    (fun k _ => sq_nonneg _) (Finset.mem_univ i)).trans hb
  nlinarith

/-- Every effect of a POVM has entrywise norm at most one. -/
theorem effect_norm {M : Fin K → Matrix α α ℂ} (hM : IsPOVM M) (o : Fin K) :
    ‖M o‖ ≤ 1 := by
  have hA := hM.1 o
  have h : M o ≤ 1 := hM.2 ▸
    (Finset.single_le_sum (f := M) (fun k _ => (hM.1 k).nonneg) (Finset.mem_univ o))
  have hb : (1 - M o).PosSemidef := (sub_nonneg.mpr h).posSemidef
  have hc := (hb.conjTranspose_mul_mul_same (M o)).add
    (hA.conjTranspose_mul_mul_same (1 - M o))
  have hd : (M o - M o * M o).PosSemidef := by
    rw [conjTranspose_sub, conjTranspose_one, hA.isHermitian.eq] at hc
    convert hc using 1
    noncomm_ring
  apply gram_norm
  rw [hA.isHermitian.eq]
  simpa only [sub_add_sub_cancel] using hb.add hd

omit [DecidableEq α] in
private theorem proj_sq {v : α → ℂ} (hv : star v ⬝ᵥ v = 1) :
    proj v * proj v = proj v := by
  rw [proj, vecMulVec_mul_vecMulVec, hv, one_smul]

/-- The same bound holds for the projector of a unit vector. -/
theorem proj_norm {v : α → ℂ} (hv : star v ⬝ᵥ v = 1) : ‖proj v‖ ≤ 1 := by
  have hp : (proj v).IsHermitian := (posSemidef_vecMulVec_self_star _).isHermitian
  apply gram_norm
  rw [hp.eq, proj_sq hv]
  have ht := posSemidef_conjTranspose_mul_self (1 - proj v)
  rw [conjTranspose_sub, conjTranspose_one, hp.eq, Matrix.sub_mul, Matrix.one_mul,
    Matrix.mul_sub, Matrix.mul_one, proj_sq hv, sub_self, sub_zero] at ht
  exact ht

omit [DecidableEq α] in
private theorem norm_square (X : Matrix α α ℂ) :
    ‖X * X‖ ≤ Fintype.card α * ‖X‖ ^ 2 := by
  refine (Matrix.norm_le_iff (by positivity)).mpr fun i j => ?_
  rw [Matrix.mul_apply]
  calc
    _ ≤ ∑ _k : α, ‖X‖ ^ 2 := by
      refine norm_sum_le_of_le _ fun k _ => ?_
      rw [norm_mul, sq]
      exact mul_le_mul (Matrix.norm_entry_le_entrywise_sup_norm X)
        (Matrix.norm_entry_le_entrywise_sup_norm X) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp

omit [DecidableEq α] in
theorem identity {v w : α → ℂ} {D : Matrix α α ℂ}
    (hw : star w ⬝ᵥ w = 1) (hD : D.IsHermitian) (hd : D *ᵥ v = 0) :
    (D * proj w).trace = (D * ((proj w - proj v) * (proj w - proj v))).trace := by
  have hr : D * proj v = 0 := by
    rw [proj, mul_vecMulVec, hd]
    ext i j : 1
    simp [vecMulVec_apply]
  have hl : proj v * D = 0 := by
    have hp : (proj v).IsHermitian := (posSemidef_vecMulVec_self_star _).isHermitian
    simpa only [conjTranspose_mul, hD.eq, hp.eq, conjTranspose_zero] using
      congrArg Matrix.conjTranspose hr
  rw [← Matrix.mul_assoc, Matrix.mul_sub D, hr, sub_zero, Matrix.mul_sub, trace_sub,
    trace_mul_cycle D (proj w) (proj v), hl, Matrix.zero_mul, trace_zero, sub_zero,
    Matrix.mul_assoc, proj_sq hw]

private theorem score_herm {M : Fin K → Matrix α α ℂ} (hM : IsPOVM M) (x : Fin K → ℝ) :
    (∑ o, (x o : ℂ) • M o).IsHermitian := by
  rw [IsHermitian, conjTranspose_sum]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [conjTranspose_smul, (hM.1 o).isHermitian.eq]
  simp

omit [DecidableEq α] in
private theorem score_trace (M : Fin K → Matrix α α ℂ) (x : Fin K → ℝ) (P : Matrix α α ℂ) :
    ((∑ o, (x o : ℂ) • M o) * P).trace.re = ∑ o, outcomeLaw P M o * x o := by
  rw [trace_mul_comm, Matrix.mul_sum, trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun o _ => ?_
  simp [Matrix.mul_smul, trace_smul, outcomeLaw, mul_comm]

private theorem score_bound {M : Fin K → Matrix α α ℂ} (hM : IsPOVM M)
    {x : Fin K → ℝ} {B : ℝ} (hx : ∀ o, |x o| ≤ B) :
    ‖∑ o, (x o : ℂ) • M o‖ ≤ (K : ℝ) * B := by
  calc
    _ ≤ ∑ _o : Fin K, B := by
      refine norm_sum_le_of_le _ fun o _ => ?_
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (abs_nonneg _) (effect_norm hM o)).trans (hx o)
    _ = _ := by simp

/-- Bound the operator expressing the difference of first moments. -/
private theorem residual_bound {M : Fin K → Matrix α α ℂ} {v : α → ℂ}
    {Y : Matrix α α ℂ} {x : Fin K → ℝ} {B : ℝ} (hv : star v ⬝ᵥ v = 1)
    (hM : IsPOVM M) (hy : ‖Y‖ ≤ B) (hx : ∀ o, |x o| ≤ B) :
    ‖(∑ o, (x o : ℂ) • M o) - (Y - ((proj v * Y).trace.re : ℂ) • 1)‖ ≤
      (K : ℝ) * B + (B + (Fintype.card α : ℝ)^2 * B) := by
  apply (norm_sub_le _ _).trans
  refine add_le_add (score_bound hM hx) ((norm_sub_le _ _).trans (add_le_add hy ?_))
  have h1 : ‖(1 : Matrix α α ℂ)‖ ≤ 1 := by
    apply (Matrix.norm_le_iff (by norm_num : (0 : ℝ) ≤ 1)).mpr
    intro i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  apply (mul_le_of_le_one_right (abs_nonneg _) h1).trans
  apply (ZhouBias.trace_bound _ _).trans
  apply mul_le_mul _ hy (norm_nonneg _) (sq_nonneg _)
  exact mul_le_of_le_one_right (sq_nonneg _) (proj_norm hv)

/-- A uniform quadratic residual for any bounded pure-state readout calibrated at v. -/
theorem quadratic (α : Type) [Fintype α] [DecidableEq α] (K : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ {v w : α → ℂ} {Y : Matrix α α ℂ} {M : Fin K → Matrix α α ℂ}
      {x : Fin K → ℝ},
      star v ⬝ᵥ v = 1 → star w ⬝ᵥ w = 1 → Y.IsHermitian → IsPOVM M →
      (∑ o, (x o : ℂ) • M o) *ᵥ v = (Y - ((proj v * Y).trace.re : ℂ) • 1) *ᵥ v →
      ‖Y‖ ≤ B → (∀ o, |x o| ≤ B) →
      |(∑ o, outcomeLaw (proj w) M o * x o) - (Y * (proj w - proj v)).trace.re| ≤
        C * ‖proj w - proj v‖^2 := by
  let A := (K : ℝ) * B + (B + (Fintype.card α : ℝ)^2 * B)
  let d := (Fintype.card α : ℝ)
  have hA : 0 ≤ A := by unfold A; positivity
  have hd : 0 ≤ d := by unfold d; positivity
  refine ⟨d ^ 2 * A * d + 1, by positivity, ?_⟩
  intro v w Y M x hv hw hY hM h hy hx
  let X := ∑ o, (x o : ℂ) • M o
  let c := (proj v * Y).trace.re
  let D := X - (Y - (c : ℂ) • 1)
  let E := proj w - proj v
  have hD : D.IsHermitian :=
    (score_herm hM x).sub (hY.sub (isHermitian_one.smul (by simp [IsSelfAdjoint])))
  have h0 : D *ᵥ v = 0 := (Matrix.sub_mulVec _ _ _).trans (sub_eq_zero.mpr h)
  have hnorm : ‖D‖ ≤ A := residual_bound hv hM hy hx
  have htr : (proj w).trace = 1 := by
    rw [proj, trace_vecMulVec, dotProduct_comm, hw]
  have hid : (∑ o, outcomeLaw (proj w) M o * x o) - (Y * (proj w - proj v)).trace.re =
      (D * (E * E)).trace.re := by
    rw [← identity hw hD h0, ← score_trace]
    unfold D X c
    rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_sub Y,
      trace_sub, trace_sub, trace_sub, trace_smul, htr, smul_eq_mul, mul_one,
      trace_mul_comm Y (proj v), Complex.sub_re, Complex.sub_re, Complex.sub_re,
      Complex.ofReal_re]
  rw [hid]
  calc
    _ ≤ d ^ 2 * ‖D‖ * ‖E * E‖ := ZhouBias.trace_bound _ _
    _ ≤ d ^ 2 * A * (d * ‖E‖ ^ 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hnorm (sq_nonneg _)) (norm_square E)
        (norm_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg _)

end
end ZhouResidual
end

section
/-!
# Uniform covariance control for bounded finite designs

The scalar risk is jointly continuous in the state, the effects and the
scores. Compactness of a single ball in their product gives a modulus
independent of the choice of design at the pilot center.
-/

namespace ZhouCov

open Matrix PurifMetrology ZhouAdaptive
open scoped Matrix.Norms.Elementwise ComplexOrder

noncomputable section

private abbrev Data (α : Type) (K m : ℕ) :=
  Matrix α α ℂ × (Fin K → Matrix α α ℂ) × (Fin K → Fin m → ℝ)

variable {α : Type} [Fintype α] [DecidableEq α] {m K : ℕ}

omit [DecidableEq α] in
private theorem cont (F : Matrix (Fin m) (Fin m) ℝ →ₗ[ℝ] ℝ) :
    Continuous (fun x : Data α K m =>
      F (Matrix.of (cov (outcomeLaw x.1 x.2.1) x.2.2))) := by
  have hp (o : Fin K) : Continuous (fun x : Data α K m => outcomeLaw x.1 x.2.1 o) := by
    have hm : Continuous (fun x : Data α K m => x.2.1 o) :=
      (continuous_apply o).comp (continuous_fst.comp continuous_snd)
    exact Complex.continuous_re.comp ((continuous_fst.matrix_mul hm).matrix_trace)
  have hg (o : Fin K) (i : Fin m) : Continuous (fun x : Data α K m => x.2.2 o i) :=
    (continuous_apply i).comp ((continuous_apply o).comp (continuous_snd.comp continuous_snd))
  have hu (i : Fin m) : Continuous (fun x : Data α K m => mu (outcomeLaw x.1 x.2.1) x.2.2 i) :=
    continuous_finsetSum _ fun o _ => (hp o).mul (hg o i)
  apply F.continuous_of_finiteDimensional.comp
  apply continuous_matrix
  intro i j
  simp only [Matrix.of_apply, cov]
  exact (continuous_finsetSum _ fun o _ =>
    (hp o).mul ((hg o i).mul (hg o j))).sub ((hu i).mul (hu j))

private theorem bounded (B : ℝ) (v : α → ℂ) (hv : star v ⬝ᵥ v = 1)
    (M : Fin K → Matrix α α ℂ) (hM : IsPOVM M)
    (g : Fin K → Fin m → ℝ) (hg : ∀ o i, |g o i| ≤ B) :
    ‖proj v‖ ≤ max 1 B ∧ ‖M‖ ≤ max 1 B ∧ ‖g‖ ≤ max 1 B := by
  have hb : 0 ≤ max 1 B := zero_le_one.trans (le_max_left _ _)
  refine ⟨(ZhouResidual.proj_norm hv).trans (le_max_left _ _),
    (pi_norm_le_iff_of_nonneg hb).mpr fun o =>
      (ZhouResidual.effect_norm hM o).trans (le_max_left _ _), ?_⟩
  refine (pi_norm_le_iff_of_nonneg hb).mpr fun o =>
    (pi_norm_le_iff_of_nonneg hb).mpr fun i => ?_
  exact (Real.norm_eq_abs _).le.trans ((hg o i).trans (le_max_right _ _))

private theorem uniform {E F G : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedAddCommGroup G] [ProperSpace E] [ProperSpace F] [ProperSpace G]
    {f : E × F × G → ℝ} (hc : Continuous f) (R : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      (∀ x m g, (‖x‖ ≤ R ∧ ‖m‖ ≤ R ∧ ‖g‖ ≤ R) → |f (x,m,g)| ≤ C) ∧
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x y m g,
        (‖x‖ ≤ R ∧ ‖m‖ ≤ R ∧ ‖g‖ ≤ R) → (‖y‖ ≤ R ∧ ‖m‖ ≤ R ∧ ‖g‖ ≤ R) →
        ‖x - y‖ < δ → |f (x,m,g) - f (y,m,g)| < ε := by
  have hk := (isCompact_closedBall (0 : E) R).prod
    ((isCompact_closedBall (0 : F) R).prod (isCompact_closedBall (0 : G) R))
  have hm (x : E) (m : F) (g : G) (hx : ‖x‖ ≤ R ∧ ‖m‖ ≤ R ∧ ‖g‖ ≤ R) :
      (x,m,g) ∈ Metric.closedBall (0 : E) R ×ˢ
        (Metric.closedBall (0 : F) R ×ˢ Metric.closedBall (0 : G) R) := by
    simpa only [Set.mem_prod, Metric.mem_closedBall, dist_zero_right] using hx
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max 1 C,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_,?_⟩
  · exact fun x m g hx => (Real.norm_eq_abs _).symm.le.trans
      ((hC _ (hm x m g hx)).trans (le_max_right _ _))
  · intro ε hε
    obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp
      (hk.uniformContinuousOn_of_continuous hc.continuousOn) ε hε
    refine ⟨δ,hδ,?_⟩
    intro x y m g hx hy h
    refine (Real.dist_eq _ _).symm.trans_lt (hu _ (hm x m g hx) _ (hm y m g hy) ?_)
    rw [Prod.dist_eq]
    exact max_lt ((dist_eq_norm _ _).trans_lt h) ((dist_self _).trans_lt hδ)

/-- The bound and modulus hold simultaneously over every admissible measurement. -/
theorem control {α : Type} [Fintype α] [DecidableEq α] {m : ℕ}
    (K : ℕ) (B : ℝ) (F : Matrix (Fin m) (Fin m) ℝ →ₗ[ℝ] ℝ) :
    ∃ C : ℝ, 0 < C ∧
      (∀ v : α → ℂ, star v ⬝ᵥ v = 1 → ∀ M : Fin K → Matrix α α ℂ, IsPOVM M →
        ∀ g : Fin K → Fin m → ℝ, (∀ o i, |g o i| ≤ B) →
          |F (Matrix.of (cov (outcomeLaw (proj v) M) g))| ≤ C) ∧
      (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ v w : α → ℂ,
        star v ⬝ᵥ v = 1 → star w ⬝ᵥ w = 1 → ‖proj v - proj w‖ < δ →
        ∀ M : Fin K → Matrix α α ℂ, IsPOVM M →
        ∀ g : Fin K → Fin m → ℝ, (∀ o i, |g o i| ≤ B) →
          |F (Matrix.of (cov (outcomeLaw (proj v) M) g)) -
            F (Matrix.of (cov (outcomeLaw (proj w) M) g))| < ε) := by
  have hc := cont (α := α) (K := K) F
  obtain ⟨C,hC,hb,hu⟩ := uniform hc (max 1 B)
  refine ⟨C,hC,?_,?_⟩
  · intro v hv M hM g hg
    exact hb (proj v) M g (bounded B v hv M hM g hg)
  · intro ε hε
    obtain ⟨δ,hδ,hd⟩ := hu ε hε
    refine ⟨δ,hδ,?_⟩
    intro v w hv hw h M hM g hg
    exact hd (proj v) (proj w) M g (bounded B v hv M hM g hg) (bounded B w hw M hM g hg) h

end
end ZhouCov
end

section
namespace ZhouIID
noncomputable section
variable {O : Type*} [Fintype O] {p : O → ℝ} {N : ℕ}

/-- The fourth power of the sup norm is bounded by the sum of fourth powers. -/
lemma norm_fourth_le (x : O → ℝ) : ‖x‖^4 ≤ ∑ o, (x o)^4 := by
  rcases (norm_nonneg x).eq_or_lt with h|h
  · rw [← h, zero_pow (by decide : 4 ≠ 0)]
    exact Finset.sum_nonneg fun _ _ => by positivity
  have hi : ∃ i, ‖x‖ ≤ ‖x i‖ := by
    by_contra! ha
    exact (lt_irrefl ‖x‖) ((pi_norm_lt_iff h).mpr ha)
  obtain ⟨i, hi⟩ := hi
  calc
    ‖x‖^4 ≤ ‖x i‖^4 := pow_le_pow_left₀ h.le hi 4
    _ = (x i)^4 := by rw [Real.norm_eq_abs, ← abs_pow, abs_of_nonneg (by positivity)]
    _ ≤ _ := Finset.single_le_sum (f := fun o => (x o)^4) (fun _ _ => by positivity)
      (Finset.mem_univ i)

variable [DecidableEq O]

omit [Fintype O] in
/-- Empirical frequencies for the pilot experiment. -/
def freq (s : Fin N → O) (o : O) : ℝ := avg (fun t => if t = o then 1 else 0) s

lemma freq_coord_fourth (hp : ∑ o, p o = 1) (hN : 0 < N) (hp0 : ∀ o, 0 ≤ p o) (o : O) :
    (∑ s : Fin N → O, law p s * (freq s o - p o)^4) ≤ 3 / (N : ℝ)^2 := by
  let f : O → ℝ := fun t => if t = o then 1 else 0
  have h1 : p o ≤ 1 := hp ▸
    (Finset.single_le_sum (f := p) (fun i _ => hp0 i) (Finset.mem_univ o))
  have hm : ∑ t, p t * f t = p o := by simp [f]
  have h : ∀ t, |f t - ∑ y, p y * f y| ≤ 1 := by
    intro t
    rw [hm, abs_le]
    have := hp0 o
    unfold f
    split <;> constructor <;> linarith
  simpa only [hm, one_pow, mul_one, freq, f] using fourth hp hN hp0 f h

/-- Uniform fourth moment of the sup-norm estimation error, valid also
when some pilot outcomes have probability zero. -/
lemma freq_fourth (hp : ∑ o, p o = 1) (hN : 0 < N) (hp0 : ∀ o, 0 ≤ p o) :
    (∑ s : Fin N → O, law p s * ‖freq s - p‖^4) ≤ 3 * Fintype.card O / (N : ℝ)^2 := by
  calc
    _ ≤ ∑ s : Fin N → O, law p s * ∑ o, (freq s o - p o)^4 :=
      Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
        (norm_fourth_le (freq s - p)) (nonneg hp0 s)
    _ = ∑ o, ∑ s : Fin N → O, law p s * (freq s o - p o)^4 := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
    _ ≤ ∑ _ : O, (3 : ℝ) / (N : ℝ)^2 :=
      Finset.sum_le_sum fun o _ => freq_coord_fourth hp hN hp0 o
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- Markov estimate for the bad pilot transcripts. -/
lemma freq_tail (hp : ∑ o, p o = 1) (hN : 0 < N) (hp0 : ∀ o, 0 ≤ p o) {ε : ℝ} (hε : 0 < ε) :
    (∑ s : Fin N → O, if ε ≤ ‖freq s - p‖ then law p s else 0) ≤
      (3 * Fintype.card O / (N : ℝ)^2) / ε^4 := by
  rw [le_div_iff₀ (by positivity), Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum fun s _ => ?_) (freq_fourth hp hN hp0)
  split
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le ‹_› 4) (nonneg hp0 s)
  · rw [zero_mul]
    exact mul_nonneg (nonneg hp0 s) (by positivity)

end
end ZhouIID
end

section
namespace ZhouSchedule
open Filter Topology

private def k (n : ℕ) : ℕ := n.sqrt.sqrt

/-- An integer pilot size of order n^(3/4). -/
def n1 (n : ℕ) : ℕ := k n ^ 3

private theorem lower (n : ℕ) : k n ^ 4 ≤ n := by
  rw [show k n ^ 4 = (k n ^ 2)^2 by ring]
  exact (Nat.pow_le_pow_left (Nat.sqrt_le' n.sqrt) 2).trans (Nat.sqrt_le' n)

private theorem upper (n : ℕ) (h : 1 ≤ k n) : n ≤ 16 * k n ^ 4 := by
  have hk : n.sqrt.succ ≤ (k n + 1)^2 := Nat.lt_succ_sqrt' n.sqrt
  calc
    n ≤ n.sqrt.succ ^ 2 := (Nat.lt_succ_sqrt' n).le
    _ ≤ ((k n + 1)^2)^2 := Nat.pow_le_pow_left hk 2
    _ = (k n + 1)^4 := by ring
    _ ≤ (2 * k n)^4 := Nat.pow_le_pow_left (by omega) 4
    _ = _ := by ring

private theorem tk : Tendsto k atTop atTop := by
  refine tendsto_atTop.mpr fun a => ?_
  filter_upwards [eventually_ge_atTop ((a ^ 2)^2)] with n hn
  exact Nat.le_sqrt'.mpr (Nat.le_sqrt'.mpr hn)

private theorem tkReal : Tendsto (fun n => (k n : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp tk

theorem le (n : ℕ) : n1 n ≤ n := by
  rcases Nat.eq_zero_or_pos (k n) with h|h
  · simp [n1, h]
  exact (Nat.pow_le_pow_right h (by decide : 3 ≤ 4)).trans (lower n)

theorem first : Tendsto n1 atTop atTop :=
  (tendsto_pow_atTop (by decide : 3 ≠ 0)).comp tk

theorem second : Tendsto (fun n => n - n1 n) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ first
  filter_upwards [tk.eventually (eventually_ge_atTop 2)] with n hn
  have h : 2 * n1 n ≤ n := by
    calc
      _ ≤ k n * n1 n := Nat.mul_le_mul_right _ hn
      _ = k n ^ 4 := by unfold n1; ring
      _ ≤ n := lower n
  omega

theorem fraction : Tendsto (fun n : ℕ => (n1 n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tkReal.const_div_atTop 1) (Eventually.of_forall fun n => by positivity) ?_
  filter_upwards [tk.eventually (eventually_ge_atTop 1), eventually_ge_atTop 1] with n hk hn
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have h : n1 n * k n ≤ n := by
    rw [n1, ← pow_succ]
    exact lower n
  exact_mod_cast h

theorem ratio : Tendsto (fun n : ℕ => (n : ℝ) / (↑(n - n1 n : ℕ) : ℝ)) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => 1 - (n1 n : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub fraction
  have h' : Tendsto (fun n : ℕ => (1 - (n1 n : ℝ) / (n : ℝ))⁻¹) atTop (𝓝 1) := by
    simpa using h.inv₀ one_ne_zero
  refine h'.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [Nat.cast_sub (le n), ← div_self hn', ← sub_div, inv_div]

theorem small : Tendsto (fun n : ℕ => (n : ℝ) / (n1 n : ℝ)^2) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => (k n : ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tkReal
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (ht.const_div_atTop 16) (Eventually.of_forall fun n => by positivity) ?_
  filter_upwards [tk.eventually (eventually_ge_atTop 1)] with n hk
  have h : (n : ℝ) ≤ 16 * (k n : ℝ)^4 := by exact_mod_cast upper n hk
  rw [n1, Nat.cast_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ (16 * (k n : ℝ)^4) * (k n : ℝ)^2 := mul_le_mul_of_nonneg_right h (sq_nonneg _)
    _ = _ := by ring

end ZhouSchedule
end

section
namespace ZhouEnd
open Matrix Filter Topology
open scoped Matrix.Norms.Elementwise
noncomputable section

private theorem linear_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (F : E →ₗ[ℝ] ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x : E, ‖F x‖ ≤ D * ‖x‖ :=
  ⟨‖F.toContinuousLinearMap‖, norm_nonneg _, F.toContinuousLinearMap.le_opNorm⟩

/-- A coordinatewise quadratic bias is fourth order in every linear
functional of its outer product. -/
theorem outerBound {m : ℕ} (F : Matrix (Fin m) (Fin m) ℝ →ₗ[ℝ] ℝ)
    {C : ℝ} : ∃ D : ℝ, 0 ≤ D ∧ ∀ (b : Fin m → ℝ) (x : ℝ),
    (∀ i, |b i| ≤ C * x^2) → |F (Matrix.of fun i j => b i * b j)| ≤ D * x^4 := by
  obtain ⟨D, hD, hF⟩ := linear_bound F
  refine ⟨D * C^2, by positivity, ?_⟩
  intro b x hb
  let X : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => b i * b j
  have hx : ‖X‖ ≤ C^2 * x^4 := by
    apply (Matrix.norm_le_iff (by positivity : 0 ≤ C^2 * x^4)).mpr
    intro i j
    change ‖b i * b j‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul]
    calc
      _ ≤ (C * x^2) * (C * x^2) := mul_le_mul (hb i) (hb j) (abs_nonneg _)
        ((abs_nonneg _).trans (hb i))
      _ = _ := by ring
  rw [← Real.norm_eq_abs, mul_assoc]
  exact (hF X).trans (mul_le_mul_of_nonneg_left hx hD)

private theorem joint {U : Type} {f : ℕ → U → ℝ} {L : ℝ} :
    Tendsto (fun z : ℕ × U => f z.1 z.2) (comap Prod.fst atTop) (𝓝 L) ↔
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u, |f n u - L| < ε := by
  rw [Metric.tendsto_nhds]
  simp only [Real.dist_eq, eventually_comap]
  constructor
  · intro h ε hε
    filter_upwards [h ε hε] with n hn u
    exact hn (n,u) rfl
  · intro h ε hε
    filter_upwards [h ε hε] with n hn
    rintro ⟨k,u⟩ hk
    change k = n at hk
    subst k
    exact hn u

open ZhouSchedule in
theorem combine {U : Type} (f g : ℕ → U → ℝ) {L : ℝ}
    (hc : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u, |f n u - L| < ε)
    (hb : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u, |g n u| < ε) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ u,
      |(n : ℝ) / ((n - n1 n : ℕ) : ℝ) * f n u + g n u - L| < ε := by
  have h1 : Tendsto (fun z : ℕ × U => (z.1 : ℝ) / ((z.1 - n1 z.1 : ℕ) : ℝ))
      (comap Prod.fst atTop) (𝓝 1) := ratio.comp tendsto_comap
  have h2 := (joint (f := f)).mpr hc
  have h3 := (joint (f := g) (L := 0)).mpr (by simpa only [sub_zero] using hb)
  have h := (h1.mul h2).add h3
  rw [one_mul, add_zero] at h
  exact (joint (f := fun n u => (n : ℝ) / ((n - n1 n : ℕ) : ℝ) * f n u + g n u)).mp h

/-- Bring the two deterministic scaling factors outside a finite average. -/
theorem separate {O : Type} [Fintype O] (p f g : O → ℝ) (a b : ℝ) :
    (∑ s, p s * (a * f s + b * g s)) =
      a * (∑ s, p s * f s) + b * (∑ s, p s * g s) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

end
end ZhouEnd
end

section
/-!
# Linear costs for the conditional and mixed-state risk matrices
-/
namespace ZhouEnd
open MixedCloning.Optimal PurifMetrology Matrix ZhouLaw ZhouAdaptive Filter Topology
open scoped ComplexOrder
noncomputable section

/-- A constant one-outcome protocol, including in the empty-domain case. -/
def trivialProtocol (m d r : ℕ) : TwoStageProtocol m d r where
  n1 := fun _ => 0
  n1_le := fun n => Nat.zero_le n
  K1 := fun _ => 1
  K2 := fun _ => 1
  M1 := fun _ _ _ => 1
  M2 := fun _ _ _ _ => 1
  est := fun _ _ => 0
  povm1 := fun _ _ => ⟨fun _ => PosSemidef.one, by simp⟩
  povm2 := fun _ _ _ => ⟨fun _ => PosSemidef.one, by simp⟩

variable {m d r : ℕ}
section Linear
private theorem sum_linear {O S : Type} [Fintype O] [Fintype S]
    (p : O → ℝ) (q : S → ℝ)
    (X : O → Matrix (Fin m) (Fin m) ℝ) (A B : S → Matrix (Fin m) (Fin m) ℝ)
    (a b : ℝ) (F : Matrix (Fin m) (Fin m) ℝ →ₗ[ℝ] ℝ)
    (h : ∀ i j, (∑ o, p o * (a * X o i j)) =
      ∑ s, q s * (b * A s i j + a * B s i j)) :
    (∑ o, p o * (a * F (X o))) =
      ∑ s, q s * (b * F (A s) + a * F (B s)) := by
  have hmat : (∑ o, p o • (a • X o)) = ∑ s, q s • (b • A s + a • B s) := by
    ext i j
    simpa only [Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul] using h i j
  simpa only [map_sum, map_smul, map_add, smul_eq_mul] using congrArg F hmat

theorem linear_mse (n1 : ℕ → ℕ) (hle : ∀ n, n1 n ≤ n) {k : ℕ}
    (M : Fin k → Op (Fin d × Fin r)) (hM : IsPOVM M) {K : ℕ → ℕ}
    (N : ∀ n, (Fin (n1 n) → Fin k) → Fin (K n) → Op (Fin d × Fin r))
    (hN : ∀ n s, IsPOVM (N n s))
    (f : ∀ n, (Fin (n1 n) → Fin k) → Fin (K n) → Fin m → ℝ)
    (n : ℕ) {v : Fin d × Fin r → ℂ} (hv : star v ⬝ᵥ v = 1)
    (hn : 0 < n - n1 n) (θ : EuclideanSpace ℝ (Fin m))
    (F : Matrix (Fin m) (Fin m) ℝ →ₗ[ℝ] ℝ) :
    (∑ o, condLaw (protocol n1 hle M hM N hN f) n v o *
      (n * F (loss (protocol n1 hle M hM N hN f) n θ o))) =
    ∑ s : Fin (n1 n) → Fin k, ZhouIID.law (outcomeLaw (proj v) M) s *
      ((n : ℝ) / ((n - n1 n : ℕ) : ℝ) *
        F (Matrix.of (cov (outcomeLaw (proj v) (N n s)) (f n s))) +
      n * F (Matrix.of (fun i j =>
        (mu (outcomeLaw (proj v) (N n s)) (f n s) i - θ i) *
        (mu (outcomeLaw (proj v) (N n s)) (f n s) j - θ j)))) :=
  sum_linear _ _ _ (fun s => Matrix.of (cov (outcomeLaw (proj v) (N n s)) (f n s)))
    (fun s => Matrix.of (fun i j =>
        (mu (outcomeLaw (proj v) (N n s)) (f n s) i - θ i) *
        (mu (outcomeLaw (proj v) (N n s)) (f n s) j - θ j)))
    _ _ F (scaled_mse n1 hle M hM N hN f n hv hn θ)

end Linear

variable {S Θ : Set (EuclideanSpace ℝ (Fin m))}
    {ρ : EuclideanSpace ℝ (Fin m) → Matrix (Fin d) (Fin d) ℂ}
    {lam : Fin d → EuclideanSpace ℝ (Fin m) → ℝ}
    {e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ)}
    {θ : EuclideanSpace ℝ (Fin m)}

theorem restrict (hS : SpectralOn S ρ r lam e) (hsub : Θ ⊆ S) : SpectralOn Θ ρ r lam e where
  trace_one := fun t ht => hS.trace_one t (hsub ht)
  orthonormal := fun t ht => hS.orthonormal t (hsub ht)
  decomp := fun t ht => hS.decomp t (hsub ht)
  pos := fun t ht => hS.pos t (hsub ht)
  zero := fun t ht => hS.zero t (hsub ht)
  distinct := fun t ht => hS.distinct t (hsub ht)
  smooth_lam := fun i => (hS.smooth_lam i).mono hsub
  smooth_e := fun i j => (hS.smooth_e i j).mono hsub

/-- Any linear risk statistic commutes with averaging over a purification. -/
theorem linear_limit (hrd : r ≤ d) (hS : SpectralOn S ρ r lam e)
    (P : TwoStageProtocol m d r)
    (R : (n : ℕ) → QAlgorithms.Superop (Word (Fin d) n) (Word (Fin d × Fin r) n))
    (hR : ∀ n, IsRPC d r n (R n)) (hθ : θ ∈ S)
    (F : Matrix (Fin m) (Fin m) ℝ →ₗ[ℝ] ℝ) (L : ℝ)
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ U : Matrix.unitaryGroup (Fin r) ℂ,
    |(∑ o, condLaw P n (purU hrd lam e θ U) o * (n * F (loss P n θ o))) - L| < ε) :
    Tendsto (fun n : ℕ => F ((n : ℝ) • P.mse n (R n) (ρ θ) θ)) atTop (𝓝 L) := by
  have h := transfer hrd hS hθ P R hR (fun n o => n * F (loss P n θ o)) L hu
  refine h.congr' (Eventually.of_forall fun n => ?_)
  simp only [mse_sum P R, map_smul, map_sum, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

end
end ZhouEnd
end

section
namespace ZhouIID
open Filter Topology
noncomputable section

variable {U O : Type*} [Fintype O] [DecidableEq O]

/-- A deterministic error bounded by a constant plus a quartic remainder
has a uniform expectation bound under pilot sampling. -/
lemma pilot_bound {p : O → ℝ} (hp : ∑ o, p o = 1) (hp0 : ∀ o, 0 ≤ p o)
    {N : ℕ} (hN : 0 < N) (f : (O → ℝ) → ℝ) {C L η : ℝ} (hc : 0 ≤ C)
    (hb : ∀ y, |f y - L| ≤ η + C * ‖y - p‖^4) :
    |(∑ s : Fin N → O, law p s * f (freq s)) - L| ≤
      η + C * (3 * Fintype.card O / (N : ℝ)^2) := by
  have he : (∑ s : Fin N → O, law p s * f (freq s)) - L =
      ∑ s : Fin N → O, law p s * (f (freq s) - L) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, total hp N, one_mul]
  rw [he]
  calc
    _ ≤ ∑ s : Fin N → O, |law p s * (f (freq s) - L)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s : Fin N → O, law p s * (η + C * ‖freq s - p‖^4) := by
      refine Finset.sum_le_sum fun s _ => ?_
      rw [abs_mul, abs_of_nonneg (nonneg hp0 s)]
      exact mul_le_mul_of_nonneg_left (hb (freq s)) (nonneg hp0 s)
    _ = η + C * ∑ s : Fin N → O, law p s * ‖freq s - p‖^4 := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, total hp N, one_mul]
      rw [Finset.mul_sum]
      exact congrArg (η + ·) (Fintype.sum_congr _ _ fun s => mul_left_comm _ _ _)
    _ ≤ _ := by gcongr; exact freq_fourth hp hN hp0

variable (p : U → O → ℝ) (hp : ∀ u, ∑ o, p u o = 1) (hp0 : ∀ u o, 0 ≤ p u o)
    (f : U → (O → ℝ) → ℝ) {C L : ℝ}
include hp hp0

theorem pilot (hl : ∀ η : ℝ, 0 < η → ∃ D : ℝ, 0 ≤ D ∧
    ∀ u y, |f u y - L| ≤ η + D * ‖y - p u‖^4) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ u,
      |(∑ s : Fin n → O, law (p u) s * f u (freq s)) - L| < ε := by
  intro ε hε
  obtain ⟨D,hD,h⟩ := hl (ε/2) (half_pos hε)
  have ht : Tendsto (fun n : ℕ => (n : ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ => D * (3 * Fintype.card O / (n : ℝ)^2)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (ht.const_div_atTop (3 * Fintype.card O)).const_mul D
  filter_upwards [hlim.eventually (gt_mem_nhds (half_pos hε)), eventually_gt_atTop 0] with n hn hn'
  intro u
  refine (pilot_bound (hp u) (hp0 u) hn' (f u) hD (h u)).trans_lt ?_
  exact (add_lt_add_right hn (ε/2)).trans_eq (add_halves ε)

/-- Uniform conditional stability and a global bound imply uniform
convergence of expected scores evaluated at the empirical frequencies. -/
theorem uniform (hc : 0 < C) (hb : ∀ u y, |f u y| ≤ C)
    (hl : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ u y, ‖y - p u‖ < δ → |f u y - L| < ε) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ u,
      |(∑ s : Fin n → O, law (p u) s * f u (freq s)) - L| < ε := by
  apply pilot p hp hp0 f
  intro η hη
  obtain ⟨δ,hδ,h⟩ := hl η hη
  refine ⟨(C + |L|) / δ^4, by positivity, fun u y => ?_⟩
  rcases lt_or_ge ‖y - p u‖ δ with hi|hi
  · exact (h u y hi).le.trans (le_add_of_nonneg_right (by positivity))
  calc
    _ ≤ C + |L| := (abs_sub _ _).trans (add_le_add_left (hb u y) _)
    _ = (C + |L|) / δ^4 * δ^4 := (div_mul_cancel₀ _ (by positivity)).symm
    _ ≤ (C + |L|) / δ^4 * ‖y - p u‖^4 := by gcongr
    _ ≤ _ := le_add_of_nonneg_left hη.le

/-- A quadratic deterministic bias converges uniformly in expectation. -/
theorem bias (hc : 0 < C) (hb : ∀ u y, |f u y - L| ≤ C * ‖y - p u‖^2) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ u,
      |(∑ s : Fin n → O, law (p u) s * f u (freq s)) - L| < ε := by
  apply pilot p hp hp0 f
  intro η hη
  refine ⟨C^2 / (4 * η), by positivity, fun u y => (hb u y).trans ?_⟩
  field_simp
  nlinarith [sq_nonneg (C * ‖y - p u‖^2 - 2 * η)]

/-- For a quartic error, scaling by the total sample size still gives
a vanishing expected contribution. -/
theorem scaled (hc : 0 ≤ C) (hb : ∀ u y, |f u y| ≤ C * ‖y - p u‖^4) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ u,
      |(n : ℝ) * ∑ s : Fin (ZhouSchedule.n1 n) → O, law (p u) s * f u (freq s)| < ε := by
  intro ε hε
  have hlim : Tendsto (fun n : ℕ =>
      (n : ℝ) / (ZhouSchedule.n1 n : ℝ)^2 * (C * (3 * Fintype.card O))) atTop (𝓝 0) := by
    simpa only [zero_mul] using ZhouSchedule.small.mul_const (C * (3 * Fintype.card O))
  filter_upwards [hlim.eventually (gt_mem_nhds hε),
    ZhouSchedule.first.eventually (eventually_gt_atTop 0)] with n hn hn'
  intro u
  have h := pilot_bound (hp u) (hp0 u) hn' (f u) (η := 0) (L := 0) hc
    (fun y => by simpa only [sub_zero, zero_add] using hb u y)
  rw [sub_zero, zero_add] at h
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
  refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n)).trans_lt ?_
  convert hn using 1
  ring

end
end ZhouIID
end

section
/-!
# From uniform local designs to a two-stage estimator

A pilot POVM is repeated on a vanishing fraction of the sample. Its empirical
frequencies select a second POVM and finite score table. Uniform control of
the one-copy covariance near the true pilot distribution and a quadratic
bias bound suffice for the asymptotic risk. The local design may be chosen
discontinuously, since each finite experiment has only finitely many pilot
transcripts.
-/
namespace ZhouEnd
open MixedCloning.Optimal PurifMetrology Matrix ZhouLaw ZhouAdaptive Filter Topology
open ZhouSchedule (n1)
open ZhouIID (law freq)
noncomputable section
variable {m d r k l : ℕ} {ι : Type}

section Pilot

/-- The first-stage sampling cost disappears, and the expectation of the
scaled squared bias vanishes by the fourth-moment estimate. -/
theorem risk {U : Type} (p : U → Fin k → ℝ) (hp : ∀ u, ∑ o, p u o = 1)
    (hp0 : ∀ u o, 0 ≤ p u o) (w : U → (Fin k → ℝ) → ℝ) (L : ℝ)
    (b : U → (Fin k → ℝ) → Fin m → ℝ)
    (F : Matrix (Fin m) (Fin m) ℝ →ₗ[ℝ] ℝ)
    {C D : ℝ} (hb : ∀ u y i, |b u y i| ≤ C * ‖y - p u‖^2)
    (hD : 0 < D) (hc : ∀ u y, |w u y| ≤ D)
    (hl : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ u y, ‖y - p u‖ < δ → |w u y - L| < ε) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ u,
      |(∑ s : Fin (n1 n) → Fin k, ZhouIID.law (p u) s *
        ((n : ℝ) / ((n - n1 n : ℕ) : ℝ) * w u (freq s) +
        n * F (Matrix.of (fun i j => b u (freq s) i * b u (freq s) j)))) - L| < ε := by
  let B (u : U) (y : Fin k → ℝ) := F (Matrix.of (fun i j => b u y i * b u y j))
  obtain ⟨A,hA,hB⟩ := outerBound F (C := C)
  have hwb : ∀ u y, |B u y| ≤ A * ‖y - p u‖^4 :=
    fun u y => hB _ _ (hb u y)
  have hv := ZhouIID.uniform p hp hp0 w hD hc hl
  have hs := ZhouIID.scaled p hp hp0 B hA hwb
  have h := combine
    (fun n u => ∑ s : Fin (n1 n) → Fin k, ZhouIID.law (p u) s * w u (freq s))
    (fun n u => (n : ℝ) * ∑ s : Fin (n1 n) → Fin k, ZhouIID.law (p u) s * B u (freq s))
    (L := L) (fun ε hε => ZhouSchedule.first.eventually (hv ε hε)) hs
  intro ε hε
  filter_upwards [h ε hε] with n hn u
  rw [separate (fun s : Fin (n1 n) → Fin k => ZhouIID.law (p u) s)
    (fun s => w u (freq s)) (fun s => B u (freq s))]
  exact hn u

end Pilot

variable {S Θ : Set (EuclideanSpace ℝ (Fin m))}
    {ρ : EuclideanSpace ℝ (Fin m) → Matrix (Fin d) (Fin d) ℂ}
    {lam : Fin d → EuclideanSpace ℝ (Fin m) → ℝ}
    {e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ)}

set_option maxHeartbeats 800000 in
theorem endgame (hrd : r ≤ d) (hS : SpectralOn S ρ r lam e) (hsub : Θ ⊆ S)
    (F : ι → Matrix (Fin m) (Fin m) ℝ →ₗ[ℝ] ℝ)
    (L : ι → EuclideanSpace ℝ (Fin m) → ℝ)
    (M : Fin k → Op (Fin d × Fin r)) (hM : IsPOVM M)
    (G : (Fin k → ℝ) → Fin l → Op (Fin d × Fin r)) (hG : ∀ y, IsPOVM (G y))
    (g : (Fin k → ℝ) → Fin l → Fin m → ℝ)
    (hb : ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Θ, ∀ U : Matrix.unitaryGroup (Fin r) ℂ, ∀ y i,
      |mu (outcomeLaw (proj (purU hrd lam e t U)) (G y)) (g y) i - t i| ≤
        C * ‖y - outcomeLaw (proj (purU hrd lam e t U)) M‖^2)
    (hc : ∀ a, ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Θ, ∀ U : Matrix.unitaryGroup (Fin r) ℂ, ∀ y,
      |F a (Matrix.of (cov (outcomeLaw (proj (purU hrd lam e t U)) (G y)) (g y)))| ≤ C)
    (hl : ∀ t ∈ Θ, ∀ a ε, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ U : Matrix.unitaryGroup (Fin r) ℂ, ∀ y,
        ‖y - outcomeLaw (proj (purU hrd lam e t U)) M‖ < δ →
        |F a (Matrix.of (cov (outcomeLaw (proj (purU hrd lam e t U)) (G y)) (g y))) -
          L a t| < ε) :
    ∃ P : TwoStageProtocol m d r,
      ∀ R : (n : ℕ) → QAlgorithms.Superop (Word (Fin d) n) (Word (Fin d × Fin r) n),
        (∀ n, IsRPC d r n (R n)) →
        AsymptoticallyUnbiased Θ (fun n t => P.mean n (R n) (ρ t)) ∧
        ∀ t ∈ Θ, ∀ a, Tendsto (fun n : ℕ => F a ((n : ℝ) • P.mse n (R n) (ρ t) t))
          atTop (𝓝 (L a t)) := by
  let N (n : ℕ) (s : Fin (n1 n) → Fin k) := G (freq s)
  have hN : ∀ n s, IsPOVM (N n s) := fun _ _ => hG _
  let f (n : ℕ) (s : Fin (n1 n) → Fin k) := g (freq s)
  let P := protocol n1 ZhouSchedule.le M hM (K := fun _ => l) N hN f
  let v (t : EuclideanSpace ℝ (Fin m)) (U : Matrix.unitaryGroup (Fin r) ℂ) :=
    purU hrd lam e t U
  let p t U := outcomeLaw (proj (v t U)) M
  let q t U y := outcomeLaw (proj (v t U)) (G y)
  have hv : ∀ t ∈ Θ, ∀ U, star (v t U) ⬝ᵥ v t U = 1 :=
    fun _ ht U => ZhouTrace.norm hrd hS (hsub ht) U
  have hp : ∀ t ∈ Θ, ∀ U, ∑ o, p t U o = 1 := fun t ht U => born_total hM (hv t ht U)
  have hp0 : ∀ t U o, 0 ≤ p t U o := fun t U => born_nonneg hM (v t U)
  have hn : ∀ᶠ n in atTop, 0 < n - n1 n :=
    ZhouSchedule.second.eventually (eventually_gt_atTop 0)
  obtain ⟨C,hC,hb⟩ := hb
  refine ⟨P, ?_⟩
  intro R hR
  constructor
  · apply ZhouLaw.unbiased hrd (restrict hS hsub) P R hR
    intro t ht i ε hε
    have h := ZhouIID.bias (p t) (hp t ht) (hp0 t)
      (fun U y => mu (q t U y) (g y) i) hC (L := t i) (fun U y => hb t ht U y i) ε hε
    filter_upwards [hn, ZhouSchedule.first.eventually h] with n hn' h' U
    rw [ZhouAdaptive.mean n1 ZhouSchedule.le M hM (K := fun _ => l) N hN f n (hv t ht U) hn' i]
    exact h' U
  · intro t ht a
    apply linear_limit hrd hS P R hR (hsub ht) (F a) (L a t)
    obtain ⟨D,hD,hc⟩ := hc a
    have h := risk (p t) (hp t ht) (hp0 t)
      (fun U y => F a (Matrix.of (cov (q t U y) (g y)))) (L a t)
      (fun U y i => mu (q t U y) (g y) i - t i) (F a)
      (C := C) (hb t ht) hD (hc t ht) (hl t ht a)
    intro ε hε
    filter_upwards [hn, h ε hε] with n hn' h' U
    rw [linear_mse n1 ZhouSchedule.le M hM (K := fun _ => l) N hN f n (hv t ht U) hn' t (F a)]
    exact h' U

end
end ZhouEnd
end

section
/-!
# A finite, stable, informationally complete measurement

For every real basis element B of the Hermitian matrices use the effects
‖B‖ I + B and ‖B‖ I − B. Include one extra identity to handle zero-dimensional
spaces uniformly. One scalar normalizes the family to a POVM. A linear left
inverse on all real outcome vectors recovers Hermitian matrices exactly.
-/

namespace ZhouTomo

open Matrix PurifMetrology
open scoped MatrixOrder ComplexOrder

noncomputable section

variable {α : Type} [Fintype α] [DecidableEq α]

private abbrev Herm (α : Type) := selfAdjoint.submodule ℝ (Matrix α α ℂ)

private def pair (X : Matrix α α ℂ) : Herm α →ₗ[ℝ] ℝ where
  toFun Y := (X * Y.val).trace.re
  map_add' Y Z := by simp [Matrix.mul_add]
  map_smul' t Y := by simp [Complex.real_smul]

private def readout {K : ℕ} (M : Fin K → Matrix α α ℂ) : Herm α →ₗ[ℝ] (Fin K → ℝ) where
  toFun X := outcomeLaw X.val M
  map_add' X Y := by ext i; simp [outcomeLaw, Matrix.add_mul]
  map_smul' a X := by ext i; simp [outcomeLaw, Complex.real_smul]

section Construction
open scoped Matrix.Norms.L2Operator

private def effect (Y : Herm α) (s : Bool) : Matrix α α ℂ :=
  if s then ‖Y.val‖ • (1 : Matrix α α ℂ) + Y.val else ‖Y.val‖ • (1 : Matrix α α ℂ) - Y.val

private theorem effect_psd (Y : Herm α) (s : Bool) : (effect Y s).PosSemidef := by
  have h : _root_.IsSelfAdjoint Y.val := Y.property
  apply Matrix.nonneg_iff_posSemidef.mp
  cases s
  · change 0 ≤ ‖Y.val‖ • (1 : Matrix α α ℂ) - Y.val
    apply sub_nonneg.mpr
    simpa only [Algebra.algebraMap_eq_smul_one] using h.le_algebraMap_norm_self
  · change 0 ≤ ‖Y.val‖ • (1 : Matrix α α ℂ) + Y.val
    rw [add_comm]
    apply neg_le_iff_add_nonneg.mp
    simpa only [Algebra.algebraMap_eq_smul_one] using h.neg_algebraMap_norm_le_self

private theorem effect_diff (Y : Herm α) (X : Matrix α α ℂ)
    (hp : (X * effect Y true).trace.re = 0) (hm : (X * effect Y false).trace.re = 0) :
    pair X Y = 0 := by
  change (X * Y.val).trace.re = 0
  simp only [effect, if_true, Bool.false_eq_true, if_false, Matrix.mul_add, Matrix.mul_sub,
    trace_add, trace_sub, Complex.add_re, Complex.sub_re] at hp hm
  linarith

set_option maxHeartbeats 600000 in
/-- A finite measurement separating Hermitian matrices, including the zero-dimensional case. -/
theorem exists_ic (α : Type) [Fintype α] [DecidableEq α] :
    ∃ (K : ℕ) (M : Fin K → Matrix α α ℂ), IsPOVM M ∧
      ∀ X : Matrix α α ℂ, X.IsHermitian → (∀ i, (X * M i).trace.re = 0) → X = 0 := by
  let ι := Fin (Module.finrank ℝ (Herm α))
  let B : Module.Basis ι ℝ (Herm α) := Module.finBasis ℝ (Herm α)
  let Ω := Option (ι × Bool)
  let N : Ω → Matrix α α ℂ := fun o => match o with
    | none => 1
    | some (i,s) => effect (B i) s
  let t : ℝ := 1 + ∑ i, (‖(B i).val‖ + ‖(B i).val‖)
  have ht : 0 < t := by unfold t; positivity
  have hN : ∀ o, (N o).PosSemidef := by
    rintro (_ | ⟨i,s⟩)
    · exact Matrix.PosSemidef.one
    · exact effect_psd (B i) s
  have hsum : ∑ o, N o = t • (1 : Matrix α α ℂ) := by
    rw [Fintype.sum_option, Fintype.sum_prod_type]
    unfold t
    rw [add_smul, one_smul, Finset.sum_smul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_bool, add_smul]
    simp only [N, effect, if_true, Bool.false_eq_true, if_false]
    abel
  let e := (Fintype.equivFin Ω).symm
  refine ⟨_, fun i => t⁻¹ • N (e i), ⟨fun i => (hN _).smul (inv_nonneg.mpr ht.le), ?_⟩, ?_⟩
  · rw [← Finset.smul_sum, Equiv.sum_comp e N, hsum, inv_smul_smul₀ ht.ne']
  · intro X hX hzero
    have hz (o : Ω) : (X * N o).trace.re = 0 := by
      have hs := hzero (e.symm o)
      simp only [e.apply_symm_apply, Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hs
      exact (mul_eq_zero.mp hs).resolve_left (inv_ne_zero ht.ne')
    have hpair : pair X = 0 := B.ext fun i =>
      effect_diff (B i) X (hz (some (i,true))) (hz (some (i,false)))
    have hself : (X * X).trace.re = 0 := by
      change pair X (⟨X,hX⟩ : Herm α) = 0
      rw [hpair]
      rfl
    apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
    rw [hX.eq, ← ZhouLaw.real_pair hX hX, hself, Complex.ofReal_zero]

end Construction

open scoped Matrix.Norms.Elementwise

/-- Real-linear reconstruction of a Hermitian input on the whole outcome space. -/
theorem exists_decoder (α : Type) [Fintype α] [DecidableEq α] :
    ∃ (K : ℕ) (M : Fin K → Matrix α α ℂ)
      (D : (Fin K → ℝ) →L[ℝ] Matrix α α ℂ), IsPOVM M ∧
        ∀ X : Matrix α α ℂ, X.IsHermitian → D (outcomeLaw X M) = X := by
  obtain ⟨K,M,hM,hsep⟩ := exists_ic α
  have hk : (readout M).ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro X hX
    exact Subtype.ext (hsep X.val X.property (fun i => congrFun hX i))
  obtain ⟨D,hD⟩ := (readout M).exists_leftInverse_of_injective hk
  refine ⟨K,M, ((Herm α).subtype.comp D).toContinuousLinearMap, hM, ?_⟩
  intro X hX
  exact congrArg Subtype.val (DFunLike.congr_fun hD ⟨X,hX⟩)

private theorem bounded {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] (D : E →L[ℝ] F) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y, ‖D x - D y‖ ≤ C * ‖x - y‖ := by
  refine ⟨‖D‖ + 1,by positivity,?_⟩
  intro x y
  rw [← map_sub]
  exact (D.le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))

/-- Uniform stability in the entrywise maximum norm and the maximum error of the frequencies. -/
theorem exists_stable (α : Type) [Fintype α] [DecidableEq α] :
    ∃ (K : ℕ) (M : Fin K → Matrix α α ℂ) (C : ℝ), IsPOVM M ∧ 0 < C ∧
      ∀ X Y : Matrix α α ℂ, X.IsHermitian → Y.IsHermitian →
        ‖X - Y‖ ≤ C * ‖outcomeLaw X M - outcomeLaw Y M‖ := by
  obtain ⟨K,M,D,hM,hD⟩ := exists_decoder α
  obtain ⟨C,hC,h⟩ := bounded D
  refine ⟨K,M,C,hM,hC,?_⟩
  intro X Y hX hY
  calc
    ‖X - Y‖ = ‖D (outcomeLaw X M) - D (outcomeLaw Y M)‖ := by rw [hD X hX, hD Y hY]
    _ ≤ _ := h (outcomeLaw X M) (outcomeLaw Y M)

/-- Choose a closest predicted frequency vector. Each observation vector is mapped back
to the model using compactness. No regularity of the selector is required for finite data. -/
theorem pilot {T : Type} [TopologicalSpace T] {S : Set T}
    (hS : IsCompact S) (hne : S.Nonempty) {α : Type} [Fintype α] [DecidableEq α]
    (P : T → Matrix α α ℂ) (hP : ContinuousOn P S) (hH : ∀ x ∈ S, (P x).IsHermitian) :
    ∃ (K : ℕ) (M : Fin K → Matrix α α ℂ) (C : ℝ) (pick : (Fin K → ℝ) → T),
      IsPOVM M ∧ 0 < C ∧ (∀ y, pick y ∈ S) ∧
        ∀ x ∈ S, ∀ y, ‖P (pick y) - P x‖ ≤ C * ‖y - outcomeLaw (P x) M‖ := by
  obtain ⟨K,M,B,hM,hB,h⟩ := exists_stable α
  let p : T → Fin K → ℝ := fun x => outcomeLaw (P x) M
  have hp : ContinuousOn p S := by
    apply continuousOn_pi.mpr
    intro i
    have hc : Continuous (fun X : Matrix α α ℂ => (X * M i).trace.re) :=
      Complex.continuous_re.comp ((continuous_id.matrix_mul continuous_const).matrix_trace)
    exact hc.comp_continuousOn hP
  have near (y : Fin K → ℝ) : ∃ z ∈ S, ∀ x ∈ S, ‖p z - y‖ ≤ ‖p x - y‖ := by
    obtain ⟨z,hz,hmin⟩ := hS.exists_isMinOn hne (hp.sub (continuousOn_const (c := y))).norm
    exact ⟨z,hz,fun _ hx => hmin hx⟩
  choose pick hmem hmin using near
  refine ⟨K,M,B*2,pick,hM,by positivity,hmem,?_⟩
  intro x hx y
  refine (h _ _ (hH _ (hmem y)) (hH _ hx)).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hB.le
  change ‖p (pick y) - p x‖ ≤ 2 * ‖y - p x‖
  refine (norm_sub_le_norm_sub_add_norm_sub _ y _).trans ?_
  rw [two_mul]
  exact add_le_add_left ((hmin y x hx).trans_eq (norm_sub_rev _ _)) _

end
end ZhouTomo
end

section
/-!
# A first-stage selector for a purified spectral family

Minimize the maximum discrepancy with the observed frequencies on the compact
set of model centers. The purified projector and the mixed marginal are
controlled linearly in that discrepancy. Injectivity of the original model
then gives uniform consistency of the parameter selector, even though the
environmental unitary is only identifiable modulo phase.
-/

namespace ZhouPilot
open Matrix PurifMetrology
open scoped Matrix.Norms.Elementwise ComplexOrder

noncomputable section

abbrev Param (m r : ℕ) := EuclideanSpace ℝ (Fin m) × Matrix.unitaryGroup (Fin r) ℂ

variable {m d r : ℕ} {Θ Θd : Set (EuclideanSpace ℝ (Fin m))}
    {ρ : EuclideanSpace ℝ (Fin m) → Matrix (Fin d) (Fin d) ℂ}
    {lam : Fin d → EuclideanSpace ℝ (Fin m) → ℝ}
    {e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ)}

def state (hrd : r ≤ d)
    (lam : Fin d → EuclideanSpace ℝ (Fin m) → ℝ)
    (e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ))
    (x : Param m r) : Matrix (Fin d × Fin r) (Fin d × Fin r) ℂ :=
  proj (purU hrd lam e x.1 x.2)

theorem continuous_state (hrd : r ≤ d) (hA : AppendixA_Thm2 Θ Θd ρ r lam e) :
    ContinuousOn (state hrd lam e) (closure Θ ×ˢ Set.univ) := by
  let K : Set (Param m r) := closure Θ ×ˢ Set.univ
  let v := fun p : Param m r => purU hrd lam e p.1 p.2
  have hS := hA.regular.spectral
  have hv (i : Fin d × Fin r) : ContinuousOn (fun p : Param m r => v p i) K := by
    refine continuousOn_finsetSum _ fun j _ => ?_
    have hmap : Set.MapsTo (fun p : Param m r => p.1) K Θd := fun _ hp => hA.closure_subset hp.1
    have hl := (hS.smooth_lam (Fin.castLE hrd j)).continuousOn.comp
      continuous_fst.continuousOn hmap
    have he := (hS.smooth_e (Fin.castLE hrd j) i.1).continuousOn.comp
      continuous_fst.continuousOn hmap
    exact ((Complex.continuous_ofReal.comp_continuousOn hl.sqrt).mul he).mul
      ((continuous_subtype_val.comp continuous_snd).matrix_elem i.2 j).continuousOn
  rw [continuousOn_iff_continuous_domRestrict]
  apply continuous_matrix
  intro i j
  exact continuousOn_iff_continuous_domRestrict.mp ((hv i).mul (hv j).star)

theorem marginal_bound (hrd : r ≤ d) (hA : AppendixA_Thm2 Θ Θd ρ r lam e)
    {x y : Param m r} (hx : x.1 ∈ closure Θ) (hy : y.1 ∈ closure Θ) :
    ‖ρ x.1 - ρ y.1‖ ≤ (r : ℝ) * ‖state hrd lam e x - state hrd lam e y‖ := by
  let A := state hrd lam e x - state hrd lam e y
  apply (Matrix.norm_le_iff (by positivity)).mpr
  intro i j
  have h (z : Param m r) (hz : z.1 ∈ closure Θ) :
      (∑ c, state hrd lam e z (i,c) (j,c)) = ρ z.1 i j :=
    ZhouTrace.partialTrace hrd hA.regular.spectral (hA.closure_subset hz) z.2 i j
  rw [Matrix.sub_apply, ← h x hx, ← h y hy, ← Finset.sum_sub_distrib]
  change ‖∑ c, A (i,c) (j,c)‖ ≤ (r : ℝ) * ‖A‖
  calc
    _ ≤ ∑ c, ‖A (i,c) (j,c)‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin r, ‖A‖ :=
      Finset.sum_le_sum fun c _ => (Matrix.norm_le_iff (norm_nonneg A)).mp le_rfl (i,c) (j,c)
    _ = _ := by simp

/-- Uniform separation of distinct system parameters by the pure-state model. -/
theorem inverse_uniform (hrd : r ≤ d) (hA : AppendixA_Thm2 Θ Θd ρ r lam e)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y : Param m r, x.1 ∈ closure Θ → y.1 ∈ closure Θ →
      ‖state hrd lam e x - state hrd lam e y‖ < δ → ‖x.1 - y.1‖ < ε := by
  let K : Set (Param m r) := closure Θ ×ˢ Set.univ
  have hk : IsCompact K := hA.isBounded.isCompact_closure.prod isCompact_univ
  let L := {p : Param m r × Param m r | ε ≤ ‖p.1.1 - p.2.1‖}
  have hl : IsClosed L := isClosed_le continuous_const (by unfold Param; fun_prop)
  let F := fun p : Param m r × Param m r => ‖state hrd lam e p.1 - state hrd lam e p.2‖
  have hc : ContinuousOn F (K ×ˢ K) := by
    have hs := continuous_state hrd hA
    exact ((hs.comp continuous_fst.continuousOn (fun _ hp => hp.1)).sub
      (hs.comp continuous_snd.continuousOn (fun _ hp => hp.2))).norm
  have hp : ∀ p ∈ (K ×ˢ K) ∩ L, 0 < F p := by
    rintro ⟨x,y⟩ ⟨⟨hx,hy⟩,hbad⟩
    change ε ≤ ‖x.1 - y.1‖ at hbad
    change 0 < ‖state hrd lam e x - state hrd lam e y‖
    apply norm_pos_iff.mpr
    intro he
    have hb := marginal_bound hrd hA (x := x) (y := y) hx.1 hy.1
    rw [he, norm_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at hb
    have eq := hA.regular.injective (hA.closure_subset hx.1) (hA.closure_subset hy.1) hb
    rw [eq, sub_self, norm_zero] at hbad
    exact hε.not_ge hbad
  obtain ⟨δ,hδ,hd⟩ := ((hk.prod hk).inter_right hl).exists_forall_le'
    (hc.mono Set.inter_subset_left) (a := 0) hp
  refine ⟨δ,hδ,?_⟩
  intro x y hx hy hxy
  by_contra! hbad
  exact hxy.not_ge (hd (x,y) ⟨⟨⟨hx,Set.mem_univ _⟩,⟨hy,Set.mem_univ _⟩⟩,hbad⟩)

/-- The pilot gives simultaneous state error bounds and uniform parameter consistency. -/
theorem exists_pilot (hrd : r ≤ d) (hA : AppendixA_Thm2 Θ Θd ρ r lam e) (hne : Θ.Nonempty) :
    ∃ (K : ℕ) (M : Fin K → Matrix (Fin d × Fin r) (Fin d × Fin r) ℂ) (C : ℝ)
      (pick : (Fin K → ℝ) → Param m r), IsPOVM M ∧ 0 < C ∧
      (∀ y, (pick y).1 ∈ closure Θ) ∧
      (∀ x : Param m r, x.1 ∈ closure Θ → ∀ y,
        max ‖state hrd lam e (pick y) - state hrd lam e x‖ ‖ρ (pick y).1 - ρ x.1‖ ≤
          C * ‖y - outcomeLaw (state hrd lam e x) M‖) ∧
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x : Param m r, x.1 ∈ closure Θ → ∀ y,
        ‖y - outcomeLaw (state hrd lam e x) M‖ < δ → ‖(pick y).1 - x.1‖ < ε := by
  let S : Set (Param m r) := closure Θ ×ˢ Set.univ
  have hs : IsCompact S := hA.isBounded.isCompact_closure.prod isCompact_univ
  have hne' : S.Nonempty := hne.closure.prod Set.univ_nonempty
  have hh : ∀ x ∈ S, (state hrd lam e x).IsHermitian := by
    intro x _
    simp [state, IsHermitian, proj]
  obtain ⟨K,M,B,pick,hM,hB,hpick,hx⟩ := ZhouTomo.pilot hs hne' _
    (continuous_state hrd hA) hh
  refine ⟨K,M, max 1 (r : ℝ) * B, pick, hM, by positivity, fun y => (hpick y).1, ?_, ?_⟩
  · intro x hθ y
    have hb := hx x ⟨hθ, Set.mem_univ _⟩ y
    rw [mul_assoc]
    have hη := le_trans (norm_nonneg _) hb
    apply max_le
    · exact hb.trans (le_mul_of_one_le_left hη (le_max_left _ _))
    · exact (marginal_bound hrd hA (x := pick y) (y := x) (hpick y).1 hθ).trans
        (mul_le_mul (le_max_right _ _) hb (norm_nonneg _) (by positivity))
  · intro ε hε
    obtain ⟨η,hη,hi⟩ := inverse_uniform hrd hA ε hε
    refine ⟨η / B, div_pos hη hB, ?_⟩
    intro x hθ y hy
    apply hi (pick y) x (hpick y).1 hθ
    apply lt_of_le_of_lt (hx x ⟨hθ,Set.mem_univ _⟩ y)
    rw [mul_comm]
    exact (lt_div_iff₀ hB).mp hy

end
end ZhouPilot
end

section
namespace ZhouCenter
open Matrix PurifMetrology
open scoped ComplexOrder
variable {α ι : Type} [Fintype α] [Fintype ι]

lemma of_cast {V : Matrix ι ι ℝ} (hV : (V.map Complex.ofReal).PosSemidef) :
    V.PosSemidef := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · apply Matrix.IsHermitian.ext
    intro i j
    simpa using hV.isHermitian.apply i j
  intro x
  have h := hV.dotProduct_mulVec_nonneg (fun i => (x i : ℂ))
  have he : star (fun i => (x i : ℂ)) ⬝ᵥ V.map Complex.ofReal *ᵥ (fun i => (x i : ℂ)) =
      (↑(star x ⬝ᵥ (V *ᵥ x)) : ℂ) := by
    simp [Matrix.mulVec, dotProduct]
  rw [he] at h
  exact (Complex.nonneg_iff.mp h).1

lemma pairing (v : α → ℂ) (X : Matrix α α ℂ) :
    star v ⬝ᵥ (X *ᵥ v) = (proj v * X).trace := by
  rw [Matrix.trace_mul_comm, proj, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec,
    dotProduct_comm]

lemma product (v : α → ℂ) {X : Matrix α α ℂ} (hX : X.IsHermitian)
    (Y : Matrix α α ℂ) :
    star (X *ᵥ v) ⬝ᵥ (Y *ᵥ v) = (proj v * X * Y).trace := by
  rw [Matrix.star_mulVec, hX.eq, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    pairing, Matrix.mul_assoc]

theorem gram (v : α → ℂ) (Y : ι → Matrix α α ℂ) (hy : ∀ i, (Y i).IsHermitian) :
    (Matrix.of (fun i j => (proj v * Y i * Y j).trace)).PosSemidef := by
  let B : Matrix α ι ℂ := Matrix.of fun a i => (Y i *ᵥ v) a
  have he : Matrix.of (fun i j => (proj v * Y i * Y j).trace) = Bᴴ * B := by
    ext i j : 1
    exact (product v (hy i) (Y j)).symm
  rw [he]
  exact posSemidef_conjTranspose_mul_self B

/-- Orthogonal projection removes the mean of each observable. The removed
rank-one contribution is added to the positive slack, keeping V fixed. -/
theorem center [DecidableEq α] (v : α → ℂ) (Y : ι → Matrix α α ℂ) (V : Matrix ι ι ℝ)
    (hv : star v ⬝ᵥ v = 1) (hy : ∀ i, (Y i).IsHermitian)
    (hs : (V.map Complex.ofReal - Matrix.of (fun i j => (proj v * Y i * Y j).trace)).PosSemidef) :
    V.PosSemidef ∧ ∃ u : ι → α → ℂ,
      (∀ i, star v ⬝ᵥ u i = 0) ∧
      (V.map Complex.ofReal - Matrix.of (fun i j => star (u i) ⬝ᵥ u j)).PosSemidef ∧
      ∀ i, u i = (Y i - ((proj v * Y i).trace.re : ℂ) • 1) *ᵥ v := by
  let μ := fun i => (proj v * Y i).trace
  let u := fun i => Y i *ᵥ v - μ i • v
  have hu (i) : star v ⬝ᵥ u i = 0 := by
    rw [show u i = _ from rfl, dotProduct_sub, dotProduct_smul, hv, smul_eq_mul,
      mul_one, pairing, show μ i = _ from rfl, sub_self]
  refine ⟨of_cast ?_, u, hu, ?_, ?_⟩
  · simpa only [sub_add_cancel] using hs.add (gram v Y hy)
  · have hp := hs.add (posSemidef_vecMulVec_self_star (star μ))
    rw [star_star] at hp
    convert hp using 1
    ext i j : 1
    have h : star (u i) ⬝ᵥ u j = (proj v * Y i * Y j).trace - star (μ i) * μ j := by
      have hj := hu j
      change star (Y i *ᵥ v - μ i • v) ⬝ᵥ u j = _
      rw [star_sub, star_smul, sub_dotProduct, smul_dotProduct, hj, smul_zero, sub_zero]
      unfold u
      rw [dotProduct_sub, product v (hy i), dotProduct_smul, Matrix.star_dotProduct,
        pairing, smul_eq_mul, mul_comm (μ j)]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.of_apply, vecMulVec_apply,
      Pi.star_apply, h]
    abel
  · intro i
    have hp : (proj v).IsHermitian := (posSemidef_vecMulVec_self_star v).isHermitian
    rw [ZhouLaw.real_pair hp (hy i), Matrix.sub_mulVec, smul_mulVec, Matrix.one_mulVec]

variable {m d r : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin m))}
    {ρ : EuclideanSpace ℝ (Fin m) → Matrix (Fin d) (Fin d) ℂ}
    {lam : Fin d → EuclideanSpace ℝ (Fin m) → ℝ}
    {e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ)}
    {θ : EuclideanSpace ℝ (Fin m)}

theorem lift_mean (hrd : r ≤ d) (hS : SpectralOn S ρ r lam e) (hθ : θ ∈ S)
    (U : Matrix.unitaryGroup (Fin r) ℂ) (X : Matrix (Fin d) (Fin d) ℂ) :
    (proj (purU hrd lam e θ U) * ZhouLift.lift X).trace = (ρ θ * X).trace := by
  rw [Matrix.trace_mul_comm, ZhouLift.contract, Matrix.trace_mul_comm (ρ θ)]
  have hm (a b : Fin d) : (∑ c, proj (purU hrd lam e θ U) (a,c) (b,c)) = ρ θ a b :=
    ZhouTrace.partialTrace hrd hS hθ U a b
  simp only [hm]
  rfl

theorem lift_gram (hrd : r ≤ d) (hS : SpectralOn S ρ r lam e) (hθ : θ ∈ S)
    (U : Matrix.unitaryGroup (Fin r) ℂ) (X : Fin m → Matrix (Fin d) (Fin d) ℂ) :
    Matrix.of (fun i j => (proj (purU hrd lam e θ U) *
      ZhouLift.lift (X i) * ZhouLift.lift (X j)).trace) = Zmat ρ θ X := by
  ext i j : 1
  rw [Matrix.of_apply, Matrix.mul_assoc, ZhouLift.mul, lift_mean hrd hS hθ U,
    ← Matrix.mul_assoc]
  rfl

end ZhouCenter
end

section
/-!
# Bias of the protocol at a nearby purification

The mean error is the sum of the mixed-state linearization remainder and
a pure-state correction. Both bounds hold for all possible center choices,
including data-dependent ones.
-/
namespace ZhouJoint
open Matrix PurifMetrology ZhouAdaptive
open scoped Matrix.Norms.Elementwise

variable {m d r : ℕ}
    {Θ Θd : Set (EuclideanSpace ℝ (Fin m))}
    {ρ : EuclideanSpace ℝ (Fin m) → Matrix (Fin d) (Fin d) ℂ}
    {lam : Fin d → EuclideanSpace ℝ (Fin m) → ℝ}
    {e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ)}

lemma lift_norm (X : Matrix (Fin d) (Fin d) ℂ) : ‖ZhouLift.lift (r := r) X‖ ≤ ‖X‖ := by
  apply (Matrix.norm_le_iff (norm_nonneg _)).mpr
  rintro ⟨i,a⟩ ⟨j,b⟩
  rw [ZhouLift.lift, Matrix.kronecker, Matrix.kronecker_apply, Matrix.one_apply]
  split
  · rw [mul_one]
    exact Matrix.norm_entry_le_entrywise_sup_norm X
  · rw [mul_zero, norm_zero]
    exact norm_nonneg _

private lemma combine {a b c t D C B d e : ℝ}
    (hD : 0 < D) (hC : 0 < C) (hB : 0 < B) (hd : 0 ≤ d) (he : 0 ≤ e)
    (ha : |a - b| ≤ D * d ^ 2) (hb : |b - (c - t)| ≤ C * B * e ^ 2) :
    |t + a - c| ≤ (D + C * B) * (max d e) ^ 2 := by
  rw [show t + a - c = a - b + (b - (c - t)) by ring, add_mul]
  exact (abs_add_le _ _).trans (add_le_add
    (ha.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd (le_max_left d e) _) hD.le))
    (hb.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he (le_max_right d e) _)
      (mul_pos hC hB).le)))

set_option maxHeartbeats 650000 in
theorem bias (hrd : r ≤ d) (hA : AppendixA_Thm2 Θ Θd ρ r lam e) (K : ℕ)
    (B : ℝ) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ closure Θ, ∀ s ∈ closure Θ,
      ∀ U V : Matrix.unitaryGroup (Fin r) ℂ, ∀ X, IsHolevoFeasible ρ t X → ‖X‖ ≤ B →
      ∀ M : Fin K → Matrix (Fin d × Fin r) (Fin d × Fin r) ℂ, IsPOVM M →
      ∀ x : Fin K → Fin m → ℝ, (∀ o i, |x o i| ≤ B) →
      (∀ i, (∑ o, (x o i : ℂ) • M o) *ᵥ purU hrd lam e t U =
        (ZhouLift.lift (X i) - ((ρ t * X i).trace.re : ℂ) • 1) *ᵥ purU hrd lam e t U) →
      ∀ i, |mu (outcomeLaw (proj (purU hrd lam e s V)) M) (fun o j => t j + x o j) i - s i| ≤
        C * (max ‖proj (purU hrd lam e t U) - proj (purU hrd lam e s V)‖ ‖ρ t - ρ s‖)^2 := by
  obtain ⟨C,hC,hlin⟩ := ZhouBias.quadratic hA
  obtain ⟨D,hD,hres⟩ := ZhouResidual.quadratic (Fin d × Fin r) K B hB.le
  refine ⟨D + C * B,by positivity,?_⟩
  intro t ht s hs U V X hX hXB M hM x hx ha i
  let v := purU hrd lam e t U
  let w := purU hrd lam e s V
  let Y := ZhouLift.lift (r := r) (X i)
  have hS := hA.regular.spectral
  have hv := ZhouTrace.norm hrd hS (hA.closure_subset ht) U
  have hw := ZhouTrace.norm hrd hS (hA.closure_subset hs) V
  have hxi := (norm_le_pi_norm X i).trans hXB
  have hY : ‖Y‖ ≤ B := (lift_norm _).trans hxi
  have heq : (∑ o, (x o i : ℂ) • M o) *ᵥ v =
      (Y - ((proj v * Y).trace.re : ℂ) • 1) *ᵥ v := by
    unfold Y v
    rw [ZhouCenter.lift_mean hrd hS (hA.closure_subset ht) U]
    exact ha i
  have hr := hres (x := fun o => x o i) hv hw (ZhouLift.herm (hX.1 i)) hM heq hY
    (fun o => hx o i)
  have htrace : (Y * (proj w - proj v)).trace = (X i * (ρ s - ρ t)).trace := by
    unfold Y v w
    rw [trace_mul_comm, Matrix.sub_mul, trace_sub,
      ZhouCenter.lift_mean hrd hS (hA.closure_subset hs) V,
      ZhouCenter.lift_mean hrd hS (hA.closure_subset ht) U,
      trace_mul_comm (X i), Matrix.sub_mul, trace_sub]
  rw [htrace, norm_sub_rev] at hr
  have hm := (hlin t ht s hs (X i) i (hX.2 i)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxi hC.le) (sq_nonneg _))
  rw [norm_sub_rev (ρ s)] at hm
  have hmean : mu (outcomeLaw (proj w) M) (fun o j => t j + x o j) i =
      t i + ∑ o, outcomeLaw (proj w) M o * x o i := by
    unfold w
    simp only [mu, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, born_total hM hw, one_mul]
  rw [hmean]
  exact combine hD hC hB (norm_nonneg _) (norm_nonneg _) hr hm

end ZhouJoint
end

section
/-!
# A finite POVM realizing a prescribed covariance above a pure-state Gram matrix
The vectors in the construction need not be linearly independent.
-/

namespace ZhouDesign
open Matrix PurifMetrology
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]

/-- Invert only the nonzero eigenvalues. -/
private theorem pinv {R : Matrix ι ι ℂ} (hR : R.IsHermitian) :
    ∃ D : Matrix ι ι ℂ, R * D * R = R ∧ (R * D).IsHermitian := by
  let f : ℝ → ℝ := fun t => t⁻¹
  have hc (g : ℝ → ℝ) : ContinuousOn g (spectrum ℝ R) := R.finite_real_spectrum.continuousOn g
  have he : cfc (id : ℝ → ℝ) R = R := cfc_id ℝ R hR.isSelfAdjoint
  have hp : R * cfc f R = cfc (fun t : ℝ => id t * f t) R := by
    rw [cfc_mul _ _ _ (hc _) (hc _), he]
  refine ⟨cfc f R, ?_, ?_⟩
  · rw [hp]
    calc
      _ = cfc (fun t : ℝ => id t * f t * id t) R := by
        rw [cfc_mul (fun t => id t * f t) id R (hc _) (hc _), he]
      _ = cfc (id : ℝ → ℝ) R := by
        apply cfc_congr
        intro t _
        simp [f]
      _ = _ := he
  · rw [hp]
    exact IsSelfAdjoint.cfc.isHermitian

private theorem projectComplement {P : Matrix ι ι ℂ}
    (h : P.IsHermitian) (he : P * P = P) : (1 - P).PosSemidef := by
  have ht := posSemidef_conjTranspose_mul_self (1 - P)
  rw [conjTranspose_sub, conjTranspose_one, h.eq, Matrix.sub_mul, Matrix.one_mul,
    Matrix.mul_sub, Matrix.mul_one, he, sub_self, sub_zero] at ht
  exact ht

private theorem flipContraction {B : Matrix α ι ℂ}
    (h : (1 - Bᴴ * B).PosSemidef) : (1 - B * Bᴴ).PosSemidef := by
  have ht := (posSemidef_conjTranspose_mul_self (1 - B * Bᴴ)).add
    (h.mul_mul_conjTranspose_same B)
  rw [conjTranspose_sub, conjTranspose_one, (isHermitian_mul_conjTranspose_self B).eq,
    Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
    Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul] at ht
  simp only [Matrix.mul_assoc, sub_add_cancel] at ht
  exact ht

/-- A contraction realizing U = B R. The range of B is contained in the
range of U, so orthogonality to v is preserved even when R is singular. -/
theorem factor {v : α → ℂ} {U : Matrix α ι ℂ} {R : Matrix ι ι ℂ}
    (hu : star v ᵥ* U = 0) (hR : R.IsHermitian) (hs : (Rᴴ * R - Uᴴ * U).PosSemidef) :
    ∃ B : Matrix α ι ℂ, B * R = U ∧ star v ᵥ* B = 0 ∧ (1 - B * Bᴴ).PosSemidef := by
  obtain ⟨D, he, hh⟩ := pinv hR
  have hp : R * D * (R * D) = R * D := by rw [← Matrix.mul_assoc, he]
  have h0 : R * (1 - D * R) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, he, sub_self]
  have hcong (A : Matrix ι ι ℂ) :
      ((R * A)ᴴ * (R * A) - (U * A)ᴴ * (U * A)).PosSemidef := by
    simpa only [conjTranspose_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc] using
      hs.conjTranspose_mul_mul_same A
  refine ⟨U * D, ?_, ?_, ?_⟩
  · have hc := hcong (1 - D * R)
    rw [h0, conjTranspose_zero, Matrix.zero_mul] at hc
    have hz := Matrix.conjTranspose_mul_self_eq_zero.mp
      (le_antisymm (sub_nonneg.mp hc.nonneg)
        (posSemidef_conjTranspose_mul_self _).nonneg)
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc] at hz
    exact (sub_eq_zero.mp hz).symm
  · rw [← vecMul_vecMul, hu, zero_vecMul]
  · have hc := hcong D
    rw [hh.eq, hp] at hc
    apply flipContraction
    simpa only [sub_add_sub_cancel] using (projectComplement hh hp).add hc

omit [DecidableEq ι] in
/-- The component of the measurement outside the paired outcomes. -/
private theorem residual {v : α → ℂ} {B : Matrix α ι ℂ} {c : ℝ}
    (hv : star v ⬝ᵥ v = 1) (hb : star v ᵥ* B = 0)
    (hc : c ≤ 1) (h : (1 - B * Bᴴ).PosSemidef) :
    (1 - ((c : ℂ) • proj v + B * Bᴴ)).PosSemidef := by
  have hp : (proj v).IsHermitian := (posSemidef_vecMulVec_self_star v).isHermitian
  have h2 : proj v * proj v = proj v := by
    rw [proj, vecMulVec_mul_vecMulVec, hv, one_smul]
  have h3 : (1 - proj v) * B = B := by
    rw [Matrix.sub_mul, Matrix.one_mul, proj, vecMulVec_mul, hb]
    ext i j : 1
    simp [vecMulVec_apply]
  have h4 : Bᴴ * (1 - proj v) = Bᴴ := by
    simpa only [conjTranspose_mul, conjTranspose_sub, conjTranspose_one, hp.eq] using
      congrArg Matrix.conjTranspose h3
  have h5 := h.mul_mul_conjTranspose_same (1 - proj v)
  rw [conjTranspose_sub, conjTranspose_one, hp.eq, Matrix.mul_sub (1 - proj v) 1 (B * Bᴴ), Matrix.mul_one,
    ← Matrix.mul_assoc, h3, Matrix.sub_mul, Matrix.mul_assoc B Bᴴ _, h4,
    Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, h2, sub_self, sub_zero] at h5
  have h6 : (0 : ℂ) ≤ 1 - (c : ℂ) := Complex.nonneg_iff.mpr ⟨by simp [hc], by simp⟩
  have h7 : (proj v).PosSemidef := posSemidef_vecMulVec_self_star _
  have h8 := h5.add (h7.smul h6)
  rw [sub_smul, one_smul] at h8
  convert h8 using 1
  abel

private def effect (v b : α → ℂ) (t : ℝ) : Matrix α α ℂ :=
  (2⁻¹ : ℂ) • proj ((t : ℂ) • v + b)

section
omit [DecidableEq α]
private theorem effect_pos (v b : α → ℂ) (t : ℝ) : (effect v b t).PosSemidef := by
  exact (posSemidef_vecMulVec_self_star _).smul (by norm_num [Complex.nonneg_iff])

omit [Fintype α] in
private theorem effect_sum (v b : α → ℂ) (t : ℝ) :
    effect v b t + effect v b (-t) = (t : ℂ) ^ 2 • proj v + proj b := by
  ext i j : 1
  simp [effect, proj, vecMulVec_apply]
  ring

private theorem effect_action {v b : α → ℂ} (t : ℝ)
    (hv : star v ⬝ᵥ v = 1) (hb : star v ⬝ᵥ b = 0) :
    effect v b t *ᵥ v = ((t : ℂ) / 2) • ((t : ℂ) • v + b) := by
  have hb' : star b ⬝ᵥ v = 0 := by
    rw [star_dotProduct, hb, star_zero]
  rw [effect, smul_mulVec, proj, vecMulVec_mulVec, op_smul_eq_smul, star_add,
    star_smul, add_dotProduct, smul_dotProduct, hv, hb', smul_smul]
  simp [div_eq_mul_inv, mul_comm]

private theorem effect_prob {v b : α → ℂ} (t : ℝ)
    (hv : star v ⬝ᵥ v = 1) (hb : star v ⬝ᵥ b = 0) :
    (proj v * effect v b t).trace.re = t ^ 2 / 2 := by
  rw [trace_mul_comm, proj, mul_vecMulVec, trace_vecMulVec, effect_action t hv hb,
      dotProduct_comm, dotProduct_smul, dotProduct_add, dotProduct_smul, hv, hb]
  simp [div_eq_mul_inv, Complex.mul_re, Complex.mul_im]
  ring

private theorem pair_diff {v b : α → ℂ} {t : ℝ} (ht : t ≠ 0)
    (hv : star v ⬝ᵥ v = 1) (hb : star v ⬝ᵥ b = 0) (x : ℝ) :
    ((↑(x / t) : ℂ) • effect v b t + (↑(-(x / t)) : ℂ) • effect v b (-t)) *ᵥ v =
      (x : ℂ) • b := by
  rw [add_mulVec, smul_mulVec, smul_mulVec, effect_action t hv hb, effect_action (-t) hv hb]
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_div, Complex.ofReal_neg]
  field_simp
  ring

end
private def Mpair (v : α → ℂ) (B : Matrix α ι ℂ) (t : ℝ) :
    Option (ι × Bool) → Matrix α α ℂ
  | none => 1 - ((↑((Fintype.card ι : ℝ) * t ^ 2) : ℂ) • proj v + B * Bᴴ)
  | some (k, true) => effect v (B.col k) t
  | some (k, false) => effect v (B.col k) (-t)

private def score (R : Matrix ι ι ℝ) (t : ℝ) : Option (ι × Bool) → ι → ℝ
  | none => 0
  | some (k, true) => fun i => R k i / t
  | some (k, false) => fun i => -(R k i / t)

omit [DecidableEq ι] in
private theorem paired_isPOVM {v : α → ℂ} {B : Matrix α ι ℂ} {t : ℝ}
    (hv : star v ⬝ᵥ v = 1) (hb : star v ᵥ* B = 0)
    (hc : (Fintype.card ι : ℝ) * t ^ 2 ≤ 1) (h : (1 - B * Bᴴ).PosSemidef) :
    IsPOVM (Mpair v B t) := by
  constructor
  · rintro (_|⟨k, s⟩)
    · exact residual hv hb hc h
    · cases s <;> exact effect_pos _ _ _
  · have hp : ∑ k, proj (B.col k) = B * Bᴴ := by
      ext i j : 1
      simp [Matrix.sum_apply, Matrix.mul_apply, proj, vecMulVec_apply]
    rw [Fintype.sum_option, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, Mpair, effect_sum, Finset.sum_add_distrib, hp,
      Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_pow, sub_add_cancel]

section
omit [DecidableEq ι]
private theorem paired_first {v : α → ℂ} {B : Matrix α ι ℂ} {t : ℝ}
    (ht : t ≠ 0) (hv : star v ⬝ᵥ v = 1) (hb : star v ᵥ* B = 0)
    (R : Matrix ι ι ℝ) (i : ι) :
    (∑ o, (score R t o i : ℂ) • Mpair v B t o) *ᵥ v = (B * R.map Complex.ofReal).col i := by
  have ho (k : ι) : star v ⬝ᵥ B.col k = 0 := congrFun hb k
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Mpair, score, Pi.zero_apply, Complex.ofReal_zero, zero_smul,
    zero_add, Matrix.sum_mulVec, pair_diff ht hv (ho _)]
  funext a
  simp [Finset.sum_apply, Matrix.mul_apply, mul_comm]

private theorem paired_second {v : α → ℂ} {B : Matrix α ι ℂ} {t : ℝ}
    (ht : t ≠ 0) (hv : star v ⬝ᵥ v = 1) (hb : star v ᵥ* B = 0)
    (R : Matrix ι ι ℝ) (i j : ι) :
    ∑ o, (proj v * Mpair v B t o).trace.re * (score R t o i * score R t o j) =
      (Rᵀ * R) i j := by
  have ho (k : ι) : star v ⬝ᵥ B.col k = 0 := congrFun hb k
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Mpair, score, Pi.zero_apply, mul_zero, zero_add,
    effect_prob _ hv (ho _), Matrix.mul_apply, transpose_apply]
  refine Finset.sum_congr rfl fun _ _ => ?_
  field_simp
  ring

end

omit [DecidableEq ι] in
private theorem score_bound (R : Matrix ι ι ℝ) (o : Option (ι × Bool)) (i : ι) :
    (score R ((Fintype.card ι + 1 : ℝ)⁻¹) o i)^2 ≤
      (Fintype.card ι + 1 : ℝ)^2 * (Rᵀ * R) i i := by
  have he : (Rᵀ * R) i i = ∑ k, (R k i)^2 := by simp [Matrix.mul_apply, sq]
  rw [he]
  rcases o with _|⟨k, s⟩
  · rw [score, Pi.zero_apply, zero_pow (by decide : 2 ≠ 0)]
    positivity
  · have h : (R k i)^2 ≤ ∑ j, (R j i)^2 :=
      Finset.single_le_sum (f := fun j => (R j i)^2) (fun j _ => sq_nonneg _) (Finset.mem_univ k)
    cases s <;> simp only [score, div_inv_eq_mul, neg_sq, mul_pow] <;>
      rw [mul_comm ((R k i)^2)] <;> exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

/-- The signed outcomes record each row of a real square root of V. Their
pairwise differences implement the prescribed tangent vectors, and their
pairwise sums give the requested covariance. The extra outcome has score zero. -/
theorem design (v : α → ℂ) (u : ι → α → ℂ) (V : Matrix ι ι ℝ)
    (hv : star v ⬝ᵥ v = 1) (hu : ∀ i, star v ⬝ᵥ u i = 0) (hV : V.PosSemidef)
    (hs : (V.map Complex.ofReal - Matrix.of (fun i j => star (u i) ⬝ᵥ u j)).PosSemidef) :
    ∃ (M : Fin (2 * Fintype.card ι + 1) → Matrix α α ℂ)
      (x : Fin (2 * Fintype.card ι + 1) → ι → ℝ), IsPOVM M ∧
      (∀ i, (∑ o, (x o i : ℂ) • M o) *ᵥ v = u i) ∧
      (∀ i j, ∑ o, (proj v * M o).trace.re * (x o i * x o j) = V i j) ∧
      (∀ o i, (x o i)^2 ≤ (Fintype.card ι + 1 : ℝ)^2 * V i i) := by
  let R := CFC.sqrt V
  let U : Matrix α ι ℂ := Matrix.of fun a i => u i a
  have hr : R.IsHermitian := (CFC.sqrt_nonneg V).posSemidef.isHermitian
  have hR : Rᵀ * R = V := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hr.eq]
    exact CFC.sqrt_mul_sqrt_self V hV.nonneg
  have hrc : (R.map Complex.ofReal).IsHermitian := by
    change (R.map Complex.ofReal)ᴴ = _
    rw [← Matrix.conjTranspose_map Complex.ofReal (by intro x; simp), hr.eq]
  have hs' : ((R.map Complex.ofReal)ᴴ * R.map Complex.ofReal - Uᴴ * U).PosSemidef := by
    have he : (R.map Complex.ofReal)ᴴ * R.map Complex.ofReal = V.map Complex.ofReal := by
      rw [← hR]
      ext i j : 1
      simp [Matrix.mul_apply]
    rw [he]
    exact hs
  have hu' : star v ᵥ* U = 0 := funext hu
  obtain ⟨B,he,hb,hb'⟩ := factor hu' hrc hs'
  let t := (Fintype.card ι + 1 : ℝ)⁻¹
  have ht : t ≠ 0 := by unfold t; positivity
  have hc : (Fintype.card ι : ℝ) * t ^ 2 ≤ 1 := by
    unfold t
    rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]
  let e : Fin (2 * Fintype.card ι + 1) ≃ Option (ι × Bool) :=
    Fintype.equivOfCardEq (by simp [Nat.mul_comm])
  have hm := paired_isPOVM hv hb hc hb'
  refine ⟨fun o => Mpair v B t (e o), fun o => score R t (e o),
    ⟨fun o => hm.1 _, (e.sum_comp _).trans hm.2⟩, ?_, ?_, ?_⟩
  · intro i
    rw [e.sum_comp (fun o => (score R t o i : ℂ) • Mpair v B t o),
      paired_first ht hv hb, he]
    rfl
  · intro i j
    rw [e.sum_comp (fun o => (proj v * Mpair v B t o).trace.re *
      (score R t o i * score R t o j)), paired_second ht hv hb, hR]
  · intro o i
    rw [← hR]
    exact score_bound R (e o) i

end
end ZhouDesign
end

section
/-! The second-stage measurement at a chosen parameter and purification. -/
namespace ZhouCenter
open Matrix PurifMetrology ZhouAdaptive
open scoped ComplexOrder

variable {α O : Type} [Fintype α] [Fintype O] {m : ℕ}

lemma score_mean (v : α → ℂ) (M : O → Matrix α α ℂ) (x : O → Fin m → ℝ) (i : Fin m) :
    mu (outcomeLaw (proj v) M) x i = (proj v * (∑ o, (x o i : ℂ) • M o)).trace.re := by
  simp only [mu, outcomeLaw, Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
    Complex.re_sum, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma score_herm [DecidableEq α] {M : O → Matrix α α ℂ} (hM : IsPOVM M)
    (x : O → Fin m → ℝ) (i : Fin m) : (∑ o, (x o i : ℂ) • M o).IsHermitian := by
  simp [Matrix.IsHermitian, Matrix.conjTranspose_sum, fun o => (hM.1 o).isHermitian.eq]

lemma shift_mean {p : O → ℝ} (hp : ∑ o, p o = 1) (t : Fin m → ℝ) (x : O → Fin m → ℝ)
    (i : Fin m) : mu p (fun o j => t j + x o j) i = t i + mu p x i := by
  simp only [mu, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hp, one_mul]

lemma shift_cov {p : O → ℝ} (hp : ∑ o, p o = 1) (t : Fin m → ℝ) (x : O → Fin m → ℝ)
    (i j : Fin m) : cov p (fun o k => t k + x o k) i j = cov p x i j := by
  rw [cov, shift_mean hp t x i, shift_mean hp t x j, cov]
  have he : (∑ o, p o * ((t i + x o i) * (t j + x o j))) =
      (∑ o, p o * (t i * t j)) + (∑ o, p o * x o i * t j) +
      (∑ o, p o * x o j * t i) + ∑ o, p o * (x o i * x o j) := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun o _ => by ring
  rw [he, ← Finset.sum_mul, hp, ← Finset.sum_mul, ← Finset.sum_mul]
  unfold mu
  ring

variable {d r : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin m))}
    {ρ : EuclideanSpace ℝ (Fin m) → Matrix (Fin d) (Fin d) ℂ}
    {lam : Fin d → EuclideanSpace ℝ (Fin m) → ℝ}
    {e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ)}
    {θ : EuclideanSpace ℝ (Fin m)}

/-- A finite design on a purification of the chosen center. The score
observable agrees on the purification with a centered system observable.
Its shifted estimate has exactly the prescribed mean and covariance. -/
theorem design (hrd : r ≤ d) (hS : SpectralOn S ρ r lam e) (hθ : θ ∈ S)
    (U : Matrix.unitaryGroup (Fin r) ℂ) (X : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (hX : ∀ i, (X i).IsHermitian) (V : Matrix (Fin m) (Fin m) ℝ)
    (hs : (V.map Complex.ofReal - Zmat ρ θ X).PosSemidef) :
    ∃ (M : Fin (2 * m + 1) → Matrix (Fin d × Fin r) (Fin d × Fin r) ℂ)
      (x : Fin (2 * m + 1) → Fin m → ℝ), IsPOVM M ∧
      (∀ i, (∑ o, (x o i : ℂ) • M o).IsHermitian) ∧
      (∀ i, (∑ o, (x o i : ℂ) • M o) *ᵥ purU hrd lam e θ U =
        (ZhouLift.lift (X i) - ((ρ θ * X i).trace.re : ℂ) • 1) *ᵥ purU hrd lam e θ U) ∧
      (∀ i, mu (outcomeLaw (proj (purU hrd lam e θ U)) M) x i = 0) ∧
      (∀ i, mu (outcomeLaw (proj (purU hrd lam e θ U)) M) (fun o j => θ j + x o j) i = θ i) ∧
      (∀ i j, cov (outcomeLaw (proj (purU hrd lam e θ U)) M) (fun o k => θ k + x o k) i j =
        V i j) ∧
      (∀ o i, (x o i)^2 ≤ (m + 1 : ℝ)^2 * V i i) := by
  let v := purU hrd lam e θ U
  let Y := fun i => ZhouLift.lift (r := r) (X i)
  have hv := ZhouTrace.norm hrd hS hθ U
  rw [← lift_gram hrd hS hθ U X] at hs
  obtain ⟨hV, u, hu, hslack, heq⟩ := center v Y V hv (fun i => ZhouLift.herm (hX i)) hs
  have hd := ZhouDesign.design v u V hv hu hV hslack
  rw [Fintype.card_fin] at hd
  obtain ⟨M,x,hM,hact,hsecond,hb⟩ := hd
  have ht := ZhouAdaptive.born_total hM hv
  have hz (i) : mu (outcomeLaw (proj v) M) x i = 0 := by
    rw [score_mean, ← pairing, hact, hu, Complex.zero_re]
  refine ⟨M,x,hM,score_herm hM x,?_,hz,?_,?_,hb⟩
  · intro i
    exact (hact i).trans ((heq i).trans (by
      unfold v Y
      rw [lift_mean hrd hS hθ U]))
  · intro i
    rw [shift_mean ht θ.ofLp x i, hz, add_zero]
  · intro i j
    rw [shift_cov ht θ.ofLp x i j, cov, hz, zero_mul, sub_zero]
    exact hsecond i j

end ZhouCenter
end

section
namespace ZhouUniform
open Matrix PurifMetrology ZhouAdaptive Metric
open scoped Matrix.Norms.Elementwise ComplexOrder

variable {m d r : ℕ} {Θ Θd : Set (EuclideanSpace ℝ (Fin m))}
    {ρ : EuclideanSpace ℝ (Fin m) → Matrix (Fin d) (Fin d) ℂ}
    {lam : Fin d → EuclideanSpace ℝ (Fin m) → ℝ}
    {e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ)}

/-- Compactness controls all covariance entries even when the observables
are chosen discontinuously at the first-stage estimate. -/
theorem bound (hA : AppendixA_Thm2 Θ Θd ρ r lam e)
    (T : Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℝ)
    (hT : Continuous T) (B : ℝ) :
    ∃ D : ℝ, ∀ θ ∈ closure Θ, ∀ X : Fin m → Matrix (Fin d) (Fin d) ℂ,
      ‖X‖ ≤ B → ‖T (Zmat ρ θ X)‖ ≤ D := by
  let Y := Fin m → Matrix (Fin d) (Fin d) ℂ
  let K := closure Θ ×ˢ closedBall (0 : Y) B
  have hk : IsCompact K := hA.isBounded.isCompact_closure.prod (isCompact_closedBall _ _)
  let f (z : EuclideanSpace ℝ (Fin m) × Y) := T (Zmat ρ z.1 z.2)
  have hf : ContinuousOn f K := by
    rw [continuousOn_iff_continuous_domRestrict]
    have cp : Continuous (fun z : K => ρ z.val.1) :=
      (ZhouFeas.rho hA.isOpen_ext hA.regular.spectral).comp_continuous
        continuous_subtype_val.fst (fun z => hA.closure_subset z.property.1)
    have cx (i : Fin m) : Continuous (fun z : K => z.val.2 i) :=
      (continuous_apply i).comp continuous_subtype_val.snd
    have cz : Continuous (fun z : K => Zmat ρ z.val.1 z.val.2) := by
      apply continuous_matrix
      intro i j
      exact ((cp.matrix_mul (cx i)).matrix_mul (cx j)).matrix_trace
    exact hT.comp cz
  obtain ⟨D,hD⟩ := hk.exists_bound_of_continuousOn hf
  refine ⟨D, fun θ hθ X hX => hD (θ,X) ⟨hθ,?_⟩⟩
  change X ∈ closedBall (0 : Y) B
  rwa [Metric.mem_closedBall, dist_zero_right]

/-- The finite outcome alphabet and score bound are uniform in the
parameter, environmental unitary, and bounded feasible tuple. -/
theorem design (hrd : r ≤ d) (hA : AppendixA_Thm2 Θ Θd ρ r lam e)
    (T : Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℝ)
    (hT : Continuous T)
    (hs : ∀ Z, Z.PosSemidef → ((T Z).map Complex.ofReal - Z).PosSemidef)
    (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ B ≤ C ∧ ∀ θ ∈ closure Θ, ∀ U : Matrix.unitaryGroup (Fin r) ℂ,
      ∀ X, IsHolevoFeasible ρ θ X → ‖X‖ ≤ B →
      ∃ (M : Fin (2 * m + 1) → Matrix (Fin d × Fin r) (Fin d × Fin r) ℂ)
        (x : Fin (2 * m + 1) → Fin m → ℝ), IsPOVM M ∧
        (∀ o i, |x o i| ≤ C) ∧ (∀ o i, |θ i + x o i| ≤ C) ∧
        (∀ i, (∑ o, (x o i : ℂ) • M o) *ᵥ purU hrd lam e θ U =
          (ZhouLift.lift (X i) - ((ρ θ * X i).trace.re : ℂ) • 1) *ᵥ purU hrd lam e θ U) ∧
        Matrix.of (cov (outcomeLaw (proj (purU hrd lam e θ U)) M)
          (fun o i => θ i + x o i)) = T (Zmat ρ θ X) := by
  obtain ⟨D,hD⟩ := bound hA T hT B
  obtain ⟨R,hR⟩ := hA.isBounded.isCompact_closure.exists_bound_of_continuousOn
    (continuousOn_id (s := closure Θ))
  let A := (m + 1 : ℝ)^2 * |D| + 1
  have hA' : 0 < A := by unfold A; positivity
  refine ⟨|B| + |R| + A, by positivity,
    le_trans (le_abs_self _) (by linarith [abs_nonneg R]), ?_⟩
  intro θ hθ U X hx hX
  have ht := hA.closure_subset hθ
  have hg : (Zmat ρ θ X).PosSemidef := by
    rw [← ZhouCenter.lift_gram hrd hA.regular.spectral ht U X]
    exact ZhouCenter.gram _ _ (fun i => ZhouLift.herm (hx.1 i))
  obtain ⟨M,x,hM,_,ha,_,_,hc,hb⟩ :=
    ZhouCenter.design hrd hA.regular.spectral ht U X hx.1 _ (hs _ hg)
  have hx' (o i) : |x o i| ≤ A := by
    have hd : T (Zmat ρ θ X) i i ≤ |D| := by
      refine (le_abs_self _).trans ?_
      rw [← Real.norm_eq_abs]
      exact (Matrix.norm_entry_le_entrywise_sup_norm _).trans
        ((hD θ hθ X hX).trans (le_abs_self D))
    have hh := (hb o i).trans (mul_le_mul_of_nonneg_left hd (sq_nonneg _))
    unfold A
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (x o i - 1), sq_nonneg (x o i + 1)]
  refine ⟨M,x,hM,?_,?_,ha,Matrix.ext hc⟩
  · exact fun o i => (hx' o i).trans (le_add_of_nonneg_left (by positivity))
  · intro o i
    have hθ' : |θ i| ≤ |R| := by
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le θ i).trans ((hR θ hθ).trans (le_abs_self R))
    exact (abs_add_le _ _).trans
      (add_le_add (hθ'.trans (le_add_of_nonneg_left (abs_nonneg B))) (hx' o i))

end ZhouUniform
end

section
namespace ZhouComplete
open Matrix PurifMetrology MixedCloning.Optimal ZhouAdaptive Filter Topology
open scoped Matrix.Norms.Elementwise ComplexOrder

variable {m d r : ℕ} {Θ Θd : Set (EuclideanSpace ℝ (Fin m))}
    {ρ : EuclideanSpace ℝ (Fin m) → Matrix (Fin d) (Fin d) ℂ}
    {lam : Fin d → EuclideanSpace ℝ (Fin m) → ℝ}
    {e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ)}

set_option maxHeartbeats 1000000 in
/-- Realize all the specified linear statistics of the scaled MSE at once.
Selections of minimizers and of local POVMs need only be bounded. -/
theorem realize {ι : Type} (hrd : r ≤ d) (hA : AppendixA_Thm2 Θ Θd ρ r lam e)
    (T : Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℝ)
    (hT : Continuous T)
    (hs : ∀ Z, Z.PosSemidef → ((T Z).map Complex.ofReal - Z).PosSemidef)
    (F : ι → Matrix (Fin m) (Fin m) ℝ →ₗ[ℝ] ℝ)
    (L : ι → EuclideanSpace ℝ (Fin m) → ℝ)
    (hL : ∀ a, ContinuousOn (L a) (closure Θ))
    (hopt : ∃ B : ℝ, 0 < B ∧ ∀ t ∈ closure Θ, ∃ X, IsHolevoFeasible ρ t X ∧ ‖X‖ ≤ B ∧
      ∀ a, F a (T (Zmat ρ t X)) = L a t) :
    ∃ P : TwoStageProtocol m d r,
      ∀ R : (n : ℕ) → QAlgorithms.Superop (Word (Fin d) n) (Word (Fin d × Fin r) n),
        (∀ n, IsRPC d r n (R n)) →
        AsymptoticallyUnbiased Θ (fun n t => P.mean n (R n) (ρ t)) ∧
        ∀ t ∈ Θ, ∀ a, Tendsto (fun n : ℕ => F a ((n : ℝ) • P.mse n (R n) (ρ t) t))
          atTop (𝓝 (L a t)) := by
  by_cases hne : Θ.Nonempty
  swap
  · exact ⟨ZhouEnd.trivialProtocol m d r, fun _ _ =>
      ⟨fun t ht => (hne ⟨t,ht⟩).elim,fun t ht => (hne ⟨t,ht⟩).elim⟩⟩
  obtain ⟨k,M,A,pick,hM,hA0,hpick,herr,hclose⟩ := ZhouPilot.exists_pilot hrd hA hne
  obtain ⟨B,_,hopt⟩ := hopt
  obtain ⟨C,hC,hBC,hdes⟩ := ZhouUniform.design hrd hA T hT hs B
  choose X hx hXB hval using fun y => hopt _ (hpick y)
  choose G x hG hxC hgC hact hcov using fun y =>
    hdes _ (hpick y) (pick y).2 (X y) (hx y) (hXB y)
  let g (y : Fin k → ℝ) (o : Fin (2*m+1)) (i : Fin m) := (pick y).1 i + x y o i
  have hsub : Θ ⊆ Θd := subset_closure.trans hA.closure_subset
  have hS := hA.regular.spectral
  refine ZhouEnd.endgame hrd hS hsub F L M hM G hG g ?_ ?_ ?_
  · obtain ⟨D,hD,he⟩ := ZhouJoint.bias hrd hA (2*m+1) C hC
    refine ⟨D * A^2, by positivity, ?_⟩
    intro t ht U y i
    have hh := he _ (hpick y) t (subset_closure ht) (pick y).2 U (X y) (hx y)
      ((hXB y).trans hBC) (G y) (hG y) (x y) (hxC y) (hact y) i
    have hu := herr (t,U) (subset_closure ht) y
    rw [mul_assoc, ← mul_pow]
    exact hh.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ ((norm_nonneg _).trans (le_max_left _ _)) hu 2) hD.le)
  · intro a
    obtain ⟨D,hD,hd,_⟩ := ZhouCov.control (α := Fin d × Fin r) (2*m+1) C (F a)
    exact ⟨D,hD,fun _ ht U y => hd _ (ZhouTrace.norm hrd hS (hsub ht) U)
      (G y) (hG y) (g y) (hgC y)⟩
  · intro t ht a ε hε
    have hh := half_pos hε
    obtain ⟨_,_,_,hcont⟩ := ZhouCov.control (α := Fin d × Fin r) (2*m+1) C (F a)
    obtain ⟨δ,hδ,hδ'⟩ := hcont _ hh
    obtain ⟨η,hη,hη'⟩ := Metric.continuousWithinAt_iff.mp
      (hL a t (subset_closure ht)) _ hh
    obtain ⟨γ,hγ,hγ'⟩ := hclose η hη
    refine ⟨min γ (δ/A), lt_min hγ (div_pos hδ hA0), ?_⟩
    intro U y hy
    have hy' := lt_min_iff.mp hy
    have hu := herr (t,U) (subset_closure ht) y
    have hd : ‖proj (purU hrd lam e t U) - proj (purU hrd lam e (pick y).1 (pick y).2)‖ < δ := by
      rw [norm_sub_rev]
      exact ((le_max_left _ _).trans hu).trans_lt (by
        rw [mul_comm]; exact (lt_div_iff₀ hA0).mp hy'.2)
    have hc := hδ' _ _ (ZhouTrace.norm hrd hS (hsub ht) U)
      (ZhouTrace.norm hrd hS (hA.closure_subset (hpick y)) (pick y).2)
      hd (G y) (hG y) (g y) (hgC y)
    have hcc : Matrix.of (cov (outcomeLaw (proj (purU hrd lam e (pick y).1 (pick y).2))
        (G y)) (g y)) = T (Zmat ρ (pick y).1 (X y)) := hcov y
    rw [hcc,hval y a] at hc
    have hθ := hγ' (t,U) (subset_closure ht) y hy'.1
    have ht' := hη' (hpick y) (by rwa [dist_eq_norm])
    rw [Real.dist_eq] at ht'
    exact lt_of_le_of_lt (abs_sub_le _ (L a (pick y).1) _) ((add_lt_add hc ht').trans_eq
      (add_halves ε))

end ZhouComplete
end

open Matrix PurifMetrology MixedCloning.Optimal Filter Topology
open scoped ComplexOrder

namespace ZhouComplete

noncomputable def weighted {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin m) (Fin m) ℝ →ₗ[ℝ] ℝ where
  toFun A := (W * A).trace
  map_add' _ _ := by rw [Matrix.mul_add, trace_add]
  map_smul' _ _ := by rw [Matrix.mul_smul, trace_smul]; rfl

def entry {m : ℕ} (ij : Fin m × Fin m) : Matrix (Fin m) (Fin m) ℝ →ₗ[ℝ] ℝ where
  toFun A := A ij.1 ij.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end ZhouComplete

set_option maxHeartbeats 800000 in
theorem solution {m d r : ℕ} (hrd : r ≤ d)
    (Θ Θd : Set (EuclideanSpace ℝ (Fin m)))
    (ρ : EuclideanSpace ℝ (Fin m) → Matrix (Fin d) (Fin d) ℂ)
    (lam : Fin d → EuclideanSpace ℝ (Fin m) → ℝ)
    (e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ))
    (hA : AppendixA_Thm2 Θ Θd ρ r lam e) :
    (∀ W : Matrix (Fin m) (Fin m) ℝ, W.PosDef →
      ∃ P : TwoStageProtocol m d r,
        ∀ R : (n : ℕ) → QAlgorithms.Superop (Word (Fin d) n) (Word (Fin d × Fin r) n),
          (∀ n, IsRPC d r n (R n)) →
            AsymptoticallyUnbiased Θ (fun n θ => P.mean n (R n) (ρ θ)) ∧
            ∀ θ ∈ Θ, Tendsto (fun n : ℕ => (n : ℝ) * (W * P.mse n (R n) (ρ θ) θ).trace)
              atTop (𝓝 (hcrb ρ θ W))) ∧
    (∃ P : TwoStageProtocol m d r,
      ∀ R : (n : ℕ) → QAlgorithms.Superop (Word (Fin d) n) (Word (Fin d × Fin r) n),
        (∀ n, IsRPC d r n (R n)) →
          AsymptoticallyUnbiased Θ (fun n θ => P.mean n (R n) (ρ θ)) ∧
          ∀ θ ∈ Θ, Tendsto (fun n : ℕ => (n : ℝ) • P.mse n (R n) (ρ θ) θ)
            atTop (𝓝 ((2 : ℝ) • (qfim ρ θ)⁻¹))) := by
  constructor
  · intro W hW
    have hL := (ZhouF1.cont Θd ρ lam e (ZhouMinimizer.extA hA) W hW).2.mono hA.closure_subset
    have h := ZhouComplete.realize hrd hA (fun Z => ZhouSlack.target Z W)
      (ZhouSlack.continuous_target W) (fun _ hZ => ZhouSlack.target_slack hZ.isHermitian hW)
      (fun _ : Unit => ZhouComplete.weighted W) (fun _ t => hcrb ρ t W) (fun _ => hL)
    obtain ⟨C,hC,hopt⟩ := ZhouOptimal.weighted hA hW
    obtain ⟨P,hP⟩ := h (by
      refine ⟨C,hC,?_⟩
      intro t ht
      obtain ⟨X,hx,hb,he⟩ := hopt t ht
      exact ⟨X,hx,hb,fun _ => (ZhouSlack.trace_target (Zmat ρ t X) hW).trans he⟩)
    refine ⟨P,fun R hR => ⟨(hP R hR).1,?_⟩⟩
    intro t ht
    have hl := (hP R hR).2 t ht ()
    simpa only [map_smul, smul_eq_mul] using! hl
  · let T := fun Z : Matrix (Fin m) (Fin m) ℂ => (2 : ℝ) • Z.map Complex.re
    have hT : Continuous T := (continuous_const (y := (2 : ℝ))).smul (continuous_id.matrix_map Complex.continuous_re)
    have hL (ij : Fin m × Fin m) :
        ContinuousOn (fun t => ((2 : ℝ) • (qfim ρ t)⁻¹) ij.1 ij.2) (closure Θ) := by
      exact (ZhouComplete.entry ij).continuous_of_finiteDimensional.comp_continuousOn
        ((continuousOn_const (c := (2 : ℝ))).smul (ZhouMinimizer.invCont hA))
    have h := ZhouComplete.realize hrd hA T hT (fun _ hZ => ZhouSlack.twice hZ)
      ZhouComplete.entry (fun ij t => ((2 : ℝ) • (qfim ρ t)⁻¹) ij.1 ij.2) hL
    obtain ⟨C,hC,hopt⟩ := ZhouOptimal.independent hA
    obtain ⟨P,hP⟩ := h (by
      refine ⟨C,hC,?_⟩
      intro t ht
      obtain ⟨X,hx,hb,he⟩ := hopt t ht
      refine ⟨X,hx,hb,fun ij => ?_⟩
      unfold T
      rw [he]
      rfl)
    refine ⟨P,fun R hR => ⟨(hP R hR).1,?_⟩⟩
    intro t ht
    exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => (hP R hR).2 t ht (i,j)
