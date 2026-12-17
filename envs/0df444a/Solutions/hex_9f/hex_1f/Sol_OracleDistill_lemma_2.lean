-- Prove2me | solution 1 for OracleDistill.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @malharmanek
-- created : 2026-12-17T09:26:37.360487+00:00
-- url     : https://prove2.me/submissions/8f3dfc01-4870-451f-b3d5-2cded15af564

import Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels

open Matrix
open scoped ComplexOrder

namespace PureTraceDistance

open OracleDistill

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `|a⟩⟨b|`. -/
def outer (a b : ι → ℂ) : Matrix ι ι ℂ := fun i j => a i * star (b j)

theorem outer_mul_outer (a b c e : ι → ℂ) : outer a b * outer c e = ip b c • outer a e := by
  ext i j
  simp only [Matrix.mul_apply, outer, ip, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem proj_eq_outer (a : ι → ℂ) : proj a = outer a a := rfl

theorem ip_swap (a b : ι → ℂ) : ip b a = star (ip a b) := by
  simp only [ip, star_sum, star_mul', star_star]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem ip_self {a : ι → ℂ} (ha : IsUnitVec a) : ip a a = 1 := by
  have h : ∀ k, star (a k) * a k = ((‖a k‖ ^ 2 : ℝ) : ℂ) := fun k => by
    rw [mul_comm]; exact_mod_cast Complex.mul_conj' (a k)
  have ha' : ∑ i, ‖a i‖ ^ 2 = 1 := ha
  simp only [ip, h, ← Complex.ofReal_sum, ha', Complex.ofReal_one]

theorem trace_outer (a b : ι → ℂ) : (outer a b).trace = ip b a := by
  simp only [Matrix.trace, Matrix.diag, outer, ip]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem eig_sq {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {s : ℝ} (h : A * A = s • A) (i : ι) :
    hA.eigenvalues i * hA.eigenvalues i = s * hA.eigenvalues i := by
  let x := hA.eigenvectorBasis i
  let v : ι → ℂ := WithLp.ofLp x
  have hv : A *ᵥ v = hA.eigenvalues i • v := hA.mulVec_eigenvectorBasis i
  have hx : x ≠ 0 := hA.eigenvectorBasis.orthonormal.ne_zero i
  have hv0 : v ≠ 0 := by
    intro h0
    apply hx
    ext j
    exact congrFun h0 j
  have h2 : (A * A) *ᵥ v = (hA.eigenvalues i * hA.eigenvalues i) • v := by
    rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, hv, smul_smul]
  have h3 : (A * A) *ᵥ v = (s * hA.eigenvalues i) • v := by
    rw [h, Matrix.smul_mulVec, hv, smul_smul]
  have h4 : (hA.eigenvalues i * hA.eigenvalues i - s * hA.eigenvalues i) • v = 0 := by
    rw [sub_smul, ← h2, ← h3, sub_self]
  rcases smul_eq_zero.mp h4 with h5 | h5
  · linarith
  · exact absurd h5 hv0

end PureTraceDistance

open OracleDistill PureTraceDistance

attribute [local instance] Classical.propDecidable

theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] (ψ φ : ι → ℂ) (hψ : IsUnitVec ψ)
    (hφ : IsUnitVec φ) :
    traceNorm (proj ψ - proj φ) = 2 * Real.sqrt (1 - ‖ip ψ φ‖ ^ 2) ∧
      2 * Real.sqrt (1 - ‖ip ψ φ‖ ^ 2) ≤ 2 * vnorm (ψ - φ) := by
  set z := ip ψ φ with hz
  set s : ℝ := 1 - ‖z‖ ^ 2 with hs
  have hzz : z * ip φ ψ = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [ip_swap, ← hz]
    exact_mod_cast Complex.mul_conj' z
  have hzz' : ip φ ψ * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by rw [mul_comm, hzz]
  set P := proj ψ with hP
  set Q := proj φ with hQ
  have hPP : P * P = P := by
    rw [hP, proj_eq_outer, outer_mul_outer, ip_self hψ, one_smul]
  have hQQ : Q * Q = Q := by
    rw [hQ, proj_eq_outer, outer_mul_outer, ip_self hφ, one_smul]
  have hPQP : P * Q * P = ((‖z‖ ^ 2 : ℝ) : ℂ) • P := by
    rw [hP, hQ, proj_eq_outer, proj_eq_outer, outer_mul_outer, Matrix.smul_mul, outer_mul_outer,
      smul_smul, ← hz, hzz]
  have hQPQ : Q * P * Q = ((‖z‖ ^ 2 : ℝ) : ℂ) • Q := by
    rw [hP, hQ, proj_eq_outer, proj_eq_outer, outer_mul_outer, Matrix.smul_mul, outer_mul_outer,
      smul_smul, ← hz, hzz']
  set X := P - Q with hX
  have hXh : Xᴴ = X := by
    have hp : ∀ a : ι → ℂ, (proj a)ᴴ = proj a := fun a => by
      ext i j
      simp [proj, Matrix.conjTranspose_apply, mul_comm]
    rw [hX, Matrix.conjTranspose_sub, hP, hQ, hp, hp]
  have hX2 : X * X = P + Q - P * Q - Q * P := by
    have e : X * X = P * P - P * Q - Q * P + Q * Q := by rw [hX]; noncomm_ring
    rw [e, hPP, hQQ]
    abel
  have hX3 : X * X * X = (s : ℂ) • X := by
    have e : X * X * X = P * P * P - P * P * Q - P * Q * P + P * Q * Q - Q * P * P +
        Q * P * Q + Q * Q * P - Q * Q * Q := by rw [hX]; noncomm_ring
    have h1 : P * P * P = P := by rw [hPP, hPP]
    have h2 : P * P * Q = P * Q := by rw [hPP]
    have h3 : P * Q * Q = P * Q := by rw [Matrix.mul_assoc, hQQ]
    have h4 : Q * P * P = Q * P := by rw [Matrix.mul_assoc, hPP]
    have h5 : Q * Q * P = Q * P := by rw [hQQ]
    have h6 : Q * Q * Q = Q := by rw [hQQ, hQQ]
    rw [e, h1, h2, h3, h4, h5, h6, hPQP, hQPQ, hX, hs]
    push_cast
    simp only [sub_smul, one_smul, smul_sub]
    abel
  -- the Gram matrix `X† X = X²`
  set A := Xᴴ * X with hA
  have hAX : A = X * X := by rw [hA, hXh]
  have hAA : A * A = s • A := by
    rw [hAX]
    calc X * X * (X * X) = X * (X * X * X) := by noncomm_ring
      _ = X * ((s : ℂ) • X) := by rw [hX3]
      _ = s • (X * X) := by
          rw [Matrix.mul_smul]
          exact (RCLike.real_smul_eq_coe_smul (K := ℂ) s (X * X)).symm
  have hApsd : A.PosSemidef := posSemidef_conjTranspose_mul_self X
  have hAh : A.IsHermitian := hApsd.isHermitian
  have htrA : A.trace = ((2 * s : ℝ) : ℂ) := by
    rw [hAX, hX2, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_add, hP, hQ, proj_eq_outer,
      proj_eq_outer, outer_mul_outer, outer_mul_outer, Matrix.trace_smul, Matrix.trace_smul,
      trace_outer, trace_outer, trace_outer, trace_outer, ip_self hψ, ip_self hφ, smul_eq_mul,
      smul_eq_mul, ← hz, hzz, hzz', hs]
    push_cast
    ring
  have hsum : ∑ k, hAh.eigenvalues k = 2 * s := by
    have h := hAh.trace_eq_sum_eigenvalues
    rw [htrA] at h
    have h' := congrArg Complex.re h
    simp only [Complex.ofReal_re, Complex.re_sum] at h'
    exact h'.symm
  have heig := eig_sq hAh hAA
  have hnn : ∀ k, 0 ≤ hAh.eigenvalues k := hApsd.eigenvalues_nonneg
  have hs0 : 0 ≤ s := by
    by_contra hneg
    push Not at hneg
    have hz0 : ∀ k, hAh.eigenvalues k = 0 := fun k => by
      have := heig k
      nlinarith [hnn k]
    have : ∑ k, hAh.eigenvalues k = 0 := by simp [hz0]
    linarith
  have htn : traceNorm (proj ψ - proj φ) = ∑ k, Real.sqrt (hAh.eigenvalues k) := rfl
  constructor
  · rw [htn]
    rcases hs0.eq_or_lt with h0 | hpos
    · have hz0 : ∀ k, hAh.eigenvalues k = 0 := fun k => by
        have := heig k
        rw [← h0, zero_mul] at this
        exact mul_self_eq_zero.mp this
      simp [hz0, ← h0]
    · have hroot : ∀ k, Real.sqrt (hAh.eigenvalues k) = hAh.eigenvalues k / Real.sqrt s := by
        intro k
        have hk := heig k
        have hss : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hs0
        have hsq : 0 < Real.sqrt s := Real.sqrt_pos.mpr hpos
        rcases mul_eq_zero.mp (show hAh.eigenvalues k * (hAh.eigenvalues k - s) = 0 by
          linear_combination hk) with h | h
        · rw [h]; simp
        · have : hAh.eigenvalues k = s := by linarith
          rw [this, eq_div_iff hsq.ne', hss]
      simp only [hroot, ← Finset.sum_div, hsum]
      have hsq : 0 < Real.sqrt s := Real.sqrt_pos.mpr hpos
      have hss : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hs0
      rw [div_eq_iff hsq.ne']
      nlinarith [hss]
  · -- `1 - |z|² ≤ ‖ψ - φ‖² = 2 - 2 Re z`
    have hnorm : ∑ i, ‖(ψ - φ) i‖ ^ 2 = 2 - 2 * z.re := by
      have hterm : ∀ i, ‖(ψ - φ) i‖ ^ 2 =
          ‖ψ i‖ ^ 2 + ‖φ i‖ ^ 2 - 2 * (star (ψ i) * φ i).re := fun i => by
        simp only [Pi.sub_apply, ← Complex.normSq_eq_norm_sq, Complex.normSq_sub,
          Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
        ring
      have hψ' : ∑ i, ‖ψ i‖ ^ 2 = 1 := hψ
      have hφ' : ∑ i, ‖φ i‖ ^ 2 = 1 := hφ
      simp only [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, hψ', hφ', ← Finset.mul_sum,
        hz, ip, Complex.re_sum]
      ring
    have hzsq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    unfold vnorm
    rw [hnorm]
    have hle : 1 - ‖z‖ ^ 2 ≤ 2 - 2 * z.re := by
      rw [hzsq]
      nlinarith [sq_nonneg (z.re - 1), sq_nonneg z.im]
    have := Real.sqrt_le_sqrt hle
    linarith
