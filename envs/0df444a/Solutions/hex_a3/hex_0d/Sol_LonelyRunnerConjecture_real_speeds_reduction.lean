-- Prove2me | solution 1 for LonelyRunnerConjecture.real_speeds_reduction
-- status  : ACCEPTED   (prove)
-- author  : @soup
-- created : 2026-12-18T08:51:24.021571+00:00
-- url     : https://prove2.me/submissions/78453f5d-0e1a-42f8-8963-fb9e904fc255

import Mathlib
import Definitions.hex_fc.hex_55.Def_LonelyRunnerConjecture_Defs

open LonelyRunnerConjecture

namespace LRCRealReduction

open scoped ComplexConjugate BigOperators
open MeasureTheory Set Filter

/-! ### Part 1: Discrete Kronecker Theorem on the Torus -/

section Kronecker

private lemma integral_fourier_haarAddCircle (n : ℤ) :
    ∫ t : AddCircle (1 : ℝ), fourier n t ∂AddCircle.haarAddCircle = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · subst hn
    simp
  · simp only [if_neg hn]
    have h0 := (orthonormal_iff_ite.mp (orthonormal_fourier (T := (1 : ℝ)))) 0 n
    rw [if_neg (Ne.symm hn), ContinuousMap.inner_toLp] at h0
    simpa [fourier_zero] using h0

private lemma mFourier_nsmul {r : ℕ} (c : Fin r → ℤ) (g : UnitAddTorus (Fin r)) (n : ℕ) :
    UnitAddTorus.mFourier c (n • g) = (UnitAddTorus.mFourier c g) ^ n := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.smul_apply, fourier_apply]
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun j _ => ?_
  have h1 : c j • (n • g j) = n • (c j • g j) := by
    rw [smul_comm]
  rw [h1, AddCircle.toCircle_nsmul, Circle.coe_pow]

private lemma mFourier_coe_eq_exp {r : ℕ} (c : Fin r → ℤ) (γ : Fin r → ℝ) :
    UnitAddTorus.mFourier c (fun j => (γ j : AddCircle (1 : ℝ))) =
      Complex.exp (2 * Real.pi * Complex.I * ((∑ j : Fin r, (c j : ℝ) * γ j : ℝ) : ℂ)) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, fourier_coe_apply, Complex.ofReal_one,
    div_one]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma mFourier_ne_one_of_linIndep {r : ℕ} {γ : Fin r → ℝ}
    (hγ : ∀ (q0 : ℤ) (q : Fin r → ℤ),
      (q0 : ℝ) + ∑ j : Fin r, (q j : ℝ) * γ j = 0 → q0 = 0 ∧ q = 0)
    {c : Fin r → ℤ} (hc : c ≠ 0) :
    UnitAddTorus.mFourier c (fun j => (γ j : AddCircle (1 : ℝ))) ≠ 1 := by
  rw [mFourier_coe_eq_exp, ne_eq, Complex.exp_eq_one_iff]
  rintro ⟨m, hm⟩
  have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hval : ((∑ j : Fin r, (c j : ℝ) * γ j : ℝ) : ℂ) = (m : ℂ) := by
    apply mul_left_cancel₀ h2pi
    rw [hm]
    ring
  have hvalR : ∑ j : Fin r, (c j : ℝ) * γ j = (m : ℝ) := by
    exact_mod_cast hval
  have h0 : ((-m : ℤ) : ℝ) + ∑ j : Fin r, (c j : ℝ) * γ j = 0 := by
    push_cast
    linarith
  exact hc (hγ (-m) c h0).2

private lemma tendsto_cesaro_mFourier {r : ℕ} {γ : Fin r → ℝ}
    (hγ : ∀ (q0 : ℤ) (q : Fin r → ℤ),
      (q0 : ℝ) + ∑ j : Fin r, (q j : ℝ) * γ j = 0 → q0 = 0 ∧ q = 0)
    (c : Fin r → ℤ) :
    let g : UnitAddTorus (Fin r) := fun j => (γ j : AddCircle (1 : ℝ))
    let μ : Measure (UnitAddTorus (Fin r)) := Measure.pi (fun _ : Fin r => AddCircle.haarAddCircle)
    Tendsto (fun N : ℕ => ((N : ℂ)⁻¹) * ∑ k ∈ Finset.range N, UnitAddTorus.mFourier c (k • g))
      atTop (nhds (∫ x, UnitAddTorus.mFourier c x ∂μ)) := by
  intro g μ
  have hint : ∫ x, UnitAddTorus.mFourier c x ∂μ = if c = 0 then 1 else 0 := by
    change ∫ x, (∏ j : Fin r, fourier (c j) (x j)) ∂(Measure.pi fun _ => AddCircle.haarAddCircle) = _
    rw [MeasureTheory.integral_fintype_prod_eq_prod]
    simp_rw [integral_fourier_haarAddCircle]
    by_cases hc : c = 0
    · subst hc
      simp
    · rw [if_neg hc]
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hc
      exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
  rw [hint]
  by_cases hc : c = 0
  · subst hc
    simp only [if_true, UnitAddTorus.mFourier_zero, ContinuousMap.one_apply, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact (inv_mul_cancel₀ hN0).symm
  · rw [if_neg hc]
    set z : ℂ := UnitAddTorus.mFourier c g
    have hz1 : z ≠ 1 := mFourier_ne_one_of_linIndep hγ hc
    have hznorm : ‖z‖ = 1 := by
      simp only [z, UnitAddTorus.mFourier, ContinuousMap.coe_mk, fourier_apply, norm_prod,
        Circle.norm_coe, Finset.prod_const_one]
    have hbound : ∀ N : ℕ, 1 ≤ N →
        ‖((N : ℂ)⁻¹) * ∑ k ∈ Finset.range N, UnitAddTorus.mFourier c (k • g)‖ ≤
          2 / ((N : ℝ) * ‖z - 1‖) := by
      intro N hN
      simp_rw [mFourier_nsmul]
      have hgeom : (z - 1) * ∑ k ∈ Finset.range N, z ^ k = z ^ N - 1 := by
        simpa [mul_comm] using geom_sum_mul z N
      have hsum : ∑ k ∈ Finset.range N, z ^ k = (z ^ N - 1) / (z - 1) := by
        rw [eq_div_iff (sub_ne_zero.mpr hz1), mul_comm, hgeom]
      rw [hsum, norm_mul, norm_inv, Complex.norm_natCast, norm_div]
      have hnum : ‖z ^ N - 1‖ ≤ 2 := by
        calc ‖z ^ N - 1‖ ≤ ‖z ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ = 1 + 1 := by rw [norm_pow, hznorm, one_pow, norm_one]
          _ = 2 := by norm_num
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      have hzpos : 0 < ‖z - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz1)
      calc (N : ℝ)⁻¹ * (‖z ^ N - 1‖ / ‖z - 1‖)
          ≤ (N : ℝ)⁻¹ * (2 / ‖z - 1‖) := by gcongr
        _ = 2 / ((N : ℝ) * ‖z - 1‖) := by field_simp
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (eventually_ge_atTop 1 |>.mono hbound) ?_
    have h1 : Tendsto (fun N : ℕ => (N : ℝ) * ‖z - 1‖) atTop atTop :=
      Tendsto.atTop_mul_const (norm_pos_iff.mpr (sub_ne_zero.mpr hz1)) tendsto_natCast_atTop_atTop
    exact tendsto_const_nhds.div_atTop h1

private lemma tendsto_cesaro_span_mFourier {r : ℕ} {γ : Fin r → ℝ}
    (hγ : ∀ (q0 : ℤ) (q : Fin r → ℤ),
      (q0 : ℝ) + ∑ j : Fin r, (q j : ℝ) * γ j = 0 → q0 = 0 ∧ q = 0)
    (P : C(UnitAddTorus (Fin r), ℂ))
    (hP : P ∈ Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := Fin r)))) :
    let g : UnitAddTorus (Fin r) := fun j => (γ j : AddCircle (1 : ℝ))
    let μ : Measure (UnitAddTorus (Fin r)) := Measure.pi (fun _ : Fin r => AddCircle.haarAddCircle)
    Tendsto (fun N : ℕ => ((N : ℂ)⁻¹) * ∑ k ∈ Finset.range N, P (k • g))
      atTop (nhds (∫ x, P x ∂μ)) := by
  intro g μ
  refine Submodule.span_induction (p := fun P _ =>
    Tendsto (fun N : ℕ => ((N : ℂ)⁻¹) * ∑ k ∈ Finset.range N, P (k • g))
      atTop (nhds (∫ x, P x ∂μ))) ?_ ?_ ?_ ?_ hP
  · rintro _ ⟨c, rfl⟩
    exact tendsto_cesaro_mFourier hγ c
  · simp
  · intro P1 P2 _ _ h1 h2
    have hadd : ∫ x, (P1 + P2) x ∂μ = (∫ x, P1 x ∂μ) + (∫ x, P2 x ∂μ) :=
      integral_add (P1.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (P2.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    rw [hadd]
    have hfn : (fun N : ℕ => ((N : ℂ)⁻¹) * ∑ k ∈ Finset.range N, (P1 + P2) (k • g)) =
        fun N : ℕ => (((N : ℂ)⁻¹) * ∑ k ∈ Finset.range N, P1 (k • g)) +
          (((N : ℂ)⁻¹) * ∑ k ∈ Finset.range N, P2 (k • g)) := by
      ext N
      simp [Finset.sum_add_distrib, mul_add]
    rw [hfn]
    exact h1.add h2
  · intro a P1 _ h1
    have hsmul : ∫ x, (a • P1) x ∂μ = a • ∫ x, P1 x ∂μ := integral_smul a (fun x => P1 x)
    rw [hsmul, smul_eq_mul]
    have hfn : (fun N : ℕ => ((N : ℂ)⁻¹) * ∑ k ∈ Finset.range N, (a • P1) (k • g)) =
        fun N : ℕ => a * (((N : ℂ)⁻¹) * ∑ k ∈ Finset.range N, P1 (k • g)) := by
      ext N
      simp [ContinuousMap.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      ring
    rw [hfn]
    exact h1.const_mul a

/-- Discrete Kronecker density on the `r`-dimensional unit torus. -/
private lemma kronecker_dense_torus {r : ℕ} {γ : Fin r → ℝ}
    (hγ : ∀ (q0 : ℤ) (q : Fin r → ℤ),
      (q0 : ℝ) + ∑ j : Fin r, (q j : ℝ) * γ j = 0 → q0 = 0 ∧ q = 0)
    (y : UnitAddTorus (Fin r)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n : ℕ, ∀ j : Fin r, dist ((n • (fun j => (γ j : AddCircle (1 : ℝ)))) j) (y j) < δ := by
  by_contra hno
  push Not at hno
  set g : UnitAddTorus (Fin r) := fun j => (γ j : AddCircle (1 : ℝ))
  set μ : Measure (UnitAddTorus (Fin r)) := Measure.pi (fun _ : Fin r => AddCircle.haarAddCircle)
  let tent : Fin r → AddCircle (1 : ℝ) → ℝ := fun j x => max 0 (1 - dist x (y j) / δ)
  have htent_cont : ∀ j, Continuous (tent j) := fun j => by
    unfold tent
    fun_prop
  have htent_nonneg : ∀ j x, 0 ≤ tent j x := fun j x => le_max_left _ _
  have htent_pos_int : ∀ j, 0 < ∫ x, tent j x ∂AddCircle.haarAddCircle := by
    intro j
    have h1 : tent j (y j) = 1 := by simp [tent]
    refine (htent_cont j).integral_pos_of_hasCompactSupport_nonneg_nonzero (x := y j)
      (HasCompactSupport.of_compactSpace _) (htent_nonneg j) ?_
    rw [h1]
    exact one_ne_zero
  let fR : UnitAddTorus (Fin r) → ℝ := fun x => ∏ j : Fin r, tent j (x j)
  let f : C(UnitAddTorus (Fin r), ℂ) :=
    ⟨fun x => (fR x : ℂ), by
      have : Continuous fR := continuous_finsetProd _ fun j _ => (htent_cont j).comp (continuous_apply j)
      exact Complex.continuous_ofReal.comp this⟩
  have hf_zero : ∀ n : ℕ, f (n • g) = 0 := by
    intro n
    obtain ⟨j, hj⟩ := hno n
    have htj : tent j ((n • g) j) = 0 := by
      simp only [tent, max_eq_left_iff, sub_nonpos]
      exact (one_le_div hδ).mpr hj
    simp only [f, ContinuousMap.coe_mk, fR]
    rw [Finset.prod_eq_zero (Finset.mem_univ j) htj, Complex.ofReal_zero]
  have hf_int_pos : 0 < ∫ x, fR x ∂μ := by
    change 0 < ∫ x, (∏ j : Fin r, tent j (x j)) ∂(Measure.pi fun _ => AddCircle.haarAddCircle)
    rw [MeasureTheory.integral_fintype_prod_eq_prod]
    exact Finset.prod_pos fun j _ => htent_pos_int j
  set I : ℝ := ∫ x, fR x ∂μ
  have hIpos : 0 < I := hf_int_pos
  have hf_intC : ∫ x, f x ∂μ = (I : ℂ) := by
    change ∫ x, (fR x : ℂ) ∂μ = (I : ℂ)
    exact integral_ofReal
  have hcl : f ∈ closure (Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := Fin r))) : Set _) := by
    have hmem : f ∈ (Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := Fin r)))).topologicalClosure := by
      rw [UnitAddTorus.span_mFourier_closure_eq_top]
      trivial
    exact hmem
  rw [Metric.mem_closure_iff] at hcl
  obtain ⟨P, hPmem, hPdist⟩ := hcl (I / 3) (by linarith)
  have hPnorm : ‖P - f‖ < I / 3 := by
    rw [dist_eq_norm, norm_sub_rev] at hPdist
    exact hPdist
  have hP_eval : ∀ n : ℕ, ‖P (n • g)‖ ≤ I / 3 := by
    intro n
    have h1 : ‖P (n • g) - f (n • g)‖ ≤ ‖P - f‖ := ContinuousMap.norm_coe_le_norm (P - f) (n • g)
    rw [hf_zero n, sub_zero] at h1
    linarith
  have hces_le : ∀ N : ℕ, 1 ≤ N →
      ‖((N : ℂ)⁻¹) * ∑ k ∈ Finset.range N, P (k • g)‖ ≤ I / 3 := by
    intro N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    calc (N : ℝ)⁻¹ * ‖∑ k ∈ Finset.range N, P (k • g)‖
        ≤ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, ‖P (k • g)‖ := by gcongr; exact norm_sum_le _ _
      _ ≤ (N : ℝ)⁻¹ * ∑ _k ∈ Finset.range N, (I / 3) := by gcongr; exact hP_eval _
      _ = I / 3 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp
  have hlim := tendsto_cesaro_span_mFourier hγ P hPmem
  have hlim_norm : ‖∫ x, P x ∂μ‖ ≤ I / 3 :=
    le_of_tendsto hlim.norm (eventually_ge_atTop 1 |>.mono hces_le)
  have hint_diff : ‖(∫ x, P x ∂μ) - (I : ℂ)‖ ≤ I / 3 := by
    rw [← hf_intC, ← integral_sub (P.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    calc ‖∫ x, (P x - f x) ∂μ‖
        ≤ ∫ x, ‖P x - f x‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _x, (I / 3) ∂μ := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
            (integrable_const _) (Eventually.of_forall fun x => ?_)
          exact (ContinuousMap.norm_coe_le_norm (P - f) x).trans hPnorm.le
      _ = I / 3 := by simp [μ]
  have htri : I ≤ ‖(∫ x, P x ∂μ) - (I : ℂ)‖ + ‖∫ x, P x ∂μ‖ := by
    calc I = ‖(I : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hIpos.le]
      _ = ‖(∫ x, P x ∂μ) - ((∫ x, P x ∂μ) - (I : ℂ))‖ := by ring_nf
      _ ≤ ‖∫ x, P x ∂μ‖ + ‖(∫ x, P x ∂μ) - (I : ℂ)‖ := norm_sub_le _ _
      _ = ‖(∫ x, P x ∂μ) - (I : ℂ)‖ + ‖∫ x, P x ∂μ‖ := add_comm _ _
  linarith

/-- Discrete Kronecker approximation in `ℝ^r`. -/
private lemma kronecker_approx {r : ℕ} {γ : Fin r → ℝ}
    (hγ : ∀ (q0 : ℤ) (q : Fin r → ℤ),
      (q0 : ℝ) + ∑ j : Fin r, (q j : ℝ) * γ j = 0 → q0 = 0 ∧ q = 0)
    (y : Fin r → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (m0 : ℤ) (m : Fin r → ℤ), ∀ j : Fin r, |(m0 : ℝ) * γ j - (m j : ℝ) - y j| < δ := by
  obtain ⟨n, hn⟩ := kronecker_dense_torus hγ (fun j => (y j : AddCircle (1 : ℝ))) hδ
  refine ⟨(n : ℤ), fun j => round ((n : ℝ) * γ j - y j), fun j => ?_⟩
  have hdj := hn j
  simp only [Pi.smul_apply] at hdj
  have hcast : n • (γ j : AddCircle (1 : ℝ)) = (((n : ℝ) * γ j : ℝ) : AddCircle (1 : ℝ)) := by
    rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
  rw [hcast, dist_eq_norm, ← QuotientAddGroup.mk_sub] at hdj
  have hnorm : ‖((((n : ℝ) * γ j - y j : ℝ) : UnitAddCircle))‖ =
      |(n : ℝ) * γ j - y j - (round ((n : ℝ) * γ j - y j) : ℝ)| := UnitAddCircle.norm_eq
  rw [hnorm] at hdj
  have heq : ((n : ℤ) : ℝ) * γ j - (round ((n : ℝ) * γ j - y j) : ℝ) - y j =
      (n : ℝ) * γ j - y j - (round ((n : ℝ) * γ j - y j) : ℝ) := by
    push_cast
    ring
  rw [heq]
  exact hdj

end Kronecker

/-! ### Part 2: Basic helpers for `distToNearestInt`, dot products, Bézout, and PID bases -/

section Helpers

private lemma distToNearestInt_sub_int (x : ℝ) (z : ℤ) :
    distToNearestInt (x - (z : ℝ)) = distToNearestInt x := by
  unfold distToNearestInt
  rw [Int.fract_sub_intCast]

private lemma distToNearestInt_int (z : ℤ) :
    distToNearestInt (z : ℝ) = 0 := by
  unfold distToNearestInt
  simp [Int.fract_intCast]

private lemma distToNearestInt_ge_iff {x δ : ℝ} (hδ : 0 < δ) :
    δ ≤ distToNearestInt x ↔ ∃ m : ℤ, (m : ℝ) + δ ≤ x ∧ x ≤ (m : ℝ) + 1 - δ := by
  unfold distToNearestInt
  constructor
  · intro h
    refine ⟨⌊x⌋, ?_, ?_⟩
    · have h1 : δ ≤ Int.fract x := le_trans h (min_le_left _ _)
      rw [Int.fract] at h1
      linarith
    · have h2 : δ ≤ 1 - Int.fract x := le_trans h (min_le_right _ _)
      rw [Int.fract] at h2
      linarith
  · rintro ⟨m, h1, h2⟩
    have hfl : ⌊x⌋ = m := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
    have hfr : Int.fract x = x - (m : ℝ) := by rw [Int.fract, hfl]
    rw [hfr]
    exact le_min (by linarith) (by linarith)

private def dotR {d : ℕ} (u : Fin d → ℤ) (x : Fin d → ℝ) : ℝ :=
  ∑ j : Fin d, (u j : ℝ) * x j

private def dotZ {d : ℕ} (u w : Fin d → ℤ) : ℤ :=
  ∑ j : Fin d, u j * w j

private lemma dotR_neg {d : ℕ} (u : Fin d → ℤ) (x : Fin d → ℝ) :
    dotR (-u) x = -dotR u x := by
  simp [dotR, Finset.sum_neg_distrib]

private lemma dotR_add_right {d : ℕ} (u : Fin d → ℤ) (x y : Fin d → ℝ) :
    dotR u (x + y) = dotR u x + dotR u y := by
  simp only [dotR, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma dotR_sub_right {d : ℕ} (u : Fin d → ℤ) (x y : Fin d → ℝ) :
    dotR u (x - y) = dotR u x - dotR u y := by
  simp only [dotR, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private lemma dotR_smul_right {d : ℕ} (u : Fin d → ℤ) (t : ℝ) (x : Fin d → ℝ) :
    dotR u (t • x) = t * dotR u x := by
  simp only [dotR, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

private lemma dotR_intCast {d : ℕ} (u w : Fin d → ℤ) :
    dotR u (fun j => (w j : ℝ)) = (dotZ u w : ℝ) := by
  simp [dotR, dotZ]

private lemma dotZ_add_right {d : ℕ} (u w1 w2 : Fin d → ℤ) :
    dotZ u (w1 + w2) = dotZ u w1 + dotZ u w2 := by
  simp only [dotZ, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma dotZ_smul_right {d : ℕ} (u : Fin d → ℤ) (c : ℤ) (w : Fin d → ℤ) :
    dotZ u (c • w) = c * dotZ u w := by
  simp only [dotZ, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

private lemma dotZ_sub_left {d : ℕ} (u1 u2 w : Fin d → ℤ) :
    dotZ (u1 - u2) w = dotZ u1 w - dotZ u2 w := by
  simp only [dotZ, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

private lemma dotZ_comm {d : ℕ} (u w : Fin d → ℤ) :
    dotZ u w = dotZ w u := by
  simp only [dotZ, mul_comm]

/-- Bézout representation for a finite family of integers. -/
private lemma exists_bezout_finset {ι : Type*} [DecidableEq ι] (s : Finset ι) (u : ι → ℤ) :
    ∃ e : ι → ℤ, ∑ j ∈ s, u j * e j = ((s.gcd (fun j => (u j).natAbs) : ℕ) : ℤ) := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0, by simp⟩
  | @insert a s' ha ih =>
    obtain ⟨e', he'⟩ := ih
    set G : ℕ := s'.gcd (fun j => (u j).natAbs)
    set A : ℕ := (u a).natAbs
    set sgn : ℤ := if 0 ≤ u a then 1 else -1
    have hsgn : u a * sgn = (A : ℤ) := by
      simp only [sgn, A]
      split_ifs with h
      · simp [Int.natAbs_of_nonneg h]
      · push Not at h
        have h1 : ((u a).natAbs : ℤ) = -u a := by
          rw [← Int.natAbs_neg, Int.natAbs_of_nonneg (by omega)]
        omega
    let e : ι → ℤ := fun j => if j = a then sgn * Nat.gcdA A G else Nat.gcdB A G * e' j
    refine ⟨e, ?_⟩
    rw [Finset.sum_insert ha, Finset.gcd_insert]
    have hsum' : ∑ j ∈ s', u j * e j = Nat.gcdB A G * (G : ℤ) := by
      calc ∑ j ∈ s', u j * e j
          = ∑ j ∈ s', Nat.gcdB A G * (u j * e' j) := by
              refine Finset.sum_congr rfl fun j hj => ?_
              have hja : j ≠ a := fun h => ha (h ▸ hj)
              simp only [e, if_neg hja]
              ring
        _ = Nat.gcdB A G * ∑ j ∈ s', u j * e' j := by rw [← Finset.mul_sum]
        _ = Nat.gcdB A G * (G : ℤ) := by rw [he']
    have ha_term : u a * e a = (A : ℤ) * Nat.gcdA A G := by
      simp only [e, if_true]
      calc u a * (sgn * Nat.gcdA A G) = (u a * sgn) * Nat.gcdA A G := by ring
        _ = (A : ℤ) * Nat.gcdA A G := by rw [hsgn]
    have hbez : ((Nat.gcd A G : ℕ) : ℤ) = (A : ℤ) * Nat.gcdA A G + (G : ℤ) * Nat.gcdB A G :=
      Nat.gcd_eq_gcd_ab A G
    change u a * e a + ∑ j ∈ s', u j * e j = ((Nat.gcd A G : ℕ) : ℤ)
    rw [ha_term, hsum', hbez]
    ring

/-- Every nonzero integer vector is a positive integer multiple of a primitive vector. -/
private lemma exists_primitive_multiple {d : ℕ} (u0 : Fin d → ℤ) (hu0 : u0 ≠ 0) :
    ∃ (g : ℤ) (u : Fin d → ℤ), 0 < g ∧ (∀ j, u0 j = g * u j) ∧ (∃ e0 : Fin d → ℤ, dotZ u e0 = 1) := by
  classical
  set gN : ℕ := Finset.univ.gcd (fun j : Fin d => (u0 j).natAbs)
  have hgN_pos : 0 < gN := by
    by_contra h0
    have hg0 : gN = 0 := by omega
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hu0
    have hdvd : gN ∣ (u0 j).natAbs := Finset.gcd_dvd (Finset.mem_univ j)
    rw [hg0, zero_dvd_iff] at hdvd
    exact hj (Int.natAbs_eq_zero.mp hdvd)
  have hdvdZ : ∀ j : Fin d, (gN : ℤ) ∣ u0 j := fun j =>
    Int.natCast_dvd.mpr (Finset.gcd_dvd (Finset.mem_univ j))
  let u : Fin d → ℤ := fun j => u0 j / (gN : ℤ)
  have hu_mul : ∀ j : Fin d, u0 j = (gN : ℤ) * u j := fun j =>
    (Int.mul_ediv_cancel' (hdvdZ j)).symm
  have hgcd_u : Finset.univ.gcd (fun j : Fin d => (u j).natAbs) = 1 := by
    set hN : ℕ := Finset.univ.gcd (fun j : Fin d => (u j).natAbs)
    have hmul_dvd : gN * hN ∣ gN := by
      refine Finset.dvd_gcd fun j _ => ?_
      have h1 : (u0 j).natAbs = gN * (u j).natAbs := by
        rw [hu_mul j, Int.natAbs_mul, Int.natAbs_natCast]
      rw [h1]
      exact Nat.mul_dvd_mul_left gN (Finset.gcd_dvd (Finset.mem_univ j))
    have hh_le : hN ≤ 1 := by
      have hle : gN * hN ≤ gN := Nat.le_of_dvd hgN_pos hmul_dvd
      nlinarith
    have hh_pos : 0 < hN := by
      by_contra h0
      have hh0 : hN = 0 := by omega
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hu0
      have hdvd : hN ∣ (u j).natAbs := Finset.gcd_dvd (Finset.mem_univ j)
      rw [hh0, zero_dvd_iff] at hdvd
      have huj0 : u j = 0 := Int.natAbs_eq_zero.mp hdvd
      have := hu_mul j
      rw [huj0, mul_zero] at this
      exact hj this
    omega
  obtain ⟨e0, he0⟩ := exists_bezout_finset Finset.univ u
  rw [hgcd_u] at he0
  refine ⟨(gN : ℤ), u, Nat.cast_pos.mpr hgN_pos, hu_mul, e0, ?_⟩
  simpa [dotZ] using he0

/-- Unimodular basis completion for a primitive vector `u : Fin (r + 1) → ℤ`. -/
private lemma unimodular_basis_of_primitive {r : ℕ} (u : Fin (r + 1) → ℤ)
    (hprim : ∃ e0 : Fin (r + 1) → ℤ, dotZ u e0 = 1) :
    ∃ (E eStar : Fin (r + 1) → Fin (r + 1) → ℤ),
      eStar 0 = u ∧
      (∀ i j : Fin (r + 1), dotZ (eStar i) (E j) = if i = j then 1 else 0) ∧
      (∀ x : Fin (r + 1) → ℝ, x = ∑ j : Fin (r + 1), dotR (eStar j) x • (fun i => (E j i : ℝ))) := by
  classical
  obtain ⟨e0, he0⟩ := hprim
  let φ : (Fin (r + 1) → ℤ) →ₗ[ℤ] ℤ :=
    { toFun := fun n => dotZ u n
      map_add' := fun x y => dotZ_add_right u x y
      map_smul' := fun c x => by simpa [smul_eq_mul] using dotZ_smul_right u c x }
  have hφe0 : φ e0 = 1 := he0
  let K : Submodule ℤ (Fin (r + 1) → ℤ) := LinearMap.ker φ
  let splitEquiv : (Fin (r + 1) → ℤ) ≃ₗ[ℤ] ℤ × K :=
    { toFun := fun n => (φ n, ⟨n - φ n • e0, by
        simp only [K, LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, hφe0, mul_one, sub_self]⟩)
      invFun := fun p => p.1 • e0 + p.2.1
      map_add' := fun x y => by
        refine Prod.ext (map_add φ x y) (Subtype.ext ?_)
        change (x + y) - φ (x + y) • e0 = (x - φ x • e0) + (y - φ y • e0)
        rw [map_add, add_smul]
        abel
      map_smul' := fun c x => by
        refine Prod.ext (φ.map_smul c x) (Subtype.ext ?_)
        change c • x - φ (c • x) • e0 = c • (x - φ x • e0)
        rw [φ.map_smul, smul_eq_mul, mul_smul, smul_sub]
      left_inv := fun n => by
        change φ n • e0 + (n - φ n • e0) = n
        abel
      right_inv := fun ⟨c, ⟨y, hy⟩⟩ => by
        have hφy : φ y = 0 := hy
        have hφcy : φ (c • e0 + y) = c := by
          rw [map_add, φ.map_smul, smul_eq_mul, hφe0, hφy, mul_one, add_zero]
        refine Prod.ext hφcy (Subtype.ext ?_)
        change (c • e0 + y) - φ (c • e0 + y) • e0 = y
        rw [hφcy]
        abel }
  obtain ⟨m, bK⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin (r + 1))) K
  let bProd : Module.Basis (Unit ⊕ Fin m) ℤ (ℤ × K) :=
    (Module.Basis.singleton Unit ℤ).prod bK
  let bZ0 : Module.Basis (Unit ⊕ Fin m) ℤ (Fin (r + 1) → ℤ) :=
    bProd.map splitEquiv.symm
  have hm_eq : m = r := by
    have h1 := Module.finrank_eq_card_basis bZ0
    have h2 := Module.finrank_eq_card_basis (Pi.basisFun ℤ (Fin (r + 1)))
    have h3 : Fintype.card (Unit ⊕ Fin m) = Fintype.card (Fin (r + 1)) := by
      rw [← h1, h2]
    simp at h3
    omega
  subst m
  let idxEquiv : Unit ⊕ Fin r ≃ Fin (r + 1) :=
    { toFun := fun s => match s with | Sum.inl () => 0 | Sum.inr l => Fin.succ l
      invFun := fun i => Fin.cases (Sum.inl ()) (fun l => Sum.inr l) i
      left_inv := fun s => by cases s <;> simp
      right_inv := fun i => by refine Fin.cases ?_ ?_ i <;> simp }
  let B : Module.Basis (Fin (r + 1)) ℤ (Fin (r + 1) → ℤ) := bZ0.reindex idxEquiv
  have hB0 : B 0 = e0 := by
    rw [Module.Basis.reindex_apply]
    simp [idxEquiv, bZ0, bProd, splitEquiv]
  have hBsucc : ∀ l : Fin r, φ (B (Fin.succ l)) = 0 := by
    intro l
    rw [Module.Basis.reindex_apply]
    simp only [idxEquiv, Equiv.coe_fn_symm_mk, Fin.cases_succ, bZ0, Module.Basis.map_apply,
      bProd, Module.Basis.prod_apply, Sum.elim_inr, Function.comp_apply, LinearMap.coe_inr,
      splitEquiv, LinearEquiv.coe_symm_mk, zero_smul, zero_add]
    exact (bK l).2
  let E : Fin (r + 1) → Fin (r + 1) → ℤ := fun j => B j
  let eStar : Fin (r + 1) → Fin (r + 1) → ℤ := fun i k => B.coord i (Pi.single k 1)
  have hcoord : ∀ (i : Fin (r + 1)) (n : Fin (r + 1) → ℤ), B.coord i n = dotZ (eStar i) n := by
    intro i n
    have hn : n = ∑ k : Fin (r + 1), n k • Pi.single k (1 : ℤ) := by
      ext k
      simp [Pi.single_apply]
    conv_lhs => rw [hn]
    simp only [map_sum, map_smul, smul_eq_mul, dotZ, eStar]
    refine Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hdual : ∀ i j : Fin (r + 1), dotZ (eStar i) (E j) = if i = j then 1 else 0 := by
    intro i j
    rw [← hcoord i (E j)]
    simp only [E, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, eq_comm]
  have hsingle : ∀ k : Fin (r + 1), Pi.single k (1 : ℤ) = ∑ j : Fin (r + 1), eStar j k • E j := by
    intro k
    have hsum := B.sum_repr (Pi.single k (1 : ℤ))
    simpa only [eStar, E, Module.Basis.coord_apply] using hsum.symm
  have heStar0 : eStar 0 = u := by
    ext k
    have h1 := congr_arg φ (hsingle k)
    have hφs : φ (Pi.single k 1) = u k := by
      simp [φ, dotZ, Pi.single_apply]
    rw [hφs, map_sum, Fin.sum_univ_succ] at h1
    simp only [map_smul, smul_eq_mul, E, hB0, hφe0, mul_one, hBsucc, mul_zero,
      Finset.sum_const_zero, add_zero] at h1
    exact h1.symm
  have hexpand : ∀ x : Fin (r + 1) → ℝ,
      x = ∑ j : Fin (r + 1), dotR (eStar j) x • (fun i => (E j i : ℝ)) := by
    intro x
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dotR, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ k : Fin (r + 1),
        ∑ j : Fin (r + 1), (eStar j k : ℝ) * x k * (E j i : ℝ) =
          x k * ((∑ j : Fin (r + 1), eStar j k * E j i : ℤ) : ℝ) := by
      intro k
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hinner]
    have hval : ∀ k : Fin (r + 1),
        (∑ j : Fin (r + 1), eStar j k * E j i : ℤ) = if i = k then 1 else 0 := by
      intro k
      have hk := congr_fun (hsingle k) i
      simp only [Pi.single_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hk
      exact hk.symm
    simp_rw [hval]
    simp
  exact ⟨E, eStar, heStar0, hdual, hexpand⟩

end Helpers

/-! ### Part 3: Polyhedron Dichotomy and Main Proof -/

section MainProof

/-- If `S_eq` has rank `≤ 1` for some nonempty polyhedron `P`, then `t • β - n ∈ P`
for some `t : ℝ` and `n : Fin (r + 1) → ℤ`. -/
private lemma solve_of_rank_le_one {r : ℕ}
    {β : Fin (r + 1) → ℝ}
    (hβ : ∀ c : Fin (r + 1) → ℤ, dotR c β = 0 → c = 0)
    (u : Fin (r + 1) → ℤ) (hprim : ∃ e0 : Fin (r + 1) → ℤ, dotZ u e0 = 1)
    (xStar : Fin (r + 1) → ℝ) {ε : ℝ} (hε : 0 < ε)
    {P : Set (Fin (r + 1) → ℝ)}
    (hP : ∀ x : Fin (r + 1) → ℝ,
      dotR u x = dotR u xStar → (∀ j : Fin (r + 1), |x j - xStar j| < ε) → x ∈ P) :
    ∃ (t : ℝ) (n : Fin (r + 1) → ℤ), (fun j => t * β j - (n j : ℝ)) ∈ P := by
  obtain ⟨E, eStar, heStar0, hdual, hexpand⟩ := unimodular_basis_of_primitive u hprim
  have hu_ne : u ≠ 0 := by
    rintro rfl
    obtain ⟨e0, he0⟩ := hprim
    simp [dotZ] at he0
  have huβ_ne : dotR u β ≠ 0 := fun h0 => hu_ne (hβ u h0)
  let x0 : Fin (r + 1) → ℝ := (dotR u xStar / dotR u β) • β
  let yStar : Fin (r + 1) → ℝ := xStar - x0
  let γ : Fin r → ℝ := fun l => dotR (eStar (Fin.succ l)) β / dotR u β
  have hγ_indep : ∀ (q0 : ℤ) (q : Fin r → ℤ),
      (q0 : ℝ) + ∑ l : Fin r, (q l : ℝ) * γ l = 0 → q0 = 0 ∧ q = 0 := by
    intro q0 q hq
    let c : Fin (r + 1) → ℤ := fun j => q0 * eStar 0 j + ∑ l : Fin r, q l * eStar (Fin.succ l) j
    have hcβ : dotR c β = 0 := by
      have h1 : ((q0 : ℝ) + ∑ l : Fin r, (q l : ℝ) * γ l) * dotR u β = 0 := by
        rw [hq, zero_mul]
      have h2 : ((q0 : ℝ) + ∑ l : Fin r, (q l : ℝ) * γ l) * dotR u β = dotR c β := by
        rw [add_mul, Finset.sum_mul]
        have hterm : ∀ l : Fin r, (q l : ℝ) * γ l * dotR u β =
            (q l : ℝ) * dotR (eStar (Fin.succ l)) β := fun l => by
          simp only [γ]
          field_simp [huβ_ne]
        simp_rw [hterm, ← heStar0]
        simp only [dotR, c, Int.cast_add, Int.cast_mul, Int.cast_sum, add_mul,
          Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
        congr 1
        · refine Finset.sum_congr rfl fun j _ => by ring
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          refine Finset.sum_congr rfl fun l _ => by ring
      linarith
    have hc0 : c = 0 := hβ c hcβ
    have hq0 : q0 = 0 := by
      have hdot : dotZ c (E 0) = 0 := by simp [hc0, dotZ]
      have hcalc : dotZ c (E 0) = q0 := by
        simp only [dotZ, c, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
        have h1 : ∑ j : Fin (r + 1), q0 * eStar 0 j * E 0 j = q0 * dotZ (eStar 0) (E 0) := by
          simp only [dotZ, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        have h2 : ∑ j : Fin (r + 1), ∑ l : Fin r, q l * eStar (Fin.succ l) j * E 0 j =
            ∑ l : Fin r, q l * dotZ (eStar (Fin.succ l)) (E 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          simp only [dotZ, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [h1, h2, hdual 0 0, if_pos rfl, mul_one]
        have hzero : ∀ l : Fin r, q l * dotZ (eStar (Fin.succ l)) (E 0) = 0 := fun l => by
          rw [hdual (Fin.succ l) 0, if_neg (Fin.succ_ne_zero l), mul_zero]
        simp [hzero]
      exact hcalc.symm.trans hdot
    have hq_all : q = 0 := by
      ext l
      have hdot : dotZ c (E (Fin.succ l)) = 0 := by simp [hc0, dotZ]
      have hcalc : dotZ c (E (Fin.succ l)) = q l := by
        simp only [dotZ, c, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
        have h1 : ∑ j : Fin (r + 1), q0 * eStar 0 j * E (Fin.succ l) j =
            q0 * dotZ (eStar 0) (E (Fin.succ l)) := by
          simp only [dotZ, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        have h2 : ∑ j : Fin (r + 1), ∑ l' : Fin r, q l' * eStar (Fin.succ l') j * E (Fin.succ l) j =
            ∑ l' : Fin r, q l' * dotZ (eStar (Fin.succ l')) (E (Fin.succ l)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l' _ => ?_
          simp only [dotZ, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [h1, h2, hdual 0 (Fin.succ l), if_neg (Fin.succ_ne_zero l).symm, mul_zero, zero_add]
        have hterm : ∀ l' : Fin r,
            q l' * dotZ (eStar (Fin.succ l')) (E (Fin.succ l)) = if l' = l then q l' else 0 := fun l' => by
          rw [hdual (Fin.succ l') (Fin.succ l)]
          simp [Fin.succ_inj]
        simp [hterm]
      exact hcalc.symm.trans hdot
    exact ⟨hq0, hq_all⟩
  let M_E : ℝ := 1 + ∑ l : Fin r, ∑ i : Fin (r + 1), |(E (Fin.succ l) i : ℝ)|
  have hME_pos : 0 < M_E := by
    have hnn : 0 ≤ ∑ l : Fin r, ∑ i : Fin (r + 1), |(E (Fin.succ l) i : ℝ)| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  let δ : ℝ := ε / M_E
  have hδ_pos : 0 < δ := div_pos hε hME_pos
  let yTarget : Fin r → ℝ := fun l => dotR (eStar (Fin.succ l)) yStar
  obtain ⟨m0, m, hm⟩ := kronecker_approx hγ_indep yTarget hδ_pos
  let n : Fin (r + 1) → ℤ := fun i => m0 * E 0 i + ∑ l : Fin r, m l * E (Fin.succ l) i
  let t : ℝ := (dotR u xStar + (m0 : ℝ)) / dotR u β
  have hdot_u_n : dotZ u n = m0 := by
    rw [← heStar0]
    simp only [dotZ, n, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    have h1 : ∑ j : Fin (r + 1), eStar 0 j * (m0 * E 0 j) = m0 * dotZ (eStar 0) (E 0) := by
      simp only [dotZ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have h2 : ∑ j : Fin (r + 1), ∑ l : Fin r, eStar 0 j * (m l * E (Fin.succ l) j) =
        ∑ l : Fin r, m l * dotZ (eStar 0) (E (Fin.succ l)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [dotZ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [h1, h2, hdual 0 0, if_pos rfl, mul_one]
    have hzero : ∀ l : Fin r, m l * dotZ (eStar 0) (E (Fin.succ l)) = 0 := fun l => by
      rw [hdual 0 (Fin.succ l), if_neg (Fin.succ_ne_zero l).symm, mul_zero]
    simp [hzero]
  refine ⟨t, n, hP (fun j => t * β j - (n j : ℝ)) ?_ ?_⟩
  · have hx : dotR u (fun j => t * β j - (n j : ℝ)) = t * dotR u β - (dotZ u n : ℝ) := by
      have : (fun j => t * β j - (n j : ℝ)) = t • β - (fun j => (n j : ℝ)) := rfl
      rw [this, dotR_sub_right, dotR_smul_right, dotR_intCast]
    rw [hx, hdot_u_n]
    simp only [t]
    field_simp [huβ_ne]
    ring
  · intro i
    let z : Fin (r + 1) → ℝ := (fun j => t * β j - (n j : ℝ)) - xStar
    have hdot_succ_n : ∀ l : Fin r, dotZ (eStar (Fin.succ l)) n = m l := by
      intro l
      simp only [dotZ, n, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      have h1 : ∑ j : Fin (r + 1), eStar (Fin.succ l) j * (m0 * E 0 j) =
          m0 * dotZ (eStar (Fin.succ l)) (E 0) := by
        simp only [dotZ, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      have h2 : ∑ j : Fin (r + 1), ∑ l' : Fin r, eStar (Fin.succ l) j * (m l' * E (Fin.succ l') j) =
          ∑ l' : Fin r, m l' * dotZ (eStar (Fin.succ l)) (E (Fin.succ l')) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l' _ => ?_
        simp only [dotZ, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [h1, h2, hdual (Fin.succ l) 0, if_neg (Fin.succ_ne_zero l), mul_zero, zero_add]
      have hterm : ∀ l' : Fin r,
          m l' * dotZ (eStar (Fin.succ l)) (E (Fin.succ l')) = if l = l' then m l' else 0 := fun l' => by
        rw [hdual (Fin.succ l) (Fin.succ l')]
        simp [Fin.succ_inj]
      simp [hterm]
    have hz0 : dotR (eStar 0) z = 0 := by
      have hz_eq : z = t • β - (fun j => (n j : ℝ)) - xStar := rfl
      rw [hz_eq, heStar0, dotR_sub_right, dotR_sub_right, dotR_smul_right, dotR_intCast, hdot_u_n]
      simp only [t]
      field_simp [huβ_ne]
      ring
    have hz_succ : ∀ l : Fin r, dotR (eStar (Fin.succ l)) z = (m0 : ℝ) * γ l - (m l : ℝ) - yTarget l := by
      intro l
      have hz_eq : z = ((m0 : ℝ) / dotR u β) • β - (fun j => (n j : ℝ)) - yStar := by
        ext j
        simp only [z, yStar, x0, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, t]
        ring
      rw [hz_eq, dotR_sub_right, dotR_sub_right, dotR_smul_right, dotR_intCast, hdot_succ_n l]
      simp only [γ, yTarget]
      ring
    have hz_exp := congr_fun (hexpand z) i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_succ, hz0, zero_mul,
      zero_add] at hz_exp
    change |z i| < ε
    rw [hz_exp]
    calc |∑ l : Fin r, dotR (eStar (Fin.succ l)) z * (E (Fin.succ l) i : ℝ)|
        ≤ ∑ l : Fin r, |dotR (eStar (Fin.succ l)) z * (E (Fin.succ l) i : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ l : Fin r, |dotR (eStar (Fin.succ l)) z| * |(E (Fin.succ l) i : ℝ)| := by
          simp_rw [abs_mul]
      _ ≤ ∑ l : Fin r, δ * |(E (Fin.succ l) i : ℝ)| := by
          refine Finset.sum_le_sum fun l _ => ?_
          rw [hz_succ l]
          exact mul_le_mul_of_nonneg_right (hm l).le (abs_nonneg _)
      _ = δ * ∑ l : Fin r, |(E (Fin.succ l) i : ℝ)| := by rw [← Finset.mul_sum]
      _ ≤ δ * ∑ l : Fin r, ∑ j : Fin (r + 1), |(E (Fin.succ l) j : ℝ)| := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => ?_) hδ_pos.le
          exact Finset.single_le_sum (f := fun j : Fin (r + 1) => |(E (Fin.succ l) j : ℝ)|)
            (fun j _ => abs_nonneg _) (Finset.mem_univ i)
      _ < δ * M_E := by
          refine mul_lt_mul_of_pos_left ?_ hδ_pos
          simp only [M_E]
          linarith
      _ = ε := div_mul_cancel₀ ε hME_pos.ne'

/-- Simultaneous non-vanishing on the hyperplane `dotZ a0 w = 0`. -/
private lemma exists_common_nonzero_on_hyperplane {α : Type*} {d : ℕ}
    (a0 : Fin d → ℤ) (S : Finset α) (vvec : α → Fin d → ℤ)
    (hsingle : ∀ m ∈ S, ∃ w : Fin d → ℤ, dotZ a0 w = 0 ∧ dotZ (vvec m) w ≠ 0) :
    ∃ w : Fin d → ℤ, dotZ a0 w = 0 ∧ ∀ m ∈ S, dotZ (vvec m) w ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨0, by simp [dotZ], by simp⟩
  | @insert m0 S' hm0 ih =>
    obtain ⟨w', ha0', hw'⟩ := ih (fun m hm => hsingle m (Finset.mem_insert_of_mem hm))
    obtain ⟨w0, ha00, hw0⟩ := hsingle m0 (Finset.mem_insert_self m0 S')
    let T : ℤ := 1 + ∑ m ∈ insert m0 S', ((dotZ (vvec m) w0).natAbs : ℤ)
    have hT_gt : ∀ m ∈ insert m0 S', |(dotZ (vvec m) w0 : ℤ)| < T := by
      intro m hm
      have hle : ((dotZ (vvec m) w0).natAbs : ℤ) ≤ ∑ m' ∈ insert m0 S', ((dotZ (vvec m') w0).natAbs : ℤ) :=
        Finset.single_le_sum (fun m' _ => Int.natCast_nonneg _) hm
      have habs : |(dotZ (vvec m) w0 : ℤ)| = ((dotZ (vvec m) w0).natAbs : ℤ) :=
        (Int.natCast_natAbs _).symm
      omega
    let w : Fin d → ℤ := T • w' + w0
    refine ⟨w, ?_, ?_⟩
    · simp only [w, dotZ_add_right, dotZ_smul_right, ha0', ha00, mul_zero, add_zero]
    · intro m hm
      simp only [w, dotZ_add_right, dotZ_smul_right]
      by_cases hzm : dotZ (vvec m) w' = 0
      · have hm_eq : m = m0 := by
          rcases Finset.mem_insert.mp hm with rfl | hm'
          · rfl
          · exact absurd hzm (hw' m hm')
        subst hm_eq
        simpa [hzm] using hw0
      · intro heq
        have h1 : |T * dotZ (vvec m) w'| = |dotZ (vvec m) w0| := by
          have : T * dotZ (vvec m) w' = -dotZ (vvec m) w0 := by omega
          rw [this, abs_neg]
        have h2 : 1 ≤ |dotZ (vvec m) w'| := Int.one_le_abs hzm
        have hTpos : 0 < T := by
          have := hT_gt m hm
          have := abs_nonneg (dotZ (vvec m) w0)
          omega
        have h3 : T ≤ |T * dotZ (vvec m) w'| := by
          rw [abs_mul, abs_of_pos hTpos]
          nlinarith
        have h4 := hT_gt m hm
        omega

private def polyVec {k d : ℕ} (a : Fin k → Fin d → ℤ) (p : Fin k × Bool) : Fin d → ℤ :=
  if p.2 then a p.1 else -a p.1

private noncomputable def polyRhs (k : ℕ) (m : Fin k → ℤ) (p : Fin k × Bool) : ℝ :=
  if p.2 then (m p.1 : ℝ) + 1 - 1 / (k + 1 : ℝ) else -((m p.1 : ℝ) + 1 / (k + 1 : ℝ))

private def polySet {k d : ℕ} (a : Fin k → Fin d → ℤ) (m : Fin k → ℤ) : Set (Fin d → ℝ) :=
  {x | ∀ p : Fin k × Bool, dotR (polyVec a p) x ≤ polyRhs k m p}

private lemma mem_polySet_iff {k d : ℕ} (a : Fin k → Fin d → ℤ) (m : Fin k → ℤ) (x : Fin d → ℝ) :
    x ∈ polySet a m ↔
      ∀ i : Fin k, (m i : ℝ) + 1 / (k + 1 : ℝ) ≤ dotR (a i) x ∧
                   dotR (a i) x ≤ (m i : ℝ) + 1 - 1 / (k + 1 : ℝ) := by
  constructor
  · intro hx i
    have hfalse := hx (i, false)
    have htrue := hx (i, true)
    simp only [polyVec, polyRhs, Bool.false_eq_true, ↓reduceIte, dotR_neg] at hfalse htrue
    exact ⟨by linarith, htrue⟩
  · intro hx ⟨i, sgn⟩
    obtain ⟨h1, h2⟩ := hx i
    cases sgn
    · simp only [polyVec, polyRhs, Bool.false_eq_true, ↓reduceIte, dotR_neg]
      linarith
    · simpa only [polyVec, polyRhs, ↓reduceIte] using h2

private lemma polyRhs_mul_int (k : ℕ) (m : Fin k → ℤ) (p : Fin k × Bool) :
    ∃ z : ℤ, ((k + 1 : ℕ) : ℝ) * polyRhs k m p = (z : ℝ) := by
  have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  rcases p with ⟨i, sgn⟩
  cases sgn
  · refine ⟨-((k + 1 : ℤ) * m i + 1), ?_⟩
    simp only [polyRhs, Bool.false_eq_true, ↓reduceIte]
    push_cast
    field_simp
  · refine ⟨(k + 1 : ℤ) * (m i + 1) - 1, ?_⟩
    simp only [polyRhs, ↓reduceIte]
    push_cast
    field_simp

/-- Dichotomy for a nonempty rational polyhedron `polySet a m`: either its implicit equalities
have rank `≤ 1` (giving a relative interior ball in a primitive hyperplane) or rank `≥ 2`
(giving two `ℤ`-linearly independent integer constraints with denominator `k + 1`). -/
private lemma polySet_dichotomy {k r : ℕ} (a : Fin k → Fin (r + 1) → ℤ)
    (m : Fin k → ℤ) (hne : (polySet a m).Nonempty) :
    (∃ (u : Fin (r + 1) → ℤ) (xStar : Fin (r + 1) → ℝ) (ε : ℝ),
      (∃ e0 : Fin (r + 1) → ℤ, dotZ u e0 = 1) ∧ 0 < ε ∧
      ∀ x : Fin (r + 1) → ℝ,
        dotR u x = dotR u xStar → (∀ j : Fin (r + 1), |x j - xStar j| < ε) → x ∈ polySet a m) ∨
    (∃ u1 u2 : Fin (r + 1) → ℤ,
      (∀ z1 z2 : ℤ, (∀ j, z1 * u1 j + z2 * u2 j = 0) → z1 = 0 ∧ z2 = 0) ∧
      (∀ x ∈ polySet a m,
        (∃ z1 : ℤ, ((k + 1 : ℕ) : ℝ) * dotR u1 x = (z1 : ℝ)) ∧
        (∃ z2 : ℤ, ((k + 1 : ℕ) : ℝ) * dotR u2 x = (z2 : ℝ)))) := by
  classical
  let Seq : Finset (Fin k × Bool) :=
    Finset.univ.filter (fun p => ∀ x ∈ polySet a m, dotR (polyVec a p) x = polyRhs k m p)
  let Slt : Finset (Fin k × Bool) :=
    Finset.univ.filter (fun p => ¬ (∀ x ∈ polySet a m, dotR (polyVec a p) x = polyRhs k m p))
  -- Construct a relative interior point xStar of polySet a m.
  obtain ⟨x0, hx0⟩ := hne
  have hlt_exists : ∀ p ∈ Slt, ∃ x ∈ polySet a m, dotR (polyVec a p) x < polyRhs k m p := by
    intro p hp
    simp only [Slt, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    push Not at hp
    obtain ⟨x, hx, hne'⟩ := hp
    exact ⟨x, hx, lt_of_le_of_ne (hx p) hne'⟩
  let xPick : Fin k × Bool → Fin (r + 1) → ℝ := fun p =>
    if hp : p ∈ Slt then (hlt_exists p hp).choose else x0
  have hxPick_mem : ∀ p : Fin k × Bool, xPick p ∈ polySet a m := by
    intro p
    simp only [xPick]
    split_ifs with hp
    · exact (hlt_exists p hp).choose_spec.1
    · exact hx0
  have hxPick_lt : ∀ p ∈ Slt, dotR (polyVec a p) (xPick p) < polyRhs k m p := by
    intro p hp
    simp only [xPick, dif_pos hp]
    exact (hlt_exists p hp).choose_spec.2
  let N : ℝ := (1 + Slt.card : ℕ)
  have hNpos : 0 < N := Nat.cast_pos.mpr (by omega)
  let xStar : Fin (r + 1) → ℝ := fun j => N⁻¹ * (x0 j + ∑ p ∈ Slt, xPick p j)
  have hdot_xStar : ∀ q : Fin k × Bool,
      dotR (polyVec a q) xStar = N⁻¹ * (dotR (polyVec a q) x0 + ∑ p ∈ Slt, dotR (polyVec a q) (xPick p)) := by
    intro q
    simp only [dotR, xStar]
    rw [mul_add, Finset.mul_sum]
    have hswap : N⁻¹ * ∑ p ∈ Slt, ∑ j : Fin (r + 1), (polyVec a q j : ℝ) * xPick p j =
        ∑ j : Fin (r + 1), N⁻¹ * ∑ p ∈ Slt, (polyVec a q j : ℝ) * xPick p j := by
      rw [Finset.sum_comm, Finset.mul_sum]
    rw [hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum]
    ring
  have hxStar_mem : xStar ∈ polySet a m := by
    intro q
    rw [hdot_xStar q]
    have hsum_le : dotR (polyVec a q) x0 + ∑ p ∈ Slt, dotR (polyVec a q) (xPick p) ≤
        N * polyRhs k m q := by
      have h1 : dotR (polyVec a q) x0 ≤ polyRhs k m q := hx0 q
      have h2 : ∑ p ∈ Slt, dotR (polyVec a q) (xPick p) ≤ ∑ _p ∈ Slt, polyRhs k m q :=
        Finset.sum_le_sum fun p _ => hxPick_mem p q
      rw [Finset.sum_const, nsmul_eq_mul] at h2
      simp only [N, Nat.cast_add, Nat.cast_one]
      linarith
    calc N⁻¹ * (dotR (polyVec a q) x0 + ∑ p ∈ Slt, dotR (polyVec a q) (xPick p))
        ≤ N⁻¹ * (N * polyRhs k m q) := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hNpos.le)
      _ = polyRhs k m q := inv_mul_cancel_left₀ hNpos.ne' _
  have hxStar_lt : ∀ q ∈ Slt, dotR (polyVec a q) xStar < polyRhs k m q := by
    intro q hq
    rw [hdot_xStar q]
    have hsum_lt : dotR (polyVec a q) x0 + ∑ p ∈ Slt, dotR (polyVec a q) (xPick p) <
        N * polyRhs k m q := by
      have h1 : dotR (polyVec a q) x0 ≤ polyRhs k m q := hx0 q
      have h2 : ∑ p ∈ Slt, dotR (polyVec a q) (xPick p) < ∑ _p ∈ Slt, polyRhs k m q :=
        Finset.sum_lt_sum (fun p _ => hxPick_mem p q) ⟨q, hq, hxPick_lt q hq⟩
      rw [Finset.sum_const, nsmul_eq_mul] at h2
      simp only [N, Nat.cast_add, Nat.cast_one]
      linarith
    calc N⁻¹ * (dotR (polyVec a q) x0 + ∑ p ∈ Slt, dotR (polyVec a q) (xPick p))
        < N⁻¹ * (N * polyRhs k m q) := mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr hNpos)
      _ = polyRhs k m q := inv_mul_cancel_left₀ hNpos.ne' _
  -- Build ε > 0 such that matching Seq and staying within ε of xStar guarantees membership.
  let M_b : ℝ := 1 + ∑ p : Fin k × Bool, ∑ j : Fin (r + 1), |(polyVec a p j : ℝ)|
  have hMb_pos : 0 < M_b := by
    have : 0 ≤ ∑ p : Fin k × Bool, ∑ j : Fin (r + 1), |(polyVec a p j : ℝ)| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have hε_exists : ∃ ε : ℝ, 0 < ε ∧ ∀ x : Fin (r + 1) → ℝ,
      (∀ p ∈ Seq, dotR (polyVec a p) x = polyRhs k m p) →
      (∀ j : Fin (r + 1), |x j - xStar j| < ε) → x ∈ polySet a m := by
    by_cases hSlt : Slt.Nonempty
    · let gap : ℝ := Slt.inf' hSlt (fun p => polyRhs k m p - dotR (polyVec a p) xStar)
      have hgap_pos : 0 < gap := by
        rw [Finset.lt_inf'_iff]
        intro p hp
        linarith [hxStar_lt p hp]
      refine ⟨gap / M_b, div_pos hgap_pos hMb_pos, fun x hxSeq hxBall p => ?_⟩
      by_cases hp : p ∈ Seq
      · exact (hxSeq p hp).le
      · have hpSlt : p ∈ Slt := by
          simp only [Seq, Slt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          exact hp
        have hdiff : dotR (polyVec a p) x - dotR (polyVec a p) xStar ≤
            (∑ j : Fin (r + 1), |(polyVec a p j : ℝ)|) * (gap / M_b) := by
          rw [← dotR_sub_right]
          calc dotR (polyVec a p) (x - xStar)
              ≤ |dotR (polyVec a p) (x - xStar)| := le_abs_self _
            _ ≤ ∑ j : Fin (r + 1), |(polyVec a p j : ℝ) * (x j - xStar j)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ = ∑ j : Fin (r + 1), |(polyVec a p j : ℝ)| * |x j - xStar j| := by
                simp_rw [abs_mul]
            _ ≤ ∑ j : Fin (r + 1), |(polyVec a p j : ℝ)| * (gap / M_b) :=
                Finset.sum_le_sum fun j _ =>
                  mul_le_mul_of_nonneg_left (hxBall j).le (abs_nonneg _)
            _ = (∑ j : Fin (r + 1), |(polyVec a p j : ℝ)|) * (gap / M_b) := by
                rw [← Finset.sum_mul]
        have hnorm_lt : ∑ j : Fin (r + 1), |(polyVec a p j : ℝ)| < M_b := by
          have hle : ∑ j : Fin (r + 1), |(polyVec a p j : ℝ)| ≤
              ∑ q : Fin k × Bool, ∑ j : Fin (r + 1), |(polyVec a q j : ℝ)| :=
            Finset.single_le_sum (f := fun q : Fin k × Bool => ∑ j : Fin (r + 1), |(polyVec a q j : ℝ)|)
              (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ p)
          linarith
        have hstrict : (∑ j : Fin (r + 1), |(polyVec a p j : ℝ)|) * (gap / M_b) < gap := by
          calc (∑ j : Fin (r + 1), |(polyVec a p j : ℝ)|) * (gap / M_b)
              < M_b * (gap / M_b) := mul_lt_mul_of_pos_right hnorm_lt (div_pos hgap_pos hMb_pos)
            _ = gap := mul_div_cancel₀ gap hMb_pos.ne'
        have hgap_le : gap ≤ polyRhs k m p - dotR (polyVec a p) xStar := Finset.inf'_le _ hpSlt
        linarith
    · refine ⟨1, one_pos, fun x hxSeq _ p => ?_⟩
      have hp : p ∈ Seq := by
        by_contra hnot
        exact hSlt ⟨p, by
          simp only [Seq, Slt, Finset.mem_filter, Finset.mem_univ, true_and] at hnot ⊢
          exact hnot⟩
      exact (hxSeq p hp).le
  obtain ⟨ε, hε, hball⟩ := hε_exists
  -- Now inspect the ℚ-span W of {polyVec a p | p ∈ Seq}.
  let toQ : (Fin (r + 1) → ℤ) → (Fin (r + 1) → ℚ) := fun u j => (u j : ℚ)
  let W : Submodule ℚ (Fin (r + 1) → ℚ) := Submodule.span ℚ (toQ '' (Seq.image (polyVec a) : Set _))
  by_cases hdim : Module.finrank ℚ W ≤ 1
  · left
    by_cases hWbot : W = ⊥
    · let u : Fin (r + 1) → ℤ := Pi.single 0 1
      refine ⟨u, xStar, ε, ⟨u, by simp [u, dotZ, Pi.single_apply]⟩, hε, fun x _ hxBall => ?_⟩
      refine hball x (fun p hp => ?_) hxBall
      have hmemW : toQ (polyVec a p) ∈ W :=
        Submodule.subset_span ⟨polyVec a p, Finset.mem_image_of_mem _ hp, rfl⟩
      rw [hWbot, Submodule.mem_bot] at hmemW
      have hp0 : polyVec a p = 0 := by
        ext j
        have := congr_fun hmemW j
        exact Int.cast_eq_zero.mp this
      have hxs : dotR (polyVec a p) xStar = polyRhs k m p := by
        simp only [Seq, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact hp xStar hxStar_mem
      rw [← hxs, hp0]
      simp [dotR]
    · -- W ≠ ⊥ and finrank ℚ W ≤ 1, so W is 1-dimensional spanned by a primitive vector u.
      have hne_bot : ∃ w ∈ W, w ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hWbot
        rw [eq_bot_iff]
        intro w hw
        exact (Submodule.mem_bot ℚ).mpr (hall w hw)
      obtain ⟨w, hwW, hw0⟩ := hne_bot
      let D : ℕ := ∏ j : Fin (r + 1), (w j).den
      have hDpos : 0 < D := Finset.prod_pos fun j _ => (w j).pos
      let u0 : Fin (r + 1) → ℤ := fun j => ((D / (w j).den : ℕ) : ℤ) * (w j).num
      have hu0_eq : toQ u0 = (D : ℚ) • w := by
        ext j
        simp only [toQ, Pi.smul_apply, smul_eq_mul]
        have hdvd : (w j).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
        have hmul : ((D / (w j).den : ℕ) : ℚ) * ((w j).den : ℚ) = (D : ℚ) := by
          exact_mod_cast Nat.div_mul_cancel hdvd
        calc (u0 j : ℚ)
            = ((D / (w j).den : ℕ) : ℚ) * ((w j).num : ℚ) := by
                dsimp only [u0]; rw [Int.cast_mul, Int.cast_natCast]
          _ = ((D / (w j).den : ℕ) : ℚ) * (w j * ((w j).den : ℚ)) := by
              rw [Rat.mul_den_eq_num]
          _ = (((D / (w j).den : ℕ) : ℚ) * ((w j).den : ℚ)) * w j := by ring
          _ = (D : ℚ) * w j := by rw [hmul]
      have hu0_ne : u0 ≠ 0 := by
        intro h0
        have h1 : toQ u0 = 0 := by ext j; simp [toQ, h0]
        rw [hu0_eq] at h1
        have hDne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hDpos.ne'
        exact hw0 ((smul_eq_zero.mp h1).resolve_left hDne)
      obtain ⟨g, u, hgpos, hu_mul, hprim⟩ := exists_primitive_multiple u0 hu0_ne
      have hu_ne : toQ u ≠ 0 := by
        intro h0
        apply hu0_ne
        ext j
        have hj := congr_fun h0 j
        have huj : u j = 0 := Int.cast_eq_zero.mp hj
        rw [hu_mul j, huj, mul_zero]
        rfl
      have hu_memW : toQ u ∈ W := by
        have h1 : toQ u0 = (g : ℚ) • toQ u := by
          ext j
          simp [toQ, hu_mul j]
        have hu_eq : toQ u = ((g : ℚ)⁻¹ * (D : ℚ)) • w := by
          have hgne : (g : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hgpos.ne'
          calc toQ u = (g : ℚ)⁻¹ • ((g : ℚ) • toQ u) := by rw [inv_smul_smul₀ hgne]
            _ = (g : ℚ)⁻¹ • ((D : ℚ) • w) := by rw [← h1, hu0_eq]
            _ = ((g : ℚ)⁻¹ * (D : ℚ)) • w := by rw [smul_smul]
        rw [hu_eq]
        exact W.smul_mem _ hwW
      have hspan_eq : Submodule.span ℚ {toQ u} = W := by
        have hle : Submodule.span ℚ {toQ u} ≤ W :=
          Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu_memW)
        have hfr1 : Module.finrank ℚ (Submodule.span ℚ {toQ u}) = 1 := finrank_span_singleton hu_ne
        have hfr_le : Module.finrank ℚ (Submodule.span ℚ {toQ u}) ≤ Module.finrank ℚ W :=
          Submodule.finrank_mono hle
        exact Submodule.eq_of_le_of_finrank_eq hle (by omega)
      refine ⟨u, xStar, ε, hprim, hε, fun x hxu hxBall => ?_⟩
      refine hball x (fun p hp => ?_) hxBall
      have hmem : toQ (polyVec a p) ∈ Submodule.span ℚ {toQ u} := by
        rw [hspan_eq]
        exact Submodule.subset_span ⟨polyVec a p, Finset.mem_image_of_mem _ hp, rfl⟩
      rw [Submodule.mem_span_singleton] at hmem
      obtain ⟨c, hc⟩ := hmem
      have hbpR : ∀ j : Fin (r + 1), (polyVec a p j : ℝ) = (c : ℝ) * (u j : ℝ) := by
        intro j
        have hj := congr_fun hc j
        simp only [toQ, Pi.smul_apply, smul_eq_mul] at hj
        exact_mod_cast hj.symm
      have hdot_eq : ∀ y : Fin (r + 1) → ℝ, dotR (polyVec a p) y = (c : ℝ) * dotR u y := by
        intro y
        simp only [dotR, hbpR, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hxs : dotR (polyVec a p) xStar = polyRhs k m p := by
        simp only [Seq, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact hp xStar hxStar_mem
      rw [hdot_eq x, hxu, ← hdot_eq xStar, hxs]
  · right
    have hdim2 : 2 ≤ Module.finrank ℚ W := by omega
    have hp1_exists : ∃ p1 ∈ Seq, polyVec a p1 ≠ 0 := by
      by_contra hall
      push Not at hall
      have hWbot : W = ⊥ := by
        rw [eq_bot_iff, Submodule.span_le]
        rintro _ ⟨v, hv, rfl⟩
        rcases Finset.mem_image.mp hv with ⟨p, hp, rfl⟩
        ext j
        simp [toQ, hall p hp]
      rw [hWbot, finrank_bot] at hdim2
      omega
    obtain ⟨p1, hp1_mem, hp1_ne⟩ := hp1_exists
    have hp1Q_ne : toQ (polyVec a p1) ≠ 0 := by
      intro h0
      apply hp1_ne
      ext j
      exact Int.cast_eq_zero.mp (congr_fun h0 j)
    have hp2_exists : ∃ p2 ∈ Seq, toQ (polyVec a p2) ∉ Submodule.span ℚ {toQ (polyVec a p1)} := by
      by_contra hall
      push Not at hall
      have hle : W ≤ Submodule.span ℚ {toQ (polyVec a p1)} := by
        rw [Submodule.span_le]
        rintro _ ⟨v, hv, rfl⟩
        rcases Finset.mem_image.mp hv with ⟨p, hp, rfl⟩
        exact hall p hp
      have hfr := Submodule.finrank_mono hle
      rw [finrank_span_singleton hp1Q_ne] at hfr
      omega
    obtain ⟨p2, hp2_mem, hp2_not⟩ := hp2_exists
    refine ⟨polyVec a p1, polyVec a p2, ?_, ?_⟩
    · intro z1 z2 hz
      by_cases hz2 : z2 = 0
      · subst hz2
        have hz1 : z1 = 0 := by
          obtain ⟨j, hj⟩ := Function.ne_iff.mp hp1_ne
          have hzj := hz j
          simp only [zero_mul, add_zero] at hzj
          exact (mul_eq_zero.mp hzj).resolve_right hj
        exact ⟨hz1, rfl⟩
      · exfalso
        apply hp2_not
        rw [Submodule.mem_span_singleton]
        refine ⟨-(z1 : ℚ) / (z2 : ℚ), ?_⟩
        ext j
        have hzj : (z1 : ℚ) * (polyVec a p1 j : ℚ) + (z2 : ℚ) * (polyVec a p2 j : ℚ) = 0 := by
          exact_mod_cast hz j
        have hz2Q : (z2 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hz2
        simp only [toQ, Pi.smul_apply, smul_eq_mul]
        field_simp [hz2Q]
        linarith
    · intro x hx
      have h1 : dotR (polyVec a p1) x = polyRhs k m p1 := by
        simp only [Seq, Finset.mem_filter, Finset.mem_univ, true_and] at hp1_mem
        exact hp1_mem x hx
      have h2 : dotR (polyVec a p2) x = polyRhs k m p2 := by
        simp only [Seq, Finset.mem_filter, Finset.mem_univ, true_and] at hp2_mem
        exact hp2_mem x hx
      rw [h1, h2]
      exact ⟨polyRhs_mul_int k m p1, polyRhs_mul_int k m p2⟩

/-- Rational approximation of `β` by an integer vector `c0` preserving positivity, distinctness,
and non-vanishing on finitely many extra linear forms. -/
private lemma exists_good_c0 {k d : ℕ} {α : Type*}
    (β : Fin d → ℝ) (a : Fin k → Fin d → ℤ)
    (ha_pos : ∀ i : Fin k, 0 < dotR (a i) β)
    (ha_inj : ∀ i1 i2 : Fin k, i1 ≠ i2 → dotR (a i1) β ≠ dotR (a i2) β)
    (S : Finset α) (u1 : α → Fin d → ℤ)
    (hu1_ne : ∀ m ∈ S, dotR (u1 m) β ≠ 0) :
    ∃ c0 : Fin d → ℤ,
      (∀ i : Fin k, 0 < dotZ (a i) c0) ∧
      (∀ i1 i2 : Fin k, i1 ≠ i2 → dotZ (a i1) c0 ≠ dotZ (a i2) c0) ∧
      (∀ m ∈ S, dotZ (u1 m) c0 ≠ 0) := by
  classical
  let vecs : Finset (Fin d → ℤ) :=
    (Finset.univ.image a) ∪
    ((Finset.univ.offDiag).image (fun p : Fin k × Fin k => a p.1 - a p.2)) ∪
    (S.image u1)
  have hvecs_ne : ∀ w ∈ vecs, dotR w β ≠ 0 := by
    intro w hw
    simp only [vecs, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_offDiag] at hw
    rcases hw with (⟨i, rfl⟩ | ⟨⟨i1, i2⟩, hne, rfl⟩) | ⟨m, hm, rfl⟩
    · exact (ha_pos i).ne'
    · have hsub : dotR (a i1 - a i2) β = dotR (a i1) β - dotR (a i2) β := by
        simp only [dotR, Pi.sub_apply, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
      rw [hsub]
      exact sub_ne_zero.mpr (ha_inj i1 i2 hne)
    · exact hu1_ne m hm
  by_cases hv : vecs.Nonempty
  · let gap : ℝ := vecs.inf' hv (fun w => |dotR w β|)
    have hgap_pos : 0 < gap := by
      rw [Finset.lt_inf'_iff]
      intro w hw
      exact abs_pos.mpr (hvecs_ne w hw)
    let normMax : ℝ := 1 + vecs.sup' hv (fun w => ∑ j : Fin d, |(w j : ℝ)|)
    have hnormMax_pos : 0 < normMax := by
      have ⟨w0, hw0⟩ := hv
      have hnn : 0 ≤ vecs.sup' hv (fun w => ∑ j : Fin d, |(w j : ℝ)|) :=
        le_trans (Finset.sum_nonneg fun _ _ => abs_nonneg _)
          (Finset.le_sup' (f := fun w : Fin d → ℤ => ∑ j : Fin d, |(w j : ℝ)|) hw0)
      linarith
    let δ : ℝ := gap / normMax
    have hδ_pos : 0 < δ := div_pos hgap_pos hnormMax_pos
    have hq_exists : ∀ j : Fin d, ∃ q : ℚ, |(q : ℝ) - β j| < δ := by
      intro j
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show β j - δ < β j + δ by linarith)
      exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
    choose q hq using hq_exists
    let L : ℕ := ∏ j : Fin d, (q j).den
    have hLpos : 0 < L := Finset.prod_pos fun j _ => (q j).pos
    let c0 : Fin d → ℤ := fun j => ((L / (q j).den : ℕ) : ℤ) * (q j).num
    have hc0_eq : ∀ j : Fin d, (c0 j : ℝ) = (L : ℝ) * (q j : ℝ) := by
      intro j
      have hdvd : (q j).den ∣ L := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
      have hmul : ((L / (q j).den : ℕ) : ℚ) * ((q j).den : ℚ) = (L : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      have hqeq : (c0 j : ℚ) = (L : ℚ) * q j := by
        calc (c0 j : ℚ)
            = ((L / (q j).den : ℕ) : ℚ) * ((q j).num : ℚ) := by
                dsimp only [c0]; rw [Int.cast_mul, Int.cast_natCast]
          _ = ((L / (q j).den : ℕ) : ℚ) * (q j * ((q j).den : ℚ)) := by
              rw [Rat.mul_den_eq_num]
          _ = (((L / (q j).den : ℕ) : ℚ) * ((q j).den : ℚ)) * q j := by ring
          _ = (L : ℚ) * q j := by rw [hmul]
      exact_mod_cast hqeq
    have hdot_close : ∀ w ∈ vecs, |dotR w (fun j => (q j : ℝ)) - dotR w β| < |dotR w β| := by
      intro w hw
      have hdiff : |dotR w (fun j => (q j : ℝ)) - dotR w β| ≤
          (∑ j : Fin d, |(w j : ℝ)|) * δ := by
        rw [← dotR_sub_right]
        calc |dotR w ((fun j => (q j : ℝ)) - β)|
            ≤ ∑ j : Fin d, |(w j : ℝ) * ((q j : ℝ) - β j)| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j : Fin d, |(w j : ℝ)| * |(q j : ℝ) - β j| := by simp_rw [abs_mul]
          _ ≤ ∑ j : Fin d, |(w j : ℝ)| * δ :=
              Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hq j).le (abs_nonneg _)
          _ = (∑ j : Fin d, |(w j : ℝ)|) * δ := by rw [← Finset.sum_mul]
      have hnorm_lt : ∑ j : Fin d, |(w j : ℝ)| < normMax := by
        have hle := Finset.le_sup' (f := fun w : Fin d → ℤ => ∑ j : Fin d, |(w j : ℝ)|) hw
        linarith
      have hgap_le : gap ≤ |dotR w β| := Finset.inf'_le _ hw
      calc |dotR w (fun j => (q j : ℝ)) - dotR w β|
          ≤ (∑ j : Fin d, |(w j : ℝ)|) * δ := hdiff
        _ < normMax * δ := mul_lt_mul_of_pos_right hnorm_lt hδ_pos
        _ = gap := mul_div_cancel₀ gap hnormMax_pos.ne'
        _ ≤ |dotR w β| := hgap_le
    have hdotZ_eq : ∀ w : Fin d → ℤ, (dotZ w c0 : ℝ) = (L : ℝ) * dotR w (fun j => (q j : ℝ)) := by
      intro w
      rw [← dotR_intCast, dotR, dotR, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hc0_eq j]
      ring
    refine ⟨c0, ?_, ?_, ?_⟩
    · intro i
      have hmem : a i ∈ vecs := by
        simp [vecs]
      have hcl := hdot_close (a i) hmem
      have hpos_i := ha_pos i
      rw [abs_of_pos hpos_i] at hcl
      have hqpos : 0 < dotR (a i) (fun j => (q j : ℝ)) := by
        have := (abs_lt.mp hcl).1
        linarith
      have hRpos : (0 : ℝ) < (dotZ (a i) c0 : ℝ) := by
        rw [hdotZ_eq]
        exact mul_pos (Nat.cast_pos.mpr hLpos) hqpos
      exact_mod_cast hRpos
    · intro i1 i2 hne
      have hmem : a i1 - a i2 ∈ vecs := by
        simp only [vecs, Finset.mem_union, Finset.mem_image, Finset.mem_offDiag, Finset.mem_univ,
          true_and]
        exact Or.inl (Or.inr ⟨(i1, i2), hne, rfl⟩)
      have hcl := hdot_close (a i1 - a i2) hmem
      have hqne : dotR (a i1 - a i2) (fun j => (q j : ℝ)) ≠ 0 := by
        intro h0
        rw [h0, zero_sub, abs_neg] at hcl
        exact lt_irrefl _ hcl
      have hZne : dotZ (a i1 - a i2) c0 ≠ 0 := by
        intro h0
        have h1 : (dotZ (a i1 - a i2) c0 : ℝ) = 0 := by exact_mod_cast h0
        rw [hdotZ_eq] at h1
        exact hqne ((mul_eq_zero.mp h1).resolve_left (Nat.cast_ne_zero.mpr hLpos.ne'))
      rw [dotZ_sub_left] at hZne
      exact sub_ne_zero.mp hZne
    · intro m hm
      have hmem : u1 m ∈ vecs := by
        simp only [vecs, Finset.mem_union, Finset.mem_image]
        exact Or.inr ⟨m, hm, rfl⟩
      have hcl := hdot_close (u1 m) hmem
      have hqne : dotR (u1 m) (fun j => (q j : ℝ)) ≠ 0 := by
        intro h0
        rw [h0, zero_sub, abs_neg] at hcl
        exact lt_irrefl _ hcl
      intro h0
      have h1 : (dotZ (u1 m) c0 : ℝ) = 0 := by exact_mod_cast h0
      rw [hdotZ_eq] at h1
      exact hqne ((mul_eq_zero.mp h1).resolve_left (Nat.cast_ne_zero.mpr hLpos.ne'))
  · refine ⟨0, ?_, ?_, ?_⟩
    · intro i
      exact absurd ⟨a i, by simp [vecs]⟩ hv
    · intro i1 i2 _
      exact absurd ⟨a i1, by simp [vecs]⟩ hv
    · intro m hm
      exact absurd ⟨u1 m, by simp only [vecs, Finset.mem_union, Finset.mem_image]; exact Or.inr ⟨m, hm, rfl⟩⟩ hv

end MainProof

end LRCRealReduction

theorem solution(k : ℕ) (h : LRC k) (v : Fin k → ℝ)
    (hpos : ∀ i, 0 < v i) (hinj : Function.Injective v) :
    ∃ t : ℝ, ∀ i, (1 : ℝ) / (k + 1 : ℝ) ≤ distToNearestInt (t * v i) := by
  classical
  open LRCRealReduction in
  by_cases hk0 : k = 0
  · subst hk0
    exact ⟨0, fun i => i.elim0⟩
  have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
  let i0 : Fin k := ⟨0, hk_pos⟩
  -- Step 1: Express `v` as integer linear combinations of a ℚ-linearly independent family `β`.
  let V : Submodule ℚ ℝ := Submodule.span ℚ (Set.range v)
  have : FiniteDimensional ℚ V := FiniteDimensional.span_of_finite ℚ (Set.finite_range v)
  let d : ℕ := Module.finrank ℚ V
  have hd_pos : 0 < d := by
    have hmem : v i0 ∈ V := Submodule.subset_span ⟨i0, rfl⟩
    have hne : (⟨v i0, hmem⟩ : V) ≠ 0 := by
      intro h0
      have : v i0 = 0 := congr_arg Subtype.val h0
      linarith [hpos i0]
    have : Nontrivial V := ⟨⟨⟨v i0, hmem⟩, 0, hne⟩⟩
    exact Module.finrank_pos
  obtain ⟨r, hr⟩ : ∃ r : ℕ, d = r + 1 := Nat.exists_eq_succ_of_ne_zero hd_pos.ne'
  let bV : Module.Basis (Fin d) ℚ V := Module.finBasis ℚ V
  let b : Module.Basis (Fin (r + 1)) ℚ V := bV.reindex (finCongr hr)
  let bR : Fin (r + 1) → ℝ := fun j => (b j : ℝ)
  let qCoeff : Fin k → Fin (r + 1) → ℚ := fun i j =>
    b.repr ⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩ j
  have hv_q : ∀ i : Fin k, v i = ∑ j : Fin (r + 1), (qCoeff i j : ℝ) * bR j := by
    intro i
    have hsum := b.sum_repr ⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩
    have hval := congr_arg Subtype.val hsum
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Rat.smul_def] at hval
    exact hval.symm
  let D : ℕ := ∏ i : Fin k, ∏ j : Fin (r + 1), (qCoeff i j).den
  have hDpos : 0 < D := Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => (qCoeff i j).pos
  let β : Fin (r + 1) → ℝ := fun j => bR j / (D : ℝ)
  let a : Fin k → Fin (r + 1) → ℤ := fun i j =>
    ((D / (qCoeff i j).den : ℕ) : ℤ) * (qCoeff i j).num
  have hβ_indep : ∀ c : Fin (r + 1) → ℤ, dotR c β = 0 → c = 0 := by
    intro c hc
    have h1 : ∑ j : Fin (r + 1), (c j : ℚ) • b j = (0 : V) := by
      apply Subtype.ext
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Rat.smul_def,
        Submodule.coe_zero]
      have hDne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hDpos.ne'
      have hmul : (D : ℝ) * dotR c β = ∑ j : Fin (r + 1), ((c j : ℚ) : ℝ) * bR j := by
        simp only [dotR, β, Finset.mul_sum, Rat.cast_intCast]
        refine Finset.sum_congr rfl fun j _ => ?_
        field_simp [hDne]
      rw [← hmul, hc, mul_zero]
    have hli := linearIndependent_iff'.mp b.linearIndependent Finset.univ (fun j => (c j : ℚ)) h1
    ext j
    exact Int.cast_eq_zero.mp (hli j (Finset.mem_univ j))
  have haβ : ∀ i : Fin k, dotR (a i) β = v i := by
    intro i
    rw [hv_q i]
    simp only [dotR, β]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hdvd : (qCoeff i j).den ∣ D :=
      dvd_trans (Finset.dvd_prod_of_mem (fun j' => (qCoeff i j').den) (Finset.mem_univ j))
        (Finset.dvd_prod_of_mem (fun i' => ∏ j', (qCoeff i' j').den) (Finset.mem_univ i))
    have hmul : ((D / (qCoeff i j).den : ℕ) : ℚ) * ((qCoeff i j).den : ℚ) = (D : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    have haq : (a i j : ℚ) = (D : ℚ) * qCoeff i j := by
      calc (a i j : ℚ)
          = ((D / (qCoeff i j).den : ℕ) : ℚ) * ((qCoeff i j).num : ℚ) := by
              dsimp only [a]; rw [Int.cast_mul, Int.cast_natCast]
        _ = ((D / (qCoeff i j).den : ℕ) : ℚ) * (qCoeff i j * ((qCoeff i j).den : ℚ)) := by
            rw [Rat.mul_den_eq_num]
        _ = (((D / (qCoeff i j).den : ℕ) : ℚ) * ((qCoeff i j).den : ℚ)) * qCoeff i j := by ring
        _ = (D : ℚ) * qCoeff i j := by rw [hmul]
    have haR : (a i j : ℝ) = (D : ℝ) * (qCoeff i j : ℝ) := by exact_mod_cast haq
    have hDne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hDpos.ne'
    rw [haR]
    field_simp [hDne]
  -- Step 2: Finite polyhedron cover M_nonempty of the lonely set on [0, 1]^(r+1).
  let B : Fin k → ℕ := fun i => ∑ j : Fin (r + 1), (a i j).natAbs
  let M_box : Finset (Fin k → ℤ) :=
    Fintype.piFinset (fun i : Fin k => Finset.Icc (-(B i : ℤ) - 1) (B i : ℤ))
  let M_nonempty : Finset (Fin k → ℤ) := M_box.filter (fun m => (polySet a m).Nonempty)
  have hk1_pos : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
  have hcover : ∀ x : Fin (r + 1) → ℝ,
      (∀ i : Fin k, 1 / (k + 1 : ℝ) ≤ distToNearestInt (dotR (a i) x)) →
      ∃ m ∈ M_nonempty, ∃ n : Fin (r + 1) → ℤ, (fun j => x j - (n j : ℝ)) ∈ polySet a m := by
    intro x hx
    let n : Fin (r + 1) → ℤ := fun j => ⌊x j⌋
    let x' : Fin (r + 1) → ℝ := fun j => x j - (n j : ℝ)
    have hx'_unit : ∀ j : Fin (r + 1), 0 ≤ x' j ∧ x' j ≤ 1 := fun j => by
      have h1 : x' j = Int.fract (x j) := rfl
      rw [h1]
      exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    have hx'_dist : ∀ i : Fin k, 1 / (k + 1 : ℝ) ≤ distToNearestInt (dotR (a i) x') := by
      intro i
      have heq : dotR (a i) x' = dotR (a i) x - (dotZ (a i) n : ℝ) := by
        change dotR (a i) (x - fun j => (n j : ℝ)) = _
        rw [dotR_sub_right, dotR_intCast]
      rw [heq, distToNearestInt_sub_int]
      exact hx i
    let m : Fin k → ℤ := fun i => ⌊dotR (a i) x'⌋
    have hx'_mem : x' ∈ polySet a m := by
      rw [mem_polySet_iff]
      intro i
      have hdi := hx'_dist i
      unfold distToNearestInt at hdi
      have h1 : 1 / (k + 1 : ℝ) ≤ Int.fract (dotR (a i) x') := le_trans hdi (min_le_left _ _)
      have h2 : 1 / (k + 1 : ℝ) ≤ 1 - Int.fract (dotR (a i) x') := le_trans hdi (min_le_right _ _)
      rw [Int.fract] at h1 h2
      exact ⟨by linarith, by linarith⟩
    have hm_box : m ∈ M_box := by
      rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_Icc]
      have habs : |dotR (a i) x'| ≤ (B i : ℝ) := by
        calc |dotR (a i) x'|
            ≤ ∑ j : Fin (r + 1), |(a i j : ℝ) * x' j| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j : Fin (r + 1), |(a i j : ℝ)| * |x' j| := by simp_rw [abs_mul]
          _ ≤ ∑ j : Fin (r + 1), |(a i j : ℝ)| * 1 := by
              refine Finset.sum_le_sum fun j _ =>
                mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              rw [abs_of_nonneg (hx'_unit j).1]
              exact (hx'_unit j).2
          _ = (B i : ℝ) := by
              simp only [B, mul_one, Nat.cast_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      have hbounds := (mem_polySet_iff a m x').mp hx'_mem i
      have hup : (m i : ℝ) < (B i : ℝ) := by linarith [(abs_le.mp habs).2]
      have hlo : -(B i : ℝ) - 1 < (m i : ℝ) := by linarith [(abs_le.mp habs).1]
      have hupZ : m i ≤ (B i : ℤ) := by
        have : (m i : ℝ) ≤ (B i : ℝ) := hup.le
        exact_mod_cast this
      have hloZ : -(B i : ℤ) - 1 ≤ m i := by
        have : ((-(B i : ℤ) - 1 : ℤ) : ℝ) ≤ (m i : ℝ) := by push_cast; linarith
        exact_mod_cast this
      exact ⟨hloZ, hupZ⟩
    exact ⟨m, Finset.mem_filter.mpr ⟨hm_box, ⟨x', hx'_mem⟩⟩, n, hx'_mem⟩
  -- Step 3: Dichotomy across M_nonempty.
  by_cases hbranch : ∃ m ∈ M_nonempty,
      ∃ (u : Fin (r + 1) → ℤ) (xStar : Fin (r + 1) → ℝ) (ε : ℝ),
        (∃ e0 : Fin (r + 1) → ℤ, dotZ u e0 = 1) ∧ 0 < ε ∧
        ∀ x : Fin (r + 1) → ℝ,
          dotR u x = dotR u xStar → (∀ j : Fin (r + 1), |x j - xStar j| < ε) → x ∈ polySet a m
  · -- Branch 1: Some polyhedron has rank ≤ 1 -> Kronecker hits its relative interior!
    obtain ⟨m, _, u, xStar, ε, hprim, hε, hP⟩ := hbranch
    obtain ⟨t, n, htn⟩ := solve_of_rank_le_one hβ_indep u hprim xStar hε hP
    refine ⟨t, fun i => ?_⟩
    have hmem := (mem_polySet_iff a m _).mp htn i
    have hdot_eq : dotR (a i) (fun j => t * β j - (n j : ℝ)) = t * v i - (dotZ (a i) n : ℝ) := by
      change dotR (a i) (t • β - fun j => (n j : ℝ)) = _
      rw [dotR_sub_right, dotR_smul_right, dotR_intCast, haβ i]
    rw [hdot_eq] at hmem
    have hdist : 1 / (k + 1 : ℝ) ≤ distToNearestInt (t * v i - (dotZ (a i) n : ℝ)) :=
      (distToNearestInt_ge_iff hk1_pos).mpr ⟨m i, hmem⟩
    rwa [distToNearestInt_sub_int] at hdist
  · -- Branch 2: Every m ∈ M_nonempty has rank ≥ 2 -> construct integer speeds contradicting LRC k!
    exfalso
    have hrank2 : ∀ m ∈ M_nonempty,
        ∃ u1 u2 : Fin (r + 1) → ℤ,
          (∀ z1 z2 : ℤ, (∀ j, z1 * u1 j + z2 * u2 j = 0) → z1 = 0 ∧ z2 = 0) ∧
          (∀ x ∈ polySet a m,
            (∃ z1 : ℤ, ((k + 1 : ℕ) : ℝ) * dotR u1 x = (z1 : ℝ)) ∧
            (∃ z2 : ℤ, ((k + 1 : ℕ) : ℝ) * dotR u2 x = (z2 : ℝ))) := by
      intro m hm
      have hne : (polySet a m).Nonempty := (Finset.mem_filter.mp hm).2
      rcases polySet_dichotomy a m hne with h1 | h2
      · exact absurd ⟨m, hm, h1⟩ hbranch
      · exact h2
    let u1 : (Fin k → ℤ) → Fin (r + 1) → ℤ := fun m =>
      if hm : m ∈ M_nonempty then (hrank2 m hm).choose else 0
    let u2 : (Fin k → ℤ) → Fin (r + 1) → ℤ := fun m =>
      if hm : m ∈ M_nonempty then (hrank2 m hm).choose_spec.choose else 0
    have hu_indep : ∀ m ∈ M_nonempty,
        ∀ z1 z2 : ℤ, (∀ j, z1 * u1 m j + z2 * u2 m j = 0) → z1 = 0 ∧ z2 = 0 := by
      intro m hm
      simp only [u1, u2, dif_pos hm]
      exact (hrank2 m hm).choose_spec.choose_spec.1
    have hu_int : ∀ m ∈ M_nonempty, ∀ x ∈ polySet a m,
        (∃ z1 : ℤ, ((k + 1 : ℕ) : ℝ) * dotR (u1 m) x = (z1 : ℝ)) ∧
        (∃ z2 : ℤ, ((k + 1 : ℕ) : ℝ) * dotR (u2 m) x = (z2 : ℝ)) := by
      intro m hm
      simp only [u1, u2, dif_pos hm]
      exact (hrank2 m hm).choose_spec.choose_spec.2
    have hu1_β : ∀ m ∈ M_nonempty, dotR (u1 m) β ≠ 0 := by
      intro m hm h0
      have hu1_0 : u1 m = 0 := hβ_indep (u1 m) h0
      have h10 := hu_indep m hm 1 0 (fun j => by simp [hu1_0])
      omega
    obtain ⟨c0, hc0_pos, hc0_inj, hc0_u1⟩ := exists_good_c0 β a
      (fun i => by rw [haβ i]; exact hpos i)
      (fun i1 i2 hne => by rw [haβ i1, haβ i2]; exact fun heq => hne (hinj heq))
      M_nonempty u1 hu1_β
    let vvec : (Fin k → ℤ) → Fin (r + 1) → ℤ := fun m j =>
      dotZ (u2 m) c0 * u1 m j - dotZ (u1 m) c0 * u2 m j
    have hvvec_c0 : ∀ m, dotZ (vvec m) c0 = 0 := by
      intro m
      have h1 : ∑ j : Fin (r + 1), dotZ (u2 m) c0 * u1 m j * c0 j =
          dotZ (u2 m) c0 * dotZ (u1 m) c0 := by
        simp only [dotZ, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      have h2 : ∑ j : Fin (r + 1), dotZ (u1 m) c0 * u2 m j * c0 j =
          dotZ (u1 m) c0 * dotZ (u2 m) c0 := by
        simp only [dotZ, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      change ∑ j : Fin (r + 1), (dotZ (u2 m) c0 * u1 m j - dotZ (u1 m) c0 * u2 m j) * c0 j = 0
      simp only [sub_mul, Finset.sum_sub_distrib]
      rw [h1, h2]
      ring
    have hsingle_w : ∀ m ∈ M_nonempty, ∃ w : Fin (r + 1) → ℤ,
        dotZ (a i0) w = 0 ∧ dotZ (vvec m) w ≠ 0 := by
      intro m hm
      have hv_ne : vvec m ≠ 0 := by
        intro h0
        have hli := hu_indep m hm (dotZ (u2 m) c0) (-dotZ (u1 m) c0) (fun j => by
          have hj := congr_fun h0 j
          simp only [vvec, Pi.zero_apply] at hj
          linarith)
        exact hc0_u1 m hm (by omega)
      obtain ⟨j0, hj0⟩ := Function.ne_iff.mp hv_ne
      let e : Fin (r + 1) → ℤ := Pi.single j0 1
      let wm : Fin (r + 1) → ℤ := dotZ (a i0) c0 • e - dotZ (a i0) e • c0
      refine ⟨wm, ?_, ?_⟩
      · have hsub : wm = dotZ (a i0) c0 • e + (-dotZ (a i0) e) • c0 := by
          ext j; simp [wm]; ring
        rw [hsub, dotZ_add_right, dotZ_smul_right, dotZ_smul_right]
        ring
      · have hsub : wm = dotZ (a i0) c0 • e + (-dotZ (a i0) e) • c0 := by
          ext j; simp [wm]; ring
        rw [hsub, dotZ_add_right, dotZ_smul_right, dotZ_smul_right, hvvec_c0 m, mul_zero, add_zero]
        have hde : dotZ (vvec m) e = vvec m j0 := by
          simp [dotZ, e, Pi.single_apply]
        rw [hde]
        exact mul_ne_zero (hc0_pos i0).ne' hj0
    obtain ⟨w, hwa0, hw_ne⟩ := exists_common_nonzero_on_hyperplane (a i0) M_nonempty vvec hsingle_w
    let R : ℤ := ∏ m ∈ M_nonempty, ((dotZ (vvec m) w).natAbs : ℤ)
    have hRpos : 0 < R := Finset.prod_pos fun m hm =>
      Nat.cast_pos.mpr (Int.natAbs_pos.mpr (hw_ne m hm))
    have hRdvd : ∀ m ∈ M_nonempty, dotZ (vvec m) w ∣ R := by
      intro m hm
      have h1 : ((dotZ (vvec m) w).natAbs : ℤ) ∣ R := Finset.dvd_prod_of_mem _ hm
      exact dvd_trans (Int.dvd_natAbs_self) h1
    let M : ℤ := 1 + 2 * ∑ i : Fin k, ((dotZ (a i) w).natAbs : ℤ)
    have hM_bound : ∀ i : Fin k, 2 * |dotZ (a i) w| < M := by
      intro i
      have hle : ((dotZ (a i) w).natAbs : ℤ) ≤ ∑ i' : Fin k, ((dotZ (a i') w).natAbs : ℤ) :=
        Finset.single_le_sum (fun _ _ => Int.natCast_nonneg _) (Finset.mem_univ i)
      have habs : |dotZ (a i) w| = ((dotZ (a i) w).natAbs : ℤ) := (Int.natCast_natAbs _).symm
      omega
    have hMpos : 0 < M := by
      have hnn : 0 ≤ ∑ i : Fin k, ((dotZ (a i) w).natAbs : ℤ) :=
        Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
      omega
    let C_scale : ℤ := M * (k + 1 : ℤ) * R
    have hC_ge : M ≤ C_scale := by
      have hk1Z : (1 : ℤ) ≤ (k + 1 : ℤ) := by omega
      have h1 : (1 : ℤ) ≤ (k + 1 : ℤ) * R := by nlinarith
      nlinarith
    let c : Fin (r + 1) → ℤ := C_scale • c0 + w
    have hc_pos : ∀ i : Fin k, 0 < dotZ (a i) c := by
      intro i
      rw [dotZ_add_right, dotZ_smul_right]
      have h1 : 1 ≤ dotZ (a i) c0 := hc0_pos i
      have h2 := hM_bound i
      have h3 : -|dotZ (a i) w| ≤ dotZ (a i) w := neg_abs_le _
      have h4 : 0 ≤ |dotZ (a i) w| := abs_nonneg _
      nlinarith
    have hc_inj : ∀ i1 i2 : Fin k, i1 ≠ i2 → dotZ (a i1) c ≠ dotZ (a i2) c := by
      intro i1 i2 hne heq
      rw [dotZ_add_right, dotZ_smul_right, dotZ_add_right, dotZ_smul_right] at heq
      have hdiff_ne : dotZ (a i1) c0 - dotZ (a i2) c0 ≠ 0 := sub_ne_zero.mpr (hc0_inj i1 i2 hne)
      have hdiff_abs : 1 ≤ |dotZ (a i1) c0 - dotZ (a i2) c0| := Int.one_le_abs hdiff_ne
      have hC_pos : 0 < C_scale := by linarith
      have h1 : C_scale * (dotZ (a i1) c0 - dotZ (a i2) c0) = dotZ (a i2) w - dotZ (a i1) w := by
        linarith
      have h2 : C_scale ≤ |C_scale * (dotZ (a i1) c0 - dotZ (a i2) c0)| := by
        rw [abs_mul, abs_of_pos hC_pos]
        nlinarith
      have h3 : |dotZ (a i2) w - dotZ (a i1) w| ≤ |dotZ (a i2) w| + |dotZ (a i1) w| :=
        abs_sub _ _
      have hb1 := hM_bound i1
      have hb2 := hM_bound i2
      have hsum_lt : |dotZ (a i2) w| + |dotZ (a i1) w| < M := by omega
      rw [h1] at h2
      omega
    -- Apply LRC k to the k distinct positive integers `speed i = (dotZ (a i) c).toNat`.
    let speed : Fin k → ℕ := fun i => (dotZ (a i) c).toNat
    have hspeed_cast : ∀ i : Fin k, (speed i : ℤ) = dotZ (a i) c := fun i =>
      Int.toNat_of_nonneg (hc_pos i).le
    have hspeed_pos : ∀ i : Fin k, 0 < speed i := fun i => by
      have h1 := hspeed_cast i
      have h2 := hc_pos i
      omega
    have hspeed_inj : Function.Injective speed := by
      intro i1 i2 heq
      by_contra hne
      have hZ : dotZ (a i1) c = dotZ (a i2) c := by
        rw [← hspeed_cast i1, ← hspeed_cast i2, heq]
      exact hc_inj i1 i2 hne hZ
    let S : Finset ℕ := Finset.univ.image speed
    have hScard : S.card = k := by
      rw [Finset.card_image_of_injective _ hspeed_inj, Finset.card_fin]
    have hSpos : ∀ u ∈ S, 0 < u := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
      exact hspeed_pos i
    obtain ⟨s, hs⟩ := h S hScard hSpos
    have hs_dot : ∀ i : Fin k, 1 / (k + 1 : ℝ) ≤ distToNearestInt (dotR (a i) (fun j => s * (c j : ℝ))) := by
      intro i
      have hdot : dotR (a i) (fun j => s * (c j : ℝ)) = s * (speed i : ℝ) := by
        change dotR (a i) (s • fun j => (c j : ℝ)) = _
        rw [dotR_smul_right, dotR_intCast, ← hspeed_cast i, Int.cast_natCast]
      rw [hdot]
      exact hs (speed i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    obtain ⟨m, hm, n, hmn⟩ := hcover (fun j => s * (c j : ℝ)) hs_dot
    obtain ⟨⟨z1, hz1⟩, ⟨z2, hz2⟩⟩ := hu_int m hm _ hmn
    have hu1_c : ((k + 1 : ℤ) : ℝ) * s * (dotZ (u1 m) c : ℝ) =
        ((z1 + (k + 1 : ℤ) * dotZ (u1 m) n : ℤ) : ℝ) := by
      have hdot : dotR (u1 m) (fun j => s * (c j : ℝ) - (n j : ℝ)) =
          s * (dotZ (u1 m) c : ℝ) - (dotZ (u1 m) n : ℝ) := by
        change dotR (u1 m) (s • (fun j => (c j : ℝ)) - fun j => (n j : ℝ)) = _
        rw [dotR_sub_right, dotR_smul_right, dotR_intCast, dotR_intCast]
      rw [hdot] at hz1
      push_cast at hz1 ⊢
      linarith
    have hu2_c : ((k + 1 : ℤ) : ℝ) * s * (dotZ (u2 m) c : ℝ) =
        ((z2 + (k + 1 : ℤ) * dotZ (u2 m) n : ℤ) : ℝ) := by
      have hdot : dotR (u2 m) (fun j => s * (c j : ℝ) - (n j : ℝ)) =
          s * (dotZ (u2 m) c : ℝ) - (dotZ (u2 m) n : ℝ) := by
        change dotR (u2 m) (s • (fun j => (c j : ℝ)) - fun j => (n j : ℝ)) = _
        rw [dotR_sub_right, dotR_smul_right, dotR_intCast, dotR_intCast]
      rw [hdot] at hz2
      push_cast at hz2 ⊢
      linarith
    let p1 : ℤ := z1 + (k + 1 : ℤ) * dotZ (u1 m) n
    let p2 : ℤ := z2 + (k + 1 : ℤ) * dotZ (u2 m) n
    let q_int : ℤ := dotZ (u2 m) c0 * p1 - dotZ (u1 m) c0 * p2
    have hdet : dotZ (u2 m) c0 * dotZ (u1 m) c - dotZ (u1 m) c0 * dotZ (u2 m) c = dotZ (vvec m) w := by
      simp only [c, dotZ_add_right, dotZ_smul_right]
      have hv_eq : dotZ (vvec m) w = dotZ (u2 m) c0 * dotZ (u1 m) w - dotZ (u1 m) c0 * dotZ (u2 m) w := by
        have h1 : ∑ j : Fin (r + 1), dotZ (u2 m) c0 * u1 m j * w j =
            dotZ (u2 m) c0 * dotZ (u1 m) w := by
          simp only [dotZ, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        have h2 : ∑ j : Fin (r + 1), dotZ (u1 m) c0 * u2 m j * w j =
            dotZ (u1 m) c0 * dotZ (u2 m) w := by
          simp only [dotZ, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        change ∑ j : Fin (r + 1), (dotZ (u2 m) c0 * u1 m j - dotZ (u1 m) c0 * u2 m j) * w j = _
        simp only [sub_mul, Finset.sum_sub_distrib]
        rw [h1, h2]
      rw [hv_eq]
      ring
    have hq_eq : ((k + 1 : ℤ) : ℝ) * s * (dotZ (vvec m) w : ℝ) = (q_int : ℝ) := by
      have h1 : ((k + 1 : ℤ) : ℝ) * s * (dotZ (vvec m) w : ℝ) =
          (dotZ (u2 m) c0 : ℝ) * (((k + 1 : ℤ) : ℝ) * s * (dotZ (u1 m) c : ℝ)) -
          (dotZ (u1 m) c0 : ℝ) * (((k + 1 : ℤ) : ℝ) * s * (dotZ (u2 m) c : ℝ)) := by
        rw [← hdet]
        push_cast
        ring
      rw [h1, hu1_c, hu2_c]
      simp only [q_int, p1, p2]
      push_cast
      ring
    obtain ⟨R', hR'⟩ := hRdvd m hm
    have hsi0_int : dotR (a i0) (fun j => s * (c j : ℝ)) =
        ((q_int * M * R' * dotZ (a i0) c0 : ℤ) : ℝ) := by
      have hdot : dotR (a i0) (fun j => s * (c j : ℝ)) = s * (dotZ (a i0) c : ℝ) := by
        change dotR (a i0) (s • fun j => (c j : ℝ)) = _
        rw [dotR_smul_right, dotR_intCast]
      have hac : dotZ (a i0) c = C_scale * dotZ (a i0) c0 := by
        simp only [c, dotZ_add_right, dotZ_smul_right, hwa0, add_zero]
      rw [hdot, hac]
      simp only [C_scale, hR']
      push_cast
      calc s * ((M : ℝ) * ((k : ℝ) + 1) * ((dotZ (vvec m) w : ℝ) * (R' : ℝ)) * (dotZ (a i0) c0 : ℝ))
          = (((k + 1 : ℤ) : ℝ) * s * (dotZ (vvec m) w : ℝ)) * (M : ℝ) * (R' : ℝ) * (dotZ (a i0) c0 : ℝ) := by
              push_cast; ring
        _ = (q_int : ℝ) * (M : ℝ) * (R' : ℝ) * (dotZ (a i0) c0 : ℝ) := by rw [hq_eq]
    have hzero : distToNearestInt (dotR (a i0) (fun j => s * (c j : ℝ))) = 0 := by
      rw [hsi0_int, distToNearestInt_int]
    have hge := hs_dot i0
    rw [hzero] at hge
    linarith
