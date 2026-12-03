-- Prove2me | solution 1 for ConstDepthUnitary.fHat_wSamp
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-02T20:04:38.220152+00:00
-- url     : https://prove2.me/submissions/9dadcdf4-6aa0-441b-a5c2-66911aab9cff

import Mathlib
import Definitions.hex_a5.hex_2e.Def_ConstDepthUnitary_FHat
import Definitions.hex_4a.hex_7d.Def_ConstDepthUnitary_contF
import Definitions.hex_be.hex_b6.Def_ConstDepthUnitary_sampShift
import Theorems.hex_c7.hex_25.Thm_ConstDepthUnitary_poisson_half_integer_lattice
open scoped SchwartzMap

set_option maxHeartbeats 4000000

namespace ConstDepthUnitary.FHatWSampAux

open MeasureTheory WithLp
open scoped InnerProductSpace RealInnerProductSpace FourierTransform

/-! ### Lattice summability

The `ℓ^∞` lattice-summability lemmas below follow the accepted Prove2Me proof of
`SchwartzMap.tsum_eq_tsum_fourier_euclideanSpace` (transplanted from the FLT repository). -/

/-- The integer vector `n` as a point of `Fin N → ℝ` (sup norm). -/
def intVec {N : ℕ} (n : Fin N → ℤ) : Fin N → ℝ := fun i => (n i : ℝ)

theorem coe_basisFun_equivFun_symm {N : ℕ} (n : Fin N → ℤ) :
    ((((Pi.basisFun ℝ (Fin N)).restrictScalars ℤ).equivFun.symm n :
        Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin N)))) : Fin N → ℝ) = intVec n := by
  classical
  rw [Module.Basis.equivFun_symm_apply]
  simp only [Submodule.coe_sum, SetLike.val_smul, Module.Basis.restrictScalars_apply,
    Pi.basisFun_apply]
  ext j
  simp only [intVec, Finset.sum_apply, Pi.smul_apply, Pi.single_apply,
    smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp [zsmul_eq_mul]

theorem finrank_span_basisFun {N : ℕ} :
    Module.finrank ℤ (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin N))) :
      Submodule ℤ (Fin N → ℝ)) = N := by
  simpa using Module.finrank_eq_card_basis ((Pi.basisFun ℝ (Fin N)).restrictScalars ℤ)

theorem summable_norm_intVec_inv_pow {N k : ℕ} (hk : N < k) :
    Summable fun n : Fin N → ℤ => ‖intVec n‖⁻¹ ^ k := by
  have hfin : Module.finrank ℤ (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin N))) :
      Submodule ℤ (Fin N → ℝ)) < k := by
    rw [finrank_span_basisFun]; exact hk
  have hL : Summable fun z : Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin N))) =>
      ‖(z : Fin N → ℝ)‖⁻¹ ^ k :=
    ZLattice.summable_norm_pow_inv (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin N)))) k hfin
  have := ((((Pi.basisFun ℝ (Fin N)).restrictScalars ℤ).equivFun.toEquiv.symm.summable_iff
    (f := fun z : Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin N))) =>
      ‖(z : Fin N → ℝ)‖⁻¹ ^ k))).mpr hL
  refine this.congr fun n => ?_
  simp only [Function.comp_apply, LinearEquiv.coe_toEquiv_symm]
  congr 2
  exact congrArg norm (coe_basisFun_equivFun_symm n)

theorem summable_one_add_norm_intVec_inv_pow {N k : ℕ} (hk : N < k) :
    Summable fun n : Fin N → ℤ => (1 + ‖intVec n‖)⁻¹ ^ k := by
  have hsum := summable_norm_intVec_inv_pow (N := N) hk
  refine Summable.of_norm_bounded_eventually (g := fun n => ‖intVec n‖⁻¹ ^ k) hsum ?_
  rw [Filter.eventually_cofinite]
  refine Set.Finite.subset (s := {(0 : Fin N → ℤ)}) (Set.finite_singleton _) ?_
  intro n hn
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff] at hn ⊢
  by_contra hne
  apply hn
  have hne0 : intVec n ≠ 0 := by
    intro h; apply hne; ext i
    have := congrFun h i
    simpa [intVec] using this
  have h1 : (1 + ‖intVec n‖)⁻¹ ^ k ≤ ‖intVec n‖⁻¹ ^ k := by
    apply pow_le_pow_left₀ (by positivity)
    exact inv_anti₀ (norm_pos_iff.mpr hne0) (by linarith [norm_nonneg (intVec n)])
  rw [Real.norm_of_nonneg (by positivity)]
  exact h1

/-- The sup norm of `n` is at most the Euclidean norm of `latticePt n`. -/
theorem norm_intVec_le {N : ℕ} (n : Fin N → ℤ) : ‖intVec n‖ ≤ ‖latticePt n‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  have := PiLp.norm_apply_le (latticePt n) i
  simpa [latticePt, intVec] using this

theorem summable_one_add_norm_latticePt_inv_pow {N k : ℕ} (hk : N < k) :
    Summable fun n : Fin N → ℤ => (1 + ‖latticePt n‖)⁻¹ ^ k := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
    (summable_one_add_norm_intVec_inv_pow (N := N) hk)
  apply pow_le_pow_left₀ (by positivity)
  exact inv_anti₀ (by positivity) (by linarith [norm_intVec_le n])

/-- A Schwartz function is absolutely summable along every translate of the integer lattice. -/
theorem summable_norm_schwartz_add_latticePt {N : ℕ} (g : 𝓢(EuclideanSpace ℝ (Fin N), ℂ))
    (x : EuclideanSpace ℝ (Fin N)) :
    Summable fun n : Fin N → ℤ => ‖g (x + latticePt n)‖ := by
  set k := N + 1
  set C := (2 : ℝ) ^ k * (Finset.Iic (k, 0)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) g
  have hsum := summable_one_add_norm_latticePt_inv_pow (N := N) (k := k) (Nat.lt_succ_self _)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    (hsum.mul_left (C * (1 + ‖x‖) ^ k))
  have hdecay := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k, 0))
    (k := k) (n := 0) le_rfl le_rfl g (x + latticePt n)
  rw [norm_iteratedFDeriv_zero] at hdecay
  have huni : 1 + ‖latticePt n‖ ≤ (1 + ‖x‖) * (1 + ‖x + latticePt n‖) := by
    have h1 : ‖latticePt n‖ ≤ ‖x‖ + ‖x + latticePt n‖ := by
      calc ‖latticePt n‖ = ‖x + latticePt n - x‖ := by rw [add_sub_cancel_left]
        _ ≤ ‖x + latticePt n‖ + ‖x‖ := norm_sub_le _ _
        _ = ‖x‖ + ‖x + latticePt n‖ := add_comm _ _
    have h2 : 0 ≤ ‖x + latticePt n‖ := norm_nonneg _
    have h3 : 0 ≤ ‖x‖ := norm_nonneg _
    nlinarith
  have hpos' : (0 : ℝ) < (1 + ‖latticePt n‖) ^ k := pow_pos (by positivity) _
  rw [mul_assoc, inv_pow, ← div_eq_mul_inv, mul_div_assoc', le_div_iff₀ hpos']
  calc ‖g (x + latticePt n)‖ * (1 + ‖latticePt n‖) ^ k
      ≤ ‖g (x + latticePt n)‖ * ((1 + ‖x‖) * (1 + ‖x + latticePt n‖)) ^ k := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        exact pow_le_pow_left₀ (by positivity) huni k
    _ = (1 + ‖x‖) ^ k * ((1 + ‖x + latticePt n‖) ^ k * ‖g (x + latticePt n)‖) := by
        rw [mul_pow]; ring
    _ ≤ (1 + ‖x‖) ^ k * C := by
        apply mul_le_mul_of_nonneg_left hdecay (by positivity)
    _ = C * (1 + ‖x‖) ^ k := by ring

/-! ### Scaling -/

/-- Scaling by a nonzero real as a continuous linear equivalence. -/
noncomputable def scaleEquiv {N : ℕ} (Δ : ℝ) (hΔ : Δ ≠ 0) :
    EuclideanSpace ℝ (Fin N) ≃L[ℝ] EuclideanSpace ℝ (Fin N) :=
  ContinuousLinearEquiv.smulLeft (Units.mk0 Δ hΔ)

theorem scaleEquiv_apply {N : ℕ} (Δ : ℝ) (hΔ : Δ ≠ 0) (x : EuclideanSpace ℝ (Fin N)) :
    scaleEquiv Δ hΔ x = Δ • x := by
  simp [scaleEquiv, Units.smul_def]

/-- The Schwartz function `u ↦ g (Δ • u)`. -/
noncomputable def scaleS {N : ℕ} (Δ : ℝ) (hΔ : Δ ≠ 0) (g : 𝓢(EuclideanSpace ℝ (Fin N), ℂ)) :
    𝓢(EuclideanSpace ℝ (Fin N), ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (scaleEquiv Δ hΔ) g

theorem scaleS_apply {N : ℕ} (Δ : ℝ) (hΔ : Δ ≠ 0) (g : 𝓢(EuclideanSpace ℝ (Fin N), ℂ))
    (x : EuclideanSpace ℝ (Fin N)) : scaleS Δ hΔ g x = g (Δ • x) := by
  simp [scaleS, scaleEquiv_apply]

/-- Fourier transform of a dilation: `𝓕 (g (Δ • ·)) ξ = |Δ ^ N|⁻¹ • 𝓕 g (Δ⁻¹ • ξ)`. -/
theorem fourier_comp_smul {N : ℕ} (g : EuclideanSpace ℝ (Fin N) → ℂ) (Δ : ℝ) (hΔ : Δ ≠ 0)
    (ξ : EuclideanSpace ℝ (Fin N)) :
    𝓕 (fun u => g (Δ • u)) ξ = |(Δ ^ N)⁻¹| • 𝓕 g (Δ⁻¹ • ξ) := by
  rw [Real.fourier_eq, Real.fourier_eq]
  have h : (fun v : EuclideanSpace ℝ (Fin N) => 𝐞 (-⟪v, ξ⟫) • g (Δ • v)) =
      fun v => (fun y : EuclideanSpace ℝ (Fin N) => 𝐞 (-⟪y, Δ⁻¹ • ξ⟫) • g y) (Δ • v) := by
    funext v
    simp only
    congr 3
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hΔ, one_mul]
  rw [h]
  have := Measure.integral_comp_smul (μ := (volume : Measure (EuclideanSpace ℝ (Fin N))))
    (fun y : EuclideanSpace ℝ (Fin N) => 𝐞 (-⟪y, Δ⁻¹ • ξ⟫) • g y) Δ
  rw [finrank_euclideanSpace_fin] at this
  exact this

/-- `contF` in terms of Mathlib's `𝓕` (which has `2π` in the exponent). -/
theorem contF_eq_fourier {N : ℕ} (g : EuclideanSpace ℝ (Fin N) → ℂ) (v : EuclideanSpace ℝ (Fin N)) :
    contF g v = (((2 * Real.pi) ^ (-(N : ℝ) / 2) : ℝ) : ℂ) * 𝓕 g ((2 * Real.pi)⁻¹ • v) := by
  rw [contF, Real.fourier_eq']
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp only [smul_eq_mul]
  congr 2
  rw [real_inner_smul_right]
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  push_cast
  field_simp

/-! ### Summability along scaled, shifted lattices -/

theorem summable_norm_schwartz_add_smul_latticePt {N : ℕ} (g : 𝓢(EuclideanSpace ℝ (Fin N), ℂ))
    (x : EuclideanSpace ℝ (Fin N)) (c : ℝ) (hc : c ≠ 0) :
    Summable fun n : Fin N → ℤ => ‖g (x + c • latticePt n)‖ := by
  have h := summable_norm_schwartz_add_latticePt (scaleS c hc g) (c⁻¹ • x)
  refine h.congr fun n => ?_
  rw [scaleS_apply, smul_add, smul_inv_smul₀ hc]

theorem summable_norm_contF_add_smul_latticePt {N : ℕ} (ψ : 𝓢(EuclideanSpace ℝ (Fin N), ℂ))
    (x : EuclideanSpace ℝ (Fin N)) (c : ℝ) (hc : c ≠ 0) :
    Summable fun n : Fin N → ℤ => ‖contF ψ (x + c • latticePt n)‖ := by
  have hπ : (2 * Real.pi)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
  have h := (summable_norm_schwartz_add_smul_latticePt (𝓕 ψ) ((2 * Real.pi)⁻¹ • x)
    ((2 * Real.pi)⁻¹ * c) (mul_ne_zero hπ hc)).mul_left
      ‖(((2 * Real.pi) ^ (-(N : ℝ) / 2) : ℝ) : ℂ)‖
  refine h.congr fun n => ?_
  rw [contF_eq_fourier, norm_mul, smul_add, smul_smul, SchwartzMap.fourier_coe]

/-! ### The modulation by a character -/

/-- `t ↦ exp(-i t)` on `ℝ`. -/
noncomputable def e1 : ℝ → ℂ := fun t => Complex.exp (-Complex.I * (t : ℂ))

theorem iteratedDeriv_e1 (n : ℕ) : iteratedDeriv n e1 = fun t => (-Complex.I) ^ n * e1 t := by
  induction n with
  | zero => funext t; simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    have hd : HasDerivAt e1 (e1 t * (-Complex.I * 1)) t := by
      have := ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-Complex.I)).cexp
      unfold e1
      simpa using this
    rw [(hd.const_mul ((-Complex.I) ^ n)).deriv]
    ring

theorem contDiff_e1 : ContDiff ℝ ⊤ e1 := by
  unfold e1
  exact Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)

theorem hasTemperateGrowth_e1 : e1.HasTemperateGrowth := by
  refine ⟨contDiff_e1.of_le le_top, fun n => ⟨0, 1, fun x => ?_⟩⟩
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_e1]
  simp [e1, Complex.norm_exp]

/-- The character `v ↦ exp(-i ⟪v, a⟫)`. -/
noncomputable def chr {N : ℕ} (a : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) → ℂ :=
  fun v => Complex.exp (-Complex.I * ((⟪v, a⟫ : ℝ) : ℂ))

theorem hasTemperateGrowth_chr {N : ℕ} (a : EuclideanSpace ℝ (Fin N)) :
    (chr a).HasTemperateGrowth := by
  have : chr a = e1 ∘ (fun v => ⟪v, a⟫) := rfl
  rw [this]
  exact hasTemperateGrowth_e1.comp (Function.hasTemperateGrowth_inner_left a)

/-- The modulated Schwartz function `v ↦ exp(-i ⟪v, a⟫) ψ(v)`. -/
noncomputable def modS {N : ℕ} (a : EuclideanSpace ℝ (Fin N)) (ψ : 𝓢(EuclideanSpace ℝ (Fin N), ℂ)) :
    𝓢(EuclideanSpace ℝ (Fin N), ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (chr a) ψ

theorem modS_apply {N : ℕ} (a : EuclideanSpace ℝ (Fin N)) (ψ : 𝓢(EuclideanSpace ℝ (Fin N), ℂ))
    (v : EuclideanSpace ℝ (Fin N)) :
    modS a ψ v = Complex.exp (-Complex.I * ((⟪v, a⟫ : ℝ) : ℂ)) * ψ v := by
  rw [modS, SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_chr a), smul_eq_mul]
  rfl

/-- Modulation becomes translation under `contF`. -/
theorem contF_modS {N : ℕ} (a : EuclideanSpace ℝ (Fin N)) (ψ : 𝓢(EuclideanSpace ℝ (Fin N), ℂ))
    (ξ : EuclideanSpace ℝ (Fin N)) : contF (modS a ψ) ξ = contF ψ (ξ + a) := by
  unfold contF
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp only [modS_apply]
  rw [← mul_assoc, ← Complex.exp_add, inner_add_right]
  congr 2
  push_cast
  ring

/-! ### Grid arithmetic -/

theorem sqrt_spacing_sq {K : ℕ} (hK0 : 0 < K) :
    (K : ℝ) * (Real.sqrt (2 * Real.pi / K) * Real.sqrt (2 * Real.pi / K)) = 2 * Real.pi := by
  have hK : (0 : ℝ) < K := by exact_mod_cast hK0
  rw [Real.mul_self_sqrt (by positivity)]
  field_simp

theorem two_gridL {K : ℕ} (hK0 : 0 < K) :
    2 * gridL K = 2 * Real.pi / Real.sqrt (2 * Real.pi / K) := by
  have hK : (0 : ℝ) < K := by exact_mod_cast hK0
  have hs : 0 < Real.sqrt (2 * Real.pi / K) := Real.sqrt_pos.2 (by positivity)
  rw [eq_div_iff hs.ne', gridL, mul_assoc, ← Real.sqrt_mul (by positivity)]
  have h2 : (K : ℝ) * Real.pi / 2 * (2 * Real.pi / K) = Real.pi ^ 2 := by
    field_simp
  rw [h2, Real.sqrt_sq Real.pi_pos.le]

theorem const_eq {N K : ℕ} (hK0 : 0 < K) :
    ((Real.sqrt (2 * Real.pi / K)) ^ N / (2 * Real.pi) ^ ((N : ℝ) / 2) : ℝ) =
      (K : ℝ) ^ (-(N : ℝ) / 2) := by
  have hK : (0 : ℝ) < K := by exact_mod_cast hK0
  have hπ : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
    Real.div_rpow hπ.le hK.le, neg_div, Real.rpow_neg hK.le]
  have : (1 / 2 : ℝ) * N = N / 2 := by ring
  rw [this]
  have h2 : (0 : ℝ) < (2 * Real.pi) ^ ((N : ℝ) / 2) := by positivity
  field_simp

/-- The index `u + K m − k` of the half-integer lattice point `α(u) + K Δ m`. -/
def idx {N K : ℕ} (k : ℕ) (u : Fin N → Fin K) (m : Fin N → ℤ) : Fin N → ℤ :=
  fun j => m j * K + ((u j : ℕ) : ℤ) - k

theorem gridPt_add {N K k : ℕ} (hK : K = 2 * k) (hK0 : 0 < K) (u : Fin N → Fin K)
    (m : Fin N → ℤ) :
    gridPt K u + (2 * gridL K) • latticePt m =
      halfLatticePt (Real.sqrt (2 * Real.pi / K)) (idx k u m) := by
  have hs : (2 * gridL K) = K * Real.sqrt (2 * Real.pi / K) := by
    rw [two_gridL hK0]
    have hsp : 0 < Real.sqrt (2 * Real.pi / K) := Real.sqrt_pos.2 (by
      have : (0:ℝ) < K := by exact_mod_cast hK0
      positivity)
    rw [div_eq_iff hsp.ne', mul_assoc, sqrt_spacing_sq hK0]
  rw [hs]
  ext j
  simp only [gridPt, latticePt, halfLatticePt, idx, alphaVec, alpha, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul]
  subst hK
  push_cast
  ring

/-- The phase identity: `e^{-iα(u)·α(w)} (−1)^{Σ m} = e^{-i⟪α(u) + KΔm, α(w)⟫}` for even `K`. -/
theorem phase {N K k : ℕ} (hK : K = 2 * k) (hK0 : 0 < K) (u w : Fin N → Fin K)
    (m : Fin N → ℤ) :
    Complex.exp (-Complex.I * ((alphaVec K u ⬝ᵥ alphaVec K w : ℝ) : ℂ)) * (-1 : ℂ) ^ (∑ j, m j) =
      Complex.exp (-Complex.I *
        ((⟪gridPt K u + (2 * gridL K) • latticePt m, gridPt K w⟫ : ℝ) : ℂ)) := by
  set Δ := Real.sqrt (2 * Real.pi / K) with hΔ
  have hsq := sqrt_spacing_sq hK0
  rw [← hΔ] at hsq
  have hs : (2 * gridL K) = K * Δ := by
    rw [two_gridL hK0]
    have hsp : 0 < Δ := Real.sqrt_pos.2 (by
      have : (0:ℝ) < K := by exact_mod_cast hK0
      positivity)
    rw [← hΔ, div_eq_iff hsp.ne', mul_assoc, hsq]
  have hin : (⟪gridPt K u + (2 * gridL K) • latticePt m, gridPt K w⟫ : ℝ) =
      (alphaVec K u ⬝ᵥ alphaVec K w) + Real.pi * ((∑ j, m j : ℤ) : ℝ) +
        2 * Real.pi * ((∑ j, m j * (((w j : ℕ) : ℤ) - k) : ℤ) : ℝ) := by
    rw [inner_add_left, real_inner_smul_left, hs]
    simp only [gridPt, latticePt, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      dotProduct]
    push_cast
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [alphaVec, alpha]
    rw [← hΔ]
    subst hK
    push_cast at hsq ⊢
    linear_combination (m j : ℝ) * (((w j : ℕ) : ℝ) - ((2 * (k : ℝ)) - 1) / 2) * hsq
  rw [hin]
  push_cast
  have h1 : Complex.exp (-Complex.I * (Real.pi * ((∑ j, m j : ℤ) : ℂ))) =
      (-1 : ℂ) ^ (∑ j, m j) := by
    rw [show -Complex.I * (Real.pi * ((∑ j, m j : ℤ) : ℂ)) =
        ((∑ j, m j : ℤ) : ℂ) * (-(Real.pi * Complex.I)) by ring,
      Complex.exp_int_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
    simp
  have h2 : Complex.exp (-Complex.I * (2 * Real.pi * ((∑ j, m j * (((w j : ℕ) : ℤ) - k) : ℤ) : ℂ)))
      = 1 := by
    rw [show -Complex.I * (2 * Real.pi * ((∑ j, m j * (((w j : ℕ) : ℤ) - k) : ℤ) : ℂ)) =
        ((-(∑ j, m j * (((w j : ℕ) : ℤ) - k)) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
          push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I _
  push_cast at h1 h2
  rw [mul_add, mul_add, Complex.exp_add, Complex.exp_add, h1, h2, mul_one]

/-- `a ↦ (u, m)` with `a = K m + u − k`, a bijection `ℤ^N ≃ [K]^N × ℤ^N`. -/
noncomputable def idxEquiv (N K k : ℕ) [NeZero K] : (Fin N → ℤ) ≃ (Fin N → Fin K) × (Fin N → ℤ) :=
  (Equiv.piCongrRight fun _ : Fin N =>
    ((Equiv.addRight (k : ℤ)).trans (Int.divModEquiv K)).trans (Equiv.prodComm ℤ (Fin K))).trans
    (Equiv.arrowProdEquivProdArrow _ _ _)

theorem idxEquiv_symm {N K k : ℕ} [NeZero K] (u : Fin N → Fin K) (m : Fin N → ℤ) :
    (idxEquiv N K k).symm (u, m) = idx k u m := by
  funext j
  simp [idxEquiv, idx, Equiv.arrowProdEquivProdArrow]
  ring

end ConstDepthUnitary.FHatWSampAux

open ConstDepthUnitary ConstDepthUnitary.FHatWSampAux in
theorem solution {N K : ℕ} (hK : Even K) (hK0 : 0 < K) (ψ : 𝓢(EuclideanSpace ℝ (Fin N), ℂ)) :
    (∀ w : Fin N → Fin K, Summable fun m : Fin N → ℤ => (-1 : ℂ) ^ (∑ j, m j) * sampShift K m ψ w) ∧
    (∀ w : Fin N → Fin K, Summable fun m : Fin N → ℤ =>
      (-1 : ℂ) ^ (∑ j, m j) * sampShift K m (contF ψ) w) ∧
    ∀ w : Fin N → Fin K, (FHat N K).mulVec (wSamp K ψ) w = wSamp K (contF ψ) w := by
  have hL0 : (2 * gridL K) ≠ 0 := by
    have : (0:ℝ) < K := by exact_mod_cast hK0
    unfold gridL; positivity
  have hsum1 : ∀ w : Fin N → Fin K, Summable fun m : Fin N → ℤ =>
      (-1 : ℂ) ^ (∑ j, m j) * sampShift K m ψ w := by
    intro w
    refine Summable.of_norm ((summable_norm_schwartz_add_smul_latticePt ψ (gridPt K w) _ hL0).congr
      fun m => ?_)
    simp [sampShift, norm_mul, norm_zpow]
  have hsum2 : ∀ w : Fin N → Fin K, Summable fun m : Fin N → ℤ =>
      (-1 : ℂ) ^ (∑ j, m j) * sampShift K m (contF ψ) w := by
    intro w
    refine Summable.of_norm ((summable_norm_contF_add_smul_latticePt ψ (gridPt K w) _ hL0).congr
      fun m => ?_)
    simp [sampShift, norm_mul, norm_zpow]
  refine ⟨hsum1, hsum2, fun w => ?_⟩
  obtain ⟨k, hk⟩ := hK
  have hK2 : K = 2 * k := by omega
  haveI : NeZero K := ⟨hK0.ne'⟩
  set Δ := Real.sqrt (2 * Real.pi / K) with hΔ
  have hΔpos : 0 < Δ := Real.sqrt_pos.2 (by
    have : (0:ℝ) < K := by exact_mod_cast hK0
    positivity)
  set f := modS (gridPt K w) ψ with hf
  obtain ⟨-, -, hsf, -, h19⟩ := poisson_half_integer_lattice f Δ hΔpos
  set c : ℂ := (((K : ℝ) ^ (-(N : ℝ) / 2) : ℝ) : ℂ) with hc
  -- each term of the left side
  have hterm : ∀ (u : Fin N → Fin K) (m : Fin N → ℤ),
      FHat N K w u * ((-1 : ℂ) ^ (∑ j, m j) * sampShift K m ψ u) =
        c * f (halfLatticePt Δ (idx k u m)) := by
    intro u m
    rw [hf, modS_apply, ← gridPt_add hK2 hK0, ← phase hK2 hK0 u w m]
    simp only [FHat, Matrix.of_apply, sampShift, hc]
    ring
  have hG : Summable fun a : Fin N → ℤ => c * f (halfLatticePt Δ a) :=
    (Summable.of_norm hsf).mul_left c
  have hGe : Summable fun p : (Fin N → Fin K) × (Fin N → ℤ) =>
      c * f (halfLatticePt Δ ((idxEquiv N K k).symm p)) :=
    (idxEquiv N K k).symm.summable_iff.2 hG
  have hlhs : (FHat N K).mulVec (wSamp K ψ) w = c * ∑' a : Fin N → ℤ, f (halfLatticePt Δ a) := by
    rw [← tsum_mul_left, ← (idxEquiv N K k).symm.tsum_eq, hGe.tsum_prod, tsum_fintype]
    simp only [Matrix.mulVec, dotProduct, wSamp, idxEquiv_symm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← tsum_mul_left]
    exact tsum_congr fun m => hterm u m
  rw [hlhs, wSamp]
  have hcΔ : c = ((Δ ^ N / (2 * Real.pi) ^ ((N : ℝ) / 2) : ℝ) : ℂ) := by
    rw [hc, hΔ, const_eq hK0]
  rw [hcΔ, h19]
  refine tsum_congr fun m => ?_
  rw [contF_modS, sampShift, ← two_gridL hK0, add_comm]
