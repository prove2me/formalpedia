-- Prove2me | solution 1 for Arxiv1606_07694.small_slope_equivalence
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-02T20:33:04.126689+00:00
-- url     : https://prove2.me/submissions/2df5b187-6694-4544-8a99-96e3d7396156

import Mathlib
import Definitions.hex_d9.hex_26.Def_Arxiv1606_07694_Basic

open MeasureTheory Complex
open scoped FourierTransform LineDeriv
open Arxiv1606_07694

private noncomputable def toComplex (h : SchwartzMap Vec2 ℝ) : SchwartzMap Vec2 ℂ :=
  h.postcompCLM Complex.ofRealCLM

private noncomputable def eVec (μ : Fin 2) : Vec2 :=
  EuclideanSpace.single μ (1 : ℝ)

private noncomputable def FT (f : SchwartzMap Vec2 ℂ) (k : Vec2) : ℂ :=
  ∫ x : Vec2, Complex.exp (-(I * (inner ℝ k x : ℂ))) * f x

private lemma FT_toComplex (h : SchwartzMap Vec2 ℝ) (k : Vec2) :
    FT (toComplex h) k = heightFT h k := rfl

private lemma norm_exp_I_ofReal (r : ℝ) : ‖Complex.exp (I * (r : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma FT_eq_fourier (f : SchwartzMap Vec2 ℂ) (k : Vec2) :
    FT f k = (𝓕 f) ((2 * Real.pi)⁻¹ • k) := by
  change ∫ x : Vec2, Complex.exp (-(I * (inner ℝ k x : ℂ))) * f x =
    𝓕 (f : Vec2 → ℂ) ((2 * Real.pi)⁻¹ • k)
  rw [Real.fourier_eq]
  congr 1; ext x
  rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hexp : ↑(2 * Real.pi * -inner ℝ x ((2 * Real.pi)⁻¹ • k)) * I =
      -(I * (inner ℝ k x : ℂ)) := by
    rw [inner_smul_right, real_inner_comm]
    have h1 : 2 * Real.pi * -((2 * Real.pi)⁻¹ * inner ℝ k x) = -inner ℝ k x := by
      field_simp [hpi]
    rw [h1]
    push_cast
    ring
  rw [hexp]

private lemma integrable_FT (f : SchwartzMap Vec2 ℂ) : Integrable (FT f) := by
  have h : FT f = fun k => (𝓕 f) ((2 * Real.pi)⁻¹ • k) := funext (FT_eq_fourier f)
  rw [h]
  exact (𝓕 f).integrable.comp_smul (by positivity : (2 * Real.pi)⁻¹ ≠ 0)

private lemma fourier_inversion_FT (f : SchwartzMap Vec2 ℂ) (x : Vec2) :
    f x = (((2 * Real.pi : ℝ) : ℂ) ^ 2)⁻¹ *
      ∫ k : Vec2, Complex.exp (I * (inner ℝ k x : ℂ)) * FT f k := by
  have hinv : 𝓕⁻ (𝓕 (f : Vec2 → ℂ)) x = f x :=
    congr_fun (f.continuous.fourierInv_fourier_eq f.integrable (𝓕 f).integrable) x
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := hpi_pos.ne'
  have hpi_c : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpi_ne
  let G : Vec2 → ℂ := fun w => Real.fourierChar (inner ℝ x w) • (𝓕 f) w
  have hfun : (fun k : Vec2 => Complex.exp (I * (inner ℝ k x : ℂ)) * FT f k) =
      fun k : Vec2 => G ((2 * Real.pi)⁻¹ • k) := by
    ext k
    dsimp only [G]
    rw [FT_eq_fourier, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
    have hexp : ↑(2 * Real.pi * inner ℝ x ((2 * Real.pi)⁻¹ • k)) * I =
        I * (inner ℝ k x : ℂ) := by
      rw [inner_smul_right, real_inner_comm]
      have h1 : 2 * Real.pi * ((2 * Real.pi)⁻¹ * inner ℝ k x) = inner ℝ k x := by
        field_simp [hpi_ne]
      rw [h1]
      ring
    rw [hexp]
  have hch : ∫ k : Vec2, Complex.exp (I * (inner ℝ k x : ℂ)) * FT f k =
      ((2 * Real.pi : ℝ) ^ 2 : ℝ) • 𝓕⁻ (𝓕 (f : Vec2 → ℂ)) x := by
    rw [hfun, Measure.integral_comp_smul (μ := volume) (f := G) (R := (2 * Real.pi)⁻¹), Real.fourierInv_eq]
    have hfin : Module.finrank ℝ Vec2 = 2 := by
      simp [Vec2]
    rw [hfin]
    have hscale : |((2 * Real.pi)⁻¹ ^ 2)⁻¹| = (2 * Real.pi) ^ 2 := by
      rw [inv_pow, inv_inv, abs_of_pos (by positivity)]
    rw [hscale]
    congr 1; congr 1; ext v
    simp [G, real_inner_comm]
    rfl
  rw [hch, hinv, Complex.real_smul]
  push_cast
  field_simp [hpi_c]

private lemma FT_lineDeriv (f : SchwartzMap Vec2 ℂ) (μ : Fin 2) (k : Vec2) :
    FT (∂_{eVec μ} f) k = I * (k μ : ℂ) * FT f k := by
  rw [FT_eq_fourier, FT_eq_fourier]
  rw [SchwartzMap.fourier_lineDerivOp_eq]
  have htemp : Function.HasTemperateGrowth (fun x : Vec2 => inner ℝ x (eVec μ)) := by fun_prop
  simp only [smul_apply, SchwartzMap.smulLeftCLM_apply_apply htemp]
  have hinner : inner ℝ ((2 * Real.pi)⁻¹ • k) (eVec μ) = (2 * Real.pi)⁻¹ * k μ := by
    rw [inner_smul_left]
    simp [eVec, EuclideanSpace.inner_single_right]
  rw [hinner, smul_eq_mul, Complex.real_smul]
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
  push_cast
  field_simp [hpi]

private lemma lineDeriv_toComplex (h : SchwartzMap Vec2 ℝ) (μ : Fin 2) (x : Vec2) :
    (∂_{eVec μ} (toComplex h)) x = (heightPartial h μ x : ℂ) := by
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have hf : HasFDerivAt (fun y : Vec2 => (toComplex h) y)
      (Complex.ofRealCLM.comp (fderiv ℝ (h : Vec2 → ℝ) x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x (h.hasFDerivAt x)
  rw [hf.fderiv]
  rfl

private lemma reduced_eval_zero {n : ℕ} {g : (Fin n → Vec2) → ℂ} {a : ℂ}
    {Dm : Matrix (Fin 2) (Fin 2) ℂ} (h : HasReducedExpansion g a Dm) :
    g 0 = a := by
  have h0 : g 0 - truncPoly a Dm (0 : Fin n → Vec2) = 0 := by
    have hbo := h.isBigO
    rw [Asymptotics.isBigO_iff] at hbo
    obtain ⟨c, hc⟩ := hbo
    have hmem := hc.self_of_nhds
    simp only [norm_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero, norm_le_zero_iff] at hmem
    exact hmem
  have htr : truncPoly a Dm (0 : Fin n → Vec2) = a := by
    simp [truncPoly, crossSum]
  rw [htr] at h0
  exact sub_eq_zero.mp h0

private lemma crossSum_fin2 (Dm : Matrix (Fin 2) (Fin 2) ℂ) (u v : Vec2) :
    crossSum Dm ![u, v] = ∑ μ, ∑ ν, Dm μ ν * (u μ : ℂ) * (v ν : ℂ) := by
  unfold crossSum
  rw [Fin.sum_univ_two]
  have hIoi0 : Finset.Ioi (0 : Fin 2) = {1} := by decide
  have hIoi1 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
  rw [hIoi0, hIoi1]
  simp

theorem solution (G : KernelFamily) (A : ℕ → Vec2 → Vec2 → ℂ)
    (D : ℕ → Vec2 → Vec2 → Matrix (Fin 2) (Fin 2) ℂ) (qv : Vec2 → ℂ)
    (hG : IsSymmetricKernel G)
    (h19 : ∀ (n : ℕ) (k k0 : Vec2), HasReducedExpansion (G n k k0) (A n k k0) (D n k k0))
    (h15 : ∀ (n m : ℕ) (k k0 : Vec2) (κ : Fin n → Vec2), 1 ≤ n → n ≤ 2 →
      G (n + m) k k0 (Fin.append κ (0 : Fin m → Vec2)) = shiftFactor qv k k0 ^ m * G n k k0 κ)
    (h : SchwartzMap Vec2 ℝ) (k k0 : Vec2)
    (hq : qv k + qv k0 ≠ 0) (hqk : qv k ≠ 0) (hqk0 : qv k0 ≠ 0) :
    2 * sqrtqq0 qv k k0 / (qv k + qv k0) * voronovichB11 A qv k k0 = A 1 k k0 / shiftFactor qv k k0 ∧
      ssaSecondTerm A D qv h k k0 = curvatureTerm (D 2 k k0) qv h k k0 := by
  have hsqrt_ne : sqrtqq0 qv k k0 ≠ 0 := by
    unfold sqrtqq0
    rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hqk hqk0)]
    exact Complex.exp_ne_zero _
  have hI_ne : (I : ℂ) ≠ 0 := Complex.I_ne_zero
  constructor
  · unfold voronovichB11 shiftFactor
    have hq' : qv k0 + qv k ≠ 0 := by rwa [add_comm]
    field_simp [hsqrt_ne, hq, hq', hI_ne]
    ring
  · -- Step 1: A 2 k k0 = shiftFactor qv k k0 * A 1 k k0
    have hA2 : A 2 k k0 = shiftFactor qv k k0 * A 1 k k0 := by
      have h1 := reduced_eval_zero (h19 1 k k0)
      have h2 := reduced_eval_zero (h19 2 k k0)
      have hrec := h15 1 1 k k0 0 (by norm_num) (by norm_num)
      have happ : Fin.append (0 : Fin 1 → Vec2) (0 : Fin 1 → Vec2) = (0 : Fin 2 → Vec2) := by
        ext i; fin_cases i <;> rfl
      rw [happ, pow_one] at hrec
      rw [← h2, hrec, h1]
    -- Step 2: Explicit formula for voronovichM
    let Dm := D 2 k k0
    let s := sqrtqq0 qv k k0
    have hs : s ≠ 0 := hsqrt_ne
    have hM_eq : ∀ k1 : Vec2,
        voronovichM A D qv k k0 k1 =
          -(2 * s)⁻¹ * ∑ μ, ∑ ν, (Dm μ ν + Dm ν μ) * (k1 μ : ℂ) * ((k - k0 - k1) ν : ℂ) := by
      intro k1
      unfold voronovichM voronovichB2 voronovichB11 truncKernel truncPoly
      have hv1 : k - (k - k1) = k1 := by abel
      have hv2 : k - k1 - k0 = k - k0 - k1 := by abel
      have hv3 : k - (k0 + k1) = k - k0 - k1 := by abel
      have hv4 : k0 + k1 - k0 = k1 := by abel
      rw [hv1, hv2, hv3, hv4, crossSum_fin2, crossSum_fin2]
      have hswap : (∑ μ, ∑ ν, Dm μ ν * ((k - k0 - k1) μ : ℂ) * (k1 ν : ℂ)) =
          ∑ μ, ∑ ν, Dm ν μ * (k1 μ : ℂ) * ((k - k0 - k1) ν : ℂ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
        ring
      rw [hswap]
      have hsum_add : (∑ μ, ∑ ν, Dm μ ν * (k1 μ : ℂ) * ((k - k0 - k1) ν : ℂ)) +
          (∑ μ, ∑ ν, Dm ν μ * (k1 μ : ℂ) * ((k - k0 - k1) ν : ℂ)) =
          ∑ μ, ∑ ν, (Dm μ ν + Dm ν μ) * (k1 μ : ℂ) * ((k - k0 - k1) ν : ℂ) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ν _ => ?_
        ring
      change (A 2 k k0 - ∑ μ, ∑ ν, Dm μ ν * (k1 μ : ℂ) * ((k - k0 - k1) ν : ℂ)) / (2 * s) +
        (A 2 k k0 - ∑ μ, ∑ ν, Dm ν μ * (k1 μ : ℂ) * ((k - k0 - k1) ν : ℂ)) / (2 * s) +
        2 * (qv k + qv k0) * (A 1 k k0 / (2 * I * s)) =
        -(2 * s)⁻¹ * ∑ μ, ∑ ν, (Dm μ ν + Dm ν μ) * (k1 μ : ℂ) * ((k - k0 - k1) ν : ℂ)
      rw [hA2]
      unfold shiftFactor
      rw [← hsum_add]
      field_simp [hs, hI_ne]
      ring_nf
      rw [Complex.I_sq]
      ring
    -- Step 3: Evaluate the inner k1-integral via Fourier inversion and derivative rules
    let hC : SchwartzMap Vec2 ℂ := toComplex h
    let dhC : Fin 2 → SchwartzMap Vec2 ℂ := fun μ => ∂_{eVec μ} hC
    let ddhC : Fin 2 → Fin 2 → SchwartzMap Vec2 ℂ := fun μ ν => ∂_{eVec ν} (dhC μ)
    have hinner_eval : ∀ x : Vec2,
        ∫ k1 : Vec2, voronovichM A D qv k k0 k1 * heightFTV h k1 *
            Complex.exp (I * (inner ℝ k1 x : ℂ)) =
          -(2 * s)⁻¹ * ∑ μ, ∑ ν, (Dm μ ν + Dm ν μ) *
            ((-I) * ((k - k0) ν : ℂ) * (dhC μ x) + ddhC μ ν x) := by
      intro x
      have hterm_id : ∀ μ ν : Fin 2, ∀ k1 : Vec2,
          (k1 μ : ℂ) * ((k - k0 - k1) ν : ℂ) * heightFT h k1 *
              Complex.exp (I * (inner ℝ k1 x : ℂ)) =
            (-I) * ((k - k0) ν : ℂ) * (Complex.exp (I * (inner ℝ k1 x : ℂ)) * FT (dhC μ) k1) +
            (Complex.exp (I * (inner ℝ k1 x : ℂ)) * FT (ddhC μ ν) k1) := by
        intro μ ν k1
        have hd1 : FT (dhC μ) k1 = I * (k1 μ : ℂ) * heightFT h k1 := by
          simp [dhC, FT_lineDeriv, FT_toComplex, hC]
        have hd2 : FT (ddhC μ ν) k1 = -(k1 μ : ℂ) * (k1 ν : ℂ) * heightFT h k1 := by
          have h1 : FT (ddhC μ ν) k1 = I * (k1 ν : ℂ) * FT (dhC μ) k1 := FT_lineDeriv (dhC μ) ν k1
          rw [h1, hd1]
          ring_nf
          rw [Complex.I_sq]
          ring
        rw [hd1, hd2]
        have hsub : ((k - k0 - k1) ν : ℂ) = ((k - k0) ν : ℂ) - (k1 ν : ℂ) := by
          simp [PiLp.sub_apply]
        rw [hsub]
        ring_nf
        rw [Complex.I_sq]
        ring
      have hint_d1 : ∀ μ : Fin 2, Integrable (fun k1 : Vec2 =>
          Complex.exp (I * (inner ℝ k1 x : ℂ)) * FT (dhC μ) k1) := by
        intro μ
        refine (integrable_FT (dhC μ)).norm.mono' ?_ (Filter.Eventually.of_forall fun k1 => ?_)
        · have hcont : Continuous (fun k1 : Vec2 =>
              Complex.exp (I * (inner ℝ k1 x : ℂ)) * FT (dhC μ) k1) := by
            refine Continuous.mul ?_ ?_
            · exact Complex.continuous_exp.comp
                (continuous_const.mul (Complex.continuous_ofReal.comp
                  (continuous_id.inner continuous_const)))
            · have hft : FT (dhC μ) = fun k1 => (𝓕 (dhC μ)) ((2 * Real.pi)⁻¹ • k1) :=
                funext (FT_eq_fourier (dhC μ))
              rw [hft]
              exact (𝓕 (dhC μ)).continuous.comp (continuous_const_smul _)
          exact hcont.aestronglyMeasurable
        · rw [norm_mul, norm_exp_I_ofReal, one_mul]
      have hint_d2 : ∀ μ ν : Fin 2, Integrable (fun k1 : Vec2 =>
          Complex.exp (I * (inner ℝ k1 x : ℂ)) * FT (ddhC μ ν) k1) := by
        intro μ ν
        refine (integrable_FT (ddhC μ ν)).norm.mono' ?_ (Filter.Eventually.of_forall fun k1 => ?_)
        · have hcont : Continuous (fun k1 : Vec2 =>
              Complex.exp (I * (inner ℝ k1 x : ℂ)) * FT (ddhC μ ν) k1) := by
            refine Continuous.mul ?_ ?_
            · exact Complex.continuous_exp.comp
                (continuous_const.mul (Complex.continuous_ofReal.comp
                  (continuous_id.inner continuous_const)))
            · have hft : FT (ddhC μ ν) = fun k1 => (𝓕 (ddhC μ ν)) ((2 * Real.pi)⁻¹ • k1) :=
                funext (FT_eq_fourier (ddhC μ ν))
              rw [hft]
              exact (𝓕 (ddhC μ ν)).continuous.comp (continuous_const_smul _)
          exact hcont.aestronglyMeasurable
        · rw [norm_mul, norm_exp_I_ofReal, one_mul]
      have hint_term : ∀ μ ν : Fin 2, Integrable (fun k1 : Vec2 =>
          (Dm μ ν + Dm ν μ) * ((k1 μ : ℂ) * ((k - k0 - k1) ν : ℂ) * heightFT h k1 *
            Complex.exp (I * (inner ℝ k1 x : ℂ)))) := by
        intro μ ν
        simp_rw [hterm_id μ ν]
        exact (((hint_d1 μ).const_mul _).add (hint_d2 μ ν)).const_mul _
      have hrew : (fun k1 : Vec2 => voronovichM A D qv k k0 k1 * heightFTV h k1 *
            Complex.exp (I * (inner ℝ k1 x : ℂ))) =
          fun k1 : Vec2 => (-(2 * s)⁻¹ * (((2 * Real.pi : ℝ) : ℂ) ^ 2)⁻¹) *
            ∑ μ, ∑ ν, (Dm μ ν + Dm ν μ) * ((k1 μ : ℂ) * ((k - k0 - k1) ν : ℂ) * heightFT h k1 *
              Complex.exp (I * (inner ℝ k1 x : ℂ))) := by
        ext k1
        rw [hM_eq k1]
        unfold heightFTV
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun ν _ => ?_
        ring
      rw [hrew, integral_const_mul,
        integral_finsetSum _ fun μ _ => integrable_finsetSum _ fun ν _ => hint_term μ ν]
      rw [mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [integral_finsetSum _ fun ν _ => hint_term μ ν, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ν _ => ?_
      simp_rw [hterm_id μ ν]
      rw [integral_const_mul, integral_add ((hint_d1 μ).const_mul _) (hint_d2 μ ν),
        integral_const_mul]
      have hinv1 := fourier_inversion_FT (dhC μ) x
      have hinv2 := fourier_inversion_FT (ddhC μ ν) x
      calc (((2 * Real.pi : ℝ) : ℂ) ^ 2)⁻¹ *
            ((Dm μ ν + Dm ν μ) *
              ((-I) * ((k - k0) ν : ℂ) * (∫ k1 : Vec2, Complex.exp (I * (inner ℝ k1 x : ℂ)) * FT (dhC μ) k1) +
               (∫ k1 : Vec2, Complex.exp (I * (inner ℝ k1 x : ℂ)) * FT (ddhC μ ν) k1)))
          = (Dm μ ν + Dm ν μ) *
            ((-I) * ((k - k0) ν : ℂ) * ((((2 * Real.pi : ℝ) : ℂ) ^ 2)⁻¹ *
                ∫ k1 : Vec2, Complex.exp (I * (inner ℝ k1 x : ℂ)) * FT (dhC μ) k1) +
             (((2 * Real.pi : ℝ) : ℂ) ^ 2)⁻¹ *
                ∫ k1 : Vec2, Complex.exp (I * (inner ℝ k1 x : ℂ)) * FT (ddhC μ ν) k1) := by ring
        _ = (Dm μ ν + Dm ν μ) * ((-I) * ((k - k0) ν : ℂ) * dhC μ x + ddhC μ ν x) := by
            rw [← hinv1, ← hinv2]
    -- Step 4: Integration by parts in position space
    let E : Vec2 → ℂ := fun x =>
      Complex.exp (I * (inner ℝ (k0 - k) x : ℂ)) * Complex.exp (shiftFactor qv k k0 * (h x : ℂ))
    have hE_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Vec2, ‖E x‖ ≤ C := by
      let M : ℝ := ‖h.toBoundedContinuousFunction‖
      refine ⟨Real.exp (‖shiftFactor qv k k0‖ * M), (Real.exp_pos _).le, fun x => ?_⟩
      dsimp only [E]
      rw [norm_mul, norm_exp_I_ofReal, one_mul, Complex.norm_exp]
      refine Real.exp_le_exp.mpr ?_
      calc (shiftFactor qv k k0 * (h x : ℂ)).re
          ≤ ‖shiftFactor qv k k0 * (h x : ℂ)‖ := Complex.re_le_norm _
        _ = ‖shiftFactor qv k k0‖ * ‖h x‖ := by rw [norm_mul, Complex.norm_real]
        _ ≤ ‖shiftFactor qv k k0‖ * M :=
            mul_le_mul_of_nonneg_left (h.toBoundedContinuousFunction.norm_coe_le_norm x) (norm_nonneg _)
    have hE_fderiv : ∀ x : Vec2,
        HasFDerivAt E
          ((E x) • (I • (Complex.ofRealCLM.comp (innerSL ℝ (k0 - k))) +
            shiftFactor qv k k0 • (Complex.ofRealCLM.comp (fderiv ℝ (h : Vec2 → ℝ) x)))) x := by
      intro x
      have h1 : HasFDerivAt (fun y : Vec2 => I * (inner ℝ (k0 - k) y : ℂ))
          (I • (Complex.ofRealCLM.comp (innerSL ℝ (k0 - k)))) x :=
        (Complex.ofRealCLM.hasFDerivAt.comp x (innerSL ℝ (k0 - k)).hasFDerivAt).const_mul I
      have h2 : HasFDerivAt (fun y : Vec2 => shiftFactor qv k k0 * (h y : ℂ))
          (shiftFactor qv k k0 • (Complex.ofRealCLM.comp (fderiv ℝ (h : Vec2 → ℝ) x))) x :=
        (Complex.ofRealCLM.hasFDerivAt.comp x (h.hasFDerivAt x)).const_mul (shiftFactor qv k k0)
      have h3 := (Complex.hasDerivAt_exp _).comp_hasFDerivAt x (h1.add h2)
      have hfn : (Complex.exp ∘ ((fun y : Vec2 => I * (inner ℝ (k0 - k) y : ℂ)) +
          fun y : Vec2 => shiftFactor qv k k0 * (h y : ℂ))) = E := by
        ext y; simp only [E, Function.comp_apply, Pi.add_apply, Complex.exp_add]
      rw [hfn] at h3
      simpa only [E, Pi.add_apply, Complex.exp_add] using h3
    have hE_deriv_dir : ∀ (ν : Fin 2) (x : Vec2),
        fderiv ℝ E x (eVec ν) =
          (I * ((k0 - k) ν : ℂ) + shiftFactor qv k k0 * (heightPartial h ν x : ℂ)) * E x := by
      intro ν x
      rw [(hE_fderiv x).fderiv]
      simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
        Complex.ofRealCLM_apply, smul_eq_mul]
      have hinner : inner ℝ (k0 - k) (eVec ν) = (k0 - k) ν := by
        simp [eVec, EuclideanSpace.inner_single_right]
      rw [hinner]
      change E x * (I * ((k0 - k) ν : ℂ) + shiftFactor qv k k0 * (heightPartial h ν x : ℂ)) = _
      ring
    have hE_cont : Continuous E := by
      refine Continuous.mul ?_ ?_
      · exact Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_const.inner continuous_id)))
      · exact Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp h.continuous))
    have hint_E_schwartz : ∀ f : SchwartzMap Vec2 ℂ, Integrable (fun x : Vec2 => E x * f x) := by
      intro f
      obtain ⟨C, hC0, hC⟩ := hE_bound
      refine (f.integrable.norm.const_mul C).mono' (hE_cont.mul f.continuous).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)
    have hint_E_dd : ∀ μ ν : Fin 2, Integrable (fun x : Vec2 => E x * ddhC μ ν x) :=
      fun μ ν => hint_E_schwartz (ddhC μ ν)
    have hint_E_d : ∀ μ : Fin 2, Integrable (fun x : Vec2 => E x * dhC μ x) :=
      fun μ => hint_E_schwartz (dhC μ)
    have hint_E_d_d : ∀ μ ν : Fin 2,
        Integrable (fun x : Vec2 => E x * (heightPartial h μ x : ℂ) * (heightPartial h ν x : ℂ)) := by
      intro μ ν
      obtain ⟨C, hC0, hC_bd⟩ := hE_bound
      let M' : ℝ := ‖(dhC ν).toBoundedContinuousFunction‖
      refine ((dhC μ).integrable.norm.const_mul (C * M')).mono' ?_
        (Filter.Eventually.of_forall fun x => ?_)
      · have hcont : Continuous (fun x : Vec2 => E x * (dhC μ x) * (dhC ν x)) :=
          (hE_cont.mul (dhC μ).continuous).mul (dhC ν).continuous
        have heq : (fun x : Vec2 => E x * (dhC μ x) * (dhC ν x)) =
            fun x : Vec2 => E x * (heightPartial h μ x : ℂ) * (heightPartial h ν x : ℂ) := by
          ext x; simp only [dhC, hC, lineDeriv_toComplex]
        rw [← heq]
        exact hcont.aestronglyMeasurable
      · rw [← lineDeriv_toComplex h μ x, ← lineDeriv_toComplex h ν x, norm_mul, norm_mul]
        calc ‖E x‖ * ‖dhC μ x‖ * ‖dhC ν x‖
            ≤ C * ‖dhC μ x‖ * M' := by
              have h1 : ‖E x‖ * ‖dhC μ x‖ ≤ C * ‖dhC μ x‖ :=
                mul_le_mul_of_nonneg_right (hC_bd x) (norm_nonneg _)
              have h2 : ‖dhC ν x‖ ≤ M' := (dhC ν).toBoundedContinuousFunction.norm_coe_le_norm x
              exact mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg hC0 (norm_nonneg _))
          _ = C * M' * ‖dhC μ x‖ := by ring
    have hibp : ∀ μ ν : Fin 2,
        ∫ x : Vec2, E x * ((-I) * ((k - k0) ν : ℂ) * dhC μ x + ddhC μ ν x) =
          -(shiftFactor qv k k0) *
            ∫ x : Vec2, E x * (heightPartial h μ x : ℂ) * (heightPartial h ν x : ℂ) := by
      intro μ ν
      have hfg : Integrable (fun x : Vec2 => E x * dhC μ x) := hint_E_d μ
      have hfg' : Integrable (fun x : Vec2 => E x * fderiv ℝ (dhC μ : Vec2 → ℂ) x (eVec ν)) := by
        simpa [ddhC, SchwartzMap.lineDerivOp_apply_eq_fderiv] using hint_E_dd μ ν
      have hf'g : Integrable (fun x : Vec2 => fderiv ℝ E x (eVec ν) * dhC μ x) := by
        have heq : (fun x : Vec2 => fderiv ℝ E x (eVec ν) * dhC μ x) =
            fun x : Vec2 => (I * ((k0 - k) ν : ℂ)) * (E x * dhC μ x) +
              shiftFactor qv k k0 * (E x * (heightPartial h μ x : ℂ) * (heightPartial h ν x : ℂ)) := by
          ext x
          rw [hE_deriv_dir ν x, lineDeriv_toComplex]
          ring
        rw [heq]
        exact ((hint_E_d μ).const_mul _).add ((hint_E_d_d μ ν).const_mul _)
      have hparts := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (v := eVec ν)
        hf'g hfg' hfg (fun x _ => (hE_fderiv x).differentiableAt)
        (fun x _ => (dhC μ).differentiableAt)
      have hparts' : ∫ x : Vec2, E x * ddhC μ ν x =
          -((I * ((k0 - k) ν : ℂ)) * (∫ x : Vec2, E x * dhC μ x) +
            shiftFactor qv k k0 *
              (∫ x : Vec2, E x * (heightPartial h μ x : ℂ) * (heightPartial h ν x : ℂ))) := by
        have hdd_eq : (fun x : Vec2 => E x * ddhC μ ν x) =
            fun x : Vec2 => E x * fderiv ℝ (dhC μ : Vec2 → ℂ) x (eVec ν) := rfl
        rw [hdd_eq, hparts]
        congr 1
        have heq : (fun x : Vec2 => fderiv ℝ E x (eVec ν) * dhC μ x) =
            fun x : Vec2 => (I * ((k0 - k) ν : ℂ)) * (E x * dhC μ x) +
              shiftFactor qv k k0 * (E x * (heightPartial h μ x : ℂ) * (heightPartial h ν x : ℂ)) := by
          ext x
          rw [hE_deriv_dir ν x, lineDeriv_toComplex]
          ring
        rw [heq, integral_add ((hint_E_d μ).const_mul _) ((hint_E_d_d μ ν).const_mul _),
          integral_const_mul, integral_const_mul]
      have hsplit : (fun x : Vec2 => E x * ((-I) * ((k - k0) ν : ℂ) * dhC μ x + ddhC μ ν x)) =
          fun x : Vec2 => ((-I) * ((k - k0) ν : ℂ)) * (E x * dhC μ x) + E x * ddhC μ ν x := by
        ext x; ring
      rw [hsplit, integral_add ((hint_E_d μ).const_mul _) (hint_E_dd μ ν), integral_const_mul, hparts']
      have hsub : ((k - k0) ν : ℂ) = -((k0 - k) ν : ℂ) := by
        have : (k - k0) ν = -((k0 - k) ν) := by
          simp [PiLp.sub_apply]
        exact_mod_cast this
      rw [hsub]
      ring
    -- Step 5: Assemble ssaSecondTerm and match curvatureTerm
    unfold ssaSecondTerm curvatureTerm
    simp_rw [hinner_eval]
    have hpull_x : (fun x : Vec2 =>
        Complex.exp (I * (inner ℝ (k0 - k) x : ℂ)) * Complex.exp (shiftFactor qv k k0 * (h x : ℂ)) *
          (-(I / 4) * (-(2 * s)⁻¹ * ∑ μ, ∑ ν, (Dm μ ν + Dm ν μ) *
            ((-I) * ((k - k0) ν : ℂ) * dhC μ x + ddhC μ ν x)))) =
        fun x : Vec2 => (-(I / 4) * -(2 * s)⁻¹) *
          ∑ μ, ∑ ν, (Dm μ ν + Dm ν μ) *
            (E x * ((-I) * ((k - k0) ν : ℂ) * dhC μ x + ddhC μ ν x)) := by
      ext x
      change E x * (-(I / 4) * (-(2 * s)⁻¹ * ∑ μ, ∑ ν, (Dm μ ν + Dm ν μ) *
          ((-I) * ((k - k0) ν : ℂ) * dhC μ x + ddhC μ ν x))) = _
      rw [← mul_assoc (-(I / 4)), mul_left_comm (E x)]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ν _ => ?_
      ring
    have hint_ibp_term : ∀ μ ν : Fin 2, Integrable (fun x : Vec2 =>
        (Dm μ ν + Dm ν μ) * (E x * ((-I) * ((k - k0) ν : ℂ) * dhC μ x + ddhC μ ν x))) := by
      intro μ ν
      have hsplit : (fun x : Vec2 =>
            (Dm μ ν + Dm ν μ) * (E x * ((-I) * ((k - k0) ν : ℂ) * dhC μ x + ddhC μ ν x))) =
          fun x : Vec2 => (Dm μ ν + Dm ν μ) *
            (((-I) * ((k - k0) ν : ℂ)) * (E x * dhC μ x) + E x * ddhC μ ν x) := by
        ext x; ring
      rw [hsplit]
      exact (((hint_E_d μ).const_mul _).add (hint_E_dd μ ν)).const_mul _
    rw [hpull_x, integral_const_mul,
      integral_finsetSum _ fun μ _ => integrable_finsetSum _ fun ν _ => hint_ibp_term μ ν]
    have hsum_ibp :
        (∑ μ : Fin 2, ∫ x : Vec2, ∑ ν : Fin 2,
            (Dm μ ν + Dm ν μ) * (E x * ((-I) * ((k - k0) ν : ℂ) * dhC μ x + ddhC μ ν x))) =
          -(shiftFactor qv k k0) * (2 * ∑ μ, ∑ ν, Dm μ ν *
            ∫ x : Vec2, E x * (heightPartial h μ x : ℂ) * (heightPartial h ν x : ℂ)) := by
      have h1 : ∀ μ : Fin 2,
          (∫ x : Vec2, ∑ ν : Fin 2,
              (Dm μ ν + Dm ν μ) * (E x * ((-I) * ((k - k0) ν : ℂ) * dhC μ x + ddhC μ ν x))) =
            -(shiftFactor qv k k0) * ∑ ν : Fin 2, (Dm μ ν + Dm ν μ) *
              ∫ x : Vec2, E x * (heightPartial h μ x : ℂ) * (heightPartial h ν x : ℂ) := by
        intro μ
        rw [integral_finsetSum _ fun ν _ => hint_ibp_term μ ν, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ν _ => ?_
        rw [integral_const_mul, hibp μ ν]
        ring
      simp_rw [h1]
      rw [← Finset.mul_sum]
      congr 1
      have hsym : (∑ μ : Fin 2, ∑ ν : Fin 2, (Dm μ ν + Dm ν μ) *
            ∫ x : Vec2, E x * (heightPartial h μ x : ℂ) * (heightPartial h ν x : ℂ)) =
          (∑ μ : Fin 2, ∑ ν : Fin 2, Dm μ ν *
            ∫ x : Vec2, E x * (heightPartial h μ x : ℂ) * (heightPartial h ν x : ℂ)) +
          (∑ μ : Fin 2, ∑ ν : Fin 2, Dm ν μ *
            ∫ x : Vec2, E x * (heightPartial h μ x : ℂ) * (heightPartial h ν x : ℂ)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ν _ => ?_
        ring
      rw [hsym]
      have hcomm : (∑ μ : Fin 2, ∑ ν : Fin 2, Dm ν μ *
            ∫ x : Vec2, E x * (heightPartial h μ x : ℂ) * (heightPartial h ν x : ℂ)) =
          ∑ μ : Fin 2, ∑ ν : Fin 2, Dm μ ν *
            ∫ x : Vec2, E x * (heightPartial h μ x : ℂ) * (heightPartial h ν x : ℂ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
        congr 1; congr 1; ext x; ring
      rw [hcomm]; ring
    rw [hsum_ibp]
    -- Expand RHS curvatureTerm
    have hrhs_eq :
        (∫ x : Vec2, Complex.exp (I * (inner ℝ (k0 - k) x : ℂ)) *
            Complex.exp (shiftFactor qv k k0 * (h x : ℂ)) *
            ((1 / 2) * ∑ μ, ∑ ν, Dm μ ν * (heightPartial h μ x : ℂ) * (heightPartial h ν x : ℂ))) =
          (1 / 2) * ∑ μ, ∑ ν, Dm μ ν *
            ∫ x : Vec2, E x * (heightPartial h μ x : ℂ) * (heightPartial h ν x : ℂ) := by
      have hrew : (fun x : Vec2 => Complex.exp (I * (inner ℝ (k0 - k) x : ℂ)) *
            Complex.exp (shiftFactor qv k k0 * (h x : ℂ)) *
            ((1 / 2) * ∑ μ, ∑ ν, Dm μ ν * (heightPartial h μ x : ℂ) * (heightPartial h ν x : ℂ))) =
          fun x : Vec2 => (1 / 2) * ∑ μ, ∑ ν,
            Dm μ ν * (E x * (heightPartial h μ x : ℂ) * (heightPartial h ν x : ℂ)) := by
        ext x
        change E x * ((1 / 2) * ∑ μ, ∑ ν, Dm μ ν * (heightPartial h μ x : ℂ) * (heightPartial h ν x : ℂ)) = _
        rw [mul_left_comm (E x), Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ν _ => ?_
        ring
      rw [hrew, integral_const_mul]
      congr 1
      rw [integral_finsetSum (s := Finset.univ)
          (f := fun μ x => ∑ ν, Dm μ ν * (E x * (heightPartial h μ x : ℂ) * (heightPartial h ν x : ℂ)))
          (fun μ _ => integrable_finsetSum Finset.univ fun ν _ => (hint_E_d_d μ ν).const_mul _)]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [integral_finsetSum (s := Finset.univ)
          (f := fun ν x => Dm μ ν * (E x * (heightPartial h μ x : ℂ) * (heightPartial h ν x : ℂ)))
          (fun ν _ => (hint_E_d_d μ ν).const_mul _)]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [integral_const_mul]
    change 2 * s / (qv k + qv k0) * (-(I / 4) * -(2 * s)⁻¹ *
      (-(shiftFactor qv k k0) * (2 * ∑ μ, ∑ ν, Dm μ ν *
        ∫ x : Vec2, E x * (heightPartial h μ x : ℂ) * (heightPartial h ν x : ℂ)))) =
      ∫ x : Vec2, Complex.exp (I * (inner ℝ (k0 - k) x : ℂ)) *
        Complex.exp (shiftFactor qv k k0 * (h x : ℂ)) *
        ((1 / 2) * ∑ μ, ∑ ν, Dm μ ν * (heightPartial h μ x : ℂ) * (heightPartial h ν x : ℂ))
    rw [hrhs_eq]
    unfold shiftFactor
    field_simp [hs, hq]
    ring_nf
    rw [Complex.I_sq]
    ring
