-- Prove2me | solution 1 for HeavyTailedNoise.Fradin.original_theorem31_constants
-- status  : ACCEPTED   (prove)
-- author  : @xiong-zx
-- created : 2026-11-27T07:00:27.133223+00:00
-- url     : https://prove2.me/submissions/be6ac0d8-1e7e-4ba0-ae53-eae11490c6a1

import Definitions.hex_25.hex_38.Def_FradinV2Theorem31Model
set_option autoImplicit false

/-
MIT License

Copyright (c) 2026 Zhixiao Xiong

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

-- From HeavyTailedNoise.Model.Basic
section
/-!
The shared gradient-only finite-budget interface. This file states no lower-bound theorem.
`N` counts returned vectors; the arbitrary output is a further decision with no response.
-/

open MeasureTheory

noncomputable section

namespace HeavyTailedNoise


abbrev Transcript (d n : ℕ) := Fin n → Point d × Point d







/-- One measurable decision rule for every history length; only the first `N` are used. -/
structure RandomAlgorithm (d N : ℕ) (Private : Type*) [MeasurableSpace Private] where
  privateLaw : Measure Private
  private_probability : IsProbabilityMeasure privateLaw
  decide : (t : ℕ) → Private → Transcript d t → Point d
  measurable_decide : ∀ t, Measurable
    (fun z : Private × Transcript d t => decide t z.1 z.2)
  output : Private → Transcript d N → Point d
  measurable_output : Measurable
    (fun z : Private × Transcript d N => output z.1 z.2)

/-- The `n` seed coordinates are used once each, after their respective decisions. -/
def runTranscript {d N : ℕ} {Seed : Type*} [MeasurableSpace Seed]
    {Private : Type*} [MeasurableSpace Private]
    (O : GradientOracle d Seed) (A : RandomAlgorithm d N Private) (r : Private) :
    (n : ℕ) → (Fin n → Seed) → Transcript d n
  | 0, _ => fun i => i.elim0
  | n + 1, seeds =>
    let history := runTranscript O A r n (fun i => seeds i.castSucc)
    let x := A.decide n r history
    Fin.snoc history (x, O.response x (seeds (Fin.last n)))



/-- Expected gradient norm, extended to `∞` when it is not integrable. -/
def risk {d N : ℕ} {Seed : Type*} [MeasurableSpace Seed]
    {Private : Type*} [MeasurableSpace Private]
    {p q Δ σ Lbar : ℝ} (I : Admissible d Seed p q Δ σ Lbar)
    (A : RandomAlgorithm d N Private) : ENNReal :=
  ∫⁻ r, ∫⁻ seeds,
    ENNReal.ofReal ‖I.objective.grad
      (A.output r (runTranscript I.oracle A r N seeds))‖
    ∂freshSeedLaw I.oracle N ∂A.privateLaw

end HeavyTailedNoise
end

-- From HeavyTailedNoise.Analysis.FrameCoordinates
section
namespace HeavyTailedNoise

open Set Filter
open scoped BigOperators Topology Classical
noncomputable section

def frameCoordinates {d T : ℕ} (U : Fin T → Point d) (y : Point d) (i : Fin T) : ℝ :=
  inner ℝ (U i) y

/-- Span of any selected finite set of frame vectors. -/
def selectedFrameSpan {d T : ℕ} (U : Fin T → Point d) (s : Finset (Fin T)) :
    Submodule ℝ (Point d) := Submodule.span ℝ (U '' (s : Set (Fin T)))

/-- Explicit residual after removing the selected frame coordinates. Its
orthogonal-projection interpretation requires and is proved from orthonormality. -/
def frameOrthogonalResidual {d T : ℕ} (U : Fin T → Point d) (s : Finset (Fin T))
    (y : Point d) : Point d :=
  y - ∑ i ∈ s, frameCoordinates U y i • U i

theorem selectedFrame_sum_mem {d T : ℕ} (U : Fin T → Point d) (s : Finset (Fin T))
    (y : Point d) :
    (∑ i ∈ s, frameCoordinates U y i • U i) ∈ selectedFrameSpan U s := by
  apply Submodule.sum_mem
  intro i hi
  apply Submodule.smul_mem
  exact Submodule.subset_span ⟨i, hi, rfl⟩

theorem frameOrthogonalResidual_mem_orthogonal {d T : ℕ} {U : Fin T → Point d}
    (hU : Orthonormal ℝ U) (s : Finset (Fin T)) (y : Point d) :
    frameOrthogonalResidual U s y ∈ (selectedFrameSpan U s)ᗮ := by
  have hinner : ∀ i ∈ s, inner ℝ (U i) (frameOrthogonalResidual U s y) = 0 := by
    intro i hi
    unfold frameOrthogonalResidual
    rw [inner_sub_right, hU.inner_right_sum (frameCoordinates U y) hi]
    simp [frameCoordinates]
  have hle : selectedFrameSpan U s ≤
      (innerSL ℝ (frameOrthogonalResidual U s y)).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    change inner ℝ (frameOrthogonalResidual U s y) (U i) = 0
    rw [real_inner_comm]
    exact hinner i hi
  apply (Submodule.mem_orthogonal' _ _).mpr
  intro w hw
  exact hle hw

/-- Exact identification with the manuscript's orthogonal-complement projector. -/
theorem frameOrthogonalResidual_eq_starProjection {d T : ℕ} {U : Fin T → Point d}
    (hU : Orthonormal ℝ U) (s : Finset (Fin T)) (y : Point d) :
    frameOrthogonalResidual U s y = ((selectedFrameSpan U s)ᗮ).starProjection y := by
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (frameOrthogonalResidual_mem_orthogonal hU s y)
  intro w hw
  have heq : y - frameOrthogonalResidual U s y =
      ∑ i ∈ s, frameCoordinates U y i • U i := by
    simp [frameOrthogonalResidual]
  rw [heq]
  exact Submodule.inner_right_of_mem_orthogonal (selectedFrame_sum_mem U s y) hw

theorem frameOrthogonalResidual_norm_sq {d T : ℕ} {U : Fin T → Point d}
    (hU : Orthonormal ℝ U) (s : Finset (Fin T)) (y : Point d) :
    ‖frameOrthogonalResidual U s y‖ ^ 2 =
      ‖y‖ ^ 2 - ∑ i ∈ s, (frameCoordinates U y i) ^ 2 := by
  have hnorm : ‖∑ i ∈ s, frameCoordinates U y i • U i‖ ^ 2 =
      ∑ i ∈ s, (frameCoordinates U y i) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simpa [pow_two] using hU.inner_sum (frameCoordinates U y) (frameCoordinates U y) s
  have hcross : inner ℝ y (∑ i ∈ s, frameCoordinates U y i • U i) =
      ∑ i ∈ s, (frameCoordinates U y i) ^ 2 := by
    rw [inner_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [inner_smul_right, real_inner_comm (U i) y]
    simp [frameCoordinates, pow_two]
  unfold frameOrthogonalResidual
  rw [norm_sub_sq_real, hcross, hnorm]
  ring

/-- The exact manuscript residual σ, with the prefix indexed inclusively. -/
theorem contDiff_frameCoordinates_two {d T : ℕ} (U : Fin T → Point d) :
    ContDiff ℝ 2 (frameCoordinates U) := by
  unfold frameCoordinates
  apply contDiff_pi.mpr
  intro i
  exact contDiff_const.inner ℝ contDiff_id

theorem contDiff_frameOrthogonalResidual_two {d T : ℕ} (U : Fin T → Point d)
    (s : Finset (Fin T)) : ContDiff ℝ 2 (frameOrthogonalResidual U s) := by
  unfold frameOrthogonalResidual
  apply contDiff_id.sub
  apply ContDiff.sum
  intro i hi
  exact ((contDiff_pi.mp (contDiff_frameCoordinates_two U)) i).smul contDiff_const


end

end HeavyTailedNoise
end

-- From HeavyTailedNoise.Analysis.CarmonCoordinates
section
namespace HeavyTailedNoise

open Set Filter
open scoped BigOperators Topology Classical
noncomputable section

def chainPredecessor {T : ℕ} (z : Fin T → ℝ) (k : Fin T) : ℝ :=
  if h : k.val = 0 then 1 else z ⟨k.val - 1, by omega⟩

theorem contDiff_chainPredecessor {T : ℕ} (k : Fin T) :
    ContDiff ℝ 2 (fun z : Fin T → ℝ => chainPredecessor z k) := by
  unfold chainPredecessor
  split <;> fun_prop

def chainPredecessorVector {d T : ℕ} (U : Fin T → Point d) (k : Fin T) : Point d :=
  if h : k.val = 0 then 0 else U ⟨k.val - 1, by omega⟩

theorem hasFDerivAt_chainPredecessor_pullback {d T : ℕ} (U : Fin T → Point d)
    (k : Fin T) (y : Point d) :
    HasFDerivAt (fun x => chainPredecessor (frameCoordinates U x) k)
      (innerSL ℝ (chainPredecessorVector U k)) y := by
  by_cases hk : k.val = 0
  · simpa [chainPredecessor, chainPredecessorVector, hk] using
      (hasFDerivAt_const (𝕜 := ℝ) (c := (1 : ℝ)) (x := y))
  · simpa [chainPredecessor, chainPredecessorVector, frameCoordinates, hk] using
      (innerSL ℝ (U ⟨k.val - 1, by omega⟩)).hasFDerivAt (x := y)

theorem chainPredecessorVector_norm_le {d T : ℕ} {U : Fin T → Point d}
    (hU : Orthonormal ℝ U) (k : Fin T) : ‖chainPredecessorVector U k‖ ≤ 1 := by
  by_cases hk : k.val = 0
  · simp [chainPredecessorVector, hk]
  · simp [chainPredecessorVector, hk, hU.norm_eq_one]

theorem chainPredecessorVector_orthogonal {d T : ℕ} {U : Fin T → Point d}
    (hU : Orthonormal ℝ U) (k : Fin T) :
    inner ℝ (chainPredecessorVector U k) (U k) = 0 := by
  by_cases hk : k.val = 0
  · simp [chainPredecessorVector, hk]
  · unfold chainPredecessorVector
    simp only [dif_neg hk]
    apply hU.inner_eq_zero
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_mk] at hv
    omega


end

end HeavyTailedNoise
end

-- From HeavyTailedNoise.Analysis.CarmonPhi
section
/-!
The exact scalar `Φ` in Section 2.1 of the frozen gated Haar-chain construction:
`Φ(t) = sqrt(exp 1) * ∫ s ∈ (-∞, t], exp(-s² / 2) ds`.
All normalization constants are retained. The local `0.792` estimate is proved
by comparison with a polynomial, not by numerical integration.
-/

namespace HeavyTailedNoise

open MeasureTheory Set Filter
open scoped Topology ContDiff

noncomputable section

/-- The manuscript's improper Gaussian integral, represented as a Lebesgue
set integral on the left half-line. -/
def carmonPhi (t : ℝ) : ℝ :=
  Real.sqrt (Real.exp 1) * ∫ s in Iic t, Real.exp (-s ^ 2 / 2)

lemma integrable_carmonPhi_kernel :
    Integrable (fun s : ℝ => Real.exp (-s ^ 2 / 2)) := by
  have heq : (fun s : ℝ => Real.exp (-(1 / 2 : ℝ) * s ^ 2)) =
      (fun s : ℝ => Real.exp (-s ^ 2 / 2)) := by
    funext s
    congr 1
    ring
  rw [← heq]
  exact integrable_exp_neg_mul_sq (by norm_num)

/-- Equality with the manuscript's improper integral: as its finite lower
endpoint tends to minus infinity, the normalized integrals tend to this exact Φ. -/
theorem tendsto_carmonPhi_improper (t : ℝ) :
    Tendsto (fun a : ℝ => Real.sqrt (Real.exp 1) *
      ∫ s in a..t, Real.exp (-s ^ 2 / 2)) atBot (𝓝 (carmonPhi t)) := by
  exact (intervalIntegral_tendsto_integral_Iic t
    integrable_carmonPhi_kernel.integrableOn tendsto_id).const_mul
      (Real.sqrt (Real.exp 1))

theorem carmonPhi_eq_improper_integral (t : ℝ) :
    carmonPhi t = limUnder atBot (fun a : ℝ => Real.sqrt (Real.exp 1) *
      ∫ s in a..t, Real.exp (-s ^ 2 / 2)) :=
  (tendsto_carmonPhi_improper t).limUnder_eq.symm

lemma continuous_carmonPhi_kernel :
    Continuous (fun s : ℝ => Real.exp (-s ^ 2 / 2)) := by fun_prop

/-- Difference identity connecting the exact half-line definition to the
ordinary interval integral used by the fundamental theorem of calculus. -/
theorem carmonPhi_sub (a b : ℝ) :
    carmonPhi b - carmonPhi a =
      Real.sqrt (Real.exp 1) * ∫ s in a..b, Real.exp (-s ^ 2 / 2) := by
  unfold carmonPhi
  rw [← mul_sub, intervalIntegral.integral_Iic_sub_Iic
    integrable_carmonPhi_kernel.integrableOn integrable_carmonPhi_kernel.integrableOn]

theorem hasDerivAt_carmonPhi (t : ℝ) :
    HasDerivAt carmonPhi (Real.sqrt (Real.exp 1) * Real.exp (-t ^ 2 / 2)) t := by
  have heq : carmonPhi = (fun u => carmonPhi 0 +
      Real.sqrt (Real.exp 1) * ∫ s in (0 : ℝ)..u, Real.exp (-s ^ 2 / 2)) := by
    funext u
    rw [← carmonPhi_sub 0 u]
    ring
  rw [heq]
  exact ((intervalIntegral.integral_hasDerivAt_right
    integrable_carmonPhi_kernel.intervalIntegrable
    continuous_carmonPhi_kernel.stronglyMeasurable.stronglyMeasurableAtFilter
    continuous_carmonPhi_kernel.continuousAt).const_mul
      (Real.sqrt (Real.exp 1))).const_add (carmonPhi 0)

theorem deriv_carmonPhi (t : ℝ) :
    deriv carmonPhi t = Real.sqrt (Real.exp 1) * Real.exp (-t ^ 2 / 2) :=
  (hasDerivAt_carmonPhi t).deriv

theorem differentiable_carmonPhi : Differentiable ℝ carmonPhi :=
  fun t => (hasDerivAt_carmonPhi t).differentiableAt

theorem contDiff_carmonPhi : ContDiff ℝ ∞ carmonPhi := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨differentiable_carmonPhi, ?_⟩
  have heq : deriv carmonPhi =
      (fun t : ℝ => Real.sqrt (Real.exp 1) * Real.exp (-t ^ 2 / 2)) :=
    funext deriv_carmonPhi
  rw [heq]
  fun_prop

theorem contDiff_carmonPhi_two : ContDiff ℝ 2 carmonPhi :=
  contDiff_carmonPhi.of_le (WithTop.coe_le_coe.mpr (show (2 : ENat) ≤ ⊤ from le_top))

theorem deriv_carmonPhi_pos (t : ℝ) : 0 < deriv carmonPhi t := by
  rw [deriv_carmonPhi]
  exact mul_pos (Real.sqrt_pos.mpr (Real.exp_pos 1)) (Real.exp_pos _)

theorem strictMono_carmonPhi : StrictMono carmonPhi :=
  strictMono_of_deriv_pos deriv_carmonPhi_pos

theorem carmonPhi_pos (t : ℝ) : 0 < carmonPhi t := by
  have : NeZero (volume.restrict (Iic t)) := ⟨by
    intro h
    have hh := congrArg (fun μ : Measure ℝ => μ univ) h
    simp at hh⟩
  exact mul_pos (Real.sqrt_pos.mpr (Real.exp_pos 1))
    (integral_exp_pos integrable_carmonPhi_kernel.integrableOn)

theorem hasDerivAt_deriv_carmonPhi (t : ℝ) :
    HasDerivAt (deriv carmonPhi)
      (-t * Real.sqrt (Real.exp 1) * Real.exp (-t ^ 2 / 2)) t := by
  have heq : deriv carmonPhi =
      (fun u : ℝ => Real.sqrt (Real.exp 1) * Real.exp (-u ^ 2 / 2)) :=
    funext deriv_carmonPhi
  rw [heq]
  convert! ((((hasDerivAt_id t).pow 2).neg.div_const 2).exp.const_mul
    (Real.sqrt (Real.exp 1))) using 1 <;> simp [Pi.pow_apply, Pi.neg_apply] <;> ring

theorem second_deriv_carmonPhi (t : ℝ) :
    deriv (deriv carmonPhi) t =
      -t * Real.sqrt (Real.exp 1) * Real.exp (-t ^ 2 / 2) :=
  (hasDerivAt_deriv_carmonPhi t).deriv

lemma carmonPhi_sqrt_exp_one_lt : Real.sqrt (Real.exp 1) < (33 / 20 : ℝ) := by
  have hs := Real.sq_sqrt (Real.exp_pos 1).le
  have hn := Real.sqrt_nonneg (Real.exp 1)
  have he := Real.exp_one_lt_d9
  nlinarith

/-- The alternating quadratic bound needed only at nonnegative arguments. -/
lemma carmonPhi_exp_neg_le_quadratic {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
  let r : ℝ → ℝ := fun v => 1 - v + v ^ 2 / 2 - Real.exp (-v)
  have hr (v : ℝ) : HasDerivAt r (-1 + v + Real.exp (-v)) v := by
    dsimp [r]
    convert! (((hasDerivAt_const v (1 : ℝ)).sub (hasDerivAt_id v)).add
      (((hasDerivAt_id v).pow 2).div_const 2)).sub
        ((hasDerivAt_id v).neg.exp) using 1 <;> simp [Pi.pow_apply, Pi.neg_apply] <;> ring
  have hm : Monotone r := by
    apply monotone_of_deriv_nonneg (fun v => (hr v).differentiableAt)
    intro v
    rw [(hr v).deriv]
    linarith [Real.add_one_le_exp (-v)]
  have h := hm hu
  dsimp [r] at h
  simp only [neg_zero, Real.exp_zero, zero_pow, zero_div, sub_zero, add_zero,
    sub_self] at h
  linarith

lemma carmonPhi_kernel_le_polynomial (s : ℝ) :
    Real.exp (-s ^ 2 / 2) ≤ 1 - s ^ 2 / 2 + s ^ 4 / 8 := by
  have h := carmonPhi_exp_neg_le_quadratic (u := s ^ 2 / 2) (by positivity)
  convert h using 1 <;> ring

lemma carmonPhi_polynomial_integral (a b : ℝ) :
    (∫ s in a..b, (1 - s ^ 2 / 2 + s ^ 4 / 8 : ℝ)) =
      (b - b ^ 3 / 6 + b ^ 5 / 40) - (a - a ^ 3 / 6 + a ^ 5 / 40) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro s hs
    convert! ((hasDerivAt_id s).sub (((hasDerivAt_id s).pow 3).div_const 6)).add
      (((hasDerivAt_id s).pow 5).div_const 40) using 1 <;>
        simp [Pi.pow_apply, Pi.neg_apply] <;> ring
  · exact (show Continuous (fun s : ℝ => 1 - s ^ 2 / 2 + s ^ 4 / 8) by
      fun_prop).intervalIntegrable _ _

lemma carmonPhi_half_integral_bound :
    (∫ s in (0 : ℝ)..(1 / 2 : ℝ), Real.exp (-s ^ 2 / 2)) ≤ 1843 / 3840 := by
  have h := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1 / 2)
    integrable_carmonPhi_kernel.intervalIntegrable
    (show IntervalIntegrable (fun s : ℝ => 1 - s ^ 2 / 2 + s ^ 4 / 8)
      volume 0 (1 / 2) from (by fun_prop : Continuous _).intervalIntegrable _ _)
    (fun s _ => carmonPhi_kernel_le_polynomial s)
  rw [carmonPhi_polynomial_integral] at h
  norm_num at h ⊢
  exact h

lemma carmonPhi_neg_half_integral_bound :
    (∫ s in (-1 / 2 : ℝ)..(0 : ℝ), Real.exp (-s ^ 2 / 2)) ≤ 1843 / 3840 := by
  have h := intervalIntegral.integral_mono_on (by norm_num : (-1 / 2 : ℝ) ≤ 0)
    integrable_carmonPhi_kernel.intervalIntegrable
    (show IntervalIntegrable (fun s : ℝ => 1 - s ^ 2 / 2 + s ^ 4 / 8)
      volume (-1 / 2) 0 from (by fun_prop : Continuous _).intervalIntegrable _ _)
    (fun s _ => carmonPhi_kernel_le_polynomial s)
  rw [carmonPhi_polynomial_integral] at h
  norm_num at h ⊢
  exact h

theorem carmonPhi_half_increment_lt : carmonPhi (1 / 2) - carmonPhi 0 < (99 / 125 : ℝ) := by
  rw [carmonPhi_sub]
  calc
    _ ≤ Real.sqrt (Real.exp 1) * (1843 / 3840 : ℝ) :=
      mul_le_mul_of_nonneg_left carmonPhi_half_integral_bound (Real.sqrt_nonneg _)
    _ < (33 / 20 : ℝ) * (1843 / 3840) :=
      mul_lt_mul_of_pos_right carmonPhi_sqrt_exp_one_lt (by norm_num)
    _ < 99 / 125 := by norm_num

theorem carmonPhi_neg_half_increment_lt :
    carmonPhi 0 - carmonPhi (-1 / 2) < (99 / 125 : ℝ) := by
  rw [carmonPhi_sub]
  calc
    _ ≤ Real.sqrt (Real.exp 1) * (1843 / 3840 : ℝ) :=
      mul_le_mul_of_nonneg_left carmonPhi_neg_half_integral_bound (Real.sqrt_nonneg _)
    _ < (33 / 20 : ℝ) * (1843 / 3840) :=
      mul_lt_mul_of_pos_right carmonPhi_sqrt_exp_one_lt (by norm_num)
    _ < 99 / 125 := by norm_num

/-- The manuscript's `0.792` bound, uniformly on the closed half-unit window. -/
theorem carmonPhi_local_increment_abs_lt {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |carmonPhi t - carmonPhi 0| < (99 / 125 : ℝ) := by
  obtain ⟨hleft, hright⟩ := abs_le.mp ht
  apply abs_lt.mpr
  constructor
  · have h := strictMono_carmonPhi.monotone hleft
    have hb := carmonPhi_neg_half_increment_lt
    linarith
  · have h := strictMono_carmonPhi.monotone hright
    have hb := carmonPhi_half_increment_lt
    linarith

/-- The two exact brackets in `q_k` are positive for `κ = 1`. This discharges
the Φ positivity premise used by `GateSupport.chainGateTerm_zero_iff`. -/
theorem carmonPhi_correction_brackets_pos {t : ℝ} (ht : |t| < 1 / 2) :
    0 < carmonPhi t - carmonPhi 0 + 1 ∧
      0 < carmonPhi 0 - carmonPhi (-t) + 1 := by
  have h := abs_lt.mp (carmonPhi_local_increment_abs_lt ht.le)
  have hn := abs_lt.mp (carmonPhi_local_increment_abs_lt
    (t := -t) (by simpa using ht.le))
  constructor <;> linarith

end

theorem abs_deriv_carmonPhi_le (t : ℝ) : |deriv carmonPhi t| ≤ (33 / 20 : ℝ) := by
  rw [abs_of_pos (deriv_carmonPhi_pos t), deriv_carmonPhi]
  have he : Real.exp (-t ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
  calc
    _ ≤ Real.sqrt (Real.exp 1) * 1 :=
      mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg _)
    _ ≤ 33 / 20 := by simpa using carmonPhi_sqrt_exp_one_lt.le

theorem abs_second_deriv_carmonPhi_le_one (t : ℝ) :
    |deriv (deriv carmonPhi) t| ≤ 1 := by
  rw [second_deriv_carmonPhi]
  have he : (Real.exp (-t ^ 2 / 2)) ^ 2 = Real.exp (-t ^ 2) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hsq : (-t * Real.sqrt (Real.exp 1) * Real.exp (-t ^ 2 / 2)) ^ 2 =
      Real.exp 1 * (t ^ 2 * Real.exp (-t ^ 2)) := by
    calc
      _ = t ^ 2 * (Real.sqrt (Real.exp 1)) ^ 2 * (Real.exp (-t ^ 2 / 2)) ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt (Real.exp_pos 1).le, he]; ring
  apply (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).mp
  rw [sq_abs, hsq]
  calc
    _ ≤ Real.exp 1 * Real.exp (-1) :=
      mul_le_mul_of_nonneg_left (Real.mul_exp_neg_le_exp_neg_one (t ^ 2)) (Real.exp_pos 1).le
    _ = (1 : ℝ) ^ 2 := by rw [Real.exp_neg]; field_simp [(Real.exp_pos 1).ne']


end HeavyTailedNoise
end

-- From HeavyTailedNoise.Analysis.CarmonScalar
section
/-!
Scalar functions for the Carmon chain in the frozen gated Haar construction.
The threshold is exactly `1/2`; no surrogate transition function is used.
-/

open Filter Set
open scoped Topology

noncomputable section

namespace HeavyTailedNoise

/-- The Carmon cutoff before the affine change of variables. -/
def carmonPsiBase (u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else Real.exp (1 - u⁻¹ ^ 2)

/-- `Ψ(t)=0` for `t≤1/2`, and `exp(1-(2t-1)⁻²)` otherwise. -/
def carmonPsi (t : ℝ) : ℝ := carmonPsiBase (2 * t - 1)

lemma carmonPsiBase_zero_of_nonpos {u : ℝ} (hu : u ≤ 0) :
    carmonPsiBase u = 0 := by simp [carmonPsiBase, hu]

lemma carmonPsiBase_eq_exp_of_pos {u : ℝ} (hu : 0 < u) :
    carmonPsiBase u = Real.exp (1 - u⁻¹ ^ 2) := by
  simp [carmonPsiBase, not_le.mpr hu]

lemma carmonPsiBase_nonneg (u : ℝ) : 0 ≤ carmonPsiBase u := by
  rcases le_or_gt u 0 with hu | hu
  · simp [carmonPsiBase_zero_of_nonpos hu]
  · exact le_of_lt (by rw [carmonPsiBase_eq_exp_of_pos hu]; exact Real.exp_pos _)

lemma carmonPsiBase_pos_of_pos {u : ℝ} (hu : 0 < u) :
    0 < carmonPsiBase u := by
  rw [carmonPsiBase_eq_exp_of_pos hu]
  exact Real.exp_pos _

lemma carmonPsi_zero_of_le {t : ℝ} (ht : t ≤ 1 / 2) :
    carmonPsi t = 0 := by
  unfold carmonPsi
  apply carmonPsiBase_zero_of_nonpos
  linarith

lemma carmonPsi_eq_exp_of_gt {t : ℝ} (ht : 1 / 2 < t) :
    carmonPsi t = Real.exp (1 - (2 * t - 1)⁻¹ ^ 2) := by
  unfold carmonPsi
  apply carmonPsiBase_eq_exp_of_pos
  linarith

lemma carmonPsi_nonneg (t : ℝ) : 0 ≤ carmonPsi t :=
  carmonPsiBase_nonneg _

lemma carmonPsi_pos_of_gt {t : ℝ} (ht : 1 / 2 < t) :
    0 < carmonPsi t := by
  unfold carmonPsi
  apply carmonPsiBase_pos_of_pos
  linarith

lemma carmonPsi_one : carmonPsi 1 = 1 := by
  rw [carmonPsi_eq_exp_of_gt (by norm_num : (1 / 2 : ℝ) < 1)]
  norm_num

/-- Strictly below the threshold, `Ψ` is identically zero on an open neighborhood. -/
lemma carmonPsi_eventuallyEq_zero_of_lt {t : ℝ} (ht : t < 1 / 2) :
    carmonPsi =ᶠ[𝓝 t] (fun _ : ℝ => 0) := by
  filter_upwards [Iio_mem_nhds ht] with s hs
  exact carmonPsi_zero_of_le hs.le

lemma carmonPsi_deriv_zero_of_lt {t : ℝ} (ht : t < 1 / 2) :
    deriv carmonPsi t = 0 := by
  have h := (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
    (carmonPsi_eventuallyEq_zero_of_lt ht)
  exact h.deriv

lemma carmonPsi_second_deriv_zero_of_lt {t : ℝ} (ht : t < 1 / 2) :
    deriv (deriv carmonPsi) t = 0 := by
  have heq : deriv carmonPsi =ᶠ[𝓝 t] (fun _ : ℝ => 0) := by
    filter_upwards [Iio_mem_nhds ht] with s hs
    exact carmonPsi_deriv_zero_of_lt hs
  have h := (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq heq
  exact h.deriv

/-- Gaussian rapid decay after inversion: every inverse power is dominated by
`exp (-u⁻²)` as `u ↓ 0`. This is the analytic input for threshold flatness. -/
lemma carmonPsiBase_flat_limit (n : ℕ) :
    Tendsto (fun u : ℝ => u⁻¹ ^ n * Real.exp (-(u⁻¹) ^ 2))
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
  have htop : Tendsto
      (fun v : ℝ => |v| ^ (n : ℝ) * Real.exp (-(1 : ℝ) * v ^ 2))
      atTop (𝓝 (0 : ℝ)) :=
    (tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact (a := (1 : ℝ))
      one_pos (n : ℝ)).mono_left (atTop_le_cocompact (α := ℝ))
  have h := htop.comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu_pos : 0 < u := hu
  simp [Function.comp_apply, abs_of_pos (inv_pos.mpr hu_pos),
    Real.rpow_natCast]

/-- The first derivative exists at the joining point. The right secant slope
is an inverse first power times the Gaussian flat factor. -/
lemma hasDerivAt_carmonPsiBase_zero :
    HasDerivAt carmonPsiBase 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_left_right]
  constructor
  · have heq : (fun u : ℝ => slope carmonPsiBase 0 u)
        =ᶠ[𝓝[<] (0 : ℝ)] (fun _ => (0 : ℝ)) := by
      filter_upwards [self_mem_nhdsWithin] with u hu
      change u < 0 at hu
      rw [slope_def_field, carmonPsiBase_zero_of_nonpos hu.le,
        carmonPsiBase_zero_of_nonpos le_rfl]
      simp
    exact (tendsto_congr' heq).2 tendsto_const_nhds
  · have heq : (fun u : ℝ => slope carmonPsiBase 0 u)
        =ᶠ[𝓝[>] (0 : ℝ)]
          (fun u => Real.exp 1 *
            (u⁻¹ ^ 1 * Real.exp (-(u⁻¹) ^ 2))) := by
      filter_upwards [self_mem_nhdsWithin] with u hu
      change 0 < u at hu
      rw [slope_def_field, carmonPsiBase_eq_exp_of_pos hu,
        carmonPsiBase_zero_of_nonpos le_rfl]
      rw [show 1 - u⁻¹ ^ 2 = 1 + (-(u⁻¹) ^ 2) by ring,
        Real.exp_add]
      simp only [sub_zero, div_eq_mul_inv, pow_one]
      ring
    apply (tendsto_congr' heq).2
    simpa using (carmonPsiBase_flat_limit 1).const_mul (Real.exp 1)

/-- The explicit derivative of the cutoff before the affine change of variables. -/
def carmonPsiBaseFirst (u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else 2 * u⁻¹ ^ 3 * Real.exp (1 - u⁻¹ ^ 2)

lemma hasDerivAt_carmonPsiBase_of_pos {u : ℝ} (hu : 0 < u) :
    HasDerivAt carmonPsiBase (carmonPsiBaseFirst u) u := by
  have hcore : HasDerivAt (fun v : ℝ => 1 - v⁻¹ ^ 2) (2 * u⁻¹ ^ 3) u := by
    have h := ((hasDerivAt_inv hu.ne').pow 2).const_sub (1 : ℝ)
    convert h using 1 <;> first | with_unfolding_all rfl | (norm_num [inv_pow] <;> ring)
  have hlocal : carmonPsiBase =ᶠ[𝓝 u]
      (fun v : ℝ => Real.exp (1 - v⁻¹ ^ 2)) := by
    filter_upwards [Ioi_mem_nhds hu] with v hv
    exact carmonPsiBase_eq_exp_of_pos hv
  convert (hcore.exp).congr_of_eventuallyEq hlocal using 1 <;> try with_unfolding_all rfl
  all_goals (unfold carmonPsiBaseFirst; simp [not_le.mpr hu]; ring)

lemma hasDerivAt_carmonPsiBase_of_neg {u : ℝ} (hu : u < 0) :
    HasDerivAt carmonPsiBase (carmonPsiBaseFirst u) u := by
  have hlocal : carmonPsiBase =ᶠ[𝓝 u] (fun _ : ℝ => 0) := by
    filter_upwards [Iio_mem_nhds hu] with v hv
    exact carmonPsiBase_zero_of_nonpos hv.le
  convert (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hlocal using 1 <;>
    first | with_unfolding_all rfl | simp [carmonPsiBaseFirst, hu.le]

lemma hasDerivAt_carmonPsiBase (u : ℝ) :
    HasDerivAt carmonPsiBase (carmonPsiBaseFirst u) u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · exact hasDerivAt_carmonPsiBase_of_neg hu
  · simpa [carmonPsiBaseFirst] using hasDerivAt_carmonPsiBase_zero
  · exact hasDerivAt_carmonPsiBase_of_pos hu

lemma deriv_carmonPsiBase (u : ℝ) :
    deriv carmonPsiBase u = carmonPsiBaseFirst u :=
  (hasDerivAt_carmonPsiBase u).deriv

lemma carmonPsiBaseFirst_zero_of_nonpos {u : ℝ} (hu : u ≤ 0) :
    carmonPsiBaseFirst u = 0 := by simp [carmonPsiBaseFirst, hu]

lemma carmonPsiBaseFirst_eq_of_pos {u : ℝ} (hu : 0 < u) :
    carmonPsiBaseFirst u = 2 * u⁻¹ ^ 3 * Real.exp (1 - u⁻¹ ^ 2) := by
  simp [carmonPsiBaseFirst, not_le.mpr hu]

/-- The second derivative exists at the joining point; its right secant
slope is controlled by the already proved inverse fourth-power limit. -/
lemma hasDerivAt_carmonPsiBaseFirst_zero :
    HasDerivAt carmonPsiBaseFirst 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_left_right]
  constructor
  · have heq : (fun u : ℝ => slope carmonPsiBaseFirst 0 u)
        =ᶠ[𝓝[<] (0 : ℝ)] (fun _ => (0 : ℝ)) := by
      filter_upwards [self_mem_nhdsWithin] with u hu
      change u < 0 at hu
      rw [slope_def_field, carmonPsiBaseFirst_zero_of_nonpos hu.le,
        carmonPsiBaseFirst_zero_of_nonpos le_rfl]
      simp
    exact (tendsto_congr' heq).2 tendsto_const_nhds
  · have heq : (fun u : ℝ => slope carmonPsiBaseFirst 0 u)
        =ᶠ[𝓝[>] (0 : ℝ)]
          (fun u => (2 * Real.exp 1) *
            (u⁻¹ ^ 4 * Real.exp (-(u⁻¹) ^ 2))) := by
      filter_upwards [self_mem_nhdsWithin] with u hu
      change 0 < u at hu
      rw [slope_def_field, carmonPsiBaseFirst_eq_of_pos hu,
        carmonPsiBaseFirst_zero_of_nonpos le_rfl]
      rw [show 1 - u⁻¹ ^ 2 = 1 + (-(u⁻¹) ^ 2) by ring,
        Real.exp_add]
      simp only [sub_zero, div_eq_mul_inv]
      ring
    apply (tendsto_congr' heq).2
    simpa using (carmonPsiBase_flat_limit 4).const_mul (2 * Real.exp 1)

lemma second_deriv_carmonPsiBase_zero :
    deriv (deriv carmonPsiBase) 0 = 0 := by
  have hfun : deriv carmonPsiBase = carmonPsiBaseFirst := by
    funext u
    exact deriv_carmonPsiBase u
  rw [hfun]
  exact hasDerivAt_carmonPsiBaseFirst_zero.deriv

/-- The explicit second derivative of the cutoff before rescaling. -/
def carmonPsiBaseSecond (u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else
    (4 * u⁻¹ ^ 6 - 6 * u⁻¹ ^ 4) * Real.exp (1 - u⁻¹ ^ 2)

lemma carmonPsiBaseSecond_zero_of_nonpos {u : ℝ} (hu : u ≤ 0) :
    carmonPsiBaseSecond u = 0 := by simp [carmonPsiBaseSecond, hu]

lemma carmonPsiBaseSecond_eq_of_pos {u : ℝ} (hu : 0 < u) :
    carmonPsiBaseSecond u =
      (4 * u⁻¹ ^ 6 - 6 * u⁻¹ ^ 4) * Real.exp (1 - u⁻¹ ^ 2) := by
  simp [carmonPsiBaseSecond, not_le.mpr hu]

lemma hasDerivAt_carmonPsiBaseFirst_of_pos {u : ℝ} (hu : 0 < u) :
    HasDerivAt carmonPsiBaseFirst (carmonPsiBaseSecond u) u := by
  have hlocal : carmonPsiBaseFirst =ᶠ[𝓝 u]
      (fun v : ℝ => 2 * v⁻¹ ^ 3 * carmonPsiBase v) := by
    filter_upwards [Ioi_mem_nhds hu] with v hv
    rw [carmonPsiBaseFirst_eq_of_pos hv, carmonPsiBase_eq_exp_of_pos hv]
  have h := (((hasDerivAt_inv hu.ne').pow 3).const_mul 2).mul
    (hasDerivAt_carmonPsiBase_of_pos hu)
  convert h.congr_of_eventuallyEq hlocal using 1 <;> try with_unfolding_all rfl
  all_goals (rw [carmonPsiBaseSecond_eq_of_pos hu, carmonPsiBase_eq_exp_of_pos hu,
    carmonPsiBaseFirst_eq_of_pos hu]; norm_num [inv_pow] <;> ring)

lemma hasDerivAt_carmonPsiBaseFirst_of_neg {u : ℝ} (hu : u < 0) :
    HasDerivAt carmonPsiBaseFirst (carmonPsiBaseSecond u) u := by
  have hlocal : carmonPsiBaseFirst =ᶠ[𝓝 u] (fun _ : ℝ => 0) := by
    filter_upwards [Iio_mem_nhds hu] with v hv
    exact carmonPsiBaseFirst_zero_of_nonpos hv.le
  convert (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hlocal using 1 <;>
    first | with_unfolding_all rfl | simp [carmonPsiBaseSecond, hu.le]

lemma hasDerivAt_carmonPsiBaseFirst (u : ℝ) :
    HasDerivAt carmonPsiBaseFirst (carmonPsiBaseSecond u) u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · exact hasDerivAt_carmonPsiBaseFirst_of_neg hu
  · simpa [carmonPsiBaseSecond] using hasDerivAt_carmonPsiBaseFirst_zero
  · exact hasDerivAt_carmonPsiBaseFirst_of_pos hu

lemma deriv_carmonPsiBaseFirst (u : ℝ) :
    deriv carmonPsiBaseFirst u = carmonPsiBaseSecond u :=
  (hasDerivAt_carmonPsiBaseFirst u).deriv

lemma second_deriv_carmonPsiBase (u : ℝ) :
    deriv (deriv carmonPsiBase) u = carmonPsiBaseSecond u := by
  have hfun : deriv carmonPsiBase = carmonPsiBaseFirst := by
    funext v
    exact deriv_carmonPsiBase v
  rw [hfun]
  exact deriv_carmonPsiBaseFirst u

lemma continuousAt_carmonPsiBaseSecond_zero :
    ContinuousAt carmonPsiBaseSecond 0 := by
  have hleft : Tendsto carmonPsiBaseSecond (𝓝[<] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    have heq : carmonPsiBaseSecond =ᶠ[𝓝[<] (0 : ℝ)] (fun _ => (0 : ℝ)) := by
      filter_upwards [self_mem_nhdsWithin] with u hu
      change u < 0 at hu
      exact carmonPsiBaseSecond_zero_of_nonpos hu.le
    exact (tendsto_congr' heq).2 tendsto_const_nhds
  have hright : Tendsto carmonPsiBaseSecond (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    have heq : carmonPsiBaseSecond =ᶠ[𝓝[>] (0 : ℝ)]
        (fun u => (4 * Real.exp 1) *
          (u⁻¹ ^ 6 * Real.exp (-(u⁻¹) ^ 2)) -
          (6 * Real.exp 1) *
          (u⁻¹ ^ 4 * Real.exp (-(u⁻¹) ^ 2))) := by
      filter_upwards [self_mem_nhdsWithin] with u hu
      change 0 < u at hu
      rw [carmonPsiBaseSecond_eq_of_pos hu,
        show 1 - u⁻¹ ^ 2 = 1 + (-(u⁻¹) ^ 2) by ring,
        Real.exp_add]
      ring
    apply (tendsto_congr' heq).2
    simpa using ((carmonPsiBase_flat_limit 6).const_mul (4 * Real.exp 1)).sub
      ((carmonPsiBase_flat_limit 4).const_mul (6 * Real.exp 1))
  apply continuousAt_iff_continuous_left'_right'.mpr
  constructor
  · simpa [ContinuousWithinAt, carmonPsiBaseSecond_zero_of_nonpos le_rfl] using hleft
  · simpa [ContinuousWithinAt, carmonPsiBaseSecond_zero_of_nonpos le_rfl] using hright

theorem continuous_carmonPsiBaseSecond : Continuous carmonPsiBaseSecond := by
  apply continuous_iff_continuousAt.mpr
  intro u
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have hlocal : carmonPsiBaseSecond =ᶠ[𝓝 u] (fun _ => (0 : ℝ)) := by
      filter_upwards [Iio_mem_nhds hu] with v hv
      exact carmonPsiBaseSecond_zero_of_nonpos hv.le
    exact continuousAt_const.congr_of_eventuallyEq hlocal
  · exact continuousAt_carmonPsiBaseSecond_zero
  · have hlocal : carmonPsiBaseSecond =ᶠ[𝓝 u]
        (fun v : ℝ =>
          (4 * v⁻¹ ^ 6 - 6 * v⁻¹ ^ 4) * Real.exp (1 - v⁻¹ ^ 2)) := by
      filter_upwards [Ioi_mem_nhds hu] with v hv
      exact carmonPsiBaseSecond_eq_of_pos hv
    have hcont : ContinuousAt (fun v : ℝ =>
        (4 * v⁻¹ ^ 6 - 6 * v⁻¹ ^ 4) * Real.exp (1 - v⁻¹ ^ 2)) u := by
      fun_prop (disch := simp [hu.ne'])
    exact hcont.congr_of_eventuallyEq hlocal

theorem contDiff_carmonPsiBase_two : ContDiff ℝ 2 carmonPsiBase := by
  have hF : Differentiable ℝ carmonPsiBase :=
    fun u => (hasDerivAt_carmonPsiBase u).differentiableAt
  have hD₁ : Differentiable ℝ carmonPsiBaseFirst :=
    fun u => (hasDerivAt_carmonPsiBaseFirst u).differentiableAt
  have hFderiv : deriv carmonPsiBase = carmonPsiBaseFirst := by
    funext u
    exact deriv_carmonPsiBase u
  have hsecond : deriv (deriv carmonPsiBase) = carmonPsiBaseSecond := by
    funext u
    exact second_deriv_carmonPsiBase u
  have htwo : iteratedDeriv 2 carmonPsiBase = deriv (deriv carmonPsiBase) := by
    rw [show (2 : ℕ) = 1 + 1 by norm_num, iteratedDeriv_succ,
      iteratedDeriv_one]
  apply contDiff_nat_iff_iteratedDeriv.mpr
  constructor
  · intro m hm
    have hmNat : m ≤ 2 := by exact_mod_cast hm
    have hcases : m = 0 ∨ m = 1 ∨ m = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · simpa [iteratedDeriv_zero] using hF.continuous
    · simpa [iteratedDeriv_one, hFderiv] using hD₁.continuous
    · simpa [htwo, hsecond] using continuous_carmonPsiBaseSecond
  · intro m hm
    have hmNat : m < 2 := by exact_mod_cast hm
    have hcases : m = 0 ∨ m = 1 := by omega
    rcases hcases with rfl | rfl
    · simpa [iteratedDeriv_zero] using hF
    · simpa [iteratedDeriv_one, hFderiv] using hD₁

theorem contDiff_carmonPsi_two : ContDiff ℝ 2 carmonPsi := by
  unfold carmonPsi
  exact contDiff_carmonPsiBase_two.comp (by fun_prop)

lemma hasDerivAt_carmonPsi (t : ℝ) :
    HasDerivAt carmonPsi (2 * carmonPsiBaseFirst (2 * t - 1)) t := by
  have hlin : HasDerivAt (fun s : ℝ => 2 * s - 1) 2 t := by
    simpa using (hasDerivAt_const_mul (x := t) (2 : ℝ)).sub_const 1
  have h := (hasDerivAt_carmonPsiBase (2 * t - 1)).comp t hlin
  unfold carmonPsi
  convert h using 1 <;> first | with_unfolding_all rfl | ((try simp [Function.comp_def]) <;> ring)

lemma deriv_carmonPsi (t : ℝ) :
    deriv carmonPsi t = 2 * carmonPsiBaseFirst (2 * t - 1) :=
  (hasDerivAt_carmonPsi t).deriv

lemma second_deriv_carmonPsi (t : ℝ) :
    deriv (deriv carmonPsi) t = 4 * carmonPsiBaseSecond (2 * t - 1) := by
  have hfun : deriv carmonPsi =
      (fun s : ℝ => 2 * carmonPsiBaseFirst (2 * s - 1)) := by
    funext s
    exact deriv_carmonPsi s
  rw [hfun]
  have hlin : HasDerivAt (fun s : ℝ => 2 * s - 1) 2 t := by
    simpa using (hasDerivAt_const_mul (x := t) (2 : ℝ)).sub_const 1
  have h := ((hasDerivAt_carmonPsiBaseFirst (2 * t - 1)).comp t hlin).const_mul 2
  have h' : HasDerivAt (fun s : ℝ => 2 * carmonPsiBaseFirst (2 * s - 1))
      (2 * (carmonPsiBaseSecond (2 * t - 1) * 2)) t := by
    simpa only [Function.comp_def] using h
  convert h'.deriv using 1 <;> ring

lemma carmonPsi_half : carmonPsi (1 / 2) = 0 := by
  exact carmonPsi_zero_of_le le_rfl

lemma deriv_carmonPsi_half : deriv carmonPsi (1 / 2) = 0 := by
  rw [deriv_carmonPsi]
  norm_num [carmonPsiBaseFirst]

lemma second_deriv_carmonPsi_half : deriv (deriv carmonPsi) (1 / 2) = 0 := by
  rw [second_deriv_carmonPsi]
  norm_num [carmonPsiBaseSecond]

theorem deriv_carmonPsi_zero_of_le {t : ℝ} (ht : t ≤ 1 / 2) : deriv carmonPsi t = 0 := by
  rw [deriv_carmonPsi, carmonPsiBaseFirst_zero_of_nonpos (by linarith)]
  simp

theorem second_deriv_carmonPsi_zero_of_le {t : ℝ} (ht : t ≤ 1 / 2) :
    deriv (deriv carmonPsi) t = 0 := by
  rw [second_deriv_carmonPsi, carmonPsiBaseSecond_zero_of_nonpos (by linarith)]
  simp


end HeavyTailedNoise
end

-- From HeavyTailedNoise.Analysis.CarmonChain
section
/-!
The exact finite Carmon scalar chain used by the gated Haar construction.
Indices are zero-based; `chainPredecessor z k` supplies coordinate `k-1` for
positive indices. No scalar chain gap or stationarity estimate is assumed.
-/

namespace HeavyTailedNoise

open scoped BigOperators

noncomputable section

/-- The manuscript's unscaled Carmon chain `f_T`. -/
def carmonChain {T : ℕ} (z : Fin T → ℝ) : ℝ :=
  ∑ k : Fin T,
    if k.val = 0 then -carmonPsi 1 * carmonPhi (z k)
    else
      carmonPsi (-chainPredecessor z k) * carmonPhi (-(z k)) -
        carmonPsi (chainPredecessor z k) * carmonPhi (z k)

theorem contDiff_carmonChain_two (T : ℕ) :
    ContDiff ℝ 2 (carmonChain (T := T)) := by
  unfold carmonChain
  apply ContDiff.sum
  intro k hk
  have hc : ContDiff ℝ 2 (fun z : Fin T → ℝ => z k) := by fun_prop
  by_cases hzero : k.val = 0
  · simp only [hzero, ↓reduceIte]
    exact (contDiff_const.mul (contDiff_carmonPhi_two.comp hc))
  · simp only [hzero, ↓reduceIte]
    have hp := contDiff_chainPredecessor k
    exact ((contDiff_carmonPsi_two.comp hp.neg).mul
      (contDiff_carmonPhi_two.comp hc.neg)).sub
      ((contDiff_carmonPsi_two.comp hp).mul
        (contDiff_carmonPhi_two.comp hc))

end

end HeavyTailedNoise
end

-- From HeavyTailedNoise.Analysis.CarmonScalarBounds
section
/-!
Elementary global bounds on the manuscript's exact Carmon cutoff. Stronger
uniform first- and second-derivative constants remain separate obligations.
-/

namespace HeavyTailedNoise

theorem carmonPsi_lt_exp_one (t : ℝ) : carmonPsi t < Real.exp 1 := by
  rcases le_or_gt t (1 / 2) with ht | ht
  · rw [carmonPsi_zero_of_le ht]
    exact Real.exp_pos _
  · rw [carmonPsi_eq_exp_of_gt ht]
    have hpos : 0 < 2 * t - 1 := by linarith
    have hinv : 0 < (2 * t - 1)⁻¹ := inv_pos.mpr hpos
    apply Real.exp_lt_exp.mpr
    nlinarith [sq_pos_of_pos hinv]

theorem deriv_carmonPsi_nonneg (t : ℝ) : 0 ≤ deriv carmonPsi t := by
  rw [deriv_carmonPsi]
  by_cases h : 2 * t - 1 ≤ 0
  · rw [carmonPsiBaseFirst_zero_of_nonpos h]
    norm_num
  · rw [carmonPsiBaseFirst_eq_of_pos (lt_of_not_ge h)]
    have hinv : 0 ≤ (2 * t - 1)⁻¹ := (inv_pos.mpr (lt_of_not_ge h)).le
    positivity

/-- An exact finite-series certificate for the decimal rounding in the
first-derivative bound. -/
theorem exp_one_ge_163_div_60 : (163 / 60 : ℝ) ≤ Real.exp 1 := by
  have h := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) (by norm_num) 6
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  exact h

theorem sqrt_54_div_exp_one_lt_446 :
    Real.sqrt (54 / Real.exp 1) < (223 / 50 : ℝ) := by
  have hpos : 0 < Real.exp 1 := Real.exp_pos 1
  apply (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 223 / 50)).2
  apply (div_lt_iff₀ hpos).2
  nlinarith [exp_one_ge_163_div_60]

private theorem carmonPsi_first_sq_aux (x : ℝ) :
    (4 * x ^ 3 * Real.exp (1 - x ^ 2)) ^ 2 ≤ 54 / Real.exp 1 := by
  let y : ℝ := (2 / 3) * x ^ 2
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have hA : y * Real.exp (-y) ≤ Real.exp (-1) :=
    Real.mul_exp_neg_le_exp_neg_one y
  have hA0 : 0 ≤ y * Real.exp (-y) := mul_nonneg hy (Real.exp_pos _).le
  have hcube : (y * Real.exp (-y)) ^ 3 ≤ (Real.exp (-1)) ^ 3 :=
    pow_le_pow_left₀ hA0 hA 3
  have hexp : Real.exp (1 - x ^ 2) = Real.exp 1 * Real.exp (-x ^ 2) := by
    rw [sub_eq_add_neg, Real.exp_add]
  have hpow : (Real.exp (-x ^ 2)) ^ 2 = (Real.exp (-y)) ^ 3 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 1
    dsimp [y]
    ring
  have hident : (4 * x ^ 3 * Real.exp (1 - x ^ 2)) ^ 2 =
      54 * (Real.exp 1) ^ 2 * (y * Real.exp (-y)) ^ 3 := by
    calc
      _ = 16 * x ^ 6 * (Real.exp 1) ^ 2 * (Real.exp (-x ^ 2)) ^ 2 := by
        rw [hexp]
        ring
      _ = 54 * (Real.exp 1) ^ 2 * (y * Real.exp (-y)) ^ 3 := by
        rw [hpow]
        dsimp [y]
        ring
  have hrest : 54 * (Real.exp 1) ^ 2 * (Real.exp (-1)) ^ 3 =
      54 / Real.exp 1 := by
    rw [Real.exp_neg]
    field_simp [(Real.exp_pos 1).ne']
  rw [hident]
  calc
    _ ≤ 54 * (Real.exp 1) ^ 2 * (Real.exp (-1)) ^ 3 :=
      mul_le_mul_of_nonneg_left hcube (by positivity)
    _ = 54 / Real.exp 1 := hrest

theorem deriv_carmonPsi_le_sqrt_54_div_exp_one (t : ℝ) :
    deriv carmonPsi t ≤ Real.sqrt (54 / Real.exp 1) := by
  by_cases h : 2 * t - 1 ≤ 0
  · rw [deriv_carmonPsi, carmonPsiBaseFirst_zero_of_nonpos h]
    simpa using Real.sqrt_nonneg (54 / Real.exp 1)
  · let x : ℝ := (2 * t - 1)⁻¹
    have hder : deriv carmonPsi t = 4 * x ^ 3 * Real.exp (1 - x ^ 2) := by
      rw [deriv_carmonPsi, carmonPsiBaseFirst_eq_of_pos (lt_of_not_ge h)]
      dsimp [x]
      ring
    rw [hder]
    exact Real.le_sqrt_of_sq_le (carmonPsi_first_sq_aux x)

theorem deriv_carmonPsi_lt_446 (t : ℝ) : deriv carmonPsi t < (223 / 50 : ℝ) :=
  (deriv_carmonPsi_le_sqrt_54_div_exp_one t).trans_lt sqrt_54_div_exp_one_lt_446

end HeavyTailedNoise
end

-- From HeavyTailedNoise.Analysis.CarmonChainGap
section
/-!
Quantitative lower bound for the exact finite Carmon chain.  The Gaussian
integral is bounded by its full-line integral before estimating each link.
-/

namespace HeavyTailedNoise

open MeasureTheory
open scoped BigOperators

noncomputable section

theorem carmonPhi_lt_414 (t : ℝ) : carmonPhi t < (207 / 50 : ℝ) := by
  have hkernel : 0 ≤ᵐ[volume] (fun s : ℝ => Real.exp (-s ^ 2 / 2)) :=
    Filter.Eventually.of_forall (fun s => (Real.exp_pos _).le)
  have hInt :
      (∫ s in Set.Iic t, Real.exp (-s ^ 2 / 2)) ≤
        ∫ s : ℝ, Real.exp (-s ^ 2 / 2) :=
    setIntegral_le_integral integrable_carmonPhi_kernel hkernel
  have hGaussian :
      (∫ s : ℝ, Real.exp (-s ^ 2 / 2)) = Real.sqrt (2 * Real.pi) := by
    have hfun : (fun s : ℝ => Real.exp (-s ^ 2 / 2)) =
        (fun s : ℝ => Real.exp (-(1 / 2 : ℝ) * s ^ 2)) := by
      funext s
      congr 1
      ring
    rw [hfun, integral_gaussian]
    congr 1
    ring
  have hpi : Real.sqrt (2 * Real.pi) < (627 / 250 : ℝ) := by
    have hsq := Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi)
    have hnonneg := Real.sqrt_nonneg (2 * Real.pi)
    nlinarith [Real.pi_lt_d4]
  unfold carmonPhi
  calc
    Real.sqrt (Real.exp 1) * ∫ s in Set.Iic t, Real.exp (-s ^ 2 / 2)
        ≤ Real.sqrt (Real.exp 1) * ∫ s : ℝ, Real.exp (-s ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left hInt (Real.sqrt_nonneg _)
    _ = Real.sqrt (Real.exp 1) * Real.sqrt (2 * Real.pi) := by rw [hGaussian]
    _ < (33 / 20 : ℝ) * (627 / 250 : ℝ) := by
      calc
        _ < (33 / 20 : ℝ) * Real.sqrt (2 * Real.pi) :=
          mul_lt_mul_of_pos_right carmonPhi_sqrt_exp_one_lt
            (Real.sqrt_pos.mpr (by positivity))
        _ < (33 / 20 : ℝ) * (627 / 250 : ℝ) :=
          mul_lt_mul_of_pos_left hpi (by norm_num)
    _ < 207 / 50 := by norm_num

private theorem carmonPsi_mul_carmonPhi_lt_12 (a b : ℝ) :
    carmonPsi a * carmonPhi b < 12 := by
  have hψ := carmonPsi_lt_exp_one a
  have hφ := carmonPhi_lt_414 b
  have hψ0 := carmonPsi_nonneg a
  have hφ0 := (carmonPhi_pos b).le
  have he : Real.exp 1 < (14 / 5 : ℝ) :=
    Real.exp_one_lt_d9.trans (by norm_num)
  calc
    carmonPsi a * carmonPhi b
        < Real.exp 1 * carmonPhi b :=
          mul_lt_mul_of_pos_right hψ (carmonPhi_pos b)
    _ < Real.exp 1 * (207 / 50 : ℝ) :=
      mul_lt_mul_of_pos_left hφ (Real.exp_pos 1)
    _ < (14 / 5 : ℝ) * (207 / 50 : ℝ) :=
      mul_lt_mul_of_pos_right he (by norm_num)
    _ < 12 := by norm_num

private theorem carmonChain_link_gt_neg12 (a b : ℝ) :
    -(12 : ℝ) <
      carmonPsi (-a) * carmonPhi (-b) - carmonPsi a * carmonPhi b := by
  have hplus : 0 ≤ carmonPsi (-a) * carmonPhi (-b) :=
    mul_nonneg (carmonPsi_nonneg _) (carmonPhi_pos _).le
  linarith [carmonPsi_mul_carmonPhi_lt_12 a b]

theorem carmonChain_lower_bound {T : ℕ} (z : Fin T → ℝ) :
    -(12 : ℝ) * T ≤ carmonChain z := by
  have hsum :
      (∑ _k : Fin T, (-(12 : ℝ))) ≤ carmonChain z := by
    unfold carmonChain
    apply Finset.sum_le_sum
    intro k hk
    split_ifs with hzero
    · rw [carmonPsi_one]
      have hφ := carmonPhi_lt_414 (z k)
      linarith
    · exact (carmonChain_link_gt_neg12 (chainPredecessor z k) (z k)).le
  simpa [mul_comm] using hsum

theorem carmonChain_zero_nonpos (T : ℕ) :
    carmonChain (fun _ : Fin T => (0 : ℝ)) ≤ 0 := by
  unfold carmonChain
  apply Finset.sum_nonpos
  intro k hk
  by_cases hzero : k.val = 0
  · simp only [hzero, ↓reduceIte]
    rw [carmonPsi_one]
    have hφ := (carmonPhi_pos 0).le
    simpa using neg_nonpos.mpr hφ
  · simp only [hzero, ↓reduceIte]
    have hpred : chainPredecessor (fun _ : Fin T => (0 : ℝ)) k = 0 := by
      simp [chainPredecessor, hzero]
    rw [hpred, carmonPsi_zero_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2),
      carmonPsi_zero_of_le (by norm_num : -(0 : ℝ) ≤ 1 / 2)]
    simp

/-- The exact scalar chain satisfies the frozen manuscript's `12T` gap. -/
theorem carmonChain_gap_le_12T {T : ℕ} :
    carmonChain (fun _ : Fin T => (0 : ℝ)) -
      sInf (Set.range (carmonChain (T := T))) ≤ 12 * T := by
  have hbdd : BddBelow (Set.range (carmonChain (T := T))) := by
    refine ⟨-(12 : ℝ) * T, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact carmonChain_lower_bound z
  have hne : (Set.range (carmonChain (T := T))).Nonempty :=
    ⟨carmonChain (fun _ => 0), ⟨fun _ => 0, rfl⟩⟩
  have hinf : -(12 : ℝ) * T ≤ sInf (Set.range (carmonChain (T := T))) :=
    le_csInf hne (by rintro _ ⟨z, rfl⟩; exact carmonChain_lower_bound z)
  linarith [carmonChain_zero_nonpos T]

end

end HeavyTailedNoise
end

-- From HeavyTailedNoise.Analysis.CarmonScalarSecondBound
section
/-!
Exact rational/exponential certificates for the manuscript's global
second-derivative bound `|Ψ''| ≤ 32.5`.
-/

namespace HeavyTailedNoise

theorem exp_eight_thirds_gt_23328_div_1625 :
    (23328 / 1625 : ℝ) < Real.exp (8 / 3) := by
  have h := Real.sum_le_exp_of_nonneg
    (x := (8 / 3 : ℝ)) (by norm_num) 9
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

theorem second_deriv_certificate_lt_32_5 :
    (11664 / 25 : ℝ) * Real.exp (-(8 / 3)) < 65 / 2 := by
  rw [Real.exp_neg, ← div_eq_mul_inv]
  apply (div_lt_iff₀ (Real.exp_pos (8 / 3))).2
  nlinarith [exp_eight_thirds_gt_23328_div_1625]

private theorem second_deriv_profile_lt_32_5 (s : ℝ) (hs : 0 ≤ s) :
    |8 * s ^ 2 * (2 * s - 3) * Real.exp (1 - s)| < 65 / 2 := by
  by_cases hsmall : s ≤ 3 / 2
  · have hp : s ^ 2 * (3 - 2 * s) ≤ 1 := by
      nlinarith [mul_nonneg (sq_nonneg (s - 1)) (by linarith : 0 ≤ 2 * s + 1)]
    have hp0 : 0 ≤ s ^ 2 * (3 - 2 * s) :=
      mul_nonneg (sq_nonneg _) (by linarith)
    have he : 0 < Real.exp (1 - s) := Real.exp_pos _
    have hneg : 8 * s ^ 2 * (2 * s - 3) * Real.exp (1 - s) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)) he.le
    rw [abs_of_nonpos hneg]
    have hexp : Real.exp (1 - s) ≤ Real.exp 1 :=
      Real.exp_le_exp.mpr (by linarith)
    have hprod : s ^ 2 * (3 - 2 * s) * Real.exp (1 - s) ≤ Real.exp 1 := by
      calc
        _ ≤ 1 * Real.exp (1 - s) :=
          mul_le_mul_of_nonneg_right hp he.le
        _ ≤ Real.exp 1 := by simpa using hexp
    have hmargin : 8 * Real.exp 1 < (65 / 2 : ℝ) := by
      nlinarith [Real.exp_one_lt_three]
    have hrewrite :
        -(8 * s ^ 2 * (2 * s - 3) * Real.exp (1 - s)) =
          8 * (s ^ 2 * (3 - 2 * s) * Real.exp (1 - s)) := by ring
    rw [hrewrite]
    exact (mul_le_mul_of_nonneg_left hprod (by norm_num)).trans_lt hmargin
  · let r : ℝ := s - 3 / 2
    let A : ℝ := (4 / 9) * r * Real.exp (-(4 / 9) * r)
    let C : ℝ := (5 / 18) * s * Real.exp (-(5 / 18) * s)
    have hr : 0 ≤ r := by dsimp [r]; linarith
    have hA0 : 0 ≤ A := by dsimp [A]; positivity
    have hC0 : 0 ≤ C := by dsimp [C]; positivity
    have hA : A ≤ Real.exp (-1) := by
      dsimp [A]
      simpa [neg_mul] using Real.mul_exp_neg_le_exp_neg_one ((4 / 9) * r)
    have hC : C ≤ Real.exp (-1) := by
      dsimp [C]
      simpa [neg_mul] using Real.mul_exp_neg_le_exp_neg_one ((5 / 18) * s)
    have hC2 : C ^ 2 ≤ (Real.exp (-1)) ^ 2 :=
      pow_le_pow_left₀ hC0 hC 2
    have hAC : A * C ^ 2 ≤ (Real.exp (-1)) ^ 3 := by
      calc
        _ ≤ Real.exp (-1) * C ^ 2 :=
          mul_le_mul_of_nonneg_right hA (sq_nonneg C)
        _ ≤ Real.exp (-1) * (Real.exp (-1)) ^ 2 :=
          mul_le_mul_of_nonneg_left hC2 (Real.exp_pos _).le
        _ = (Real.exp (-1)) ^ 3 := by ring
    have he : Real.exp (1 / 3) * Real.exp (-(4 / 9) * r) *
        (Real.exp (-(5 / 18) * s)) ^ 2 = Real.exp (1 - s) := by
      calc
        _ = Real.exp (1 / 3 + (-(4 / 9) * r) + 2 * (-(5 / 18) * s)) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
          norm_num
        _ = Real.exp (1 - s) := by
          congr 1
          dsimp [r]
          ring
    have hident : 16 * r * s ^ 2 * Real.exp (1 - s) =
        (11664 / 25) * Real.exp (1 / 3) * A * C ^ 2 := by
      calc
        _ = 16 * r * s ^ 2 *
            (Real.exp (1 / 3) * Real.exp (-(4 / 9) * r) *
              (Real.exp (-(5 / 18) * s)) ^ 2) := by rw [he]
        _ = _ := by dsimp [A, C]; ring
    have hconst : (11664 / 25) * Real.exp (1 / 3) *
        (Real.exp (-1)) ^ 3 =
        (11664 / 25) * Real.exp (-(8 / 3)) := by
      calc
        _ = (11664 / 25) * (Real.exp (1 / 3) * Real.exp (3 * (-1))) := by
          rw [← Real.exp_nat_mul]
          ring
        _ = (11664 / 25) * Real.exp (1 / 3 + 3 * (-1)) := by
          rw [Real.exp_add]
        _ = _ := by congr 1; ring
    have hB0 : 0 ≤ 8 * s ^ 2 * (2 * s - 3) * Real.exp (1 - s) := by
      apply mul_nonneg
      · apply mul_nonneg
        · positivity
        · linarith
      · positivity
    rw [abs_of_nonneg hB0]
    have hrewrite : 8 * s ^ 2 * (2 * s - 3) * Real.exp (1 - s) =
        16 * r * s ^ 2 * Real.exp (1 - s) := by dsimp [r]; ring
    rw [hrewrite, hident]
    calc
      _ ≤ (11664 / 25) * Real.exp (1 / 3) * (Real.exp (-1)) ^ 3 := by
        have hfactor : 0 ≤ (11664 / 25 : ℝ) * Real.exp (1 / 3) := by positivity
        simpa only [mul_assoc] using (mul_le_mul_of_nonneg_left hAC hfactor)
      _ = (11664 / 25) * Real.exp (-(8 / 3)) := hconst
      _ < 65 / 2 := second_deriv_certificate_lt_32_5

theorem abs_second_deriv_carmonPsi_lt_32_5 (t : ℝ) :
    |deriv (deriv carmonPsi) t| < (65 / 2 : ℝ) := by
  by_cases h : 2 * t - 1 ≤ 0
  · rw [second_deriv_carmonPsi, carmonPsiBaseSecond_zero_of_nonpos h]
    norm_num
  · let x : ℝ := (2 * t - 1)⁻¹
    let s : ℝ := x ^ 2
    have hs : 0 ≤ s := by dsimp [s]; positivity
    have hform : deriv (deriv carmonPsi) t =
        8 * s ^ 2 * (2 * s - 3) * Real.exp (1 - s) := by
      rw [second_deriv_carmonPsi,
        carmonPsiBaseSecond_eq_of_pos (lt_of_not_ge h)]
      dsimp [s, x]
      ring
    rw [hform]
    exact second_deriv_profile_lt_32_5 s hs

end HeavyTailedNoise
end

-- From HeavyTailedNoise.Analysis.CarmonChainQuantitative
section
/-!
The exact finite Carmon chain has Euclidean gradient norm at most `23 √T`
and Euclidean Hessian operator norm at most `152`. Quantitative statements
are on `Point d` with an orthonormal frame: the raw type `Fin T → ℝ` carries
its supremum norm and is not used as the quantitative domain.
-/

namespace HeavyTailedNoise

open scoped BigOperators

noncomputable section

def carmonChainLink (a b : ℝ) : ℝ :=
  carmonPsi (-a) * carmonPhi (-b) - carmonPsi a * carmonPhi b

theorem carmonChain_eq_sum_links {T : ℕ} (z : Fin T → ℝ) :
    carmonChain z = ∑ k, carmonChainLink (chainPredecessor z k) (z k) := by
  apply Finset.sum_congr rfl
  intro k hk
  by_cases h : k.val = 0
  · simp [carmonChainLink, chainPredecessor, h,
      carmonPsi_zero_of_le (by norm_num : (-1 : ℝ) ≤ 1 / 2)]
  · simp [carmonChainLink, h]

def chainLinkPrev (a b : ℝ) : ℝ :=
  -deriv carmonPsi (-a) * carmonPhi (-b) - deriv carmonPsi a * carmonPhi b

def chainLinkCurrent (a b : ℝ) : ℝ :=
  -carmonPsi (-a) * deriv carmonPhi (-b) - carmonPsi a * deriv carmonPhi b

def chainLinkPrevPrev (a b : ℝ) : ℝ :=
  deriv (deriv carmonPsi) (-a) * carmonPhi (-b) -
    deriv (deriv carmonPsi) a * carmonPhi b

def chainLinkPrevCurrent (a b : ℝ) : ℝ :=
  deriv carmonPsi (-a) * deriv carmonPhi (-b) - deriv carmonPsi a * deriv carmonPhi b

def chainLinkCurrentCurrent (a b : ℝ) : ℝ :=
  carmonPsi (-a) * deriv (deriv carmonPhi) (-b) -
    carmonPsi a * deriv (deriv carmonPhi) b

private theorem supported_products_abs_sum_le {f g : ℝ → ℝ} {A B : ℝ}
    (hf0 : ∀ t, t ≤ (1 / 2 : ℝ) → f t = 0)
    (hf : ∀ t, |f t| ≤ A) (hg : ∀ t, |g t| ≤ B) (hA : 0 ≤ A)
    (a b : ℝ) : |f (-a) * g (-b)| + |f a * g b| ≤ A * B := by
  by_cases ha : a ≤ (1 / 2 : ℝ)
  · rw [hf0 a ha, zero_mul, abs_zero, add_zero, abs_mul]
    exact mul_le_mul (hf _) (hg _) (abs_nonneg _) hA
  · have hn : -a ≤ (1 / 2 : ℝ) := by linarith
    rw [hf0 (-a) hn, zero_mul, abs_zero, zero_add, abs_mul]
    exact mul_le_mul (hf _) (hg _) (abs_nonneg _) hA

private theorem abs_carmonPsi_le_2719 (t : ℝ) : |carmonPsi t| ≤ (2719 / 1000 : ℝ) := by
  rw [abs_of_nonneg (carmonPsi_nonneg t)]
  exact (carmonPsi_lt_exp_one t).le.trans (Real.exp_one_lt_d9.le.trans (by norm_num))

private theorem abs_carmonPhi_le_414 (t : ℝ) : |carmonPhi t| ≤ (207 / 50 : ℝ) := by
  simpa only [abs_of_pos (carmonPhi_pos t)] using (carmonPhi_lt_414 t).le

private theorem abs_deriv_carmonPsi_le_446 (t : ℝ) : |deriv carmonPsi t| ≤ (223 / 50 : ℝ) := by
  simpa only [abs_of_nonneg (deriv_carmonPsi_nonneg t)] using (deriv_carmonPsi_lt_446 t).le

theorem abs_chainLinkPrev_le (a b : ℝ) : |chainLinkPrev a b| ≤ (46161 / 2500 : ℝ) := by
  have h := supported_products_abs_sum_le (fun _ ht => deriv_carmonPsi_zero_of_le ht)
    abs_deriv_carmonPsi_le_446 abs_carmonPhi_le_414 (by norm_num) a b
  have htri := norm_sub_le (-deriv carmonPsi (-a) * carmonPhi (-b))
    (deriv carmonPsi a * carmonPhi b)
  simp only [Real.norm_eq_abs, neg_mul, abs_neg] at htri
  simp only [chainLinkPrev, neg_mul]
  linarith

theorem abs_chainLinkCurrent_le (a b : ℝ) : |chainLinkCurrent a b| ≤ (89727 / 20000 : ℝ) := by
  have h := supported_products_abs_sum_le (fun _ ht => carmonPsi_zero_of_le ht)
    abs_carmonPsi_le_2719 abs_deriv_carmonPhi_le (by norm_num) a b
  have htri := norm_sub_le (-carmonPsi (-a) * deriv carmonPhi (-b))
    (carmonPsi a * deriv carmonPhi b)
  simp only [Real.norm_eq_abs, neg_mul, abs_neg] at htri
  simp only [chainLinkCurrent, neg_mul]
  linarith

theorem abs_chainLinkPrevPrev_le (a b : ℝ) : |chainLinkPrevPrev a b| ≤ (2691 / 20 : ℝ) := by
  have h := supported_products_abs_sum_le (fun _ ht => second_deriv_carmonPsi_zero_of_le ht)
    (fun t => (abs_second_deriv_carmonPsi_lt_32_5 t).le)
    abs_carmonPhi_le_414 (by norm_num) a b
  have htri := norm_sub_le (deriv (deriv carmonPsi) (-a) * carmonPhi (-b))
    (deriv (deriv carmonPsi) a * carmonPhi b)
  simp only [Real.norm_eq_abs] at htri
  unfold chainLinkPrevPrev
  linarith

theorem abs_chainLinkPrevCurrent_le (a b : ℝ) : |chainLinkPrevCurrent a b| ≤ (7359 / 1000 : ℝ) := by
  have h := supported_products_abs_sum_le (fun _ ht => deriv_carmonPsi_zero_of_le ht)
    abs_deriv_carmonPsi_le_446 abs_deriv_carmonPhi_le (by norm_num) a b
  have htri := norm_sub_le (deriv carmonPsi (-a) * deriv carmonPhi (-b))
    (deriv carmonPsi a * deriv carmonPhi b)
  simp only [Real.norm_eq_abs] at htri
  unfold chainLinkPrevCurrent
  linarith

theorem abs_chainLinkCurrentCurrent_le (a b : ℝ) :
    |chainLinkCurrentCurrent a b| ≤ (2719 / 1000 : ℝ) := by
  have h := supported_products_abs_sum_le (fun _ ht => carmonPsi_zero_of_le ht)
    abs_carmonPsi_le_2719 abs_second_deriv_carmonPhi_le_one (by norm_num) a b
  have htri := norm_sub_le (carmonPsi (-a) * deriv (deriv carmonPhi) (-b))
    (carmonPsi a * deriv (deriv carmonPhi) b)
  simp only [Real.norm_eq_abs] at htri
  unfold chainLinkCurrentCurrent
  linarith

/-- A finite orthogonal family of subunit vectors, including the zero
virtual predecessor, obeys the usual synthesis bound. -/
theorem orthogonal_subunit_sum_sq_le {d T : ℕ} {V : Fin T → Point d}
    (horth : Pairwise (fun i j => inner ℝ (V i) (V j) = 0))
    (hnorm : ∀ i, ‖V i‖ ≤ 1) (c : Fin T → ℝ) :
    ‖∑ i, c i • V i‖ ^ 2 ≤ ∑ i, (c i) ^ 2 := by
  have heq : ‖∑ i, c i • V i‖ ^ 2 = ∑ i, (c i) ^ 2 * ‖V i‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    apply Finset.sum_congr rfl
    intro i hi
    rw [inner_sum]
    calc
      ∑ j, inner ℝ (c i • V i) (c j • V j) = inner ℝ (c i • V i) (c i • V i) := by
        apply Finset.sum_eq_single i
        · intro j hj hji
          simp [real_inner_smul_left, real_inner_smul_right, horth hji.symm]
        · simp
      _ = (c i) ^ 2 * ‖V i‖ ^ 2 := by
        rw [real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [heq]
  apply Finset.sum_le_sum
  intro i hi
  have hn : ‖V i‖ ^ 2 ≤ (1 : ℝ) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mpr (hnorm i)
  nlinarith [mul_le_mul_of_nonneg_left hn (sq_nonneg (c i))]

theorem orthogonal_subunit_bessel {d T : ℕ} {V : Fin T → Point d}
    (horth : Pairwise (fun i j => inner ℝ (V i) (V j) = 0))
    (hnorm : ∀ i, ‖V i‖ ≤ 1) (x : Point d) :
    ∑ i, (inner ℝ (V i) x) ^ 2 ≤ ‖x‖ ^ 2 := by
  let w := ∑ i, (inner ℝ (V i) x) • V i
  have hnormw : ‖w‖ ^ 2 ≤ ∑ i, (inner ℝ (V i) x) ^ 2 :=
    orthogonal_subunit_sum_sq_le horth hnorm _
  have hin : inner ℝ w x = ∑ i, (inner ℝ (V i) x) ^ 2 := by
    simp [w, sum_inner, real_inner_smul_left, pow_two]
  have hn := sq_nonneg ‖x - w‖
  rw [norm_sub_sq_real, real_inner_comm w x, hin] at hn
  linarith

theorem orthogonal_subunit_sum_norm_le {d T : ℕ} {V : Fin T → Point d}
    (horth : Pairwise (fun i j => inner ℝ (V i) (V j) = 0))
    (hnorm : ∀ i, ‖V i‖ ≤ 1) (c : Fin T → ℝ) {C : ℝ}
    (hC : 0 ≤ C) (hc : ∀ i, |c i| ≤ C) :
    ‖∑ i, c i • V i‖ ≤ C * Real.sqrt T := by
  have hsum : (∑ i, (c i) ^ 2) ≤ C ^ 2 * T := by
    calc
      _ ≤ ∑ _i : Fin T, C ^ 2 := by
        apply Finset.sum_le_sum
        intro i hi
        simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hC).mpr (hc i)
      _ = _ := by simp [mul_comm]
  have hs := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ T)
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (Real.sqrt_nonneg _))).mp
  rw [mul_pow, hs]
  exact (orthogonal_subunit_sum_sq_le horth hnorm c).trans hsum

theorem chainPredecessorVector_pairwise {d T : ℕ} {U : Fin T → Point d}
    (hU : Orthonormal ℝ U) :
    Pairwise (fun i j => inner ℝ (chainPredecessorVector U i) (chainPredecessorVector U j) = 0) := by
  intro i j hij
  by_cases hi : i.val = 0
  · simp [chainPredecessorVector, hi]
  by_cases hj : j.val = 0
  · simp [chainPredecessorVector, hj]
  simp only [chainPredecessorVector, dif_neg hi, dif_neg hj]
  apply hU.inner_eq_zero
  intro heq
  apply hij
  apply Fin.ext
  have hv := congrArg Fin.val heq
  simp only [Fin.val_mk] at hv
  omega

/-- A rectangular coefficient block between two orthogonal subunit families. -/
def orthogonalCoefficientBlock {d T : ℕ} (V W : Fin T → Point d) (c : Fin T → ℝ) :
    Point d →L[ℝ] Point d →L[ℝ] ℝ :=
  ∑ i, (c i • innerSL ℝ (V i)).smulRight (innerSL ℝ (W i))

theorem norm_orthogonalCoefficientBlock_le {d T : ℕ} {V W : Fin T → Point d}
    (hV : Pairwise (fun i j => inner ℝ (V i) (V j) = 0)) (hVn : ∀ i, ‖V i‖ ≤ 1)
    (hW : Pairwise (fun i j => inner ℝ (W i) (W j) = 0)) (hWn : ∀ i, ‖W i‖ ≤ 1)
    (c : Fin T → ℝ) {C : ℝ} (hC : 0 ≤ C) (hc : ∀ i, |c i| ≤ C) :
    ‖orthogonalCoefficientBlock V W c‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro x
  have heq : orthogonalCoefficientBlock V W c x =
      innerSL ℝ (∑ i, (c i * inner ℝ (V i) x) • W i) := by
    ext v
    simp [orthogonalCoefficientBlock, innerSL_apply_apply, sum_inner,
      real_inner_smul_left, smul_eq_mul]
  rw [heq, innerSL_apply_norm]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
  calc
    _ ≤ ∑ i, (c i * inner ℝ (V i) x) ^ 2 := orthogonal_subunit_sum_sq_le hW hWn _
    _ ≤ C ^ 2 * ∑ i, (inner ℝ (V i) x) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      have hci : (c i) ^ 2 ≤ C ^ 2 := by
        simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hC).mpr (hc i)
      simpa only [mul_pow] using mul_le_mul_of_nonneg_right hci (sq_nonneg _)
    _ ≤ C ^ 2 * ‖x‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (orthogonal_subunit_bessel hV hVn x) (sq_nonneg _)
    _ = (C * ‖x‖) ^ 2 := by ring


theorem hasFDerivAt_carmonChainLink_comp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : E → ℝ} {a' b' : E →L[ℝ] ℝ} {x : E}
    (ha : HasFDerivAt a a' x) (hb : HasFDerivAt b b' x) :
    HasFDerivAt (fun y => carmonChainLink (a y) (b y))
      (chainLinkPrev (a x) (b x) • a' + chainLinkCurrent (a x) (b x) • b') x := by
  have hψa := (contDiff_carmonPsi_two.differentiable (by norm_num) (a x)).hasDerivAt.comp_hasFDerivAt x ha
  have hψn := (contDiff_carmonPsi_two.differentiable (by norm_num) (-a x)).hasDerivAt.comp_hasFDerivAt x ha.fun_neg
  have hφb := (differentiable_carmonPhi (b x)).hasDerivAt.comp_hasFDerivAt x hb
  have hφn := (differentiable_carmonPhi (-b x)).hasDerivAt.comp_hasFDerivAt x hb.fun_neg
  have h := (hψn.fun_mul hφn).fun_sub (hψa.fun_mul hφb)
  convert! h using 1 <;> ext v <;>
    simp only [carmonChainLink, chainLinkPrev, chainLinkCurrent,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.neg_apply, Function.comp_apply, Pi.neg_apply, smul_eq_mul] <;> ring

theorem hasFDerivAt_chainLinkPrev_comp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : E → ℝ} {a' b' : E →L[ℝ] ℝ} {x : E}
    (ha : HasFDerivAt a a' x) (hb : HasFDerivAt b b' x) :
    HasFDerivAt (fun y => chainLinkPrev (a y) (b y))
      (chainLinkPrevPrev (a x) (b x) • a' + chainLinkPrevCurrent (a x) (b x) • b') x := by
  have hψa := (contDiff_carmonPsi_two.differentiable_deriv_two (a x)).hasDerivAt.comp_hasFDerivAt x ha
  have hψn := (contDiff_carmonPsi_two.differentiable_deriv_two (-a x)).hasDerivAt.comp_hasFDerivAt x ha.fun_neg
  have hφb := (differentiable_carmonPhi (b x)).hasDerivAt.comp_hasFDerivAt x hb
  have hφn := (differentiable_carmonPhi (-b x)).hasDerivAt.comp_hasFDerivAt x hb.fun_neg
  have h := (hψn.fun_neg.fun_mul hφn).fun_sub (hψa.fun_mul hφb)
  convert! h using 1 <;> ext v <;>
    simp only [chainLinkPrev, chainLinkPrevPrev, chainLinkPrevCurrent,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.neg_apply, Function.comp_apply, Pi.neg_apply, smul_eq_mul] <;> ring

theorem hasFDerivAt_chainLinkCurrent_comp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : E → ℝ} {a' b' : E →L[ℝ] ℝ} {x : E}
    (ha : HasFDerivAt a a' x) (hb : HasFDerivAt b b' x) :
    HasFDerivAt (fun y => chainLinkCurrent (a y) (b y))
      (chainLinkPrevCurrent (a x) (b x) • a' + chainLinkCurrentCurrent (a x) (b x) • b') x := by
  have hψa := (contDiff_carmonPsi_two.differentiable (by norm_num) (a x)).hasDerivAt.comp_hasFDerivAt x ha
  have hψn := (contDiff_carmonPsi_two.differentiable (by norm_num) (-a x)).hasDerivAt.comp_hasFDerivAt x ha.fun_neg
  have hφb := (contDiff_carmonPhi_two.differentiable_deriv_two (b x)).hasDerivAt.comp_hasFDerivAt x hb
  have hφn := (contDiff_carmonPhi_two.differentiable_deriv_two (-b x)).hasDerivAt.comp_hasFDerivAt x hb.fun_neg
  have h := (hψn.fun_neg.fun_mul hφn).fun_sub (hψa.fun_mul hφb)
  convert! h using 1 <;> ext v <;>
    simp only [chainLinkCurrent, chainLinkPrevCurrent, chainLinkCurrentCurrent,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.neg_apply, Function.comp_apply, Pi.neg_apply, smul_eq_mul] <;> ring

/-- Exact derivative formula for the manuscript chain on the ambient space. -/
theorem hasFDerivAt_carmonChain_pullback {d T : ℕ} (U : Fin T → Point d) (y : Point d) :
    HasFDerivAt (fun x => carmonChain (frameCoordinates U x))
      (∑ k : Fin T, (chainLinkPrev (chainPredecessor (frameCoordinates U y) k) (frameCoordinates U y k) •
          innerSL ℝ (chainPredecessorVector U k) +
        chainLinkCurrent (chainPredecessor (frameCoordinates U y) k) (frameCoordinates U y k) •
          innerSL ℝ (U k))) y := by
  simp_rw [carmonChain_eq_sum_links]
  apply HasFDerivAt.fun_sum
  intro k hk
  exact hasFDerivAt_carmonChainLink_comp (hasFDerivAt_chainPredecessor_pullback U k y)
    (innerSL ℝ (U k)).hasFDerivAt

/-- The actual ambient Euclidean first-derivative norm, including `T = 0`. -/
theorem norm_fderiv_carmonChain_pullback_le_23_sqrt {d T : ℕ}
    {U : Fin T → Point d} (hU : Orthonormal ℝ U) (y : Point d) :
    ‖fderiv ℝ (fun x : Point d => carmonChain (frameCoordinates U x)) y‖ ≤
      23 * Real.sqrt T := by
  let a : Fin T → ℝ := fun k => chainPredecessor (frameCoordinates U y) k
  let b : Fin T → ℝ := frameCoordinates U y
  have horth : Pairwise (fun i j => inner ℝ (U i) (U j) = 0) :=
    fun _ _ hij => hU.inner_eq_zero hij
  have hnorm : ∀ i, ‖U i‖ ≤ 1 := fun i => (hU.norm_eq_one i).le
  have hp := orthogonal_subunit_sum_norm_le (chainPredecessorVector_pairwise hU)
    (chainPredecessorVector_norm_le hU) (fun k => chainLinkPrev (a k) (b k))
    (by norm_num : (0 : ℝ) ≤ 46161 / 2500) (fun k => abs_chainLinkPrev_le (a k) (b k))
  have hc := orthogonal_subunit_sum_norm_le horth hnorm (fun k => chainLinkCurrent (a k) (b k))
    (by norm_num : (0 : ℝ) ≤ 89727 / 20000) (fun k => abs_chainLinkCurrent_le (a k) (b k))
  have heq : fderiv ℝ (fun x : Point d => carmonChain (frameCoordinates U x)) y =
      innerSL ℝ ((∑ k, chainLinkPrev (a k) (b k) • chainPredecessorVector U k) +
        ∑ k, chainLinkCurrent (a k) (b k) • U k) := by
    rw [(hasFDerivAt_carmonChain_pullback U y).fderiv]
    ext v
    simp only [a, b, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, innerSL_apply_apply, inner_add_left, sum_inner,
      real_inner_smul_left, smul_eq_mul, Finset.sum_add_distrib]
  rw [heq, innerSL_apply_norm]
  calc
    _ ≤ ‖∑ k, chainLinkPrev (a k) (b k) • chainPredecessorVector U k‖ +
        ‖∑ k, chainLinkCurrent (a k) (b k) • U k‖ := norm_add_le _ _
    _ ≤ (46161 / 2500 : ℝ) * Real.sqrt T + (89727 / 20000 : ℝ) * Real.sqrt T := add_le_add hp hc
    _ ≤ 23 * Real.sqrt T := by nlinarith [Real.sqrt_nonneg (T : ℝ)]

def carmonChainSecondMap {d T : ℕ} (U : Fin T → Point d) (y : Point d) :
    Point d →L[ℝ] Point d →L[ℝ] ℝ :=
  let a := fun k => chainPredecessor (frameCoordinates U y) k
  let b := frameCoordinates U y
  ((orthogonalCoefficientBlock (chainPredecessorVector U) (chainPredecessorVector U)
      (fun k => chainLinkPrevPrev (a k) (b k)) +
    orthogonalCoefficientBlock U (chainPredecessorVector U)
      (fun k => chainLinkPrevCurrent (a k) (b k))) +
    orthogonalCoefficientBlock (chainPredecessorVector U) U
      (fun k => chainLinkPrevCurrent (a k) (b k))) +
    orthogonalCoefficientBlock U U (fun k => chainLinkCurrentCurrent (a k) (b k))

theorem hasFDerivAt_fderiv_carmonChain_pullback {d T : ℕ} (U : Fin T → Point d) (y : Point d) :
    HasFDerivAt (fderiv ℝ (fun x => carmonChain (frameCoordinates U x)))
      (carmonChainSecondMap U y) y := by
  have heq : fderiv ℝ (fun x : Point d => carmonChain (frameCoordinates U x)) = (fun x =>
      ∑ k : Fin T, (chainLinkPrev (chainPredecessor (frameCoordinates U x) k) (frameCoordinates U x k) •
          innerSL ℝ (chainPredecessorVector U k) +
        chainLinkCurrent (chainPredecessor (frameCoordinates U x) k) (frameCoordinates U x k) •
          innerSL ℝ (U k))) := by
    funext x
    exact (hasFDerivAt_carmonChain_pullback U x).fderiv
  rw [heq]
  have hi (k : Fin T) :=
    ((hasFDerivAt_chainLinkPrev_comp (hasFDerivAt_chainPredecessor_pullback U k y)
      (innerSL ℝ (U k)).hasFDerivAt).smul_const (innerSL ℝ (chainPredecessorVector U k))).fun_add
    ((hasFDerivAt_chainLinkCurrent_comp (hasFDerivAt_chainPredecessor_pullback U k y)
      (innerSL ℝ (U k)).hasFDerivAt).smul_const (innerSL ℝ (U k)))
  have h := HasFDerivAt.fun_sum (u := Finset.univ) (fun k _ => hi k)
  apply h.congr_fderiv
  ext u v
  simp only [carmonChainSecondMap, orthogonalCoefficientBlock, frameCoordinates, innerSL_apply_apply,
    FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  simp only [add_mul, Finset.sum_add_distrib]
  ring

/-- The sparse four-block budget is `134.55 + 7.359 + 7.359 + 2.719 = 151.987`.
All norms are ambient Euclidean operator norms, independent of `d` and `T`. -/
theorem norm_second_fderiv_carmonChain_pullback_le_152 {d T : ℕ}
    {U : Fin T → Point d} (hU : Orthonormal ℝ U) (y : Point d) :
    ‖fderiv ℝ (fderiv ℝ (fun x : Point d => carmonChain (frameCoordinates U x))) y‖ ≤ 152 := by
  let a : Fin T → ℝ := fun k => chainPredecessor (frameCoordinates U y) k
  let b : Fin T → ℝ := frameCoordinates U y
  have horth : Pairwise (fun i j => inner ℝ (U i) (U j) = 0) :=
    fun _ _ hij => hU.inner_eq_zero hij
  have hnorm : ∀ i, ‖U i‖ ≤ 1 := fun i => (hU.norm_eq_one i).le
  have hp := chainPredecessorVector_pairwise hU
  have hpn := chainPredecessorVector_norm_le hU
  have haa := norm_orthogonalCoefficientBlock_le hp hpn hp hpn
    (fun k => chainLinkPrevPrev (a k) (b k)) (by norm_num : (0 : ℝ) ≤ 2691 / 20)
    (fun k => abs_chainLinkPrevPrev_le (a k) (b k))
  have hab := norm_orthogonalCoefficientBlock_le horth hnorm hp hpn
    (fun k => chainLinkPrevCurrent (a k) (b k)) (by norm_num : (0 : ℝ) ≤ 7359 / 1000)
    (fun k => abs_chainLinkPrevCurrent_le (a k) (b k))
  have hba := norm_orthogonalCoefficientBlock_le hp hpn horth hnorm
    (fun k => chainLinkPrevCurrent (a k) (b k)) (by norm_num : (0 : ℝ) ≤ 7359 / 1000)
    (fun k => abs_chainLinkPrevCurrent_le (a k) (b k))
  have hbb := norm_orthogonalCoefficientBlock_le horth hnorm horth hnorm
    (fun k => chainLinkCurrentCurrent (a k) (b k)) (by norm_num : (0 : ℝ) ≤ 2719 / 1000)
    (fun k => abs_chainLinkCurrentCurrent_le (a k) (b k))
  rw [(hasFDerivAt_fderiv_carmonChain_pullback U y).fderiv]
  unfold carmonChainSecondMap
  dsimp only
  calc
    _ ≤ ((‖orthogonalCoefficientBlock (chainPredecessorVector U) (chainPredecessorVector U)
          (fun k => chainLinkPrevPrev (a k) (b k))‖ +
        ‖orthogonalCoefficientBlock U (chainPredecessorVector U)
          (fun k => chainLinkPrevCurrent (a k) (b k))‖) +
        ‖orthogonalCoefficientBlock (chainPredecessorVector U) U
          (fun k => chainLinkPrevCurrent (a k) (b k))‖) +
        ‖orthogonalCoefficientBlock U U (fun k => chainLinkCurrentCurrent (a k) (b k))‖ := by
      exact (ContinuousLinearMap.opNorm_add_le _ _).trans
        (add_le_add ((ContinuousLinearMap.opNorm_add_le _ _).trans
          (add_le_add (ContinuousLinearMap.opNorm_add_le _ _) le_rfl)) le_rfl)
    _ ≤ ((2691 / 20 : ℝ) + 7359 / 1000 + 7359 / 1000) + 2719 / 1000 :=
      add_le_add (add_le_add (add_le_add haa hab) hba) hbb
    _ ≤ 152 := by norm_num

end

end HeavyTailedNoise
end

-- From HeavyTailedNoise.Analysis.CarmonChainStationarity
section
namespace HeavyTailedNoise

open Set Filter
open scoped BigOperators Topology Classical
noncomputable section

theorem carmonPsi_monotone : Monotone carmonPsi :=
  monotone_of_deriv_nonneg (contDiff_carmonPsi_two.differentiable (by norm_num)) deriv_carmonPsi_nonneg

theorem one_le_carmonPsi_of_one_le {t : ℝ} (ht : 1 ≤ t) : 1 ≤ carmonPsi t := by
  calc
    1 = carmonPsi 1 := carmonPsi_one.symm
    _ ≤ carmonPsi t := carmonPsi_monotone ht

theorem one_lt_deriv_carmonPhi_of_abs_lt_one {t : ℝ} (ht : |t| < 1) :
    1 < deriv carmonPhi t := by
  have hs : t ^ 2 < 1 := by
    have h := (sq_lt_sq₀ (abs_nonneg t) (by norm_num : (0 : ℝ) ≤ 1)).mpr ht
    simpa only [sq_abs, one_pow] using h
  rw [deriv_carmonPhi, ← Real.exp_half 1, ← Real.exp_add, Real.one_lt_exp_iff]
  linarith

theorem chainLinkPrev_nonpos (a b : ℝ) : chainLinkPrev a b ≤ 0 := by
  unfold chainLinkPrev
  nlinarith [mul_nonneg (deriv_carmonPsi_nonneg (-a)) (carmonPhi_pos (-b)).le,
    mul_nonneg (deriv_carmonPsi_nonneg a) (carmonPhi_pos b).le]

theorem chainLinkCurrent_nonpos (a b : ℝ) : chainLinkCurrent a b ≤ 0 := by
  unfold chainLinkCurrent
  nlinarith [mul_nonneg (carmonPsi_nonneg (-a)) (deriv_carmonPhi_pos (-b)).le,
    mul_nonneg (carmonPsi_nonneg a) (deriv_carmonPhi_pos b).le]

theorem chainLinkCurrent_lt_neg_one {a b : ℝ} (ha : 1 ≤ |a|) (hb : |b| < 1) :
    chainLinkCurrent a b < -1 := by
  by_cases ha0 : 0 ≤ a
  · have ha1 : 1 ≤ a := by simpa only [abs_of_nonneg ha0] using ha
    have hψ := one_le_carmonPsi_of_one_le ha1
    have hφ := one_lt_deriv_carmonPhi_of_abs_lt_one hb
    have hm := mul_le_mul_of_nonneg_right hψ (deriv_carmonPhi_pos b).le
    have hp : 1 < carmonPsi a * deriv carmonPhi b := hφ.trans_le (by simpa using hm)
    have hz : carmonPsi (-a) = 0 := carmonPsi_zero_of_le (by linarith)
    simp only [chainLinkCurrent, hz, neg_zero, zero_mul, zero_sub]
    exact neg_lt_neg hp
  · have ha0' : a < 0 := lt_of_not_ge ha0
    have ha1 : 1 ≤ -a := by simpa only [abs_of_neg ha0'] using ha
    have hψ := one_le_carmonPsi_of_one_le ha1
    have hφ := one_lt_deriv_carmonPhi_of_abs_lt_one (t := -b) (by simpa using hb)
    have hm := mul_le_mul_of_nonneg_right hψ (deriv_carmonPhi_pos (-b)).le
    have hp : 1 < carmonPsi (-a) * deriv carmonPhi (-b) := hφ.trans_le (by simpa using hm)
    have hz : carmonPsi a = 0 := carmonPsi_zero_of_le (by linarith)
    simp only [chainLinkCurrent, hz, zero_mul, sub_zero, neg_mul]
    exact neg_lt_neg hp

theorem orthonormal_real_inner_nonneg {d T : ℕ} {U : Fin T → Point d}
    (hU : Orthonormal ℝ U) (i k : Fin T) : 0 ≤ inner ℝ (U i) (U k) := by
  rw [orthonormal_iff_ite.mp hU i k]
  split_ifs <;> norm_num

theorem chainPredecessorVector_inner_nonneg {d T : ℕ} {U : Fin T → Point d}
    (hU : Orthonormal ℝ U) (i k : Fin T) :
    0 ≤ inner ℝ (chainPredecessorVector U i) (U k) := by
  by_cases hi : i.val = 0
  · simp [chainPredecessorVector, hi]
  · simp only [chainPredecessorVector, dif_neg hi]
    exact orthonormal_real_inner_nonneg hU _ k

/-- The actual ambient Carmon force at a frontier coordinate. -/
theorem fderiv_carmonChain_frontier_lt_neg_one {d T : ℕ} {U : Fin T → Point d}
    (hU : Orthonormal ℝ U) (y : Point d) (k : Fin T)
    (hprev : 1 ≤ |chainPredecessor (frameCoordinates U y) k|)
    (hcurrent : |frameCoordinates U y k| < 1) :
    fderiv ℝ (fun x : Point d => carmonChain (frameCoordinates U x)) y (U k) < -1 := by
  let c : Fin T → ℝ := fun i =>
    chainLinkPrev (chainPredecessor (frameCoordinates U y) i) (frameCoordinates U y i) *
      inner ℝ (chainPredecessorVector U i) (U k) +
    chainLinkCurrent (chainPredecessor (frameCoordinates U y) i) (frameCoordinates U y i) *
      inner ℝ (U i) (U k)
  have hc (i : Fin T) : c i ≤ 0 := add_nonpos
    (mul_nonpos_of_nonpos_of_nonneg (chainLinkPrev_nonpos _ _) (chainPredecessorVector_inner_nonneg hU i k))
    (mul_nonpos_of_nonpos_of_nonneg (chainLinkCurrent_nonpos _ _) (orthonormal_real_inner_nonneg hU i k))
  have hsum : (∑ i : Fin T, c i) ≤ c k := by
    have hr : (∑ i ∈ Finset.univ.erase k, c i) ≤ 0 := Finset.sum_nonpos (fun i _ => hc i)
    have heq := Finset.sum_erase_add Finset.univ c (Finset.mem_univ k)
    linarith
  have hself : inner ℝ (U k) (U k) = 1 := by simpa using orthonormal_iff_ite.mp hU k k
  have hck : c k = chainLinkCurrent (chainPredecessor (frameCoordinates U y) k) (frameCoordinates U y k) := by
    simp [c, chainPredecessorVector_orthogonal hU k, hU.norm_eq_one k]
  rw [(hasFDerivAt_carmonChain_pullback U y).fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, innerSL_apply_apply, smul_eq_mul]
  change (∑ i : Fin T, c i) < -1
  exact hsum.trans_lt (by rw [hck]; exact chainLinkCurrent_lt_neg_one hprev hcurrent)

theorem exists_carmon_frontier_of_small_coordinate {T : ℕ} (z : Fin T → ℝ)
    (hs : ∃ i, |z i| < 1) : ∃ k, |z k| < 1 ∧ 1 ≤ |chainPredecessor z k| := by
  let s := Finset.univ.filter (fun i : Fin T => |z i| < 1)
  have hsne : s.Nonempty := by
    obtain ⟨i, hi⟩ := hs
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let k := s.min' hsne
  have hkmem : k ∈ s := Finset.min'_mem s hsne
  refine ⟨k, (Finset.mem_filter.mp hkmem).2, ?_⟩
  by_cases hk0 : k.val = 0
  · simp [chainPredecessor, hk0]
  · let i : Fin T := ⟨k.val - 1, by omega⟩
    have hki : ¬ |z i| < 1 := by
      intro hi
      have himem : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      have hle : k ≤ i := Finset.min'_le s i himem
      change k.val ≤ k.val - 1 at hle
      omega
    simpa [chainPredecessor, hk0, i] using le_of_not_gt hki


end

end HeavyTailedNoise
end

-- From HeavyTailedNoise.Analysis.CarmonChainProperties
section
/-!
Properties of the unscaled Carmon chain on its actual Euclidean domain.
The raw scalar chain remains `carmonChain`; this file only transports that
single definition through the standard orthonormal frame.
-/

namespace HeavyTailedNoise

open scoped BigOperators
noncomputable section

/-- Standard orthonormal frame, including the empty zero-dimensional frame. -/
def carmonStandardFrame (T : ℕ) (i : Fin T) : Point T :=
  EuclideanSpace.single i 1

theorem orthonormal_carmonStandardFrame (T : ℕ) :
    Orthonormal ℝ (carmonStandardFrame T) :=
  EuclideanSpace.orthonormal_single

@[simp] theorem frameCoordinates_carmonStandardFrame {T : ℕ} (x : Point T) :
    frameCoordinates (carmonStandardFrame T) x = (fun i => x i) := by
  funext i
  simp [frameCoordinates, carmonStandardFrame, EuclideanSpace.inner_single_left]

/-- The exact population chain, with the Euclidean norm on its domain. -/
def carmonChainValue {T : ℕ} (x : Point T) : ℝ := carmonChain (fun i => x i)

theorem carmonChainValue_eq_pullback (T : ℕ) :
    (carmonChainValue (T := T)) =
      (fun x => carmonChain (frameCoordinates (carmonStandardFrame T) x)) := by
  funext x
  simp [carmonChainValue]

/-- The unique explicit population gradient, synthesized from the link derivatives. -/
def carmonChainGradient {T : ℕ} (x : Point T) : Point T :=
  ∑ k : Fin T,
    (chainLinkPrev (chainPredecessor (fun i => x i) k) (x k) •
        chainPredecessorVector (carmonStandardFrame T) k +
      chainLinkCurrent (chainPredecessor (fun i => x i) k) (x k) •
        carmonStandardFrame T k)

theorem hasGradientAt_carmonChainValue {T : ℕ} (x : Point T) :
    HasGradientAt carmonChainValue (carmonChainGradient x) x := by
  rw [hasGradientAt_iff_hasFDerivAt, carmonChainValue_eq_pullback]
  convert (hasFDerivAt_carmonChain_pullback (carmonStandardFrame T) x) using 1 <;> try with_unfolding_all rfl
  all_goals (ext v; simp [carmonChainGradient, InnerProductSpace.toDual_apply_apply,
    innerSL_apply_apply, sum_inner, real_inner_smul_left, inner_add_left])

theorem carmonChainGradient_eq_gradient (T : ℕ) :
    (carmonChainGradient (T := T)) = gradient (carmonChainValue (T := T)) := by
  funext x
  exact (hasGradientAt_carmonChainValue x).unique
    (hasGradientAt_carmonChainValue x).differentiableAt.hasGradientAt

theorem contDiff_carmonChainValue_two (T : ℕ) :
    ContDiff ℝ 2 (carmonChainValue (T := T)) := by
  rw [carmonChainValue_eq_pullback]
  exact (contDiff_carmonChain_two T).comp
    (contDiff_frameCoordinates_two (carmonStandardFrame T))

theorem contDiff_carmonChainGradient_one (T : ℕ) :
    ContDiff ℝ 1 (carmonChainGradient (T := T)) := by
  rw [carmonChainGradient_eq_gradient]
  exact (InnerProductSpace.toDual ℝ (Point T)).symm.contDiff.comp
    ((contDiff_carmonChainValue_two T).fderiv_right (m := 1) (by norm_num))

theorem norm_carmonChainGradient_le_23_sqrt {T : ℕ} (x : Point T) :
    ‖carmonChainGradient x‖ ≤ 23 * Real.sqrt T := by
  have heq : fderiv ℝ carmonChainValue x =
      InnerProductSpace.toDual ℝ (Point T) (carmonChainGradient x) :=
    (hasGradientAt_carmonChainValue x).hasFDerivAt.fderiv
  have hn := norm_fderiv_carmonChain_pullback_le_23_sqrt
    (orthonormal_carmonStandardFrame T) x
  rw [← carmonChainValue_eq_pullback, heq] at hn
  simpa using hn

theorem norm_second_fderiv_carmonChainValue_le_152 {T : ℕ} (x : Point T) :
    ‖fderiv ℝ (fderiv ℝ (carmonChainValue (T := T))) x‖ ≤ 152 := by
  rw [carmonChainValue_eq_pullback]
  exact norm_second_fderiv_carmonChain_pullback_le_152
    (orthonormal_carmonStandardFrame T) x

theorem lipschitzWith_carmonChainGradient (T : ℕ) :
    LipschitzWith 152 (carmonChainGradient (T := T)) := by
  have hf : Differentiable ℝ (fderiv ℝ (carmonChainValue (T := T))) :=
    ((contDiff_carmonChainValue_two T).fderiv_right
      (m := 1) (by norm_num)).differentiable (by norm_num)
  have hLips : LipschitzWith 152 (fderiv ℝ (carmonChainValue (T := T))) :=
    lipschitzWith_of_nnnorm_fderiv_le hf (fun x => by
      exact_mod_cast norm_second_fderiv_carmonChainValue_le_152 x)
  have hcomp := (InnerProductSpace.toDual ℝ (Point T)).symm.lipschitz.comp hLips
  rw [one_mul] at hcomp
  rw [carmonChainGradient_eq_gradient]
  exact hcomp

theorem norm_carmonChainGradient_sub_le_152 {T : ℕ} (x y : Point T) :
    ‖carmonChainGradient x - carmonChainGradient y‖ ≤ 152 * ‖x - y‖ :=
  (lipschitzWith_carmonChainGradient T).norm_sub_le x y

theorem continuous_carmonChainGradient (T : ℕ) :
    Continuous (carmonChainGradient (T := T)) :=
  (lipschitzWith_carmonChainGradient T).continuous

theorem norm_fderiv_carmonChainGradient_le_152 {T : ℕ} (x : Point T) :
    ‖fderiv ℝ (carmonChainGradient (T := T)) x‖ ≤ 152 :=
  norm_fderiv_le_of_lipschitz ℝ (lipschitzWith_carmonChainGradient T)

theorem carmonChainValue_gap_le_12T {T : ℕ} (x : Point T) :
    carmonChainValue (0 : Point T) - carmonChainValue x ≤ 12 * T := by
  have hl := carmonChain_lower_bound (fun i => x i)
  have hz := carmonChain_zero_nonpos T
  change carmonChain (fun _ : Fin T => 0) - carmonChain (fun i => x i) ≤ _
  linarith

private theorem carmon_sum_apply {T : ℕ} (v : Fin T → Point T) (i : Fin T) :
    (∑ k, v k) i = ∑ k, v k i := by
  change (WithLp.ofLp (∑ k, v k)) i = _
  rw [WithLp.ofLp_sum, Finset.sum_apply]

private theorem carmonStandardFrame_synthesis_apply {T : ℕ}
    (c : Fin T → ℝ) (i : Fin T) :
    (∑ k : Fin T, c k • carmonStandardFrame T k) i = c i := by
  simp [carmon_sum_apply, carmonStandardFrame, PiLp.single_apply]

private theorem carmonPredecessor_synthesis_apply {T : ℕ}
    (c : Fin T → ℝ) (i : Fin T) :
    (∑ k : Fin T, c k • chainPredecessorVector (carmonStandardFrame T) k) i =
      if h : i.val + 1 < T then c ⟨i.val + 1, h⟩ else 0 := by
  classical
  by_cases hs : i.val + 1 < T
  · simp only [dif_pos hs]
    let j : Fin T := ⟨i.val + 1, hs⟩
    have hj : j.val ≠ 0 := by dsimp [j]; omega
    have hji : (⟨j.val - 1, by omega⟩ : Fin T) = i := by
      apply Fin.ext
      simp [j]
    rw [carmon_sum_apply]
    calc
      (∑ k : Fin T, (c k • chainPredecessorVector (carmonStandardFrame T) k) i) =
          (c j • chainPredecessorVector (carmonStandardFrame T) j) i := by
        apply Finset.sum_eq_single j
        · intro k hk hkj
          by_cases hk0 : k.val = 0
          · simp [chainPredecessorVector, hk0]
          · have hpred : (⟨k.val - 1, by omega⟩ : Fin T) ≠ i := by
              intro h
              apply hkj
              apply Fin.ext
              have hv := congrArg Fin.val h
              dsimp [j] at *
              omega
            simp [chainPredecessorVector, hk0, carmonStandardFrame,
              PiLp.single_apply, hpred, Ne.symm hpred]
        · simp
      _ = c ⟨i.val + 1, hs⟩ := by
        simp [chainPredecessorVector, hj, hji, carmonStandardFrame,
          PiLp.single_apply, j]
  · simp only [dif_neg hs]
    rw [carmon_sum_apply]
    apply Finset.sum_eq_zero
    intro k hk
    by_cases hk0 : k.val = 0
    · simp [chainPredecessorVector, hk0]
    · have hpred : (⟨k.val - 1, by omega⟩ : Fin T) ≠ i := by
        intro h
        have hv := congrArg Fin.val h
        simp only [Fin.val_mk] at hv
        omega
      simp [chainPredecessorVector, hk0, carmonStandardFrame,
        PiLp.single_apply, hpred, Ne.symm hpred]

/-- Each coordinate receives exactly its current link and its successor link. -/
theorem carmonChainGradient_apply {T : ℕ} (x : Point T) (i : Fin T) :
    carmonChainGradient x i =
      chainLinkCurrent (chainPredecessor (fun k => x k) i) (x i) +
        if h : i.val + 1 < T then chainLinkPrev (x i) (x ⟨i.val + 1, h⟩) else 0 := by
  unfold carmonChainGradient
  rw [Finset.sum_add_distrib]
  simp only [PiLp.add_apply, carmonStandardFrame_synthesis_apply,
    carmonPredecessor_synthesis_apply]
  by_cases hs : i.val + 1 < T
  · simp only [dif_pos hs]
    have hj : i.val + 1 ≠ 0 := by omega
    have hji : (⟨i.val + 1 - 1, by omega⟩ : Fin T) = i := by
      apply Fin.ext
      simp
    simp [chainPredecessor, hj, hji, add_comm]
  · simp [hs]

theorem abs_carmonChainGradient_apply_le_23 {T : ℕ} (x : Point T) (i : Fin T) :
    |carmonChainGradient x i| ≤ 23 := by
  rw [carmonChainGradient_apply]
  split_ifs
  · exact (abs_add_le _ _).trans
      ((add_le_add (abs_chainLinkCurrent_le _ _) (abs_chainLinkPrev_le _ _)).trans
        (by norm_num))
  · simpa using (abs_chainLinkCurrent_le
      (chainPredecessor (fun k => x k) i) (x i)).trans (by norm_num)

theorem chainLinkPrev_eq_zero_of_abs_le_half {a b : ℝ} (ha : |a| ≤ 1 / 2) :
    chainLinkPrev a b = 0 := by
  have hap := (abs_le.mp ha).2
  have han : -a ≤ 1 / 2 := by linarith [(abs_le.mp ha).1]
  simp [chainLinkPrev, deriv_carmonPsi_zero_of_le hap, deriv_carmonPsi_zero_of_le han]

theorem chainLinkCurrent_eq_zero_of_abs_le_half {a b : ℝ} (ha : |a| ≤ 1 / 2) :
    chainLinkCurrent a b = 0 := by
  have hap := (abs_le.mp ha).2
  have han : -a ≤ 1 / 2 := by linarith [(abs_le.mp ha).1]
  simp [chainLinkCurrent, carmonPsi_zero_of_le hap, carmonPsi_zero_of_le han]

/-- The robust zero-chain property uses both predecessor and current thresholds. -/
theorem carmonChainGradient_apply_eq_zero {T : ℕ} (x : Point T) (i : Fin T)
    (hprev : |chainPredecessor (fun k => x k) i| ≤ 1 / 2)
    (hcurrent : |x i| ≤ 1 / 2) : carmonChainGradient x i = 0 := by
  rw [carmonChainGradient_apply, chainLinkCurrent_eq_zero_of_abs_le_half hprev]
  split_ifs <;> simp [chainLinkPrev_eq_zero_of_abs_le_half hcurrent]

theorem carmonChainGradient_tail_eq_zero {T n : ℕ} (x : Point T)
    (hx : ∀ i : Fin T, n ≤ i.val → |x i| ≤ 1 / 2)
    (i : Fin T) (hi : n + 1 ≤ i.val) : carmonChainGradient x i = 0 := by
  have hi0 : i.val ≠ 0 := by omega
  apply carmonChainGradient_apply_eq_zero
  · simpa [chainPredecessor, hi0] using
      hx ⟨i.val - 1, by omega⟩ (by change n ≤ i.val - 1; omega)
  · exact hx i (by omega)

/-- A coordinate with magnitude below one prevents stationarity of the chain. -/
theorem one_lt_norm_carmonChainGradient_of_small_coordinate {T : ℕ} (x : Point T)
    (hx : ∃ i : Fin T, |x i| < 1) : 1 < ‖carmonChainGradient x‖ := by
  obtain ⟨k, hk, hp⟩ := exists_carmon_frontier_of_small_coordinate (fun i => x i) hx
  have hfront := fderiv_carmonChain_frontier_lt_neg_one
    (orthonormal_carmonStandardFrame T) x k (by simpa using hp) (by simpa using hk)
  rw [← carmonChainValue_eq_pullback,
    (hasGradientAt_carmonChainValue x).hasFDerivAt.fderiv] at hfront
  have hc : carmonChainGradient x k < -1 := by
    simpa [InnerProductSpace.toDual_apply_apply, carmonStandardFrame,
      EuclideanSpace.inner_single_right] using hfront
  have hcoord : |carmonChainGradient x k| ≤ ‖carmonChainGradient x‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (carmonChainGradient x) k
  have ha := neg_le_abs (carmonChainGradient x k)
  linarith

end
end HeavyTailedNoise
end

-- From HeavyTailedNoise.Analysis.GateAlgebra
section
/-!
Algebra at the gated frontier. The exact cancellation is the deterministic
identity used when the next coordinate lies in the flat selector region and
the residual gate is fully open. It does not by itself establish prefix
locality of the full objective.
-/

namespace HeavyTailedNoise

open scoped Topology
open Filter

noncomputable section

/-- The polynomial used in each gate selector on its transition interval. -/
def smoothstepPolynomial (t : ℝ) : ℝ :=
  t ^ 3 * (6 * t ^ 2 - 15 * t + 10)

/-- The manuscript's quintic step, constant outside `[0, 1]`. -/
def smoothstep (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if 1 ≤ t then 1 else smoothstepPolynomial t

theorem smoothstep_zero_of_nonpos {t : ℝ} (ht : t ≤ 0) : smoothstep t = 0 := by
  simp [smoothstep, ht]

theorem smoothstep_one_of_one_le {t : ℝ} (ht : 1 ≤ t) : smoothstep t = 1 := by
  have hpos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  simp [smoothstep, not_le.mpr hpos, ht]

theorem smoothstepPolynomial_sub_one (t : ℝ) :
    smoothstepPolynomial t - 1 = (t - 1) ^ 3 * (6 * t ^ 2 + 3 * t + 1) := by
  unfold smoothstepPolynomial
  ring

theorem smoothstepPolynomial_zero : smoothstepPolynomial 0 = 0 := by
  norm_num [smoothstepPolynomial]

theorem smoothstepPolynomial_one : smoothstepPolynomial 1 = 1 := by
  norm_num [smoothstepPolynomial]

theorem continuous_smoothstepPolynomial : Continuous smoothstepPolynomial := by
  unfold smoothstepPolynomial
  fun_prop

theorem continuous_smoothstep : Continuous smoothstep := by
  have hinner : Continuous (fun t : ℝ =>
      if 1 ≤ t then (1 : ℝ) else smoothstepPolynomial t) := by
    apply Continuous.if
    · intro t ht
      change t ∈ frontier (Set.Ici 1) at ht
      have h : t = 1 := by simpa only [frontier_Ici,
        Set.mem_singleton_iff] using ht
      subst t
      exact smoothstepPolynomial_one.symm
    · exact continuous_const
    · exact continuous_smoothstepPolynomial
  unfold smoothstep
  apply Continuous.if
  · intro t ht
    change t ∈ frontier (Set.Iic 0) at ht
    have h : t = 0 := by simpa only [frontier_Iic,
      Set.mem_singleton_iff] using ht
    subst t
    norm_num [smoothstepPolynomial]
  · exact continuous_const
  · exact hinner

theorem hasDerivAt_smoothstep_zero : HasDerivAt smoothstep 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_left_right]
  constructor
  · have heq : (fun t : ℝ => slope smoothstep 0 t) =ᶠ[𝓝[<] (0 : ℝ)]
        (fun _ => (0 : ℝ)) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [slope_def_field, smoothstep_zero_of_nonpos ht.le,
        smoothstep_zero_of_nonpos le_rfl]
      simp
    exact (tendsto_congr' heq).2 tendsto_const_nhds
  · have hlt : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 :=
      (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono
        nhdsWithin_le_nhds
    have heq : (fun t : ℝ => slope smoothstep 0 t) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun t => t ^ 2 * (6 * t ^ 2 - 15 * t + 10)) := by
      filter_upwards [self_mem_nhdsWithin, hlt] with t ht0 ht1
      change 0 < t at ht0
      have hs : smoothstep t = smoothstepPolynomial t := by
        simp [smoothstep, not_le.mpr ht0, not_le.mpr ht1]
      rw [slope_def_field, hs, smoothstep_zero_of_nonpos le_rfl]
      unfold smoothstepPolynomial
      field_simp [ne_of_gt ht0]
      ring
    have hc : ContinuousAt (fun t : ℝ =>
        t ^ 2 * (6 * t ^ 2 - 15 * t + 10)) 0 := by fun_prop
    have hlim : Tendsto (fun t : ℝ =>
        t ^ 2 * (6 * t ^ 2 - 15 * t + 10)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    exact (tendsto_congr' heq).2 hlim

theorem deriv_smoothstep_zero : deriv smoothstep 0 = 0 :=
  hasDerivAt_smoothstep_zero.deriv

theorem hasDerivAt_smoothstep_one : HasDerivAt smoothstep 0 1 := by
  rw [hasDerivAt_iff_tendsto_slope_left_right]
  constructor
  · have hgt : ∀ᶠ t in 𝓝[<] (1 : ℝ), 0 < t :=
      (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono
        nhdsWithin_le_nhds
    have heq : (fun t : ℝ => slope smoothstep 1 t) =ᶠ[𝓝[<] (1 : ℝ)]
        (fun t => (t - 1) ^ 2 * (6 * t ^ 2 + 3 * t + 1)) := by
      filter_upwards [self_mem_nhdsWithin, hgt] with t ht1 ht0
      change t < 1 at ht1
      have hs : smoothstep t = smoothstepPolynomial t := by
        simp [smoothstep, not_le.mpr ht0, not_le.mpr ht1]
      rw [slope_def_field, hs, smoothstep_one_of_one_le le_rfl,
        smoothstepPolynomial_sub_one]
      field_simp [sub_ne_zero.mpr (ne_of_lt ht1)]
    have hc : ContinuousAt (fun t : ℝ =>
        (t - 1) ^ 2 * (6 * t ^ 2 + 3 * t + 1)) 1 := by fun_prop
    have hlim : Tendsto (fun t : ℝ =>
        (t - 1) ^ 2 * (6 * t ^ 2 + 3 * t + 1)) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    exact (tendsto_congr' heq).2 hlim
  · have heq : (fun t : ℝ => slope smoothstep 1 t) =ᶠ[𝓝[>] (1 : ℝ)]
        (fun _ => (0 : ℝ)) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [slope_def_field, smoothstep_one_of_one_le ht.le,
        smoothstep_one_of_one_le le_rfl]
      simp
    exact (tendsto_congr' heq).2 tendsto_const_nhds

theorem deriv_smoothstep_one : deriv smoothstep 1 = 0 :=
  hasDerivAt_smoothstep_one.deriv

theorem hasDerivAt_smoothstepPolynomial (x : ℝ) :
    HasDerivAt smoothstepPolynomial (30 * x ^ 2 * (x - 1) ^ 2) x := by
  have hfun : smoothstepPolynomial =
      (fun t : ℝ => 6 * t ^ 5 - 15 * t ^ 4 + 10 * t ^ 3) := by
    funext t
    unfold smoothstepPolynomial
    ring
  have h := ((((hasDerivAt_id x).pow 5).const_mul 6).sub
    (((hasDerivAt_id x).pow 4).const_mul 15)).add
    (((hasDerivAt_id x).pow 3).const_mul 10)
  rw [hfun]
  convert h using 1 <;> try with_unfolding_all rfl
  all_goals first | (funext t; dsimp) | (norm_num <;> ring)

theorem hasDerivAt_smoothstep_of_neg {x : ℝ} (hx : x < 0) :
    HasDerivAt smoothstep 0 x := by
  have hlocal : smoothstep =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
    filter_upwards [isOpen_Iio.mem_nhds hx] with t ht
    exact smoothstep_zero_of_nonpos ht.le
  exact (hasDerivAt_const (c := (0 : ℝ)) (x := x)).congr_of_eventuallyEq hlocal

theorem hasDerivAt_smoothstep_of_one_lt {x : ℝ} (hx : 1 < x) :
    HasDerivAt smoothstep 0 x := by
  have hlocal : smoothstep =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
    exact smoothstep_one_of_one_le ht.le
  exact (hasDerivAt_const (c := (1 : ℝ)) (x := x)).congr_of_eventuallyEq hlocal

theorem hasDerivAt_smoothstep_of_Ioo {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt smoothstep (30 * x ^ 2 * (x - 1) ^ 2) x := by
  have hlocal : smoothstep =ᶠ[𝓝 x] smoothstepPolynomial := by
    filter_upwards [isOpen_Ioo.mem_nhds (show x ∈ Set.Ioo (0 : ℝ) 1 from
      ⟨hx0, hx1⟩)] with t ht
    simp [smoothstep, not_le.mpr ht.1, not_le.mpr ht.2]
  exact (hasDerivAt_smoothstepPolynomial x).congr_of_eventuallyEq hlocal

theorem deriv_smoothstep_formula (x : ℝ) :
    deriv smoothstep x =
      if x ≤ 0 then 0 else if 1 ≤ x then 0 else 30 * x ^ 2 * (x - 1) ^ 2 := by
  by_cases hx0 : x ≤ 0
  · rw [if_pos hx0]
    rcases lt_or_eq_of_le hx0 with hneg | hzero
    · exact (hasDerivAt_smoothstep_of_neg hneg).deriv
    · subst x
      exact deriv_smoothstep_zero
  · rw [if_neg hx0]
    by_cases hx1 : 1 ≤ x
    · rw [if_pos hx1]
      rcases lt_or_eq_of_le hx1 with hgt | hone
      · exact (hasDerivAt_smoothstep_of_one_lt hgt).deriv
      · subst x
        exact deriv_smoothstep_one
    · rw [if_neg hx1]
      exact (hasDerivAt_smoothstep_of_Ioo (lt_of_not_ge hx0)
        (lt_of_not_ge hx1)).deriv

theorem hasDerivAt_deriv_smoothstep_zero :
    HasDerivAt (deriv smoothstep) 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_left_right]
  constructor
  · have heq : (fun t : ℝ => slope (deriv smoothstep) 0 t) =ᶠ[𝓝[<] (0 : ℝ)]
        (fun _ => (0 : ℝ)) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      change t < 0 at ht
      rw [slope_def_field, deriv_smoothstep_formula t, deriv_smoothstep_zero]
      simp [ht.le]
    exact (tendsto_congr' heq).2 tendsto_const_nhds
  · have hlt : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 :=
      (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono
        nhdsWithin_le_nhds
    have heq : (fun t : ℝ => slope (deriv smoothstep) 0 t) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun t => 30 * t * (t - 1) ^ 2) := by
      filter_upwards [self_mem_nhdsWithin, hlt] with t ht0 ht1
      change 0 < t at ht0
      rw [slope_def_field, deriv_smoothstep_formula t, deriv_smoothstep_zero]
      simp only [if_neg (not_le.mpr ht0), if_neg (not_le.mpr ht1)]
      field_simp [ne_of_gt ht0]
      ring
    have hc : ContinuousAt (fun t : ℝ => 30 * t * (t - 1) ^ 2) 0 := by fun_prop
    have hlim : Tendsto (fun t : ℝ => 30 * t * (t - 1) ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    exact (tendsto_congr' heq).2 hlim

theorem second_deriv_smoothstep_zero : deriv (deriv smoothstep) 0 = 0 :=
  hasDerivAt_deriv_smoothstep_zero.deriv

theorem hasDerivAt_deriv_smoothstep_one :
    HasDerivAt (deriv smoothstep) 0 1 := by
  rw [hasDerivAt_iff_tendsto_slope_left_right]
  constructor
  · have hgt : ∀ᶠ t in 𝓝[<] (1 : ℝ), 0 < t :=
      (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono
        nhdsWithin_le_nhds
    have heq : (fun t : ℝ => slope (deriv smoothstep) 1 t) =ᶠ[𝓝[<] (1 : ℝ)]
        (fun t => 30 * t ^ 2 * (t - 1)) := by
      filter_upwards [self_mem_nhdsWithin, hgt] with t ht1 ht0
      change t < 1 at ht1
      rw [slope_def_field, deriv_smoothstep_formula t, deriv_smoothstep_one]
      simp only [if_neg (not_le.mpr ht0), if_neg (not_le.mpr ht1)]
      field_simp [sub_ne_zero.mpr (ne_of_lt ht1)]
      ring
    have hc : ContinuousAt (fun t : ℝ => 30 * t ^ 2 * (t - 1)) 1 := by fun_prop
    have hlim : Tendsto (fun t : ℝ => 30 * t ^ 2 * (t - 1))
        (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    exact (tendsto_congr' heq).2 hlim
  · have heq : (fun t : ℝ => slope (deriv smoothstep) 1 t) =ᶠ[𝓝[>] (1 : ℝ)]
        (fun _ => (0 : ℝ)) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      change 1 < t at ht
      rw [slope_def_field, deriv_smoothstep_formula t, deriv_smoothstep_one]
      simp [ht.le]
    exact (tendsto_congr' heq).2 tendsto_const_nhds

theorem second_deriv_smoothstep_one : deriv (deriv smoothstep) 1 = 0 :=
  hasDerivAt_deriv_smoothstep_one.deriv

theorem continuous_deriv_smoothstep : Continuous (deriv smoothstep) := by
  have hfun : deriv smoothstep = (fun t : ℝ =>
      if t ≤ 0 then 0 else if 1 ≤ t then 0 else 30 * t ^ 2 * (t - 1) ^ 2) := by
    funext t
    exact deriv_smoothstep_formula t
  rw [hfun]
  have hpoly : Continuous (fun t : ℝ => 30 * t ^ 2 * (t - 1) ^ 2) := by fun_prop
  have hinner : Continuous (fun t : ℝ =>
      if 1 ≤ t then (0 : ℝ) else 30 * t ^ 2 * (t - 1) ^ 2) := by
    apply Continuous.if
    · intro t ht
      change t ∈ frontier (Set.Ici 1) at ht
      have h : t = 1 := by simpa only [frontier_Ici,
        Set.mem_singleton_iff] using ht
      subst t
      norm_num
    · exact continuous_const
    · exact hpoly
  apply Continuous.if
  · intro t ht
    change t ∈ frontier (Set.Iic 0) at ht
    have h : t = 0 := by simpa only [frontier_Iic,
      Set.mem_singleton_iff] using ht
    subst t
    norm_num
  · exact continuous_const
  · exact hinner

theorem hasDerivAt_smoothstepFirstPolynomial (x : ℝ) :
    HasDerivAt (fun t : ℝ => 30 * t ^ 2 * (t - 1) ^ 2)
      (60 * x * (x - 1) * (2 * x - 1)) x := by
  have hfun : (fun t : ℝ => 30 * t ^ 2 * (t - 1) ^ 2) =
      (fun t : ℝ => 30 * t ^ 4 - 60 * t ^ 3 + 30 * t ^ 2) := by
    funext t
    ring
  have h := ((((hasDerivAt_id x).pow 4).const_mul 30).sub
    (((hasDerivAt_id x).pow 3).const_mul 60)).add
    (((hasDerivAt_id x).pow 2).const_mul 30)
  rw [hfun]
  convert h using 1 <;> try with_unfolding_all rfl
  all_goals first | (funext t; dsimp) | (norm_num <;> ring)

theorem hasDerivAt_deriv_smoothstep_of_neg {x : ℝ} (hx : x < 0) :
    HasDerivAt (deriv smoothstep) 0 x := by
  have hlocal : deriv smoothstep =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
    filter_upwards [isOpen_Iio.mem_nhds hx] with t ht
    change t < 0 at ht
    rw [deriv_smoothstep_formula t]
    simp [ht.le]
  exact (hasDerivAt_const (c := (0 : ℝ)) (x := x)).congr_of_eventuallyEq hlocal

theorem hasDerivAt_deriv_smoothstep_of_one_lt {x : ℝ} (hx : 1 < x) :
    HasDerivAt (deriv smoothstep) 0 x := by
  have hlocal : deriv smoothstep =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
    change 1 < t at ht
    have ht0 : ¬ t ≤ 0 := not_le.mpr (lt_trans zero_lt_one ht)
    rw [deriv_smoothstep_formula t]
    simp [ht0, ht.le]
  exact (hasDerivAt_const (c := (0 : ℝ)) (x := x)).congr_of_eventuallyEq hlocal

theorem hasDerivAt_deriv_smoothstep_of_Ioo {x : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt (deriv smoothstep) (60 * x * (x - 1) * (2 * x - 1)) x := by
  have hlocal : deriv smoothstep =ᶠ[𝓝 x]
      (fun t : ℝ => 30 * t ^ 2 * (t - 1) ^ 2) := by
    filter_upwards [isOpen_Ioo.mem_nhds (show x ∈ Set.Ioo (0 : ℝ) 1 from
      ⟨hx0, hx1⟩)] with t ht
    rw [deriv_smoothstep_formula t]
    simp [not_le.mpr ht.1, not_le.mpr ht.2]
  exact (hasDerivAt_smoothstepFirstPolynomial x).congr_of_eventuallyEq hlocal

theorem second_deriv_smoothstep_formula (x : ℝ) :
    deriv (deriv smoothstep) x =
      if x ≤ 0 then 0 else if 1 ≤ x then 0 else
        60 * x * (x - 1) * (2 * x - 1) := by
  by_cases hx0 : x ≤ 0
  · rw [if_pos hx0]
    rcases lt_or_eq_of_le hx0 with hneg | hzero
    · exact (hasDerivAt_deriv_smoothstep_of_neg hneg).deriv
    · subst x
      exact second_deriv_smoothstep_zero
  · rw [if_neg hx0]
    by_cases hx1 : 1 ≤ x
    · rw [if_pos hx1]
      rcases lt_or_eq_of_le hx1 with hgt | hone
      · exact (hasDerivAt_deriv_smoothstep_of_one_lt hgt).deriv
      · subst x
        exact second_deriv_smoothstep_one
    · rw [if_neg hx1]
      exact (hasDerivAt_deriv_smoothstep_of_Ioo (lt_of_not_ge hx0)
        (lt_of_not_ge hx1)).deriv

theorem continuous_second_deriv_smoothstep :
    Continuous (deriv (deriv smoothstep)) := by
  have hfun : deriv (deriv smoothstep) = (fun t : ℝ =>
      if t ≤ 0 then 0 else if 1 ≤ t then 0 else
        60 * t * (t - 1) * (2 * t - 1)) := by
    funext t
    exact second_deriv_smoothstep_formula t
  rw [hfun]
  have hpoly : Continuous (fun t : ℝ =>
      60 * t * (t - 1) * (2 * t - 1)) := by fun_prop
  have hinner : Continuous (fun t : ℝ =>
      if 1 ≤ t then (0 : ℝ) else 60 * t * (t - 1) * (2 * t - 1)) := by
    apply Continuous.if
    · intro t ht
      change t ∈ frontier (Set.Ici 1) at ht
      have h : t = 1 := by simpa only [frontier_Ici,
        Set.mem_singleton_iff] using ht
      subst t
      norm_num
    · exact continuous_const
    · exact hpoly
  apply Continuous.if
  · intro t ht
    change t ∈ frontier (Set.Iic 0) at ht
    have h : t = 0 := by simpa only [frontier_Iic,
      Set.mem_singleton_iff] using ht
    subst t
    norm_num
  · exact continuous_const
  · exact hinner

theorem differentiable_smoothstep : Differentiable ℝ smoothstep := by
  intro x
  by_cases hx0 : x ≤ 0
  · rcases lt_or_eq_of_le hx0 with hneg | hzero
    · exact (hasDerivAt_smoothstep_of_neg hneg).differentiableAt
    · subst x
      exact hasDerivAt_smoothstep_zero.differentiableAt
  · by_cases hx1 : 1 ≤ x
    · rcases lt_or_eq_of_le hx1 with hgt | hone
      · exact (hasDerivAt_smoothstep_of_one_lt hgt).differentiableAt
      · subst x
        exact hasDerivAt_smoothstep_one.differentiableAt
    · exact (hasDerivAt_smoothstep_of_Ioo (lt_of_not_ge hx0)
        (lt_of_not_ge hx1)).differentiableAt

theorem differentiable_deriv_smoothstep :
    Differentiable ℝ (deriv smoothstep) := by
  intro x
  by_cases hx0 : x ≤ 0
  · rcases lt_or_eq_of_le hx0 with hneg | hzero
    · exact (hasDerivAt_deriv_smoothstep_of_neg hneg).differentiableAt
    · subst x
      exact hasDerivAt_deriv_smoothstep_zero.differentiableAt
  · by_cases hx1 : 1 ≤ x
    · rcases lt_or_eq_of_le hx1 with hgt | hone
      · exact (hasDerivAt_deriv_smoothstep_of_one_lt hgt).differentiableAt
      · subst x
        exact hasDerivAt_deriv_smoothstep_one.differentiableAt
    · exact (hasDerivAt_deriv_smoothstep_of_Ioo (lt_of_not_ge hx0)
        (lt_of_not_ge hx1)).differentiableAt

theorem contDiff_smoothstep_two : ContDiff ℝ 2 smoothstep := by
  have htwo : iteratedDeriv 2 smoothstep = deriv (deriv smoothstep) := by
    rw [show (2 : ℕ) = 1 + 1 by norm_num, iteratedDeriv_succ,
      iteratedDeriv_one]
  apply contDiff_nat_iff_iteratedDeriv.mpr
  constructor
  · intro m hm
    have hmNat : m ≤ 2 := by exact_mod_cast hm
    have hcases : m = 0 ∨ m = 1 ∨ m = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · simpa [iteratedDeriv_zero] using continuous_smoothstep
    · simpa [iteratedDeriv_one] using continuous_deriv_smoothstep
    · simpa [htwo] using continuous_second_deriv_smoothstep
  · intro m hm
    have hmNat : m < 2 := by exact_mod_cast hm
    have hcases : m = 0 ∨ m = 1 := by omega
    rcases hcases with rfl | rfl
    · simpa [iteratedDeriv_zero] using differentiable_smoothstep
    · simpa [iteratedDeriv_one] using differentiable_deriv_smoothstep

/-- A rescaled selector is identically zero whenever its input is strictly
below the lower threshold, including on a neighborhood of that input. -/
def stepWindow (a w z : ℝ) : ℝ := smoothstep ((|z| - a) / w)

theorem stepWindow_zero_of_abs_lt {a w z : ℝ} (hw : 0 < w) (hz : |z| < a) :
    stepWindow a w z = 0 := by
  apply smoothstep_zero_of_nonpos
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hz.le) hw.le

theorem stepWindow_eventually_zero {a w z : ℝ} (hw : 0 < w) (hz : |z| < a) :
    (fun v : ℝ => stepWindow a w v) =ᶠ[nhds z] (fun _ => 0) := by
  have hopen : IsOpen {v : ℝ | |v| < a} := isOpen_lt continuous_abs continuous_const
  filter_upwards [hopen.mem_nhds hz] with v hv
  exact stepWindow_zero_of_abs_lt hw hv

/-- The unmodified signed Carmon link between neighboring coordinates. -/
def chainLink (ψ φ : ℝ → ℝ) (a b : ℝ) : ℝ :=
  ψ (-a) * φ (-b) - ψ a * φ b

/-- The correction attached to the same link. -/
def frontierCorrection (ψ φ ω : ℝ → ℝ) (κ a b : ℝ) : ℝ :=
  (ψ a * (φ b - φ 0 + κ) + ψ (-a) * (φ 0 - φ (-b) + κ)) * (1 - ω b)

/-- When the selector is flat zero and the residual gate is fully open,
the next-coordinate dependence cancels exactly. -/
theorem gated_frontier_cancellation
    (ψ φ ω χ : ℝ → ℝ) (κ a b s : ℝ)
    (hω : ω b = 0) (hχ : χ s = 0) :
    chainLink ψ φ a b + (1 - χ s) * frontierCorrection ψ φ ω κ a b =
      ψ a * (κ - φ 0) + ψ (-a) * (φ 0 + κ) := by
  simp only [chainLink, frontierCorrection, hω, hχ]
  ring

/-- Agreement on an open neighborhood, rather than equality at a single
point, is sufficient to transfer equality to gradients. -/
theorem gradients_eq_of_eqOn_open {d : ℕ} {f g : Point d → ℝ}
    {gradf gradg : Point d} {x : Point d} {s : Set (Point d)}
    (hs : IsOpen s) (hx : x ∈ s) (hfg : Set.EqOn f g s)
    (hf : HasGradientAt f gradf x) (hg : HasGradientAt g gradg x) :
    gradf = gradg := by
  have hlocal : g =ᶠ[nhds x] f := by
    filter_upwards [hs.mem_nhds hx] with y hy
    exact (hfg hy).symm
  exact (hf.congr_of_eventuallyEq hlocal).unique hg

end

theorem smoothstep_lt_one_of_lt {t : ℝ} (ht : t < 1) : smoothstep t < 1 := by
  by_cases ht0 : t ≤ 0
  · rw [smoothstep_zero_of_nonpos ht0]
    norm_num
  · have htpos : 0 < t := lt_of_not_ge ht0
    have hcube : (t - 1) ^ 3 < 0 := by
      have h := mul_neg_of_pos_of_neg
        (sq_pos_of_ne_zero (sub_ne_zero.mpr ht.ne)) (sub_neg.mpr ht)
      nlinarith
    have hpoly : 0 < 6 * t ^ 2 + 3 * t + 1 := by positivity
    have h := mul_neg_of_neg_of_pos hcube hpoly
    rw [← smoothstepPolynomial_sub_one] at h
    simpa [smoothstep, ht0, not_le.mpr ht] using (sub_neg.mp h)

theorem smoothstep_nonneg (t : ℝ) : 0 ≤ smoothstep t := by
  by_cases h0 : t ≤ 0
  · simp [smoothstep_zero_of_nonpos h0]
  · by_cases h1 : 1 ≤ t
    · simp [smoothstep_one_of_one_le h1]
    · have ht : 0 ≤ t := (lt_of_not_ge h0).le
      have hp : 0 ≤ 6 * t ^ 2 - 15 * t + 10 := by
        nlinarith [sq_nonneg (t - 5 / 4)]
      simpa [smoothstep, h0, h1, smoothstepPolynomial] using
        mul_nonneg (pow_nonneg ht 3) hp

theorem smoothstep_le_one (t : ℝ) : smoothstep t ≤ 1 := by
  by_cases ht : t < 1
  · exact (smoothstep_lt_one_of_lt ht).le
  · simp [smoothstep_one_of_one_le (le_of_not_gt ht)]

/-- Exact `ω₆`, including the original disjoint transition window. -/
theorem abs_deriv_smoothstep_le (t : ℝ) : |deriv smoothstep t| ≤ (15 / 8 : ℝ) := by
  rw [deriv_smoothstep_formula]
  split_ifs with h0 h1
  · norm_num
  · norm_num
  · have ht0 : 0 ≤ t := (lt_of_not_ge h0).le
    have ht1 : t ≤ 1 := (lt_of_not_ge h1).le
    have hx : 0 ≤ t * (1 - t) := mul_nonneg ht0 (sub_nonneg.mpr ht1)
    have hxle : t * (1 - t) ≤ (1 / 4 : ℝ) := by
      nlinarith [sq_nonneg (t - 1 / 2)]
    have hs := (sq_le_sq₀ hx (by norm_num : (0 : ℝ) ≤ 1 / 4)).mpr hxle
    rw [abs_of_nonneg (by positivity : 0 ≤ 30 * t ^ 2 * (t - 1) ^ 2)]
    nlinarith


end HeavyTailedNoise
end

-- From HeavyTailedNoise.Lower.Fradin.SmoothMask
section
/-!
The actual suffix mask of Fradin et al., arXiv:2512.18713v2, B.3.
We use the authorized C² quintic selector. Its Lipschitz constant is 15/2,
so the suffix mask has constant 225/4, rather than the source's 36.
No differentiability of the Euclidean norm at zero is required.
-/

namespace HeavyTailedNoise.Fradin

open HeavyTailedNoise
open scoped Topology NNReal

noncomputable section

/-- The selector is zero up to 1/4 and one from 1/2 onward. -/
def selector (t : ℝ) : ℝ := smoothstep (4 * t - 1)

theorem selector_nonneg (t : ℝ) : 0 ≤ selector t := smoothstep_nonneg _

theorem selector_le_one (t : ℝ) : selector t ≤ 1 := smoothstep_le_one _

theorem selector_zero {t : ℝ} (ht : t ≤ 1 / 4) : selector t = 0 := by
  apply smoothstep_zero_of_nonpos
  linarith

theorem selector_one {t : ℝ} (ht : 1 / 2 ≤ t) : selector t = 1 := by
  apply smoothstep_one_of_one_le
  linarith

theorem selector_contDiff : ContDiff ℝ 2 selector := by
  exact contDiff_smoothstep_two.comp (by fun_prop)

theorem selector_monotone : Monotone selector := by
  have hs : Monotone smoothstep := monotone_of_deriv_nonneg differentiable_smoothstep
    (fun t => by
      rw [deriv_smoothstep_formula]
      split_ifs <;> positivity)
  intro s t hst
  exact hs (by linarith : 4 * s - 1 ≤ 4 * t - 1)

theorem smoothstep_lipschitz : LipschitzWith (15 / 8 : ℝ≥0) smoothstep := by
  apply lipschitzWith_of_nnnorm_deriv_le differentiable_smoothstep
  intro t
  apply NNReal.coe_le_coe.mp
  simpa only [coe_nnnorm, Real.norm_eq_abs, NNReal.coe_div, NNReal.coe_ofNat] using
    abs_deriv_smoothstep_le t

theorem selector_sub_bound (s t : ℝ) :
    |selector s - selector t| ≤ (15 / 2 : ℝ) * |s - t| := by
  have h := smoothstep_lipschitz.dist_le_mul (4 * s - 1) (4 * t - 1)
  simp only [dist_eq_norm, Real.norm_eq_abs] at h
  have hid : (4 * s - 1) - (4 * t - 1) = 4 * (s - t) := by ring
  rw [hid, abs_mul] at h
  norm_num at h
  change |smoothstep (4 * s - 1) - smoothstep (4 * t - 1)| ≤ _
  nlinarith

theorem selector_lipschitz : LipschitzWith (15 / 2 : ℝ≥0) selector := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro s t
  simpa only [dist_eq_norm, Real.norm_eq_abs, NNReal.coe_div, NNReal.coe_ofNat] using
    selector_sub_bound s t

/-- The original suffix, padded with zero coordinates to keep one space. -/
def suffixSelector {T : ℕ} (i : Fin T) (x : Point T) : Point T :=
  WithLp.toLp 2 (fun k => if i ≤ k then selector |x k| else 0)

/-- B.3's actual smoothed suffix indicator. -/
def mask {T : ℕ} (i : Fin T) (x : Point T) : ℝ :=
  selector (1 - ‖suffixSelector i x‖)

theorem mask_nonneg {T : ℕ} (i : Fin T) (x : Point T) : 0 ≤ mask i x :=
  selector_nonneg _

theorem mask_le_one {T : ℕ} (i : Fin T) (x : Point T) : mask i x ≤ 1 :=
  selector_le_one _

theorem suffixSelector_zero_of_small {T : ℕ} (i : Fin T) (x : Point T)
    (hx : ∀ k, i ≤ k → |x k| ≤ 1 / 4) : suffixSelector i x = 0 := by
  ext k
  change (if i ≤ k then selector |x k| else 0) = 0
  by_cases hk : i ≤ k
  · simp [hk, selector_zero (hx k hk)]
  · simp [hk]

theorem mask_one_of_suffix_small {T : ℕ} (i : Fin T) (x : Point T)
    (hx : ∀ k, i ≤ k → |x k| ≤ 1 / 4) : mask i x = 1 := by
  rw [mask, suffixSelector_zero_of_small i x hx, norm_zero]
  apply selector_one
  norm_num

theorem mask_zero_of_suffix_large {T : ℕ} (i k : Fin T) (x : Point T)
    (hik : i ≤ k) (hx : 1 / 2 ≤ |x k|) : mask i x = 0 := by
  have hcoord := PiLp.norm_apply_le (suffixSelector i x) k
  have heq : (suffixSelector i x) k = 1 := by
    simp [suffixSelector, hik, selector_one hx]
  rw [heq, norm_one] at hcoord
  apply selector_zero
  linarith

theorem suffix_small_of_mask_ne_zero {T : ℕ} (i : Fin T) (x : Point T)
    (hi : mask i x ≠ 0) (k : Fin T) (hik : i ≤ k) : |x k| < 1 / 2 := by
  by_contra h
  exact hi (mask_zero_of_suffix_large i k x hik (le_of_not_gt h))

theorem suffixSelector_sub_bound {T : ℕ} (i : Fin T) (x y : Point T) :
    ‖suffixSelector i x - suffixSelector i y‖ ≤ (15 / 2 : ℝ) * ‖x - y‖ := by
  have hcoord (k : Fin T) :
      |(suffixSelector i x - suffixSelector i y) k| ≤ (15 / 2 : ℝ) * |(x - y) k| := by
    change |(if i ≤ k then selector |x k| else 0) -
      (if i ≤ k then selector |y k| else 0)| ≤ (15 / 2 : ℝ) * |x k - y k|
    by_cases hk : i ≤ k
    · simp only [if_pos hk]
      exact (selector_sub_bound _ _).trans
        (mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub _ _) (by norm_num))
    · simp [hk]
  have hsq : ‖suffixSelector i x - suffixSelector i y‖ ^ 2 ≤
      ((15 / 2 : ℝ) * ‖x - y‖) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq,
      Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    have h := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr (hcoord k)
    simpa only [sq_abs, mul_pow] using h
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

theorem mask_sub_bound {T : ℕ} (i : Fin T) (x y : Point T) :
    |mask i x - mask i y| ≤ (225 / 4 : ℝ) * ‖x - y‖ := by
  have h := selector_sub_bound (1 - ‖suffixSelector i x‖) (1 - ‖suffixSelector i y‖)
  have hid : (1 - ‖suffixSelector i x‖) - (1 - ‖suffixSelector i y‖) =
      -(‖suffixSelector i x‖ - ‖suffixSelector i y‖) := by ring
  rw [hid, abs_neg] at h
  exact h.trans (by
    calc
      (15 / 2 : ℝ) * |‖suffixSelector i x‖ - ‖suffixSelector i y‖| ≤
          (15 / 2 : ℝ) * ‖suffixSelector i x - suffixSelector i y‖ :=
        mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) (by norm_num)
      _ ≤ (15 / 2 : ℝ) * ((15 / 2 : ℝ) * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left (suffixSelector_sub_bound i x y) (by norm_num)
      _ = (225 / 4 : ℝ) * ‖x - y‖ := by ring)

theorem mask_lipschitz {T : ℕ} (i : Fin T) :
    LipschitzWith (225 / 4 : ℝ≥0) (mask i) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simpa only [dist_eq_norm, Real.norm_eq_abs, NNReal.coe_div, NNReal.coe_ofNat] using
    mask_sub_bound i x y

theorem continuous_mask {T : ℕ} (i : Fin T) : Continuous (mask i) :=
  (mask_lipschitz i).continuous

end
end HeavyTailedNoise.Fradin
end

-- From HeavyTailedNoise.Lower.Fradin.BernoulliNoise
section
/-! Exact two-atom probability and moment calculations for the Fradin oracle. -/

namespace HeavyTailedNoise.Fradin

open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section

/-- `true` has probability θ; `false` has probability 1-θ. -/
abbrev bernoulliLaw (θ : unitInterval) : Measure Bool :=
  bernoulliMeasure true false θ

/-- The centered multiplicative noise ξ/θ-1. -/
def noiseFactor (θ : unitInterval) (ξ : Bool) : ℝ :=
  (if ξ then 1 else 0) / (θ : ℝ) - 1

theorem integrable_bernoulliLaw (θ : unitInterval) {E : Type*}
    [NormedAddCommGroup E] (f : Bool → E) : Integrable f (bernoulliLaw θ) :=
  ProbabilityTheory.integrable_bernoulliMeasure true false θ f

theorem integral_bernoulliLaw (θ : unitInterval) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (f : Bool → E) :
    (∫ ξ, f ξ ∂bernoulliLaw θ) = (θ : ℝ) • f true + (1 - θ : ℝ) • f false :=
  ProbabilityTheory.integral_bernoulliMeasure true false θ f

theorem lintegral_bernoulliLaw (θ : unitInterval) (f : Bool → ℝ≥0∞) :
    (∫⁻ ξ, f ξ ∂bernoulliLaw θ) =
      ENNReal.ofReal (θ : ℝ) * f true + ENNReal.ofReal (1 - θ : ℝ) * f false := by
  unfold bernoulliLaw
  rw [bernoulliMeasure_def, lintegral_add_measure]
  simp only [← Measure.coe_nnreal_smul, lintegral_smul_measure, lintegral_dirac,
    smul_eq_mul]
  rw [ENNReal.coe_nnreal_eq, ENNReal.coe_nnreal_eq]
  rfl

theorem integral_noiseFactor (θ : unitInterval) (hθ : 0 < (θ : ℝ)) :
    (∫ ξ, noiseFactor θ ξ ∂bernoulliLaw θ) = 0 := by
  rw [integral_bernoulliLaw]
  simp only [noiseFactor, Bool.false_eq_true, ↓reduceIte, zero_div, zero_sub,
    smul_eq_mul]
  field_simp [ne_of_gt hθ]
  ring

theorem noiseFactor_true_nonneg (θ : unitInterval) (hθ : 0 < (θ : ℝ)) :
    0 ≤ noiseFactor θ true := by
  dsimp [noiseFactor]
  exact sub_nonneg.mpr ((le_div_iff₀ hθ).mpr (by simpa using θ.property.2))

theorem noiseFactor_true_eq (θ : unitInterval) (hθ : 0 < (θ : ℝ)) :
    noiseFactor θ true = (1 - (θ : ℝ)) / θ := by
  dsimp [noiseFactor]
  field_simp [ne_of_gt hθ]

/-- All real moments are finite because the law has exactly two atoms. -/
theorem integrable_abs_noiseFactor_rpow (θ : unitInterval) (p : ℝ) :
    Integrable (fun ξ => |noiseFactor θ ξ| ^ p) (bernoulliLaw θ) :=
  integrable_bernoulliLaw θ _

/-- The scalar calculation works at p=1 as well as the source's p>1. -/
theorem integral_abs_noiseFactor_rpow_le (θ : unitInterval)
    (hθ : 0 < (θ : ℝ)) {p : ℝ} (hp : 1 ≤ p) :
    (∫ ξ, |noiseFactor θ ξ| ^ p ∂bernoulliLaw θ) ≤
      2 * (1 - (θ : ℝ)) / (θ : ℝ) ^ (p - 1) := by
  have hθle : (θ : ℝ) ≤ 1 := θ.property.2
  have hθ0 : 0 ≤ (θ : ℝ) := hθ.le
  have htail : 0 ≤ 1 - (θ : ℝ) := sub_nonneg.mpr hθle
  have hpow : 0 < (θ : ℝ) ^ (p - 1) := Real.rpow_pos_of_pos hθ _
  have hpowle : (θ : ℝ) ^ (p - 1) ≤ 1 :=
    Real.rpow_le_one hθ0 hθle (sub_nonneg.mpr hp)
  have htailpow : (1 - (θ : ℝ)) ^ p ≤ 1 - (θ : ℝ) :=
    Real.rpow_le_self_of_le_one htail (by linarith) hp
  have hident : (θ : ℝ) * ((1 - (θ : ℝ)) / θ) ^ p =
      (1 - (θ : ℝ)) ^ p / (θ : ℝ) ^ (p - 1) := by
    rw [Real.div_rpow htail hθ0, Real.rpow_sub hθ, Real.rpow_one]
    field_simp [ne_of_gt hθ, ne_of_gt (Real.rpow_pos_of_pos hθ p)]
  rw [integral_bernoulliLaw]
  simp only [smul_eq_mul, noiseFactor_true_eq θ hθ,
    abs_of_nonneg (div_nonneg htail hθ0)]
  have hfalse : |noiseFactor θ false| ^ p = 1 := by simp [noiseFactor]
  rw [hfalse, mul_one, hident]
  have hfirst := (div_le_div_of_nonneg_right htailpow hpow.le)
  have hsecond : 1 - (θ : ℝ) ≤ (1 - (θ : ℝ)) / (θ : ℝ) ^ (p - 1) :=
    (le_div_iff₀ hpow).mpr (by nlinarith)
  calc
    _ ≤ (1 - (θ : ℝ)) / (θ : ℝ) ^ (p - 1) +
        (1 - (θ : ℝ)) / (θ : ℝ) ^ (p - 1) := add_le_add hfirst hsecond
    _ = 2 * (1 - (θ : ℝ)) / (θ : ℝ) ^ (p - 1) := by ring

end
end HeavyTailedNoise.Fradin
end

-- From HeavyTailedNoise.Lower.Fradin.BernoulliOracle
section
/-!
The genuine smoothed Bernoulli gradient estimator of Fradin v2, B.3/C.2.
The population gradient is the unique gradient from CarmonChainProperties.
The support argument uses the 1/2 frontier: the source's 1/4 index in C.2
does not locate the nonzero noise coordinate for a smoothed selector.
-/

namespace HeavyTailedNoise.Fradin

open HeavyTailedNoise MeasureTheory
open scoped ENNReal
noncomputable section

/-- The actual vector whose single possible coordinate is randomized. -/
def maskedGradient {T : ℕ} (x : Point T) : Point T :=
  WithLp.toLp 2 (fun i => carmonChainGradient x i * mask i x)

theorem maskedGradient_apply {T : ℕ} (x : Point T) (i : Fin T) :
    maskedGradient x i = carmonChainGradient x i * mask i x := rfl

theorem maskedGradient_eq_zero_after_nonzero {T : ℕ} (x : Point T) (i j : Fin T)
    (hi : maskedGradient x i ≠ 0) (hij : i < j) : maskedGradient x j = 0 := by
  have hmask : mask i x ≠ 0 := (mul_ne_zero_iff.mp hi).2
  have htail : ∀ k : Fin T, i.val ≤ k.val → |x k| ≤ 1 / 2 := by
    intro k hk
    exact (suffix_small_of_mask_ne_zero i x hmask k hk).le
  have hgrad := carmonChainGradient_tail_eq_zero x htail j
    (show i.val + 1 ≤ j.val by exact hij)
  simp [hgrad, maskedGradient_apply]

theorem maskedGradient_at_most_one {T : ℕ} (x : Point T) (i j : Fin T)
    (hi : maskedGradient x i ≠ 0) (hj : maskedGradient x j ≠ 0) : i = j := by
  rcases lt_trichotomy i j with hij | hij | hij
  · exact False.elim (hj (maskedGradient_eq_zero_after_nonzero x i j hi hij))
  · exact hij
  · exact False.elim (hi (maskedGradient_eq_zero_after_nonzero x j i hj hij))

theorem abs_maskedGradient_apply_le_23 {T : ℕ} (x : Point T) (i : Fin T) :
    |maskedGradient x i| ≤ 23 := by
  rw [maskedGradient_apply, abs_mul, abs_of_nonneg (mask_nonneg i x)]
  exact (mul_le_mul_of_nonneg_right (abs_carmonChainGradient_apply_le_23 x i)
    (mask_nonneg i x)).trans (by nlinarith [mask_le_one i x])

theorem norm_maskedGradient_le_23 {T : ℕ} (x : Point T) :
    ‖maskedGradient x‖ ≤ 23 := by
  classical
  by_cases h : ∃ i, maskedGradient x i ≠ 0
  · obtain ⟨i, hi⟩ := h
    have heq : maskedGradient x = PiLp.single 2 i (maskedGradient x i) := by
      ext j
      by_cases hji : j = i
      · subst j
        simp
      · have hj : maskedGradient x j = 0 := by
          by_contra hj
          exact hji (maskedGradient_at_most_one x j i hj hi)
        simp [PiLp.single_apply, hji, hj]
    rw [heq, PiLp.norm_single, Real.norm_eq_abs]
    exact abs_maskedGradient_apply_le_23 x i
  · have heq : maskedGradient x = 0 := by
      ext i
      exact not_ne_iff.mp (fun hi => h ⟨i, hi⟩)
    simp [heq]

theorem maskedGradient_single {T : ℕ} (hT : 0 < T) (x : Point T) :
    ∃ i : Fin T, maskedGradient x = PiLp.single 2 i (maskedGradient x i) := by
  classical
  by_cases h : ∃ i, maskedGradient x i ≠ 0
  · obtain ⟨i, hi⟩ := h
    refine ⟨i, ?_⟩
    ext j
    by_cases hji : j = i
    · subst j
      simp
    · have hj : maskedGradient x j = 0 := by
        by_contra hj
        exact hji (maskedGradient_at_most_one x j i hj hi)
      simp [PiLp.single_apply, hji, hj]
  · refine ⟨⟨0, hT⟩, ?_⟩
    have hz (i : Fin T) : maskedGradient x i = 0 :=
      not_ne_iff.mp (fun hi => h ⟨i, hi⟩)
    ext j
    simp [PiLp.single_apply, hz]

theorem maskedGradient_apply_sub_bound {T : ℕ} (x y : Point T) (i : Fin T) :
    |maskedGradient x i - maskedGradient y i| ≤ (5783 / 4 : ℝ) * ‖x - y‖ := by
  have hcoord : |carmonChainGradient x i - carmonChainGradient y i| ≤
      ‖carmonChainGradient x - carmonChainGradient y‖ := by
    simpa only [Real.norm_eq_abs, PiLp.sub_apply] using
      PiLp.norm_apply_le (carmonChainGradient x - carmonChainGradient y) i
  have hgrad := hcoord.trans (norm_carmonChainGradient_sub_le_152 x y)
  have heq : maskedGradient x i - maskedGradient y i =
      carmonChainGradient x i * (mask i x - mask i y) +
        (carmonChainGradient x i - carmonChainGradient y i) * mask i y := by
    simp only [maskedGradient_apply]
    ring
  rw [heq]
  calc
    _ ≤ |carmonChainGradient x i * (mask i x - mask i y)| +
        |(carmonChainGradient x i - carmonChainGradient y i) * mask i y| := abs_add_le _ _
    _ = |carmonChainGradient x i| * |mask i x - mask i y| +
        |carmonChainGradient x i - carmonChainGradient y i| * mask i y := by
      rw [abs_mul, abs_mul, abs_of_nonneg (mask_nonneg i y)]
    _ ≤ 23 * ((225 / 4 : ℝ) * ‖x - y‖) + (152 * ‖x - y‖) * 1 := by
      exact add_le_add
        (mul_le_mul (abs_carmonChainGradient_apply_le_23 x i) (mask_sub_bound i x y)
          (abs_nonneg _) (by norm_num))
        (mul_le_mul hgrad (mask_le_one i y) (mask_nonneg i y) (by positivity))
    _ = (5783 / 4 : ℝ) * ‖x - y‖ := by ring

theorem maskedGradient_sub_bound {T : ℕ} (hT : 0 < T) (x y : Point T) :
    ‖maskedGradient x - maskedGradient y‖ ≤ (5783 / 2 : ℝ) * ‖x - y‖ := by
  classical
  obtain ⟨i, hi⟩ := maskedGradient_single hT x
  obtain ⟨j, hj⟩ := maskedGradient_single hT y
  by_cases hij : i = j
  · subst j
    have heq : maskedGradient x - maskedGradient y =
        PiLp.single 2 i (maskedGradient x i - maskedGradient y i) := by
      conv_lhs => rw [hi, hj]
      rw [PiLp.single_sub]
    rw [heq, PiLp.norm_single, Real.norm_eq_abs]
    exact (maskedGradient_apply_sub_bound x y i).trans (by nlinarith [norm_nonneg (x-y)])
  · have hxi : maskedGradient x j = 0 := by rw [hi]; simp [PiLp.single_apply, Ne.symm hij]
    have hyj : maskedGradient y i = 0 := by rw [hj]; simp [PiLp.single_apply, hij]
    have heq : maskedGradient x - maskedGradient y =
        PiLp.single 2 i (maskedGradient x i - maskedGradient y i) +
          PiLp.single 2 j (maskedGradient x j - maskedGradient y j) := by
      conv_lhs => rw [hi, hj]
      rw [hyj, hxi, sub_zero, zero_sub, PiLp.single_neg]
      rfl
    rw [heq]
    exact (norm_add_le _ _).trans (by
      rw [PiLp.norm_single, PiLp.norm_single, Real.norm_eq_abs,
        Real.norm_eq_abs]
      linarith [maskedGradient_apply_sub_bound x y i, maskedGradient_apply_sub_bound x y j])

theorem continuous_maskedGradient {T : ℕ} : Continuous (maskedGradient (T := T)) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin T => ℝ)).comp
  apply continuous_pi
  intro i
  exact (((PiLp.continuous_apply 2 (fun _ : Fin T => ℝ) i).comp
    (lipschitzWith_carmonChainGradient T).continuous).mul (continuous_mask i))

/-- This is a gradient estimator; no sample potential is imposed. -/
def bernoulliResponse {T : ℕ} (θ : unitInterval) (x : Point T) (ξ : Bool) : Point T :=
  carmonChainGradient x + noiseFactor θ ξ • maskedGradient x

theorem bernoulliResponse_apply {T : ℕ} (θ : unitInterval) (x : Point T) (ξ : Bool)
    (i : Fin T) : bernoulliResponse θ x ξ i =
      carmonChainGradient x i * (1 + mask i x * noiseFactor θ ξ) := by
  simp only [bernoulliResponse, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    maskedGradient_apply]
  ring

theorem integrable_bernoulliResponse {T : ℕ} (θ : unitInterval) (x : Point T) :
    Integrable (bernoulliResponse θ x) (bernoulliLaw θ) :=
  integrable_bernoulliLaw θ _

theorem integral_bernoulliResponse {T : ℕ} (θ : unitInterval) (hθ : 0 < (θ : ℝ))
    (x : Point T) : (∫ ξ, bernoulliResponse θ x ξ ∂bernoulliLaw θ) =
      carmonChainGradient x := by
  change (∫ ξ, carmonChainGradient x + noiseFactor θ ξ • maskedGradient x
    ∂bernoulliLaw θ) = carmonChainGradient x
  rw [integral_add (integrable_const _) (integrable_bernoulliLaw θ _),
    integral_const, integral_smul_const, integral_noiseFactor θ hθ, zero_smul, add_zero]
  simp

theorem measurable_bernoulliResponse {T : ℕ} (θ : unitInterval) :
    Measurable (fun z : Point T × Bool => bernoulliResponse θ z.1 z.2) := by
  apply Measurable.add
  · exact (lipschitzWith_carmonChainGradient T).continuous.measurable.comp measurable_fst
  · exact ((measurable_of_countable (noiseFactor θ)).comp measurable_snd).smul
      (continuous_maskedGradient.measurable.comp measurable_fst)

def bernoulliOracle (T : ℕ) (θ : unitInterval) : GradientOracle T Bool where
  law := bernoulliLaw θ
  law_probability := inferInstance
  response := bernoulliResponse θ
  measurable_response := measurable_bernoulliResponse θ

theorem bernoulliResponse_false_frontier_zero {T n : ℕ} (θ : unitInterval)
    (x : Point T) (hx : ∀ i : Fin T, n ≤ i.val → |x i| ≤ 1 / 4)
    (i : Fin T) (hi : n ≤ i.val) : bernoulliResponse θ x false i = 0 := by
  rw [bernoulliResponse_apply, mask_one_of_suffix_small i x
    (fun k hk => hx k (hi.trans hk))]
  simp [noiseFactor]

/-- Every seed can reveal at most the next coordinate of a robust zero-chain. -/
theorem bernoulliResponse_tail_zero {T n : ℕ} (θ : unitInterval)
    (x : Point T) (hx : ∀ i : Fin T, n ≤ i.val → |x i| ≤ 1 / 2)
    (i : Fin T) (hi : n + 1 ≤ i.val) (ξ : Bool) : bernoulliResponse θ x ξ i = 0 := by
  rw [bernoulliResponse_apply, carmonChainGradient_tail_eq_zero x hx i hi, zero_mul]

theorem bernoulliResponse_sub_gradient {T : ℕ} (θ : unitInterval) (x : Point T)
    (ξ : Bool) : bernoulliResponse θ x ξ - carmonChainGradient x =
      noiseFactor θ ξ • maskedGradient x := by
  simp [bernoulliResponse]

theorem integrable_centered_rpow {T : ℕ} (θ : unitInterval) (x : Point T) (p : ℝ) :
    Integrable (fun ξ => ‖bernoulliResponse θ x ξ - carmonChainGradient x‖ ^ p)
      (bernoulliLaw θ) := integrable_bernoulliLaw θ _

theorem integral_centered_rpow_le {T : ℕ} (θ : unitInterval) (hθ : 0 < (θ : ℝ))
    (x : Point T) {p : ℝ} (hp : 1 ≤ p) :
    (∫ ξ, ‖bernoulliResponse θ x ξ - carmonChainGradient x‖ ^ p ∂bernoulliLaw θ) ≤
      2 * (23 : ℝ) ^ p * (1 - (θ : ℝ)) / (θ : ℝ) ^ (p - 1) := by
  have hfun : (fun ξ => ‖bernoulliResponse θ x ξ - carmonChainGradient x‖ ^ p) =
      (fun ξ => ‖maskedGradient x‖ ^ p * |noiseFactor θ ξ| ^ p) := by
    funext ξ
    rw [bernoulliResponse_sub_gradient, norm_smul, Real.norm_eq_abs,
      Real.mul_rpow (abs_nonneg _) (norm_nonneg _), mul_comm]
  rw [hfun, integral_const_mul]
  have hA : ‖maskedGradient x‖ ^ p ≤ (23 : ℝ) ^ p :=
    Real.rpow_le_rpow (norm_nonneg _) (norm_maskedGradient_le_23 x) (by linarith)
  calc
    _ ≤ (23 : ℝ) ^ p * (2 * (1 - (θ : ℝ)) / (θ : ℝ) ^ (p - 1)) :=
      mul_le_mul hA (integral_abs_noiseFactor_rpow_le θ hθ hp)
        (integral_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) _))
        (Real.rpow_nonneg (by norm_num) _)
    _ = _ := by ring

theorem centered_moment_le {T : ℕ} (θ : unitInterval) (hθ : 0 < (θ : ℝ))
    (x : Point T) {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ ξ, ENNReal.ofReal (‖bernoulliResponse θ x ξ - carmonChainGradient x‖ ^ p)
      ∂bernoulliLaw θ) ≤
      ENNReal.ofReal (2 * (23 : ℝ) ^ p * (1 - (θ : ℝ)) / (θ : ℝ) ^ (p - 1)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_centered_rpow θ x p)
    (Filter.Eventually.of_forall (fun _ => Real.rpow_nonneg (norm_nonneg _) _))]
  exact ENNReal.ofReal_le_ofReal (integral_centered_rpow_le θ hθ x hp)

theorem bernoulliResponse_false_sub_bound {T : ℕ} (hT : 0 < T)
    (θ : unitInterval) (x y : Point T) :
    ‖bernoulliResponse θ x false - bernoulliResponse θ y false‖ ≤
      (6087 / 2 : ℝ) * ‖x - y‖ := by
  have heq : bernoulliResponse θ x false - bernoulliResponse θ y false =
      (carmonChainGradient x - carmonChainGradient y) -
        (maskedGradient x - maskedGradient y) := by
    simp only [bernoulliResponse, noiseFactor, Bool.false_eq_true, ↓reduceIte,
      zero_div, zero_sub, neg_smul, one_smul]
    abel
  rw [heq]
  exact (norm_sub_le _ _).trans (by
    linarith [norm_carmonChainGradient_sub_le_152 x y, maskedGradient_sub_bound hT x y])

theorem bernoulliResponse_true_sub_bound {T : ℕ} (hT : 0 < T)
    (θ : unitInterval) (hθ : 0 < (θ : ℝ)) (x y : Point T) :
    ‖bernoulliResponse θ x true - bernoulliResponse θ y true‖ ≤
      ((6087 / 2 : ℝ) / θ) * ‖x - y‖ := by
  have heq : bernoulliResponse θ x true - bernoulliResponse θ y true =
      (carmonChainGradient x - carmonChainGradient y) +
        noiseFactor θ true • (maskedGradient x - maskedGradient y) := by
    simp only [bernoulliResponse, smul_sub]
    abel
  have hnoise := noiseFactor_true_nonneg θ hθ
  have hnoisele : noiseFactor θ true ≤ 1 / (θ : ℝ) := by
    rw [noiseFactor_true_eq θ hθ]
    exact div_le_div_of_nonneg_right (by linarith [θ.property.1]) hθ.le
  have h152 : (152 : ℝ) ≤ 152 / (θ : ℝ) :=
    (le_div_iff₀ hθ).mpr (by nlinarith [θ.property.2])
  rw [heq]
  calc
    _ ≤ ‖carmonChainGradient x - carmonChainGradient y‖ +
        ‖noiseFactor θ true • (maskedGradient x - maskedGradient y)‖ := norm_add_le _ _
    _ = ‖carmonChainGradient x - carmonChainGradient y‖ +
        noiseFactor θ true * ‖maskedGradient x - maskedGradient y‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hnoise]
    _ ≤ 152 * ‖x - y‖ + (1 / (θ : ℝ)) * ((5783 / 2 : ℝ) * ‖x - y‖) :=
      add_le_add (norm_carmonChainGradient_sub_le_152 x y)
        (mul_le_mul hnoisele (maskedGradient_sub_bound hT x y) (norm_nonneg _)
          (by positivity))
    _ ≤ (152 / (θ : ℝ)) * ‖x - y‖ +
        (1 / (θ : ℝ)) * ((5783 / 2 : ℝ) * ‖x - y‖) := by
      exact add_le_add (mul_le_mul_of_nonneg_right h152 (norm_nonneg (x-y))) le_rfl
    _ = ((6087 / 2 : ℝ) / θ) * ‖x - y‖ := by ring

theorem integrable_increment_rpow {T : ℕ} (θ : unitInterval) (x y : Point T) (q : ℝ) :
    Integrable (fun ξ => ‖bernoulliResponse θ x ξ - bernoulliResponse θ y ξ‖ ^ q)
      (bernoulliLaw θ) := integrable_bernoulliLaw θ _

/-- Uniform conservative constant, including q=1. The atom calculation works for all q≥1. -/
theorem integral_increment_rpow_le {T : ℕ} (hT : 0 < T)
    (θ : unitInterval) (hθ : 0 < (θ : ℝ)) (x y : Point T) {q : ℝ} (hq : 1 ≤ q) :
    (∫ ξ, ‖bernoulliResponse θ x ξ - bernoulliResponse θ y ξ‖ ^ q ∂bernoulliLaw θ) ≤
      (6087 : ℝ) ^ q / (θ : ℝ) ^ (q - 1) * ‖x - y‖ ^ q := by
  have hq0 : 0 ≤ q := by linarith
  have ht0 : 0 ≤ 1 - (θ : ℝ) := sub_nonneg.mpr θ.property.2
  have htpow : 0 < (θ : ℝ) ^ (q - 1) := Real.rpow_pos_of_pos hθ _
  have htpowle : (θ : ℝ) ^ (q - 1) ≤ 1 :=
    Real.rpow_le_one hθ.le θ.property.2 (by linarith)
  have htrue := Real.rpow_le_rpow (norm_nonneg _)
    (bernoulliResponse_true_sub_bound hT θ hθ x y) hq0
  have hfalse := Real.rpow_le_rpow (norm_nonneg _)
    (bernoulliResponse_false_sub_bound hT θ x y) hq0
  have hident : (θ : ℝ) * (((6087 / 2 : ℝ) / θ) * ‖x - y‖) ^ q =
      ((6087 / 2 : ℝ) * ‖x - y‖) ^ q / (θ : ℝ) ^ (q - 1) := by
    rw [div_mul_eq_mul_div, Real.div_rpow (by positivity) hθ.le,
      Real.rpow_sub hθ, Real.rpow_one]
    field_simp [ne_of_gt hθ, ne_of_gt (Real.rpow_pos_of_pos hθ q)]
  have hsecond : (1 - (θ : ℝ)) * ((6087 / 2 : ℝ) * ‖x - y‖) ^ q ≤
      ((6087 / 2 : ℝ) * ‖x - y‖) ^ q / (θ : ℝ) ^ (q - 1) := by
    apply (le_div_iff₀ htpow).mpr
    have hfac : (1 - (θ : ℝ)) * (θ : ℝ) ^ (q - 1) ≤ 1 := by
      exact (mul_le_mul (by linarith [θ.property.1] : 1 - (θ : ℝ) ≤ 1)
        htpowle (Real.rpow_nonneg hθ.le _) (by norm_num)).trans (by norm_num)
    have hmul := mul_le_mul_of_nonneg_right hfac
      (Real.rpow_nonneg (by positivity : 0 ≤ (6087 / 2 : ℝ) * ‖x-y‖) q)
    nlinarith
  have h2q : (2 : ℝ) ≤ (2 : ℝ) ^ q := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hq
  have hconstant : 2 * (6087 / 2 : ℝ) ^ q ≤ (6087 : ℝ) ^ q := by
    calc
      _ ≤ (2 : ℝ) ^ q * (6087 / 2 : ℝ) ^ q :=
        mul_le_mul_of_nonneg_right h2q (Real.rpow_nonneg (by norm_num) _)
      _ = (6087 : ℝ) ^ q := by rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
  rw [integral_bernoulliLaw]
  simp only [smul_eq_mul]
  calc
    _ ≤ (θ : ℝ) * (((6087 / 2 : ℝ) / θ) * ‖x-y‖) ^ q +
        (1 - (θ : ℝ)) * ((6087 / 2 : ℝ) * ‖x-y‖) ^ q :=
      add_le_add (mul_le_mul_of_nonneg_left htrue hθ.le)
        (mul_le_mul_of_nonneg_left hfalse ht0)
    _ ≤ 2 * (((6087 / 2 : ℝ) * ‖x-y‖) ^ q / (θ : ℝ) ^ (q - 1)) := by
      rw [hident]
      linarith
    _ = (2 * (6087 / 2 : ℝ) ^ q) / (θ : ℝ) ^ (q - 1) * ‖x-y‖ ^ q := by
      rw [Real.mul_rpow (by norm_num) (norm_nonneg _)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hconstant htpow.le)
      (Real.rpow_nonneg (norm_nonneg _) _)

theorem same_seed_increment_le {T : ℕ} (hT : 0 < T)
    (θ : unitInterval) (hθ : 0 < (θ : ℝ)) (x y : Point T) {q : ℝ} (hq : 1 ≤ q) :
    (∫⁻ ξ, ENNReal.ofReal (‖bernoulliResponse θ x ξ - bernoulliResponse θ y ξ‖ ^ q)
      ∂bernoulliLaw θ) ≤
      ENNReal.ofReal ((6087 : ℝ) ^ q / (θ : ℝ) ^ (q - 1) * ‖x - y‖ ^ q) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_increment_rpow θ x y q)
    (Filter.Eventually.of_forall (fun _ => Real.rpow_nonneg (norm_nonneg _) _))]
  exact ENNReal.ofReal_le_ofReal (integral_increment_rpow_le hT θ hθ x y hq)

end
end HeavyTailedNoise.Fradin
end

-- From HeavyTailedNoise.Lower.Fradin.ScaledChain
section
/-!
Actual rescaling of the Carmon objective and the smoothed Bernoulli oracle.
The final numerical choices are owned by Parameters. This module exposes
only scalar numerical bounds; it assumes no oracle law or analytic property.
-/

namespace HeavyTailedNoise.Fradin

open HeavyTailedNoise MeasureTheory
open scoped ENNReal
noncomputable section

def scaledChainValue {T : ℕ} (α β : ℝ) (x : Point T) : ℝ :=
  α * carmonChainValue (β • x)

def scaledChainGradient {T : ℕ} (α β : ℝ) (x : Point T) : Point T :=
  (α * β) • carmonChainGradient (β • x)

def scaledChainResponse {T : ℕ} (α β : ℝ) (θ : unitInterval)
    (x : Point T) (ξ : Bool) : Point T :=
  (α * β) • bernoulliResponse θ (β • x) ξ

theorem hasGradientAt_scaledChainValue {T : ℕ} (α β : ℝ) (x : Point T) :
    HasGradientAt (scaledChainValue α β) (scaledChainGradient α β x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hm : HasFDerivAt (fun y : Point T => β • y)
      (β • ContinuousLinearMap.id ℝ (Point T)) x :=
    (hasFDerivAt_id x).const_smul β
  have h := ((hasGradientAt_carmonChainValue (β • x)).hasFDerivAt.comp x hm).const_smul α
  convert h using 1 <;> try with_unfolding_all rfl
  all_goals
    ext v
    first | rfl | simp [scaledChainGradient, ContinuousLinearMap.comp_apply,
      InnerProductSpace.toDual_apply_apply, real_inner_smul_left, real_inner_smul_right, mul_assoc]

theorem continuous_scaledChainGradient {T : ℕ} (α β : ℝ) :
    Continuous (scaledChainGradient (T := T) α β) := by
  exact ((lipschitzWith_carmonChainGradient T).continuous.comp
    (by fun_prop : Continuous (fun x : Point T => β • x))).const_smul (α * β)

theorem scaledChainValue_gap_le {T : ℕ} {α β : ℝ} (hα : 0 ≤ α) (x : Point T) :
    scaledChainValue α β (0 : Point T) - scaledChainValue α β x ≤ α * (12 * T) := by
  have h := mul_le_mul_of_nonneg_left (carmonChainValue_gap_le_12T (β • x)) hα
  simpa only [scaledChainValue, smul_zero, mul_sub] using h

theorem measurable_scaledChainResponse {T : ℕ} (α β : ℝ) (θ : unitInterval) :
    Measurable (fun z : Point T × Bool => scaledChainResponse α β θ z.1 z.2) := by
  have hm : Measurable (fun z : Point T × Bool => (β • z.1, z.2)) :=
    ((continuous_fst.const_smul β).measurable :
      Measurable (fun z : Point T × Bool => β • z.1)).prodMk measurable_snd
  exact ((measurable_bernoulliResponse θ).comp hm).const_smul (α * β)

theorem integral_scaledChainResponse {T : ℕ} (α β : ℝ) (θ : unitInterval)
    (hθ : 0 < (θ : ℝ)) (x : Point T) :
    (∫ ξ, scaledChainResponse α β θ x ξ ∂bernoulliLaw θ) = scaledChainGradient α β x := by
  change (∫ ξ, (α * β) • bernoulliResponse θ (β • x) ξ ∂bernoulliLaw θ) =
    (α * β) • carmonChainGradient (β • x)
  rw [integral_smul, integral_bernoulliResponse θ hθ]

theorem integral_scaledChain_centered_rpow_le {T : ℕ} {α β : ℝ}
    (ha : 0 ≤ α * β) (θ : unitInterval) (hθ : 0 < (θ : ℝ))
    (x : Point T) {p : ℝ} (hp : 1 ≤ p) :
    (∫ ξ, ‖scaledChainResponse α β θ x ξ - scaledChainGradient α β x‖ ^ p
      ∂bernoulliLaw θ) ≤
      (α * β) ^ p * (2 * (23 : ℝ) ^ p * (1 - (θ : ℝ)) / (θ : ℝ) ^ (p - 1)) := by
  have hfun : (fun ξ => ‖scaledChainResponse α β θ x ξ - scaledChainGradient α β x‖ ^ p) =
      (fun ξ => (α * β) ^ p * ‖bernoulliResponse θ (β • x) ξ -
        carmonChainGradient (β • x)‖ ^ p) := by
    funext ξ
    rw [scaledChainResponse, scaledChainGradient, ← smul_sub, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg ha, Real.mul_rpow ha (norm_nonneg _)]
  rw [hfun, integral_const_mul]
  exact mul_le_mul_of_nonneg_left (integral_centered_rpow_le θ hθ (β • x) hp)
    (Real.rpow_nonneg ha _)

theorem integral_scaledChain_increment_rpow_le {T : ℕ} (hT : 0 < T) {α β : ℝ}
    (ha : 0 ≤ α * β) (hβ : 0 ≤ β) (θ : unitInterval) (hθ : 0 < (θ : ℝ))
    (x y : Point T) {q : ℝ} (hq : 1 ≤ q) :
    (∫ ξ, ‖scaledChainResponse α β θ x ξ - scaledChainResponse α β θ y ξ‖ ^ q
      ∂bernoulliLaw θ) ≤
      ((α * β) ^ q * (6087 : ℝ) ^ q * β ^ q / (θ : ℝ) ^ (q - 1)) * ‖x - y‖ ^ q := by
  have hfun : (fun ξ => ‖scaledChainResponse α β θ x ξ - scaledChainResponse α β θ y ξ‖ ^ q) =
      (fun ξ => (α * β) ^ q * ‖bernoulliResponse θ (β • x) ξ -
        bernoulliResponse θ (β • y) ξ‖ ^ q) := by
    funext ξ
    rw [scaledChainResponse, scaledChainResponse, ← smul_sub, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg ha, Real.mul_rpow ha (norm_nonneg _)]
  have hdist : ‖β • x - β • y‖ ^ q = β ^ q * ‖x - y‖ ^ q := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hβ,
      Real.mul_rpow hβ (norm_nonneg _)]
  rw [hfun, integral_const_mul]
  have h := mul_le_mul_of_nonneg_left
    (integral_increment_rpow_le hT θ hθ (β • x) (β • y) hq)
      (Real.rpow_nonneg ha q)
  rw [hdist] at h
  convert h using 1 <;> first | with_unfolding_all rfl | ring

/-- An actual legal instance from positivity and three scalar numerical checks. -/
def scaledChainAdmissible (T : ℕ) (hT : 0 < T) (p q Δ σ L α β : ℝ)
    (hp : 1 < p ∧ p ≤ 2) (hq : 1 ≤ q) (hΔ : 0 < Δ) (hσ : 0 ≤ σ) (hL : 0 < L)
    (hα : 0 < α) (hβ : 0 < β) (θ : unitInterval) (hθ : 0 < (θ : ℝ))
    (hgap : α * (12 * T) ≤ Δ)
    (hmoment : (α * β) ^ p *
      (2 * (23 : ℝ) ^ p * (1 - (θ : ℝ)) / (θ : ℝ) ^ (p - 1)) ≤ σ ^ p)
    (hincrement : (α * β) ^ q * (6087 : ℝ) ^ q * β ^ q /
      (θ : ℝ) ^ (q - 1) ≤ L ^ q) : Admissible T Bool p q Δ σ L where
  objective := {
    dimension_pos := hT
    value := scaledChainValue α β
    grad := scaledChainGradient α β
    hasGradientAt := hasGradientAt_scaledChainValue α β
    continuous_grad := continuous_scaledChainGradient α β
    gap := fun x => (scaledChainValue_gap_le hα.le x).trans hgap }
  oracle := {
    law := bernoulliLaw θ
    law_probability := inferInstance
    response := scaledChainResponse α β θ
    measurable_response := measurable_scaledChainResponse α β θ }
  p_range := hp
  q_range := hq
  delta_pos := hΔ
  sigma_nonneg := hσ
  Lbar_pos := hL
  integrable_response := fun _ => integrable_bernoulliLaw θ _
  unbiased := integral_scaledChainResponse α β θ hθ
  centered_moment := by
    intro x
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_bernoulliLaw θ _)
      (Filter.Eventually.of_forall (fun _ => Real.rpow_nonneg (norm_nonneg _) p))]
    exact ENNReal.ofReal_le_ofReal
      ((integral_scaledChain_centered_rpow_le (mul_pos hα hβ).le θ hθ x hp.1.le).trans hmoment)
  same_seed_increment := by
    intro x y
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_bernoulliLaw θ _)
      (Filter.Eventually.of_forall (fun _ => Real.rpow_nonneg (norm_nonneg _) q))]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ ((α * β) ^ q * (6087 : ℝ) ^ q * β ^ q /
          (θ : ℝ) ^ (q - 1)) * ‖x - y‖ ^ q :=
        integral_scaledChain_increment_rpow_le hT (mul_pos hα hβ).le hβ.le θ hθ x y hq
      _ ≤ L ^ q * ‖x - y‖ ^ q := mul_le_mul_of_nonneg_right hincrement
        (Real.rpow_nonneg (norm_nonneg _) _)
      _ = (L * ‖x - y‖) ^ q := (Real.mul_rpow hL.le (norm_nonneg (x-y))).symm

theorem scaledChainResponse_false_tail_zero {T n : ℕ} (α β : ℝ) (θ : unitInterval)
    (x : Point T) (hx : ∀ i : Fin T, n ≤ i.val → x i = 0)
    (i : Fin T) (hi : n ≤ i.val) : scaledChainResponse α β θ x false i = 0 := by
  have hraw : ∀ j : Fin T, n ≤ j.val → |(β • x) j| ≤ 1 / 4 := by
    intro j hj
    simp [PiLp.smul_apply, hx j hj]
  rw [scaledChainResponse, PiLp.smul_apply,
    bernoulliResponse_false_frontier_zero θ (β • x) hraw i hi, smul_zero]

theorem scaledChainResponse_tail_zero {T n : ℕ} (α β : ℝ) (θ : unitInterval)
    (x : Point T) (hx : ∀ i : Fin T, n ≤ i.val → x i = 0)
    (i : Fin T) (hi : n + 1 ≤ i.val) (ξ : Bool) : scaledChainResponse α β θ x ξ i = 0 := by
  have hraw : ∀ j : Fin T, n ≤ j.val → |(β • x) j| ≤ 1 / 2 := by
    intro j hj
    simp [PiLp.smul_apply, hx j hj]
  rw [scaledChainResponse, PiLp.smul_apply,
    bernoulliResponse_tail_zero θ (β • x) hraw i hi ξ, smul_zero]

theorem scaledChainGradient_barrier {T : ℕ} {α β : ℝ} (ha : 0 < α * β)
    (x : Point T) (hx : ∃ i : Fin T, |(β • x) i| < 1) :
    α * β < ‖scaledChainGradient α β x‖ := by
  have h := mul_lt_mul_of_pos_left
    (one_lt_norm_carmonChainGradient_of_small_coordinate (β • x) hx) ha
  simpa only [scaledChainGradient, norm_smul, Real.norm_eq_abs, abs_of_pos ha,
    mul_one] using h

theorem scaledChainGradient_barrier_of_tail_zero {T n : ℕ} {α β : ℝ}
    (ha : 0 < α * β) (hn : n < T) (x : Point T)
    (hx : ∀ i : Fin T, n ≤ i.val → x i = 0) : α * β < ‖scaledChainGradient α β x‖ := by
  apply scaledChainGradient_barrier ha x
  refine ⟨⟨n, hn⟩, ?_⟩
  simp [PiLp.smul_apply, hx ⟨n, hn⟩ le_rfl]

end
end HeavyTailedNoise.Fradin
end

-- From HeavyTailedNoise.Lower.Fradin.Parameters
section
/-! Public first-order scaling. The reveal rate handles zero noise explicitly:
S≤c uses the noiseless rate 1, so no inverse of zero defines an oracle law. -/

namespace HeavyTailedNoise.Fradin
noncomputable section
set_option autoImplicit false

/-- Uniform actual increment budget for the C² selector; its oracle proof is separate. -/
def oracleSmoothnessBudget : ℝ := 6087



def revealRate (c S r : ℝ) : ℝ := if S ≤ c then 1 else (c/S)^r

theorem tailExponent_pos {p : ℝ} (hp : 1 < p) : 0 < tailExponent p := by
  unfold tailExponent
  exact div_pos (by linarith) (by linarith)

theorem revealRate_pos {c S r : ℝ} (hc : 0 < c) : 0 < revealRate c S r := by
  unfold revealRate
  split_ifs with hS
  · norm_num
  · exact Real.rpow_pos_of_pos (div_pos hc (hc.trans (lt_of_not_ge hS))) r

theorem revealRate_le_one {c S r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    revealRate c S r ≤ 1 := by
  unfold revealRate
  split_ifs with hS
  · exact le_rfl
  · have hSpos : 0 < S := hc.trans (lt_of_not_ge hS)
    apply Real.rpow_le_one (div_nonneg hc.le hSpos.le)
    · exact (div_le_one hSpos).2 (lt_of_not_ge hS).le
    · exact hr.le

theorem revealRate_eq_one {c S r : ℝ} (hS : S ≤ c) : revealRate c S r = 1 := by
  simp [revealRate, hS]

def revealParameter (c S r : ℝ) (hc : 0 < c) (hr : 0 < r) : unitInterval :=
  ⟨revealRate c S r, ⟨(revealRate_pos hc).le, revealRate_le_one hc hr⟩⟩

def chainScaleBeta (L ε θ q : ℝ) : ℝ :=
  L * θ ^ ((q-1)/q) / (2*ε*oracleSmoothnessBudget)

def chainScaleAlpha (L ε θ q : ℝ) : ℝ := 2*ε / chainScaleBeta L ε θ q

def chainLength (L Δ ε θ q : ℝ) : ℕ := ⌊Δ/(12*chainScaleAlpha L ε θ q)⌋₊

theorem chainScaleBeta_pos {L ε θ q : ℝ} (hL : 0 < L) (hε : 0 < ε)
    (hθ : 0 < θ) : 0 < chainScaleBeta L ε θ q := by
  unfold chainScaleBeta oracleSmoothnessBudget
  exact div_pos (mul_pos hL (Real.rpow_pos_of_pos hθ _)) (by positivity)

theorem chainScaleAlpha_pos {L ε θ q : ℝ} (hL : 0 < L) (hε : 0 < ε)
    (hθ : 0 < θ) : 0 < chainScaleAlpha L ε θ q := by
  unfold chainScaleAlpha
  exact div_pos (by positivity) (chainScaleBeta_pos hL hε hθ)

theorem chainScaleAlpha_mul_beta {L ε θ q : ℝ} (hL : 0 < L) (hε : 0 < ε)
    (hθ : 0 < θ) : chainScaleAlpha L ε θ q * chainScaleBeta L ε θ q = 2*ε := by
  unfold chainScaleAlpha
  exact div_mul_cancel₀ _ (chainScaleBeta_pos hL hε hθ).ne'

theorem chainLength_gapBudget {L Δ ε θ q : ℝ} (hL : 0 < L) (hε : 0 < ε)
    (hθ : 0 < θ) (hΔ : 0 ≤ Δ) :
    chainScaleAlpha L ε θ q * (12*(chainLength L Δ ε θ q : ℝ)) ≤ Δ := by
  have hα := chainScaleAlpha_pos (q := q) hL hε hθ
  have hden : 0 < 12*chainScaleAlpha L ε θ q := by positivity
  have hf := Nat.floor_le (div_nonneg hΔ hden.le)
  have h := (le_div_iff₀ hden).1 hf
  change (chainLength L Δ ε θ q : ℝ) * (12*chainScaleAlpha L ε θ q) ≤ Δ at h
  nlinarith

end
end HeavyTailedNoise.Fradin
end

-- From HeavyTailedNoise.Lower.Fradin.NoiseInstance
section
/-!
The one-dimensional noise family for the zero-respecting branch of Fradin v2,
Theorem 3.1. The oracle is an actual two-atom gradient estimator. Its centered
moment retains the factor `1-ρ`, including the noiseless endpoint `ρ=1`.
-/

namespace HeavyTailedNoise.Fradin

open HeavyTailedNoise MeasureTheory
open scoped ENNReal
noncomputable section

def noiseUnit : Point 1 := carmonStandardFrame 1 ⟨0, by omega⟩

theorem norm_noiseUnit : ‖noiseUnit‖ = 1 :=
  (orthonormal_carmonStandardFrame 1).norm_eq_one _

def noiseValue (L ε : ℝ) (x : Point 1) : ℝ :=
  L / 2 * ‖x‖ ^ 2 - 4 * ε * inner ℝ noiseUnit x

def noiseGradient (L ε : ℝ) (x : Point 1) : Point 1 :=
  L • x - (4 * ε) • noiseUnit

def noiseResponse (L ε : ℝ) (ρ : unitInterval) (x : Point 1) (ξ : Bool) : Point 1 :=
  L • x - ((4 * ε) / (ρ : ℝ) * (if ξ then 1 else 0)) • noiseUnit

theorem hasGradientAt_noiseValue (L ε : ℝ) (x : Point 1) :
    HasGradientAt (noiseValue L ε) (noiseGradient L ε x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (L / 2)).sub
    ((innerSL ℝ noiseUnit).hasFDerivAt.const_mul (4 * ε))
  apply h.congr_fderiv
  ext v
  simp [noiseGradient, InnerProductSpace.toDual_apply_apply,
    innerSL_apply_apply, inner_sub_left, real_inner_smul_left]
  ring

theorem contDiff_noiseValue_two (L ε : ℝ) : ContDiff ℝ 2 (noiseValue L ε) := by
  exact (contDiff_const.mul (contDiff_norm_sq ℝ)).sub
    (contDiff_const.mul (innerSL ℝ noiseUnit).contDiff)

theorem continuous_noiseGradient (L ε : ℝ) : Continuous (noiseGradient L ε) := by
  unfold noiseGradient
  fun_prop

@[simp] theorem noiseValue_zero (L ε : ℝ) : noiseValue L ε 0 = 0 := by
  simp [noiseValue]

theorem noiseValue_gap_le {L ε : ℝ} (hL : 0 < L) (hε : 0 ≤ ε) (x : Point 1) :
    noiseValue L ε 0 - noiseValue L ε x ≤ 8 * ε ^ 2 / L := by
  have hi : inner ℝ noiseUnit x ≤ ‖x‖ := by
    simpa only [norm_noiseUnit, one_mul] using real_inner_le_norm noiseUnit x
  have hm := mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 4 * ε * L)
  rw [noiseValue_zero]
  unfold noiseValue
  apply (le_div_iff₀ hL).mpr
  nlinarith [sq_nonneg (L * ‖x‖ - 4 * ε)]

theorem norm_noiseGradient_zero {L ε : ℝ} (hε : 0 ≤ ε) :
    ‖noiseGradient L ε 0‖ = 4 * ε := by
  simp [noiseGradient, norm_noiseUnit, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hε]

@[simp] theorem noiseResponse_false (L ε : ℝ) (ρ : unitInterval) (x : Point 1) :
    noiseResponse L ε ρ x false = L • x := by
  simp [noiseResponse]

@[simp] theorem noiseResponse_false_zero (L ε : ℝ) (ρ : unitInterval) :
    noiseResponse L ε ρ 0 false = 0 := by simp

theorem noiseResponse_sub_gradient (L ε : ℝ) (ρ : unitInterval)
    (x : Point 1) (ξ : Bool) :
    noiseResponse L ε ρ x ξ - noiseGradient L ε x =
      noiseFactor ρ ξ • ((-4 * ε) • noiseUnit) := by
  ext i
  simp only [noiseResponse, noiseGradient, noiseFactor, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul]
  ring

theorem noiseResponse_eq_gradient_add (L ε : ℝ) (ρ : unitInterval)
    (x : Point 1) (ξ : Bool) :
    noiseResponse L ε ρ x ξ =
      noiseGradient L ε x + noiseFactor ρ ξ • ((-4 * ε) • noiseUnit) := by
  have h := noiseResponse_sub_gradient L ε ρ x ξ
  exact sub_eq_iff_eq_add.mp h |>.trans (add_comm _ _)

theorem measurable_noiseResponse (L ε : ℝ) (ρ : unitInterval) :
    Measurable (fun z : Point 1 × Bool => noiseResponse L ε ρ z.1 z.2) := by
  unfold noiseResponse
  have hlinear : Measurable (fun z : Point 1 × Bool => L • z.1) :=
    (continuous_fst.const_smul L).measurable
  have hscalar : Measurable (fun z : Point 1 × Bool =>
      (4 * ε) / (ρ : ℝ) * (if z.2 then (1 : ℝ) else 0)) :=
    (measurable_of_countable (fun ξ : Bool =>
      (4 * ε) / (ρ : ℝ) * (if ξ then (1 : ℝ) else 0))).comp measurable_snd
  have hunit : Measurable (fun _ : Point 1 × Bool => noiseUnit) := measurable_const
  exact hlinear.sub (hscalar.smul hunit)

def noiseOracle (L ε : ℝ) (ρ : unitInterval) : GradientOracle 1 Bool where
  law := bernoulliLaw ρ
  law_probability := inferInstance
  response := noiseResponse L ε ρ
  measurable_response := measurable_noiseResponse L ε ρ

theorem integral_noiseResponse (L ε : ℝ) (ρ : unitInterval)
    (hρ : 0 < (ρ : ℝ)) (x : Point 1) :
    (∫ ξ, noiseResponse L ε ρ x ξ ∂bernoulliLaw ρ) = noiseGradient L ε x := by
  simp_rw [noiseResponse_eq_gradient_add]
  rw [integral_add (integrable_const _) (integrable_bernoulliLaw ρ _),
    integral_const, integral_smul_const, integral_noiseFactor ρ hρ,
    zero_smul, add_zero]
  simp

theorem noiseResponse_sub (L ε : ℝ) (ρ : unitInterval)
    (x y : Point 1) (ξ : Bool) :
    noiseResponse L ε ρ x ξ - noiseResponse L ε ρ y ξ = L • (x - y) := by
  simp [noiseResponse, smul_sub]

theorem integral_noise_centered_rpow_le {L ε : ℝ} (hε : 0 ≤ ε)
    (ρ : unitInterval) (hρ : 0 < (ρ : ℝ)) (x : Point 1)
    {p : ℝ} (hp : 1 ≤ p) :
    (∫ ξ, ‖noiseResponse L ε ρ x ξ - noiseGradient L ε x‖ ^ p ∂bernoulliLaw ρ) ≤
      2 * (4 * ε) ^ p * (1 - (ρ : ℝ)) / (ρ : ℝ) ^ (p - 1) := by
  have hfun : (fun ξ => ‖noiseResponse L ε ρ x ξ - noiseGradient L ε x‖ ^ p) =
      (fun ξ => (4 * ε) ^ p * |noiseFactor ρ ξ| ^ p) := by
    funext ξ
    rw [noiseResponse_sub_gradient, norm_smul, norm_smul, norm_noiseUnit,
      mul_one, Real.norm_eq_abs, Real.norm_eq_abs]
    have ha : |-4 * ε| = 4 * ε := by
      rw [neg_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 4 * ε)]
    rw [ha, Real.mul_rpow (abs_nonneg _) (by positivity), mul_comm]
  rw [hfun, integral_const_mul]
  have h := mul_le_mul_of_nonneg_left (integral_abs_noiseFactor_rpow_le ρ hρ hp)
    (Real.rpow_nonneg (by positivity : 0 ≤ 4 * ε) p)
  exact h.trans_eq (by ring)

theorem noise_centered_moment_le {L ε : ℝ} (hε : 0 ≤ ε)
    (ρ : unitInterval) (hρ : 0 < (ρ : ℝ)) (x : Point 1)
    {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ ξ, ENNReal.ofReal (‖noiseResponse L ε ρ x ξ - noiseGradient L ε x‖ ^ p)
      ∂bernoulliLaw ρ) ≤
      ENNReal.ofReal (2 * (4 * ε) ^ p * (1 - (ρ : ℝ)) / (ρ : ℝ) ^ (p - 1)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_bernoulliLaw ρ _)
    (Filter.Eventually.of_forall (fun _ => Real.rpow_nonneg (norm_nonneg _) _))]
  exact ENNReal.ofReal_le_ofReal (integral_noise_centered_rpow_le hε ρ hρ x hp)

theorem noise_same_seed_increment {L ε : ℝ} (hL : 0 ≤ L) (ρ : unitInterval)
    (x y : Point 1) (q : ℝ) :
    (∫⁻ ξ, ENNReal.ofReal (‖noiseResponse L ε ρ x ξ - noiseResponse L ε ρ y ξ‖ ^ q)
      ∂bernoulliLaw ρ) = ENNReal.ofReal ((L * ‖x - y‖) ^ q) := by
  simp_rw [noiseResponse_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hL]
  simp

theorem noise_centered_moment_at_one {L ε : ℝ} (hε : 0 ≤ ε) (x : Point 1)
    {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ ξ, ENNReal.ofReal
      (‖noiseResponse L ε (1 : unitInterval) x ξ - noiseGradient L ε x‖ ^ p)
      ∂bernoulliLaw 1) = 0 := by
  apply le_antisymm _ (by positivity)
  simpa using noise_centered_moment_le hε (1 : unitInterval) (by norm_num) x hp

theorem noise_coarse_moment_condition {ε p σ : ℝ} (hε : 0 ≤ ε)
    (hp : 1 ≤ p) (ρ : unitInterval) (hρ : 0 < (ρ : ℝ))
    (hcoarse : (8 * ε) ^ p / (ρ : ℝ) ^ (p - 1) ≤ σ ^ p) :
    2 * (4 * ε) ^ p * (1 - (ρ : ℝ)) / (ρ : ℝ) ^ (p - 1) ≤ σ ^ p := by
  have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ p := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hp
  have hc : 2 * (4 * ε) ^ p ≤ (8 * ε) ^ p := by
    calc
      _ ≤ (2 : ℝ) ^ p * (4 * ε) ^ p :=
        mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg (by positivity) _)
      _ = (8 * ε) ^ p := by
        rw [← Real.mul_rpow (by norm_num) (by positivity)]
        congr 1
        ring
  have ht : 1 - (ρ : ℝ) ≤ 1 := by linarith [ρ.property.1]
  have hm : 2 * (4 * ε) ^ p * (1 - (ρ : ℝ)) ≤ (8 * ε) ^ p := by
    exact (mul_le_mul_of_nonneg_left ht (by positivity)).trans (by simpa using hc)
  exact (div_le_div_of_nonneg_right hm (Real.rpow_nonneg hρ.le _)).trans hcoarse

/-- An actual legal instance. The moment premise includes the noiseless endpoint. -/
def noiseInstance {p q L Δ σ ε : ℝ} (ρ : unitInterval)
    (hp : 1 < p ∧ p ≤ 2) (hq : 1 ≤ q) (hL : 0 < L) (hΔ : 0 < Δ)
    (hε : 0 < ε) (hσ : 0 ≤ σ) (hρ : 0 < (ρ : ℝ))
    (hgap : 8 * ε ^ 2 ≤ L * Δ)
    (hmoment : 2 * (4 * ε) ^ p * (1 - (ρ : ℝ)) / (ρ : ℝ) ^ (p - 1) ≤ σ ^ p) :
    Admissible 1 Bool p q Δ σ L where
  objective := {
    dimension_pos := by omega
    value := noiseValue L ε
    grad := noiseGradient L ε
    hasGradientAt := hasGradientAt_noiseValue L ε
    continuous_grad := continuous_noiseGradient L ε
    gap := fun x => (noiseValue_gap_le hL hε.le x).trans
      ((div_le_iff₀ hL).mpr (by nlinarith)) }
  oracle := noiseOracle L ε ρ
  p_range := hp
  q_range := hq
  delta_pos := hΔ
  sigma_nonneg := hσ
  Lbar_pos := hL
  integrable_response := fun x => integrable_bernoulliLaw ρ _
  unbiased := integral_noiseResponse L ε ρ hρ
  centered_moment := fun x => (noise_centered_moment_le hε.le ρ hρ x hp.1.le).trans
    (ENNReal.ofReal_le_ofReal hmoment)
  same_seed_increment := fun x y => (noise_same_seed_increment hL.le ρ x y q).le

theorem noise_moment_condition_at_one {ε p σ : ℝ} (hσ : 0 ≤ σ) :
    2 * (4 * ε) ^ p * (1 - ((1 : unitInterval) : ℝ)) /
      ((1 : unitInterval) : ℝ) ^ (p - 1) ≤ σ ^ p := by
  change 2 * (4 * ε) ^ p * (1 - (1 : ℝ)) / (1 : ℝ) ^ (p - 1) ≤ σ ^ p
  simp only [sub_self, mul_zero, zero_div]
  exact Real.rpow_nonneg hσ p

/-- A public reveal rate with any amplitude budget c≥8, including σ=0. -/
theorem noise_moment_condition_revealParameter {c ε σ p : ℝ}
    (hc : 8 ≤ c) (hε : 0 < ε) (hσ : 0 ≤ σ) (hp : 1 < p) :
    let ρ := revealParameter c (σ / ε) (tailExponent p)
      (by linarith : 0 < c) (tailExponent_pos hp)
    2 * (4 * ε) ^ p * (1 - (ρ : ℝ)) / (ρ : ℝ) ^ (p - 1) ≤ σ ^ p := by
  let ρ := revealParameter c (σ / ε) (tailExponent p)
    (by linarith : 0 < c) (tailExponent_pos hp)
  change 2 * (4 * ε) ^ p * (1 - (ρ : ℝ)) / (ρ : ℝ) ^ (p - 1) ≤ σ ^ p
  have hcpos : 0 < c := by linarith
  have hρpos : 0 < (ρ : ℝ) := revealRate_pos hcpos
  by_cases hs : σ / ε ≤ c
  · have hρ : (ρ : ℝ) = 1 := by simp [ρ, revealParameter, revealRate, hs]
    rw [hρ]
    simp [Real.rpow_nonneg hσ p]
  · have hSpos : 0 < σ / ε := hcpos.trans (lt_of_not_ge hs)
    have hσpos : 0 < σ := by
      have h := (lt_div_iff₀ hε).mp hSpos
      simpa using h
    have hpow : (ρ : ℝ) ^ (p - 1) = (c * ε) ^ p / σ ^ p := by
      have hratio : c / (σ / ε) = (c * ε) / σ := by
        field_simp [hε.ne', hσpos.ne'] <;> ring
      have hexp : tailExponent p * (p - 1) = p := by
        unfold tailExponent
        exact div_mul_cancel₀ _ (by linarith : p - 1 ≠ 0)
      change revealRate c (σ / ε) (tailExponent p) ^ (p - 1) = _
      rw [revealRate, if_neg hs,
        ← Real.rpow_mul (div_nonneg hcpos.le hSpos.le), hexp, hratio,
        Real.div_rpow (by positivity) hσpos.le]
    apply noise_coarse_moment_condition hε.le hp.le ρ hρpos
    apply (div_le_iff₀ (Real.rpow_pos_of_pos hρpos (p - 1))).mpr
    rw [hpow, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hσpos p).ne']
    apply Real.rpow_le_rpow (by positivity)
      (mul_le_mul_of_nonneg_right hc hε.le) (by linarith)

def noiseInstance_revealParameter {c p q L Δ σ ε : ℝ}
    (hc : 8 ≤ c) (hp : 1 < p ∧ p ≤ 2) (hq : 1 ≤ q) (hL : 0 < L)
    (hΔ : 0 < Δ) (hε : 0 < ε) (hσ : 0 ≤ σ) (hgap : 8 * ε ^ 2 ≤ L * Δ) :
    Admissible 1 Bool p q Δ σ L :=
  noiseInstance (revealParameter c (σ / ε) (tailExponent p)
    (by linarith : 0 < c) (tailExponent_pos hp.1)) hp hq hL hΔ hε hσ
    (revealRate_pos (by linarith : 0 < c)) hgap
    (noise_moment_condition_revealParameter hc hε hσ hp.1)

end
end HeavyTailedNoise.Fradin
end

-- From HeavyTailedNoise.Lower.Fradin.PhysicalChain
section
/-!
The actual physical Carmon instance from public parameters. The reveal rate
uses amplitude budget 92. All moment, increment, and gap budgets are derived;
the only extra family condition is positivity of the public chain length.
-/

namespace HeavyTailedNoise.Fradin

open HeavyTailedNoise
noncomputable section

/-- Rescaling the amplitude in the existing reveal-rate calculation. -/
theorem revealParameter_chain_amplitude {ε σ p : ℝ} (hε : 0 < ε) (hp : 1 < p) :
    revealParameter 8 (σ / ((23 / 2 : ℝ) * ε)) (tailExponent p)
      (by norm_num) (tailExponent_pos hp) =
    revealParameter 92 (σ / ε) (tailExponent p)
      (by norm_num) (tailExponent_pos hp) := by
  apply Subtype.ext
  change revealRate 8 (σ / ((23 / 2 : ℝ) * ε)) (tailExponent p) =
    revealRate 92 (σ / ε) (tailExponent p)
  have hguard : σ / ((23 / 2 : ℝ) * ε) ≤ 8 ↔ σ / ε ≤ 92 := by
    rw [div_le_iff₀ (by positivity : 0 < (23 / 2 : ℝ) * ε), div_le_iff₀ hε]
    constructor <;> intro h <;> nlinarith
  unfold revealRate
  by_cases hs : σ / ε ≤ 92
  · rw [if_pos hs, if_pos (hguard.mpr hs)]
  · rw [if_neg hs, if_neg ((not_congr hguard).mpr hs)]
    congr 1
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring

theorem physicalChain_moment_budget {p q L ε σ : ℝ} (hp : 1 < p)
    (hL : 0 < L) (hε : 0 < ε) (hσ : 0 ≤ σ) :
    let θ := revealParameter 92 (σ / ε) (tailExponent p)
      (by norm_num) (tailExponent_pos hp)
    let α := chainScaleAlpha L ε θ q
    let β := chainScaleBeta L ε θ q
    (α * β) ^ p *
      (2 * (23 : ℝ) ^ p * (1 - (θ : ℝ)) / (θ : ℝ) ^ (p - 1)) ≤ σ ^ p := by
  let θ := revealParameter 92 (σ / ε) (tailExponent p)
    (by norm_num) (tailExponent_pos hp)
  have hθ : 0 < (θ : ℝ) := revealRate_pos (by norm_num : (0 : ℝ) < 92)
  change (chainScaleAlpha L ε θ q * chainScaleBeta L ε θ q) ^ p *
    (2 * (23 : ℝ) ^ p * (1 - (θ : ℝ)) / (θ : ℝ) ^ (p - 1)) ≤ σ ^ p
  rw [chainScaleAlpha_mul_beta hL hε hθ]
  have hnoise := noise_moment_condition_revealParameter (c := 8)
    (ε := (23 / 2 : ℝ) * ε) (σ := σ) (p := p)
    (by norm_num) (by positivity) hσ hp
  dsimp only at hnoise
  rw [revealParameter_chain_amplitude hε hp] at hnoise
  have hamplitude : 4 * ((23 / 2 : ℝ) * ε) = 46 * ε := by ring
  rw [hamplitude] at hnoise
  have hproduct : (2 * ε) ^ p * (23 : ℝ) ^ p = (46 * ε) ^ p := by
    rw [← Real.mul_rpow (by positivity) (by norm_num)]
    congr 1
    ring
  calc
    _ = 2 * ((2 * ε) ^ p * (23 : ℝ) ^ p) *
        (1 - (θ : ℝ)) / (θ : ℝ) ^ (p - 1) := by ring
    _ = 2 * (46 * ε) ^ p * (1 - (θ : ℝ)) / (θ : ℝ) ^ (p - 1) := by rw [hproduct]
    _ ≤ σ ^ p := hnoise

/-- The public q-increment budget is an exact identity, including q=1. -/
theorem chainScale_increment_eq {L ε θ q : ℝ} (hL : 0 < L) (hε : 0 < ε)
    (hθ : 0 < θ) (hq : 1 ≤ q) :
    (chainScaleAlpha L ε θ q * chainScaleBeta L ε θ q) ^ q * (6087 : ℝ) ^ q *
      (chainScaleBeta L ε θ q) ^ q / θ ^ (q - 1) = L ^ q := by
  have hβ := chainScaleBeta_pos (q := q) hL hε hθ
  have hq0 : 0 < q := by linarith
  have hscale : (2 * ε) * 6087 * chainScaleBeta L ε θ q =
      L * θ ^ ((q - 1) / q) := by
    unfold chainScaleBeta oracleSmoothnessBudget
    field_simp [hε.ne'] <;> ring
  have hpower : (θ ^ ((q - 1) / q)) ^ q = θ ^ (q - 1) := by
    rw [← Real.rpow_mul hθ.le]
    congr 1
    exact div_mul_cancel₀ _ hq0.ne'
  rw [chainScaleAlpha_mul_beta hL hε hθ]
  calc
    _ = ((2 * ε) * 6087 * chainScaleBeta L ε θ q) ^ q / θ ^ (q - 1) := by
      rw [Real.mul_rpow (x := (2 * ε) * 6087)
        (y := chainScaleBeta L ε θ q) (by positivity) hβ.le,
        Real.mul_rpow (x := 2 * ε) (y := (6087 : ℝ)) (by positivity) (by norm_num)]
    _ = (L * θ ^ ((q - 1) / q)) ^ q / θ ^ (q - 1) := by rw [hscale]
    _ = L ^ q := by
      rw [Real.mul_rpow hL.le (Real.rpow_nonneg hθ.le _), hpower,
        mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hθ (q - 1)).ne']

/-- The legal physical family has no remaining moment or smoothness premise. -/
def physicalChainAdmissible {p q L Δ σ ε : ℝ}
    (hp : 1 < p ∧ p ≤ 2) (hq : 1 ≤ q) (hL : 0 < L) (hΔ : 0 < Δ)
    (hε : 0 < ε) (hσ : 0 ≤ σ)
    (hT : 0 < chainLength L Δ ε
      (revealParameter 92 (σ / ε) (tailExponent p)
        (by norm_num) (tailExponent_pos hp.1)) q) :
    let θ := revealParameter 92 (σ / ε) (tailExponent p)
      (by norm_num) (tailExponent_pos hp.1)
    Admissible (chainLength L Δ ε θ q) Bool p q Δ σ L := by
  let θ := revealParameter 92 (σ / ε) (tailExponent p)
    (by norm_num) (tailExponent_pos hp.1)
  let α := chainScaleAlpha L ε θ q
  let β := chainScaleBeta L ε θ q
  let T := chainLength L Δ ε θ q
  have hθ : 0 < (θ : ℝ) := revealRate_pos (by norm_num : (0 : ℝ) < 92)
  exact scaledChainAdmissible T hT p q Δ σ L α β hp hq hΔ hσ hL
    (chainScaleAlpha_pos (q := q) hL hε hθ)
    (chainScaleBeta_pos (q := q) hL hε hθ) θ hθ
    (chainLength_gapBudget hL hε hθ hΔ.le)
    (physicalChain_moment_budget hp.1 hL hε hσ)
    (chainScale_increment_eq hL hε hθ hq).le

end
end HeavyTailedNoise.Fradin
end

-- From HeavyTailedNoise.Lower.Fradin.Protocol
section
/-! First-order shared-seed batch protocol for Fradin et al., arXiv:2512.18713v2.
The observed value is the population value F(x), not a sampled loss or a seed.
`n` counts completed rounds; the next batch is decision round n+1, with no response.
-/

namespace HeavyTailedNoise.Fradin

open MeasureTheory
noncomputable section
set_option autoImplicit false
universe u v













def nextBatch {d K : ℕ} {Seed Private : Type*}
    [MeasurableSpace Seed] [MeasurableSpace Private]
    (O : FirstOrderOracle d Seed) (A : Algorithm d K Private)
    (n : ℕ) (r : Private) (seeds : Fin n → Seed) : Batch d K :=
  A.decide n r (runTranscript O A r n seeds)

theorem measurable_runTranscript {d K : ℕ} {Seed Private : Type*}
    [MeasurableSpace Seed] [MeasurableSpace Private]
    (O : FirstOrderOracle d Seed) (A : Algorithm d K Private) (n : ℕ) :
    Measurable (fun z : Private × (Fin n → Seed) => runTranscript O A z.1 n z.2) := by
  induction n with
  | zero =>
      refine measurable_pi_iff.mpr ?_
      intro i
      exact i.elim0
  | succ n ih =>
      have hp : Measurable (fun z : Private × (Fin (n+1) → Seed) =>
          (z.1, fun i : Fin n => z.2 i.castSucc)) :=
        measurable_fst.prodMk <| measurable_pi_iff.mpr fun i =>
          (measurable_pi_apply i.castSucc).comp measurable_snd
      have hh := ih.comp hp
      have hx := (A.measurable_decide n).comp (measurable_fst.prodMk hh)
      have hl : Measurable (fun z : Private × (Fin (n+1) → Seed) =>
          fun k : Fin K =>
            (A.decide n z.1 (runTranscript O A z.1 n (fun i => z.2 i.castSucc)) k,
             O.value (A.decide n z.1 (runTranscript O A z.1 n
               (fun i => z.2 i.castSucc)) k),
             O.gradient.response (A.decide n z.1 (runTranscript O A z.1 n
               (fun i => z.2 i.castSucc)) k) (z.2 (Fin.last n)))) := by
        refine measurable_pi_iff.mpr fun k => ?_
        have hk := (measurable_pi_apply k).comp hx
        exact hk.prodMk ((O.measurable_value.comp hk).prodMk
          (O.gradient.measurable_response.comp
            (hk.prodMk ((measurable_pi_apply (Fin.last n)).comp measurable_snd))))
      refine measurable_pi_iff.mpr fun i => ?_
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [runTranscript, Fin.snoc_last] using hl
      · simpa only [runTranscript, Fin.snoc_castSucc, Function.comp_def] using
          (measurable_pi_apply j).comp hh

theorem measurable_nextBatch {d K : ℕ} {Seed Private : Type*}
    [MeasurableSpace Seed] [MeasurableSpace Private]
    (O : FirstOrderOracle d Seed) (A : Algorithm d K Private) (n : ℕ) :
    Measurable (fun z : Private × (Fin n → Seed) => nextBatch O A n z.1 z.2) :=
  (A.measurable_decide n).comp
    (measurable_fst.prodMk (measurable_runTranscript O A n))

theorem runTranscript_last {d K : ℕ} {Seed Private : Type*}
    [MeasurableSpace Seed] [MeasurableSpace Private]
    (O : FirstOrderOracle d Seed) (A : Algorithm d K Private)
    (r : Private) (n : ℕ) (seeds : Fin (n+1) → Seed) (k : Fin K) :
    runTranscript O A r (n+1) seeds (Fin.last n) k =
      let x := nextBatch O A n r (fun i => seeds i.castSucc) k
      (x, O.value x, O.gradient.response x (seeds (Fin.last n))) := by
  simp [runTranscript, nextBatch]

theorem runTranscript_prefix {d K : ℕ} {Seed Private : Type*}
    [MeasurableSpace Seed] [MeasurableSpace Private]
    (O : FirstOrderOracle d Seed) (A : Algorithm d K Private)
    (r : Private) (n : ℕ) (seeds : Fin (n+1) → Seed) (i : Fin n) :
    runTranscript O A r (n+1) seeds i.castSucc =
      runTranscript O A r n (fun j => seeds j.castSucc) i := by
  simp [runTranscript]

/-- n completed batches return exactly n*K vectors, from n fresh seeds. -/
theorem response_positions_card (n K : ℕ) :
    Fintype.card (Fin n × Fin K) = n*K := by simp

/-- The evaluated next batch belongs to round n+1, after n responsive rounds. -/
theorem responsive_round_positions_card (n : ℕ) : Fintype.card (Fin n) = n := by simp

/-- Support condition on actual runs. It imposes nothing on unreachable histories.
This local condition is a proof interface, not the final universal algorithm class. -/
def ZeroRespectingOn {d K : ℕ} {Seed Private : Type*}
    [MeasurableSpace Seed] [MeasurableSpace Private]
    (O : FirstOrderOracle d Seed) (A : Algorithm d K Private) : Prop :=
  ∀ n, ∀ᵐ z ∂A.privateLaw.prod (freshSeedLaw O.gradient n),
    ∀ k : Fin K, ∀ i : Fin d,
      nextBatch O A n z.1 z.2 k i ≠ 0 →
        ∃ j : Fin n, ∃ l : Fin K, (runTranscript O A z.1 n z.2 j l).2.2 i ≠ 0

/-- Gradient norm at slot k of the response-free round n+1. -/
def slotRisk {d K : ℕ} {Seed Private : Type*}
    [MeasurableSpace Seed] [MeasurableSpace Private]
    {p q Δ σ L : ℝ} (I : Admissible d Seed p q Δ σ L)
    (A : Algorithm d K Private) (n : ℕ) (k : Fin K) : ENNReal :=
  ∫⁻ z : Private × (Fin n → Seed),
    ENNReal.ofReal ‖I.objective.grad
      (nextBatch (FirstOrderOracle.ofAdmissible I) A n z.1 z.2 k)‖
    ∂A.privateLaw.prod (freshSeedLaw I.oracle n)

theorem measurable_slotRiskValue {d K : ℕ} {Seed Private : Type*}
    [MeasurableSpace Seed] [MeasurableSpace Private]
    {p q Δ σ L : ℝ} (I : Admissible d Seed p q Δ σ L)
    (A : Algorithm d K Private) (n : ℕ) (k : Fin K) :
    Measurable (fun z : Private × (Fin n → Seed) =>
      ENNReal.ofReal ‖I.objective.grad
        (nextBatch (FirstOrderOracle.ofAdmissible I) A n z.1 z.2 k)‖) :=
  ENNReal.measurable_ofReal.comp
    ((I.objective.continuous_grad.measurable.comp
      ((measurable_pi_apply k).comp
        (measurable_nextBatch (FirstOrderOracle.ofAdmissible I) A n))).norm)



theorem FirstOrderOracle.ofAdmissible_isUnbiased {d : ℕ} {Seed : Type u}
    [MeasurableSpace Seed] {p q Δ σ L : ℝ} (I : Admissible d Seed p q Δ σ L) :
    (FirstOrderOracle.ofAdmissible I).IsUnbiased :=
  ⟨I.objective.grad, I.objective.hasGradientAt, I.objective.continuous_grad,
    I.integrable_response, I.unbiased⟩

/-- The global zero-respecting class of Fradin v2, Definition B.4.
`u` is the universe of all oracle seed spaces and `v` that of the private space.
The condition is almost sure on each actual run, for every C¹ value and every
integrable unbiased first-order oracle, not just for the chosen hard instance.
It does not constrain unreachable transcripts or restrict decisions to prefixes. -/
def ZeroRespecting {d K : ℕ} {Private : Type v} [MeasurableSpace Private]
    (A : Algorithm d K Private) : Prop :=
  ∀ (Seed : Type u) (m : MeasurableSpace Seed),
    letI := m
    ∀ O : FirstOrderOracle d Seed, O.IsUnbiased → ZeroRespectingOn O A

theorem ZeroRespecting.on {d K : ℕ} {Seed : Type u} {Private : Type v}
    [MeasurableSpace Seed] [MeasurableSpace Private]
    {A : Algorithm d K Private} (hA : ZeroRespecting.{u, v} A)
    (O : FirstOrderOracle d Seed) (hO : O.IsUnbiased) : ZeroRespectingOn O A :=
  hA Seed inferInstance O hO

theorem ZeroRespecting.on_admissible {d K : ℕ} {Seed : Type u} {Private : Type v}
    [MeasurableSpace Seed] [MeasurableSpace Private]
    {p q Δ σ L : ℝ} {A : Algorithm d K Private}
    (hA : ZeroRespecting.{u, v} A) (I : Admissible d Seed p q Δ σ L) :
    ZeroRespectingOn (FirstOrderOracle.ofAdmissible I) A :=
  hA.on _ (FirstOrderOracle.ofAdmissible_isUnbiased I)

/-- Independent private randomness and exactly n independent oracle seeds. -/
theorem runLaw_probability {d K : ℕ} {Seed : Type u} {Private : Type v}
    [MeasurableSpace Seed] [MeasurableSpace Private]
    (O : FirstOrderOracle d Seed) (A : Algorithm d K Private) (n : ℕ) :
    IsProbabilityMeasure (A.privateLaw.prod (freshSeedLaw O.gradient n)) := by
  letI := O.gradient.law_probability
  letI := A.private_probability
  unfold freshSeedLaw
  infer_instance

end
end HeavyTailedNoise.Fradin
end

-- From HeavyTailedNoise.Probability.BernoulliCounting
section
/-! Finite shared-seed reveal counts. No algorithm, stopping time, or mask
hypothesis is hidden in these elementary probability identities. -/

namespace HeavyTailedNoise
open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
set_option autoImplicit false

def revealCount {n : ℕ} (ξ : Fin n → Bool) : ℕ :=
  ∑ i, if ξ i then 1 else 0

theorem revealCount_succ {n : ℕ} (ξ : Fin (n+1) → Bool) :
    revealCount ξ = revealCount (fun i : Fin n => ξ i.castSucc) +
      (if ξ (Fin.last n) then 1 else 0) := by
  unfold revealCount
  exact Fin.sum_univ_castSucc (fun i => if ξ i then 1 else 0)

theorem revealCount_cast {n : ℕ} (ξ : Fin n → Bool) :
    (revealCount ξ : ℝ) = ∑ i : Fin n, if ξ i then (1 : ℝ) else 0 := by
  simp [revealCount]

theorem integrable_revealCount (n : ℕ) (θ : unitInterval) :
    Integrable (fun ξ : Fin n → Bool => (revealCount ξ : ℝ))
      (Measure.pi (fun _ => bernoulliMeasure true false θ)) := by
  simp_rw [revealCount_cast]
  apply integrable_finsetSum
  intro i hi
  exact integrable_comp_eval (μ := fun _ : Fin n => bernoulliMeasure true false θ)
    (i := i) (f := fun b : Bool => if b then (1 : ℝ) else 0)
    (integrable_bernoulliMeasure true false θ
    (fun b : Bool => if b then (1 : ℝ) else 0))

theorem integral_revealCount (n : ℕ) (θ : unitInterval) :
    (∫ ξ : Fin n → Bool, (revealCount ξ : ℝ)
      ∂Measure.pi (fun _ => bernoulliMeasure true false θ)) = (n : ℝ)*(θ : ℝ) := by
  simp_rw [revealCount_cast]
  rw [integral_finsetSum]
  · have hi (i : Fin n) :
        (∫ ξ : Fin n → Bool, (if ξ i then (1 : ℝ) else 0)
          ∂Measure.pi (fun _ => bernoulliMeasure true false θ)) = (θ : ℝ) := by
      rw [integral_comp_eval (μ := fun _ : Fin n => bernoulliMeasure true false θ)
        (i := i) (f := fun b : Bool => if b then (1 : ℝ) else 0)
        (measurable_of_finite
        (fun b : Bool => if b then (1 : ℝ) else 0)).aestronglyMeasurable]
      simp [integral_bernoulliMeasure, smul_eq_mul]
    simp_rw [hi]
    simp
  · intro i hi
    exact integrable_comp_eval (μ := fun _ : Fin n => bernoulliMeasure true false θ)
      (i := i) (f := fun b : Bool => if b then (1 : ℝ) else 0)
      (integrable_bernoulliMeasure true false θ
      (fun b : Bool => if b then (1 : ℝ) else 0))

theorem revealCount_tail_le (n : ℕ) (θ : unitInterval)
    {T : ℝ} (hT : 0 < T) :
    (Measure.pi (fun _ : Fin n => bernoulliMeasure true false θ)).real
      {ξ | T ≤ (revealCount ξ : ℝ)} ≤ (n : ℝ)*(θ : ℝ)/T := by
  apply (le_div_iff₀ hT).2
  rw [mul_comm]
  have hm := mul_meas_ge_le_integral_of_nonneg
    (μ := Measure.pi (fun _ : Fin n => bernoulliMeasure true false θ))
    (f := fun ξ => (revealCount ξ : ℝ))
    (Filter.Eventually.of_forall fun ξ => Nat.cast_nonneg (revealCount ξ))
    (integrable_revealCount n θ) T
  simpa only [integral_revealCount] using hm

theorem revealCount_tail_le_quarter (n : ℕ) (θ : unitInterval)
    {T : ℝ} (hT : 0 < T) (hbudget : 4*(n : ℝ)*(θ : ℝ) ≤ T) :
    (Measure.pi (fun _ : Fin n => bernoulliMeasure true false θ)).real
      {ξ | T ≤ (revealCount ξ : ℝ)} ≤ 1/4 := by
  apply (revealCount_tail_le n θ hT).trans
  apply (div_le_iff₀ hT).2
  linarith

end
end HeavyTailedNoise
end

-- From HeavyTailedNoise.Probability.GaussianSeedSplit
section
/-!
Split a finite iid seed tape into its first `n` seeds and its last fresh seed.
This is the finite product-law identity used to identify a deterministic
Gaussian recursion with `adaptiveGaussianLaw` by induction.
-/

namespace HeavyTailedNoise

open MeasureTheory ProbabilityTheory

noncomputable section

theorem iidSeedLaw_map_prefix_last
    {Seed : Type*} [MeasurableSpace Seed]
    (ν : Measure Seed) [IsProbabilityMeasure ν] (n : ℕ) :
    (Measure.pi (fun _ : Fin (n + 1) => ν)).map
      (fun ξ : Fin (n + 1) → Seed =>
        ((fun i : Fin n => ξ i.castSucc), ξ (Fin.last n))) =
      (Measure.pi (fun _ : Fin n => ν)).prod ν := by
  let e := MeasurableEquiv.piFinSuccAbove
    (fun _ : Fin (n + 1) => Seed) (Fin.last n)
  have hmp := (Measure.measurePreserving_swap.comp
    (measurePreserving_piFinSuccAbove
      (fun _ : Fin (n + 1) => ν) (Fin.last n))).map_eq
  have heq : (Prod.swap ∘ e) =
      (fun ξ : Fin (n + 1) → Seed =>
        ((fun i : Fin n => ξ i.castSucc), ξ (Fin.last n))) := by
    funext ξ
    apply Prod.ext
    · funext i
      simp [e, Fin.init]
    · simp [e]
  rw [heq] at hmp
  exact hmp

end

end HeavyTailedNoise
end

-- From HeavyTailedNoise.Lower.Fradin.Progress
section
/-!
Actual adapted support progress under one shared Bernoulli bit per round.
The zero-respecting premise is only almost sure on the actual runs. No support
condition on unreachable histories, fixed private tape, conditional law,
stopping time, or Gaussian/Haar model is substituted.

The two deterministic response-tail properties and the population-gradient
barrier are explicit premises. A final lower-bound entry must discharge them
for its own actual scaled admissible oracle.
-/

namespace HeavyTailedNoise.Fradin

open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
set_option autoImplicit false
universe v

/-- Coordinates numbered m and later, in zero-based Fin notation, are zero. -/
def tailZero {d : ℕ} (x : Point d) (m : ℕ) : Prop :=
  ∀ i : Fin d, m ≤ i.val → x i = 0

theorem tailZero.mono {d m l : ℕ} {x : Point d}
    (hx : tailZero x m) (hml : m ≤ l) : tailZero x l :=
  fun i hi => hx i (hml.trans hi)

/-- Pulling back a null exceptional set along the actual iid prefix law does
not require any structural hypothesis on the private measurable space. -/
theorem run_prefix_quasiMeasurePreserving {d K : ℕ}
    {Private : Type v} [MeasurableSpace Private]
    (O : FirstOrderOracle d Bool) (A : Algorithm d K Private) (n : ℕ) :
    Measure.QuasiMeasurePreserving
      (fun z : Private × (Fin (n+1) → Bool) =>
        (z.1, fun i : Fin n => z.2 i.castSucc))
      (A.privateLaw.prod (freshSeedLaw O.gradient (n+1)))
      (A.privateLaw.prod (freshSeedLaw O.gradient n)) := by
  letI := O.gradient.law_probability
  letI := A.private_probability
  have hsplit : MeasurePreserving
      (fun ξ : Fin (n+1) → Bool =>
        ((fun i : Fin n => ξ i.castSucc), ξ (Fin.last n)))
      (Measure.pi (fun _ : Fin (n+1) => O.gradient.law))
      ((Measure.pi (fun _ : Fin n => O.gradient.law)).prod O.gradient.law) := by
    refine ⟨?_, iidSeedLaw_map_prefix_last O.gradient.law n⟩
    exact (measurable_pi_iff.mpr fun i => measurable_pi_apply i.castSucc).prodMk
      (measurable_pi_apply (Fin.last n))
  have hprefix := MeasureTheory.QuasiMeasurePreserving.fst hsplit.quasiMeasurePreserving
  have hp : Measure.QuasiMeasurePreserving
      (Prod.map id (fun ξ : Fin (n+1) → Bool => fun i : Fin n => ξ i.castSucc))
      (A.privateLaw.prod (freshSeedLaw O.gradient (n+1)))
      (A.privateLaw.prod (freshSeedLaw O.gradient n)) :=
    MeasureTheory.QuasiMeasurePreserving.prodMap
      (Measure.QuasiMeasurePreserving.id A.privateLaw) hprefix
  have hmap :
      (Prod.map id (fun ξ : Fin (n+1) → Bool => fun i : Fin n => ξ i.castSucc)) =
      (fun z : Private × (Fin (n+1) → Bool) =>
        (z.1, fun i : Fin n => z.2 i.castSucc)) := by
    funext z
    cases z
    rfl
  rw [hmap] at hp
  exact hp

/-- The common reveal count controls every historical returned gradient and
all K decisions of the next response-free batch. All exceptions are under
privateLaw × the actual iid oracle seed law. -/
theorem ae_history_and_nextBatch_tailZero {d K : ℕ}
    {Private : Type v} [MeasurableSpace Private]
    (O : FirstOrderOracle d Bool) (A : Algorithm d K Private)
    (hZR : ZeroRespectingOn O A)
    (hfalse : ∀ (x : Point d) (m : ℕ), tailZero x m →
      tailZero (O.gradient.response x false) m)
    (htrue : ∀ (x : Point d) (m : ℕ), tailZero x m →
      tailZero (O.gradient.response x true) (m+1)) (n : ℕ) :
    ∀ᵐ z ∂A.privateLaw.prod (freshSeedLaw O.gradient n),
      (∀ (j : Fin n) (l : Fin K),
        tailZero (runTranscript O A z.1 n z.2 j l).2.2 (revealCount z.2)) ∧
      (∀ k : Fin K, tailZero (nextBatch O A n z.1 z.2 k) (revealCount z.2)) := by
  induction n with
  | zero =>
      filter_upwards [hZR 0] with z hz
      refine ⟨fun j => j.elim0, ?_⟩
      intro k i hi
      by_contra hx
      obtain ⟨j, l, hj⟩ := hz k i hx
      exact j.elim0
  | succ n ih =>
      filter_upwards [(run_prefix_quasiMeasurePreserving O A n).ae ih,
        hZR (n+1)] with z hz hzr
      let seedPrefix : Fin n → Bool := fun i => z.2 i.castSucc
      have hcount : revealCount z.2 = revealCount seedPrefix +
          if z.2 (Fin.last n) then 1 else 0 := revealCount_succ z.2
      have hmono : revealCount seedPrefix ≤ revealCount z.2 := by rw [hcount]; omega
      have hhist : ∀ (j : Fin (n+1)) (l : Fin K),
          tailZero (runTranscript O A z.1 (n+1) z.2 j l).2.2
            (revealCount z.2) := by
        intro j l
        refine Fin.lastCases ?_ (fun i => ?_) j
        · rw [runTranscript_last]
          change tailZero (O.gradient.response (nextBatch O A n z.1 seedPrefix l)
            (z.2 (Fin.last n))) (revealCount z.2)
          cases hbit : z.2 (Fin.last n) with
          | false =>
              have hc : revealCount z.2 = revealCount seedPrefix := by simpa [hbit] using hcount
              rw [hc]
              exact hfalse _ _ (hz.2 l)
          | true =>
              have hc : revealCount z.2 = revealCount seedPrefix + 1 := by simpa [hbit] using hcount
              rw [hc]
              exact htrue _ _ (hz.2 l)
        · rw [runTranscript_prefix]
          exact (hz.1 i l).mono hmono
      refine ⟨hhist, ?_⟩
      intro k i hi
      by_contra hx
      obtain ⟨j, l, hj⟩ := hzr k i hx
      exact hj (hhist j l i hi)

/-- The next batch has only coordinates revealed by the common shared bits. -/
theorem ae_nextBatch_tailZero {d K : ℕ} {Private : Type v}
    [MeasurableSpace Private]
    (O : FirstOrderOracle d Bool) (A : Algorithm d K Private)
    (hZR : ZeroRespectingOn O A)
    (hfalse : ∀ (x : Point d) (m : ℕ), tailZero x m →
      tailZero (O.gradient.response x false) m)
    (htrue : ∀ (x : Point d) (m : ℕ), tailZero x m →
      tailZero (O.gradient.response x true) (m+1)) (n : ℕ) :
    ∀ᵐ z ∂A.privateLaw.prod (freshSeedLaw O.gradient n),
      ∀ k : Fin K, tailZero (nextBatch O A n z.1 z.2 k) (revealCount z.2) :=
  (ae_history_and_nextBatch_tailZero O A hZR hfalse htrue n).mono fun _ hz => hz.2

/-- One common failure event leaves an unrevealed zero coordinate in every
slot, rather than separate slot-specific exceptional events. -/
theorem ae_common_unrevealed_coordinate {d K T : ℕ} {Private : Type v}
    [MeasurableSpace Private]
    (O : FirstOrderOracle d Bool) (A : Algorithm d K Private)
    (hZR : ZeroRespectingOn O A)
    (hfalse : ∀ (x : Point d) (m : ℕ), tailZero x m →
      tailZero (O.gradient.response x false) m)
    (htrue : ∀ (x : Point d) (m : ℕ), tailZero x m →
      tailZero (O.gradient.response x true) (m+1))
    (hTd : T ≤ d) (n : ℕ) :
    ∀ᵐ z ∂A.privateLaw.prod (freshSeedLaw O.gradient n),
      revealCount z.2 < T → ∀ k : Fin K,
        ∃ i : Fin d, (nextBatch O A n z.1 z.2 k) i = 0 := by
  filter_upwards [ae_nextBatch_tailZero O A hZR hfalse htrue n] with z hz
  intro hcount k
  let i : Fin d := ⟨revealCount z.2, lt_of_lt_of_le hcount hTd⟩
  exact ⟨i, hz k i le_rfl⟩

/-- The common count event has probability at least 3/4, integrated over any
independent private probability law. This reuses BernoulliCounting's bound. -/
theorem revealCount_good_probability {d K T : ℕ} {Private : Type v}
    [MeasurableSpace Private] (A : Algorithm d K Private)
    (θ : unitInterval) (n : ℕ) (hT : 0 < T)
    (hbudget : 4*(n : ℝ)*(θ : ℝ) ≤ (T : ℝ)) :
    3/4 ≤ (A.privateLaw.prod
      (Measure.pi (fun _ : Fin n => bernoulliMeasure true false θ))).real
        {z | revealCount z.2 < T} := by
  letI := A.private_probability
  let π : Measure (Fin n → Bool) := Measure.pi (fun _ => bernoulliMeasure true false θ)
  have hTreal : 0 < (T : ℝ) := by exact_mod_cast hT
  have htail := revealCount_tail_le_quarter n θ hTreal hbudget
  have hbad : MeasurableSet {ξ : Fin n → Bool | (T : ℝ) ≤ (revealCount ξ : ℝ)} :=
    (Set.toFinite _).measurableSet
  have hgoodcomp : {ξ : Fin n → Bool | revealCount ξ < T} =
      {ξ : Fin n → Bool | (T : ℝ) ≤ (revealCount ξ : ℝ)}ᶜ := by
    ext ξ
    change revealCount ξ < T ↔ ¬ ((T : ℝ) ≤ (revealCount ξ : ℝ))
    rw [not_le]
    norm_cast
  have hgood : 3/4 ≤ π.real {ξ | revealCount ξ < T} := by
    rw [hgoodcomp, probReal_compl_eq_one_sub hbad]
    change 3/4 ≤ 1 - (Measure.pi (fun _ : Fin n =>
      bernoulliMeasure true false θ)).real {ξ | (T : ℝ) ≤ (revealCount ξ : ℝ)}
    linarith
  have hevent : {z : Private × (Fin n → Bool) | revealCount z.2 < T} =
      (Set.univ : Set Private) ×ˢ {ξ | revealCount ξ < T} := by
    ext z
    simp
  rw [hevent, measureReal_prod_prod, probReal_univ, one_mul]
  exact hgood

/-- A common unrevealed-tail event and a gradient barrier give every slot a
strict expected-norm lower bound. Legality, actual response tails and the
actual population barrier remain visible premises of this generic bridge. -/
theorem slotRisk_gt_of_Bernoulli_tail_barrier {d K T : ℕ}
    {Private : Type v} [MeasurableSpace Private]
    {p q Δ σ L ε : ℝ} (I : Admissible d Bool p q Δ σ L)
    (A : Algorithm d K Private) (θ : unitInterval)
    (hLaw : I.oracle.law = bernoulliMeasure true false θ)
    (hZR : ZeroRespectingOn (FirstOrderOracle.ofAdmissible I) A)
    (hfalse : ∀ (x : Point d) (m : ℕ), tailZero x m →
      tailZero (I.oracle.response x false) m)
    (htrue : ∀ (x : Point d) (m : ℕ), tailZero x m →
      tailZero (I.oracle.response x true) (m+1))
    (hbarrier : ∀ (x : Point d) (m : ℕ), m < d → tailZero x m →
      2*ε < ‖I.objective.grad x‖)
    (hε : 0 < ε) (hT : 0 < T) (hTd : T ≤ d) (n : ℕ)
    (hbudget : 4*(n : ℝ)*(θ : ℝ) ≤ (T : ℝ)) (k : Fin K) :
    ENNReal.ofReal ε < slotRisk I A n k := by
  classical
  let μ := A.privateLaw.prod (freshSeedLaw I.oracle n)
  letI : IsProbabilityMeasure μ := runLaw_probability (FirstOrderOracle.ofAdmissible I) A n
  let E : Set (Private × (Fin n → Bool)) := {z | revealCount z.2 < T}
  have hEmeas : MeasurableSet E :=
    ((Set.toFinite {ξ : Fin n → Bool | revealCount ξ < T}).measurableSet).preimage
      measurable_snd
  have hprob : 3/4 ≤ μ.real E := by
    simpa only [μ, E, freshSeedLaw, hLaw] using
      revealCount_good_probability A θ n hT hbudget
  have hmass : ENNReal.ofReal (3/4 : ℝ) ≤ μ E := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ E)]
    exact ENNReal.ofReal_le_ofReal hprob
  have htail := ae_nextBatch_tailZero (FirstOrderOracle.ofAdmissible I) A
    hZR hfalse htrue n
  have hlower : ENNReal.ofReal (2*ε) * μ E ≤ slotRisk I A n k := by
    rw [← lintegral_indicator_const hEmeas]
    apply lintegral_mono_ae
    filter_upwards [htail] with z hz
    by_cases hE : z ∈ E
    · rw [Set.indicator_of_mem hE]
      have hc : revealCount z.2 < d := lt_of_lt_of_le hE hTd
      exact ENNReal.ofReal_le_ofReal (hbarrier _ _ hc (hz k)).le
    · rw [Set.indicator_of_notMem hE]
      exact zero_le
  have hstrict : ENNReal.ofReal ε <
      ENNReal.ofReal (2*ε) * ENNReal.ofReal (3/4 : ℝ) := by
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2*ε)]
    apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hε.le).2
    linarith
  exact hstrict.trans_le ((mul_le_mul_right hmass _).trans hlower)

end
end HeavyTailedNoise.Fradin
end

-- From HeavyTailedNoise.Lower.Fradin.Complexity
section
/-!
The natural-round distributional complexity in Fradin et al.,
arXiv:2512.18713v2, Section B.1.4. The source's batched `∇F(𝒙)` notation
has no specified batch norm. Here the designated first query is used for the
stationarity test. All-slot lower bounds cover this normalization.

A round numbered n+1 is tested before its responses, after n completed rounds.
The order is sup dimension, sup population objective, sup legal oracle,
inf global zero-respecting algorithm (including its arbitrary measurable
private probability space), inf successful natural round. Empty infima are ∞.
No expected stopping time or fixed response budget is substituted.

`u` is the oracle-seed universe and `v` is the private-space universe. All
measurable spaces and probability laws on types in those universes are included.
-/

namespace HeavyTailedNoise.Fradin

open MeasureTheory
noncomputable section
set_option autoImplicit false
universe u v

/-- Literal infimum of successful queried rounds, with the source's t≥1 indexing. -/
def roundInfimum {d K : ℕ} {Seed : Type u} {Private : Type v}
    [MeasurableSpace Seed] [MeasurableSpace Private]
    {p q Δ σ L : ℝ} (I : Admissible d Seed p q Δ σ L)
    (A : Algorithm d K Private) (ε : ℝ) (k : Fin K) : ENNReal :=
  sInf {r : ENNReal | ∃ n : ℕ,
    r = ((n + 1 : ℕ) : ENNReal) ∧ slotRisk I A n k ≤ ENNReal.ofReal ε}

/-- The source's infimum over the entire global algorithm class. -/
def instanceRoundComplexity {d K : ℕ} {Seed : Type u} [MeasurableSpace Seed]
    {p q Δ σ L : ℝ} (I : Admissible d Seed p q Δ σ L)
    (ε : ℝ) (k : Fin K) : ENNReal :=
  ⨅ (Private : Type v) (m : MeasurableSpace Private),
    letI := m
    ⨅ (A : Algorithm d K Private) (_ : ZeroRespecting.{u, v} A),
      roundInfimum I A ε k

/-- Legal oracles with exactly the given population objective, including its
value and gradient. Equality is equality of the existing `Objective` record. -/
def objectiveRoundComplexity {d K : ℕ} {p q Δ σ L : ℝ}
    (F : Objective d Δ) (ε : ℝ) (k : Fin K) : ENNReal :=
  ⨆ (Seed : Type u) (m : MeasurableSpace Seed),
    letI := m
    ⨆ (I : Admissible d Seed p q Δ σ L) (_ : I.objective = F),
      instanceRoundComplexity.{u, v} I ε k

/-- The oracle-fiber equality fixes exactly the population value and gradient;
the remaining objective fields are proofs and are identified by proof irrelevance. -/
theorem objective_eq_iff_value_grad_eq {d : ℕ} {Δ : ℝ} (F G : Objective d Δ) :
    F = G ↔ F.value = G.value ∧ F.grad = G.grad := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨hv, hg⟩
    cases F
    cases G
    cases hv
    cases hg
    rfl

/-- Fradin v2 B.1.4's distributional complexity, with a first-slot normalization.
The dimension and population objective are selected before the algorithm. -/
def sourceRoundComplexity (K : ℕ) (hK : 0 < K) (p q Δ σ L ε : ℝ) : ENNReal :=
  ⨆ d : ℕ, ⨆ F : Objective d Δ,
    objectiveRoundComplexity.{u, v} (p := p) (q := q) (σ := σ) (L := L)
      F ε ⟨0, hK⟩

theorem roundInfimum_le_of_success {d K : ℕ} {Seed : Type u} {Private : Type v}
    [MeasurableSpace Seed] [MeasurableSpace Private]
    {p q Δ σ L ε : ℝ} (I : Admissible d Seed p q Δ σ L)
    (A : Algorithm d K Private) (k : Fin K) (n : ℕ)
    (h : slotRisk I A n k ≤ ENNReal.ofReal ε) :
    roundInfimum I A ε k ≤ ((n + 1 : ℕ) : ENNReal) :=
  sInf_le ⟨n, rfl, h⟩

/-- In particular, no success at any round gives the literal empty-infimum ∞. -/
theorem roundInfimum_eq_top_of_no_success {d K : ℕ}
    {Seed : Type u} {Private : Type v}
    [MeasurableSpace Seed] [MeasurableSpace Private]
    {p q Δ σ L ε : ℝ} (I : Admissible d Seed p q Δ σ L)
    (A : Algorithm d K Private) (k : Fin K)
    (h : ∀ n, ENNReal.ofReal ε < slotRisk I A n k) :
    roundInfimum I A ε k = ⊤ := by
  have hempty : {r : ENNReal | ∃ n : ℕ,
      r = ((n + 1 : ℕ) : ENNReal) ∧ slotRisk I A n k ≤ ENNReal.ofReal ε} = ∅ := by
    ext r
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨n, _, hs⟩
    exact (not_le_of_gt (h n)) hs
  rw [roundInfimum, hempty]
  exact sInf_empty

theorem one_le_roundInfimum {d K : ℕ} {Seed : Type u} {Private : Type v}
    [MeasurableSpace Seed] [MeasurableSpace Private]
    {p q Δ σ L ε : ℝ} (I : Admissible d Seed p q Δ σ L)
    (A : Algorithm d K Private) (k : Fin K) : 1 ≤ roundInfimum I A ε k := by
  refine le_sInf ?_
  rintro r ⟨n, rfl, _⟩
  exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)

/-- Risk lower bounds through every natural queried round at most C imply the
same real threshold for the round infimum, without monotonicity assumptions. -/
theorem roundInfimum_ge_of_risk_lower {d K : ℕ}
    {Seed : Type u} {Private : Type v}
    [MeasurableSpace Seed] [MeasurableSpace Private]
    {p q Δ σ L ε C : ℝ} (I : Admissible d Seed p q Δ σ L)
    (A : Algorithm d K Private) (k : Fin K)
    (h : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) ≤ C →
      ENNReal.ofReal ε < slotRisk I A n k) :
    ENNReal.ofReal C ≤ roundInfimum I A ε k := by
  refine le_sInf ?_
  rintro r ⟨n, rfl, hs⟩
  by_cases hn : ((n + 1 : ℕ) : ℝ) ≤ C
  · exact ((not_le_of_gt (h n hn)) hs).elim
  · have hc : C ≤ ((n + 1 : ℕ) : ℝ) := le_of_lt (lt_of_not_ge hn)
    simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hc

/-- The risk-to-complexity bridge keeps every private space and every globally
zero-respecting full-history algorithm inside the source's infimum. -/
theorem instanceRoundComplexity_ge_of_risk_lower {d K : ℕ}
    {Seed : Type u} [MeasurableSpace Seed]
    {p q Δ σ L ε C : ℝ} (I : Admissible d Seed p q Δ σ L) (k : Fin K)
    (h : ∀ (Private : Type v) (m : MeasurableSpace Private),
      letI := m
      ∀ (A : Algorithm d K Private), ZeroRespecting.{u, v} A →
        ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) ≤ C →
          ENNReal.ofReal ε < slotRisk I A n k) :
    ENNReal.ofReal C ≤ instanceRoundComplexity.{u, v} I ε k := by
  unfold instanceRoundComplexity
  refine le_iInf fun Private => le_iInf fun m => ?_
  letI := m
  refine le_iInf fun A => le_iInf fun hA => ?_
  exact roundInfimum_ge_of_risk_lower I A k (h Private m A hA)

/-- A fixed instance is below the outer suprema in exactly the source order. -/
theorem instanceRoundComplexity_le_source {d K : ℕ}
    {Seed : Type u} [MeasurableSpace Seed]
    {p q Δ σ L ε : ℝ} (hK : 0 < K) (I : Admissible d Seed p q Δ σ L) :
    instanceRoundComplexity.{u, v} I ε ⟨0, hK⟩ ≤
      sourceRoundComplexity.{u, v} K hK p q Δ σ L ε := by
  unfold sourceRoundComplexity objectiveRoundComplexity
  exact le_iSup_of_le d <| le_iSup_of_le I.objective <|
    le_iSup_of_le Seed <| le_iSup_of_le inferInstance <|
    le_iSup_of_le I <| le_iSup_of_le rfl le_rfl

/-- All-slot risk lower bounds on one legal instance imply the source complexity
lower bound. The premise concerns the actual response-free queried decisions. -/
theorem sourceRoundComplexity_ge_of_all_slot_risk_lower {d K : ℕ}
    {Seed : Type u} [MeasurableSpace Seed]
    {p q Δ σ L ε C : ℝ} (hK : 0 < K) (I : Admissible d Seed p q Δ σ L)
    (h : ∀ (Private : Type v) (m : MeasurableSpace Private),
      letI := m
      ∀ (A : Algorithm d K Private), ZeroRespecting.{u, v} A →
        ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) ≤ C →
          ∀ k : Fin K, ENNReal.ofReal ε < slotRisk I A n k) :
    ENNReal.ofReal C ≤ sourceRoundComplexity.{u, v} K hK p q Δ σ L ε := by
  apply le_trans (instanceRoundComplexity_ge_of_risk_lower I ⟨0, hK⟩ ?_)
    (instanceRoundComplexity_le_source hK I)
  intro Private m
  letI := m
  intro A hA n hn
  exact h Private m A hA n hn ⟨0, hK⟩

end
end HeavyTailedNoise.Fradin
end

-- From HeavyTailedNoise.Lower.Fradin.ActualRisk
section
/-!
Actual all-slot risk and source-round lower bounds for the physical chain
and the one-dimensional rare-noise family. Oracle laws, response tails and
population barriers are discharged for the genuine admissible instances.
-/

namespace HeavyTailedNoise.Fradin

open HeavyTailedNoise MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
set_option autoImplicit false
universe v

theorem count_budget_of_round_budget {T n : ℕ} (θ : unitInterval)
    (hθ : 0 < (θ : ℝ))
    (hbudget : ((n + 1 : ℕ) : ℝ) ≤ (T : ℝ) / (4 * (θ : ℝ))) :
    4 * (n : ℝ) * (θ : ℝ) ≤ (T : ℝ) := by
  have hr := (le_div_iff₀ (by positivity : 0 < 4 * (θ : ℝ))).mp hbudget
  have hn : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
  calc
    4 * (n : ℝ) * (θ : ℝ) = (n : ℝ) * (4 * (θ : ℝ)) := by ring
    _ ≤ ((n + 1 : ℕ) : ℝ) * (4 * (θ : ℝ)) :=
      mul_le_mul_of_nonneg_right hn (by positivity)
    _ ≤ (T : ℝ) := hr

/-- The global source algorithm predicate is instantiated on the actual
physical chain; no local-support, moment or probability premise is added. -/
theorem physicalChain_slotRisk_gt {K : ℕ} {Private : Type v}
    [MeasurableSpace Private] {p q L Δ σ ε : ℝ}
    (hp : 1 < p ∧ p ≤ 2) (hq : 1 ≤ q) (hL : 0 < L) (hΔ : 0 < Δ)
    (hε : 0 < ε) (hσ : 0 ≤ σ)
    (hT : 0 < chainLength L Δ ε
      (revealParameter 92 (σ / ε) (tailExponent p)
        (by norm_num) (tailExponent_pos hp.1)) q) :
    let θ := revealParameter 92 (σ / ε) (tailExponent p)
      (by norm_num) (tailExponent_pos hp.1)
    let T := chainLength L Δ ε θ q
    let I := physicalChainAdmissible hp hq hL hΔ hε hσ hT
    ∀ (A : Algorithm T K Private), ZeroRespecting.{0, v} A →
      ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) ≤ (T : ℝ) / (4 * (θ : ℝ)) →
        ∀ k : Fin K, ENNReal.ofReal ε < slotRisk I A n k := by
  let θ := revealParameter 92 (σ / ε) (tailExponent p)
    (by norm_num) (tailExponent_pos hp.1)
  let T := chainLength L Δ ε θ q
  let α := chainScaleAlpha L ε θ q
  let β := chainScaleBeta L ε θ q
  let I := physicalChainAdmissible hp hq hL hΔ hε hσ hT
  have hθ : 0 < (θ : ℝ) := revealRate_pos (by norm_num : (0 : ℝ) < 92)
  have hα : 0 < α := chainScaleAlpha_pos hL hε hθ
  have hβ : 0 < β := chainScaleBeta_pos hL hε hθ
  have hamplitude : α * β = 2 * ε := chainScaleAlpha_mul_beta hL hε hθ
  change ∀ (A : Algorithm T K Private), ZeroRespecting.{0, v} A →
    ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) ≤ (T : ℝ) / (4 * (θ : ℝ)) →
      ∀ k : Fin K, ENNReal.ofReal ε < slotRisk I A n k
  intro A hA n hn k
  apply slotRisk_gt_of_Bernoulli_tail_barrier I A θ
    (by rfl) (hA.on_admissible I) ?_ ?_ ?_ hε hT le_rfl n
    (count_budget_of_round_budget θ hθ hn) k
  · intro x m hx i hi
    exact scaledChainResponse_false_tail_zero α β θ x hx i hi
  · intro x m hx i hi
    exact scaledChainResponse_tail_zero α β θ x hx i hi true
  · intro x m hm hx
    have h := scaledChainGradient_barrier_of_tail_zero (mul_pos hα hβ) hm x hx
    rw [hamplitude] at h
    exact h

/-- The outer objective and oracle suprema precede the entire source algorithm infimum. -/
theorem physicalChain_sourceRoundComplexity_lower_bound {K : ℕ} (hK : 0 < K)
    {p q L Δ σ ε : ℝ} (hp : 1 < p ∧ p ≤ 2) (hq : 1 ≤ q)
    (hL : 0 < L) (hΔ : 0 < Δ) (hε : 0 < ε) (hσ : 0 ≤ σ)
    (hT : 0 < chainLength L Δ ε
      (revealParameter 92 (σ / ε) (tailExponent p)
        (by norm_num) (tailExponent_pos hp.1)) q) :
    let θ := revealParameter 92 (σ / ε) (tailExponent p)
      (by norm_num) (tailExponent_pos hp.1)
    ENNReal.ofReal ((chainLength L Δ ε θ q : ℝ) / (4 * (θ : ℝ))) ≤
      sourceRoundComplexity.{0, v} K hK p q Δ σ L ε := by
  let I := physicalChainAdmissible hp hq hL hΔ hε hσ hT
  apply sourceRoundComplexity_ge_of_all_slot_risk_lower hK I
  intro Private m
  letI := m
  exact physicalChain_slotRisk_gt hp hq hL hΔ hε hσ hT

theorem noiseResponse_false_tailZero (L ε : ℝ) (ρ : unitInterval)
    (x : Point 1) (m : ℕ) (hx : tailZero x m) :
    tailZero (noiseResponse L ε ρ x false) m := by
  intro i hi
  rw [noiseResponse_false, PiLp.smul_apply, hx i hi, smul_zero]

theorem noiseResponse_true_tailZero (L ε : ℝ) (ρ : unitInterval)
    (x : Point 1) (m : ℕ) (_hx : tailZero x m) :
    tailZero (noiseResponse L ε ρ x true) (m + 1) := by
  intro i hi
  have hlt := i.isLt
  omega

theorem noiseGradient_tail_barrier {L ε : ℝ} (hε : 0 < ε)
    (x : Point 1) (m : ℕ) (hm : m < 1) (hx : tailZero x m) :
    2 * ε < ‖noiseGradient L ε x‖ := by
  have hm0 : m = 0 := by omega
  subst m
  have hx0 : x = 0 := by
    ext i
    exact hx i (Nat.zero_le _)
  rw [hx0, norm_noiseGradient_zero hε.le]
  linarith

theorem noiseFamily_slotRisk_gt {K : ℕ} {Private : Type v}
    [MeasurableSpace Private] {p q L Δ σ ε : ℝ}
    (hp : 1 < p ∧ p ≤ 2) (hq : 1 ≤ q) (hL : 0 < L) (hΔ : 0 < Δ)
    (hε : 0 < ε) (hσ : 0 ≤ σ) (hgap : 8 * ε ^ 2 ≤ L * Δ) :
    let ρ := revealParameter 8 (σ / ε) (tailExponent p)
      (by norm_num) (tailExponent_pos hp.1)
    let I := noiseInstance_revealParameter (c := 8) (by norm_num)
      hp hq hL hΔ hε hσ hgap
    ∀ (A : Algorithm 1 K Private), ZeroRespecting.{0, v} A →
      ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) ≤ 1 / (4 * (ρ : ℝ)) →
        ∀ k : Fin K, ENNReal.ofReal ε < slotRisk I A n k := by
  let ρ := revealParameter 8 (σ / ε) (tailExponent p)
    (by norm_num) (tailExponent_pos hp.1)
  let I := noiseInstance_revealParameter (c := 8) (by norm_num)
    hp hq hL hΔ hε hσ hgap
  have hρ : 0 < (ρ : ℝ) := revealRate_pos (by norm_num : (0 : ℝ) < 8)
  change ∀ (A : Algorithm 1 K Private), ZeroRespecting.{0, v} A →
    ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) ≤ 1 / (4 * (ρ : ℝ)) →
      ∀ k : Fin K, ENNReal.ofReal ε < slotRisk I A n k
  intro A hA n hn k
  exact slotRisk_gt_of_Bernoulli_tail_barrier I A ρ
    (by rfl) (hA.on_admissible I)
    (noiseResponse_false_tailZero L ε ρ) (noiseResponse_true_tailZero L ε ρ)
    (noiseGradient_tail_barrier hε) hε (by norm_num) le_rfl n
    (count_budget_of_round_budget (T := 1) ρ hρ (by simpa only [Nat.cast_one] using hn)) k

theorem noiseFamily_sourceRoundComplexity_lower_bound {K : ℕ} (hK : 0 < K)
    {p q L Δ σ ε : ℝ} (hp : 1 < p ∧ p ≤ 2) (hq : 1 ≤ q)
    (hL : 0 < L) (hΔ : 0 < Δ) (hε : 0 < ε) (hσ : 0 ≤ σ)
    (hgap : 8 * ε ^ 2 ≤ L * Δ) :
    let ρ := revealParameter 8 (σ / ε) (tailExponent p)
      (by norm_num) (tailExponent_pos hp.1)
    ENNReal.ofReal (1 / (4 * (ρ : ℝ))) ≤
      sourceRoundComplexity.{0, v} K hK p q Δ σ L ε := by
  let I := noiseInstance_revealParameter (c := 8) (by norm_num)
    hp hq hL hΔ hε hσ hgap
  apply sourceRoundComplexity_ge_of_all_slot_risk_lower hK I
  intro Private m
  letI := m
  exact noiseFamily_slotRisk_gt hp hq hL hΔ hε hσ hgap

end
end HeavyTailedNoise.Fradin
end

-- From HeavyTailedNoise.Lower.Fradin.PublicRegime
section
/-! A single rational accuracy threshold supplies the deterministic gap
condition and the chain-floor regime used by the final parameter split. -/

namespace HeavyTailedNoise.Fradin
noncomputable section
set_option autoImplicit false

def epsilonFraction : ℝ := 1/1024

def chainPublicThreshold : ℝ := 96*oracleSmoothnessBudget

theorem epsilonFraction_pos : 0 < epsilonFraction := by norm_num [epsilonFraction]

theorem publicA_ge_threshold {L Δ ε : ℝ}
    (hL : 0 < L) (hΔ : 0 < Δ) (hε : 0 < ε)
    (hsmall : ε ≤ epsilonFraction * Real.sqrt (L*Δ)) :
    chainPublicThreshold ≤ L*Δ/ε^2 := by
  have hsqrt := Real.sq_sqrt (by positivity : 0 ≤ L*Δ)
  have hsqrt0 := Real.sqrt_nonneg (L*Δ)
  have hmul : 1024*ε ≤ Real.sqrt (L*Δ) := by
    dsimp [epsilonFraction] at hsmall
    linarith
  have hsq : (1024*ε)^2 ≤ L*Δ := by
    have h := (sq_le_sq₀ (by positivity : (0 : ℝ) ≤ 1024*ε) hsqrt0).2 hmul
    nlinarith
  apply (le_div_iff₀ (sq_pos_of_pos hε)).2
  norm_num [chainPublicThreshold, oracleSmoothnessBudget]
  nlinarith [sq_nonneg ε]

theorem noise_gap_of_public_accuracy {L Δ ε : ℝ}
    (hL : 0 < L) (hΔ : 0 < Δ) (hε : 0 < ε)
    (hsmall : ε ≤ epsilonFraction * Real.sqrt (L*Δ)) :
    8*ε^2 ≤ L*Δ := by
  have h := (le_div_iff₀ (sq_pos_of_pos hε)).1
    (publicA_ge_threshold hL hΔ hε hsmall)
  norm_num [chainPublicThreshold, oracleSmoothnessBudget] at h
  nlinarith [sq_nonneg ε]

end
end HeavyTailedNoise.Fradin
end

-- From HeavyTailedNoise.Lower.Fradin.RateComparison
section
/-! Elementary combination of a chain lower bound and a small-chain noise
lower bound. All inputs here are numerical inequalities, not oracle axioms. -/

namespace HeavyTailedNoise.Fradin
noncomputable section
set_option autoImplicit false

def combinedRateConstant (cN cC C : ℝ) : ℝ :=
  min (cN/(1+C)) (min cN cC / 2)

theorem combinedRateConstant_pos {cN cC C : ℝ}
    (hcN : 0 < cN) (hcC : 0 < cC) (hC : 0 ≤ C) :
    0 < combinedRateConstant cN cC C := by
  unfold combinedRateConstant
  exact lt_min (div_pos hcN (by linarith)) (div_pos (lt_min hcN hcC) (by norm_num))

theorem combined_rate_of_chain_or_noise
    {A B W Z R cN cC C : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hW : 0 ≤ W)
    (hcN : 0 < cN) (hcC : 0 < cC) (hC : 0 ≤ C)
    (hnoise : cN*B ≤ R)
    (hlarge : 2 ≤ Z → cC*(A+A*W) ≤ R)
    (hsmall : Z < 2 → A+A*W ≤ C*B) :
    combinedRateConstant cN cC C * (B+A+A*W) ≤ R := by
  let c := combinedRateConstant cN cC C
  have hc : 0 ≤ c := (combinedRateConstant_pos hcN hcC hC).le
  have hsum : 0 ≤ A+A*W := by positivity
  by_cases hz : 2 ≤ Z
  · have hm0 : 0 ≤ min cN cC := le_min hcN.le hcC.le
    have hmN := mul_le_mul_of_nonneg_right (min_le_left cN cC) hB
    have hmC := mul_le_mul_of_nonneg_right (min_le_right cN cC) hsum
    have hb : min cN cC * (B+A+A*W) ≤ 2*R := by
      nlinarith [hlarge hz]
    have hcle : 2*c ≤ min cN cC := by
      have h := min_le_right (cN/(1+C)) (min cN cC/2)
      change c ≤ min cN cC/2 at h
      linarith
    have hmult := mul_le_mul_of_nonneg_right hcle (by positivity : 0 ≤ B+A+A*W)
    nlinarith
  · have htarget := hsmall (lt_of_not_ge hz)
    have hcle : c*(1+C) ≤ cN := by
      have h := min_le_left (cN/(1+C)) (min cN cC/2)
      change c ≤ cN/(1+C) at h
      exact (le_div_iff₀ (by linarith : (0 : ℝ) < 1+C)).1 h
    have hmult := mul_le_mul_of_nonneg_left (show B+A+A*W ≤ (1+C)*B by nlinarith) hc
    have hcoef := mul_le_mul_of_nonneg_right hcle hB
    nlinarith

end
end HeavyTailedNoise.Fradin
end

-- From HeavyTailedNoise.Analysis.LowerBoundArithmetic
section
/-!
Parameter arithmetic for the frozen strict-K=1 response lower bound. These
facts do not assume the still-open geometric or conditional Haar lemmas.
-/

namespace HeavyTailedNoise

/-- At arguments at least two, flooring loses at most a factor of two. -/
theorem natFloor_ge_half_of_ge_two {x : ℝ} (hx : 2 ≤ x) :
    x / 2 ≤ (⌊x⌋₊ : ℝ) := by
  have hfloor : (2 : ℕ) ≤ ⌊x⌋₊ := Nat.le_floor hx
  have hfloorReal : (2 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hfloor
  have hlt : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
  linarith

/-- The advertised coarse constant survives exact rational arithmetic after
the two floor losses, the dimension ratio, and the quarter-budget count. -/
theorem gatedRate_coefficient_ge_one_e24 :
    (1 / 10 ^ 24 : ℝ) ≤
      ((1 / 40 : ℝ) ^ 2 / (96 * 4300)) *
        ((1 / 4005.25 : ℝ) * (1 / 80 : ℝ) ^ 2 / (32 * 300 ^ 2)) / 4 := by
  norm_num

/-- The manuscript's floor choice of chain length exactly enforces the
function-value budget after rescaling. -/
theorem gatedChainLength_budget (L ε Δ : ℝ)
    (hL : 0 < L) (hε : 0 < ε) (hΔ : 0 ≤ Δ) :
    330240000 * ε ^ 2 *
      (⌊L * Δ / (330240000 * ε ^ 2)⌋₊ : ℝ) ≤ L * Δ := by
  let den : ℝ := 330240000 * ε ^ 2
  have hden : 0 < den := by dsimp [den]; positivity
  have hx : 0 ≤ L * Δ / den := by positivity
  have hfloor :
      (⌊L * Δ / den⌋₊ : ℝ) ≤ L * Δ / den := Nat.floor_le hx
  have hmul := mul_le_mul_of_nonneg_left hfloor hden.le
  have hcancel : den * (L * Δ / den) = L * Δ := by
    field_simp [hden.ne']
  dsimp [den] at hmul hcancel ⊢
  linarith

/-- The manuscript's two floor lower bounds imply its advertised coarse
`10⁻²⁴ A S²` quarter-budget scale. No stochastic premise is hidden here. -/
theorem gated_quarter_budget_ge_one_e24
    (A S : ℝ) (T n₀ : ℕ) (hA : 0 ≤ A)
    (hT : ((1 / 40 : ℝ) ^ 2 / (96 * 4300)) * A ≤ T)
    (hn₀ : ((1 / 4005.25 : ℝ) * (1 / 80 : ℝ) ^ 2 /
      (32 * 300 ^ 2)) * S ^ 2 ≤ n₀) :
    (1 / 10 ^ 24 : ℝ) * A * S ^ 2 ≤ (T : ℝ) * n₀ / 4 := by
  let α : ℝ := (1 / 40 : ℝ) ^ 2 / (96 * 4300)
  let β : ℝ := (1 / 4005.25 : ℝ) * (1 / 80 : ℝ) ^ 2 / (32 * 300 ^ 2)
  have hα : 0 ≤ α := by dsimp [α]; norm_num
  have hβ : 0 ≤ β := by dsimp [β]; norm_num
  have hβS : 0 ≤ β * S ^ 2 := mul_nonneg hβ (sq_nonneg S)
  have hT0 : 0 ≤ (T : ℝ) := Nat.cast_nonneg _
  have hprod : (α * A) * (β * S ^ 2) ≤ (T : ℝ) * n₀ := by
    apply mul_le_mul
    · simpa [α] using hT
    · simpa [β] using hn₀
    · exact hβS
    · exact hT0
  have hconst : (1 / 10 ^ 24 : ℝ) ≤ α * β / 4 := by
    simpa [α, β] using gatedRate_coefficient_ge_one_e24
  have hAsq : 0 ≤ A * S ^ 2 := mul_nonneg hA (sq_nonneg S)
  calc
    (1 / 10 ^ 24 : ℝ) * A * S ^ 2 =
        (1 / 10 ^ 24 : ℝ) * (A * S ^ 2) := by ring
    _ ≤ (α * β / 4) * (A * S ^ 2) :=
      mul_le_mul_of_nonneg_right hconst hAsq
    _ = ((α * A) * (β * S ^ 2)) / 4 := by ring
    _ ≤ ((T : ℝ) * n₀) / 4 :=
      div_le_div_of_nonneg_right hprod (by norm_num)

end HeavyTailedNoise
end

-- From HeavyTailedNoise.Lower.Fradin.RateParameters
section
namespace HeavyTailedNoise.Fradin
noncomputable section
set_option autoImplicit false

/-- A scalar clip gives the reciprocal polynomial work at every noise level. -/
theorem power_ratio_le_inv_revealRate {c S r : ℝ}
    (hc : 0 < c) (hS : 0 ≤ S) (hr : 0 ≤ r) :
    (S/c)^r ≤ 1/revealRate c S r := by
  by_cases hs : S ≤ c
  · rw [revealRate, if_pos hs]
    simp only [div_one]
    exact Real.rpow_le_one (div_nonneg hS hc.le) ((div_le_one hc).2 hs) hr
  · have hSpos : 0 < S := hc.trans (lt_of_not_ge hs)
    have hθ : 0 < (c/S)^r := Real.rpow_pos_of_pos (div_pos hc hSpos) r
    rw [revealRate, if_neg hs]
    apply (le_div_iff₀ hθ).2
    have hprod : (S/c)^r * (c/S)^r = 1 := by
      rw [← Real.mul_rpow (div_nonneg hS hc.le) (div_nonneg hc.le hS)]
      have hbase : (S/c)*(c/S) = 1 := by field_simp [hc.ne', hSpos.ne']
      rw [hbase, Real.one_rpow]
    exact hprod.le

def noiseRateCoefficient (p : ℝ) : ℝ := 1/(4*(8 : ℝ)^tailExponent p)
def chainRateCoefficient (p : ℝ) : ℝ :=
  1/(768*oracleSmoothnessBudget*(92 : ℝ)^tailExponent p)
def smallChainMultiplier : ℝ := 192*oracleSmoothnessBudget

def publicRateCoefficient (p : ℝ) : ℝ :=
  combinedRateConstant (noiseRateCoefficient p) (chainRateCoefficient p) smallChainMultiplier

theorem noiseRateCoefficient_pos (p : ℝ) : 0 < noiseRateCoefficient p := by
  unfold noiseRateCoefficient
  exact div_pos (by norm_num) (mul_pos (by norm_num)
    (Real.rpow_pos_of_pos (by norm_num) _))

theorem chainRateCoefficient_pos (p : ℝ) : 0 < chainRateCoefficient p := by
  unfold chainRateCoefficient oracleSmoothnessBudget
  exact div_pos (by norm_num) (mul_pos (by norm_num)
    (Real.rpow_pos_of_pos (by norm_num) _))

theorem publicRateCoefficient_pos (p : ℝ) : 0 < publicRateCoefficient p := by
  unfold publicRateCoefficient
  apply combinedRateConstant_pos (noiseRateCoefficient_pos p) (chainRateCoefficient_pos p)
  norm_num [smallChainMultiplier, oracleSmoothnessBudget]

theorem noiseRateCoefficient_work_bound {S p : ℝ} (hS : 0 ≤ S) (hp : 1 < p) :
    noiseRateCoefficient p * S ^ tailExponent p ≤
      1/(4*revealRate 8 S (tailExponent p)) := by
  have h := power_ratio_le_inv_revealRate (by norm_num : (0 : ℝ) < 8)
    hS (tailExponent_pos hp).le
  calc
    _ = (S/8)^tailExponent p / 4 := by
      unfold noiseRateCoefficient
      rw [Real.div_rpow hS (by norm_num : (0 : ℝ) ≤ 8)]
      ring
    _ ≤ (1/revealRate 8 S (tailExponent p))/4 :=
      div_le_div_of_nonneg_right h (by norm_num)
    _ = _ := by ring

end
end HeavyTailedNoise.Fradin
end

-- From HeavyTailedNoise.Lower.Fradin.PhysicalRateBounds
section
/-! Public arithmetic for the large-chain and small-chain branches. -/

namespace HeavyTailedNoise.Fradin

open HeavyTailedNoise
noncomputable section

theorem chain_floor_argument_eq {L Δ ε θ q : ℝ} (hL : 0 < L)
    (hε : 0 < ε) (hθ : 0 < θ) :
    Δ / (12 * chainScaleAlpha L ε θ q) =
      (L * Δ / ε ^ 2) * θ ^ ((q - 1) / q) / (48 * oracleSmoothnessBudget) := by
  unfold chainScaleAlpha chainScaleBeta oracleSmoothnessBudget
  field_simp [hL.ne', hε.ne', (Real.rpow_pos_of_pos hθ ((q - 1) / q)).ne'] <;> ring

/-- Above the clip threshold, the two powers split exactly. -/
theorem revealRate_chain_power_identity {S r q : ℝ} (hS : 92 < S) (hq : 1 ≤ q) :
    S ^ r * (revealRate 92 S r) ^ ((q - 1) / q) =
      (92 : ℝ) ^ (r * ((q - 1) / q)) * S ^ (r / q) := by
  have hS0 : 0 < S := by linarith
  have hq0 : 0 < q := by linarith
  have hexp : r * ((q - 1) / q) + r / q = r := by
    field_simp [hq0.ne'] <;> ring
  have hθpow : (revealRate 92 S r) ^ ((q - 1) / q) =
      (92 : ℝ) ^ (r * ((q - 1) / q)) / S ^ (r * ((q - 1) / q)) := by
    rw [revealRate, if_neg (not_le.mpr hS),
      ← Real.rpow_mul (div_nonneg (by norm_num) hS0.le),
      Real.div_rpow (by norm_num) hS0.le]
  have hsplit : S ^ r = S ^ (r * ((q - 1) / q)) * S ^ (r / q) := by
    rw [← Real.rpow_add hS0]
    rw [hexp]
  rw [hθpow, hsplit]
  field_simp [(Real.rpow_pos_of_pos hS0 (r * ((q - 1) / q))).ne'] <;> ring

theorem revealRate_chain_factor_bounds {S r q : ℝ}
    (hS : 0 ≤ S) (hr : 0 < r) (hq : 1 ≤ q) :
    1 ≤ (92 : ℝ) ^ r * (revealRate 92 S r) ^ ((q - 1) / q) / revealRate 92 S r ∧
    S ^ (r / q) ≤ (92 : ℝ) ^ r * (revealRate 92 S r) ^ ((q - 1) / q) /
      revealRate 92 S r := by
  have hq0 : 0 < q := by linarith
  have he : 0 ≤ (q - 1) / q := div_nonneg (by linarith) hq0.le
  have hw0 : 0 ≤ S ^ (r / q) := Real.rpow_nonneg hS _
  by_cases hs : S ≤ 92
  · simp only [revealRate, if_pos hs, Real.one_rpow, mul_one, div_one]
    refine ⟨Real.one_le_rpow (by norm_num) hr.le, ?_⟩
    have he0 : 0 ≤ r / q := div_nonneg hr.le hq0.le
    have hele : r / q ≤ r := by
      apply (div_le_iff₀ hq0).mpr
      nlinarith [mul_le_mul_of_nonneg_left hq hr.le]
    exact (Real.rpow_le_rpow hS hs he0).trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 92) hele)
  · have hs92 : 92 < S := lt_of_not_ge hs
    have hS0 : 0 < S := by linarith
    have hθ0 : 0 < revealRate 92 S r := revealRate_pos (by norm_num)
    have hθB : revealRate 92 S r * S ^ r = (92 : ℝ) ^ r := by
      rw [revealRate, if_neg hs, Real.div_rpow (by norm_num) hS0.le]
      exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos hS0 r).ne'
    have hD : (92 : ℝ) ^ r * (revealRate 92 S r) ^ ((q - 1) / q) /
        revealRate 92 S r = S ^ r * (revealRate 92 S r) ^ ((q - 1) / q) := by
      rw [← hθB]
      field_simp [hθ0.ne'] <;> ring
    simp only [hD, revealRate_chain_power_identity hs92 hq]
    have hc : 1 ≤ (92 : ℝ) ^ (r * ((q - 1) / q)) :=
      Real.one_le_rpow (by norm_num) (mul_nonneg hr.le he)
    have hw : 1 ≤ S ^ (r / q) :=
      Real.one_le_rpow (by linarith) (div_nonneg hr.le hq0.le)
    have hmul : S ^ (r / q) ≤ (92 : ℝ) ^ (r * ((q - 1) / q)) * S ^ (r / q) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hc hw0
    exact ⟨hw.trans hmul, hmul⟩

/-- Flooring loses at most a factor two in the large-chain branch. -/
theorem large_chain_rate_bound {A S p q : ℝ} (hA : 0 ≤ A) (hS : 0 ≤ S)
    (hp : 1 < p) (hq : 1 ≤ q)
    (hZ : 2 ≤ A * (revealRate 92 S (tailExponent p)) ^ ((q - 1) / q) /
      (48 * oracleSmoothnessBudget)) :
    0 < ⌊A * (revealRate 92 S (tailExponent p)) ^ ((q - 1) / q) /
      (48 * oracleSmoothnessBudget)⌋₊ ∧
    chainRateCoefficient p * (A + A * S ^ (tailExponent p / q)) ≤
      (⌊A * (revealRate 92 S (tailExponent p)) ^ ((q - 1) / q) /
        (48 * oracleSmoothnessBudget)⌋₊ : ℝ) /
        (4 * revealRate 92 S (tailExponent p)) := by
  let θ := revealRate 92 S (tailExponent p)
  let Z := A * θ ^ ((q - 1) / q) / (48 * oracleSmoothnessBudget)
  let D := (92 : ℝ) ^ tailExponent p * θ ^ ((q - 1) / q) / θ
  have hθ : 0 < θ := revealRate_pos (by norm_num)
  have hpow : 0 < (92 : ℝ) ^ tailExponent p := Real.rpow_pos_of_pos (by norm_num) _
  have hfactor := revealRate_chain_factor_bounds hS (tailExponent_pos hp) hq
  have hsum : A + A * S ^ (tailExponent p / q) ≤ 2 * A * D := by
    have h1 := mul_le_mul_of_nonneg_left hfactor.1 hA
    have h2 := mul_le_mul_of_nonneg_left hfactor.2 hA
    change A * 1 ≤ A * D at h1
    change A * S ^ (tailExponent p / q) ≤ A * D at h2
    nlinarith
  have hfloor : Z / 2 ≤ (⌊Z⌋₊ : ℝ) := natFloor_ge_half_of_ge_two hZ
  have hN : (2 : ℕ) ≤ ⌊Z⌋₊ := Nat.le_floor hZ
  refine ⟨by change 0 < ⌊Z⌋₊; omega, ?_⟩
  change chainRateCoefficient p * (A + A * S ^ (tailExponent p / q)) ≤
    (⌊Z⌋₊ : ℝ) / (4 * θ)
  calc
    _ ≤ chainRateCoefficient p * (2 * A * D) :=
      mul_le_mul_of_nonneg_left hsum (chainRateCoefficient_pos p).le
    _ = (Z / 2) / (4 * θ) := by
      dsimp [D, Z, chainRateCoefficient, oracleSmoothnessBudget]
      field_simp [hθ.ne', hpow.ne'] <;> ring
    _ ≤ (⌊Z⌋₊ : ℝ) / (4 * θ) := div_le_div_of_nonneg_right hfloor (by positivity)

/-- A small chain is covered by the noise work term alone. -/
theorem small_chain_rate_bound {A S p q : ℝ}
    (hA : chainPublicThreshold ≤ A) (hS : 0 ≤ S) (hp : 1 < p) (hq : 1 ≤ q)
    (hZ : A * (revealRate 92 S (tailExponent p)) ^ ((q - 1) / q) /
      (48 * oracleSmoothnessBudget) < 2) :
    A + A * S ^ (tailExponent p / q) ≤ smallChainMultiplier * S ^ tailExponent p := by
  have hC : 0 < oracleSmoothnessBudget := by norm_num [oracleSmoothnessBudget]
  have hA0 : 0 ≤ A := le_trans
    (by norm_num [chainPublicThreshold, oracleSmoothnessBudget]) hA
  have hq0 : 0 < q := by linarith
  have hr := tailExponent_pos hp
  have he : 0 ≤ (q - 1) / q := div_nonneg (by linarith) hq0.le
  by_cases hs : S ≤ 92
  · rw [revealRate, if_pos hs, Real.one_rpow, mul_one] at hZ
    have h := (div_lt_iff₀ (by positivity : 0 < 48 * oracleSmoothnessBudget)).mp hZ
    dsimp [chainPublicThreshold] at hA
    nlinarith
  · have hs92 : 92 < S := lt_of_not_ge hs
    have hS0 : 0 < S := by linarith
    have hw0 : 0 ≤ S ^ (tailExponent p / q) := Real.rpow_nonneg hS _
    have hB0 : 0 ≤ S ^ tailExponent p := Real.rpow_nonneg hS _
    have hprod := revealRate_chain_power_identity (r := tailExponent p) hs92 hq
    have hc : 1 ≤ (92 : ℝ) ^ (tailExponent p * ((q - 1) / q)) :=
      Real.one_le_rpow (by norm_num) (mul_nonneg hr.le he)
    have hw : 1 ≤ S ^ (tailExponent p / q) :=
      Real.one_le_rpow (by linarith) (div_nonneg hr.le hq0.le)
    have hFW : S ^ (tailExponent p / q) ≤ S ^ tailExponent p *
        (revealRate 92 S (tailExponent p)) ^ ((q - 1) / q) := by
      rw [hprod]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hc hw0
    have hF1 := hw.trans hFW
    have hAZ : A * (revealRate 92 S (tailExponent p)) ^ ((q - 1) / q) <
        96 * oracleSmoothnessBudget := by
      have h := (div_lt_iff₀ (by positivity : 0 < 48 * oracleSmoothnessBudget)).mp hZ
      nlinarith
    have hmZ := mul_le_mul_of_nonneg_right hAZ.le hB0
    have hm1 := mul_le_mul_of_nonneg_left hF1 hA0
    have hmW := mul_le_mul_of_nonneg_left hFW hA0
    unfold smallChainMultiplier
    nlinarith

end
end HeavyTailedNoise.Fradin
end

-- From HeavyTailedNoise.Lower.Fradin.Theorem31
section
/-! Fradin v2 Theorem 3.1, with an explicit conservative coefficient.
The source protocol and natural pre-response round complexity are preserved.
This theorem has no oracle, progress, or probability premise. -/

namespace HeavyTailedNoise.Fradin
open scoped ENNReal
noncomputable section
set_option autoImplicit false
universe v

theorem theorem31_lower_bound {K : ℕ} (hK : 0 < K)
    {p q L Δ σ ε : ℝ} (hp : 1 < p ∧ p ≤ 2) (hq : 1 ≤ q ∧ q ≤ 2)
    (hL : 0 < L) (hΔ : 0 < Δ) (hε : 0 < ε) (hσ : 0 ≤ σ)
    (hsmall : ε ≤ epsilonFraction * Real.sqrt (L*Δ)) :
    ENNReal.ofReal (publicRateCoefficient p *
      ((σ/ε)^tailExponent p + L*Δ/ε^2 +
        (L*Δ/ε^2)*(σ/ε)^(tailExponent p/q))) ≤
      sourceRoundComplexity.{0, v} K hK p q Δ σ L ε := by
  let A := L*Δ/ε^2
  let S := σ/ε
  let θ := revealParameter 92 S (tailExponent p)
    (by norm_num) (tailExponent_pos hp.1)
  let Z := A * (θ : ℝ)^((q-1)/q) / (48*oracleSmoothnessBudget)
  let R := sourceRoundComplexity.{0, v} K hK p q Δ σ L ε
  have hA : chainPublicThreshold ≤ A := publicA_ge_threshold hL hΔ hε hsmall
  have hA0 : 0 ≤ A := by dsimp [A]; positivity
  have hS : 0 ≤ S := div_nonneg hσ hε.le
  have hθ : 0 < (θ : ℝ) := revealRate_pos (by norm_num : (0 : ℝ) < 92)
  have hTfloor : chainLength L Δ ε θ q = ⌊Z⌋₊ := by
    unfold chainLength
    rw [chain_floor_argument_eq hL hε hθ]
  have hnoiseWork : ENNReal.ofReal (noiseRateCoefficient p*S^tailExponent p) ≤ R := by
    have hn := noiseFamily_sourceRoundComplexity_lower_bound.{v}
      hK hp hq.1 hL hΔ hε hσ (noise_gap_of_public_accuracy hL hΔ hε hsmall)
    apply (ENNReal.ofReal_le_ofReal (noiseRateCoefficient_work_bound hS hp.1)).trans
    exact hn
  have hchainWork (hZ : 2 ≤ Z) :
      ENNReal.ofReal (chainRateCoefficient p*(A+A*S^(tailExponent p/q))) ≤ R := by
    have hb := large_chain_rate_bound hA0 hS hp.1 hq.1 hZ
    have hT : 0 < chainLength L Δ ε θ q := by
      rw [hTfloor]
      exact hb.1
    have hs := physicalChain_sourceRoundComplexity_lower_bound.{v}
      hK hp hq.1 hL hΔ hε hσ hT
    have hr : chainRateCoefficient p*(A+A*S^(tailExponent p/q)) ≤
        (chainLength L Δ ε θ q : ℝ)/(4*(θ : ℝ)) := by
      rw [hTfloor]
      exact hb.2
    exact (ENNReal.ofReal_le_ofReal hr).trans hs
  by_cases hR : R = ⊤
  · change ENNReal.ofReal _ ≤ R
    rw [hR]
    exact le_top
  · apply (ENNReal.ofReal_le_iff_le_toReal hR).2
    change publicRateCoefficient p*(S^tailExponent p+A+A*S^(tailExponent p/q)) ≤ R.toReal
    unfold publicRateCoefficient
    apply combined_rate_of_chain_or_noise (Z := Z) hA0 (Real.rpow_nonneg hS _)
      (Real.rpow_nonneg hS _) (noiseRateCoefficient_pos p) (chainRateCoefficient_pos p)
      (by norm_num [smallChainMultiplier, oracleSmoothnessBudget])
    · exact (ENNReal.ofReal_le_iff_le_toReal hR).1 hnoiseWork
    · intro hz
      exact (ENNReal.ofReal_le_iff_le_toReal hR).1 (hchainWork hz)
    · intro hz
      exact small_chain_rate_bound hA hS hp.1 hq.1 hz

/-- Explicit quantifiers: one accuracy threshold and one positive coefficient
for each p work for all q in [1,2], all batch sizes and all physical parameters. -/
theorem theorem31_constants :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ p : ℝ, (1 < p ∧ p ≤ 2) →
      ∃ cₚ : ℝ, 0 < cₚ ∧
        ∀ (K : ℕ) (hK : 0 < K) (q L Δ σ ε : ℝ),
          (1 ≤ q ∧ q ≤ 2) → 0 < L → 0 < Δ → 0 < ε → 0 ≤ σ →
          ε ≤ c₁ * Real.sqrt (L*Δ) →
          ENNReal.ofReal (cₚ*((σ/ε)^tailExponent p + L*Δ/ε^2 +
            (L*Δ/ε^2)*(σ/ε)^(tailExponent p/q))) ≤
            sourceRoundComplexity.{0, v} K hK p q Δ σ L ε := by
  refine ⟨epsilonFraction, epsilonFraction_pos, ?_⟩
  intro p hp
  refine ⟨publicRateCoefficient p, publicRateCoefficient_pos p, ?_⟩
  intro K hK q L Δ σ ε hq hL hΔ hε hσ hsmall
  exact theorem31_lower_bound hK hp hq hL hΔ hε hσ hsmall

end
end HeavyTailedNoise.Fradin
end

-- From HeavyTailedNoise.Lower.Fradin.Representation
section
/-!
Response-only algorithms from Fradin v2 B.1.3 and the canonical query-record
representation use the same objective, oracle and iid runtime. An algorithm's
own queries are reconstructed from its private seed and past observations.
The reconstruction has no oracle or oracle-seed argument. Equality with the
canonical algorithm is asserted on actual runs, not on unreachable histories.
The first-slot stationarity normalization is the same in both representations.
-/

namespace HeavyTailedNoise.Fradin
open MeasureTheory
noncomputable section
set_option autoImplicit false
universe u v











@[simp] theorem ObservedAlgorithm.toAlgorithm_privateLaw {d K : ℕ} {Private : Type v}
    [MeasurableSpace Private] (B : ObservedAlgorithm d K Private) :
    B.toAlgorithm.privateLaw = B.privateLaw := rfl





theorem observedRun_succ {d K : ℕ} {Seed : Type u} {Private : Type v}
    [MeasurableSpace Seed] [MeasurableSpace Private]
    (O : FirstOrderOracle d Seed) (B : ObservedAlgorithm d K Private)
    (r : Private) (n : ℕ) (seeds : Fin (n+1) → Seed) :
    observedRun O B r (n+1) seeds =
      Fin.snoc (observedRun O B r n (fun i => seeds i.castSucc))
        (fun k => let x := observedNextBatch O B n r (fun i => seeds i.castSucc) k
          (O.value x, O.gradient.response x (seeds (Fin.last n)))) := by
  funext j k
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp [observedRun, observedNextBatch, eraseQueries, runTranscript,
      ObservedAlgorithm.toAlgorithm]
  · simp [observedRun, eraseQueries, runTranscript]

/-- Recover only the algorithm's own query book from r and an observation list. -/
def reconstruct {d K : ℕ} {Private : Type v} [MeasurableSpace Private]
    (A : Algorithm d K Private) (r : Private) :
    (n : ℕ) → ObservationTranscript d K n → Transcript d K n
  | 0, _ => fun j => j.elim0
  | n+1, obs =>
    let h := reconstruct A r n (fun j => obs j.castSucc)
    let x := A.decide n r h
    Fin.snoc h (fun k => (x k, obs (Fin.last n) k))

theorem measurable_reconstruct {d K : ℕ} {Private : Type v}
    [MeasurableSpace Private] (A : Algorithm d K Private) (n : ℕ) :
    Measurable (fun z : Private × ObservationTranscript d K n => reconstruct A z.1 n z.2) := by
  induction n with
  | zero =>
      refine measurable_pi_iff.mpr ?_
      intro j
      exact j.elim0
  | succ n ih =>
      have hp : Measurable (fun z : Private × ObservationTranscript d K (n+1) =>
          (z.1, fun j : Fin n => z.2 j.castSucc)) :=
        measurable_fst.prodMk (measurable_pi_iff.mpr fun j =>
          (measurable_pi_apply j.castSucc).comp measurable_snd)
      have hh := ih.comp hp
      have hx := (A.measurable_decide n).comp (measurable_fst.prodMk hh)
      have hl : Measurable (fun z : Private × ObservationTranscript d K (n+1) =>
          fun k : Fin K =>
            (A.decide n z.1 (reconstruct A z.1 n (fun j => z.2 j.castSucc)) k,
              z.2 (Fin.last n) k)) := by
        refine measurable_pi_iff.mpr fun k => ?_
        exact ((measurable_pi_apply k).comp hx).prodMk
          ((measurable_pi_apply k).comp
            ((measurable_pi_apply (Fin.last n)).comp measurable_snd))
      refine measurable_pi_iff.mpr fun j => ?_
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simpa only [reconstruct, Fin.snoc_last] using hl
      · simpa only [reconstruct, Fin.snoc_castSucc, Function.comp_def] using
          (measurable_pi_apply i).comp hh

theorem eraseQueries_reconstruct {d K : ℕ} {Private : Type v}
    [MeasurableSpace Private] (A : Algorithm d K Private) (r : Private)
    (n : ℕ) (obs : ObservationTranscript d K n) :
    eraseQueries (reconstruct A r n obs) = obs := by
  induction n with
  | zero =>
      funext j
      exact j.elim0
  | succ n ih =>
      funext j k
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp [eraseQueries, reconstruct]
      · simpa only [eraseQueries, reconstruct, Fin.snoc_castSucc] using
          congrFun (congrFun (ih (fun j => obs j.castSucc)) i) k

/-- The reconstruction of a real transcript is exactly that transcript. -/
theorem reconstruct_eraseQueries_run {d K : ℕ} {Seed : Type u} {Private : Type v}
    [MeasurableSpace Seed] [MeasurableSpace Private]
    (O : FirstOrderOracle d Seed) (A : Algorithm d K Private) (r : Private)
    (n : ℕ) (seeds : Fin n → Seed) :
    reconstruct A r n (eraseQueries (runTranscript O A r n seeds)) =
      runTranscript O A r n seeds := by
  induction n with
  | zero => rfl
  | succ n ih =>
      have hobs :
          (fun j : Fin n => eraseQueries (runTranscript O A r (n+1) seeds) j.castSucc) =
            eraseQueries (runTranscript O A r n (fun i => seeds i.castSucc)) := by
        funext j k
        simp only [eraseQueries, runTranscript_prefix]
      change Fin.snoc (α := fun _ : Fin (n+1) => BatchRecord d K)
        (reconstruct A r n (fun j => eraseQueries (runTranscript O A r (n+1) seeds) j.castSucc))
        (fun k =>
          (A.decide n r (reconstruct A r n
            (fun j => eraseQueries (runTranscript O A r (n+1) seeds) j.castSucc)) k,
            eraseQueries (runTranscript O A r (n+1) seeds) (Fin.last n) k)) = _
      rw [hobs, ih]
      funext j k
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp only [Fin.snoc_last, eraseQueries, runTranscript_last, nextBatch]
      · simp only [Fin.snoc_castSucc, runTranscript_prefix]

/-- Response-only simulation of a rich algorithm, using its own reconstruction. -/
def forgetQueries {d K : ℕ} {Private : Type v} [MeasurableSpace Private]
    (A : Algorithm d K Private) : ObservedAlgorithm d K Private where
  privateLaw := A.privateLaw
  private_probability := A.private_probability
  decide := fun n r obs => A.decide n r (reconstruct A r n obs)
  measurable_decide := fun n => (A.measurable_decide n).comp
    (measurable_fst.prodMk (measurable_reconstruct A n))

@[simp] theorem forgetQueries_privateLaw {d K : ℕ} {Private : Type v}
    [MeasurableSpace Private] (A : Algorithm d K Private) :
    (forgetQueries A).privateLaw = A.privateLaw := rfl

/-- Actual query records coincide for every oracle, private value and finite tape. -/
theorem run_forgetQueries_toAlgorithm {d K : ℕ} {Seed : Type u} {Private : Type v}
    [MeasurableSpace Seed] [MeasurableSpace Private]
    (O : FirstOrderOracle d Seed) (A : Algorithm d K Private) (r : Private)
    (n : ℕ) (seeds : Fin n → Seed) :
    runTranscript O (forgetQueries A).toAlgorithm r n seeds =
      runTranscript O A r n seeds := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [runTranscript, ih]
      have hx : (forgetQueries A).toAlgorithm.decide n r
          (runTranscript O A r n (fun i => seeds i.castSucc)) =
            A.decide n r (runTranscript O A r n (fun i => seeds i.castSucc)) := by
        change A.decide n r (reconstruct A r n
          (eraseQueries (runTranscript O A r n (fun i => seeds i.castSucc)))) = _
        rw [reconstruct_eraseQueries_run]
      rw [hx]

theorem nextBatch_forgetQueries_toAlgorithm {d K : ℕ}
    {Seed : Type u} {Private : Type v}
    [MeasurableSpace Seed] [MeasurableSpace Private]
    (O : FirstOrderOracle d Seed) (A : Algorithm d K Private)
    (n : ℕ) (r : Private) (seeds : Fin n → Seed) :
    nextBatch O (forgetQueries A).toAlgorithm n r seeds = nextBatch O A n r seeds := by
  unfold nextBatch
  rw [run_forgetQueries_toAlgorithm]
  change A.decide n r (reconstruct A r n (eraseQueries (runTranscript O A r n seeds))) = _
  rw [reconstruct_eraseQueries_run]

theorem observedRun_forgetQueries {d K : ℕ} {Seed : Type u} {Private : Type v}
    [MeasurableSpace Seed] [MeasurableSpace Private]
    (O : FirstOrderOracle d Seed) (A : Algorithm d K Private) (r : Private)
    (n : ℕ) (seeds : Fin n → Seed) :
    observedRun O (forgetQueries A) r n seeds =
      eraseQueries (runTranscript O A r n seeds) := by
  unfold observedRun
  rw [run_forgetQueries_toAlgorithm]





theorem observedZeroRespectingOn_iff {d K : ℕ} {Seed : Type u} {Private : Type v}
    [MeasurableSpace Seed] [MeasurableSpace Private]
    (O : FirstOrderOracle d Seed) (B : ObservedAlgorithm d K Private) :
    ObservedZeroRespectingOn O B ↔ ZeroRespectingOn O B.toAlgorithm := Iff.rfl

theorem observedZeroRespecting_iff {d K : ℕ} {Private : Type v}
    [MeasurableSpace Private] (B : ObservedAlgorithm d K Private) :
    ObservedZeroRespecting.{u, v} B ↔ ZeroRespecting.{u, v} B.toAlgorithm := Iff.rfl

theorem zeroRespectingOn_forgetQueries_toAlgorithm_iff {d K : ℕ}
    {Seed : Type u} {Private : Type v}
    [MeasurableSpace Seed] [MeasurableSpace Private]
    (O : FirstOrderOracle d Seed) (A : Algorithm d K Private) :
    ZeroRespectingOn O (forgetQueries A).toAlgorithm ↔ ZeroRespectingOn O A := by
  simp only [ZeroRespectingOn, ObservedAlgorithm.toAlgorithm_privateLaw,
    forgetQueries_privateLaw, nextBatch_forgetQueries_toAlgorithm, run_forgetQueries_toAlgorithm]

theorem observedZeroRespecting_forgetQueries_iff {d K : ℕ} {Private : Type v}
    [MeasurableSpace Private] (A : Algorithm d K Private) :
    ObservedZeroRespecting.{u, v} (forgetQueries A) ↔ ZeroRespecting.{u, v} A := by
  rw [observedZeroRespecting_iff]
  constructor
  · intro h Seed m
    letI := m
    intro O hO
    exact (zeroRespectingOn_forgetQueries_toAlgorithm_iff O A).mp (h Seed m O hO)
  · intro h Seed m
    letI := m
    intro O hO
    exact (zeroRespectingOn_forgetQueries_toAlgorithm_iff O A).mpr (h Seed m O hO)



theorem observedSlotRisk_eq {d K : ℕ} {Seed : Type u} {Private : Type v}
    [MeasurableSpace Seed] [MeasurableSpace Private]
    {p q Δ σ L : ℝ} (I : Admissible d Seed p q Δ σ L)
    (B : ObservedAlgorithm d K Private) (n : ℕ) (k : Fin K) :
    observedSlotRisk I B n k = slotRisk I B.toAlgorithm n k := rfl

theorem slotRisk_forgetQueries_toAlgorithm {d K : ℕ}
    {Seed : Type u} {Private : Type v}
    [MeasurableSpace Seed] [MeasurableSpace Private]
    {p q Δ σ L : ℝ} (I : Admissible d Seed p q Δ σ L)
    (A : Algorithm d K Private) (n : ℕ) (k : Fin K) :
    slotRisk I (forgetQueries A).toAlgorithm n k = slotRisk I A n k := by
  change (∫⁻ z : Private × (Fin n → Seed),
    ENNReal.ofReal ‖I.objective.grad
      (nextBatch (FirstOrderOracle.ofAdmissible I) (forgetQueries A).toAlgorithm n z.1 z.2 k)‖
    ∂A.privateLaw.prod (freshSeedLaw I.oracle n)) = _
  simp only [nextBatch_forgetQueries_toAlgorithm, slotRisk]



theorem observedRoundInfimum_eq {d K : ℕ} {Seed : Type u} {Private : Type v}
    [MeasurableSpace Seed] [MeasurableSpace Private]
    {p q Δ σ L : ℝ} (I : Admissible d Seed p q Δ σ L)
    (B : ObservedAlgorithm d K Private) (ε : ℝ) (k : Fin K) :
    observedRoundInfimum I B ε k = roundInfimum I B.toAlgorithm ε k := rfl

theorem roundInfimum_forgetQueries_toAlgorithm {d K : ℕ}
    {Seed : Type u} {Private : Type v}
    [MeasurableSpace Seed] [MeasurableSpace Private]
    {p q Δ σ L : ℝ} (I : Admissible d Seed p q Δ σ L)
    (A : Algorithm d K Private) (ε : ℝ) (k : Fin K) :
    roundInfimum I (forgetQueries A).toAlgorithm ε k = roundInfimum I A ε k := by
  simp only [roundInfimum, slotRisk_forgetQueries_toAlgorithm]



theorem instanceRoundComplexity_le_observed {d K : ℕ}
    {Seed : Type u} [MeasurableSpace Seed]
    {p q Δ σ L ε : ℝ} (I : Admissible d Seed p q Δ σ L) (k : Fin K) :
    instanceRoundComplexity.{u, v} I ε k ≤ observedInstanceRoundComplexity.{u, v} I ε k := by
  unfold observedInstanceRoundComplexity
  refine le_iInf fun Private => le_iInf fun m => ?_
  letI := m
  refine le_iInf fun B => le_iInf fun hB => ?_
  rw [observedRoundInfimum_eq]
  unfold instanceRoundComplexity
  exact iInf_le_of_le Private <| iInf_le_of_le m <| iInf_le_of_le B.toAlgorithm <|
    iInf_le_of_le ((observedZeroRespecting_iff B).mp hB) le_rfl

theorem observedInstanceRoundComplexity_le {d K : ℕ}
    {Seed : Type u} [MeasurableSpace Seed]
    {p q Δ σ L ε : ℝ} (I : Admissible d Seed p q Δ σ L) (k : Fin K) :
    observedInstanceRoundComplexity.{u, v} I ε k ≤ instanceRoundComplexity.{u, v} I ε k := by
  unfold instanceRoundComplexity
  refine le_iInf fun Private => le_iInf fun m => ?_
  letI := m
  refine le_iInf fun A => le_iInf fun hA => ?_
  have hb : ObservedZeroRespecting.{u, v} (forgetQueries A) :=
    (observedZeroRespecting_forgetQueries_iff A).mpr hA
  have hle : observedInstanceRoundComplexity.{u, v} I ε k ≤
      observedRoundInfimum I (forgetQueries A) ε k := by
    unfold observedInstanceRoundComplexity
    exact iInf_le_of_le Private <| iInf_le_of_le m <| iInf_le_of_le (forgetQueries A) <|
      iInf_le_of_le hb le_rfl
  rw [observedRoundInfimum_eq, roundInfimum_forgetQueries_toAlgorithm] at hle
  exact hle

theorem observedInstanceRoundComplexity_eq {d K : ℕ}
    {Seed : Type u} [MeasurableSpace Seed]
    {p q Δ σ L ε : ℝ} (I : Admissible d Seed p q Δ σ L) (k : Fin K) :
    observedInstanceRoundComplexity.{u, v} I ε k = instanceRoundComplexity.{u, v} I ε k :=
  le_antisymm (observedInstanceRoundComplexity_le I k) (instanceRoundComplexity_le_observed I k)





/-- Same natural rounds, same stationarity slot, same sup/inf order and value. -/
theorem observedSourceRoundComplexity_eq (K : ℕ) (hK : 0 < K)
    (p q Δ σ L ε : ℝ) :
    observedSourceRoundComplexity.{u, v} K hK p q Δ σ L ε =
      sourceRoundComplexity.{u, v} K hK p q Δ σ L ε := by
  unfold observedSourceRoundComplexity sourceRoundComplexity
    observedObjectiveRoundComplexity objectiveRoundComplexity
  simp only [observedInstanceRoundComplexity_eq]

end
end HeavyTailedNoise.Fradin
end

-- From HeavyTailedNoise.Lower.Fradin.OriginalTheorem31
section
/-! Public Theorem 3.1 entry on the original response-only algorithm domain.
The source's batched gradient expression is normalized to the first queried
slot; no extra observation or query history is supplied to these algorithms. -/

namespace HeavyTailedNoise.Fradin
open scoped ENNReal
noncomputable section
set_option autoImplicit false
universe v

theorem original_theorem31_lower_bound {K : ℕ} (hK : 0 < K)
    {p q L Δ σ ε : ℝ} (hp : 1 < p ∧ p ≤ 2) (hq : 1 ≤ q ∧ q ≤ 2)
    (hL : 0 < L) (hΔ : 0 < Δ) (hε : 0 < ε) (hσ : 0 ≤ σ)
    (hsmall : ε ≤ epsilonFraction * Real.sqrt (L*Δ)) :
    ENNReal.ofReal (publicRateCoefficient p *
      ((σ/ε)^tailExponent p + L*Δ/ε^2 +
        (L*Δ/ε^2)*(σ/ε)^(tailExponent p/q))) ≤
      observedSourceRoundComplexity.{0, v} K hK p q Δ σ L ε := by
  rw [observedSourceRoundComplexity_eq]
  exact theorem31_lower_bound hK hp hq hL hΔ hε hσ hsmall



end
end HeavyTailedNoise.Fradin
end

open HeavyTailedNoise.Fradin
open scoped ENNReal
noncomputable section
universe v

theorem solution :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ p : ℝ, (1 < p ∧ p ≤ 2) →
      ∃ cₚ : ℝ, 0 < cₚ ∧
        ∀ (K : ℕ) (hK : 0 < K) (q L Δ σ ε : ℝ),
          (1 ≤ q ∧ q ≤ 2) → 0 < L → 0 < Δ → 0 < ε → 0 ≤ σ →
          ε ≤ c₁ * Real.sqrt (L*Δ) →
          ENNReal.ofReal (cₚ*((σ/ε)^tailExponent p + L*Δ/ε^2 +
            (L*Δ/ε^2)*(σ/ε)^(tailExponent p/q))) ≤
            observedSourceRoundComplexity.{0, v} K hK p q Δ σ L ε := by
  refine ⟨epsilonFraction, epsilonFraction_pos, ?_⟩
  intro p hp
  refine ⟨publicRateCoefficient p, publicRateCoefficient_pos p, ?_⟩
  intro K hK q L Δ σ ε hq hL hΔ hε hσ hsmall
  exact original_theorem31_lower_bound hK hp hq hL hΔ hε hσ hsmall

end
