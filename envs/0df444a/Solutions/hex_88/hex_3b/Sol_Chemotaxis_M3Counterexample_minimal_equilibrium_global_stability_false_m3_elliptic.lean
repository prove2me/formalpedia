-- Prove2me | solution 1 for Chemotaxis.M3Counterexample.minimal_equilibrium_global_stability_false_m3_elliptic
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T05:58:44.258779+00:00
-- url     : https://prove2.me/submissions/de688b53-666b-403d-a726-1c5d8221da9b

import Definitions.hex_8c.hex_e5.Def_Chemotaxis_Paper2_IntervalDomainResolverStrictPos
import Definitions.hex_b2.hex_d8.Def_Chemotaxis_Paper2_IntervalPicardIterateRestart
import Definitions.hex_a0.hex_b8.Def_Chemotaxis_Paper3_MinimalSteadyWACounterexample
import Definitions.hex_97.hex_be.Def_Chemotaxis_Paper3_MinimalSteadyWACounterexample_part2
import Definitions.hex_37.hex_f4.Def_Chemotaxis_Paper3_MinimalSteadyWAPopulationEquation
import Definitions.hex_d9.hex_7a.Def_Chemotaxis_Wiener_WeightedL1CosineConversion
import Mathlib
import Theorems.hex_50.hex_a8.Thm_Chemotaxis_M3Counterexample_minimalSensitivityFirstJet_eq_zero
import Theorems.hex_f5.hex_a5.Thm_Chemotaxis_M3Counterexample_minimalSensitivitySecondJet_neg

set_option maxSynthPendingDepth 3

section
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace Chemotaxis.CosineParsevalTransfer
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- On the doubled circle, the paired Fourier characters are exactly the
unit-interval cosine mode.  This is the pointwise algebraic kernel used to turn
even Fourier coefficients into cosine coefficients. -/
theorem unitIntervalCosine_eq_fourier_pair (n : ℕ) (x : ℝ) :
    ((Real.cos ((n : ℝ) * Real.pi * x) : ℂ)) =
      (1 / 2 : ℂ) *
        (fourier (T := (2 : ℝ)) (n : ℤ) (x : AddCircle (2 : ℝ)) +
          fourier (T := (2 : ℝ)) (-(n : ℤ)) (x : AddCircle (2 : ℝ))) := by
  let θ : ℂ := ((n : ℝ) * Real.pi * x : ℝ)
  have hpos :
      fourier (T := (2 : ℝ)) (n : ℤ) (x : AddCircle (2 : ℝ)) =
        Complex.exp (θ * Complex.I) := by
    rw [fourier_coe_apply]
    congr 1
    dsimp [θ]
    norm_num
    ring
  have hneg :
      fourier (T := (2 : ℝ)) (-(n : ℤ)) (x : AddCircle (2 : ℝ)) =
        Complex.exp (-θ * Complex.I) := by
    rw [fourier_coe_apply]
    congr 1
    dsimp [θ]
    norm_num
    ring
  rw [hpos, hneg, ← Complex.two_cos]
  rw [← Complex.ofReal_cos]
  ring
end Chemotaxis.CosineParsevalTransfer
end
end

section
open scoped BigOperators
namespace Chemotaxis.Wiener
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Evenness: `ofCosineCoeffs c (-n) = ofCosineCoeffs c n`. -/
theorem ofCosineCoeffs_neg (c : ℕ → ℝ) (n : ℤ) :
    ofCosineCoeffs c (-n) = ofCosineCoeffs c n := by
  unfold ofCosineCoeffs
  by_cases h : n = 0
  · simp [h]
  · simp only [neg_eq_zero, h, if_false, Int.natAbs_neg]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Reality: every coefficient has zero imaginary part. -/
theorem ofCosineCoeffs_im (c : ℕ → ℝ) (n : ℤ) :
    (ofCosineCoeffs c n).im = 0 := by
  unfold ofCosineCoeffs
  by_cases h : n = 0 <;> simp [h]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The norm of a coefficient: `if n = 0 then |c 0| else |c_{|n|}|/2`. -/
theorem norm_ofCosineCoeffs (c : ℕ → ℝ) (n : ℤ) :
    ‖ofCosineCoeffs c n‖ = if n = 0 then |c 0| else |c n.natAbs| / 2 := by
  unfold ofCosineCoeffs
  by_cases h : n = 0
  · simp [h, Complex.norm_real]
  · rw [if_neg h, if_neg h, norm_div, Complex.norm_real, Real.norm_eq_abs]
    norm_num
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The weighted ℓ¹ summand for `ofCosineCoeffs`. -/
 noncomputable def wterm (r : ℕ) (c : ℕ → ℝ) (n : ℤ) : ℝ :=
  wWeight r n * ‖ofCosineCoeffs c n‖
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The target (cosine-side) summand. -/
 def cterm (r : ℕ) (c : ℕ → ℝ) (k : ℕ) : ℝ := (1 + (k : ℝ)) ^ r * |c k|
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- On the positive half, the weighted summand is half the cosine summand at `k+1`. -/
 theorem wterm_succ (r : ℕ) (c : ℕ → ℝ) (m : ℕ) :
    wterm r c ((m : ℤ) + 1) = cterm r c (m + 1) / 2 := by
  unfold wterm cterm wWeight
  rw [norm_ofCosineCoeffs (n := ((m : ℤ) + 1))]
  have hne : ((m : ℤ) + 1) ≠ 0 := by omega
  rw [if_neg hne]
  have hcast : |(((m : ℤ) + 1 : ℤ) : ℝ)| = 1 + (m : ℝ) := by
    push_cast; rw [abs_of_nonneg (by positivity)]; ring
  have hnat : ((m : ℤ) + 1).natAbs = m + 1 := by omega
  rw [hcast, hnat]; push_cast; ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- On the negative half, the weighted summand is also half the cosine summand at `k+1`. -/
 theorem wterm_neg_succ (r : ℕ) (c : ℕ → ℝ) (m : ℕ) :
    wterm r c (-((m : ℤ) + 1)) = cterm r c (m + 1) / 2 := by
  unfold wterm cterm wWeight
  rw [ofCosineCoeffs_neg, norm_ofCosineCoeffs (n := ((m : ℤ) + 1))]
  have hne : ((m : ℤ) + 1) ≠ 0 := by omega
  rw [if_neg hne]
  have hcast : |((-((m : ℤ) + 1) : ℤ) : ℝ)| = 1 + (m : ℝ) := by
    push_cast; rw [abs_neg, abs_of_nonneg (by positivity)]; ring
  have hnat : ((m : ℤ) + 1).natAbs = m + 1 := by omega
  rw [hcast, hnat]; push_cast; ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Summability of the cosine summand at shifted index `k+1`. -/
 theorem summable_cterm_succ {r : ℕ} {c : ℕ → ℝ}
    (hc : Summable (cterm r c)) : Summable (fun m : ℕ => cterm r c (m + 1)) :=
  (summable_nat_add_iff 1).2 hc
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Membership of the embedded coefficients in the weighted ℓ¹ space. -/
theorem memW_ofCosineCoeffs {r : ℕ} {c : ℕ → ℝ}
    (hc : Summable (fun k : ℕ => (1 + (k : ℝ)) ^ r * |c k|)) :
    MemW r (ofCosineCoeffs c) := by
  have hc' : Summable (cterm r c) := hc
  have hpos : Summable (fun m : ℕ => wterm r c ((m : ℤ) + 1)) :=
    ((summable_cterm_succ hc').div_const 2).congr (fun m => (wterm_succ r c m).symm)
  have hneg : Summable (fun m : ℕ => wterm r c (-((m : ℤ) + 1))) :=
    ((summable_cterm_succ hc').div_const 2).congr (fun m => (wterm_neg_succ r c m).symm)
  exact (hpos.of_add_one_of_neg_add_one hneg)
end Chemotaxis.Wiener
end

section
open scoped BigOperators
open MeasureTheory
noncomputable section
namespace Chemotaxis.Wiener
namespace WA
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The synthesis bound, restated for the CLM. -/
theorem evalLin_norm_le (a : WA 0) : ‖evalLin a‖ ≤ ‖a‖ := by
  simpa using evalFun_norm_le a
end WA
end Chemotaxis.Wiener
end
end

section
open scoped BigOperators
open MeasureTheory
noncomputable section
namespace Chemotaxis.Wiener
namespace WA
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- On `AddCircle 2`, the synthesis term at a real point: `fourier n ↑x = exp((iπn)·x)`.
Here `T = 2`, so `2π·I·n·x / 2 = (I·π·n)·x`. -/
theorem fourier_two_coe (n : ℤ) (x : ℝ) :
    (fourier n (x : Circ) : ℂ) = Complex.exp ((Complex.I * Real.pi * (n : ℂ)) * (x : ℂ)) := by
  rw [fourier_coe_apply]
  congr 1
  push_cast
  ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The single inner linear map `y ↦ (iπn)·y` has derivative `iπn` at every real `x`. -/
theorem hasDerivAt_iPiN_mul (n : ℤ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => (Complex.I * Real.pi * (n : ℂ)) * (y : ℂ))
      (Complex.I * Real.pi * (n : ℂ)) x := by
  have hC : HasDerivAt (fun w : ℂ => (Complex.I * Real.pi * (n : ℂ)) * w)
      (Complex.I * Real.pi * (n : ℂ)) (x : ℂ) := by
    simpa using (hasDerivAt_id (x : ℂ)).const_mul (Complex.I * Real.pi * (n : ℂ))
  simpa using hC.comp_ofReal
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- **Per-mode derivative.**  `y ↦ a_n · exp((iπn)·y)` has derivative
`a_n · (iπn · exp((iπn)·y))` at every real `y`. -/
theorem evalMode_hasDerivAt (c : ℂ) (n : ℤ) (y : ℝ) :
    HasDerivAt (fun z : ℝ => c * Complex.exp ((Complex.I * Real.pi * (n : ℂ)) * (z : ℂ)))
      (c * ((Complex.I * Real.pi * (n : ℂ)) *
        Complex.exp ((Complex.I * Real.pi * (n : ℂ)) * (y : ℂ)))) y := by
  have hexp := (hasDerivAt_iPiN_mul n y).cexp
  have h := hexp.const_mul c
  convert h using 1 <;> (try rfl)
  ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The real-lift Wiener synthesis is the pointwise exponential series:
`evalC a ↑x = ∑' n, a_n · exp((iπn)·x)`. -/
theorem evalC_coe_eq_tsum (a : WA 0) (x : ℝ) :
    (evalC a (x : Circ) : ℂ)
      = ∑' n : ℤ, a.toFun n * Complex.exp ((Complex.I * Real.pi * (n : ℂ)) * (x : ℂ)) := by
  have hmap := (ContinuousMap.evalCLM ℂ (x : Circ)).map_tsum (summable_evalTerm a)
  rw [evalC_apply, evalLin_apply, evalFun]
  rw [show (∑' n : ℤ, evalTerm a n) (x : Circ)
      = (ContinuousMap.evalCLM ℂ (x : Circ)) (∑' n : ℤ, evalTerm a n) from rfl, hmap]
  refine tsum_congr (fun n => ?_)
  rw [ContinuousMap.evalCLM_apply, evalTerm, ContinuousMap.smul_apply, smul_eq_mul,
    fourier_two_coe]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- `‖wDeriv a n‖ = π·|n|·‖a n‖`. -/
theorem norm_wDeriv (a : ℤ → ℂ) (n : ℤ) :
    ‖wDeriv a n‖ = (Real.pi * |(n : ℝ)|) * ‖a n‖ := by
  rw [wDeriv, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul]
  have hpi : ‖(Real.pi : ℂ)‖ = Real.pi := by
    rw [Complex.norm_real, Real.norm_of_nonneg Real.pi_nonneg]
  rw [hpi, Complex.norm_intCast]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- **The derivative-series majorant is summable.**  For `a : WA (r+1)`, the
sequence `n ↦ ‖a_n‖·(π|n|)` is summable: it is the absolute (`MemW 0`) norm series
of the derivative `wD a`. -/
theorem summable_gradMajorant {r : ℕ} (a : WA (r + 1)) :
    Summable (fun n : ℤ => ‖a.toFun n‖ * (Real.pi * |(n : ℝ)|)) := by
  have hmem : MemW 0 (wDeriv a.toFun) := mem0 (wD a)
  rw [MemW] at hmem
  refine hmem.congr (fun n => ?_)
  rw [wWeight]; simp only [pow_zero, one_mul]
  rw [norm_wDeriv]; ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- **The eval/derivative commutation (`HasDerivAt` form).**
The spatial derivative of the real-lift Wiener synthesis of `a : WA (r+1)` equals
the synthesis of the derivative-operator output `wD a : WA r`. -/
theorem evalC_hasDerivAt_wD {r : ℕ} (a : WA (r + 1)) (x : ℝ) :
    HasDerivAt (fun y : ℝ => (evalC (toZero a) (y : Circ) : ℂ))
      (evalC (toZero (wD a)) (x : Circ)) x := by
  set u : ℤ → ℝ := fun n => ‖a.toFun n‖ * (Real.pi * |(n : ℝ)|) with hu
  have hmaj : Summable u := summable_gradMajorant a
  -- value series at `y₀ = 0` is summable (`incl0 a ∈ WA 0`).
  have hval : Summable (fun n : ℤ =>
      a.toFun n * Complex.exp ((Complex.I * Real.pi * (n : ℂ)) * ((0 : ℝ) : ℂ))) := by
    have h0 : MemW 0 (a.toFun) := mem0 a
    rw [MemW] at h0
    refine Summable.of_norm ?_
    refine h0.congr (fun n => ?_)
    rw [wWeight]; simp only [pow_zero, one_mul]
    rw [norm_mul]
    have : Complex.exp ((Complex.I * Real.pi * (n : ℂ)) * ((0 : ℝ) : ℂ)) = 1 := by
      simp
    rw [this, norm_one, mul_one]
  -- the M-test.
  have hkey := hasDerivAt_tsum (𝕜 := ℝ) (F := ℂ) (u := u)
    (g := fun n z => a.toFun n * Complex.exp ((Complex.I * Real.pi * (n : ℂ)) * (z : ℂ)))
    (g' := fun n z => a.toFun n *
      ((Complex.I * Real.pi * (n : ℂ)) *
        Complex.exp ((Complex.I * Real.pi * (n : ℂ)) * (z : ℂ))))
    hmaj
    (fun n z => evalMode_hasDerivAt (a.toFun n) n z)
    (fun n z => by
      rw [hu]
      rw [norm_mul, norm_mul]
      have hexp : ‖Complex.exp ((Complex.I * Real.pi * (n : ℂ)) * (z : ℂ))‖ = 1 := by
        rw [Complex.norm_exp]
        have : ((Complex.I * Real.pi * (n : ℂ)) * (z : ℂ)).re = 0 := by
          simp [Complex.mul_re, Complex.I_re, Complex.I_im]
        rw [this, Real.exp_zero]
      rw [hexp, mul_one]
      have hiPiN : ‖Complex.I * Real.pi * (n : ℂ)‖ = Real.pi * |(n : ℝ)| := by
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
        have hpi : ‖(Real.pi : ℂ)‖ = Real.pi := by
          rw [Complex.norm_real, Real.norm_of_nonneg Real.pi_nonneg]
        rw [hpi, Complex.norm_intCast]
      rw [hiPiN])
    hval x
  -- rewrite both sides into the synthesis form.
  have hfun : (fun y : ℝ => (evalC (toZero a) (y : Circ) : ℂ))
      = fun z : ℝ => ∑' n : ℤ,
          a.toFun n * Complex.exp ((Complex.I * Real.pi * (n : ℂ)) * (z : ℂ)) := by
    funext y
    rw [evalC_coe_eq_tsum (toZero a) y, toZero_toFun]
  rw [hfun]
  have hderiv : (evalC (toZero (wD a)) (x : Circ) : ℂ)
      = ∑' n : ℤ, a.toFun n *
          ((Complex.I * Real.pi * (n : ℂ)) *
            Complex.exp ((Complex.I * Real.pi * (n : ℂ)) * (x : ℂ))) := by
    rw [evalC_coe_eq_tsum (toZero (wD a)) x, toZero_toFun, wD_toFun]
    refine tsum_congr (fun n => ?_)
    rw [wDeriv]; ring
  rw [hderiv]
  exact hkey
end WA
end Chemotaxis.Wiener
end
end

section
open scoped BigOperators
open Chemotaxis.Wiener Chemotaxis.CosineSpectrum Chemotaxis.CosineParsevalTransfer
open Chemotaxis.IntervalNeumannFullKernel Chemotaxis.IntervalDomain
noncomputable section
namespace Chemotaxis.Wiener.EWA
variable {T : ℝ}
attribute [-instance] Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem evalC_ofCosineCoeffs_all (c : ℕ → ℝ) (hc : Summable (fun k => |c k|)) (x : ℝ) :
    WA.evalC (⟨ofCosineCoeffs c, memW_ofCosineCoeffs (r := 0) (by simpa using hc)⟩ : WA 0)
        (x : AddCircle (2 : ℝ))
      = ((∑' k : ℕ, c k * cosineMode k x : ℝ) : ℂ) := by
  set a : WA 0 := ⟨ofCosineCoeffs c, memW_ofCosineCoeffs (r := 0) (by simpa using hc)⟩ with ha
  set g : ℤ → ℂ := fun n => (ofCosineCoeffs c n) • fourier (T := (2:ℝ)) n
      (x : AddCircle (2:ℝ)) with hg
  have hLHS : WA.evalC a (x : AddCircle (2:ℝ)) = ∑' n : ℤ, g n := by
    rw [WA.evalC_apply, WA.evalLin_apply, WA.evalFun,
      ← ContinuousMap.tsum_apply (WA.summable_evalTerm a)]
    exact tsum_congr (fun n => rfl)
  rw [hLHS]
  have hgsum : Summable g := by
    apply Summable.of_norm
    refine (WA.summable_norm_toFun a).of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
    calc ‖g n‖ = ‖(WA.evalTerm a n) (x : AddCircle (2:ℝ))‖ := rfl
      _ ≤ ‖WA.evalTerm a n‖ := (WA.evalTerm a n).norm_coe_le_norm _
      _ = ‖a.toFun n‖ := WA.norm_evalTerm a n
  have hipos : Function.Injective (fun m : ℕ => (m:ℤ)+1) := by
    intro p q hpq; simpa using hpq
  have hineg : Function.Injective (fun m : ℕ => -((m:ℤ)+1)) := by
    intro p q hpq; simp only [neg_inj, add_left_inj] at hpq; exact_mod_cast hpq
  have hpos : Summable (fun m : ℕ => g ((m:ℤ)+1)) := hgsum.comp_injective hipos
  have hneg : Summable (fun m : ℕ => g (-((m:ℤ)+1))) := hgsum.comp_injective hineg
  have hsplit : (∑' n : ℤ, g n)
      = (∑' m : ℕ, g ((m:ℤ)+1)) + g 0 + ∑' m : ℕ, g (-((m:ℤ)+1)) := by
    have := tsum_of_add_one_of_neg_add_one hpos hneg
    simpa using this
  rw [hsplit]
  -- collapse each ±(m+1) pair to a cos term via the (unrestricted) bridge
  have hpair : ∀ m : ℕ, g ((m:ℤ)+1) + g (-((m:ℤ)+1))
      = ((c (m+1) : ℝ) : ℂ) * cosineMode (m+1) x := by
    intro m
    have hval : ofCosineCoeffs c ((m:ℤ)+1) = ((c (m+1) : ℝ) / 2 : ℂ) := by
      unfold ofCosineCoeffs; rw [if_neg (by omega)]
      have : ((m:ℤ)+1).natAbs = m+1 := by omega
      rw [this]
    have hbridge := unitIntervalCosine_eq_fourier_pair (m+1) x
    have hcast : ((m:ℤ)+1 : ℤ) = ((m+1 : ℕ) : ℤ) := by push_cast; ring
    change (ofCosineCoeffs c ((m:ℤ)+1)) • fourier (T := (2:ℝ)) ((m:ℤ)+1)
            (x : AddCircle (2:ℝ))
        + (ofCosineCoeffs c (-((m:ℤ)+1))) • fourier (T := (2:ℝ)) (-((m:ℤ)+1))
            (x : AddCircle (2:ℝ))
        = ((c (m+1) : ℝ) : ℂ) * cosineMode (m+1) x
    rw [ofCosineCoeffs_neg, hval, smul_eq_mul, smul_eq_mul, cosineMode, hcast, hbridge]
    push_cast; ring
  have hpairsum : (∑' m : ℕ, g ((m:ℤ)+1)) + ∑' m : ℕ, g (-((m:ℤ)+1))
      = ∑' m : ℕ, ((c (m+1) : ℝ) : ℂ) * cosineMode (m+1) x := by
    rw [← hpos.tsum_add hneg]; exact tsum_congr hpair
  have hg0 : g 0 = ((c 0 : ℝ) : ℂ) * cosineMode 0 x := by
    simp only [hg, smul_eq_mul]
    have : ofCosineCoeffs c 0 = (c 0 : ℂ) := by unfold ofCosineCoeffs; rw [if_pos rfl]
    rw [this, cosineMode]; simp
  rw [show (∑' m : ℕ, g ((m:ℤ)+1)) + g 0 + ∑' m : ℕ, g (-((m:ℤ)+1))
        = ((∑' m : ℕ, g ((m:ℤ)+1)) + ∑' m : ℕ, g (-((m:ℤ)+1))) + g 0 by ring,
      hpairsum, hg0]
  have hcs : Summable (fun k : ℕ => ((c k : ℝ) : ℂ) * cosineMode k x) := by
    apply Summable.of_norm
    refine (hc.mul_right 1).of_nonneg_of_le (fun k => norm_nonneg _) (fun k => ?_)
    rw [norm_mul, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have hcos : ‖((cosineMode k x : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, cosineMode]; exact Real.abs_cos_le_one _
    calc |c k| * ‖((cosineMode k x : ℝ) : ℂ)‖ ≤ |c k| * 1 :=
          mul_le_mul_of_nonneg_left hcos (abs_nonneg _)
      _ = |c k| := by ring
  have hRHS : ((∑' k : ℕ, c k * cosineMode k x : ℝ) : ℂ)
      = ∑' k : ℕ, ((c k : ℝ) : ℂ) * cosineMode k x := by
    rw [Complex.ofReal_tsum]; exact tsum_congr (fun k => by push_cast; ring)
  rw [hRHS, hcs.tsum_eq_zero_add]; ring
end Chemotaxis.Wiener.EWA
end
end

section
open scoped BigOperators
open Chemotaxis.Wiener
noncomputable section
namespace Chemotaxis.Wiener.EWA
variable {T : ℝ}
attribute [-instance] Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- `(ofCosineCoeffs c n)` is real: its real part is its own value as a real number.
At `0` it is `c 0`, off `0` it is `c_{|n|}/2`. -/
theorem re_ofCosineCoeffs (c : ℕ → ℝ) (n : ℤ) :
    (ofCosineCoeffs c n).re = if n = 0 then c 0 else c n.natAbs / 2 := by
  unfold ofCosineCoeffs
  by_cases h : n = 0
  · simp [h]
  · simp [h, Complex.ofReal_re]
end Chemotaxis.Wiener.EWA
end
end

section
noncomputable section
namespace Chemotaxis.M3Counterexample
open Chemotaxis.Wiener
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem blownResidual_base :
    blownResidual blownBase = 0 := by
  rw [blownResidual, blownProfile_base]
  change
    firstModeMeanZero 2 -
        branchSensitivityCLM blownBase •
          inverseDerivativeCLM (blownFlux blownBase) =
      0
  have hflux :
      blownFlux blownBase =
        (1 / 2 : ℝ) •
          branchDerivResolverCLM (firstModeMeanZero 2) := by
    rw [blownFlux_eq_raw]
    apply Subtype.ext
    rw [blownRawFluxOddImag_coe]
    change
      blownMobility blownBase *
          (branchDerivResolverCLM (blownProfile blownBase)).1 =
        (((1 / 2 : ℝ) : ℂ) •
          (branchDerivResolverCLM (firstModeMeanZero 2)).1)
    rw [blownMobility, blownPopulation_base, one_pow,
      blownDenominator_base, ringInverse_two_smul_one, one_mul,
      blownProfile_base]
    change
      (((1 / 2 : ℝ) : ℂ) • (1 : WA 2)) *
          (branchDerivResolverCLM (firstModeMeanZero 2)).1 =
        (((1 / 2 : ℝ) : ℂ) •
          (branchDerivResolverCLM (firstModeMeanZero 2)).1)
    rw [smul_mul_assoc, one_mul]
  rw [hflux, map_smul, inverseDerivative_firstModeDerivResolver]
  simp only [blownBase]
  change
    firstModeMeanZero 2 -
        minimalChiLin •
          ((1 / 2 : ℝ) •
            ((1 / (1 + Real.pi ^ 2) : ℝ) •
              firstModeMeanZero 2)) =
      0
  rw [← mul_smul, ← mul_smul]
  have hden : 1 + Real.pi ^ 2 ≠ 0 := by positivity
  unfold minimalChiLin
  field_simp
  simp
end Chemotaxis.M3Counterexample
end
end

section
noncomputable section
namespace Chemotaxis.M3Counterexample
open scoped Topology
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem eventually_blownResidual_minimalSteadyImplicitBranch :
    ∀ᶠ a in 𝓝 (0 : ℝ),
      blownResidual (a, minimalSteadyImplicitBranch a) = 0 := by
  have h :=
    @ContDiffAt.eventually_apply_implicitFunction
      ℝ inferInstance
      ℝ inferInstance inferInstance inferInstance
      BranchImplicit branchImplicitNormedAddCommGroup
        branchImplicitNormedSpace branchImplicitCompleteSpace
      BranchSpace BranchSpace.normedAddCommGroup
        BranchSpace.normedSpace (meanZeroEvenRealWACompleteSpace 2)
      blownBase blownResidual 3
      blownResidual_contDiffAt (by norm_num)
      blownResidual_partial_isInvertible
  have hsimpa := h
  first
    | exact hsimpa
    | (have hsimpa := hsimpa; simp only [blownResidual_base] at hsimpa ⊢; exact hsimpa)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem minimalSteadyImplicitBranch_contDiffAt :
    @ContDiffAt
      ℝ inferInstance
      ℝ inferInstance inferInstance
      BranchImplicit branchImplicitNormedAddCommGroup
        branchImplicitNormedSpace
      3 minimalSteadyImplicitBranch 0 := by
  exact
    @ContDiffAt.contDiffAt_implicitFunction
      ℝ inferInstance
      ℝ inferInstance inferInstance inferInstance
      BranchImplicit branchImplicitNormedAddCommGroup
        branchImplicitNormedSpace branchImplicitCompleteSpace
      BranchSpace BranchSpace.normedAddCommGroup
        BranchSpace.normedSpace (meanZeroEvenRealWACompleteSpace 2)
      blownBase blownResidual 3
      blownResidual_contDiffAt (by norm_num)
      blownResidual_partial_isInvertible
end Chemotaxis.M3Counterexample
end
end

section
noncomputable section
namespace Chemotaxis.M3Counterexample
open Chemotaxis.Wiener
open scoped Topology
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem derivative_inverseDeriv_symbol (n : ℤ) :
    (Complex.I * Real.pi * (n : ℂ)) * inverseDerivSymbol n =
      if n = 0 then 0 else 1 := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [inverseDerivSymbol, if_neg hn, if_neg hn]
    have hpi : (Real.pi : ℂ) ≠ 0 := by
      exact_mod_cast Real.pi_ne_zero
    have hnC : (n : ℂ) ≠ 0 := by
      exact_mod_cast hn
    field_simp [hpi, hnC]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem oddImag_coeff_zero {r : ℕ} (a : OddImagWA r) :
    a.1.toFun 0 = 0 := by
  have h := OddImagWA.coeff_neg a 0
  simp only [neg_zero] at h
  exact CharZero.eq_neg_self_iff.mp h
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem derivative21_inverseDerivative (a : OddImagWA 2) :
    derivative21CLM
        (inverseDerivativeCLM a).1.1 =
      incl21 a.1 := by
  apply WA.ext
  funext n
  rw [derivative21CLM_coeff,
    inverseDerivativeToMeanZeroCLM_coeff, incl21_toFun,
    ← mul_assoc, derivative_inverseDeriv_symbol]
  split_ifs with hn
  · subst n
    rw [oddImag_coeff_zero]
    simp
  · simp
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem derivative_projectedInverse_rawFlux
    (p : BranchVariables) :
    branchDerivativeAmbientCLM
        (projectedInverseDerivativeCLM (blownRawFlux p)) =
      incl21 (blownRawFlux p) := by
  change
    derivative21CLM
        (inverseDerivativeCLM (blownFlux p)).1.1 =
      incl21 (blownRawFlux p)
  rw [derivative21_inverseDerivative]
  congr 1
  rw [blownFlux_eq_raw]
  exact blownRawFluxOddImag_coe p
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem denominator_mul_rawFlux
    (p : BranchVariables) (hu : IsUnit (blownDenominator p)) :
    blownDenominator p * blownRawFlux p =
      blownPopulation p ^ 3 *
        branchDerivResolverAmbientCLM (blownProfile p) := by
  unfold blownRawFlux blownMobility
  calc
    blownDenominator p *
          (blownPopulation p ^ 3 *
            Ring.inverse (blownDenominator p) *
              branchDerivResolverAmbientCLM (blownProfile p)) =
        (blownDenominator p *
          Ring.inverse (blownDenominator p)) *
            (blownPopulation p ^ 3 *
              branchDerivResolverAmbientCLM (blownProfile p)) := by
          ring
    _ = _ := by
      rw [Ring.mul_inverse_cancel _ hu, one_mul]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem blownResidual_zero_imp_polynomialFlux_zero
    {p : BranchVariables} (hzero : blownResidual p = 0)
    (hu : IsUnit (blownDenominator p)) :
    blownPolynomialFluxResidual p = 0 := by
  have hprofile :
      blownProfile p =
        branchSensitivityCLM p •
          projectedInverseDerivativeCLM (blownRawFlux p) := by
    exact sub_eq_zero.mp hzero
  have hderiv :
      branchDerivativeAmbientCLM (blownProfile p) =
        branchSensitivityCLM p • incl21 (blownRawFlux p) := by
    rw [hprofile, map_smul, derivative_projectedInverse_rawFlux]
  unfold blownPolynomialFluxResidual
  rw [hderiv, mul_smul_comm]
  rw [← map_mul, denominator_mul_rawFlux p hu, map_mul]
  change
    branchSensitivityCLM p •
          (incl21 (blownPopulation p ^ 3) *
            incl21
              (branchDerivResolverAmbientCLM (blownProfile p))) -
        branchSensitivityCLM p •
          (incl21 (blownPopulation p ^ 3) *
            incl21
              (branchDerivResolverAmbientCLM (blownProfile p))) =
      0
  exact sub_self _
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem minimalSteadyBranchPoint_contDiffAt :
    @ContDiffAt
      ℝ inferInstance
      ℝ inferInstance inferInstance
      BranchVariables branchVariablesNormedAddCommGroup
        branchVariablesNormedSpace
      3 minimalSteadyBranchPoint 0 := by
  have hid : ContDiffAt ℝ 3 (fun a : ℝ => a) 0 :=
    contDiffAt_id
  exact
    @ContDiffAt.prodMk
      ℝ ℝ ℝ BranchImplicit
      inferInstance
      inferInstance inferInstance
      inferInstance inferInstance
      branchImplicitNormedAddCommGroup
        branchImplicitNormedSpace
      0 3 (fun a : ℝ => a) minimalSteadyImplicitBranch
      hid minimalSteadyImplicitBranch_contDiffAt
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem eventually_isUnit_minimalSteady_denominator :
    ∀ᶠ a in 𝓝 (0 : ℝ),
      IsUnit (blownDenominator (minimalSteadyBranchPoint a)) := by
  have hcont :
      ContinuousAt
        (fun a : ℝ =>
          blownDenominator (minimalSteadyBranchPoint a)) 0 :=
    blownDenominator_contDiff.continuous.continuousAt.comp'
      minimalSteadyBranchPoint_contDiffAt.continuousAt
  apply hcont.eventually
  have hsimpa := (Units.isOpen.mem_nhds isUnit_two_smul_one)
  first
    | exact hsimpa
    | (have hsimpa := hsimpa; simp only [minimalSteadyBranchPoint_zero,
    blownDenominator_base] at hsimpa ⊢; exact hsimpa)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem eventually_blownPolynomialFluxResidual_branch :
    ∀ᶠ a in 𝓝 (0 : ℝ),
      blownPolynomialFluxResidual (minimalSteadyBranchPoint a) = 0 := by
  filter_upwards
    [eventually_blownResidual_minimalSteadyImplicitBranch,
      eventually_isUnit_minimalSteady_denominator] with a hzero hu
  exact blownResidual_zero_imp_polynomialFlux_zero hzero hu
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem minimalSteadyProfile_formula (a : ℝ) :
    minimalSteadyProfile a =
      firstModeMeanZero 2 + (minimalSteadyComplement a).1 :=
  rfl
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem minimalSteadySensitivity_contDiffAt :
    ContDiffAt ℝ 3 minimalSteadySensitivity 0 := by
  have hc : ContDiff ℝ 3 branchSensitivityCLM :=
    branchSensitivityCLM.contDiff
  have hsimpa := hc.contDiffAt.comp 0 minimalSteadyBranchPoint_contDiffAt
  exact hsimpa
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem deriv_minimalSteadyImplicitBranch_hasDerivAt :
    HasDerivAt (deriv minimalSteadyImplicitBranch)
      minimalImplicitSecondJet 0 := by
  have hc :=
    @ContDiffAt.derivWithin
      ℝ BranchImplicit inferInstance
      branchImplicitNormedAddCommGroup branchImplicitNormedSpace
      1 3 minimalSteadyImplicitBranch 0
      minimalSteadyImplicitBranch_contDiffAt (by norm_num)
  have hd :=
    @ContDiffAt.differentiableAt
      ℝ inferInstance
      ℝ inferInstance inferInstance
      BranchImplicit branchImplicitNormedAddCommGroup
        branchImplicitNormedSpace
      (deriv minimalSteadyImplicitBranch) 0 1 hc (by norm_num)
  exact
    @DifferentiableAt.hasDerivAt
      ℝ inferInstance BranchImplicit
      branchImplicitNormedAddCommGroup branchImplicitNormedSpace
      (deriv minimalSteadyImplicitBranch) 0 hd
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem implicitSensitivity_comp_hasDerivAt
    {q : ℝ → BranchImplicit} {q' : BranchImplicit} {a : ℝ}
    (hq : HasDerivAt q q' a) :
    HasDerivAt
      (fun t : ℝ => implicitSensitivityCLM (q t))
      (implicitSensitivityCLM q') a := by
  have hcomp :=
    @HasFDerivAt.comp
      ℝ inferInstance
      ℝ inferInstance inferInstance
      BranchImplicit branchImplicitNormedAddCommGroup
      branchImplicitNormedSpace
      ℝ inferInstance inferInstance
      q (ContinuousLinearMap.toSpanSingleton ℝ q') a
      (fun x : BranchImplicit => implicitSensitivityCLM x)
      implicitSensitivityCLM
      implicitSensitivityCLM.hasFDerivAt hq.hasFDerivAt
  have hsimpa := hcomp.hasDerivAt
  first
    | exact hsimpa
    | (have hsimpa := hsimpa; simp only [ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul] at hsimpa ⊢; exact hsimpa)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem minimalSteadySensitivityDeriv_hasDerivAt :
    HasDerivAt minimalSteadySensitivityDeriv
      minimalSensitivitySecondJet 0 := by
  exact implicitSensitivity_comp_hasDerivAt
    deriv_minimalSteadyImplicitBranch_hasDerivAt
end Chemotaxis.M3Counterexample
end
end

section
noncomputable section
namespace Chemotaxis.M3Counterexample
open Chemotaxis.Wiener
open Filter SignType Set Topology
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem eventually_deriv_minimalSteadySensitivity_eq_selected :
    ∀ᶠ a in 𝓝 (0 : ℝ),
      deriv minimalSteadySensitivity a =
        minimalSteadySensitivityDeriv a := by
  have hdiff :
      ∀ᶠ a in 𝓝 (0 : ℝ),
        @ContDiffAt
          ℝ inferInstance
          ℝ inferInstance inferInstance
          BranchImplicit branchImplicitNormedAddCommGroup
            branchImplicitNormedSpace
          3 minimalSteadyImplicitBranch a :=
    @ContDiffAt.eventually
      ℝ inferInstance
      ℝ inferInstance inferInstance
      BranchImplicit branchImplicitNormedAddCommGroup
        branchImplicitNormedSpace
      minimalSteadyImplicitBranch 0 3
      minimalSteadyImplicitBranch_contDiffAt (by norm_num)
  filter_upwards [hdiff] with a hcont
  have hq :=
    @ContDiffAt.differentiableAt
      ℝ inferInstance
      ℝ inferInstance inferInstance
      BranchImplicit branchImplicitNormedAddCommGroup
        branchImplicitNormedSpace
      minimalSteadyImplicitBranch a 3 hcont (by norm_num)
  have hqderiv :=
    @DifferentiableAt.hasDerivAt
      ℝ inferInstance BranchImplicit
      branchImplicitNormedAddCommGroup branchImplicitNormedSpace
      minimalSteadyImplicitBranch a hq
  have hs := implicitSensitivity_comp_hasDerivAt hqderiv
  have hs' :
      HasDerivAt minimalSteadySensitivity
        (minimalSteadySensitivityDeriv a) a := by
    have hsimpa := hs
    exact hsimpa
  exact hs'.deriv
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem eventually_minimalSteadySensitivityDeriv_neg_right :
    ∀ᶠ a in 𝓝[>] (0 : ℝ),
      minimalSteadySensitivityDeriv a < 0 := by
  have hsecond :
      deriv minimalSteadySensitivityDeriv 0 < 0 := by
    rw [minimalSteadySensitivityDeriv_hasDerivAt.deriv]
    exact minimalSensitivitySecondJet_neg
  have hfirst :
      minimalSteadySensitivityDeriv 0 = 0 := by
    rw [minimalSteadySensitivityDeriv_zero,
      minimalSensitivityFirstJet_eq_zero]
  have hsign :
      ∀ᶠ a in 𝓝 (0 : ℝ),
        sign (minimalSteadySensitivityDeriv a) =
          sign (0 - a) :=
    eventually_nhdsWithin_sign_eq_of_deriv_neg hsecond hfirst
  have hsignRight :
      ∀ᶠ a in 𝓝[>] (0 : ℝ),
        sign (minimalSteadySensitivityDeriv a) =
          sign (0 - a) :=
    hsign.filter_mono inf_le_left
  filter_upwards [hsignRight, self_mem_nhdsWithin] with a hs ha
  rw [← sign_eq_neg_one_iff, hs, sign_eq_neg_one_iff]
  exact sub_neg.mpr ha
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem eventually_deriv_minimalSteadySensitivity_neg_right :
    ∀ᶠ a in 𝓝[>] (0 : ℝ),
      deriv minimalSteadySensitivity a < 0 := by
  have heq :
      ∀ᶠ a in 𝓝[>] (0 : ℝ),
        deriv minimalSteadySensitivity a =
          minimalSteadySensitivityDeriv a :=
    eventually_deriv_minimalSteadySensitivity_eq_selected.filter_mono
      inf_le_left
  filter_upwards
    [heq, eventually_minimalSteadySensitivityDeriv_neg_right]
      with a ha hneg
  rw [ha]
  exact hneg
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem eventually_minimalSteadySensitivity_lt_threshold_right :
    ∀ᶠ a in 𝓝[>] (0 : ℝ),
      minimalSteadySensitivity a < minimalChiLin := by
  rcases
      (nhdsGT_basis (0 : ℝ)).eventually_iff.mp
        eventually_deriv_minimalSteadySensitivity_neg_right with
    ⟨u, hu, hderiv⟩
  apply (nhdsGT_basis (0 : ℝ)).eventually_iff.mpr
  refine ⟨u, hu, ?_⟩
  intro a ha
  have hcont :
      ContinuousOn minimalSteadySensitivity (Icc 0 a) := by
    intro x hx
    by_cases hx0 : x = 0
    · subst x
      exact
        minimalSteadySensitivity_contDiffAt.continuousAt.continuousWithinAt
    · have hxpos : 0 < x :=
        lt_of_le_of_ne hx.1 (Ne.symm hx0)
      have hxltu : x < u :=
        lt_of_le_of_lt hx.2 ha.2
      exact
        (differentiableAt_of_deriv_ne_zero
          (hderiv ⟨hxpos, hxltu⟩).ne).continuousAt.continuousWithinAt
  have hanti :
      StrictAntiOn minimalSteadySensitivity (Icc 0 a) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc 0 a) hcont
    intro x hx
    rw [interior_Icc] at hx
    exact hderiv ⟨hx.1, lt_trans hx.2 ha.2⟩
  have hlt :
      minimalSteadySensitivity a <
        minimalSteadySensitivity 0 :=
    hanti (left_mem_Icc.mpr ha.1.le)
      (right_mem_Icc.mpr ha.1.le) ha.1
  simpa only [minimalSteadySensitivity_zero] using hlt
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem eventually_minimalSteadySensitivity_pos :
    ∀ᶠ a in 𝓝 (0 : ℝ),
      0 < minimalSteadySensitivity a := by
  have h :=
    continuousAt_const.eventually_lt
      minimalSteadySensitivity_contDiffAt.continuousAt
      (by simpa only [minimalSteadySensitivity_zero] using
        minimalChiLin_pos)
  simpa only [Pi.zero_apply] using h
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem eventually_minimalSteadySensitivity_bounds_right :
    ∀ᶠ a in 𝓝[>] (0 : ℝ),
      0 < minimalSteadySensitivity a ∧
        minimalSteadySensitivity a < minimalChiLin := by
  have hpos :
      ∀ᶠ a in 𝓝[>] (0 : ℝ),
        0 < minimalSteadySensitivity a :=
    eventually_minimalSteadySensitivity_pos.filter_mono inf_le_left
  filter_upwards
    [hpos, eventually_minimalSteadySensitivity_lt_threshold_right]
      with a hpa hlt
  exact ⟨hpa, hlt⟩
end Chemotaxis.M3Counterexample
end
end

section
open Chemotaxis.PDE
open scoped BigOperators
noncomputable section
namespace Chemotaxis.M3Counterexample
open Chemotaxis.Wiener
open Chemotaxis.CosineSpectrum
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.IntervalMildPicardRegularity
open Chemotaxis.IntervalPicardIterateRestart
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Point evaluation is bounded by the weighted Wiener norm. -/
theorem abs_staticEval_le_norm {r : ℕ} (a : WA r) (x : ℝ) :
    |staticEval a x| ≤ ‖a‖ := by
  calc
    |staticEval a x| ≤ ‖WA.evalC (WA.toZero a) (x : WA.Circ)‖ :=
      Complex.abs_re_le_norm _
    _ ≤ ‖WA.evalC (WA.toZero a)‖ :=
      (WA.evalC (WA.toZero a)).norm_coe_le_norm _
    _ ≤ ‖WA.toZero a‖ := WA.evalLin_norm_le (WA.toZero a)
    _ ≤ ‖a‖ := by
      change wNorm 0 a.toFun ≤ wNorm r a.toFun
      exact wNorm_mono_le (Nat.zero_le r) a.mem
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem staticCosCoeff_of_ne_zero {r : ℕ} (a : EvenRealWA r)
    {k : ℕ} (hk : k ≠ 0) :
    staticCosCoeff a k = 2 * (a.1.toFun (k : ℤ)).re := by
  simp [staticCosCoeff, hk]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
 theorem complex_eq_ofReal_re_of_im_zero {z : ℂ} (hz : z.im = 0) :
    z = (z.re : ℂ) := by
  apply Complex.ext <;> simp [hz]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- An even-real bilateral sequence is exactly the bilateral embedding of its
static cosine coefficients. -/
theorem evenReal_toFun_eq_ofCosineCoeffs {r : ℕ} (a : EvenRealWA r) :
    a.1.toFun = ofCosineCoeffs (staticCosCoeff a) := by
  funext n
  have ha_im : (a.1.toFun n).im = 0 := EvenRealWA.coeff_im_eq_zero a n
  have hc_im : (ofCosineCoeffs (staticCosCoeff a) n).im = 0 :=
    ofCosineCoeffs_im (staticCosCoeff a) n
  rw [complex_eq_ofReal_re_of_im_zero ha_im,
    complex_eq_ofReal_re_of_im_zero hc_im]
  congr 1
  by_cases hn : n = 0
  · subst hn
    simp [ofCosineCoeffs, staticCosCoeff]
  · rw [Chemotaxis.Wiener.EWA.re_ofCosineCoeffs, if_neg hn]
    set k : ℕ := n.natAbs with hk
    have hk0 : k ≠ 0 := by
      rw [hk]
      exact Int.natAbs_ne_zero.mpr hn
    rw [staticCosCoeff_of_ne_zero a hk0]
    have hcoeff :
        a.1.toFun n = a.1.toFun (k : ℤ) := by
      rcases le_or_gt 0 n with hnonneg | hneg
      · have hnrep : n = (k : ℤ) := by
          rw [hk, Int.natCast_natAbs, abs_of_nonneg hnonneg]
        exact congrArg a.1.toFun hnrep
      · have hnrep : n = -(n.natAbs : ℤ) := by
          rw [Int.natCast_natAbs, abs_of_neg hneg]
          ring
        have hnrep' : n = -(k : ℤ) := by simpa [hk] using hnrep
        calc
          a.1.toFun n = a.1.toFun (-(k : ℤ)) :=
            congrArg a.1.toFun hnrep'
          _ = a.1.toFun (k : ℤ) := EvenRealWA.coeff_neg a (k : ℤ)
    rw [← hcoeff]
    ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Weighted summability of the associated cosine coefficients follows from
the defining weighted bilateral `ℓ¹` summability. -/
theorem staticCosCoeff_weighted_summable {r : ℕ} (a : EvenRealWA r) :
    Summable (fun k : ℕ =>
      (1 + (k : ℝ)) ^ r * |staticCosCoeff a k|) := by
  have hsZ :
      Summable (fun n : ℤ => wWeight r n * ‖a.1.toFun n‖) :=
    a.1.mem
  have hinj : Function.Injective (fun k : ℕ => (k : ℤ)) := by
    exact_mod_cast Nat.cast_injective
  have hsN :
      Summable (fun k : ℕ => wWeight r (k : ℤ) * ‖a.1.toFun (k : ℤ)‖) :=
    hsZ.comp_injective hinj
  refine Summable.of_nonneg_of_le
    (fun k => mul_nonneg (by positivity) (abs_nonneg _)) (fun k => ?_)
    (hsN.mul_left 2)
  have hweight :
      wWeight r (k : ℤ) = (1 + (k : ℝ)) ^ r := by
    simp [wWeight, abs_of_nonneg]
  by_cases hk : k = 0
  · subst hk
    rw [staticCosCoeff_zero, hweight]
    simp only [Nat.cast_zero, add_zero, one_pow, one_mul]
    calc
      |(a.1.toFun 0).re| ≤ ‖a.1.toFun 0‖ := Complex.abs_re_le_norm _
      _ ≤ 2 * ‖a.1.toFun 0‖ := by
        nlinarith [norm_nonneg (a.1.toFun 0)]
  · rw [staticCosCoeff_of_ne_zero a hk, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), hweight]
    calc
      (1 + (k : ℝ)) ^ r * (2 * |(a.1.toFun (k : ℤ)).re|)
          = 2 * ((1 + (k : ℝ)) ^ r * |(a.1.toFun (k : ℤ)).re|) := by ring
      _ ≤ 2 * ((1 + (k : ℝ)) ^ r * ‖a.1.toFun (k : ℤ)‖) := by
        gcongr
        exact Complex.abs_re_le_norm _
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem staticCosCoeff_summable {r : ℕ} (a : EvenRealWA r) :
    Summable (fun k : ℕ => |staticCosCoeff a k|) := by
  have hsimpa := staticCosCoeff_weighted_summable (r := 0)
    (⟨WA.toZero a.1, by
      rw [mem_evenRealSubmodule_iff]
      exact ⟨fun n => EvenRealWA.coeff_im_eq_zero a n,
        fun n => EvenRealWA.coeff_neg a n⟩⟩ : EvenRealWA 0)
  simp only [pow_zero, one_mul] at hsimpa ⊢; exact hsimpa
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Full real-line cosine synthesis of a static even-real Wiener element. -/
theorem evalC_evenReal_eq_cosineSeries {r : ℕ} (a : EvenRealWA r) (x : ℝ) :
    WA.evalC (WA.toZero a.1) (x : WA.Circ) =
      ((∑' k : ℕ, staticCosCoeff a k * cosineMode k x : ℝ) : ℂ) := by
  have hsum := staticCosCoeff_summable a
  let b : WA 0 :=
    ⟨ofCosineCoeffs (staticCosCoeff a),
      memW_ofCosineCoeffs (r := 0) (by simpa using hsum)⟩
  have hab : WA.toZero a.1 = b := by
    apply WA.ext
    exact evenReal_toFun_eq_ofCosineCoeffs a
  rw [hab]
  exact Chemotaxis.Wiener.EWA.evalC_ofCosineCoeffs_all (staticCosCoeff a) hsum x
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem evalC_evenReal_eq_ofReal_staticEval {r : ℕ}
    (a : EvenRealWA r) (x : ℝ) :
    WA.evalC (WA.toZero a.1) (x : WA.Circ) =
      ((staticEval a.1 x : ℝ) : ℂ) := by
  apply Complex.ext
  · rfl
  · rw [evalC_evenReal_eq_cosineSeries]
    simp
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem staticEval_evenReal_eq_cosineSeries {r : ℕ}
    (a : EvenRealWA r) :
    staticEval a.1 =
      fun x => ∑' k : ℕ, staticCosCoeff a k * cosineMode k x := by
  funext x
  have h := evalC_evenReal_eq_cosineSeries a x
  exact congrArg Complex.re h
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem staticCosCoeff_eigenvalue_summable (a : EvenRealWA 2) :
    Summable (fun k : ℕ =>
      unitIntervalCosineEigenvalue k * |staticCosCoeff a k|) := by
  have hs := staticCosCoeff_weighted_summable a
  refine Summable.of_nonneg_of_le
    (fun k => mul_nonneg (sq_nonneg _) (abs_nonneg _)) (fun k => ?_)
    (hs.mul_left (Real.pi ^ 2))
  unfold unitIntervalCosineEigenvalue
  have hk : (k : ℝ) ≤ 1 + (k : ℝ) := by linarith
  have hsquare : (k : ℝ) ^ 2 ≤ (1 + (k : ℝ)) ^ 2 := by
    nlinarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]
  calc
    ((k : ℝ) * Real.pi) ^ 2 * |staticCosCoeff a k|
        = Real.pi ^ 2 * ((k : ℝ) ^ 2 * |staticCosCoeff a k|) := by ring
    _ ≤ Real.pi ^ 2 *
        ((1 + (k : ℝ)) ^ 2 * |staticCosCoeff a k|) := by
      gcongr
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem staticEval_contDiff_two (a : EvenRealWA 2) :
    ContDiff ℝ 2 (staticEval a.1) := by
  rw [staticEval_evenReal_eq_cosineSeries a]
  exact Chemotaxis.IntervalDuhamelClosedC2.cosineCoeffSeries_contDiff_two
    (staticCosCoeff_eigenvalue_summable a)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem staticEval_neumann_zero (a : EvenRealWA 2) :
    deriv (staticEval a.1) 0 = 0 := by
  rw [staticEval_evenReal_eq_cosineSeries a]
  exact Chemotaxis.IntervalDuhamelClosedC2.cosineCoeffSeries_deriv_at_zero
    (staticCosCoeff_eigenvalue_summable a)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem staticEval_neumann_one (a : EvenRealWA 2) :
    deriv (staticEval a.1) 1 = 0 := by
  rw [staticEval_evenReal_eq_cosineSeries a]
  exact Chemotaxis.IntervalDuhamelClosedC2.cosineCoeffSeries_deriv_at_one
    (staticCosCoeff_eigenvalue_summable a)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem intervalIntegral_staticEval_eq_coeff_zero {r : ℕ}
    (a : EvenRealWA r) :
    ∫ x in (0 : ℝ)..1, staticEval a.1 x = (a.1.toFun 0).re := by
  have hsum := staticCosCoeff_summable a
  have hcoeff :=
    cosineCoeffs_of_l1_cosineSeries hsum 0
  rw [← staticEval_evenReal_eq_cosineSeries a] at hcoeff
  rw [cosineCoeffs_eq_factor_mul_integral] at hcoeff
  simpa [staticCosCoeff, cosineMode] using hcoeff
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem staticEval_hasDerivAt_wD {r : ℕ} (a : WA (r + 1)) (x : ℝ) :
    HasDerivAt (staticEval a) (staticEval (WA.wD a) x) x := by
  have hc := WA.evalC_hasDerivAt_wD a x
  have hr :=
    (Complex.reCLM.hasFDerivAt.comp x hc.hasFDerivAt).hasDerivAt
  have hsimpa := hr
  simp only [WA.evalC_apply, WA.evalLin_apply, ContinuousLinearMap.comp_apply,
             ContinuousLinearMap.toSpanSingleton_apply, one_smul, Complex.reCLM_apply,
               staticEval] at hsimpa ⊢; exact hsimpa
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem deriv_staticEval_eq_wD {r : ℕ} (a : WA (r + 1)) (x : ℝ) :
    deriv (staticEval a) x = staticEval (WA.wD a) x :=
  (staticEval_hasDerivAt_wD a x).deriv
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The complex synthesis of the Fourier derivative of an even-real profile
is the real derivative, embedded in `ℂ`. -/
theorem evalC_wD_evenReal_eq_ofReal_deriv {r : ℕ}
    (a : EvenRealWA (r + 1)) (x : ℝ) :
    WA.evalC (WA.toZero (WA.wD a.1)) (x : WA.Circ) =
      ((deriv (staticEval a.1) x : ℝ) : ℂ) := by
  have hc := WA.evalC_hasDerivAt_wD a.1 x
  have heq :
      (fun y : ℝ => WA.evalC (WA.toZero a.1) (y : WA.Circ)) =
        fun y : ℝ => ((staticEval a.1 y : ℝ) : ℂ) := by
    funext y
    exact evalC_evenReal_eq_ofReal_staticEval a y
  rw [heq] at hc
  have hr :=
    (staticEval_hasDerivAt_wD a.1 x).ofReal_comp
  have hunique := hc.unique hr
  rw [deriv_staticEval_eq_wD]
  exact hunique
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem secondDeriv_staticEval_eq_wD_wD (a : WA 2) (x : ℝ) :
    deriv (deriv (staticEval a)) x =
      staticEval (WA.wD (WA.wD a)) x := by
  have hfirst :
      deriv (staticEval a) = staticEval (WA.wD a) := by
    funext y
    exact deriv_staticEval_eq_wD a y
  rw [hfirst]
  exact deriv_staticEval_eq_wD (WA.wD a) x
end Chemotaxis.M3Counterexample
end
end

section
noncomputable section
namespace Chemotaxis.M3Counterexample
open Chemotaxis.Wiener
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
@[simp]
theorem toZero_zero (r : ℕ) :
    WA.toZero (0 : WA r) = 0 := by
  apply WA.ext
  rfl
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
@[simp]
theorem toZero_one (r : ℕ) :
    WA.toZero (1 : WA r) = 1 := by
  apply WA.ext
  rfl
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
@[simp]
theorem toZero_add {r : ℕ} (a b : WA r) :
    WA.toZero (a + b) = WA.toZero a + WA.toZero b := by
  apply WA.ext
  rfl
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
@[simp]
theorem toZero_sub {r : ℕ} (a b : WA r) :
    WA.toZero (a - b) = WA.toZero a - WA.toZero b := by
  apply WA.ext
  rfl
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
@[simp]
theorem toZero_mul {r : ℕ} (a b : WA r) :
    WA.toZero (a * b) = WA.toZero a * WA.toZero b := by
  apply WA.ext
  rfl
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
@[simp]
theorem toZero_pow {r : ℕ} (a : WA r) (n : ℕ) :
    WA.toZero (a ^ n) = WA.toZero a ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, toZero_mul, ih]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
@[simp]
theorem toZero_real_smul {r : ℕ} (c : ℝ) (a : WA r) :
    WA.toZero (c • a) = (c : ℂ) • WA.toZero a := by
  apply WA.ext
  rfl
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem evalC_toZero_add {r : ℕ} (a b : WA r) (x : ℝ) :
    WA.evalC (WA.toZero (a + b)) (x : WA.Circ) =
      WA.evalC (WA.toZero a) (x : WA.Circ) +
        WA.evalC (WA.toZero b) (x : WA.Circ) := by
  rw [toZero_add, map_add]
  rfl
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem evalC_toZero_sub {r : ℕ} (a b : WA r) (x : ℝ) :
    WA.evalC (WA.toZero (a - b)) (x : WA.Circ) =
      WA.evalC (WA.toZero a) (x : WA.Circ) -
        WA.evalC (WA.toZero b) (x : WA.Circ) := by
  rw [toZero_sub, map_sub]
  rfl
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem evalC_toZero_mul {r : ℕ} (a b : WA r) (x : ℝ) :
    WA.evalC (WA.toZero (a * b)) (x : WA.Circ) =
      WA.evalC (WA.toZero a) (x : WA.Circ) *
        WA.evalC (WA.toZero b) (x : WA.Circ) := by
  rw [toZero_mul, map_mul]
  rfl
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem evalC_toZero_pow {r : ℕ} (a : WA r) (n : ℕ) (x : ℝ) :
    WA.evalC (WA.toZero (a ^ n)) (x : WA.Circ) =
      WA.evalC (WA.toZero a) (x : WA.Circ) ^ n := by
  rw [toZero_pow, map_pow]
  rfl
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem evalC_toZero_real_smul {r : ℕ} (c : ℝ) (a : WA r) (x : ℝ) :
    WA.evalC (WA.toZero (c • a)) (x : WA.Circ) =
      (c : ℂ) * WA.evalC (WA.toZero a) (x : WA.Circ) := by
  rw [toZero_real_smul, map_smul]
  rfl
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
@[simp]
theorem staticEval_zero (r : ℕ) :
    staticEval (0 : WA r) = 0 := by
  funext x
  rw [staticEval, toZero_zero, map_zero]
  rfl
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
@[simp]
theorem staticEval_one (r : ℕ) :
    staticEval (1 : WA r) = 1 := by
  funext x
  rw [staticEval, toZero_one, map_one]
  rfl
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem staticEval_add {r : ℕ} (a b : WA r) :
    staticEval (a + b) = staticEval a + staticEval b := by
  funext x
  rw [Pi.add_apply, staticEval, staticEval, staticEval,
    evalC_toZero_add]
  rfl
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem staticEval_sub {r : ℕ} (a b : WA r) :
    staticEval (a - b) = staticEval a - staticEval b := by
  funext x
  rw [Pi.sub_apply, staticEval, staticEval, staticEval,
    evalC_toZero_sub]
  rfl
end Chemotaxis.M3Counterexample
end
end

section
noncomputable section
namespace Chemotaxis.M3Counterexample
open Filter Set Topology
open Chemotaxis.Wiener
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.IntervalPicardIterateRestart
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem minimalSteadyPopulationCoeff_formula (a : ℝ) :
    minimalSteadyPopulationCoeff a =
      1 + a • branchSpaceAmbientCLM (minimalSteadyProfile a) :=
  rfl
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem minimalSteadySignalCoeff_formula (a : ℝ) :
    minimalSteadySignalCoeff a =
      1 + a • signalResolverAmbientCLM (minimalSteadyProfile a) := by
  unfold minimalSteadySignalCoeff blownDenominator
    minimalSteadyBranchPoint minimalSteadyProfile
  rw [two_smul]
  abel
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem minimalSteadyPopulation_contDiff_two (a : ℝ) :
    ContDiff ℝ 2 (minimalSteadyPopulation a) :=
  staticEval_contDiff_two (minimalSteadyPopulationEvenReal a)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem minimalSteadySignal_contDiff_two (a : ℝ) :
    ContDiff ℝ 2 (minimalSteadySignal a) :=
  staticEval_contDiff_two (minimalSteadySignalEvenReal a)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem minimalSteadyPopulation_neumann_zero (a : ℝ) :
    deriv (minimalSteadyPopulation a) 0 = 0 :=
  staticEval_neumann_zero (minimalSteadyPopulationEvenReal a)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem minimalSteadyPopulation_neumann_one (a : ℝ) :
    deriv (minimalSteadyPopulation a) 1 = 0 :=
  staticEval_neumann_one (minimalSteadyPopulationEvenReal a)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem minimalSteadySignal_neumann_zero (a : ℝ) :
    deriv (minimalSteadySignal a) 0 = 0 :=
  staticEval_neumann_zero (minimalSteadySignalEvenReal a)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem minimalSteadySignal_neumann_one (a : ℝ) :
    deriv (minimalSteadySignal a) 1 = 0 :=
  staticEval_neumann_one (minimalSteadySignalEvenReal a)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem minimalSteadyPopulationCoeff_zero_mode (a : ℝ) :
    (minimalSteadyPopulationCoeff a).toFun 0 = 1 := by
  rw [minimalSteadyPopulationCoeff_formula]
  change
    wOne 0 +
        ((a : ℂ) * (minimalSteadyProfile a).1.1.toFun 0) =
      1
  rw [MeanZeroEvenRealWA.coeff_zero]
  simp [wOne]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem minimalSteadyPopulation_mass (a : ℝ) :
    ∫ x in (0 : ℝ)..1, minimalSteadyPopulation a x = 1 := by
  change
    ∫ x in (0 : ℝ)..1,
      staticEval (minimalSteadyPopulationEvenReal a).1 x = 1
  rw [intervalIntegral_staticEval_eq_coeff_zero
      (minimalSteadyPopulationEvenReal a)]
  change ((minimalSteadyPopulationCoeff a).toFun 0).re = 1
  rw [minimalSteadyPopulationCoeff_zero_mode]
  norm_num
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem minimalSteadyProfile_amplitude (a : ℝ) :
    amplitudeCLM (minimalSteadyProfile a) = 1 := by
  rw [minimalSteadyProfile_formula, map_add,
    amplitude_firstMode, amplitude_complement, add_zero]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem minimalSteadyPopulation_cosineCoeff_one (a : ℝ) :
    staticCosCoeff (minimalSteadyPopulationEvenReal a) 1 = a := by
  rw [staticCosCoeff_of_ne_zero
    (minimalSteadyPopulationEvenReal a) (by norm_num)]
  change
    2 * ((minimalSteadyPopulationCoeff a).toFun 1).re = a
  rw [minimalSteadyPopulationCoeff_formula]
  change
    2 * (wOne 1 +
      (a : ℂ) * (minimalSteadyProfile a).1.1.toFun 1).re = a
  simp only [wOne, if_neg (by norm_num : (1 : ℤ) ≠ 0), zero_add,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hamp := minimalSteadyProfile_amplitude a
  rw [amplitudeCLM_apply] at hamp
  calc
    2 * (a * ((minimalSteadyProfile a).1.1.toFun 1).re) =
        a * (2 * ((minimalSteadyProfile a).1.1.toFun 1).re) := by ring
    _ = a := by rw [hamp, mul_one]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem minimalSteadyPopulation_nonconstant {a : ℝ} (ha : a ≠ 0) :
    ¬ ∀ x y : ℝ,
      minimalSteadyPopulation a x = minimalSteadyPopulation a y := by
  have hcoeff :
      cosineCoeffs (minimalSteadyPopulation a) 1 = a := by
    have h :=
      cosineCoeffs_of_l1_cosineSeries
        (staticCosCoeff_summable
          (minimalSteadyPopulationEvenReal a)) 1
    rw [← staticEval_evenReal_eq_cosineSeries
      (minimalSteadyPopulationEvenReal a)] at h
    exact h.trans (minimalSteadyPopulation_cosineCoeff_one a)
  intro hconstant
  have hfun :
      minimalSteadyPopulation a =
        fun _ => minimalSteadyPopulation a 0 := by
    funext x
    exact hconstant x 0
  rw [hfun,
    Chemotaxis.IntervalDomainResolverStrictPos.cosineCoeffs_const,
    if_neg (by norm_num : (1 : ℕ) ≠ 0)] at hcoeff
  exact ha hcoeff.symm
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem staticEval_pos_of_norm_sub_one_lt_one
    (a : EvenRealWA 2) (hsmall : ‖a.1 - 1‖ < 1) (x : ℝ) :
    0 < staticEval a.1 x := by
  have hbound := abs_staticEval_le_norm (a.1 - 1) x
  have habs :
      |staticEval (a.1 - 1) x| < 1 :=
    lt_of_le_of_lt hbound hsmall
  have heq :
      staticEval (a.1 - 1) x = staticEval a.1 x - 1 := by
    calc
      staticEval (a.1 - 1) x =
          (staticEval a.1 - staticEval 1) x :=
        congrFun (staticEval_sub a.1 1) x
      _ = staticEval a.1 x - 1 := by
        rw [Pi.sub_apply, congrFun (staticEval_one 2) x]
        rfl
  rw [heq, abs_lt] at habs
  linarith
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem minimalSteadyPopulationCoeff_continuousAt :
    ContinuousAt minimalSteadyPopulationCoeff 0 := by
  exact
    blownPopulation_contDiff.continuous.continuousAt.comp'
      minimalSteadyBranchPoint_contDiffAt.continuousAt
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem minimalSteadySignalCoeff_continuousAt :
    ContinuousAt minimalSteadySignalCoeff 0 := by
  exact
    (blownDenominator_contDiff.continuous.continuousAt.comp'
      minimalSteadyBranchPoint_contDiffAt.continuousAt).sub continuousAt_const
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem eventually_minimalSteadyPopulationCoeff_close_one :
    ∀ᶠ a in 𝓝 (0 : ℝ),
      ‖minimalSteadyPopulationCoeff a - 1‖ < 1 := by
  have ht :
      Tendsto minimalSteadyPopulationCoeff (𝓝 0) (𝓝 (1 : WA 2)) := by
    rw [← minimalSteadyPopulationCoeff_zero]
    exact minimalSteadyPopulationCoeff_continuousAt
  have hball :=
    ht.eventually (Metric.ball_mem_nhds (1 : WA 2) one_pos)
  simpa only [Metric.mem_ball, dist_eq_norm] using hball
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem eventually_minimalSteadySignalCoeff_close_one :
    ∀ᶠ a in 𝓝 (0 : ℝ),
      ‖minimalSteadySignalCoeff a - 1‖ < 1 := by
  have ht :
      Tendsto minimalSteadySignalCoeff (𝓝 0) (𝓝 (1 : WA 2)) := by
    rw [← minimalSteadySignalCoeff_zero]
    exact minimalSteadySignalCoeff_continuousAt
  have hball :=
    ht.eventually (Metric.ball_mem_nhds (1 : WA 2) one_pos)
  simpa only [Metric.mem_ball, dist_eq_norm] using hball
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem eventually_minimalSteady_profiles_positive :
    ∀ᶠ a in 𝓝 (0 : ℝ),
      (∀ x : ℝ, 0 < minimalSteadyPopulation a x) ∧
        ∀ x : ℝ, 0 < minimalSteadySignal a x := by
  filter_upwards
    [eventually_minimalSteadyPopulationCoeff_close_one,
      eventually_minimalSteadySignalCoeff_close_one] with a hu hv
  exact
    ⟨fun x =>
      staticEval_pos_of_norm_sub_one_lt_one
        (minimalSteadyPopulationEvenReal a) hu x,
      fun x =>
      staticEval_pos_of_norm_sub_one_lt_one
        (minimalSteadySignalEvenReal a) hv x⟩
end Chemotaxis.M3Counterexample
end
end

section
noncomputable section
namespace Chemotaxis.M3Counterexample
open Chemotaxis.Wiener
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
@[simp]
theorem wD_one (r : ℕ) :
    WA.wD (1 : WA (r + 1)) = 0 := by
  apply WA.ext
  funext n
  simp [WA.wD, wDeriv, wOne]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem wD_add {r : ℕ} (a b : WA (r + 1)) :
    WA.wD (a + b) = WA.wD a + WA.wD b := by
  apply WA.ext
  funext n
  change
    (Complex.I * Real.pi * (n : ℂ)) *
        (a.toFun n + b.toFun n) =
      (Complex.I * Real.pi * (n : ℂ)) * a.toFun n +
        (Complex.I * Real.pi * (n : ℂ)) * b.toFun n
  ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem wD_real_smul {r : ℕ} (c : ℝ) (a : WA (r + 1)) :
    WA.wD (c • a) = c • WA.wD a := by
  apply WA.ext
  funext n
  change
    (Complex.I * Real.pi * (n : ℂ)) *
        ((c : ℂ) * a.toFun n) =
      (c : ℂ) *
        ((Complex.I * Real.pi * (n : ℂ)) * a.toFun n)
  ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
@[simp]
theorem toZero_toZero {r : ℕ} (a : WA r) :
    WA.toZero (WA.toZero a) = WA.toZero a := by
  apply WA.ext
  rfl
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem staticEval_toZero {r : ℕ} (a : WA r) :
    staticEval (WA.toZero a) = staticEval a := by
  funext x
  unfold staticEval
  rw [toZero_toZero]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem signalResolverAmbient_equation (h : BranchSpace) :
    WA.wD (WA.wD (signalResolverAmbientCLM h)) -
        WA.toZero (signalResolverAmbientCLM h) +
      WA.toZero (branchSpaceAmbientCLM h) = 0 := by
  apply WA.ext
  funext n
  change
    (Complex.I * Real.pi * (n : ℂ)) *
          ((Complex.I * Real.pi * (n : ℂ)) *
            (((1 / (1 + ((n : ℝ) * Real.pi) ^ 2) : ℝ) : ℂ) *
              h.1.1.toFun n)) -
        (((1 / (1 + ((n : ℝ) * Real.pi) ^ 2) : ℝ) : ℂ) *
          h.1.1.toFun n) +
      h.1.1.toFun n = 0
  have hden :
      (1 + ((n : ℝ) * Real.pi) ^ 2 : ℝ) ≠ 0 := by
    positivity
  have hreal :
      (1 : ℝ) -
          ((n : ℝ) * Real.pi) ^ 2 *
            (1 / (1 + ((n : ℝ) * Real.pi) ^ 2)) -
        (1 / (1 + ((n : ℝ) * Real.pi) ^ 2)) = 0 := by
    field_simp [hden]
    ring
  have hcomplex :
      (1 : ℂ) -
          ((((n : ℝ) * Real.pi) ^ 2 : ℝ) : ℂ) *
            (((1 / (1 + ((n : ℝ) * Real.pi) ^ 2) : ℝ) : ℂ)) -
        (((1 / (1 + ((n : ℝ) * Real.pi) ^ 2) : ℝ) : ℂ)) = 0 := by
    exact_mod_cast hreal
  calc
    (Complex.I * Real.pi * (n : ℂ)) *
            ((Complex.I * Real.pi * (n : ℂ)) *
              (((1 / (1 + ((n : ℝ) * Real.pi) ^ 2) : ℝ) : ℂ) *
                h.1.1.toFun n)) -
          (((1 / (1 + ((n : ℝ) * Real.pi) ^ 2) : ℝ) : ℂ) *
            h.1.1.toFun n) +
        h.1.1.toFun n =
        ((1 : ℂ) -
            ((((n : ℝ) * Real.pi) ^ 2 : ℝ) : ℂ) *
              (((1 / (1 + ((n : ℝ) * Real.pi) ^ 2) : ℝ) : ℂ)) -
          (((1 / (1 + ((n : ℝ) * Real.pi) ^ 2) : ℝ) : ℂ))) *
            h.1.1.toFun n := by
          ring_nf
          rw [Complex.I_sq]
          push_cast
          ring
    _ = 0 := by rw [hcomplex, zero_mul]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem minimalSteadySignalCoeff_equation (a : ℝ) :
    WA.wD (WA.wD (minimalSteadySignalCoeff a)) -
        WA.toZero (minimalSteadySignalCoeff a) +
      WA.toZero (minimalSteadyPopulationCoeff a) = 0 := by
  rw [minimalSteadySignalCoeff_formula,
    minimalSteadyPopulationCoeff_formula,
    wD_add, wD_one, zero_add, wD_real_smul,
    wD_real_smul, toZero_add, toZero_add,
    toZero_one, toZero_real_smul, toZero_real_smul]
  have hresolver :=
    signalResolverAmbient_equation (minimalSteadyProfile a)
  change
    (a : ℂ) •
          WA.wD (WA.wD
            (signalResolverAmbientCLM (minimalSteadyProfile a))) -
        (1 + (a : ℂ) •
          WA.toZero
            (signalResolverAmbientCLM (minimalSteadyProfile a))) +
      (1 + (a : ℂ) •
        WA.toZero
          (branchSpaceAmbientCLM (minimalSteadyProfile a))) = 0
  calc
    (a : ℂ) •
            WA.wD (WA.wD
              (signalResolverAmbientCLM (minimalSteadyProfile a))) -
          (1 + (a : ℂ) •
            WA.toZero
              (signalResolverAmbientCLM (minimalSteadyProfile a))) +
        (1 + (a : ℂ) •
          WA.toZero
            (branchSpaceAmbientCLM (minimalSteadyProfile a))) =
        (a : ℂ) •
          (WA.wD (WA.wD
              (signalResolverAmbientCLM (minimalSteadyProfile a))) -
            WA.toZero
              (signalResolverAmbientCLM (minimalSteadyProfile a)) +
            WA.toZero
              (branchSpaceAmbientCLM (minimalSteadyProfile a))) := by
          module
    _ = 0 := by rw [hresolver, smul_zero]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem minimalSteadySignal_equation (a x : ℝ) :
    deriv (deriv (minimalSteadySignal a)) x -
        minimalSteadySignal a x +
      minimalSteadyPopulation a x = 0 := by
  have hcoeff := minimalSteadySignalCoeff_equation a
  have heval :=
    congrArg (fun q : WA 0 => staticEval q x) hcoeff
  change
    staticEval
        (WA.wD (WA.wD (minimalSteadySignalCoeff a)) -
          WA.toZero (minimalSteadySignalCoeff a) +
          WA.toZero (minimalSteadyPopulationCoeff a)) x =
      staticEval 0 x at heval
  rw [congrFun (staticEval_add
      (WA.wD (WA.wD (minimalSteadySignalCoeff a)) -
        WA.toZero (minimalSteadySignalCoeff a))
      (WA.toZero (minimalSteadyPopulationCoeff a))) x,
    Pi.add_apply,
    congrFun (staticEval_sub
      (WA.wD (WA.wD (minimalSteadySignalCoeff a)))
      (WA.toZero (minimalSteadySignalCoeff a))) x,
    congrFun (staticEval_zero 0) x,
    Pi.sub_apply,
    congrFun (staticEval_toZero
      (minimalSteadySignalCoeff a)) x,
    congrFun (staticEval_toZero
      (minimalSteadyPopulationCoeff a)) x] at heval
  have hsimpa := heval
  simp only [minimalSteadySignal, minimalSteadyPopulation,
    secondDeriv_staticEval_eq_wD_wD] at hsimpa ⊢; exact hsimpa
end Chemotaxis.M3Counterexample
end
end

section
noncomputable section
namespace Chemotaxis.M3Counterexample
open Filter Topology
open Chemotaxis.Wiener
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem derivative21_signalResolverAmbient
    (h : BranchSpace) :
    derivative21CLM (signalResolverAmbientCLM h) =
      branchDerivResolvedAmbient21CLM h := by
  apply WA.ext
  funext n
  rw [derivative21CLM_coeff,
    branchDerivResolvedAmbient21CLM_coeff]
  rw [show
    (signalResolverAmbientCLM h).toFun n =
      ((1 / (1 + ((n : ℝ) * Real.pi) ^ 2) : ℝ) : ℂ) *
        h.1.1.toFun n by
      exact branchResolvedAmbient21CLM_coeff h n]
  push_cast
  ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem derivative21_minimalSteadyPopulationCoeff (a : ℝ) :
    derivative21CLM (minimalSteadyPopulationCoeff a) =
      a • branchDerivativeAmbientCLM (minimalSteadyProfile a) := by
  rw [minimalSteadyPopulationCoeff_formula]
  change
    WA.wD
        (1 + a •
          branchSpaceAmbientCLM (minimalSteadyProfile a)) =
      a • branchDerivativeAmbientCLM (minimalSteadyProfile a)
  rw [wD_add, wD_one, zero_add, wD_real_smul]
  rfl
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem derivative21_minimalSteadySignalCoeff (a : ℝ) :
    derivative21CLM (minimalSteadySignalCoeff a) =
      a • branchDerivResolvedAmbient21CLM
        (minimalSteadyProfile a) := by
  rw [minimalSteadySignalCoeff_formula]
  change
    WA.wD
        (1 + a •
          signalResolverAmbientCLM (minimalSteadyProfile a)) =
      a • branchDerivResolvedAmbient21CLM
        (minimalSteadyProfile a)
  rw [wD_add, wD_one, zero_add, wD_real_smul,
    show WA.wD
        (signalResolverAmbientCLM (minimalSteadyProfile a)) =
          branchDerivResolvedAmbient21CLM
            (minimalSteadyProfile a) by
      exact derivative21_signalResolverAmbient
        (minimalSteadyProfile a)]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem minimalSteadyPhysicalFluxResidual_eq_amplitude (a : ℝ) :
    minimalSteadyPhysicalFluxResidual a =
      a • blownPolynomialFluxResidual
        (minimalSteadyBranchPoint a) := by
  unfold minimalSteadyPhysicalFluxResidual
    blownPolynomialFluxResidual
  rw [derivative21_minimalSteadyPopulationCoeff,
    derivative21_minimalSteadySignalCoeff]
  change
    incl21 (blownDenominator (minimalSteadyBranchPoint a)) *
          (a • branchDerivativeAmbientCLM
            (minimalSteadyProfile a)) -
        minimalSteadySensitivity a •
          (incl21 (minimalSteadyPopulationCoeff a ^ 3) *
            (a • branchDerivResolvedAmbient21CLM
              (minimalSteadyProfile a))) =
      a •
        (incl21 (blownDenominator (minimalSteadyBranchPoint a)) *
            branchDerivativeAmbientCLM
              (minimalSteadyProfile a) -
          minimalSteadySensitivity a •
            (incl21 (minimalSteadyPopulationCoeff a ^ 3) *
              branchDerivResolvedAmbient21CLM
                (minimalSteadyProfile a)))
  rw [mul_smul_comm, mul_smul_comm, smul_sub,
    smul_smul, smul_smul]
  congr 2
  ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem eventually_minimalSteadyPhysicalFluxResidual_zero :
    ∀ᶠ a in 𝓝 (0 : ℝ),
      minimalSteadyPhysicalFluxResidual a = 0 := by
  filter_upwards
    [eventually_blownPolynomialFluxResidual_branch] with a hzero
  rw [minimalSteadyPhysicalFluxResidual_eq_amplitude,
    hzero, smul_zero]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
@[simp]
theorem toZero_incl21 (a : WA 2) :
    WA.toZero (incl21 a) = WA.toZero a := by
  apply WA.ext
  rfl
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem minimalSteadyDenominator_staticEval (a x : ℝ) :
    staticEval
        (blownDenominator (minimalSteadyBranchPoint a)) x =
      1 + minimalSteadySignal a x := by
  have hcoeff :
      blownDenominator (minimalSteadyBranchPoint a) =
        1 + minimalSteadySignalCoeff a := by
    unfold minimalSteadySignalCoeff
    abel
  rw [hcoeff,
    congrFun (staticEval_add 1
      (minimalSteadySignalCoeff a)) x,
    Pi.add_apply, congrFun (staticEval_one 2) x]
  rfl
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem evalC_minimalSteadyDenominator (a x : ℝ) :
    WA.evalC
        (WA.toZero
          (incl21
            (blownDenominator (minimalSteadyBranchPoint a))))
        (x : WA.Circ) =
      ((1 + minimalSteadySignal a x : ℝ) : ℂ) := by
  rw [toZero_incl21]
  have heval :=
    evalC_evenReal_eq_ofReal_staticEval
      (blownDenominatorEvenReal
        (minimalSteadyBranchPoint a)) x
  change
    WA.evalC
        (WA.toZero
          (blownDenominator (minimalSteadyBranchPoint a)))
        (x : WA.Circ) =
      ((staticEval
        (blownDenominator (minimalSteadyBranchPoint a)) x : ℝ) : ℂ)
      at heval
  rw [heval, minimalSteadyDenominator_staticEval]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem evalC_derivative21_minimalSteadyPopulation (a x : ℝ) :
    WA.evalC
        (WA.toZero
          (derivative21CLM (minimalSteadyPopulationCoeff a)))
        (x : WA.Circ) =
      ((deriv (minimalSteadyPopulation a) x : ℝ) : ℂ) := by
  change
    WA.evalC
        (WA.toZero
          (WA.wD (minimalSteadyPopulationCoeff a)))
        (x : WA.Circ) =
      ((deriv
        (staticEval (minimalSteadyPopulationCoeff a)) x : ℝ) : ℂ)
  exact
    evalC_wD_evenReal_eq_ofReal_deriv
      (minimalSteadyPopulationEvenReal a) x
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem evalC_derivative21_minimalSteadySignal (a x : ℝ) :
    WA.evalC
        (WA.toZero
          (derivative21CLM (minimalSteadySignalCoeff a)))
        (x : WA.Circ) =
      ((deriv (minimalSteadySignal a) x : ℝ) : ℂ) := by
  change
    WA.evalC
        (WA.toZero
          (WA.wD (minimalSteadySignalCoeff a)))
        (x : WA.Circ) =
      ((deriv
        (staticEval (minimalSteadySignalCoeff a)) x : ℝ) : ℂ)
  exact
    evalC_wD_evenReal_eq_ofReal_deriv
      (minimalSteadySignalEvenReal a) x
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem evalC_minimalSteadyPopulation_cube (a x : ℝ) :
    WA.evalC
        (WA.toZero
          (incl21 (minimalSteadyPopulationCoeff a ^ 3)))
        (x : WA.Circ) =
      ((minimalSteadyPopulation a x ^ 3 : ℝ) : ℂ) := by
  rw [toZero_incl21, evalC_toZero_pow]
  have heval :=
    evalC_evenReal_eq_ofReal_staticEval
      (minimalSteadyPopulationEvenReal a) x
  change
    WA.evalC
        (WA.toZero (minimalSteadyPopulationCoeff a))
        (x : WA.Circ) =
      ((minimalSteadyPopulation a x : ℝ) : ℂ) at heval
  rw [heval]
  norm_cast
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem evalC_minimalSteadyPhysicalFluxResidual (a x : ℝ) :
    WA.evalC
        (WA.toZero (minimalSteadyPhysicalFluxResidual a))
        (x : WA.Circ) =
      (((1 + minimalSteadySignal a x) *
          deriv (minimalSteadyPopulation a) x -
        minimalSteadySensitivity a *
          minimalSteadyPopulation a x ^ 3 *
            deriv (minimalSteadySignal a) x : ℝ) : ℂ) := by
  unfold minimalSteadyPhysicalFluxResidual
  rw [evalC_toZero_sub, evalC_toZero_mul,
    evalC_minimalSteadyDenominator,
    evalC_derivative21_minimalSteadyPopulation,
    evalC_toZero_real_smul, evalC_toZero_mul,
    evalC_minimalSteadyPopulation_cube,
    evalC_derivative21_minimalSteadySignal]
  push_cast
  ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem minimalSteady_polynomial_zeroFlux
    {a : ℝ} (hzero : minimalSteadyPhysicalFluxResidual a = 0)
    (x : ℝ) :
    (1 + minimalSteadySignal a x) *
          deriv (minimalSteadyPopulation a) x -
        minimalSteadySensitivity a *
          minimalSteadyPopulation a x ^ 3 *
            deriv (minimalSteadySignal a) x = 0 := by
  have hc :
      (((1 + minimalSteadySignal a x) *
            deriv (minimalSteadyPopulation a) x -
          minimalSteadySensitivity a *
            minimalSteadyPopulation a x ^ 3 *
              deriv (minimalSteadySignal a) x : ℝ) : ℂ) = 0 := by
    calc
      (((1 + minimalSteadySignal a x) *
              deriv (minimalSteadyPopulation a) x -
            minimalSteadySensitivity a *
              minimalSteadyPopulation a x ^ 3 *
                deriv (minimalSteadySignal a) x : ℝ) : ℂ) =
          WA.evalC
            (WA.toZero (minimalSteadyPhysicalFluxResidual a))
            (x : WA.Circ) :=
        (evalC_minimalSteadyPhysicalFluxResidual a x).symm
      _ = WA.evalC (WA.toZero (0 : WA 1)) (x : WA.Circ) := by
        rw [hzero]
      _ = 0 := by rw [toZero_zero, map_zero]; rfl
  exact_mod_cast hc
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem minimalSteady_zeroFlux
    {a : ℝ} (hzero : minimalSteadyPhysicalFluxResidual a = 0)
    (hv : ∀ x : ℝ, 0 < minimalSteadySignal a x)
    (x : ℝ) :
    deriv (minimalSteadyPopulation a) x =
      (minimalSteadySensitivity a *
          minimalSteadyPopulation a x ^ 3 *
            deriv (minimalSteadySignal a) x) /
        (1 + minimalSteadySignal a x) := by
  have hden : 1 + minimalSteadySignal a x ≠ 0 := by
    nlinarith [hv x]
  apply (eq_div_iff hden).2
  have hpoly := minimalSteady_polynomial_zeroFlux hzero x
  nlinarith
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem minimalSteadyPopulation_equation
    {a : ℝ} (hzero : minimalSteadyPhysicalFluxResidual a = 0)
    (hv : ∀ x : ℝ, 0 < minimalSteadySignal a x)
    (x : ℝ) :
    deriv (deriv (minimalSteadyPopulation a)) x -
      minimalSteadySensitivity a *
        deriv
          (fun y =>
            minimalSteadyPopulation a y ^ 3 *
                deriv (minimalSteadySignal a) y /
              (1 + minimalSteadySignal a y)) x = 0 := by
  have hfun :
      deriv (minimalSteadyPopulation a) =
        fun y =>
          minimalSteadySensitivity a *
            (minimalSteadyPopulation a y ^ 3 *
                deriv (minimalSteadySignal a) y /
              (1 + minimalSteadySignal a y)) := by
    funext y
    rw [minimalSteady_zeroFlux hzero hv y]
    ring
  have hderiv :=
    congrArg (fun f : ℝ → ℝ => deriv f x) hfun
  change
    deriv (deriv (minimalSteadyPopulation a)) x =
      deriv
        (fun y =>
          minimalSteadySensitivity a *
            (minimalSteadyPopulation a y ^ 3 *
                deriv (minimalSteadySignal a) y /
              (1 + minimalSteadySignal a y))) x at hderiv
  rw [deriv_const_mul_field] at hderiv
  linarith
end Chemotaxis.M3Counterexample
end
end

section
noncomputable section
namespace Chemotaxis.M3Counterexample
open Filter Set Topology
open Chemotaxis.Wiener
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem minimalSteadyBranch_is_classical
    {a : ℝ} (hzero : minimalSteadyPhysicalFluxResidual a = 0)
    (hpos :
      (∀ x : ℝ, 0 < minimalSteadyPopulation a x) ∧
        ∀ x : ℝ, 0 < minimalSteadySignal a x) :
    PositiveNeumannMinimalSteadyM3
      (minimalSteadySensitivity a)
      (minimalSteadyPopulation a)
      (minimalSteadySignal a) where
  population_contDiff_two :=
    minimalSteadyPopulation_contDiff_two a
  signal_contDiff_two :=
    minimalSteadySignal_contDiff_two a
  population_pos := hpos.1
  signal_pos := hpos.2
  population_neumann_zero :=
    minimalSteadyPopulation_neumann_zero a
  population_neumann_one :=
    minimalSteadyPopulation_neumann_one a
  signal_neumann_zero :=
    minimalSteadySignal_neumann_zero a
  signal_neumann_one :=
    minimalSteadySignal_neumann_one a
  population_equation :=
    minimalSteadyPopulation_equation hzero hpos.2
  signal_equation :=
    minimalSteadySignal_equation a
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem exists_minimalSteady_positive_subcritical_amplitude :
    ∃ a : ℝ,
      0 < a ∧
      0 < minimalSteadySensitivity a ∧
      minimalSteadySensitivity a < minimalChiLin ∧
      ((∀ x : ℝ, 0 < minimalSteadyPopulation a x) ∧
        ∀ x : ℝ, 0 < minimalSteadySignal a x) ∧
      minimalSteadyPhysicalFluxResidual a = 0 := by
  have hpos :
      ∀ᶠ a in 𝓝[>] (0 : ℝ),
        (∀ x : ℝ, 0 < minimalSteadyPopulation a x) ∧
          ∀ x : ℝ, 0 < minimalSteadySignal a x :=
    eventually_minimalSteady_profiles_positive.filter_mono inf_le_left
  have hflux :
      ∀ᶠ a in 𝓝[>] (0 : ℝ),
        minimalSteadyPhysicalFluxResidual a = 0 :=
    eventually_minimalSteadyPhysicalFluxResidual_zero.filter_mono
      inf_le_left
  have hall :
      ∀ᶠ a in 𝓝[>] (0 : ℝ),
        (0 < minimalSteadySensitivity a ∧
          minimalSteadySensitivity a < minimalChiLin) ∧
        ((∀ x : ℝ, 0 < minimalSteadyPopulation a x) ∧
          ∀ x : ℝ, 0 < minimalSteadySignal a x) ∧
        minimalSteadyPhysicalFluxResidual a = 0 := by
    filter_upwards
      [eventually_minimalSteadySensitivity_bounds_right,
        hpos, hflux] with a hχ hp hf
    exact ⟨hχ, hp, hf⟩
  rcases (nhdsGT_basis (0 : ℝ)).eventually_iff.mp hall with
    ⟨δ, hδ, hallδ⟩
  let a : ℝ := δ / 2
  have ha0 : 0 < a := by
    dsimp [a]
    linarith
  have haδ : a < δ := by
    dsimp [a]
    linarith
  rcases hallδ ⟨ha0, haδ⟩ with ⟨hχ, hp, hf⟩
  exact ⟨a, ha0, hχ.1, hχ.2, hp, hf⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem stationaryEllipticOrbit_of_minimalSteady
    {χ : ℝ} {u v : ℝ → ℝ}
    (hsteady : PositiveNeumannMinimalSteadyM3 χ u v)
    (hmass : (∫ x in (0 : ℝ)..1, u x) = 1)
    {Cu Cv : ℝ}
    (huBound : ∀ x : ℝ, |u x| ≤ Cu)
    (hvBound : ∀ x : ℝ, |v x| ≤ Cv) :
    BoundedMassOneMinimalEllipticOrbitM3 χ
      (stationaryPopulationOrbit u)
      (stationarySignalOrbit v) where
  population_time_contDiff_one := fun _ => contDiff_const
  signal_time_contDiff_one := fun _ => contDiff_const
  population_space_contDiff_two := fun _ =>
    hsteady.population_contDiff_two
  signal_space_contDiff_two := fun _ =>
    hsteady.signal_contDiff_two
  population_pos := fun _ => hsteady.population_pos
  signal_pos := fun _ => hsteady.signal_pos
  population_neumann_zero := fun _ =>
    hsteady.population_neumann_zero
  population_neumann_one := fun _ =>
    hsteady.population_neumann_one
  signal_neumann_zero := fun _ =>
    hsteady.signal_neumann_zero
  signal_neumann_one := fun _ =>
    hsteady.signal_neumann_one
  population_equation := by
    intro t x
    simpa only [stationaryPopulationOrbit,
      stationarySignalOrbit, deriv_const] using
        (hsteady.population_equation x).symm
  signal_equation := by
    intro t x
    simpa only [stationaryPopulationOrbit,
      stationarySignalOrbit] using
        (hsteady.signal_equation x).symm
  population_mass := fun _ => hmass
  population_bounded := ⟨Cu, fun _ => huBound⟩
  signal_bounded := ⟨Cv, fun _ => hvBound⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem nonconstant_stationaryOrbit_refutes_globalAttraction_elliptic
    {χ : ℝ} {u v : ℝ → ℝ}
    (hsteady : PositiveNeumannMinimalSteadyM3 χ u v)
    (hmass : (∫ x in (0 : ℝ)..1, u x) = 1)
    {Cu Cv : ℝ}
    (huBound : ∀ x : ℝ, |u x| ≤ Cu)
    (hvBound : ∀ x : ℝ, |v x| ≤ Cv)
    (hnonconstant : ¬ ∀ x y : ℝ, u x = u y) :
    ¬ MinimalEquilibriumGloballyAttractsBoundedMassOneEllipticOrbitsM3 χ := by
  intro hglobal
  have horbit :=
    stationaryEllipticOrbit_of_minimalSteady hsteady hmass huBound hvBound
  have hex : ∃ x : ℝ, u x ≠ 1 := by
    by_contra hnone
    apply hnonconstant
    intro x y
    have hx : u x = 1 := by
      by_contra hx
      exact hnone ⟨x, hx⟩
    have hy : u y = 1 := by
      by_contra hy
      exact hnone ⟨y, hy⟩
    exact hx.trans hy.symm
  rcases hex with ⟨x, hx⟩
  have hlimit :
      Tendsto (fun _ : ℝ => u x) atTop (𝓝 1) := by
    simpa only [stationaryPopulationOrbit] using
      (hglobal
        (stationaryPopulationOrbit u)
        (stationarySignalOrbit v) horbit x).1
  have hconstant :
      Tendsto (fun _ : ℝ => u x) atTop (𝓝 (u x)) :=
    tendsto_const_nhds
  exact hx (tendsto_nhds_unique hconstant hlimit)
end Chemotaxis.M3Counterexample
end
end

open Chemotaxis
open Chemotaxis.M3Counterexample
open Filter Set Topology
open Chemotaxis.Wiener
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint

theorem solution :
    ∃ χ : ℝ,
      0 < χ ∧
      χ < minimalChiLin ∧
      ¬ MinimalEquilibriumGloballyAttractsBoundedMassOneEllipticOrbitsM3 χ := by
  rcases exists_minimalSteady_positive_subcritical_amplitude with
    ⟨a, ha, hχpos, hχlt, hprofiles, hflux⟩
  let u := minimalSteadyPopulation a
  let v := minimalSteadySignal a
  have hsteady :
      PositiveNeumannMinimalSteadyM3
        (minimalSteadySensitivity a) u v := by
    exact minimalSteadyBranch_is_classical hflux hprofiles
  have huBound :
      ∀ x : ℝ,
        |u x| ≤ ‖minimalSteadyPopulationCoeff a‖ := by
    intro x
    exact abs_staticEval_le_norm
      (minimalSteadyPopulationCoeff a) x
  have hvBound :
      ∀ x : ℝ,
        |v x| ≤ ‖minimalSteadySignalCoeff a‖ := by
    intro x
    exact abs_staticEval_le_norm
      (minimalSteadySignalCoeff a) x
  refine ⟨minimalSteadySensitivity a, hχpos, hχlt, ?_⟩
  exact
    nonconstant_stationaryOrbit_refutes_globalAttraction_elliptic
      hsteady (minimalSteadyPopulation_mass a)
      huBound hvBound
      (minimalSteadyPopulation_nonconstant ha.ne')
