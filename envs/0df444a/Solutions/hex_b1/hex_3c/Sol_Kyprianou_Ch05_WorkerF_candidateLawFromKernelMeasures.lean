-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerF.candidateLawFromKernelMeasures
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T09:45:08.431891+00:00
-- url     : https://prove2.me/submissions/b8f6c56b-626b-4507-95b4-1cd2ad01e78e

import Theorems.hex_40.hex_94.Thm_Kyprianou_Ch05_WorkerF_positiveMixturePackage
import Theorems.hex_0c.hex_53.Thm_Kyprianou_Ch05_WorkerF_signedMixtureMomentConvergence
import Theorems.hex_0e.hex_e1.Thm_Kyprianou_Ch05_WorkerF_signedKernelTailCorrection
import Theorems.hex_e0.hex_53.Thm_Kyprianou_Ch05_WorkerF_positivePartLaplaceFromFull
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- Construct the limiting probability measure from the positive exponential and jump kernels. A signed correction proves the coefficient nonnegative; then the mixture has mass one, the required atom, tails, transform and positive-threshold convergence. -/
theorem solution
    (N : ℝ → FiniteMeasure ℝ) (E K : Measure ℝ)
    [IsProbabilityMeasure E] [IsFiniteMeasure K]
    (a m c r J : ℝ) (ha : 0 < a) (hm : 0 ≤ m) (hr : 0 ≤ r) (hJ : 0 ≤ J)
    (T k L : ℝ → ℝ) (F : ℝ → ℝ → ℝ)
    (hT : ∀ u, 0 ≤ u → 0 ≤ T u) (hk : ∀ b, 0 ≤ b → 0 ≤ k b)
    (hTlim : Tendsto T atTop (nhds 0))
    (hMass : m+c+r*J = 1)
    (hNs : ∀ x, (N x : Measure ℝ) (Iio 0) = 0)
    (hNm : ∀ x, (N x).mass = 1)
    (hEs : E (Iio 0) = 0) (hKs : K (Iio 0) = 0)
    (hEa : ∀ u, E {u} = 0) (hKa : ∀ u, K {u} = 0)
    (hKm : K univ = ENNReal.ofReal J)
    (hEt : ∀ u, 0 ≤ u → E (Ioi u) = ENNReal.ofReal (Real.exp (-a*u)))
    (hKt : ∀ u, 0 ≤ u → K (Ioi u) = ENNReal.ofReal (Real.exp (-a*u)*T u))
    (hEl : ∀ b, 0 ≤ b → (∫⁻ z, ENNReal.ofReal (Real.exp (-b*z)) ∂E) =
      ENNReal.ofReal (a/(a+b)))
    (hKl : ∀ b, 0 ≤ b → (∫⁻ z, ENNReal.ofReal (Real.exp (-b*z)) ∂K) = ENNReal.ofReal (k b))
    (hF : ∀ b, 0 ≤ b → ∀ᶠ x in atTop,
      (∫⁻ z, ENNReal.ofReal (Real.exp (-b*z)) ∂(N x : Measure ℝ)) = ENNReal.ofReal (F b x))
    (hLim : ∀ b, 0 ≤ b → Tendsto (F b) atTop (nhds (L b)))
    (hL : ∀ b, 0 ≤ b → L b = m+c*(a/(a+b))+r*k b)
    (hLn : ∀ b, 0 ≤ b → 0 ≤ L b) :
    ∃ G : Measure ℝ, IsProbabilityMeasure G ∧ G (Iio 0) = 0 ∧
      G {0} = ENNReal.ofReal m ∧
      (∀ u, 0 ≤ u → (G (Ioi u)).toReal = Real.exp (-a*u)*(c+r*T u)) ∧
      (∀ b, 0 ≤ b → (∫ z in Ioi (0 : ℝ), Real.exp (-b*z) ∂G) = L b-m) ∧
      (∀ u, 0 < u → Tendsto (fun x => ((N x : Measure ℝ) (Ioi u)).toReal)
        atTop (nhds ((G (Ioi u)).toReal))) := by
  let q : ℝ → ℝ := fun b => a/(a+b)
  have hq (b : ℝ) (hb : 0 ≤ b) : 0 ≤ q b :=
    div_nonneg ha.le (add_nonneg ha.le hb)
  have hcp : 0 ≤ max c 0 := le_max_right _ _
  have hcm : 0 ≤ max (-c) 0 := le_max_right _ _
  obtain ⟨B,hBs,hBa,hBzero,hBm,hBt,hBl⟩ :=
    Kyprianou.Ch05.WorkerF.positiveMixturePackage E K m (max c 0) r hm hcp hr hEs hKs hEa hKa
  obtain ⟨D,hDs,_,_,_,hDt,hDl⟩ :=
    Kyprianou.Ch05.WorkerF.positiveMixturePackage E K 0 (max (-c) 0) 0
      le_rfl hcm le_rfl hEs hKs hEa hKa
  have hBlt (b : ℝ) (hb : 0 ≤ b) :
      (∫⁻ z, ENNReal.ofReal (Real.exp (-b*z)) ∂(B : Measure ℝ)) =
        ENNReal.ofReal (m+max c 0*q b+r*k b) := by
    rw [hBl,hEl b hb,hKl b hb, ← ENNReal.ofReal_mul hcp, ← ENNReal.ofReal_mul hr,
      ← ENNReal.ofReal_add hm (mul_nonneg hcp (hq b hb)),
      ← ENNReal.ofReal_add (add_nonneg hm (mul_nonneg hcp (hq b hb))) (mul_nonneg hr (hk b hb))]
  have hDlt (b : ℝ) (hb : 0 ≤ b) :
      (∫⁻ z, ENNReal.ofReal (Real.exp (-b*z)) ∂(D : Measure ℝ)) =
        ENNReal.ofReal (max (-c) 0*q b) := by
    rw [hDl,hEl b hb, ← ENNReal.ofReal_mul hcm]
    simp [q]
  have hBtail (u : ℝ) (hu : 0 ≤ u) :
      ((B : Measure ℝ) (Ioi u)).toReal = Real.exp (-a*u)*(max c 0+r*T u) := by
    rw [hBt u hu,hEt u hu,hKt u hu, ← ENNReal.ofReal_mul hcp, ← ENNReal.ofReal_mul hr,
      ← ENNReal.ofReal_add (mul_nonneg hcp (Real.exp_pos _).le)
        (mul_nonneg hr (mul_nonneg (Real.exp_pos _).le (hT u hu))),
      ENNReal.toReal_ofReal (add_nonneg (mul_nonneg hcp (Real.exp_pos _).le)
        (mul_nonneg hr (mul_nonneg (Real.exp_pos _).le (hT u hu))))]
    ring
  have hDtail (u : ℝ) (hu : 0 < u) :
      ((D : Measure ℝ) (Ioi u)).toReal = Real.exp (-a*u)*max (-c) 0 := by
    rw [hDt u hu.le,hEt u hu.le]
    simp only [ENNReal.ofReal_zero,zero_mul,add_zero, ← ENNReal.ofReal_mul hcm,
      ENNReal.toReal_ofReal (mul_nonneg hcm (Real.exp_pos _).le)]
    ring
  have hlim (b : ℝ) (hb : 0 ≤ b) :
      Tendsto (F b) atTop (nhds (m+c*q b+r*k b)) := by
    rw [← hL b hb]
    exact hLim b hb
  have hn (b : ℝ) (hb : 0 ≤ b) : 0 ≤ m+c*q b+r*k b := by
    rw [← hL b hb]
    exact hLn b hb
  have hMom := Kyprianou.Ch05.WorkerF.signedMixtureMomentConvergence
    N B D F q k m c r hlim hn hq hF hBlt hDlt
  obtain ⟨hc,hConv⟩ := Kyprianou.Ch05.WorkerF.signedKernelTailCorrection
    N B D 1 a c r ha T hTlim (Eventually.of_forall fun x => (hNm x).le)
    (Eventually.of_forall hNs) hBs hDs hMom (fun u hu => hBzero u (ne_of_gt hu))
    (fun u hu => hBtail u hu.le) hDtail
  have hP : IsProbabilityMeasure (B : Measure ℝ) := by
    constructor
    rw [hBm,measure_univ,hKm,max_eq_left hc,mul_one,
      ← ENNReal.ofReal_mul hr, ← ENNReal.ofReal_add hm hc,
      ← ENNReal.ofReal_add (add_nonneg hm hc) (mul_nonneg hr hJ),hMass,ENNReal.ofReal_one]
  refine ⟨(B : Measure ℝ),hP,hBs,hBa,?_,?_,hConv⟩
  · intro u hu
    simpa only [max_eq_left hc] using hBtail u hu
  · intro b hb
    apply Kyprianou.Ch05.WorkerF.positivePartLaplaceFromFull
      (B : Measure ℝ) b hb hBs (L b) m (hLn b hb) hm hBa
    rw [hBlt b hb,max_eq_left hc,hL b hb]
