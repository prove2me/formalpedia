-- Prove2me | solution 1 for Kyprianou.Ch09.AppellLane.appellStoppedUpperBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T05:21:47.02525+00:00
-- url     : https://prove2.me/submissions/776c1ee1-fb6b-47bd-bded-ea76ce13d878

import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
import Theorems.hex_5e.hex_29.Thm_Kyprianou_Ch09_AppellLane_sourceMonotoneSupKernel
import Theorems.hex_9b.hex_d1.Thm_Kyprianou_Ch09_McKean_sourceStoppedStateJointLaw
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch09.B1
open scoped NNReal ENNReal

/-- Truncating at the largest nonnegative root produces a nonnegative,
nondecreasing reward whose expectation dominates the positive-part power. -/
private theorem privateAppellCandidateDominates {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : Ω → ℝ) (hY : AEMeasurable Y P) (hY0 : ∀ᵐ w ∂P, 0 ≤ Y w)
    (f : ℝ → ℝ) (z : ℝ) (n : ℕ) (hn : 1 ≤ n)
    (hf : Continuous f)
    (hbelow : ∀ u, 0 ≤ u → u < z → f u ≤ 0)
    (habove : ∀ u, z ≤ u → 0 ≤ f u)
    (hinc : MonotoneOn f (Ici z))
    (hmean : ∀ x : ℝ, Integrable (fun w => f (x + Y w)) P ∧
      (∫ w, f (x + Y w) ∂P) = x ^ n) :
    let G := fun u : ℝ => if z ≤ u then f u else 0
    (∀ u : ℝ, 0 ≤ G u) ∧ Monotone G ∧
      ∀ x : ℝ, Integrable (fun w => G (x + Y w)) P ∧
        (max x 0) ^ n ≤ ∫ w, G (x + Y w) ∂P := by
  let G := fun u : ℝ => if z ≤ u then f u else 0
  have hG : ∀ u : ℝ, 0 ≤ G u := by
    intro u
    by_cases hu : z ≤ u
    · simpa [G, hu] using habove u hu
    · simp [G, hu]
  have hmono : Monotone G := by
    intro u v huv
    by_cases hu : z ≤ u
    · have hv := hu.trans huv
      simpa [G, hu, hv] using hinc hu hv huv
    · simpa [G, hu] using hG v
  have hGmeas : Measurable G :=
    Measurable.ite (measurableSet_le measurable_const measurable_id) hf.measurable measurable_const
  refine ⟨hG, hmono, ?_⟩
  intro x
  have hint : Integrable (fun w => G (x + Y w)) P := by
    apply (hmean x).1.mono
      (hGmeas.comp_aemeasurable (aemeasurable_const.add hY)).aestronglyMeasurable
    exact Eventually.of_forall fun w => by
      by_cases h : z ≤ x + Y w <;> simp [G, h]
  refine ⟨hint, ?_⟩
  by_cases hx : 0 ≤ x
  · rw [max_eq_left hx, ← (hmean x).2]
    apply integral_mono_ae (hmean x).1 hint
    filter_upwards [hY0] with w hw
    by_cases h : z ≤ x + Y w
    · simp [G, h]
    · simpa [G, h] using hbelow _ (add_nonneg hx hw) (lt_of_not_ge h)
  · rw [max_eq_right (le_of_not_ge hx), zero_pow (Nat.ne_of_gt (by omega : 0 < n))]
    exact integral_nonneg (fun w => hG (x + Y w))

/-- An unbounded nonnegative reward may still be optimized among all
admissible extended stops: finiteness follows from the kernel bound,
not an artificial bounded-reward or integrable-reward premise. -/
private theorem privateNonnegativeStoppedGainBound {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ≥0 → Ω → ℝ) (g : ℝ → ℝ) (hg : Measurable g) (hg0 : ∀ y, 0 ≤ g y)
    (q x : ℝ) (τ : Ω → WithTop ℝ≥0) (hτ : Measurable τ)
    (hXt : Measurable (fun w => X ((τ w).untopD 0) w)) (b : ℝ) (hb : 0 ≤ b) :
    let T := fun w => (τ w).untopD (0 : ℝ≥0)
    let P' := P.restrict {w | τ w ≠ ⊤}
    ((∫⁻ w, ENNReal.ofReal (Real.exp (-q * (T w : ℝ))) *
       ENNReal.ofReal (g (x + X (T w) w)) ∂P') ≤ ENNReal.ofReal b) →
    Integrable (stoppedGain X g q x (fun _ => 0) τ) P ∧
      (∫ w, stoppedGain X g q x (fun _ => 0) τ w ∂P) ≤ b := by
  intro T P' hBound
  let A := {w | τ w ≠ ⊤}
  let V := stoppedGain X g q x (fun _ => 0) τ
  let v := fun w => Real.exp (-q * (T w : ℝ)) * g (x + X (T w) w)
  have hA : MeasurableSet A := ((measurableSet_singleton _).preimage hτ).compl
  have hv : Measurable v := by
    apply Measurable.mul
    · exact Real.measurable_exp.comp (measurable_const.mul
        (NNReal.continuous_coe.measurable.comp (hτ.untopD (0 : ℝ≥0))))
    · exact hg.comp (measurable_const.add hXt)
  have hV : V = A.indicator v := by
    funext w
    induction h : τ w using WithTop.recTopCoe with
    | top => simp [V, A, h, Set.indicator, stoppedGain]
    | coe t =>
      have hn : (↑t : WithTop ℝ≥0) ≠ ⊤ := WithTop.coe_ne_top
      have hu : (↑t : WithTop ℝ≥0).untopD 0 = t := rfl
      simp [V, A, Set.indicator, stoppedGain, T, v, h]
      rw [if_neg (h.trans_ne hn)]
      rfl
  have hVm : Measurable V := hV ▸ hv.indicator hA
  have hVpos (w : Ω) : 0 ≤ V w := by
    rw [hV]
    exact indicator_nonneg (fun u _ => mul_nonneg (Real.exp_nonneg _) (hg0 _)) _
  have hLin : (∫⁻ w, ENNReal.ofReal (V w) ∂P) =
      ∫⁻ w, ENNReal.ofReal (Real.exp (-q * (T w : ℝ))) *
       ENNReal.ofReal (g (x + X (T w) w)) ∂P' := by
    rw [← lintegral_indicator hA]
    apply lintegral_congr
    intro w
    by_cases hw : w ∈ A
    · rw [hV, indicator_of_mem hw, indicator_of_mem hw]
      exact ENNReal.ofReal_mul (Real.exp_nonneg _)
    · simp [hV, hw]
  have hVI : Integrable V P := ⟨hVm.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hVpos)).2
      (hLin.symm ▸ hBound |>.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hVI,(ENNReal.ofReal_le_ofReal_iff hb).mp ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hVI (Eventually.of_forall hVpos), hLin]
  exact hBound

/-- All admissible stopping rewards are integrable and bounded by the actual
Appell candidate. This is valid for an outer-law clock whenever its observed
maximum is a.e. measurable. -/
theorem solution {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure E) [IsProbabilityMeasure ν]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (e : E → WithTop ℝ≥0) (q : ℝ)
    (hX : SourceModel P X F) (hq : 0 < q) (hExp : ExponentialHorizon ν q e)
    (hY : AEMeasurable (expMaximum X e) (P.prod ν))
    (hY0 : ∀ᵐ p ∂(P.prod ν), 0 ≤ expMaximum X e p)
    (Q : Polynomial ℝ) (n : ℕ) (hn : 1 ≤ n) (z x : ℝ)
    (hbelow : ∀ u, 0 ≤ u → u < z → Q.eval u ≤ 0)
    (habove : ∀ u, z ≤ u → 0 ≤ Q.eval u)
    (hinc : MonotoneOn Q.eval (Ici z))
    (hmean : ∀ s : ℝ, Integrable (fun p => Q.eval (s + expMaximum X e p)) (P.prod ν) ∧
      (∫ p, Q.eval (s + expMaximum X e p) ∂(P.prod ν)) = s ^ n)
    (τ : Ω → WithTop ℝ≥0) (hτ : AdmissibleStop F τ) :
    Integrable (stoppedGain X (powerGain n) q x (fun _ => 0) τ) P ∧
    (∫ w, stoppedGain X (powerGain n) q x (fun _ => 0) τ w ∂P) ≤
      appellCandidateValue P ν X e Q z x := by
  let μ := P.prod ν
  let Y := expMaximum X e
  let G := fun u : ℝ => if z ≤ u then Q.eval u else 0
  let V := appellCandidateValue P ν X e Q z x
  obtain ⟨hG0,hGmono,hDom⟩ := privateAppellCandidateDominates
    μ Y hY hY0 Q.eval z n hn Q.continuous hbelow habove hinc hmean
  have hGm : Measurable G := Q.continuous.measurable.ite
    (measurableSet_le measurable_const measurable_id) measurable_const
  have hV0 : 0 ≤ V := integral_nonneg fun p => hG0 (x+Y p)
  have hLin (s : ℝ) : ENNReal.ofReal (∫ p, G (s+Y p) ∂μ) =
      ∫⁻ p, ENNReal.ofReal (G (s+Y p)) ∂μ :=
    ofReal_integral_eq_lintegral_ofReal (hDom s).1 (Eventually.of_forall fun p => hG0 (s+Y p))
  have hM := Kyprianou.Ch09.AppellLane.sourceMonotoneSupKernel P ν F X e q hX hq hExp hY
    x (ENNReal.ofReal ∘ G) hGm.ennreal_ofReal (fun _ _ h => ENNReal.ofReal_le_ofReal (hGmono h)) τ hτ
  obtain ⟨hτm,hState,_,_⟩ := Kyprianou.Ch09.McKean.sourceStoppedStateJointLaw P F X hX τ hτ
  have hXτ : Measurable (fun w => X ((τ w).untopD 0) w) := measurable_snd.comp hState
  have hpw : Measurable (powerGain n) :=
    ((continuous_id.max continuous_const).pow n).measurable
  refine privateNonnegativeStoppedGainBound P X
    (powerGain n) hpw (fun u => pow_nonneg (le_max_right u 0) n) q x τ hτm hXτ V hV0 ?_
  let T := fun w => (τ w).untopD (0 : ℝ≥0)
  let P' := P.restrict {w | τ w ≠ ⊤}
  change (∫⁻ w, ENNReal.ofReal (Real.exp (-q*(T w : ℝ))) *
      ENNReal.ofReal (powerGain n (x+X (T w) w)) ∂P') ≤ ENNReal.ofReal V
  calc
    _ ≤ ∫⁻ w, ENNReal.ofReal (Real.exp (-q*(T w : ℝ))) *
        (∫⁻ p, ENNReal.ofReal (G ((x+X (T w) w)+Y p)) ∂μ) ∂P' := by
      apply lintegral_mono
      intro w
      dsimp only
      rw [← hLin]
      gcongr
      exact (hDom _).2
    _ ≤ _ := by
      rw [show ENNReal.ofReal V = ∫⁻ p, ENNReal.ofReal (G (x+Y p)) ∂μ from hLin x]
      exact hM
