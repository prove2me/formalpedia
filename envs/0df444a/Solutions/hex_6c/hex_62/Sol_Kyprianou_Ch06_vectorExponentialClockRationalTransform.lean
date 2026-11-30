-- Prove2me | solution 1 for Kyprianou.Ch06.vectorExponentialClockRationalTransform
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T23:44:44.343449+00:00
-- url     : https://prove2.me/submissions/2c701fa9-2bcc-47bb-a603-58fd5ea71b65

import Definitions.hex_85.hex_3c.Def_Kyprianou_Ch06_TimePositionCharFun
import Definitions.hex_b8.hex_3b.Def_Kyprianou_Ch06_VectorLevyProcess
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Instances.NNReal.Lemmas
import Theorems.hex_1f.hex_2c.Thm_Kyprianou_Ch06_countableIndependentClockMixing
import Theorems.hex_29.hex_41.Thm_Kyprianou_Ch06_exponentialClockComplexLaplaceTransform
import Theorems.hex_3f.hex_05.Thm_Kyprianou_Ch06_exponentialClockRealMeasureLaw
open MeasureTheory Filter ProbabilityTheory Set
open scoped NNReal ENNReal Topology BigOperators
set_option autoImplicit false
open Kyprianou.Ch06
private theorem localRightGrid :
    ∃ (idx : Nat → NNReal → Nat) (grid : Nat → Nat → NNReal),
      (∀ k, Measurable (idx k)) ∧
      (∀ t k, t ≤ grid k (idx k t)) ∧
      (∀ t, Tendsto (fun k => grid k (idx k t)) atTop (𝓝[Set.Ici t] t)) := by
  let idx : Nat → NNReal → Nat := fun k t => Nat.ceil ((k+1 : Real) * (t : Real))
  let grid : Nat → Nat → NNReal := fun k n => (n : NNReal) / (k+1 : NNReal)
  refine ⟨idx, grid, ?_, ?_, ?_⟩
  · intro k
    exact Nat.measurable_ceil.comp (by fun_prop)
  · intro t k
    change t ≤ (idx k t : NNReal) / (k+1 : NNReal)
    rw [le_div_iff₀ (by positivity)]
    have h : (t : Real) * (k+1 : Real) ≤ (idx k t : Real) := by
      simpa [idx, mul_comm] using Nat.le_ceil ((k+1 : Real) * (t : Real))
    exact_mod_cast h
  · intro t
    have hlo (k : Nat) : (t : Real) ≤ (grid k (idx k t) : Real) := by
      change (t : Real) ≤ (idx k t : Real) / (k+1 : Real)
      rw [le_div_iff₀ (by positivity)]
      have h := Nat.le_ceil ((k+1 : Real) * (t : Real))
      simpa [idx, mul_comm] using h
    have hhi (k : Nat) : (grid k (idx k t) : Real) ≤ (t : Real) + 1/(k+1 : Real) := by
      change (idx k t : Real) / (k+1 : Real) ≤ _
      rw [div_le_iff₀ (by positivity)]
      have h := Nat.ceil_lt_add_one (a := (k+1 : Real) * (t : Real)) (by positivity)
      dsimp [idx]
      calc
        _ ≤ (k+1 : Real) * (t : Real) + 1 := h.le
        _ = _ := by field_simp
    have hzero : Tendsto (fun k : Nat => (1 : Real)/(k+1 : Real)) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := Real))
    have hupper : Tendsto (fun k : Nat => (t : Real) + 1/(k+1 : Real))
        atTop (𝓝 (t : Real)) := by simpa using tendsto_const_nhds.add hzero
    have hreal := tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hupper hlo hhi
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, Eventually.of_forall fun k => ?_⟩
    · exact NNReal.tendsto_coe.mp hreal
    · exact_mod_cast hlo k

private theorem localClockLimit {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (e : Omega → NNReal) (he : Measurable e)
    (Y : NNReal → Omega → Complex)
    (hY : ∀ t, Measurable (Y t))
    (hBound : ∀ t w, ‖Y t w‖ ≤ 1)
    (hRC : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt
      (fun s => Y s w) (Set.Ici t) t)
    (idx : Nat → NNReal → Nat) (grid : Nat → Nat → NNReal)
    (hi : ∀ k, Measurable (idx k))
    (hgrid : ∀ t, Tendsto (fun k => grid k (idx k t)) atTop (𝓝[Set.Ici t] t))
    (hMix : ∀ k, (∫ w, Y (grid k (idx k (e w))) w ∂P) =
      ∫ w, (∫ v, Y (grid k (idx k (e w))) v ∂P) ∂P) :
    (∫ w, Y (e w) w ∂P) = ∫ w, (∫ v, Y (e w) v ∂P) ∂P := by
  let t := fun k w => grid k (idx k (e w))
  have hleft : ∀ k, Measurable (fun w => Y (t k w) w) := by
    intro k
    exact (measurable_from_prod_countable_right (f := fun z : Nat × Omega => Y (grid k z.1) z.2)
      (fun n => hY (grid k n))).comp (((hi k).comp he).prodMk measurable_id)
  have hright : ∀ k, Measurable (fun w => ∫ v, Y (t k w) v ∂P) := by
    intro k
    exact (measurable_of_countable
      (fun n => ∫ v, Y (grid k n) v ∂P)).comp ((hi k).comp he)
  have hb (s : NNReal) : ‖∫ v, Y s v ∂P‖ ≤ 1 := by
    calc
      _ ≤ ∫ v, ‖Y s v‖ ∂P := norm_integral_le_integral_norm _
      _ ≤ ∫ _v : Omega, (1 : Real) ∂P :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
          (integrable_const _) (Eventually.of_forall (hBound s))
      _ = 1 := by simp
  have hl := tendsto_integral_of_dominated_convergence (μ := P)
    (F := fun k w => Y (t k w) w) (f := fun w => Y (e w) w)
    (fun _ => 1) (fun k => (hleft k).aestronglyMeasurable)
    (integrable_const _) (fun k => Eventually.of_forall fun w => hBound (t k w) w)
    (by filter_upwards [hRC] with w hw
        exact (hw (e w)).tendsto.comp (hgrid (e w)))
  have hr := tendsto_integral_of_dominated_convergence (μ := P)
    (F := fun k w => ∫ v, Y (t k w) v ∂P)
    (f := fun w => ∫ v, Y (e w) v ∂P)
    (fun _ => 1) (fun k => (hright k).aestronglyMeasurable)
    (integrable_const _) (fun k => Eventually.of_forall fun w => hb (t k w))
    (Eventually.of_forall fun w => by
      apply tendsto_integral_of_dominated_convergence (μ := P) (fun _ => 1)
      · exact fun k => (hY (t k w)).aestronglyMeasurable
      · exact integrable_const _
      · exact fun k => Eventually.of_forall (hBound (t k w))
      · filter_upwards [hRC] with v hv
        exact (hv (e w)).tendsto.comp (hgrid (e w)))
  have hEq : (fun k => ∫ w, Y (t k w) w ∂P) =
      (fun k => ∫ w, ∫ v, Y (t k w) v ∂P ∂P) := funext hMix
  rw [hEq] at hl
  exact tendsto_nhds_unique hl hr

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (d : Nat) (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → (Fin d → Real))
    (e : Omega → NNReal) (p : Real)
    (psi : (Fin d → Real) → Complex)
    (hp : 0 < p)
    (hX : IsVectorLevyProcess d P X)
    (hExp : ∀ t : NNReal,
      P {omega | t < e omega} =
        ENNReal.ofReal (Real.exp (-p * (t : Real))))
    (hExpIndependent :
      ∀ (k : Nat) (times : Fin k → NNReal)
        (A : Fin k → Set (Fin d → Real)) (B : Set NNReal),
        (∀ i, MeasurableSet (A i)) → MeasurableSet B →
        P {omega | e omega ∈ B ∧
          (∀ i : Fin k, X (times i) omega ∈ A i)} =
          P {omega | e omega ∈ B} *
          P {omega | ∀ i : Fin k, X (times i) omega ∈ A i})
    (hPsi : ∀ (t : NNReal) (theta : Fin d → Real),
      (∫ omega,
        Complex.exp (Complex.I *
          (↑(∑ i : Fin d, theta i * X t omega i) : Complex)) ∂P) =
      Complex.exp (-(↑(t : Real) : Complex) * psi theta))
    (hJointMeas : Measurable
      (fun omega => (e omega, X (e omega) omega))) :
    let mu : Measure (NNReal × (Fin d → Real)) :=
      Measure.map (fun omega => (e omega, X (e omega) omega)) P
    (∀ (vartheta : Real) (theta : Fin d → Real),
      TimePositionCharFun d mu vartheta theta =
        (↑p : Complex) /
          ((↑p : Complex) -
            Complex.I * (↑vartheta : Complex) + psi theta)) := by
  dsimp only
  intro vartheta theta
  have he : Measurable e := measurable_fst.comp hJointMeas
  let F : NNReal × (Fin d → Real) → Complex := fun z =>
    Complex.exp (Complex.I * (↑(vartheta * (z.1 : Real) +
      ∑ i : Fin d, theta i * z.2 i) : Complex))
  let Y : NNReal → Omega → Complex := fun t w => F (t, X t w)
  have hF : Continuous F := by dsimp [F]; fun_prop
  have hY (t : NNReal) : Measurable (Y t) :=
    hF.measurable.comp (measurable_const.prodMk (hX.1 t))
  have hb (t : NNReal) (w : Omega) : ‖Y t w‖ ≤ 1 := by
    simp [Y, F, Complex.norm_exp, Complex.mul_re]
  have hRC : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun s => Y s w) (Set.Ici t) t := by
    filter_upwards [hX.2.2.2.2] with w hw
    intro t
    have hc : ContinuousWithinAt (fun s => X s w) (Set.Ici t) t :=
      continuousWithinAt_pi.mpr (fun i => (hw i t).1)
    exact hF.continuousAt.comp_continuousWithinAt (continuousWithinAt_id.prodMk hc)
  have hInd (t : NNReal) : IndepFun e (X t) P := by
    apply indepFun_iff_measure_inter_preimage_eq_mul.mpr
    intro B A hB hA
    have hh := hExpIndependent 1 (fun _ => t) (fun _ => A) B (fun _ => hA) hB
    simpa [Set.preimage, Set.inter_def, Fin.forall_fin_one] using hh
  obtain ⟨idx, grid, hi, _, hg⟩ := localRightGrid
  have hm (k : Nat) :
      (∫ w, Y (grid k (idx k (e w))) w ∂P) =
        ∫ w, ∫ v, Y (grid k (idx k (e w))) v ∂P ∂P := by
    apply Kyprianou.Ch06.countableIndependentClockMixing P (fun w => idx k (e w))
      ((hi k).comp he) (fun n => Y (grid k n)) (fun n => hY _) (fun n => hb _)
    intro n
    exact (hInd (grid k n)).comp (hi k) (hF.measurable.comp
      (measurable_const.prodMk measurable_id))
  have hmix := localClockLimit P e he Y hY hb hRC idx grid hi hg hm
  let z : Complex := psi theta - Complex.I * (vartheta : Complex)
  have hz : 0 ≤ z.re := by
    have h := norm_integral_le_integral_norm (μ := P)
      (fun w => Complex.exp (Complex.I *
        (↑(∑ i : Fin d, theta i * X 1 w i) : Complex)))
    have hnorm (x : Real) : ‖Complex.exp (Complex.I * (x : Complex))‖ = 1 := by
      simp [Complex.norm_exp, Complex.mul_re]
    simp_rw [hnorm] at h
    have hOne : (∫ _w : Omega, (1 : Real) ∂P) = 1 := by simp
    rw [hOne] at h
    rw [hPsi 1 theta, Complex.norm_exp] at h
    have hh := Real.exp_le_one_iff.mp h
    simpa [z, Complex.sub_re, Complex.mul_re, Complex.mul_im] using hh
  have hMarg (t : NNReal) : (∫ w, Y t w ∂P) = Complex.exp (-z * (t : Real)) := by
    calc
      _ = ∫ w, Complex.exp (Complex.I * (↑(vartheta * (t : Real)) : Complex)) *
          Complex.exp (Complex.I * (↑(∑ i : Fin d, theta i * X t w i) : Complex)) ∂P := by
        apply integral_congr_ae
        filter_upwards [] with w
        dsimp [Y, F]
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      _ = _ := by
        rw [integral_const_mul, hPsi, ← Complex.exp_add]
        congr 1
        push_cast
        dsimp [z]
        ring
  have heq : (∫ w, ∫ v, Y (e w) v ∂P ∂P) =
      ∫ w, Complex.exp (-z * (e w : Real)) ∂P := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun w => hMarg (e w))
  unfold TimePositionCharFun
  change (∫ x, F x ∂Measure.map (fun w => (e w, X (e w) w)) P) = _
  rw [integral_map hJointMeas.aemeasurable hF.measurable.aestronglyMeasurable]
  change (∫ w, Y (e w) w ∂P) = _
  rw [hmix, heq]
  have hLaw := Kyprianou.Ch06.exponentialClockRealMeasureLaw P e he p hp hExp
  have hmap := integral_map (μ := P) (φ := fun w => (e w : Real))
    (show AEMeasurable (fun w => (e w : Real)) P from (by fun_prop))
    (f := fun t : Real => Complex.exp (-z * (t : Complex)))
    (by fun_prop)
  rw [← hmap, hLaw,
    Kyprianou.Ch06.exponentialClockComplexLaplaceTransform p hp z hz]
  congr 1
  dsimp [z]
  ring

