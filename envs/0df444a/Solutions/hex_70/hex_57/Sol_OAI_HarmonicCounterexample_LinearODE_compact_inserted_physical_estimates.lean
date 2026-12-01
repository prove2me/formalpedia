-- Prove2me | solution 1 for OAI.HarmonicCounterexample.LinearODE.compact_inserted_physical_estimates
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T01:55:11.468097+00:00
-- url     : https://prove2.me/submissions/eb253b2f-f5c7-4a93-8ef6-3e44a50ae2a8

import Mathlib.Algebra.AffineMonoid.UniqueSums
import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Lie.Semisimple.Basic
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Pointwise
import Mathlib.Data.Int.Star
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Rat.Star
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Order.CompletePartialOrder
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.OpenSubgroup
import Definitions.hex_78.hex_9a.Def_OAIQ534HG008

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_Flow
attribute [-instance] _root_.OAI.HarmonicCounterexample.ComplexAngular.complexHomogeneous_finite _root_.OAI.HarmonicCounterexample.Control.piLieRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set

namespace HarmonicCounterexample.LinearODE
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

lemma term_continuous {A : ℝ → E →L[ℝ] E} (hA : Continuous A) (x : E) (n : ℕ) :
    Continuous (term A x n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    have hc := hA.clm_apply ih
    apply continuous_iff_continuousAt.2
    intro t
    exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).continuousAt

lemma term_succ_hasDerivAt {A : ℝ → E →L[ℝ] E} (hA : Continuous A)
    (x : E) (n : ℕ) (t : ℝ) :
    HasDerivAt (term A x (n+1)) (A t (term A x n t)) t := by
  have hc := hA.clm_apply (term_continuous hA x n)
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

lemma term_bound {A : ℝ → E →L[ℝ] E} (hA : Continuous A) {M : ℝ}
    (hM : 0 ≤ M) (hb : ∀ s, ‖A s‖ ≤ M) (x : E) (n : ℕ) (t : ℝ) :
    ‖term A x n t‖ ≤ ‖x‖ * M^n * |t|^n / (n.factorial:ℝ) := by
  induction n generalizing t with
  | zero => simp [term]
  | succ n ih =>
    have hc := hA.clm_apply (term_continuous hA x n)
    have hcf (s : ℝ) : ‖A s (term A x n s)‖ ≤
        (‖x‖*M^(n+1)/(n.factorial:ℝ)) * |s|^n := by
      calc
        _ ≤ ‖A s‖ * ‖term A x n s‖ := (A s).le_opNorm _
        _ ≤ M * (‖x‖*M^n*|s|^n/(n.factorial:ℝ)) :=
          mul_le_mul (hb s) (ih s) (norm_nonneg _) hM
        _ = _ := by rw [pow_succ]; ring
    change ‖∫ s in (0:ℝ)..t, A s (term A x n s)‖ ≤ _
    calc
      _ ≤ ∫ s in Set.uIoc 0 t, ‖A s (term A x n s)‖ :=
        intervalIntegral.norm_integral_le_integral_norm_uIoc
      _ ≤ ∫ s in Set.uIoc 0 t,
          (‖x‖*M^(n+1)/(n.factorial:ℝ)) * |s|^n := by
        apply integral_mono_ae
        · exact (hc.intervalIntegrable 0 t).def'.norm
        · exact ((continuous_const.mul (continuous_abs.pow n)).intervalIntegrable 0 t).def'
        · exact Filter.Eventually.of_forall hcf
      _ = ‖x‖ * M^(n+1) * |t|^(n+1) / ((n+1).factorial:ℝ) := by
        rw [integral_const_mul]
        have hi := integral_pow_abs_sub_uIoc (a := (0:ℝ)) (b := t) (n := n)
        simp only [sub_zero] at hi
        rw [hi, Nat.factorial_succ]
        push_cast
        field_simp



lemma term_summable {A : ℝ → E →L[ℝ] E} (hA : Continuous A) {M : ℝ}
    (hM : 0 ≤ M) (hb : ∀ s, ‖A s‖ ≤ M) (x : E) (t : ℝ) :
    Summable (fun n => term A x n t) := by
  have hs := (Real.summable_pow_div_factorial (M*|t|)).mul_left ‖x‖
  apply hs.of_norm_bounded
  intro n
  simpa only [mul_pow, mul_div_assoc, mul_assoc] using term_bound hA hM hb x n t

lemma flow_eq {A : ℝ → E →L[ℝ] E} (hA : Continuous A) {M : ℝ}
    (hM : 0 ≤ M) (hb : ∀ s, ‖A s‖ ≤ M) (x : E) (t : ℝ) :
    flow A x t = x + ∑' n, term A x (n+1) t := by
  exact (term_summable hA hM hb x t).tsum_eq_zero_add

omit [CompleteSpace E] in
lemma term_zero (A : ℝ → E →L[ℝ] E) (x : E) :
    ∀ n, term A x (n+1) 0 = 0 := by intros; simp [term]

omit [CompleteSpace E] in
lemma flow_initial (A : ℝ → E →L[ℝ] E) (x : E) : flow A x 0 = x := by
  unfold flow
  rw [tsum_eq_single 0]
  · rfl
  · intro n hn
    cases n with
    | zero => contradiction
    | succ n => exact term_zero A x n

/-- A global actual solution, before any positivity, transmission or growth estimates. -/
theorem flow_hasDerivAt {A : ℝ → E →L[ℝ] E} (hA : Continuous A) {M : ℝ}
    (hM : 0 ≤ M) (hb : ∀ s, ‖A s‖ ≤ M) (x : E) (t : ℝ) :
    HasDerivAt (flow A x) (A t (flow A x t)) t := by
  let R : ℝ := |t|+1
  have hR : 0 < R := by dsimp [R] <;> positivity
  have hu : Summable (fun n => (‖x‖*M)*(M*R)^n/(n.factorial:ℝ)) := by
    simpa only [mul_div_assoc] using
      (Real.summable_pow_div_factorial (M*R)).mul_left (‖x‖*M)
  have hbound (n : ℕ) (y : ℝ) (hy : y ∈ Set.Ioo (-R) R) :
      ‖A y (term A x n y)‖ ≤ (‖x‖*M)*(M*R)^n/(n.factorial:ℝ) := by
    have hay : |y| ≤ R := abs_le.2 ⟨hy.1.le, hy.2.le⟩
    calc
      _ ≤ ‖A y‖ * ‖term A x n y‖ := (A y).le_opNorm _
      _ ≤ M * (‖x‖*M^n*|y|^n/(n.factorial:ℝ)) :=
        mul_le_mul (hb y) (term_bound hA hM hb x n y) (norm_nonneg _) hM
      _ ≤ M * (‖x‖*M^n*R^n/(n.factorial:ℝ)) := by
        gcongr
      _ = _ := by rw [mul_pow]; ring
  have hzero : Summable (fun n => term A x (n+1) 0) := by simp only [term_zero]; exact summable_zero
  have ht : t ∈ Set.Ioo (-R) R := by
    dsimp [R]
    constructor <;> linarith [le_abs_self t, neg_abs_le t]
  have hd := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
    (fun n y _ => term_succ_hasDerivAt hA x n y) hbound
    (show (0:ℝ) ∈ Set.Ioo (-R) R by constructor <;> linarith) hzero ht
  have hmap := (A t).map_tsum (term_summable hA hM hb x t)
  change A t (flow A x t) = _ at hmap
  rw [← hmap] at hd
  have he : flow A x = fun y => x + ∑' n, term A x (n+1) y :=
    funext (flow_eq hA hM hb x)
  have hh := hd.const_add x
  rw [← he] at hh
  exact hh


omit [CompleteSpace E] in
lemma solution_unique {A : ℝ → E →L[ℝ] E} {M : ℝ}
    (hM : 0 ≤ M) (hb : ∀ s, ‖A s‖ ≤ M) {f g : ℝ → E} {t₀ : ℝ}
    (hf : ∀ t, HasDerivAt f (A t (f t)) t)
    (hg : ∀ t, HasDerivAt g (A t (g t)) t) (he : f t₀ = g t₀) : f = g := by
  apply ODE_solution_unique_univ (s := fun _ => Set.univ) (K := ⟨M,hM⟩)
    (fun t => ((A t).lipschitz.weaken (hb t)).lipschitzOnWith)
    (fun t => ⟨hf t, Set.mem_univ _⟩) (fun t => ⟨hg t, Set.mem_univ _⟩) he

lemma flow_add {A : ℝ → E →L[ℝ] E} (hA : Continuous A) {M : ℝ}
    (hM : 0 ≤ M) (hb : ∀ s, ‖A s‖ ≤ M) (x y : E) (t : ℝ) :
    flow A (x+y) t = flow A x t + flow A y t := by
  have hd (s : ℝ) : HasDerivAt (fun s => flow A x s + flow A y s)
      (A s (flow A x s + flow A y s)) s := by
    simpa only [map_add, Pi.add_def] using (flow_hasDerivAt hA hM hb x s).add
      (flow_hasDerivAt hA hM hb y s)
  have hh := solution_unique hM hb (flow_hasDerivAt hA hM hb (x+y)) hd
    (t₀ := 0) (by simp only [flow_initial])
  exact congrFun hh t

lemma flow_smul {A : ℝ → E →L[ℝ] E} (hA : Continuous A) {M : ℝ}
    (hM : 0 ≤ M) (hb : ∀ s, ‖A s‖ ≤ M) (c : ℝ) (x : E) (t : ℝ) :
    flow A (c • x) t = c • flow A x t := by
  have hd (s : ℝ) : HasDerivAt (fun s => c • flow A x s)
      (A s (c • flow A x s)) s := by
    simpa only [map_smul, Pi.smul_def] using (flow_hasDerivAt hA hM hb x s).const_smul c
  have hh := solution_unique hM hb (flow_hasDerivAt hA hM hb (c • x)) hd
    (t₀ := 0) (by simp only [flow_initial])
  exact congrFun hh t

end HarmonicCounterexample.LinearODE

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set

namespace HarmonicCounterexample.LinearODE
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma block_apply (A : ℝ → E →L[ℝ] E) (b : ℝ → ℝ) (t : ℝ) (v : E×E) :
    block A b t v = (v.2, A t v.1 - b t • v.2) := rfl

lemma block_eq (A : ℝ → E →L[ℝ] E) (b : ℝ → ℝ) (t : ℝ) :
    block A b t = (ContinuousLinearMap.inl ℝ E E).comp (ContinuousLinearMap.snd ℝ E E) +
      (ContinuousLinearMap.inr ℝ E E).comp
        ((A t).comp (ContinuousLinearMap.fst ℝ E E) - b t • ContinuousLinearMap.snd ℝ E E) := by
  ext v <;> simp [block]

lemma block_continuous {A : ℝ → E →L[ℝ] E} {b : ℝ → ℝ}
    (hA : Continuous A) (hb : Continuous b) : Continuous (block A b) := by
  simp only [funext (block_eq A b)]
  exact continuous_const.add (continuous_const.clm_comp
    ((hA.clm_comp continuous_const).sub (hb.smul continuous_const)))

lemma block_bound {A : ℝ → E →L[ℝ] E} {b : ℝ → ℝ} {MA Mb : ℝ}
    (hMA : 0 ≤ MA) (hMb : 0 ≤ Mb)
    (hA : ∀ t, ‖A t‖ ≤ MA) (hb : ∀ t, |b t| ≤ Mb) (t : ℝ) :
    ‖block A b t‖ ≤ 1+MA+Mb := by
  rw [block, ContinuousLinearMap.opNorm_prod, Prod.norm_def]
  apply max_le
  · exact (ContinuousLinearMap.norm_snd_le ℝ E E).trans (by linarith)
  · calc
      _ ≤ ‖(A t).comp (ContinuousLinearMap.fst ℝ E E)‖ +
            ‖b t • ContinuousLinearMap.snd ℝ E E‖ := norm_sub_le _ _
      _ ≤ ‖A t‖ * ‖ContinuousLinearMap.fst ℝ E E‖ +
            |b t| * ‖ContinuousLinearMap.snd ℝ E E‖ := by
          rw [norm_smul, Real.norm_eq_abs]
          exact add_le_add (ContinuousLinearMap.opNorm_comp_le (A t) (ContinuousLinearMap.fst ℝ E E)) le_rfl
      _ ≤ MA*1+Mb*1 := by
        exact add_le_add
          (mul_le_mul (hA t) (ContinuousLinearMap.norm_fst_le ℝ E E) (norm_nonneg _) hMA)
          (mul_le_mul (hb t) (ContinuousLinearMap.norm_snd_le ℝ E E) (norm_nonneg _) hMb)
      _ ≤ _ := by linarith

lemma value_initial (A : ℝ → E →L[ℝ] E) (b : ℝ → ℝ) (l : ℝ) (x : E) :
    value A b l x 0 = x := by simp [value, phase, flow_initial]

lemma velocity_initial (A : ℝ → E →L[ℝ] E) (b : ℝ → ℝ) (l : ℝ) (x : E) :
    velocity A b l x 0 = l • x := by simp [velocity, phase, flow_initial]

variable [CompleteSpace E]

lemma value_deriv {A : ℝ → E →L[ℝ] E} {b : ℝ → ℝ}
    (hA : Continuous A) (hb : Continuous b) {MA Mb : ℝ}
    (hMA : 0 ≤ MA) (hMb : 0 ≤ Mb)
    (hAn : ∀ t, ‖A t‖ ≤ MA) (hbn : ∀ t, |b t| ≤ Mb) (l : ℝ) (x : E) (t : ℝ) :
    HasDerivAt (value A b l x) (velocity A b l x t) t := by
  have hd := flow_hasDerivAt (block_continuous hA hb) (by positivity : 0 ≤ 1+MA+Mb)
    (block_bound hMA hMb hAn hbn) (x,l • x) t
  exact (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt t hd

lemma velocity_deriv {A : ℝ → E →L[ℝ] E} {b : ℝ → ℝ}
    (hA : Continuous A) (hb : Continuous b) {MA Mb : ℝ}
    (hMA : 0 ≤ MA) (hMb : 0 ≤ Mb)
    (hAn : ∀ t, ‖A t‖ ≤ MA) (hbn : ∀ t, |b t| ≤ Mb) (l : ℝ) (x : E) (t : ℝ) :
    HasDerivAt (velocity A b l x)
      (A t (value A b l x t) - b t • velocity A b l x t) t := by
  have hd := flow_hasDerivAt (block_continuous hA hb) (by positivity : 0 ≤ 1+MA+Mb)
    (block_bound hMA hMb hAn hbn) (x,l • x) t
  exact (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt t hd

end HarmonicCounterexample.LinearODE

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set

namespace HarmonicCounterexample.LinearODE
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Exact matching to the regular Euclidean solution on the entire negative
logarithmic half-line, obtained by uniqueness rather than an asymptotic ansatz. -/
theorem phase_euclidean_tail {A : ℝ → E →L[ℝ] E} {b : ℝ → ℝ}
    (hA : Continuous A) (hb : Continuous b) {MA Mb : ℝ}
    (hMA : 0 ≤ MA) (hMb : 0 ≤ Mb)
    (hAn : ∀ t, ‖A t‖ ≤ MA) (hbn : ∀ t, |b t| ≤ Mb)
    {l B : ℝ} (hAi : ∀ t ≤ 0, ∀ v, A t v = (l*(l+B)) • v)
    (hbi : ∀ t ≤ 0, b t = B) (x : E) {t : ℝ} (ht : t ≤ 0) :
    phase A b l x t = Real.exp (l*t) • (x,l • x) := by
  let f : ℝ → E×E := fun s => Real.exp (l*s) • (x,l • x)
  have hd (s : ℝ) : HasDerivAt (phase A b l x)
      (block A b s (phase A b l x s)) s :=
    flow_hasDerivAt (block_continuous hA hb) (by positivity : 0 ≤ 1+MA+Mb)
      (block_bound hMA hMb hAn hbn) (x,l • x) s
  have hf (s : ℝ) : HasDerivAt f ((Real.exp (l*s)*l) • (x,l • x)) s := by
    change HasDerivAt (fun s => Real.exp (l*s) • (x,l • x)) _ s
    convert (((hasDerivAt_id s).const_mul l).exp).smul_const (x,l • x) using 1 <;> first | rfl | simp only [id_eq, mul_one]
  have hfode (s : ℝ) (hs : s ≤ 0) : HasDerivAt f (block A b s (f s)) s := by
    convert hf s using 1
    all_goals try with_reducible_and_instances rfl
    rw [block_apply]
    dsimp only [f, Prod.smul_fst, Prod.smul_snd]
    rw [hAi s hs, hbi s hs]
    apply Prod.ext
    · simp only [Prod.smul_fst, smul_smul]
    · simp only [Prod.smul_snd, smul_smul]
      module
  have hunique := ODE_solution_unique_of_mem_Icc_left
    (s := fun _ => Set.univ) (K := ⟨1+MA+Mb, by positivity⟩)
    (a := t) (b := 0)
    (fun s _ => ((block A b s).lipschitz.weaken (block_bound hMA hMb hAn hbn s)).lipschitzOnWith)
    (continuous_iff_continuousAt.2 (fun s => (hd s).continuousAt)).continuousOn
    (fun s _ => (hd s).hasDerivWithinAt) (fun _ _ => Set.mem_univ _)
    (continuous_iff_continuousAt.2 (fun s => (hf s).continuousAt)).continuousOn
    (fun s hs => (hfode s hs.2).hasDerivWithinAt) (fun _ _ => Set.mem_univ _)
    (show phase A b l x 0 = f 0 by simp [phase, f, flow_initial])
  exact hunique ⟨le_rfl,ht⟩

lemma value_euclidean_tail {A : ℝ → E →L[ℝ] E} {b : ℝ → ℝ}
    (hA : Continuous A) (hb : Continuous b) {MA Mb : ℝ}
    (hMA : 0 ≤ MA) (hMb : 0 ≤ Mb)
    (hAn : ∀ t, ‖A t‖ ≤ MA) (hbn : ∀ t, |b t| ≤ Mb)
    {l B : ℝ} (hAi : ∀ t ≤ 0, ∀ v, A t v = (l*(l+B)) • v)
    (hbi : ∀ t ≤ 0, b t = B) (x : E) {t : ℝ} (ht : t ≤ 0) :
    value A b l x t = Real.exp (l*t) • x := by
  exact congrArg Prod.fst (phase_euclidean_tail hA hb hMA hMb hAn hbn hAi hbi x ht)

end HarmonicCounterexample.LinearODE

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set

namespace HarmonicCounterexample.LinearODE

lemma integratingWeight_pos (b : ℝ → ℝ) (t : ℝ) : 0 < integratingWeight b t :=
  Real.exp_pos _

lemma integratingWeight_initial (b : ℝ → ℝ) : integratingWeight b 0 = 1 := by
  simp [integratingWeight]

lemma integratingWeight_deriv {b : ℝ → ℝ} (hb : Continuous b) (t : ℝ) :
    HasDerivAt (integratingWeight b) (integratingWeight b t*b t) t := by
  exact (intervalIntegral.integral_hasDerivAt_right (hb.intervalIntegrable 0 t)
    hb.stronglyMeasurable.stronglyMeasurableAtFilter hb.continuousAt).exp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
open scoped InnerProductSpace

/-- Exact weighted energy identity; no invertibility of the value block is assumed. -/
lemma weighted_energy_deriv {A : ℝ → E →L[ℝ] E} {b : ℝ → ℝ}
    (hb : Continuous b) {y z : ℝ → E} {t : ℝ}
    (hy : HasDerivAt y (z t) t)
    (hz : HasDerivAt z (A t (y t)-b t • z t) t) :
    HasDerivAt (fun t => integratingWeight b t * ⟪y t,z t⟫_ℝ)
      (integratingWeight b t*(⟪y t,A t (y t)⟫_ℝ+‖z t‖^2)) t := by
  have hd := (integratingWeight_deriv hb t).fun_mul (hy.inner ℝ hz)
  convert hd using 1 <;> first | rfl |
    (simp only [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq] <;> ring)

lemma weighted_energy_monotone {A : ℝ → E →L[ℝ] E} {b : ℝ → ℝ}
    (hb : Continuous b) (hAp : ∀ t v, 0 ≤ ⟪v,A t v⟫_ℝ) {y z : ℝ → E}
    (hy : ∀ t, HasDerivAt y (z t) t)
    (hz : ∀ t, HasDerivAt z (A t (y t)-b t • z t) t) :
    Monotone (fun t => integratingWeight b t * ⟪y t,z t⟫_ℝ) := by
  exact monotone_of_hasDerivAt_nonneg (fun t => weighted_energy_deriv hb (hy t) (hz t))
    (fun t => mul_nonneg (integratingWeight_pos b t).le (add_nonneg (hAp t _) (sq_nonneg _)))

/-- Center-regular initial data have a strictly positive pairing for all t≥0.
This rules out conjugate zeros and produces the value-block injectivity. -/
lemma regular_pairing_positive {A : ℝ → E →L[ℝ] E} {b : ℝ → ℝ}
    (hb : Continuous b) (hAp : ∀ t v, 0 ≤ ⟪v,A t v⟫_ℝ) {y z : ℝ → E}
    (hy : ∀ t, HasDerivAt y (z t) t)
    (hz : ∀ t, HasDerivAt z (A t (y t)-b t • z t) t)
    {l : ℝ} (hl : 0 < l) (hinit : z 0 = l • y 0) (hne : y 0 ≠ 0)
    {t : ℝ} (ht : 0 ≤ t) : 0 < ⟪y t,z t⟫_ℝ := by
  have hm := weighted_energy_monotone hb hAp hy hz ht
  dsimp only at hm
  rw [integratingWeight_initial, one_mul, hinit, inner_smul_right,
    real_inner_self_eq_norm_sq] at hm
  have hnorm : 0 < ‖y 0‖^2 := sq_pos_of_pos (norm_pos_iff.2 hne)
  exact (mul_pos_iff_of_pos_left (integratingWeight_pos b t)).1 ((mul_pos hl hnorm).trans_le hm)

variable [CompleteSpace E]

lemma value_nonzero_of_nonnegative {A : ℝ → E →L[ℝ] E} {b : ℝ → ℝ}
    (hA : Continuous A) (hb : Continuous b) {MA Mb : ℝ}
    (hMA : 0 ≤ MA) (hMb : 0 ≤ Mb)
    (hAn : ∀ t, ‖A t‖ ≤ MA) (hbn : ∀ t, |b t| ≤ Mb)
    (hAp : ∀ t v, 0 ≤ ⟪v,A t v⟫_ℝ) {l : ℝ} (hl : 0 < l)
    {x : E} (hx : x ≠ 0) {t : ℝ} (ht : 0 ≤ t) : value A b l x t ≠ 0 := by
  have he := regular_pairing_positive hb hAp
    (value_deriv hA hb hMA hMb hAn hbn l x)
    (velocity_deriv hA hb hMA hMb hAn hbn l x) hl
    (by simp only [value_initial, velocity_initial])
    (by simpa only [value_initial] using hx) ht
  intro hh
  rw [hh, inner_zero_left] at he
  exact lt_irrefl _ he

lemma value_linear {A : ℝ → E →L[ℝ] E} {b : ℝ → ℝ}
    (hA : Continuous A) (hb : Continuous b) {MA Mb : ℝ}
    (hMA : 0 ≤ MA) (hMb : 0 ≤ Mb)
    (hAn : ∀ t, ‖A t‖ ≤ MA) (hbn : ∀ t, |b t| ≤ Mb) (l t : ℝ) :
    IsLinearMap ℝ (fun x => value A b l x t) := by
  refine ⟨?_, ?_⟩
  · intro x y
    change (flow (block A b) (x+y,l • (x+y)) t).1 = _
    rw [show (x+y,l • (x+y)) = (x,l • x)+(y,l • y) by simp [smul_add],
      flow_add (block_continuous hA hb) (by positivity : 0 ≤ 1+MA+Mb)
        (block_bound hMA hMb hAn hbn)]
    rfl
  · intro c x
    change (flow (block A b) (c • x,l • (c • x)) t).1 = _
    rw [show (c • x,l • (c • x)) = c • (x,l • x) by simp [smul_comm l c],
      flow_smul (block_continuous hA hb) (by positivity : 0 ≤ 1+MA+Mb)
        (block_bound hMA hMb hAn hbn)]
    rfl

lemma value_injective_of_nonnegative {A : ℝ → E →L[ℝ] E} {b : ℝ → ℝ}
    (hA : Continuous A) (hb : Continuous b) {MA Mb : ℝ}
    (hMA : 0 ≤ MA) (hMb : 0 ≤ Mb)
    (hAn : ∀ t, ‖A t‖ ≤ MA) (hbn : ∀ t, |b t| ≤ Mb)
    (hAp : ∀ t v, 0 ≤ ⟪v,A t v⟫_ℝ) {l : ℝ} (hl : 0 < l)
    {t : ℝ} (ht : 0 ≤ t) : Function.Injective (fun x => value A b l x t) := by
  let F : E →ₗ[ℝ] E := (value_linear hA hb hMA hMb hAn hbn l t).mk'
  apply F.ker_eq_bot.1
  rw [LinearMap.ker_eq_bot']
  intro x hx
  by_contra hne
  exact value_nonzero_of_nonnegative hA hb hMA hMb hAn hbn hAp hl hne ht hx

end HarmonicCounterexample.LinearODE

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set

namespace HarmonicCounterexample.LinearODE
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma leftAction_continuous {A : ℝ → E →L[ℝ] E} (hA : Continuous A) : Continuous (leftAction A) :=
  (ContinuousLinearMap.compL ℝ E E E).continuous.comp hA

lemma leftAction_norm_le (A : ℝ → E →L[ℝ] E) (t : ℝ) : ‖leftAction A t‖ ≤ ‖A t‖ := by
  apply le_trans ((ContinuousLinearMap.compL ℝ E E E).le_opNorm (A t))
  exact (mul_le_mul_of_nonneg_right (ContinuousLinearMap.norm_compL_le ℝ E E E) (norm_nonneg _)).trans_eq (one_mul _)

variable [CompleteSpace E]

lemma operatorValue_deriv {A : ℝ → E →L[ℝ] E} {b : ℝ → ℝ}
    (hA : Continuous A) (hb : Continuous b) {MA Mb : ℝ}
    (hMA : 0 ≤ MA) (hMb : 0 ≤ Mb)
    (hAn : ∀ t, ‖A t‖ ≤ MA) (hbn : ∀ t, |b t| ≤ Mb) (l t : ℝ) :
    HasDerivAt (operatorValue A b l) (operatorVelocity A b l t) t :=
  value_deriv (leftAction_continuous hA) hb hMA hMb
    (fun t => (leftAction_norm_le A t).trans (hAn t)) hbn l (ContinuousLinearMap.id ℝ E) t

lemma operatorVelocity_deriv {A : ℝ → E →L[ℝ] E} {b : ℝ → ℝ}
    (hA : Continuous A) (hb : Continuous b) {MA Mb : ℝ}
    (hMA : 0 ≤ MA) (hMb : 0 ≤ Mb)
    (hAn : ∀ t, ‖A t‖ ≤ MA) (hbn : ∀ t, |b t| ≤ Mb) (l t : ℝ) :
    HasDerivAt (operatorVelocity A b l)
      (A t * operatorValue A b l t - b t • operatorVelocity A b l t) t :=
  velocity_deriv (leftAction_continuous hA) hb hMA hMb
    (fun t => (leftAction_norm_le A t).trans (hAn t)) hbn l (ContinuousLinearMap.id ℝ E) t

lemma operatorValue_apply_deriv {A : ℝ → E →L[ℝ] E} {b : ℝ → ℝ}
    (hA : Continuous A) (hb : Continuous b) {MA Mb : ℝ}
    (hMA : 0 ≤ MA) (hMb : 0 ≤ Mb)
    (hAn : ∀ t, ‖A t‖ ≤ MA) (hbn : ∀ t, |b t| ≤ Mb) (l : ℝ) (x : E) (s : ℝ) :
    HasDerivAt (fun s => operatorValue A b l s x) (operatorVelocity A b l s x) s := by
  simpa only [add_zero,map_zero] using
    (operatorValue_deriv hA hb hMA hMb hAn hbn l s).clm_apply (hasDerivAt_const s x)

lemma operatorVelocity_apply_deriv {A : ℝ → E →L[ℝ] E} {b : ℝ → ℝ}
    (hA : Continuous A) (hb : Continuous b) {MA Mb : ℝ}
    (hMA : 0 ≤ MA) (hMb : 0 ≤ Mb)
    (hAn : ∀ t, ‖A t‖ ≤ MA) (hbn : ∀ t, |b t| ≤ Mb) (l : ℝ) (x : E) (s : ℝ) :
    HasDerivAt (fun s => operatorVelocity A b l s x)
      (A s (operatorValue A b l s x)-b s • operatorVelocity A b l s x) s := by
  simpa only [add_zero,map_zero,sub_apply,smul_apply,mul_apply_eq_comp] using
    (operatorVelocity_deriv hA hb hMA hMb hAn hbn l s).clm_apply (hasDerivAt_const s x)

lemma operatorPhase_deriv {A : ℝ → E →L[ℝ] E} {b : ℝ → ℝ}
    (hA : Continuous A) (hb : Continuous b) {MA Mb : ℝ}
    (hMA : 0 ≤ MA) (hMb : 0 ≤ Mb)
    (hAn : ∀ t, ‖A t‖ ≤ MA) (hbn : ∀ t, |b t| ≤ Mb) (l : ℝ) (x : E) (s : ℝ) :
    HasDerivAt (fun s => (operatorValue A b l s x,operatorVelocity A b l s x))
      (block A b s (operatorValue A b l s x,operatorVelocity A b l s x)) s := by
  exact (operatorValue_apply_deriv hA hb hMA hMb hAn hbn l x s).prodMk
    (operatorVelocity_apply_deriv hA hb hMA hMb hAn hbn l x s)

omit [CompleteSpace E] in
lemma operatorPhase_initial (A : ℝ → E →L[ℝ] E) (b : ℝ → ℝ) (l : ℝ) (x : E) :
    (operatorValue A b l 0 x,operatorVelocity A b l 0 x) = (x,l • x) := by
  simp only [operatorValue,operatorVelocity,value_initial,velocity_initial,
    ContinuousLinearMap.id_apply,smul_apply]

lemma operatorPhase_apply {A : ℝ → E →L[ℝ] E} {b : ℝ → ℝ}
    (hA : Continuous A) (hb : Continuous b) {MA Mb : ℝ}
    (hMA : 0 ≤ MA) (hMb : 0 ≤ Mb)
    (hAn : ∀ t, ‖A t‖ ≤ MA) (hbn : ∀ t, |b t| ≤ Mb) (l : ℝ) (x : E) (t : ℝ) :
    (operatorValue A b l t x,operatorVelocity A b l t x) = phase A b l x t := by
  have hh : (fun t => (operatorValue A b l t x,operatorVelocity A b l t x)) =
      flow (block A b) (x,l • x) :=
    solution_unique (E := E×E) (A := block A b)
      (f := fun t => (operatorValue A b l t x,operatorVelocity A b l t x))
      (g := flow (block A b) (x,l • x)) (by positivity : 0 ≤ 1+MA+Mb) (block_bound hMA hMb hAn hbn)
      (operatorPhase_deriv hA hb hMA hMb hAn hbn l x)
      (flow_hasDerivAt (block_continuous hA hb) (by positivity : 0 ≤ 1+MA+Mb)
        (block_bound hMA hMb hAn hbn) (x,l • x))
      (t₀ := 0) (by rw [flow_initial]; exact operatorPhase_initial A b l x)
  exact congrFun hh t

lemma operatorValue_apply {A : ℝ → E →L[ℝ] E} {b : ℝ → ℝ}
    (hA : Continuous A) (hb : Continuous b) {MA Mb : ℝ}
    (hMA : 0 ≤ MA) (hMb : 0 ≤ Mb)
    (hAn : ∀ t, ‖A t‖ ≤ MA) (hbn : ∀ t, |b t| ≤ Mb) (l : ℝ) (x : E) (t : ℝ) :
    operatorValue A b l t x = value A b l x t :=
  congrArg Prod.fst (operatorPhase_apply hA hb hMA hMb hAn hbn l x t)

lemma operatorVelocity_apply {A : ℝ → E →L[ℝ] E} {b : ℝ → ℝ}
    (hA : Continuous A) (hb : Continuous b) {MA Mb : ℝ}
    (hMA : 0 ≤ MA) (hMb : 0 ≤ Mb)
    (hAn : ∀ t, ‖A t‖ ≤ MA) (hbn : ∀ t, |b t| ≤ Mb) (l : ℝ) (x : E) (t : ℝ) :
    operatorVelocity A b l t x = velocity A b l x t :=
  congrArg Prod.snd (operatorPhase_apply hA hb hMA hMb hAn hbn l x t)

end HarmonicCounterexample.LinearODE

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set

namespace HarmonicCounterexample.LinearODE
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

lemma operatorValue_isUnit [FiniteDimensional ℝ E]
    {A : ℝ → E →L[ℝ] E} {b : ℝ → ℝ}
    (hA : Continuous A) (hb : Continuous b) {MA Mb : ℝ}
    (hMA : 0 ≤ MA) (hMb : 0 ≤ Mb)
    (hAn : ∀ t, ‖A t‖ ≤ MA) (hbn : ∀ t, |b t| ≤ Mb)
    (hAp : ∀ t v, 0 ≤ ⟪v,A t v⟫_ℝ) {l : ℝ} (hl : 0 < l)
    {t : ℝ} (ht : 0 ≤ t) : IsUnit (operatorValue A b l t) := by
  have hi : Function.Injective (operatorValue A b l t) := by
    intro x y hxy
    apply value_injective_of_nonnegative hA hb hMA hMb hAn hbn hAp hl ht
    simpa only [operatorValue_apply hA hb hMA hMb hAn hbn] using hxy
  exact ContinuousLinearMap.isUnit_iff_bijective.2
    ⟨hi, LinearMap.surjective_of_injective hi⟩

omit [CompleteSpace E] in
lemma slope_value {A : ℝ → E →L[ℝ] E} {b : ℝ → ℝ} {l t : ℝ}
    (hV : IsUnit (operatorValue A b l t)) (x : E) :
    slope A b l t (operatorValue A b l t x) = operatorVelocity A b l t x := by
  change ((operatorVelocity A b l t * Ring.inverse (operatorValue A b l t)) *
    operatorValue A b l t) x = _
  rw [mul_assoc,Ring.inverse_mul_cancel _ hV,mul_one]

lemma slope_nonnegative {A : ℝ → E →L[ℝ] E} {b : ℝ → ℝ}
    (hA : Continuous A) (hb : Continuous b) {MA Mb : ℝ}
    (hMA : 0 ≤ MA) (hMb : 0 ≤ Mb)
    (hAn : ∀ t, ‖A t‖ ≤ MA) (hbn : ∀ t, |b t| ≤ Mb)
    (hAp : ∀ t v, 0 ≤ ⟪v,A t v⟫_ℝ) {l t : ℝ} (hl : 0 < l) (ht : 0 ≤ t)
    (hV : IsUnit (operatorValue A b l t)) (x : E) : 0 ≤ ⟪x,slope A b l t x⟫_ℝ := by
  obtain ⟨u,rfl⟩ := (ContinuousLinearMap.isUnit_iff_bijective.1 hV).2 x
  rw [slope_value hV]
  simp only [operatorValue_apply hA hb hMA hMb hAn hbn,
    operatorVelocity_apply hA hb hMA hMb hAn hbn]
  by_cases hu : u = 0
  · subst u
    have hv := (value_linear hA hb hMA hMb hAn hbn l t).mk'.map_zero
    change value A b l 0 t = 0 at hv
    rw [hv,inner_zero_left]
  · exact (regular_pairing_positive hb hAp
      (value_deriv hA hb hMA hMb hAn hbn l u)
      (velocity_deriv hA hb hMA hMb hAn hbn l u) hl
      (by simp only [value_initial,velocity_initial])
      (by simpa only [value_initial] using hu) ht).le

lemma clm_inverse_deriv {V : ℝ → E →L[ℝ] E} {W : E →L[ℝ] E} {t : ℝ}
    (hV : IsUnit (V t)) (hD : HasDerivAt V W t) :
    HasDerivAt (fun s => Ring.inverse (V s))
      (-(Ring.inverse (V t) * W * Ring.inverse (V t))) t := by
  obtain ⟨v,hv⟩ := hV
  have hf : HasFDerivAt Ring.inverse
      (-ContinuousLinearMap.mulLeftRight ℝ (E →L[ℝ] E) (↑v⁻¹) (↑v⁻¹)) (V t) :=
    hv ▸ hasFDerivAt_ringInverse (𝕜 := ℝ) v
  have hd := hf.comp_hasDerivAt t hD
  simpa only [Function.comp_def,neg_apply,
    ContinuousLinearMap.mulLeftRight_apply,← hv,Ring.inverse_unit] using hd

lemma slope_deriv {A : ℝ → E →L[ℝ] E} {b : ℝ → ℝ}
    (hA : Continuous A) (hb : Continuous b) {MA Mb : ℝ}
    (hMA : 0 ≤ MA) (hMb : 0 ≤ Mb)
    (hAn : ∀ t, ‖A t‖ ≤ MA) (hbn : ∀ t, |b t| ≤ Mb) (l t : ℝ)
    (hV : IsUnit (operatorValue A b l t)) :
    HasDerivAt (slope A b l)
      (A t - b t • slope A b l t - slope A b l t * slope A b l t) t := by
  have hd := (operatorVelocity_deriv hA hb hMA hMb hAn hbn l t).mul
    (clm_inverse_deriv hV (operatorValue_deriv hA hb hMA hMb hAn hbn l t))
  have he : (A t * operatorValue A b l t - b t • operatorVelocity A b l t) *
      Ring.inverse (operatorValue A b l t) + operatorVelocity A b l t *
      -(Ring.inverse (operatorValue A b l t) * operatorVelocity A b l t *
        Ring.inverse (operatorValue A b l t)) =
      A t - b t • slope A b l t - slope A b l t * slope A b l t := by
    rw [sub_mul,smul_mul_assoc,mul_assoc,Ring.mul_inverse_cancel _ hV,mul_one]
    simp only [slope,mul_neg,mul_assoc,sub_eq_add_neg]
  exact he ▸ hd

end HarmonicCounterexample.LinearODE

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set

namespace HarmonicCounterexample.LinearODE
open Set

/-- A genuine integrating-factor comparison on the half-line. -/
lemma integrating_factor_nonnegative (p f f' : ℝ → ℝ) (hp : Continuous p)
    (hf : ∀ t,HasDerivAt f (f' t) t) (h0 : 0 ≤ f 0)
    (hineq : ∀ t,0 ≤ t → 0 ≤ f' t+p t*f t) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ f t := by
  let Q := fun s => ∫ u in (0:ℝ)..s,p u
  have hQ (s : ℝ) : HasDerivAt Q (p s) s :=
    intervalIntegral.integral_hasDerivAt_right (hp.intervalIntegrable 0 s)
      hp.stronglyMeasurable.stronglyMeasurableAtFilter hp.continuousAt
  have hd (s : ℝ) : HasDerivAt (fun u => f u*Real.exp (Q u))
      ((f' s+p s*f s)*Real.exp (Q s)) s := by
    apply ((hf s).mul (hQ s).exp).congr_deriv
    ring
  have hm : MonotoneOn (fun u => f u*Real.exp (Q u)) (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (continuous_iff_continuousAt.2 (fun s => (hd s).continuousAt)).continuousOn
      (fun s _ => (hd s).hasDerivWithinAt)
      (fun s hs => mul_nonneg (hineq s (interior_subset hs)) (Real.exp_pos _).le)
  have h := hm (show (0:ℝ) ∈ Ici 0 by simp) ht ht
  have hQ0 : Q 0=0 := by simp [Q]
  change f 0*Real.exp (Q 0) ≤ f t*Real.exp (Q t) at h
  rw [hQ0,Real.exp_zero,mul_one] at h
  exact nonneg_of_mul_nonneg_left (h0.trans h) (Real.exp_pos _)

end HarmonicCounterexample.LinearODE

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_Damping
attribute [-instance] _root_.OAI.HarmonicCounterexample.ComplexAngular.complexHomogeneous_finite _root_.OAI.HarmonicCounterexample.Control.monomialIndexFintype _root_.OAI.HarmonicCounterexample.Control.piLieRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set

namespace HarmonicCounterexample.LinearODE
open scoped BigOperators InnerProductSpace Matrix.Norms.Frobenius
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι]

lemma orthogonalMatrix_mulVec (b : OrthonormalBasis ι ℝ E) (T : E →L[ℝ] E) (x : E) :
    (orthogonalMatrix b T).mulVec (fun i => b.repr x i)=fun i => b.repr (T x) i := by
  have h := LinearMap.toMatrix_mulVec_repr b.toBasis b.toBasis T.toLinearMap x
  change (LinearMap.toMatrix b.toBasis b.toBasis T.toLinearMap).mulVec
    (fun i => b.toBasis.repr x i)=(fun i => b.toBasis.repr (T x) i)
  exact h

/-- Quadratic positivity is transported exactly; no equivalence-of-norms
constant contaminates the damping rate. -/
lemma orthogonalMatrix_coercive (b : OrthonormalBasis ι ℝ E) (T : E →L[ℝ] E)
    {c : ℝ} (hT : ∀ x,c*‖x‖^2 ≤ inner ℝ x (T x)) (v : ι → ℝ) :
    c*(∑ i,(v i)^2) ≤ ∑ i,∑ j,v i*orthogonalMatrix b T i j*v j := by
  let x := b.repr.symm (WithLp.toLp 2 v)
  have hx : b.repr x=WithLp.toLp 2 v := b.repr.apply_symm_apply _
  have hn : ‖x‖^2=∑ i,(v i)^2 := by
    rw [← b.repr.norm_map x,hx]
    exact EuclideanSpace.real_norm_sq_eq _
  have hinner : inner ℝ x (T x)=∑ i,∑ j,v i*orthogonalMatrix b T i j*v j := by
    have hm := orthogonalMatrix_mulVec b T x
    have hm' : b.repr (T x)=WithLp.toLp 2 ((orthogonalMatrix b T).mulVec v) := by
      apply PiLp.ext
      intro i
      simpa only [hx] using (congrFun hm i).symm
    rw [← b.repr.inner_map_map x (T x),hx,hm']
    simp only [PiLp.inner_apply,RCLike.inner_apply,conj_trivial,Matrix.mulVec,
      dotProduct,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  simpa only [hn,hinner] using hT x

/-- Differentiation of coordinate matrices is the genuine continuous-linear
chain rule, for both time and parameter derivatives. -/
lemma orthogonalMatrix_hasDerivAt (b : OrthonormalBasis ι ℝ E)
    {f : ℝ → E →L[ℝ] E} {f' : E →L[ℝ] E} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => orthogonalMatrix b (f s)) (orthogonalMatrix b f') t :=
  (orthogonalMatrix b).hasFDerivAt.comp_hasDerivAt t hf

lemma orthogonalMatrix_riccati_deriv (b : OrthonormalBasis ι ℝ E)
    {P A : ℝ → E →L[ℝ] E} {p : ℝ → ℝ} {t : ℝ}
    (hP : HasDerivAt P (A t-p t • P t-P t*P t) t) :
    HasDerivAt (fun s => orthogonalMatrix b (P s))
      (orthogonalMatrix b (A t)-p t • orthogonalMatrix b (P t)-
        orthogonalMatrix b (P t)*orthogonalMatrix b (P t)) t := by
  simpa only [map_sub,map_smul,orthogonalMatrix_mul] using orthogonalMatrix_hasDerivAt b hP

lemma orthogonalMatrix_jet_deriv (b : OrthonormalBasis ι ℝ E)
    {P₁ : ℝ → E →L[ℝ] E} {A₁ P : E →L[ℝ] E} {p t : ℝ}
    (hP : HasDerivAt P₁ (A₁-p • P₁ t-P*P₁ t-P₁ t*P) t) :
    HasDerivAt (fun s => orthogonalMatrix b (P₁ s))
      (orthogonalMatrix b A₁-p • orthogonalMatrix b (P₁ t)-
        orthogonalMatrix b P*orthogonalMatrix b (P₁ t)-
        orthogonalMatrix b (P₁ t)*orthogonalMatrix b P) t := by
  simpa only [map_sub,map_smul,orthogonalMatrix_mul] using orthogonalMatrix_hasDerivAt b hP

end HarmonicCounterexample.LinearODE

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set

namespace HarmonicCounterexample.LinearODE
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma norm_deriv_of_ne_zero {f : ℝ → E} {f' : E} {t : ℝ}
    (hf : HasDerivAt f f' t) (h0 : f t ≠ 0) :
    HasDerivAt (fun s => ‖f s‖) (⟪f t,f'⟫_ℝ/‖f t‖) t := by
  have h := hf.norm_sq.sqrt (sq_pos_of_pos (norm_pos_iff.2 h0)).ne'
  simpa only [Real.sqrt_sq (norm_nonneg _),mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)] using h

/-- The norm has the sharp right upper slope, including at its zeros. -/
lemma dissipative_norm_slope {f f' : ℝ → E} {r : ℝ → ℝ} {c t : ℝ}
    (hf : HasDerivAt f (f' t) t)
    (he : ⟪f t,f' t⟫_ℝ ≤ -c*‖f t‖^2+r t*‖f t‖)
    (hz : f t = 0 → ‖f' t‖ ≤ r t) :
    ∀ z, -c*‖f t‖+r t < z → ∃ᶠ s in 𝓝[>] t,
      (s-t)⁻¹*(‖f s‖-‖f t‖) < z := by
  intro z hz'
  by_cases h0 : f t = 0
  · have hh : ‖f' t‖ < z := by
      have := hz h0
      simpa only [h0,norm_zero,mul_zero,zero_add] using lt_of_le_of_lt this (by simpa [h0] using hz')
    exact hf.hasDerivWithinAt.liminf_right_slope_norm_le hh
  · have hh : ⟪f t,f' t⟫_ℝ/‖f t‖ ≤ -c*‖f t‖+r t := by
      apply (div_le_iff₀ (norm_pos_iff.2 h0)).2
      nlinarith
    simpa only [_root_.slope,smul_eq_mul,vsub_eq_sub] using
      (norm_deriv_of_ne_zero hf h0).hasDerivWithinAt.liminf_right_slope_le (hh.trans_lt hz')

end HarmonicCounterexample.LinearODE

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set

namespace HarmonicCounterexample.LinearODE
open Matrix
variable {ι : Type*} [Fintype ι]

lemma frobenius_inner (M N : Matrix ι ι ℝ) :
    ⟪frobenius M,frobenius N⟫_ℝ = ∑ i,∑ j,M i j*N i j := by
  simp only [PiLp.inner_apply,frobenius,RCLike.inner_apply,
    conj_trivial,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

lemma frobenius_norm_sq (M : Matrix ι ι ℝ) :
    ‖frobenius M‖^2 = ∑ i,∑ j,(M i j)^2 := by
  simpa only [frobenius,Fintype.sum_prod_type]
    using EuclideanSpace.real_norm_sq_eq (frobenius M)

/-- Coercivity of both sides of the actual Sylvester damping operator.
This is the uniform positive constant used in the Riccati error equation. -/
lemma sylvester_coercive {A B : Matrix ι ι ℝ} {a b : ℝ}
    (hA : ∀ v : ι → ℝ, a*(∑ i,(v i)^2) ≤ ∑ i,∑ j,v i*A i j*v j)
    (hB : ∀ v : ι → ℝ, b*(∑ i,(v i)^2) ≤ ∑ i,∑ j,v i*B i j*v j)
    (X : Matrix ι ι ℝ) :
    (a+b)*‖frobenius X‖^2 ≤ ⟪frobenius X,frobenius (A*X+X*B)⟫_ℝ := by
  have h₁ := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hA (fun i => X i j))
  have h₂ := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hB (fun j => X i j))
  have e₁ : (∑ j,a*∑ i,(X i j)^2) = a*(∑ i,∑ j,(X i j)^2) := by
    rw [← Finset.mul_sum,Finset.sum_comm]
  have e₂ : (∑ i,b*∑ j,(X i j)^2) = b*(∑ i,∑ j,(X i j)^2) := by
    rw [← Finset.mul_sum]
  rw [e₁] at h₁
  rw [e₂] at h₂
  rw [frobenius_inner,frobenius_norm_sq]
  have e : (∑ i,∑ j,X i j*((A*X+X*B) i j)) =
      (∑ j,∑ i,∑ k,X i j*A i k*X k j)+
      (∑ i,∑ k,∑ j,X i k*B k j*X i j) := by
    simp only [Matrix.add_apply,Matrix.mul_apply,mul_add,Finset.mul_sum,
      Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro k _
      ring
    · apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro j _
      ring
  rw [e]
  nlinarith

end HarmonicCounterexample.LinearODE

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set

namespace HarmonicCounterexample.LinearODE
open Matrix
open scoped Matrix.Norms.Frobenius
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
lemma frobeniusCLM_apply (X : Matrix ι ι ℝ) : frobeniusCLM X=frobenius X := rfl

lemma frobenius_norm (X : Matrix ι ι ℝ) : ‖frobenius X‖=‖X‖ := by
  rw [Matrix.frobenius_norm_def,PiLp.norm_eq_of_L2]
  simp only [frobenius,PiLp.toLp_apply,Fintype.sum_prod_type,Real.rpow_two,Real.sqrt_eq_rpow]

omit [Fintype ι] [DecidableEq ι] in
lemma frobenius_injective : Function.Injective (frobenius (ι:=ι)) := by
  intro X Y h
  ext i j
  exact congrArg (fun v : EuclideanSpace ℝ (ι×ι) => v (i,j)) h

end HarmonicCounterexample.LinearODE

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set

namespace HarmonicCounterexample.LinearODE
open Matrix
open scoped Matrix.Norms.Frobenius
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The parameter forcing has one small coefficient multiplying the VALUE
error. This estimate never introduces the unknown size of the slope derivative. -/
lemma jet_forcing_norm (ρ Q X : Matrix ι ι ℝ) {q : ℝ} (hQ : ‖Q‖ ≤ q) :
    ‖ρ-Q*X-X*Q‖ ≤ ‖ρ‖+2*q*‖X‖ := by
  calc
    _ ≤ ‖ρ-Q*X‖+‖X*Q‖ := norm_sub_le _ _
    _ ≤ ‖ρ‖+‖Q*X‖+‖X*Q‖ := add_le_add_left (norm_sub_le _ _) _
    _ ≤ ‖ρ‖+‖Q‖*‖X‖+‖X‖*‖Q‖ := by
      gcongr <;> exact norm_mul_le _ _
    _ ≤ ‖ρ‖+2*q*‖X‖ := by
      have h := mul_le_mul_of_nonneg_right hQ (norm_nonneg X)
      nlinarith


end HarmonicCounterexample.LinearODE

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set

namespace HarmonicCounterexample.LinearODE
variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]

/-- The difference of the ACTUAL Riccati solution and any differentiable
comparison function satisfies the two-sided damped equation. -/
lemma riccati_error_deriv {P Q : ℝ → R} {A Q' : R} {p t : ℝ}
    (hP : HasDerivAt P (A-p • P t-P t*P t) t)
    (hQ : HasDerivAt Q Q' t) :
    HasDerivAt (fun s => P s-Q s)
      ((A-p • Q t-Q t*Q t-Q')-
        (((p • (1:R))+P t)*(P t-Q t)+(P t-Q t)*Q t)) t := by
  apply (hP.fun_sub hQ).congr_deriv
  simp only [add_mul,sub_mul,mul_sub,smul_mul_assoc,one_mul]
  abel

/-- The first parameter difference damps with P on BOTH sides. This is why
one does not need a prior bound on the actual slope derivative. -/
lemma riccati_error_jet_deriv {P₁ Q₁ : ℝ → R} {A₁ P Q Q₁' : R} {p t : ℝ}
    (hP : HasDerivAt P₁ (A₁-p • P₁ t-P*P₁ t-P₁ t*P) t)
    (hQ : HasDerivAt Q₁ Q₁' t) :
    HasDerivAt (fun s => P₁ s-Q₁ s)
      (((A₁-p • Q₁ t-Q₁ t*Q-Q*Q₁ t-Q₁')-Q₁ t*(P-Q)-(P-Q)*Q₁ t)-
        ((p • (1:R)+P)*(P₁ t-Q₁ t)+(P₁ t-Q₁ t)*P)) t := by
  apply (hP.fun_sub hQ).congr_deriv
  simp only [add_mul,sub_mul,mul_sub,smul_mul_assoc,one_mul]
  abel

end HarmonicCounterexample.LinearODE

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set

namespace HarmonicCounterexample.LinearODE
open Matrix Set
open scoped Matrix.Norms.Frobenius
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma damped_gronwall_bound {x M γ t : ℝ} (hx : 0 ≤ x) (hM : 0 ≤ M)
    (hγ : 0 < γ) (ht : 0 ≤ t) :
    gronwallBound x (-γ) M t ≤ x+M/γ := by
  rw [gronwallBound_of_K_ne_0 (neg_ne_zero.mpr hγ.ne')]
  dsimp only
  have hExp : Real.exp (-γ*t) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith
  have hExp₀ := Real.exp_pos (-γ*t)
  have h1 : x*Real.exp (-γ*t) ≤ x := by nlinarith
  have he : M/(-γ)*(Real.exp (-γ*t)-1)=M/γ*(1-Real.exp (-γ*t)) := by ring
  rw [he]
  have h2 : M/γ*(1-Real.exp (-γ*t)) ≤ M/γ := by
    have hnon : 0 ≤ M/γ := div_nonneg hM hγ.le
    nlinarith
  linarith

end HarmonicCounterexample.LinearODE

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set

namespace HarmonicCounterexample.LinearODE
open Matrix Set
open scoped Matrix.Norms.Frobenius
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma quadratic_scalar_one (v : ι → ℝ) (c : ℝ) :
    (∑ i,∑ j,v i*(c • (1 : Matrix ι ι ℝ)) i j*v j)=c*∑ i,(v i)^2 := by
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  simp only [mul_ite,ite_mul,mul_one,mul_zero,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true, if_true]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

omit [DecidableEq ι] in
lemma quadratic_add (v : ι → ℝ) (A B : Matrix ι ι ℝ) :
    (∑ i,∑ j,v i*(A+B) i j*v j)=
      (∑ i,∑ j,v i*A i j*v j)+(∑ i,∑ j,v i*B i j*v j) := by
  simp only [Matrix.add_apply,mul_add,add_mul,Finset.sum_add_distrib]

end HarmonicCounterexample.LinearODE

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_Variation
attribute [-instance] _root_.OAI.HarmonicCounterexample.ComplexAngular.complexHomogeneous_finite _root_.OAI.HarmonicCounterexample.Control.monomialIndexFintype _root_.OAI.HarmonicCounterexample.Control.piLieRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set

namespace HarmonicCounterexample.LinearODE
open scoped InnerProductSpace Matrix.Norms.Frobenius
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι]

lemma actual_value_round_core {A : ℝ → E →L[ℝ] E} {p : ℝ → ℝ}
    (hA : Continuous A) (hp : Continuous p) {MA Mp : ℝ}
    (hMA : 0 ≤ MA) (hMp : 0 ≤ Mp)
    (hAn : ∀ t,‖A t‖ ≤ MA) (hpn : ∀ t,|p t| ≤ Mp)
    {l B : ℝ} (hAc : ∀ t ≤ 0,∀ x,A t x=(l*(l+B)) • x)
    (hpc : ∀ t ≤ 0,p t=B) {t : ℝ} (ht : t ≤ 0) :
    operatorValue A p l t=Real.exp (l*t) • (1 : E →L[ℝ] E) := by
  ext x
  simpa only [smul_apply,one_apply_eq_self,
    operatorValue_apply hA hp hMA hMp hAn hpn] using
    value_euclidean_tail hA hp hMA hMp hAn hpn hAc hpc x ht

/-- No hidden assumption of a globally invertible value evolution: positivity
proves invertibility forward, and the exact Euclidean tail proves it backward. -/
lemma actual_value_unit_all_time {A : ℝ → E →L[ℝ] E} {p : ℝ → ℝ}
    (hA : Continuous A) (hp : Continuous p) {MA Mp : ℝ}
    (hMA : 0 ≤ MA) (hMp : 0 ≤ Mp)
    (hAn : ∀ t,‖A t‖ ≤ MA) (hpn : ∀ t,|p t| ≤ Mp)
    (hAp : ∀ t x,0 ≤ inner ℝ x (A t x))
    {l B : ℝ} (hl : 0 < l) (hAc : ∀ t ≤ 0,∀ x,A t x=(l*(l+B)) • x)
    (hpc : ∀ t ≤ 0,p t=B) (t : ℝ) : IsUnit (operatorValue A p l t) := by
  rcases le_total 0 t with ht | ht
  · exact operatorValue_isUnit hA hp hMA hMp hAn hpn hAp hl ht
  · rw [actual_value_round_core hA hp hMA hMp hAn hpn hAc hpc ht]
    simpa using IsUnit.smul (Units.mk0 (Real.exp (l*t)) (Real.exp_ne_zero _))
      (isUnit_one : IsUnit (1 : E →L[ℝ] E))

end HarmonicCounterexample.LinearODE

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set

namespace HarmonicCounterexample.LinearODE
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

lemma termD_continuous (A : H → ℝ → E →L[ℝ] E)
    (A' : H → ℝ → H →L[ℝ] E →L[ℝ] E)
    (hA : ∀ p,Continuous (A p)) (hA' : ∀ p,Continuous (A' p))
    (x : E) (p : H) (n : ℕ) : Continuous (termD A A' x p n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    have hc : Continuous (fun s => (A p s).comp (termD A A' x p n s) +
        (A' p s).flip (term (A p) x n s)) :=
      ((hA p).clm_comp ih).add (((ContinuousLinearMap.flipₗᵢ ℝ H E E).continuous.comp (hA' p)).clm_apply (term_continuous (hA p) x n))
    apply continuous_iff_continuousAt.2
    intro t
    exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).continuousAt

lemma param_integrand_bound (A : H → ℝ → E →L[ℝ] E)
    (A' : H → ℝ → H →L[ℝ] E →L[ℝ] E)
    (hA : ∀ p,Continuous (A p)) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ p s,‖A p s‖ ≤ M) (hb' : ∀ p s,‖A' p s‖ ≤ M)
    (x : E) (n : ℕ) (p : H) (s : ℝ)
    (hd : ‖termD A A' x p n s‖ ≤ ‖x‖*(2*M)^n*|s|^n/(n.factorial:ℝ)) :
    ‖(A p s).comp (termD A A' x p n s) + (A' p s).flip (term (A p) x n s)‖ ≤
      (‖x‖*(2*M)^(n+1)/(n.factorial:ℝ))*|s|^n := by
  have ht := term_bound (hA p) (show 0 ≤ 2*M by positivity)
    (fun s => (hb p s).trans (by linarith)) x n s
  have hn : ‖(A' p s).flip‖=‖A' p s‖ := ContinuousLinearMap.opNorm_flip _
  calc
    _ ≤ ‖(A p s).comp (termD A A' x p n s)‖ +
      ‖(A' p s).flip (term (A p) x n s)‖ := norm_add_le _ _
    _ ≤ ‖A p s‖*‖termD A A' x p n s‖ + ‖(A' p s).flip‖*‖term (A p) x n s‖ :=
      add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) (ContinuousLinearMap.le_opNorm _ _)
    _ ≤ M*(‖x‖*(2*M)^n*|s|^n/(n.factorial:ℝ)) +
      M*(‖x‖*(2*M)^n*|s|^n/(n.factorial:ℝ)) := by
        rw [hn]
        exact add_le_add (mul_le_mul (hb p s) hd (norm_nonneg _) hM)
          (mul_le_mul (hb' p s) ht (norm_nonneg _) hM)
    _ = _ := by rw [pow_succ]; ring

lemma termD_bound (A : H → ℝ → E →L[ℝ] E)
    (A' : H → ℝ → H →L[ℝ] E →L[ℝ] E)
    (hA : ∀ p,Continuous (A p)) (hA' : ∀ p,Continuous (A' p))
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ p s,‖A p s‖ ≤ M) (hb' : ∀ p s,‖A' p s‖ ≤ M)
    (x : E) (p : H) (n : ℕ) (t : ℝ) :
    ‖termD A A' x p n t‖ ≤ ‖x‖*(2*M)^n*|t|^n/(n.factorial:ℝ) := by
  induction n generalizing t with
  | zero => simp [termD]
  | succ n ih =>
    have hc : Continuous (fun s => (A p s).comp (termD A A' x p n s) +
        (A' p s).flip (term (A p) x n s)) :=
      ((hA p).clm_comp (termD_continuous A A' hA hA' x p n)).add
        (((ContinuousLinearMap.flipₗᵢ ℝ H E E).continuous.comp (hA' p)).clm_apply (term_continuous (hA p) x n))
    change ‖∫ s in (0:ℝ)..t,_‖ ≤ _
    calc
      _ ≤ ∫ s in Set.uIoc 0 t,
          ‖(A p s).comp (termD A A' x p n s) + (A' p s).flip (term (A p) x n s)‖ :=
        intervalIntegral.norm_integral_le_integral_norm_uIoc
      _ ≤ ∫ s in Set.uIoc 0 t,(‖x‖*(2*M)^(n+1)/(n.factorial:ℝ))*|s|^n := by
        apply integral_mono_ae (hc.intervalIntegrable 0 t).def'.norm
          ((continuous_const.mul (continuous_abs.pow n)).intervalIntegrable 0 t).def'
        exact Filter.Eventually.of_forall (fun s => param_integrand_bound A A' hA hM hb hb' x n p s (ih s))
      _ = _ := by
        rw [integral_const_mul]
        have hi := integral_pow_abs_sub_uIoc (a := (0:ℝ)) (b := t) (n := n)
        simp only [sub_zero] at hi
        rw [hi,Nat.factorial_succ]
        push_cast
        field_simp

end HarmonicCounterexample.LinearODE

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set

namespace HarmonicCounterexample.LinearODE
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

lemma termD_summable (A : H → ℝ → E →L[ℝ] E)
    (A' : H → ℝ → H →L[ℝ] E →L[ℝ] E)
    (hA : ∀ p,Continuous (A p)) (hA' : ∀ p,Continuous (A' p))
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ p s,‖A p s‖ ≤ M) (hb' : ∀ p s,‖A' p s‖ ≤ M)
    (x : E) (p : H) (t : ℝ) : Summable (fun n => termD A A' x p n t) := by
  have hs := (Real.summable_pow_div_factorial (2*M*|t|)).mul_left ‖x‖
  apply hs.of_norm_bounded
  intro n
  simpa only [mul_pow,mul_div_assoc,mul_assoc] using termD_bound A A' hA hA' hM hb hb' x p n t

/-- The derivative in the actual control parameter satisfies the actual
variational ODE, with zero initial value. -/
theorem flowD_hasDerivAt (A : H → ℝ → E →L[ℝ] E)
    (A' : H → ℝ → H →L[ℝ] E →L[ℝ] E)
    (hA : ∀ p,Continuous (A p)) (hA' : ∀ p,Continuous (A' p))
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ p s,‖A p s‖ ≤ M) (hb' : ∀ p s,‖A' p s‖ ≤ M)
    (x : E) (p : H) (t : ℝ) :
    HasDerivAt (flowD A A' x p)
      ((A p t).comp (flowD A A' x p t)+(A' p t).flip (flow (A p) x t)) t := by
  let R : ℝ := |t|+1
  have hR : 0 < R := by dsimp [R] <;> positivity
  let F : ℕ → ℝ → H →L[ℝ] E := fun n s =>
    (A p s).comp (termD A A' x p n s)+(A' p s).flip (term (A p) x n s)
  have hFc (n : ℕ) : Continuous (F n) :=
    ((hA p).clm_comp (termD_continuous A A' hA hA' x p n)).add
      (((ContinuousLinearMap.flipₗᵢ ℝ H E E).continuous.comp (hA' p)).clm_apply
        (term_continuous (hA p) x n))
  have hf (n : ℕ) (s : ℝ) : HasDerivAt (termD A A' x p (n+1)) (F n s) s :=
    intervalIntegral.integral_hasDerivAt_right ((hFc n).intervalIntegrable 0 s)
      (hFc n).stronglyMeasurable.stronglyMeasurableAtFilter (hFc n).continuousAt
  have hu : Summable (fun n : ℕ => (‖x‖*(2*M))*(2*M*R)^n/(n.factorial:ℝ)) := by
    simpa only [mul_div_assoc] using
      (Real.summable_pow_div_factorial (2*M*R)).mul_left (‖x‖*(2*M))
  have hbound (n : ℕ) (s : ℝ) (hs : s ∈ Set.Ioo (-R) R) :
      ‖F n s‖ ≤ (‖x‖*(2*M))*(2*M*R)^n/(n.factorial:ℝ) := by
    have ha : |s| ≤ R := abs_le.2 ⟨hs.1.le,hs.2.le⟩
    calc
      _ ≤ (‖x‖*(2*M)^(n+1)/(n.factorial:ℝ))*|s|^n :=
        param_integrand_bound A A' hA hM hb hb' x n p s
          (termD_bound A A' hA hA' hM hb hb' x p n s)
      _ ≤ (‖x‖*(2*M)^(n+1)/(n.factorial:ℝ))*R^n := by gcongr
      _ = _ := by simp only [pow_succ,mul_pow] <;> ring
  have hzero : Summable (fun n => termD A A' x p (n+1) 0) := by
    simp only [termD,intervalIntegral.integral_same]
    exact summable_zero
  have ht : t ∈ Set.Ioo (-R) R := by
    dsimp [R]
    constructor <;> linarith [le_abs_self t,neg_abs_le t]
  have hd := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
    (fun n s _ => hf n s) hbound
    (show (0:ℝ) ∈ Set.Ioo (-R) R by constructor <;> linarith) hzero ht
  have he : flowD A A' x p = fun s => ∑' n,termD A A' x p (n+1) s := by
    funext s
    have h := (termD_summable A A' hA hA' hM hb hb' x p s).tsum_eq_zero_add
    simpa only [flowD,termD,zero_add] using h
  rw [← he] at hd
  have hp := ((ContinuousLinearMap.compL ℝ H E E) (A p t)).map_tsum
    (termD_summable A A' hA hA' hM hb hb' x p t)
  have hq := (A' p t).flip.map_tsum (term_summable (hA p) hM (hb p) x t)
  have hs₁ := ((ContinuousLinearMap.compL ℝ H E E) (A p t)).summable
    (termD_summable A A' hA hA' hM hb hb' x p t)
  have hs₂ := (A' p t).flip.summable (term_summable (hA p) hM (hb p) x t)
  apply hd.congr_deriv
  symm
  change (A p t).comp (∑' n,termD A A' x p n t)+(A' p t).flip (∑' n,term (A p) x n t) = _
  simp only [ContinuousLinearMap.compL_apply] at hp
  rw [hp,hq]
  exact (hs₁.tsum_add hs₂).symm

end HarmonicCounterexample.LinearODE

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set

namespace HarmonicCounterexample.LinearODE
variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

lemma ring_inverse_deriv {Y : ℝ → R} {Y' : R} {t : ℝ}
    (hy : IsUnit (Y t)) (hd : HasDerivAt Y Y' t) :
    HasDerivAt (fun s => Ring.inverse (Y s))
      (-(Ring.inverse (Y t)*Y'*Ring.inverse (Y t))) t := by
  obtain ⟨u,hu⟩ := hy
  have hf : HasFDerivAt Ring.inverse
      (-ContinuousLinearMap.mulLeftRight ℝ R (↑u⁻¹) (↑u⁻¹)) (Y t) :=
    hu ▸ hasFDerivAt_ringInverse (𝕜 := ℝ) u
  simpa only [Function.comp_def,neg_apply,ContinuousLinearMap.mulLeftRight_apply,
    ← hu,Ring.inverse_unit] using hf.comp_hasDerivAt t hd

/-- Genuine time evolution of the logarithmic derivative of a variational
value solution. This is applied to the already constructed actual first jet. -/
theorem variation_slope_deriv (A P Y U V A₁ p : ℝ → R) {t : ℝ}
    (hY : HasDerivAt Y (P t*Y t) t)
    (hP : HasDerivAt P (A t-p t*P t-P t*P t) t)
    (hU : HasDerivAt U (V t) t)
    (hV : HasDerivAt V (A₁ t*Y t+A t*U t-p t*V t) t)
    (hy : IsUnit (Y t)) :
    HasDerivAt (fun s => (V s-P s*U s)*Ring.inverse (Y s))
      (A₁ t-p t*((V t-P t*U t)*Ring.inverse (Y t))-
        P t*((V t-P t*U t)*Ring.inverse (Y t))-
        ((V t-P t*U t)*Ring.inverse (Y t))*P t) t := by
  have hd := (hV.sub (hP.mul hU)).mul (ring_inverse_deriv hy hY)
  have hi : Y t*Ring.inverse (Y t)=1 := Ring.mul_inverse_cancel _ hy
  have he : ((A₁ t*Y t+A t*U t-p t*V t)-
      ((A t-p t*P t-P t*P t)*U t+P t*V t))*Ring.inverse (Y t)+
      (V t-P t*U t)*(-(Ring.inverse (Y t)*(P t*Y t)*Ring.inverse (Y t))) =
      A₁ t-p t*((V t-P t*U t)*Ring.inverse (Y t))-
        P t*((V t-P t*U t)*Ring.inverse (Y t))-
        ((V t-P t*U t)*Ring.inverse (Y t))*P t := by
    simp only [sub_mul,add_mul,mul_sub,mul_neg,mul_assoc,hi,mul_one]
    noncomm_ring
  exact he ▸ hd

end HarmonicCounterexample.LinearODE

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set

namespace HarmonicCounterexample.LinearODE
variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedAddCommGroupContinuousLinearMapRealId_solutions_1
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedSpaceRealContinuousLinearMapId_solutions_1
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedSpaceRealProdContinuousLinearMapId_solutions_1
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedAddCommGroupProdContinuousLinearMapRealId_solutions_1
local instance instNormedAddCommGroupContinuousLinearMapRealIdProd_solutions_1_r39c0fb_1 : NormedAddCommGroup (((E →L[ℝ] E)×(E →L[ℝ] E)) →L[ℝ] ((E →L[ℝ] E)×(E →L[ℝ] E))) := ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedSpaceRealContinuousLinearMapIdProd_solutions_1
omit [CompleteSpace E] in
lemma slopeJet_apply (A : H → ℝ → E →L[ℝ] E) (b : ℝ → ℝ)
    (B' : H → ℝ → H →L[ℝ] OperatorPhase E →L[ℝ] OperatorPhase E)
    (l : ℝ) (p h : H) (t : ℝ) :
    slopeJet A b B' l p t h =
      (velocityJet A b B' l p t h-slope (A p) b l t*valueJet A b B' l p t h)*
        Ring.inverse (operatorValue (A p) b l t) := by
  simp only [slopeJet,sub_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.mulLeftRight_apply,one_mul,sub_mul]

/-- The actual center-regular parameter jet evolves by the damped Riccati
variational equation. There is no assumed bound on this jet. -/
theorem slopeJet_hasDerivAt
    (A : H → ℝ → E →L[ℝ] E) (b : ℝ → ℝ)
    (B' : H → ℝ → H →L[ℝ] OperatorPhase E →L[ℝ] OperatorPhase E)
    (A' : H → ℝ → H →L[ℝ] E →L[ℝ] E)
    (hA : ∀ p,Continuous (A p)) (hb : Continuous b) (hB' : ∀ p,Continuous (B' p))
    (hBeval : ∀ p t h v,B' p t h v=(0,A' p t h*v.1))
    {M MA Mb : ℝ} (hM : 0 ≤ M) (hMA : 0 ≤ MA) (hMb : 0 ≤ Mb)
    (hnB : ∀ p t,‖block (leftAction (A p)) b t‖ ≤ M) (hnB' : ∀ p t,‖B' p t‖ ≤ M)
    (hnA : ∀ p t,‖A p t‖ ≤ MA) (hnb : ∀ t,|b t| ≤ Mb)
    (l : ℝ) (p h : H) (t : ℝ) (hV : IsUnit (operatorValue (A p) b l t)) :
    HasDerivAt (fun s => slopeJet A b B' l p s h)
      (A' p t h-b t • slopeJet A b B' l p t h-
        slope (A p) b l t*slopeJet A b B' l p t h-
        slopeJet A b B' l p t h*slope (A p) b l t) t := by
  have hj := (flowD_hasDerivAt (fun q => block (leftAction (A q)) b) B'
    (fun q => block_continuous (leftAction_continuous (hA q)) hb) hB' hM hnB hnB'
    ((1:E →L[ℝ] E),l • (1:E →L[ℝ] E)) p t).clm_apply (hasDerivAt_const t h)
  have hu : HasDerivAt (fun s => valueJet A b B' l p s h) (velocityJet A b B' l p t h) t := by
    have hh := (ContinuousLinearMap.fst ℝ (E →L[ℝ] E) (E →L[ℝ] E)).hasFDerivAt.comp_hasDerivAt t hj
    simpa [Function.comp_def,valueJet,velocityJet,phaseJet,block_apply,hBeval] using hh
  have hv : HasDerivAt (fun s => velocityJet A b B' l p s h)
      (A' p t h*operatorValue (A p) b l t+A p t*valueJet A b B' l p t h-
        b t • velocityJet A b B' l p t h) t := by
    have hh := (ContinuousLinearMap.snd ℝ (E →L[ℝ] E) (E →L[ℝ] E)).hasFDerivAt.comp_hasDerivAt t hj
    have he : A' p t h*operatorValue (A p) b l t+
        A p t*valueJet A b B' l p t h-b t • velocityJet A b B' l p t h =
        (A p t*valueJet A b B' l p t h-b t • velocityJet A b B' l p t h)+
          A' p t h*operatorValue (A p) b l t := by abel
    rw [he]
    simpa [Function.comp_def,valueJet,velocityJet,phaseJet,operatorValue,value,phase,block_apply,hBeval,leftAction,ContinuousLinearMap.mul_def,ContinuousLinearMap.one_def] using hh
  have hy := operatorValue_deriv (hA p) hb hMA hMb (hnA p) hnb l t
  have he : slope (A p) b l t*operatorValue (A p) b l t=operatorVelocity (A p) b l t := by
    simp only [slope,mul_assoc,Ring.inverse_mul_cancel _ hV,mul_one]
  rw [← he] at hy
  have hp := slope_deriv (hA p) hb hMA hMb (hnA p) hnb l t hV
  have hh := variation_slope_deriv (A p) (slope (A p) b l) (operatorValue (A p) b l)
    (fun s => valueJet A b B' l p s h) (fun s => velocityJet A b B' l p s h)
    (fun s => A' p s h) (fun s => b s • (1:E →L[ℝ] E)) hy
    (by simpa only [smul_mul_assoc,one_mul] using hp) hu
    (by simpa only [smul_mul_assoc,one_mul] using hv) hV
  simpa only [← slopeJet_apply,smul_mul_assoc,one_mul] using hh

end HarmonicCounterexample.LinearODE

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set

namespace HarmonicCounterexample.LinearODE
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

omit [CompleteSpace E] in
lemma termD_frozen (A : H → ℝ → E →L[ℝ] E) (A' : H → ℝ → H →L[ℝ] E →L[ℝ] E)
    (x : E) (p q : H) (n : ℕ) (t : ℝ) :
    termD (fun _ : H => A p) (fun _ : H => A' p) x q n t=termD A A' x p n t := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => simp only [termD,ih]

omit [CompleteSpace E] in
lemma flowD_frozen (A : H → ℝ → E →L[ℝ] E) (A' : H → ℝ → H →L[ℝ] E →L[ℝ] E)
    (x : E) (p q : H) (t : ℝ) :
    flowD (fun _ : H => A p) (fun _ : H => A' p) x q t=flowD A A' x p t := by
  simp only [flowD,termD_frozen]

end HarmonicCounterexample.LinearODE

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set

namespace HarmonicCounterexample.LinearODE
variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedAddCommGroupContinuousLinearMapRealId_solutions_2
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedSpaceRealContinuousLinearMapId_solutions_2
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedAddCommGroupProdContinuousLinearMapRealId_solutions_2
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedSpaceRealProdContinuousLinearMapId_solutions_2
local instance instNormedAddCommGroupContinuousLinearMapRealIdProd_solutions_2_r39c0fb_1 : NormedAddCommGroup (((E →L[ℝ] E)×(E →L[ℝ] E)) →L[ℝ] ((E →L[ℝ] E)×(E →L[ℝ] E))) := ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedSpaceRealContinuousLinearMapIdProd_solutions_2
omit [CompleteSpace E] in
lemma slopeJet_frozen (A : H → ℝ → E →L[ℝ] E) (b : ℝ → ℝ)
    (B' : H → ℝ → H →L[ℝ] OperatorPhase E →L[ℝ] OperatorPhase E)
    (l : ℝ) (p q : H) (t : ℝ) :
    slopeJet (fun _ : H => A p) b (fun _ : H => B' p) l q t=slopeJet A b B' l p t := by
  have he := flowD_frozen (fun q => block (leftAction (A q)) b) B' (1,l • 1) p q t
  simp only [slopeJet,valueJet,velocityJet,phaseJet]
  rw [he]

/-- Actual directional slope jets need bounds only at the current parameter.
This avoids imposing nonexistent global bounds on the full control parameter
space outside the admissible ball. -/
theorem slopeJet_hasDerivAt_pointwise
    (A : H → ℝ → E →L[ℝ] E) (b : ℝ → ℝ)
    (B' : H → ℝ → H →L[ℝ] OperatorPhase E →L[ℝ] OperatorPhase E)
    (A' : H → ℝ → H →L[ℝ] E →L[ℝ] E) (p h : H)
    (hA : Continuous (A p)) (hb : Continuous b) (hB' : Continuous (B' p))
    (hBeval : ∀ t z v,B' p t z v=(0,A' p t z*v.1))
    {M MA Mb : ℝ} (hM : 0 ≤ M) (hMA : 0 ≤ MA) (hMb : 0 ≤ Mb)
    (hnB : ∀ t,‖block (leftAction (A p)) b t‖ ≤ M) (hnB' : ∀ t,‖B' p t‖ ≤ M)
    (hnA : ∀ t,‖A p t‖ ≤ MA) (hnb : ∀ t,|b t| ≤ Mb)
    (l : ℝ) (t : ℝ) (hV : IsUnit (operatorValue (A p) b l t)) :
    HasDerivAt (fun s => slopeJet A b B' l p s h)
      (A' p t h-b t • slopeJet A b B' l p t h-
        slope (A p) b l t*slopeJet A b B' l p t h-
        slopeJet A b B' l p t h*slope (A p) b l t) t := by
  simpa only [slopeJet_frozen] using slopeJet_hasDerivAt
    (fun _ : H => A p) b (fun _ : H => B' p) (fun _ : H => A' p)
    (fun _ => hA) hb (fun _ => hB') (fun _ => hBeval) hM hMA hMb
    (fun _ => hnB) (fun _ => hnB') (fun _ => hnA) hnb l p h t hV

end HarmonicCounterexample.LinearODE

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set

namespace HarmonicCounterexample.LinearODE
open Set
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Local-in-time integrated damping. A constant exterior extension is applied
only to the scalar integrand, not to the differentiable unknown. Consequently
no artificial globally nonsingular comparison Riccati solution is required. -/
theorem dissipative_integral_on {f f' : ℝ → E} {r : ℝ → ℝ} {c a b : ℝ}
    (hab : a ≤ b) (hf : ∀ t ∈ Icc a b,HasDerivAt f (f' t) t)
    (hr : ContinuousOn r (Icc a b))
    (he : ∀ t ∈ Icc a b,⟪f t,f' t⟫_ℝ ≤ -c*‖f t‖^2+r t*‖f t‖)
    (hz : ∀ t ∈ Icc a b,f t=0 → ‖f' t‖ ≤ r t) :
    c*(∫ t in a..b,‖f t‖) ≤ ‖f a‖-‖f b‖+∫ t in a..b,r t := by
  have hfc : ContinuousOn f (Icc a b) := fun t ht => (hf t ht).continuousAt.continuousWithinAt
  let R := IccExtend hab (fun t : Icc a b => r t-c*‖f t‖)
  have hR : Continuous R := continuous_IccExtend_iff.2
    (continuousOn_iff_continuous_domRestrict.1 (hr.sub (continuousOn_const.mul hfc.norm)))
  have hReq (t : ℝ) (ht : t ∈ Icc a b) : R t=r t-c*‖f t‖ := IccExtend_of_mem hab _ ht
  let B := fun t => ‖f a‖+∫ s in a..t,R s
  have hB (t : ℝ) : HasDerivAt B (R t) t :=
    (intervalIntegral.integral_hasDerivAt_right (hR.intervalIntegrable _ _)
      hR.stronglyMeasurable.stronglyMeasurableAtFilter hR.continuousAt).const_add _
  have hh : ‖f b‖ ≤ B b := by
    apply image_le_of_liminf_slope_right_le_deriv_boundary hfc.norm
      (show ‖f a‖ ≤ B a by simp [B])
      (continuous_iff_continuousAt.2 (fun t => (hB t).continuousAt)).continuousOn
      (fun t _ => (hB t).hasDerivWithinAt) _ ⟨hab,le_rfl⟩
    intro t ht z htz
    have hct : t ∈ Icc a b := ⟨ht.1,ht.2.le⟩
    rw [hReq t hct] at htz
    simpa only [_root_.slope,smul_eq_mul,vsub_eq_sub] using
      dissipative_norm_slope (hf t hct) (he t hct) (hz t hct) z (by linarith)
  dsimp only [B] at hh
  have hI : (∫ t in a..b,R t)=∫ t in a..b,r t-c*‖f t‖ := by
    apply intervalIntegral.integral_congr
    intro t ht
    exact hReq t (by simpa only [uIcc_of_le hab] using ht)
  have hcint : ContinuousOn (fun t => c*‖f t‖) (Icc a b) :=
    continuousOn_const.mul hfc.norm
  rw [hI,intervalIntegral.integral_sub
    (hr.intervalIntegrable_of_Icc hab)
    (hcint.intervalIntegrable_of_Icc hab),
    intervalIntegral.integral_const_mul] at hh
  linarith

/-- The sharp exponential bound only uses derivatives ON the pulse interval. -/
theorem dissipative_gronwall_on {f f' : ℝ → E} {c M a b : ℝ}
    (hf : ∀ t ∈ Icc a b,HasDerivAt f (f' t) t)
    (he : ∀ t ∈ Icc a b,⟪f t,f' t⟫_ℝ ≤ -c*‖f t‖^2+M*‖f t‖)
    (hz : ∀ t ∈ Icc a b,f t=0 → ‖f' t‖ ≤ M) :
    ∀ t ∈ Icc a b,‖f t‖ ≤ gronwallBound ‖f a‖ (-c) M (t-a) := by
  have hfc : ContinuousOn f (Icc a b) := fun t ht => (hf t ht).continuousAt.continuousWithinAt
  apply le_gronwallBound_of_liminf_deriv_right_le hfc.norm _ le_rfl (fun _ _ => le_rfl)
  intro t ht
  exact dissipative_norm_slope (r := fun _ => M) (hf t ⟨ht.1,ht.2.le⟩)
    (he t ⟨ht.1,ht.2.le⟩) (hz t ⟨ht.1,ht.2.le⟩)

end HarmonicCounterexample.LinearODE

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set

namespace HarmonicCounterexample.LinearODE
open Matrix Set
open scoped Matrix.Norms.Frobenius
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Sharp integrated Sylvester damping in the actual Frobenius matrix norm. -/
theorem sylvester_integrated_on {X F L R : ℝ → Matrix ι ι ℝ} {a b c d : ℝ}
    (hab : a ≤ b) (hF : ContinuousOn F (Set.Icc a b))
    (hX : ∀ t ∈ Set.Icc a b,HasDerivAt X (F t-(L t*X t+X t*R t)) t)
    (hL : ∀ t ∈ Set.Icc a b,∀ v : ι → ℝ,
      c*(∑ i,(v i)^2) ≤ ∑ i,∑ j,v i*L t i j*v j)
    (hR : ∀ t ∈ Set.Icc a b,∀ v : ι → ℝ,
      d*(∑ i,(v i)^2) ≤ ∑ i,∑ j,v i*R t i j*v j) :
    (c+d)*(∫ t in a..b,‖X t‖) ≤ ‖X a‖-‖X b‖+∫ t in a..b,‖F t‖ := by
  have hd (t : ℝ) (ht : t ∈ Set.Icc a b) := frobeniusCLM.hasFDerivAt.comp_hasDerivAt t (hX t ht)
  have he (t : ℝ) (ht : t ∈ Set.Icc a b) :
      ⟪frobenius (X t),frobenius (F t-(L t*X t+X t*R t))⟫_ℝ ≤
        -(c+d)*‖frobenius (X t)‖^2+‖F t‖*‖frobenius (X t)‖ := by
    change ⟪frobenius (X t),frobeniusCLM (F t-(L t*X t+X t*R t))⟫_ℝ ≤ _
    rw [map_sub,inner_sub_right]
    have hco := sylvester_coercive (hL t ht) (hR t ht) (X t)
    have hcs := real_inner_le_norm (frobenius (X t)) (frobenius (F t))
    rw [frobenius_norm (F t)] at hcs
    change ⟪frobenius (X t),frobenius (F t)⟫_ℝ-
      ⟪frobenius (X t),frobenius (L t*X t+X t*R t)⟫_ℝ ≤ _
    nlinarith
  have hz (t : ℝ) (_ht : t ∈ Set.Icc a b) (hx : frobenius (X t)=0) :
      ‖frobenius (F t-(L t*X t+X t*R t))‖ ≤ ‖F t‖ := by
    have hzero : X t=0 := frobenius_injective (hx.trans (frobeniusLinear.map_zero).symm)
    simp only [hzero,mul_zero,zero_mul,add_zero,sub_zero,frobenius_norm,le_refl]
  simpa only [Function.comp_def,frobeniusCLM_apply,frobenius_norm] using
    dissipative_integral_on hab hd hF.norm he hz

/-- Uniform forced damping, with the exact exponentially decaying initial term. -/
theorem sylvester_gronwall_on {X F L R : ℝ → Matrix ι ι ℝ} {a b c d M : ℝ}
    (hX : ∀ t ∈ Set.Icc a b,HasDerivAt X (F t-(L t*X t+X t*R t)) t)
    (hF : ∀ t ∈ Set.Icc a b,‖F t‖ ≤ M)
    (hL : ∀ t ∈ Set.Icc a b,∀ v : ι → ℝ,
      c*(∑ i,(v i)^2) ≤ ∑ i,∑ j,v i*L t i j*v j)
    (hR : ∀ t ∈ Set.Icc a b,∀ v : ι → ℝ,
      d*(∑ i,(v i)^2) ≤ ∑ i,∑ j,v i*R t i j*v j) :
    ∀ t ∈ Set.Icc a b,‖X t‖ ≤ gronwallBound ‖X a‖ (-(c+d)) M (t-a) := by
  have hd (t : ℝ) (ht : t ∈ Set.Icc a b) := frobeniusCLM.hasFDerivAt.comp_hasDerivAt t (hX t ht)
  have he (t : ℝ) (ht : t ∈ Set.Icc a b) :
      ⟪frobenius (X t),frobenius (F t-(L t*X t+X t*R t))⟫_ℝ ≤
        -(c+d)*‖frobenius (X t)‖^2+M*‖frobenius (X t)‖ := by
    change ⟪frobenius (X t),frobeniusCLM (F t-(L t*X t+X t*R t))⟫_ℝ ≤ _
    rw [map_sub,inner_sub_right]
    have hco := sylvester_coercive (hL t ht) (hR t ht) (X t)
    have hcs := real_inner_le_norm (frobenius (X t)) (frobenius (F t))
    rw [frobenius_norm (F t)] at hcs
    have hmul := mul_le_mul_of_nonneg_right (hF t ht) (norm_nonneg (frobenius (X t)))
    change ⟪frobenius (X t),frobenius (F t)⟫_ℝ-
      ⟪frobenius (X t),frobenius (L t*X t+X t*R t)⟫_ℝ ≤ _
    nlinarith
  have hz (t : ℝ) (ht : t ∈ Set.Icc a b) (hx : frobenius (X t)=0) :
      ‖frobenius (F t-(L t*X t+X t*R t))‖ ≤ M := by
    have hzero : X t=0 := frobenius_injective (hx.trans (frobeniusLinear.map_zero).symm)
    simpa only [hzero,mul_zero,zero_mul,add_zero,sub_zero,frobenius_norm] using hF t ht
  simpa only [Function.comp_def,frobeniusCLM_apply,frobenius_norm] using
    dissipative_gronwall_on hd he hz

/-- Integrated first-parameter error, driven by integrated VALUE error rather
than pulse duration times its initial size. This is the source's C1 mechanism. -/
theorem sylvester_jet_integrated_on {Z X ρ Q L R : ℝ → Matrix ι ι ℝ} {a b c d q : ℝ}
    (hab : a ≤ b) (hρ : ContinuousOn ρ (Set.Icc a b)) (hQ : ContinuousOn Q (Set.Icc a b)) (hX : ContinuousOn X (Set.Icc a b))
    (hZ : ∀ t ∈ Set.Icc a b,HasDerivAt Z ((ρ t-Q t*X t-X t*Q t)-(L t*Z t+Z t*R t)) t)
    (hQn : ∀ t ∈ Set.Icc a b,‖Q t‖ ≤ q)
    (hL : ∀ t ∈ Set.Icc a b,∀ v : ι → ℝ,
      c*(∑ i,(v i)^2) ≤ ∑ i,∑ j,v i*L t i j*v j)
    (hR : ∀ t ∈ Set.Icc a b,∀ v : ι → ℝ,
      d*(∑ i,(v i)^2) ≤ ∑ i,∑ j,v i*R t i j*v j) :
    (c+d)*(∫ t in a..b,‖Z t‖) ≤
      ‖Z a‖+(∫ t in a..b,‖ρ t‖)+2*q*(∫ t in a..b,‖X t‖) := by
  have hF : ContinuousOn (fun t => ρ t-Q t*X t-X t*Q t) (Set.Icc a b) :=
    (hρ.sub (hQ.mul hX)).sub (hX.mul hQ)
  have h := sylvester_integrated_on hab hF hZ hL hR
  have hbnd : (∫ t in a..b,‖ρ t-Q t*X t-X t*Q t‖) ≤
      (∫ t in a..b,‖ρ t‖)+2*q*(∫ t in a..b,‖X t‖) := by
    have hci : ContinuousOn (fun t => ‖ρ t‖+2*q*‖X t‖) (Set.Icc a b) :=
      hρ.norm.add (continuousOn_const.mul hX.norm)
    have hi := intervalIntegral.integral_mono_on (μ := volume) hab (hF.norm.intervalIntegrable_of_Icc hab)
      (hci.intervalIntegrable_of_Icc hab) (fun t ht => jet_forcing_norm (ρ t) (Q t) (X t) (hQn t ht))
    have he : (∫ t in a..b,‖ρ t‖+2*q*‖X t‖) =
        (∫ t in a..b,‖ρ t‖)+(∫ t in a..b,2*q*‖X t‖) := by
      exact intervalIntegral.integral_add (f := fun t => ‖ρ t‖)
        (g := fun t => 2*q*‖X t‖) (hρ.norm.intervalIntegrable_of_Icc hab)
        ((continuousOn_const.mul hX.norm).intervalIntegrable_of_Icc hab)
    rw [he,intervalIntegral.integral_const_mul] at hi
    exact hi
  linarith [norm_nonneg (Z b)]

/-- Quantitative source slow-pulse estimate, retaining both integrated errors
and the smaller pointwise parameter error. Its hypotheses are the two proved
error equations and coefficient residual bounds, NOT a bound on the unknown jet.
C is a single uniform constant and T is the genuine pulse duration. -/
theorem slow_pulse_error_estimate_on
    {X Z ρ ρ₁ Q₁ L R L₁ R₁ : ℝ → Matrix ι ι ℝ}
    {a T γ c d c₁ d₁ C η : ℝ}
    (hT : 1 ≤ T) (hγ : 0 < γ) (hC : 0 ≤ C) (hη : 0 ≤ η)
    (hcd : c+d=γ) (hcd₁ : c₁+d₁=γ)
    (hρ : ContinuousOn ρ (Icc a (a+T))) (hρ₁ : ContinuousOn ρ₁ (Icc a (a+T))) (hQ₁ : ContinuousOn Q₁ (Icc a (a+T)))
    (hX : ∀ t ∈ Icc a (a+T),HasDerivAt X (ρ t-(L t*X t+X t*R t)) t)
    (hZ : ∀ t ∈ Icc a (a+T),HasDerivAt Z ((ρ₁ t-Q₁ t*X t-X t*Q₁ t)-(L₁ t*Z t+Z t*R₁ t)) t)
    (hbρ : ∀ t ∈ Icc a (a+T),‖ρ t‖ ≤ C*η/T)
    (hbρ₁ : ∀ t ∈ Icc a (a+T),‖ρ₁ t‖ ≤ C*η/T)
    (hbQ₁ : ∀ t ∈ Icc a (a+T),‖Q₁ t‖ ≤ C/T)
    (hL : ∀ t ∈ Icc a (a+T),∀ v : ι → ℝ,
      c*(∑ i,(v i)^2) ≤ ∑ i,∑ j,v i*L t i j*v j)
    (hR : ∀ t ∈ Icc a (a+T),∀ v : ι → ℝ,
      d*(∑ i,(v i)^2) ≤ ∑ i,∑ j,v i*R t i j*v j)
    (hL₁ : ∀ t ∈ Icc a (a+T),∀ v : ι → ℝ,
      c₁*(∑ i,(v i)^2) ≤ ∑ i,∑ j,v i*L₁ t i j*v j)
    (hR₁ : ∀ t ∈ Icc a (a+T),∀ v : ι → ℝ,
      d₁*(∑ i,(v i)^2) ≤ ∑ i,∑ j,v i*R₁ t i j*v j)
    (hinit : ‖X a‖ ≤ C*η) (hzinit : Z a=0) :
    (∀ t ∈ Icc a (a+T),‖X t‖ ≤ (C+C/γ)*η) ∧
    (∫ t in a..(a+T),‖X t‖) ≤ 2*C*η/γ ∧
    (∀ t ∈ Icc a (a+T),‖Z t‖ ≤ (C+2*C*(C+C/γ))*η/(γ*T)) ∧
    (∫ t in a..(a+T),‖Z t‖) ≤ C*η/γ+4*C^2*η/γ^2 := by
  have hTpos : 0 < T := by linarith
  have hab : a ≤ a+T := by linarith
  have hXc : ContinuousOn X (Icc a (a+T)) := fun t ht => (hX t ht).continuousAt.continuousWithinAt
  have hXpoint : ∀ t ∈ Icc a (a+T),‖X t‖ ≤ (C+C/γ)*η := by
    intro t ht
    have hg := sylvester_gronwall_on hX hbρ hL hR t ht
    rw [hcd] at hg
    have hg' := damped_gronwall_bound (norm_nonneg (X a))
      (by positivity : 0 ≤ C*η/T) hγ (by linarith [ht.1] : 0 ≤ t-a)
    have htdiv : C*η/T ≤ C*η := div_le_self (by positivity) hT
    have htdiv' : (C*η/T)/γ ≤ C*η/γ := div_le_div_of_nonneg_right htdiv hγ.le
    calc
      ‖X t‖ ≤ ‖X a‖+(C*η/T)/γ := hg.trans hg'
      _ ≤ C*η+C*η/γ := add_le_add hinit htdiv'
      _ = _ := by ring
  have hI (f : ℝ → Matrix ι ι ℝ) (hf : ContinuousOn f (Icc a (a+T)))
      (hb : ∀ t ∈ Icc a (a+T),‖f t‖ ≤ C*η/T) :
      (∫ t in a..(a+T),‖f t‖) ≤ C*η := by
    have hh := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hab
      (hf.norm.intervalIntegrable_of_Icc hab) (continuous_const.intervalIntegrable a (a+T)) hb
    simpa only [intervalIntegral.integral_const,add_sub_cancel_left,smul_eq_mul,
      mul_div_cancel₀ _ hTpos.ne'] using hh
  have hIX : (∫ t in a..(a+T),‖X t‖) ≤ 2*C*η/γ := by
    have hh := sylvester_integrated_on hab hρ hX hL hR
    rw [hcd] at hh
    apply (le_div_iff₀ hγ).2
    nlinarith [hI ρ hρ hbρ,norm_nonneg (X (a+T))]
  have hF : ∀ t ∈ Icc a (a+T),‖ρ₁ t-Q₁ t*X t-X t*Q₁ t‖ ≤
      (C+2*C*(C+C/γ))*η/T := by
    intro t ht
    calc
      _ ≤ ‖ρ₁ t‖+2*(C/T)*‖X t‖ := jet_forcing_norm _ _ _ (hbQ₁ t ht)
      _ ≤ C*η/T+2*(C/T)*((C+C/γ)*η) := by gcongr; exact hbρ₁ t ht; exact hXpoint t ht
      _ = _ := by ring
  have hZpoint : ∀ t ∈ Icc a (a+T),‖Z t‖ ≤ (C+2*C*(C+C/γ))*η/(γ*T) := by
    intro t ht
    have hh := sylvester_gronwall_on hZ hF hL₁ hR₁ t ht
    rw [hcd₁,hzinit,norm_zero] at hh
    have hb := damped_gronwall_bound (le_refl (0:ℝ))
      (by positivity : 0 ≤ (C+2*C*(C+C/γ))*η/T) hγ (by linarith [ht.1] : 0 ≤ t-a)
    calc
      _ ≤ 0+((C+2*C*(C+C/γ))*η/T)/γ := hh.trans hb
      _ = _ := by ring
  refine ⟨hXpoint,hIX,hZpoint,?_⟩
  have hh := sylvester_jet_integrated_on hab hρ₁ hQ₁ hXc hZ hbQ₁ hL₁ hR₁
  rw [hcd₁,hzinit,norm_zero,zero_add] at hh
  have hq : 0 ≤ C/T := by positivity
  have hstep : γ*(∫ t in a..(a+T),‖Z t‖) ≤ C*η+2*(C/T)*(2*C*η/γ) := by
    exact hh.trans (add_le_add (hI ρ₁ hρ₁ hbρ₁) (mul_le_mul_of_nonneg_left hIX (by positivity)))
  have hCT : C/T ≤ C := div_le_self hC hT
  have hmul := mul_le_mul_of_nonneg_right hCT (show 0 ≤ 4*C*η/γ by positivity)
  have hstep' : (∫ t in a..(a+T),‖Z t‖) ≤ (C*η+2*(C/T)*(2*C*η/γ))/γ :=
    (le_div_iff₀ hγ).2 (by simpa only [mul_comm] using hstep)
  calc
    _ ≤ (C*η+2*(C/T)*(2*C*η/γ))/γ  := hstep'
    _ ≤ (C*η+4*C^2*η/γ)/γ := by
      apply div_le_div_of_nonneg_right _ hγ.le
      have he₁ : 2*(C/T)*(2*C*η/γ)=(C/T)*(4*C*η/γ) := by ring
      have he₂ : 4*C^2*η/γ=C*(4*C*η/γ) := by ring
      rw [he₁,he₂]
      exact add_le_add_right hmul _
    _ = _ := by field_simp


end HarmonicCounterexample.LinearODE

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set

namespace HarmonicCounterexample.LinearODE
open Matrix Set
open scoped BigOperators InnerProductSpace Matrix.Norms.Frobenius
variable {E H ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H]
  [Fintype ι] [DecidableEq ι]


attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedAddCommGroupContinuousLinearMapRealId_solutions_5
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedSpaceRealContinuousLinearMapId_solutions_5
local instance instNormedAddCommGroupProdContinuousLinearMapRealId_solutions_5_r39c0fb_1 : NormedAddCommGroup ((E →L[ℝ] E)×(E →L[ℝ] E)) := inferInstance
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedSpaceRealProdContinuousLinearMapId_solutions_5
local instance instNormedAddCommGroupContinuousLinearMapRealIdProd_solutions_5_r39c0fb_1 : NormedAddCommGroup (((E →L[ℝ] E)×(E →L[ℝ] E)) →L[ℝ] ((E →L[ℝ] E)×(E →L[ℝ] E))) := ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedSpaceRealContinuousLinearMapIdProd_solutions_5
theorem actual_slow_pulse_estimates_on (basis : OrthonormalBasis ι ℝ E)
    (A : H → ℝ → E →L[ℝ] E) (b : ℝ → ℝ)
    (B' : H → ℝ → H →L[ℝ] OperatorPhase E →L[ℝ] OperatorPhase E)
    (A' : H → ℝ → H →L[ℝ] E →L[ℝ] E) (p h : H)
    (hA : Continuous (A p)) (hb : Continuous b) (hB' : Continuous (B' p))
    (hA' : Continuous (fun t => A' p t h))
    (hBeval : ∀ t z v,B' p t z v=(0,A' p t z*v.1))
    {M MA Mb : ℝ} (hM : 0 ≤ M) (hMA : 0 ≤ MA) (hMb : 0 ≤ Mb)
    (hnB : ∀ t,‖block (leftAction (A p)) b t‖ ≤ M) (hnB' : ∀ t,‖B' p t‖ ≤ M)
    (hnA : ∀ t,‖A p t‖ ≤ MA) (hnb : ∀ t,|b t| ≤ Mb)
    (hAp : ∀ t x,0 ≤ inner ℝ x (A p t x))
    {l B : ℝ} (hl : 0 < l) (hAc : ∀ t ≤ 0,∀ x,A p t x=(l*(l+B)) • x)
    (hbc : ∀ t ≤ 0,b t=B)
    (Q Qdot Qh Qhdot : ℝ → Matrix ι ι ℝ)
    {a T γ C η : ℝ}
    (hdQ : ∀ t ∈ Icc a (a+T),HasDerivAt Q (Qdot t) t)
    (hdQh : ∀ t ∈ Icc a (a+T),HasDerivAt Qh (Qhdot t) t)
    (hcQdot : ContinuousOn Qdot (Icc a (a+T)))
    (hcQhdot : ContinuousOn Qhdot (Icc a (a+T)))
    (ha : 0 ≤ a) (hT : 1 ≤ T) (hγ : 0 < γ)
    (hC : 0 ≤ C) (hη : 0 ≤ η)
    (hbl : ∀ t ∈ Icc a (a+T),γ ≤ b t)
    (hQpos : ∀ t ∈ Icc a (a+T),∀ v : ι → ℝ,
      0 ≤ ∑ i,∑ j,v i*Q t i j*v j)
    (hρ : ∀ t ∈ Icc a (a+T),
      ‖orthogonalMatrix basis (A p t)-b t • Q t-Q t*Q t-Qdot t‖ ≤ C*η/T)
    (hρh : ∀ t ∈ Icc a (a+T),
      ‖orthogonalMatrix basis (A' p t h)-b t • Qh t-Qh t*Q t-Q t*Qh t-Qhdot t‖ ≤ C*η/T)
    (hQhn : ∀ t ∈ Icc a (a+T),‖Qh t‖ ≤ C/T)
    (hinit : ‖orthogonalMatrix basis (slope (A p) b l a)-Q a‖ ≤ C*η)
    (hjetinit : orthogonalMatrix basis (slopeJet A b B' l p a h)=Qh a) :
    (∀ t ∈ Icc a (a+T),‖orthogonalMatrix basis (slope (A p) b l t)-Q t‖ ≤ (C+C/γ)*η) ∧
    (∫ t in a..a+T,‖orthogonalMatrix basis (slope (A p) b l t)-Q t‖) ≤ 2*C*η/γ ∧
    (∀ t ∈ Icc a (a+T),‖orthogonalMatrix basis (slopeJet A b B' l p t h)-Qh t‖ ≤
      (C+2*C*(C+C/γ))*η/(γ*T)) ∧
    (∫ t in a..a+T,‖orthogonalMatrix basis (slopeJet A b B' l p t h)-Qh t‖) ≤
      C*η/γ+4*C^2*η/γ^2 := by
  let P := fun t => orthogonalMatrix basis (slope (A p) b l t)
  let Ph := fun t => orthogonalMatrix basis (slopeJet A b B' l p t h)
  let ρ := fun t => orthogonalMatrix basis (A p t)-b t • Q t-Q t*Q t-Qdot t
  let ρh := fun t => orthogonalMatrix basis (A' p t h)-b t • Qh t-Qh t*Q t-Q t*Qh t-Qhdot t
  have hu := actual_value_unit_all_time hA hb hMA hMb hnA hnb hAp hl hAc hbc
  have hdP (t : ℝ) : HasDerivAt P
      (orthogonalMatrix basis (A p t)-b t • P t-P t*P t) t :=
    orthogonalMatrix_riccati_deriv basis (slope_deriv hA hb hMA hMb hnA hnb l t (hu t))
  have hdPh (t : ℝ) : HasDerivAt Ph
      (orthogonalMatrix basis (A' p t h)-b t • Ph t-P t*Ph t-Ph t*P t) t :=
    orthogonalMatrix_jet_deriv basis (slopeJet_hasDerivAt_pointwise A b B' A' p h
      hA hb hB' hBeval hM hMA hMb hnB hnB' hnA hnb l t (hu t))
  have hcQ : ContinuousOn Q (Icc a (a+T)) := fun t ht => (hdQ t ht).continuousAt.continuousWithinAt
  have hcQh : ContinuousOn Qh (Icc a (a+T)) := fun t ht => (hdQh t ht).continuousAt.continuousWithinAt
  have hcρ : ContinuousOn ρ (Icc a (a+T)) :=
    ((((orthogonalMatrix basis).continuous.comp hA).continuousOn.sub (hb.continuousOn.smul hcQ)).sub
      (hcQ.mul hcQ)).sub hcQdot
  have hcρh : ContinuousOn ρh (Icc a (a+T)) :=
    (((((orthogonalMatrix basis).continuous.comp hA').continuousOn.sub (hb.continuousOn.smul hcQh)).sub
      (hcQh.mul hcQ)).sub (hcQ.mul hcQh)).sub hcQhdot
  have hPpos (t : ℝ) (ht : t ∈ Icc a (a+T)) (v : ι → ℝ) :
      0 ≤ ∑ i,∑ j,v i*P t i j*v j := by
    have he := orthogonalMatrix_coercive basis (slope (A p) b l t) (c := 0)
      (fun x => by simpa only [zero_mul] using
        slope_nonnegative hA hb hMA hMb hnA hnb hAp hl (ha.trans ht.1) (hu t) x) v
    simpa only [zero_mul] using he
  have hL (t : ℝ) (ht : t ∈ Icc a (a+T)) (v : ι → ℝ) :
      γ*(∑ i,(v i)^2) ≤ ∑ i,∑ j,v i*(b t • (1:Matrix ι ι ℝ)+P t) i j*v j := by
    rw [quadratic_add,quadratic_scalar_one]
    have he := mul_le_mul_of_nonneg_right (hbl t ht)
      (Finset.sum_nonneg (s := Finset.univ) fun i _ => sq_nonneg (v i))
    linarith [hPpos t ht v]
  have he := slow_pulse_error_estimate_on (c := γ) (d := 0) (c₁ := γ) (d₁ := 0)
    hT hγ hC hη (add_zero γ) (add_zero γ) hcρ hcρh hcQh
    (fun t ht => riccati_error_deriv (hdP t) (hdQ t ht))
    (fun t ht => riccati_error_jet_deriv (hdPh t) (hdQh t ht))
    hρ hρh hQhn hL
    (fun t ht v => by simpa only [zero_mul] using hQpos t ht v)
    hL (fun t ht v => by simpa only [zero_mul] using hPpos t ht v)
    hinit (sub_eq_zero.2 hjetinit)
  exact he

end HarmonicCounterexample.LinearODE

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_ScalarODE
attribute [-instance] _root_.OAI.HarmonicCounterexample.ComplexAngular.complexHomogeneous_finite _root_.OAI.HarmonicCounterexample.Control.piLieRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set
open Set

namespace HarmonicCounterexample.LinearODE
open Set
/-- Positive scalar initial value cannot cross zero: the equation itself
makes y*y' nonnegative and y² nondecreasing. -/
lemma scalar_value_positive {A p y v : ℝ → ℝ} (hp : Continuous p)
    (hA : ∀ t,0 ≤ t → 0 ≤ A t)
    (hy : ∀ t,HasDerivAt y (v t) t)
    (hv : ∀ t,HasDerivAt v (A t*y t-p t*v t) t)
    (hy0 : 0 < y 0) (hv0 : 0 ≤ v 0) {t : ℝ} (ht : 0 ≤ t) :
    y 0 ≤ y t ∧ 0 < y t := by
  have hpair : ∀ t,0 ≤ t → 0 ≤ y t*v t := by
    intro s hs
    apply integrating_factor_nonnegative p (fun t => y t*v t)
      (fun t => v t*v t+y t*(A t*y t-p t*v t)) hp
      (fun t => (hy t).mul (hv t)) (mul_nonneg hy0.le hv0) _ hs
    intro u hu
    have h := mul_nonneg (hA u hu) (sq_nonneg (y u))
    nlinarith [sq_nonneg (v u)]
  have hd (t : ℝ) : HasDerivAt (fun s => y s^2) (2*y t*v t) t := by
    simpa using (hy t).fun_pow 2
  have hm : MonotoneOn (fun s => y s^2) (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (continuous_iff_continuousAt.2 (fun t => (hd t).continuousAt)).continuousOn
      (fun t _ => (hd t).hasDerivWithinAt)
      (fun t ht => by have h := hpair t (interior_subset ht);nlinarith)
  have hsq (s : ℝ) (hs : 0 ≤ s) : y 0^2 ≤ y s^2 :=
    hm (by simp) hs hs
  have hpos : 0 < y t := by
    by_contra hn
    have hc : ContinuousOn y (Icc 0 t) := (continuous_iff_continuousAt.2 (fun s => (hy s).continuousAt)).continuousOn
    obtain ⟨s,hs,he⟩ := intermediate_value_Icc' ht hc
      (show (0:ℝ) ∈ Icc (y t) (y 0) from ⟨le_of_not_gt hn,hy0.le⟩)
    have h := hsq s hs.1
    rw [he] at h
    nlinarith
  exact ⟨by have h := hsq t ht;nlinarith,hpos⟩

lemma scalarPhase_init (A p : ℝ → ℝ) (a b : ℝ) : scalarPhase A p a b 0=(a,b) :=
  flow_initial _ _

lemma scalarPhase_deriv {A p : ℝ → ℝ} (hA : Continuous A) (hp : Continuous p)
    {MA Mp : ℝ} (hMA : 0 ≤ MA) (hMp : 0 ≤ Mp)
    (hAn : ∀ t,|A t| ≤ MA) (hpn : ∀ t,|p t| ≤ Mp) (a b t : ℝ) :
    HasDerivAt (scalarPhase A p a b)
      ((scalarPhase A p a b t).2,
        A t*(scalarPhase A p a b t).1-p t*(scalarPhase A p a b t).2) t := by
  have hAc : Continuous (fun t => ContinuousLinearMap.mul ℝ ℝ (A t)) :=
    (ContinuousLinearMap.mul ℝ ℝ).continuous.comp hA
  have hAb (t : ℝ) : ‖ContinuousLinearMap.mul ℝ ℝ (A t)‖ ≤ MA :=
    (ContinuousLinearMap.opNorm_mul_apply_le ℝ ℝ _).trans (by simpa only [Real.norm_eq_abs] using hAn t)
  exact flow_hasDerivAt (block_continuous hAc hp) (by positivity : 0 ≤ 1+MA+Mp)
    (block_bound hMA hMp hAb hpn) (a,b) t

lemma scalarPhase_value_deriv {A p : ℝ → ℝ} (hA : Continuous A) (hp : Continuous p)
    {MA Mp : ℝ} (hMA : 0 ≤ MA) (hMp : 0 ≤ Mp)
    (hAn : ∀ t,|A t| ≤ MA) (hpn : ∀ t,|p t| ≤ Mp) (a b t : ℝ) :
    HasDerivAt (fun s => (scalarPhase A p a b s).1) (scalarPhase A p a b t).2 t :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
    (scalarPhase_deriv hA hp hMA hMp hAn hpn a b t)

lemma scalarPhase_velocity_deriv {A p : ℝ → ℝ} (hA : Continuous A) (hp : Continuous p)
    {MA Mp : ℝ} (hMA : 0 ≤ MA) (hMp : 0 ≤ Mp)
    (hAn : ∀ t,|A t| ≤ MA) (hpn : ∀ t,|p t| ≤ Mp) (a b t : ℝ) :
    HasDerivAt (fun s => (scalarPhase A p a b s).2)
      (A t*(scalarPhase A p a b t).1-p t*(scalarPhase A p a b t).2) t :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
    (scalarPhase_deriv hA hp hMA hMp hAn hpn a b t)

end HarmonicCounterexample.LinearODE

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set
open Set

namespace HarmonicCounterexample.LinearODE

lemma scalarBaseline_init (A p : ℝ → ℝ) (θ : ℝ) : scalarBaseline A p θ 0=θ := by
  simp only [scalarBaseline,scalarPhase_init,div_one]

lemma actual_scalar_baseline_positive {A p : ℝ → ℝ}
    (hA : Continuous A) (hp : Continuous p)
    {MA Mp : ℝ} (hMA : 0 ≤ MA) (hMp : 0 ≤ Mp)
    (hAn : ∀ t,|A t| ≤ MA) (hpn : ∀ t,|p t| ≤ Mp)
    (hAp : ∀ t,0 ≤ t → 0 ≤ A t) {θ : ℝ} (hθ : 0 ≤ θ) {t : ℝ} (ht : 0 ≤ t) :
    1 ≤ (scalarPhase A p 1 θ t).1 ∧ 0 ≤ scalarBaseline A p θ t := by
  have hy := scalarPhase_value_deriv hA hp hMA hMp hAn hpn 1 θ
  have hv := scalarPhase_velocity_deriv hA hp hMA hMp hAn hpn 1 θ
  have hpos (s : ℝ) (hs : 0 ≤ s) : 1 ≤ (scalarPhase A p 1 θ s).1 := by
    simpa only [scalarPhase_init] using
      (scalar_value_positive hp hAp hy hv (by simp [scalarPhase_init])
        (by simpa only [scalarPhase_init] using hθ) hs).1
  have hn : 0 ≤ (scalarPhase A p 1 θ t).2 := by
    apply integrating_factor_nonnegative p _ _ hp hv
      (by simpa only [scalarPhase_init] using hθ) _ ht
    intro s hs
    have h := mul_nonneg (hAp s hs) (le_trans (by norm_num : (0:ℝ) ≤ 1) (hpos s hs))
    nlinarith
  exact ⟨hpos t ht,div_nonneg hn (le_trans (by norm_num) (hpos t ht))⟩

lemma actual_scalar_baseline_deriv {A p : ℝ → ℝ}
    (hA : Continuous A) (hp : Continuous p)
    {MA Mp : ℝ} (hMA : 0 ≤ MA) (hMp : 0 ≤ Mp)
    (hAn : ∀ t,|A t| ≤ MA) (hpn : ∀ t,|p t| ≤ Mp)
    (hAp : ∀ t,0 ≤ t → 0 ≤ A t) {θ : ℝ} (hθ : 0 ≤ θ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (scalarBaseline A p θ)
      (A t-p t*scalarBaseline A p θ t-(scalarBaseline A p θ t)^2) t := by
  have hn : (scalarPhase A p 1 θ t).1 ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (by norm_num) (actual_scalar_baseline_positive hA hp hMA hMp hAn hpn hAp hθ ht).1)
  apply ((scalarPhase_velocity_deriv hA hp hMA hMp hAn hpn 1 θ t).div
    (scalarPhase_value_deriv hA hp hMA hMp hAn hpn 1 θ t) hn).congr_deriv
  dsimp only [scalarBaseline]
  field_simp


/-- The exact baseline remains uniformly close to the limiting positive root.
The estimate has no pulse-duration factor, and is independent of all current
control parameters and of incoming matrix Riccati data. -/
theorem actual_scalar_baseline_close {A p : ℝ → ℝ}
    (hA : Continuous A) (hp : Continuous p)
    {MA Mp : ℝ} (hMA : 0 ≤ MA) (hMp : 0 ≤ Mp)
    (hAn : ∀ t,|A t| ≤ MA) (hpn : ∀ t,|p t| ≤ Mp)
    (hAp : ∀ t,0 ≤ t → 0 ≤ A t) {θ γ M T : ℝ}
    (hθ : 0 ≤ θ) (hγ : 0 < γ) (hM : 0 ≤ M)
    (hpl : ∀ t ∈ Set.Icc 0 T,γ ≤ p t)
    (hF : ∀ t ∈ Set.Icc 0 T,|A t-p t*θ-θ^2| ≤ M) :
    ∀ t ∈ Set.Icc 0 T,|scalarBaseline A p θ t-θ| ≤ M/γ := by
  let v := scalarBaseline A p θ
  have hd (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
      HasDerivAt (fun s => v s-θ) ((A t-p t*θ-θ^2)-(p t+v t+θ)*(v t-θ)) t := by
    apply ((actual_scalar_baseline_deriv hA hp hMA hMp hAn hpn hAp hθ ht.1).sub_const θ).congr_deriv
    dsimp only [v] <;> ring
  have he (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
      ⟪v t-θ,(A t-p t*θ-θ^2)-(p t+v t+θ)*(v t-θ)⟫_ℝ ≤
        -γ*‖v t-θ‖^2+M*‖v t-θ‖ := by
    have hv := (actual_scalar_baseline_positive hA hp hMA hMp hAn hpn hAp hθ ht.1).2
    change 0 ≤ v t at hv
    have hc : γ ≤ p t+v t+θ := by linarith [hpl t ht]
    have hm := mul_le_mul_of_nonneg_right hc (sq_nonneg (v t-θ))
    have hf : (v t-θ)*(A t-p t*θ-θ^2) ≤ M*|v t-θ| := by
      calc
        _ ≤ |(v t-θ)*(A t-p t*θ-θ^2)| := le_abs_self _
        _ = |v t-θ| *|A t-p t*θ-θ^2| := abs_mul _ _
        _ ≤ |v t-θ| *M := mul_le_mul_of_nonneg_left (hF t ht) (abs_nonneg _)
        _ = _ := mul_comm _ _
    simp only [RCLike.inner_apply,conj_trivial,Real.norm_eq_abs,sq_abs]
    nlinarith
  have hz (t : ℝ) (ht : t ∈ Set.Icc 0 T) (h : v t-θ=0) :
      ‖(A t-p t*θ-θ^2)-(p t+v t+θ)*(v t-θ)‖ ≤ M := by
    simpa only [h,mul_zero,sub_zero,Real.norm_eq_abs] using hF t ht
  intro t ht
  have hh := dissipative_gronwall_on hd he hz t ht
  have hzero : v 0-θ=0 := by simp only [v,scalarBaseline_init,sub_self]
  rw [hzero,norm_zero,sub_zero] at hh
  have hb := damped_gronwall_bound (le_refl (0:ℝ)) hM hγ ht.1
  simpa only [zero_add,Real.norm_eq_abs] using hh.trans hb

end HarmonicCounterexample.LinearODE

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_Taylor
attribute [-instance] _root_.OAI.HarmonicCounterexample.ComplexAngular.complexHomogeneous_finite _root_.OAI.HarmonicCounterexample.Control.piLieRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set
open Set

namespace HarmonicCounterexample.PulseTaylor

/-- Two applications of the mean value theorem, retaining the derivative
remainder needed for C1 control of a slow pulse. -/
theorem quadratic_remainder {f f' f'' : ℝ → ℝ} {C : ℝ}
    (hC : 0 ≤ C)
    (hf : ∀ x ∈ Icc (1/2:ℝ) (3/2),HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Icc (1/2:ℝ) (3/2),HasDerivAt f' (f'' x) x)
    (hb : ∀ x ∈ Icc (1/2:ℝ) (3/2),|f'' x| ≤ C) :
    ∀ q ∈ Icc (1/2:ℝ) (3/2),
      |f q-f 1-(q-1)*f' 1| ≤ C*(q-1)^2 ∧ |f' q-f' 1| ≤ C*|q-1| := by
  intro q hq
  have h1 : (1:ℝ) ∈ Icc (1/2:ℝ) (3/2) := by norm_num
  have hder (x : ℝ) (hx : x ∈ Icc (1/2:ℝ) (3/2)) :
      |f' x-f' 1| ≤ C*|x-1| := by
    simpa only [Real.norm_eq_abs] using
      (convex_Icc (1/2:ℝ) (3/2)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun y hy => (hf' y hy).hasDerivWithinAt)
        (fun y hy => by simpa only [Real.norm_eq_abs] using hb y hy) h1 hx
  refine ⟨?_,hder q hq⟩
  let g : ℝ → ℝ := fun x => f x-f 1-(x-1)*f' 1
  have hsub : uIcc (1:ℝ) q ⊆ Icc (1/2:ℝ) (3/2) := uIcc_subset_Icc h1 hq
  have hd (x : ℝ) (hx : x ∈ uIcc (1:ℝ) q) : HasDerivAt g (f' x-f' 1) x := by
    simpa only [g,Pi.sub_apply,id_eq,one_mul] using
      ((hf x (hsub hx)).sub_const (f 1)).fun_sub (((hasDerivAt_id x).sub_const 1).mul_const (f' 1))
  have hdist (x : ℝ) (hx : x ∈ uIcc (1:ℝ) q) : |x-1| ≤ |q-1| := by
    rw [mem_uIcc] at hx
    rcases hx with hx|hx
    · rw [abs_of_nonneg (by linarith : 0 ≤ x-1),abs_of_nonneg (by linarith : 0 ≤ q-1)]
      linarith
    · rw [abs_of_nonpos (by linarith : x-1 ≤ 0),abs_of_nonpos (by linarith : q-1 ≤ 0)]
      linarith
  have hh := (convex_uIcc (1:ℝ) q).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => (hd x hx).hasDerivWithinAt)
    (fun x hx => show ‖f' x-f' 1‖ ≤ C*|q-1| from
      (hder x (hsub hx)).trans (mul_le_mul_of_nonneg_left (hdist x hx) hC))
    (left_mem_uIcc) (right_mem_uIcc)
  have habs : |q-1| * |q-1|=(q-1)^2 := by rw [← sq, sq_abs]
  simpa only [g,sub_self,zero_mul,sub_zero,Real.norm_eq_abs,mul_assoc,habs] using hh

/-- The scalar power appearing in the genuine Berger angular operator has a
uniform quadratic value remainder AND a uniform linear derivative remainder. -/
theorem rpow_remainder (r : ℝ) : ∃ C : ℝ,0 ≤ C ∧
    ∀ q ∈ Icc (1/2:ℝ) (3/2),
      |q^r-1-r*(q-1)| ≤ C*(q-1)^2 ∧
      |r*q^(r-1)-r| ≤ C*|q-1| := by
  have hc : ContinuousOn (fun x : ℝ => r*(r-1)*x^(r-2)) (Icc (1/2:ℝ) (3/2)) := by
    apply continuousOn_const.mul
    exact continuousOn_id.rpow_const (fun x hx => Or.inl (by change x ≠ 0; linarith [hx.1]))
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  let C := max B 0
  have hC : 0 ≤ C := le_max_right _ _
  have hf (x : ℝ) (hx : x ∈ Icc (1/2:ℝ) (3/2)) :
      HasDerivAt (fun q : ℝ => q^r) (r*x^(r-1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl (by linarith [hx.1]))
  have hd (x : ℝ) (hx : x ∈ Icc (1/2:ℝ) (3/2)) :
      HasDerivAt (fun q : ℝ => r*q^(r-1)) (r*(r-1)*x^(r-2)) x := by
    have hh := (Real.hasDerivAt_rpow_const (p := r-1) (Or.inl (by linarith [hx.1] : x ≠ 0))).const_mul r
    simpa only [sub_sub,show (1+1:ℝ)=2 by norm_num,mul_assoc] using hh
  have hh := quadratic_remainder hC hf hd
    (fun x hx => (hB x hx).trans (le_max_left _ _))
  refine ⟨C,hC,fun q hq => ?_⟩
  simpa only [Real.one_rpow,mul_one,mul_comm (q-1) r] using hh q hq

end HarmonicCounterexample.PulseTaylor

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set
open Set

namespace HarmonicCounterexample.PulseTaylor
open Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma angular_hasDerivAt (r : ℝ) (b D : E) {q : ℝ} (hq : q ≠ 0) :
    HasDerivAt (angular r b D) (angularD r b D q) q := by
  have h1 := Real.hasDerivAt_rpow_const (p := r) (Or.inl hq)
  have h2 := Real.hasDerivAt_rpow_const (p := r-1) (Or.inl hq)
  have hh := (h1.smul_const b).fun_add ((h1.fun_sub h2).smul_const D)
  change HasDerivAt (fun y : ℝ => y^r • b+(y^r-y^(r-1)) • D) _ q
  simpa only [angularD,sub_sub,show (1+1:ℝ)=2 by norm_num] using hh

/-- Genuine uniform C1 Taylor control of the angular operator, rather than
an endpoint assertion or a formal Taylor expansion taken as an axiom. -/
theorem angular_remainder (r : ℝ) (b D : E) : ∃ C : ℝ,0 ≤ C ∧
    ∀ q ∈ Icc (1/2:ℝ) (3/2),
      ‖angular r b D q-b-(q-1) • (r • b+D)‖ ≤ C*(q-1)^2 ∧
      ‖angularD r b D q-(r • b+D)‖ ≤ C*|q-1| := by
  obtain ⟨C₁,hC₁,h₁⟩ := rpow_remainder r
  obtain ⟨C₂,hC₂,h₂⟩ := rpow_remainder (r-1)
  let C := C₁*‖b‖+(C₁+C₂)*‖D‖
  refine ⟨C,by dsimp [C] <;> positivity,?_⟩
  intro q hq
  have hv1 := (h₁ q hq).1
  have hv2 := (h₂ q hq).1
  have hd1 := (h₁ q hq).2
  have hd2 := (h₂ q hq).2
  have value_eq : angular r b D q-b-(q-1) • (r • b+D) =
      (q^r-1-r*(q-1)) • b+
        ((q^r-1-r*(q-1))-(q^(r-1)-1-(r-1)*(q-1))) • D := by
    dsimp [angular]
    module
  have deriv_eq : angularD r b D q-(r • b+D) =
      (r*q^(r-1)-r) • b+
        ((r*q^(r-1)-r)-((r-1)*q^((r-1)-1)-(r-1))) • D := by
    rw [show (r-1)-1=r-2 by ring]
    dsimp [angularD]
    module
  constructor
  · rw [value_eq]
    calc
      _ ≤ ‖(q^r-1-r*(q-1)) • b‖+
          ‖((q^r-1-r*(q-1))-(q^(r-1)-1-(r-1)*(q-1))) • D‖ := norm_add_le _ _
      _ ≤ (C₁*(q-1)^2)*‖b‖+((C₁+C₂)*(q-1)^2)*‖D‖ := by
        simp only [norm_smul,Real.norm_eq_abs]
        have hs := (abs_sub _ _).trans (add_le_add hv1 hv2)
        apply add_le_add
        · exact mul_le_mul_of_nonneg_right hv1 (norm_nonneg b)
        · apply mul_le_mul_of_nonneg_right _ (norm_nonneg D)
          nlinarith
      _ = C*(q-1)^2 := by dsimp [C] <;> ring
  · rw [deriv_eq]
    calc
      _ ≤ ‖(r*q^(r-1)-r) • b‖+
          ‖((r*q^(r-1)-r)-((r-1)*q^((r-1)-1)-(r-1))) • D‖ := norm_add_le _ _
      _ ≤ (C₁*|q-1|)*‖b‖+((C₁+C₂)*|q-1|)*‖D‖ := by
        simp only [norm_smul,Real.norm_eq_abs]
        have hs := (abs_sub _ _).trans (add_le_add hd1 hd2)
        apply add_le_add
        · exact mul_le_mul_of_nonneg_right hd1 (norm_nonneg b)
        · apply mul_le_mul_of_nonneg_right _ (norm_nonneg D)
          nlinarith
      _ = C*|q-1| := by dsimp [C]; ring

/-- Separation of the slowly varying scale from the small pulse. In the source
α=a(t)^{-2}, β=a_*^{-2}, δ=z/T. -/
lemma scaled_value_error {F b L : E} {α β δ C : ℝ}
    (hF : ‖F-b-δ • L‖ ≤ C*δ^2) :
    ‖α • F-α • b-(β*δ) • L‖ ≤
      |α| *C*δ^2+|α-β| *|δ| *‖L‖ := by
  have he : α • F-α • b-(β*δ) • L =
      α • (F-b-δ • L)+((α-β)*δ) • L := by module
  rw [he]
  calc
    _ ≤ ‖α • (F-b-δ • L)‖+‖((α-β)*δ) • L‖ := norm_add_le _ _
    _ = |α| *‖F-b-δ • L‖+|α-β| *|δ| *‖L‖ := by rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,mul_assoc]
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hF (abs_nonneg α)]

lemma scaled_deriv_error {F L : E} {α β δ C : ℝ}
    (hF : ‖F-L‖ ≤ C*|δ|) :
    ‖α • F-β • L‖ ≤ |α| *C*|δ|+|α-β| *‖L‖ := by
  have he : α • F-β • L=α • (F-L)+(α-β) • L := by module
  rw [he]
  calc
    _ ≤ ‖α • (F-L)‖+‖(α-β) • L‖ := norm_add_le _ _
    _ = |α| *‖F-L‖+|α-β| *‖L‖ := by simp only [norm_smul,Real.norm_eq_abs]
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hF (abs_nonneg α)]

end HarmonicCounterexample.PulseTaylor

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set
open Set

namespace HarmonicCounterexample.PulseTaylor
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Uniform value AND parameter-direction remainders for the exact slowly
scaled Berger operator. No coefficient approximation is a hypothesis. -/
theorem berger_slow_pulse_remainders (r : ℝ) (b D : E) {M Z : ℝ}
    (hM : 0 ≤ M) (hZ : 0 ≤ Z) :
    ∃ C : ℝ,0 ≤ C ∧ ∀ α β δ τ z zh : ℝ,
      0 ≤ δ → 0 ≤ τ → |α| ≤ M → |α-β| ≤ δ → |z| ≤ Z → |zh| ≤ Z →
      1+τ*z ∈ Set.Icc (1/2:ℝ) (3/2) →
      ‖α • angular r b D (1+τ*z)-α • b-(β*τ*z) • (r • b+D)‖ ≤ C*(δ*τ+τ^2) ∧
      ‖(τ*zh) • (α • angularD r b D (1+τ*z)-β • (r • b+D))‖ ≤ C*(δ*τ+τ^2) := by
  obtain ⟨C₀,hC₀,hrem⟩ := angular_remainder r b D
  let L := r • b+D
  let C := M*C₀*Z^2+Z*‖L‖
  have hC : 0 ≤ C := by dsimp [C] <;> positivity
  refine ⟨C,hC,?_⟩
  intro α β δ τ z zh hδ hτ hα hscale hz hzh hq
  obtain ⟨hval,hder⟩ := hrem (1+τ*z) hq
  have he : 1+τ*z-1=τ*z := by ring
  rw [he] at hval hder
  have hp : |τ*z| ≤ τ*Z := by rw [abs_mul,abs_of_nonneg hτ];gcongr
  have hsq : (τ*z)^2 ≤ τ^2*Z^2 := by
    have hh := mul_self_le_mul_self (abs_nonneg (τ*z)) hp
    simpa only [← sq,sq_abs,mul_pow] using hh
  have hcτ : 0 ≤ δ*τ := mul_nonneg hδ hτ
  have hC₁ : M*C₀*Z^2 ≤ C := by dsimp [C];exact le_add_of_nonneg_right (by positivity)
  have hC₂ : Z*‖L‖ ≤ C := by dsimp [C];exact le_add_of_nonneg_left (by positivity)
  have htarget : M*C₀*τ^2*Z^2+δ*τ*Z*‖L‖ ≤ C*(δ*τ+τ^2) := by
    have h₁ := mul_le_mul_of_nonneg_right hC₁ (sq_nonneg τ)
    have h₂ := mul_le_mul_of_nonneg_right hC₂ hcτ
    nlinarith
  constructor
  · have hv := scaled_value_error (α := α) (β := β) hval
    rw [show β*(τ*z)=β*τ*z by ring] at hv
    apply hv.trans
    calc
      |α| *C₀*(τ*z)^2+|α-β| *|τ*z| *‖r • b+D‖ ≤
          M*C₀*(τ^2*Z^2)+δ*(τ*Z)*‖L‖ := by
            dsimp only [L]
            gcongr
      _ ≤ _ := by nlinarith [htarget]
  · have hd := scaled_deriv_error (α := α) (β := β) hder
    rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg hτ]
    calc
      τ*|zh| *‖α • angularD r b D (1+τ*z)-β • (r • b+D)‖ ≤
          τ*Z*(M*C₀*(τ*Z)+δ*‖L‖) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left hzh hτ) _ (norm_nonneg _) (by positivity)
            apply hd.trans
            dsimp only [L]
            gcongr
      _ ≤ _ := by nlinarith [htarget]

end HarmonicCounterexample.PulseTaylor

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_PulseODE
attribute [-instance] _root_.OAI.HarmonicCounterexample.ComplexAngular.complexHomogeneous_finite _root_.OAI.HarmonicCounterexample.Control.piLieRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set
open Set

namespace HarmonicCounterexample.LinearODE
variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]

/-- Exact scalar-baseline cancellation. Keeping v exact removes a term of
size (a-a_*) times the long pulse duration. -/
lemma slow_residual_identity (A₀ p p₀ v θ τ : ℝ) (S Sdot Err : R) :
    (A₀ • (1:R)+((p₀+2*θ)*τ) • S+Err)-
      p • (v • (1:R)+τ • S)-(v • (1:R)+τ • S)*(v • (1:R)+τ • S)-
      ((A₀-p*v-v^2) • (1:R)+(τ^2) • Sdot) =
      Err+((p₀+2*θ-p-2*v)*τ) • S-(τ^2) • (S*S+Sdot) := by
  simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,smul_smul,smul_add]
  module

/-- Exact first parameter derivative of that residual. The scalar baseline and
p are independent of the CURRENT control parameter. -/
lemma slow_residual_jet_identity (p p₀ v θ τ : ℝ) (S Sh Shdot Errh : R) :
    (((p₀+2*θ)*τ) • Sh+Errh)-p • (τ • Sh)-
      (τ • Sh)*(v • (1:R)+τ • S)-(v • (1:R)+τ • S)*(τ • Sh)-
      (τ^2) • Shdot =
      Errh+((p₀+2*θ-p-2*v)*τ) • Sh-(τ^2) • (Sh*S+S*Sh+Shdot) := by
  simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,smul_smul,smul_add]
  module

/-- A uniform slow-pulse residual bound with completely explicit constants. -/
lemma slow_residual_bound {Err S Sdot : R} {C δ τ ε : ℝ}
    (hC : 0 ≤ C) (hδ : 0 ≤ δ) (hτ : 0 ≤ τ)
    (he : ‖Err‖ ≤ C*(δ*τ+τ^2)) (hε : |ε| ≤ 3*C*δ)
    (hS : ‖S‖ ≤ C) (hSd : ‖Sdot‖ ≤ C) :
    ‖Err+(ε*τ) • S-(τ^2) • (S*S+Sdot)‖ ≤
      (3*C^2+2*C)*(δ*τ+τ^2) := by
  have hn : ‖S*S+Sdot‖ ≤ C^2+C := by
    calc
      _ ≤ ‖S*S‖+‖Sdot‖ := norm_add_le _ _
      _ ≤ ‖S‖*‖S‖+C := add_le_add (norm_mul_le _ _) hSd
      _ ≤ C*C+C := by nlinarith [mul_self_le_mul_self (norm_nonneg S) hS]
      _ = _ := by ring
  calc
    _ ≤ ‖Err‖+‖(ε*τ) • S‖+‖(τ^2) • (S*S+Sdot)‖ :=
      (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ = ‖Err‖+|ε| *τ*‖S‖+τ^2*‖S*S+Sdot‖ := by
      simp only [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg hτ,abs_of_nonneg (sq_nonneg τ),mul_assoc]
    _ ≤ C*(δ*τ+τ^2)+(3*C*δ)*τ*C+τ^2*(C^2+C) := by
      gcongr
    _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg C) (sq_nonneg τ),mul_nonneg hC (mul_nonneg hδ hτ)]

lemma slow_residual_jet_bound {Errh S Sh Shdot : R} {C δ τ ε : ℝ}
    (hC : 0 ≤ C) (hδ : 0 ≤ δ) (hτ : 0 ≤ τ)
    (he : ‖Errh‖ ≤ C*(δ*τ+τ^2)) (hε : |ε| ≤ 3*C*δ)
    (hS : ‖S‖ ≤ C) (hSh : ‖Sh‖ ≤ C) (hShd : ‖Shdot‖ ≤ C) :
    ‖Errh+(ε*τ) • Sh-(τ^2) • (Sh*S+S*Sh+Shdot)‖ ≤
      (3*C^2+2*C)*(δ*τ+τ^2) := by
  have hn : ‖Sh*S+S*Sh+Shdot‖ ≤ 2*C^2+C := by
    calc
      _ ≤ ‖Sh*S+S*Sh‖+‖Shdot‖ := norm_add_le _ _
      _ ≤ (‖Sh*S‖+‖S*Sh‖)+C := add_le_add (norm_add_le _ _) hShd
      _ ≤ (‖Sh‖*‖S‖+‖S‖*‖Sh‖)+C := by gcongr <;> exact norm_mul_le _ _
      _ ≤ (C*C+C*C)+C := by gcongr
      _ = _ := by ring
  calc
    _ ≤ ‖Errh‖+‖(ε*τ) • Sh‖+‖(τ^2) • (Sh*S+S*Sh+Shdot)‖ :=
      (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ = ‖Errh‖+|ε| *τ*‖Sh‖+τ^2*‖Sh*S+S*Sh+Shdot‖ := by
      simp only [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg hτ,abs_of_nonneg (sq_nonneg τ),mul_assoc]
    _ ≤ C*(δ*τ+τ^2)+(3*C*δ)*τ*C+τ^2*(2*C^2+C) := by gcongr
    _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg C) (sq_nonneg τ),mul_nonneg hC (mul_nonneg hδ hτ)]

end HarmonicCounterexample.LinearODE

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set
open Set

namespace HarmonicCounterexample.LinearODE
open HarmonicCounterexample.PulseTaylor
variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]

/-- Uniform residual AND true parameter-direction residual estimates for the
exact Berger comparison. The constant is chosen before the scalar history,
small deviation, duration, pulse position and parameters. All nonlinear
angular remainders are proved, not hypotheses. -/
theorem berger_comparison_residuals (r B β p₀ θ : ℝ) (D : R)
    {M Z K : ℝ} (hM : 0 ≤ M) (hZ : 0 ≤ Z) (hK : 0 ≤ K)
    (hc : p₀+2*θ ≠ 0) :
    ∃ C : ℝ,0 ≤ C ∧ ∀ α p v δ τ z zd zh zhd : ℝ,
      0 ≤ δ → 0 ≤ τ → |α| ≤ M → |α-β| ≤ δ → |p-p₀| ≤ δ → |v-θ| ≤ K*δ →
      |z| ≤ Z → |zd| ≤ Z → |zh| ≤ Z → |zhd| ≤ Z →
      1+τ*z ∈ Set.Icc (1/2:ℝ) (3/2) →
      let S := bergerSlowGenerator r B β p₀ θ z D
      let Sd := bergerSlowGenerator r B β p₀ θ zd D
      let Sh := bergerSlowGenerator r B β p₀ θ zh D
      let Shd := bergerSlowGenerator r B β p₀ θ zhd D
      let Q := v • (1:R)+τ • S
      ‖α • angular r (B • (1:R)) D (1+τ*z)-p • Q-Q*Q-
        ((α*B-p*v-v^2) • (1:R)+(τ^2) • Sd)‖ ≤ C*(δ*τ+τ^2) ∧
      ‖(τ*zh) • (α • angularD r (B • (1:R)) D (1+τ*z))-
        p • (τ • Sh)-(τ • Sh)*Q-Q*(τ • Sh)-(τ^2) • Shd‖ ≤ C*(δ*τ+τ^2) := by
  obtain ⟨C₀,hC₀,hrem⟩ := berger_slow_pulse_remainders r (B • (1:R)) D hM hZ
  let L := r • (B • (1:R))+D
  let A := |β/(p₀+2*θ)| *Z*‖L‖
  let C₁ := C₀+A+K+1
  have hA : 0 ≤ A := by dsimp [A] <;> positivity
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁] <;> linarith
  have h₀ : C₀ ≤ C₁ := by dsimp [C₁] <;> linarith
  have h₁ : A ≤ C₁ := by dsimp [C₁] <;> linarith
  have h₂ : K ≤ C₁ := by dsimp [C₁] <;> linarith
  have h₃ : 1 ≤ C₁ := by dsimp [C₁] <;> linarith
  refine ⟨3*C₁^2+2*C₁,by positivity,?_⟩
  intro α p v δ τ z zd zh zhd hδ hτ hα hscale hp hv hz hzd hzh hzhd hq
  dsimp only
  have hSn (x : ℝ) (hx : |x| ≤ Z) : ‖bergerSlowGenerator r B β p₀ θ x D‖ ≤ C₁ := by
    calc
      _ = |β/(p₀+2*θ)| *|x| *‖L‖ := by simp only [bergerSlowGenerator,norm_smul,Real.norm_eq_abs,abs_mul,L]
      _ ≤ A := by dsimp [A];gcongr
      _ ≤ C₁ := h₁
  have hε : |p₀+2*θ-p-2*v| ≤ 3*C₁*δ := by
    have he : p₀+2*θ-p-2*v= -(p-p₀)-2*(v-θ) := by ring
    rw [he]
    calc
      _ ≤ |-(p-p₀)|+|2*(v-θ)| := abs_sub _ _
      _ = |p-p₀|+2*|v-θ| := by rw [abs_neg,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      _ ≤ δ+2*(K*δ) := by gcongr
      _ ≤ 3*C₁*δ := by nlinarith [mul_le_mul_of_nonneg_right h₂ hδ,mul_le_mul_of_nonneg_right h₃ hδ]
  obtain ⟨he,hej⟩ := hrem α β δ τ z zh hδ hτ hα hscale hz hzh hq
  have hfac (x : ℝ) : ((p₀+2*θ)*τ) • bergerSlowGenerator r B β p₀ θ x D=
      (β*τ*x) • L := by
    rw [bergerSlowGenerator,smul_smul]
    change (((p₀+2*θ)*τ)*(β/(p₀+2*θ)*x)) • L=(β*τ*x) • L
    congr 1
    field_simp
  let Err := α • angular r (B • (1:R)) D (1+τ*z)-α • (B • (1:R))-(β*τ*z) • L
  let Errh := (τ*zh) • (α • angularD r (B • (1:R)) D (1+τ*z)-β • L)
  have he' : ‖Err‖ ≤ C₁*(δ*τ+τ^2) := he.trans (mul_le_mul_of_nonneg_right h₀ (by positivity))
  have hej' : ‖Errh‖ ≤ C₁*(δ*τ+τ^2) := hej.trans (mul_le_mul_of_nonneg_right h₀ (by positivity))
  have hvId : (α*B) • (1:R)+((p₀+2*θ)*τ) • bergerSlowGenerator r B β p₀ θ z D+Err=
      α • angular r (B • (1:R)) D (1+τ*z) := by
    rw [hfac]
    dsimp only [Err]
    simp only [smul_smul]
    abel
  have hjId : ((p₀+2*θ)*τ) • bergerSlowGenerator r B β p₀ θ zh D+Errh=
      (τ*zh) • (α • angularD r (B • (1:R)) D (1+τ*z)) := by
    rw [hfac]
    dsimp only [Errh]
    simp only [smul_sub,smul_smul]
    rw [show τ*zh*β=β*τ*zh by ring]
    abel
  constructor
  · rw [← hvId,slow_residual_identity]
    exact slow_residual_bound hC₁ hδ hτ he' hε (hSn z hz) (hSn zd hzd)
  · rw [← hjId,slow_residual_jet_identity]
    exact slow_residual_jet_bound hC₁ hδ hτ hej' hε (hSn z hz) (hSn zh hzh) (hSn zhd hzhd)

end HarmonicCounterexample.LinearODE

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set
open Set

namespace HarmonicCounterexample.LinearODE
open Set

/-- The exact source scalar baseline, forced by B/a(t)^2, deviates from
its limiting root by O(delta), uniformly in the pulse length. -/
theorem berger_scalar_baseline_close {α p : ℝ → ℝ}
    (hα : Continuous α) (hp : Continuous p)
    {M Mp B β p₀ θ γ δ T : ℝ}
    (hM : 0 ≤ M) (hMp : 0 ≤ Mp) (hθ : 0 ≤ θ) (hγ : 0 < γ) (hδ : 0 ≤ δ)
    (hαn : ∀ t,|α t| ≤ M) (hpn : ∀ t,|p t| ≤ Mp)
    (hAp : ∀ t,0 ≤ t → 0 ≤ α t*B) (hroot : β*B-p₀*θ-θ^2=0)
    (hscale : ∀ t ∈ Icc 0 T,|α t-β| ≤ δ)
    (hpt : ∀ t ∈ Icc 0 T,|p t-p₀| ≤ δ)
    (hpl : ∀ t ∈ Icc 0 T,γ ≤ p t) :
    ∀ t ∈ Icc 0 T,|scalarBaseline (fun s => α s*B) p θ t-θ| ≤
      ((|B|+|θ|)/γ)*δ := by
  have hAB (t : ℝ) : |α t*B| ≤ M*|B| := by rw [abs_mul];gcongr;exact hαn t
  have hF (t : ℝ) (ht : t ∈ Icc 0 T) :
      |α t*B-p t*θ-θ^2| ≤ (|B|+|θ|)*δ := by
    have he : α t*B-p t*θ-θ^2=(α t-β)*B-(p t-p₀)*θ := by nlinarith [hroot]
    rw [he]
    calc
      _ ≤ |(α t-β)*B|+|(p t-p₀)*θ| := abs_sub _ _
      _ = |α t-β| *|B|+|p t-p₀| *|θ| := by rw [abs_mul,abs_mul]
      _ ≤ δ*|B|+δ*|θ| := by gcongr;exact hscale t ht;exact hpt t ht
      _ = _ := by ring
  have hh := actual_scalar_baseline_close (hα.mul continuous_const) hp
    (show 0 ≤ M*|B| by positivity) hMp hAB hpn hAp hθ hγ
    (show 0 ≤ (|B|+|θ|)*δ by positivity) hpl hF
  intro t ht
  exact (hh t ht).trans_eq (by ring)

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]

/-- Model-specific residuals with the actual scalar PB baseline substituted.
The resulting C is fixed BEFORE all histories, scalar coefficient functions,
period lengths, pulse positions and control parameters. This is the analytic
uniformity required for recursive attainment, not a compactness claim about
an unspecified incoming Riccati matrix. -/
theorem actual_berger_comparison_residuals (r B β p₀ θ γ : ℝ) (D : R)
    {M Z : ℝ} (hM : 0 ≤ M) (hZ : 0 ≤ Z) (hθ : 0 ≤ θ) (hγ : 0 < γ)
    (hc : p₀+2*θ ≠ 0) (hroot : β*B-p₀*θ-θ^2=0) :
    ∃ C : ℝ,0 ≤ C ∧ ∀ (α p : ℝ → ℝ) (Mp δ T τ : ℝ),
      Continuous α → Continuous p → 0 ≤ Mp → 0 ≤ δ → 0 ≤ τ →
      (∀ t,|α t| ≤ M) → (∀ t,|p t| ≤ Mp) →
      (∀ t,0 ≤ t → 0 ≤ α t*B) →
      (∀ t ∈ Icc 0 T,|α t-β| ≤ δ) →
      (∀ t ∈ Icc 0 T,|p t-p₀| ≤ δ) →
      (∀ t ∈ Icc 0 T,γ ≤ p t) →
      ∀ t ∈ Icc 0 T,∀ z zd zh zhd : ℝ,
        |z| ≤ Z → |zd| ≤ Z → |zh| ≤ Z → |zhd| ≤ Z →
        1+τ*z ∈ Icc (1/2:ℝ) (3/2) →
        let v := scalarBaseline (fun s => α s*B) p θ t
        let S := bergerSlowGenerator r B β p₀ θ z D
        let Sd := bergerSlowGenerator r B β p₀ θ zd D
        let Sh := bergerSlowGenerator r B β p₀ θ zh D
        let Shd := bergerSlowGenerator r B β p₀ θ zhd D
        let Q := v • (1:R)+τ • S
        ‖α t • PulseTaylor.angular r (B • (1:R)) D (1+τ*z)-p t • Q-Q*Q-
          ((α t*B-p t*v-v^2) • (1:R)+(τ^2) • Sd)‖ ≤ C*(δ*τ+τ^2) ∧
        ‖(τ*zh) • (α t • PulseTaylor.angularD r (B • (1:R)) D (1+τ*z))-
          p t • (τ • Sh)-(τ • Sh)*Q-Q*(τ • Sh)-(τ^2) • Shd‖ ≤ C*(δ*τ+τ^2) := by
  obtain ⟨C,hC,hres⟩ := berger_comparison_residuals r B β p₀ θ D hM hZ
    (show 0 ≤ (|B|+|θ|)/γ by positivity) hc
  refine ⟨C,hC,?_⟩
  intro α p Mp δ T τ hα hp hMp hδ hτ hαn hpn hAp hscale hpt hpl t ht z zd zh zhd hz hzd hzh hzhd hq
  exact hres (α t) (p t) (scalarBaseline (fun s => α s*B) p θ t) δ τ z zd zh zhd
    hδ hτ (hαn t) (hscale t ht) (hpt t ht)
    (berger_scalar_baseline_close hα hp hM hMp hθ hγ hδ hαn hpn hAp hroot hscale hpt hpl t ht)
    hz hzd hzh hzhd hq

end HarmonicCounterexample.LinearODE

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set
open Set

namespace HarmonicCounterexample.LinearODE
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma scalar_plus_small_coercive {S : E →L[ℝ] E} {v τ C : ℝ}
    (hτ : 0 ≤ τ) (hSn : ‖S‖ ≤ C) :
    ∀ x : E,(v-τ*C)*‖x‖^2 ≤ inner ℝ x ((v • (1:E →L[ℝ] E)+τ • S) x) := by
  intro x
  have hb : ‖S x‖ ≤ C*‖x‖ := (S.le_opNorm x).trans
    (mul_le_mul_of_nonneg_right hSn (norm_nonneg x))
  have hh := neg_le_of_abs_le (abs_real_inner_le_norm x (S x))
  have he := mul_le_mul_of_nonneg_left hb (norm_nonneg x)
  have hτh := mul_le_mul_of_nonneg_left hh hτ
  have ht := mul_le_mul_of_nonneg_left he hτ
  simp only [add_apply,smul_apply,one_apply_eq_self,inner_add_right,inner_smul_right,
    real_inner_self_eq_norm_sq]
  nlinarith

end HarmonicCounterexample.LinearODE

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set
open Set

namespace HarmonicCounterexample.LinearODE
open Set Matrix
open scoped BigOperators InnerProductSpace Matrix.Norms.Frobenius
variable {E H ι κ : Type*} [Fintype κ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H]
  [Fintype ι] [DecidableEq ι]

attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedAddCommGroupContinuousLinearMapRealId_solutions_7
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedSpaceRealContinuousLinearMapId_solutions_7
local instance instNormedAddCommGroupProdContinuousLinearMapRealId_solutions_7_r39c0fb_1 : NormedAddCommGroup ((E →L[ℝ] E)×(E →L[ℝ] E)) := inferInstance
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedSpaceRealProdContinuousLinearMapId_solutions_7
local instance instNormedAddCommGroupContinuousLinearMapRealIdProd_solutions_7_r39c0fb_1 : NormedAddCommGroup (((E →L[ℝ] E)×(E →L[ℝ] E)) →L[ℝ] ((E →L[ℝ] E)×(E →L[ℝ] E))) := ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedSpaceRealContinuousLinearMapIdProd_solutions_7
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedAddCommGroupContinuousLinearMapRealIdMatrix_solutions_1
local instance instNormedSpaceRealContinuousLinearMapIdMatrix_solutions_1_r39c0fb_1 : NormedSpace ℝ ((E →L[ℝ] E) →L[ℝ] Matrix ι ι ℝ) := ContinuousLinearMap.toNormedSpace
/-- Actual finite switched Berger word: its angular generator can change on
round gaps. The smooth first-order coefficient and its derivative are supplied
by the explicit finite pulse family, not by differentiating a discontinuous
selector. Nonlinear residuals are produced uniformly over the FINITE library.
The one constant is chosen before every history, selector, shape and duration. -/
theorem actual_switched_berger_estimates (basis : OrthonormalBasis ι ℝ E)
    (r B β p₀ θ γ : ℝ) (D : κ → E →L[ℝ] E) {M Z : ℝ}
    (hM : 0 ≤ M) (hZ : 0 ≤ Z) (hθ : 0 ≤ θ) (hγ : 0 < γ)
    (hc : p₀+2*θ ≠ 0) (hroot : β*B-p₀*θ-θ^2=0) :
    ∃ C : ℝ,1 ≤ C ∧ ∀ (A : H → ℝ → E →L[ℝ] E) (b : ℝ → ℝ)
      (B' : H → ℝ → H →L[ℝ] OperatorPhase E →L[ℝ] OperatorPhase E)
      (A' : H → ℝ → H →L[ℝ] E →L[ℝ] E) (x h : H)
      (α p z zd zh zhd : ℝ → ℝ) (d : ℝ → κ)
      (S Sd Sh Shd : ℝ → E →L[ℝ] E) (Mp MB MA Mb l B₀ a T δ ε : ℝ),
      Continuous (A x) → Continuous b → Continuous (B' x) →
      Continuous (fun t => A' x t h) →
      (∀ t v w,B' x t v w=(0,A' x t v*w.1)) →
      0 ≤ MB → 0 ≤ MA → 0 ≤ Mb →
      (∀ t,‖block (leftAction (A x)) b t‖ ≤ MB) → (∀ t,‖B' x t‖ ≤ MB) →
      (∀ t,‖A x t‖ ≤ MA) → (∀ t,|b t| ≤ Mb) →
      (∀ t v,0 ≤ inner ℝ v (A x t v)) → 0 < l →
      (∀ t ≤ 0,∀ v,A x t v=(l*(l+B₀)) • v) → (∀ t ≤ 0,b t=B₀) →
      Continuous α → Continuous p → 0 ≤ Mp →
      (∀ t,|α t| ≤ M) → (∀ t,|p t| ≤ Mp) → (∀ t,0 ≤ t → 0 ≤ α t*B) →
      0 ≤ a → 1 ≤ T → 0 ≤ δ → 0 ≤ ε →
      (∀ t ∈ Icc 0 T,|α t-β| ≤ δ) → (∀ t ∈ Icc 0 T,|p t-p₀| ≤ δ) →
      (∀ t ∈ Icc 0 T,γ ≤ p t) →
      (∀ u,HasDerivAt S (Sd u) u) → (∀ u,HasDerivAt Sh (Shd u) u) →
      Continuous Sd → Continuous Shd → S 0=0 → Sh 0=0 →
      (∀ u,S u=bergerSlowGenerator r B β p₀ θ (z u) (D (d u)) ∧
        Sd u=bergerSlowGenerator r B β p₀ θ (zd u) (D (d u)) ∧
        Sh u=bergerSlowGenerator r B β p₀ θ (zh u) (D (d u)) ∧
        Shd u=bergerSlowGenerator r B β p₀ θ (zhd u) (D (d u))) →
      (∀ t ∈ Icc 0 T,|z (T⁻¹*t)| ≤ Z ∧ |zd (T⁻¹*t)| ≤ Z ∧
        |zh (T⁻¹*t)| ≤ Z ∧ |zhd (T⁻¹*t)| ≤ Z) →
      (∀ t ∈ Icc 0 T,1+T⁻¹*z (T⁻¹*t) ∈ Icc (1/2:ℝ) (3/2)) →
      ((|B|+|θ|)/γ)*δ+T⁻¹*(∑ j : κ,|β/(p₀+2*θ)| *Z*‖r • (B • (1:E →L[ℝ] E))+D j‖) ≤ θ/2 →
      (∀ t ∈ Icc a (a+T),b t=p (t-a)) →
      (∀ t ∈ Icc a (a+T),A x t=
        α (t-a) • PulseTaylor.angular r (B • (1:E →L[ℝ] E)) (D (d (T⁻¹*(t-a)))) (1+T⁻¹*z (T⁻¹*(t-a)))) →
      (∀ t ∈ Icc a (a+T),A' x t h=
        (T⁻¹*zh (T⁻¹*(t-a))) • (α (t-a) •
          PulseTaylor.angularD r (B • (1:E →L[ℝ] E)) (D (d (T⁻¹*(t-a)))) (1+T⁻¹*z (T⁻¹*(t-a))))) →
      ‖orthogonalMatrix basis (slope (A x) b l a)-θ • (1:Matrix ι ι ℝ)‖ ≤ ε →
      orthogonalMatrix basis (slopeJet A b B' l x a h)=0 →
      let Q := fun t => orthogonalMatrix basis
        (scalarBaseline (fun s => α s*B) p θ (t-a) • (1:E →L[ℝ] E)+T⁻¹ • S (T⁻¹*(t-a)))
      let Qh := fun t => orthogonalMatrix basis
        (T⁻¹ • Sh (T⁻¹*(t-a)))
      (∀ t ∈ Icc a (a+T),‖orthogonalMatrix basis (slope (A x) b l t)-Q t‖ ≤
        (C+C/γ)*(δ+T⁻¹+ε)) ∧
      (∫ t in a..a+T,‖orthogonalMatrix basis (slope (A x) b l t)-Q t‖) ≤
        2*C*(δ+T⁻¹+ε)/γ ∧
      (∀ t ∈ Icc a (a+T),‖orthogonalMatrix basis (slopeJet A b B' l x t h)-Qh t‖ ≤
        (C+2*C*(C+C/γ))*(δ+T⁻¹+ε)/(γ*T)) ∧
      (∫ t in a..a+T,‖orthogonalMatrix basis (slopeJet A b B' l x t h)-Qh t‖) ≤
        C*(δ+T⁻¹+ε)/γ+4*C^2*(δ+T⁻¹+ε)/γ^2 := by
  choose Rs hRs hres using fun j : κ =>
    actual_berger_comparison_residuals r B β p₀ θ γ (D j) hM hZ hθ hγ hc hroot
  let R := ∑ j : κ,Rs j
  let Gs := fun j : κ => |β/(p₀+2*θ)| *Z*‖r • (B • (1:E →L[ℝ] E))+D j‖
  let G := ∑ j : κ,Gs j
  have hR : 0 ≤ R := Finset.sum_nonneg fun j _ => hRs j
  have hRj (j : κ) : Rs j ≤ R := Finset.single_le_sum (fun i _ => hRs i) (Finset.mem_univ j)
  have hGs (j : κ) : 0 ≤ Gs j := by dsimp [Gs] <;> positivity
  have hGj (j : κ) : Gs j ≤ G := Finset.single_le_sum (fun i _ => hGs i) (Finset.mem_univ j)
  let L := orthogonalMatrix basis
  let C := 1+‖L‖*(R+G)
  have hG : 0 ≤ G := Finset.sum_nonneg fun j _ => hGs j
  have hC₁ : 1 ≤ C := by dsimp [C];exact le_add_of_nonneg_right (mul_nonneg (norm_nonneg L) (add_nonneg hR hG))
  have hC : 0 ≤ C := zero_le_one.trans hC₁
  have hCR : ‖L‖*R ≤ C := by dsimp [C] <;> nlinarith [norm_nonneg L,mul_nonneg (norm_nonneg L) hG]
  have hCG : ‖L‖*G ≤ C := by dsimp [C] <;> nlinarith [norm_nonneg L,mul_nonneg (norm_nonneg L) hR]
  refine ⟨C,hC₁,?_⟩
  intro A b B' A' x h α p z zd zh zhd d S Sd Sh Shd Mp MB MA Mb l B₀ a T δ ε
    hA hb hB' hA' hBeval hMB hMA hMb hnB hnB' hnA hnb hAp hl hAc hbc
    hα hp hMp hαn hpn hαp ha hT hδ hε hscale hpt hpl hSd hShd hcSd hcShd hS₀ hSh₀ hshape
    hzn hq hsmall hbmodel hAmodel hA'model hinit hjet
  let τ := T⁻¹
  have hT₀ : 0 < T := lt_of_lt_of_le zero_lt_one hT
  have hτ : 0 ≤ τ := inv_nonneg.mpr hT₀.le
  let v := scalarBaseline (fun s => α s*B) p θ
  let q := fun t => v t • (1:E →L[ℝ] E)+τ • S (τ*t)
  let qd := fun t => (α t*B-p t*v t-(v t)^2) • (1:E →L[ℝ] E)+(τ^2) • Sd (τ*t)
  let qh := fun t => τ • Sh (τ*t)
  let qhd := fun t => (τ^2) • Shd (τ*t)
  let Q := fun t => L (q (t-a))
  let Qd := fun t => L (qd (t-a))
  let Qh := fun t => L (qh (t-a))
  let Qhd := fun t => L (qhd (t-a))
  have hshift (t : ℝ) (ht : t ∈ Icc a (a+T)) : t-a ∈ Icc 0 T := by
    constructor <;> linarith [ht.1,ht.2]
  have hαBn (s : ℝ) : |α s*B| ≤ M*|B| := by rw [abs_mul];gcongr;exact hαn s
  have hdv (t : ℝ) (ht : 0 ≤ t) : HasDerivAt v (α t*B-p t*v t-(v t)^2) t :=
    actual_scalar_baseline_deriv (hα.mul continuous_const) hp
      (by positivity) hMp hαBn hpn hαp hθ ht
  have hτd (t : ℝ) : HasDerivAt (fun s : ℝ => τ*s) τ t := by
    simpa only [mul_one,id_eq] using (hasDerivAt_id t).const_mul τ
  have hdq (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt q (qd t) t := by
    have hh := ((hdv t ht.1).smul_const (1:E →L[ℝ] E)).add
      (((hSd (τ*t)).scomp t (hτd t)).const_smul τ)
    apply hh.congr_deriv
    dsimp [qd]
    simp only [smul_smul,pow_two]
  have hdqh (t : ℝ) : HasDerivAt qh (qhd t) t := by
    have hh := ((hShd (τ*t)).scomp t (hτd t)).const_smul τ
    apply hh.congr_deriv
    dsimp [qh,qhd]
    simp only [smul_smul,pow_two]
  have hdQ (t : ℝ) (ht : t ∈ Icc a (a+T)) : HasDerivAt Q (Qd t) t := by
    simpa only [Q,Qd,L,Function.comp_def,id_eq,one_smul] using orthogonalMatrix_hasDerivAt basis
      ((hdq (t-a) (hshift t ht)).scomp t ((hasDerivAt_id t).sub_const a))
  have hdQh (t : ℝ) (_ht : t ∈ Icc a (a+T)) : HasDerivAt Qh (Qhd t) t := by
    simpa only [Qh,Qhd,L,Function.comp_def,id_eq,one_smul] using orthogonalMatrix_hasDerivAt basis
      ((hdqh (t-a)).scomp t ((hasDerivAt_id t).sub_const a))
  have hvc : ContinuousOn v (Icc 0 T) := fun t ht => by
    have hn (s : ℝ) : |α s*B| ≤ M*|B| := by rw [abs_mul];gcongr;exact hαn s
    exact (actual_scalar_baseline_deriv (hα.mul continuous_const) hp
      (by positivity) hMp hn hpn hαp hθ ht.1).continuousAt.continuousWithinAt
  have hqdc : ContinuousOn qd (Icc 0 T) := by
    exact (((hα.continuousOn.mul_const B).sub (hp.continuousOn.mul hvc)).sub
      (hvc.pow 2)).smul continuousOn_const |>.add
        ((hcSd.comp (continuous_const.mul continuous_id)).continuousOn.const_smul (τ^2))
  have hqhdc : Continuous qhd :=
    (hcShd.comp (continuous_const.mul continuous_id)).const_smul (τ^2)
  have hQdc : ContinuousOn Qd (Icc a (a+T)) :=
    L.continuous.comp_continuousOn (hqdc.comp (continuous_id.sub continuous_const).continuousOn hshift)
  have hQhdc : ContinuousOn Qhd (Icc a (a+T)) :=
    (L.continuous.comp (hqhdc.comp (continuous_id.sub continuous_const))).continuousOn
  have hgen (j : κ) (u : ℝ) (hu : |u| ≤ Z) :
      ‖bergerSlowGenerator r B β p₀ θ u (D j)‖ ≤ G := by
    apply le_trans _ (hGj j)
    dsimp [bergerSlowGenerator,Gs]
    rw [norm_smul,Real.norm_eq_abs,abs_mul]
    gcongr
  have hSn (t : ℝ) (ht : t ∈ Icc 0 T) : ‖S (τ*t)‖ ≤ G := by
    rw [(hshape (τ*t)).1];exact hgen _ _ (hzn t ht).1
  have hShn (t : ℝ) (ht : t ∈ Icc 0 T) : ‖Sh (τ*t)‖ ≤ G := by
    rw [(hshape (τ*t)).2.2.1];exact hgen _ _ (hzn t ht).2.2.1
  have hQpos (t : ℝ) (ht : t ∈ Icc a (a+T)) (w : ι → ℝ) :
      0 ≤ ∑ i,∑ j,w i*Q t i j*w j := by
    have hh (y : E) : (θ/2)*‖y‖^2 ≤ inner ℝ y (q (t-a) y) := by
      have hv := neg_le_of_abs_le
        (berger_scalar_baseline_close hα hp hM hMp hθ hγ hδ hαn hpn hαp hroot hscale hpt hpl
          (t-a) (hshift t ht))
      have hco := scalar_plus_small_coercive (v := v (t-a)) hτ (hSn (t-a) (hshift t ht)) y
      have hnum : θ/2 ≤ v (t-a)-τ*G := by dsimp only [G,Gs,τ] at * <;> linarith
      exact (mul_le_mul_of_nonneg_right hnum (sq_nonneg ‖y‖)).trans hco
    have hm := orthogonalMatrix_coercive basis (q (t-a)) hh w
    exact (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => sq_nonneg (w i))).trans hm
  have hη : 0 ≤ δ+τ+ε := by positivity
  have hbound : δ*τ+τ^2 ≤ (δ+τ+ε)/T := by
    rw [div_eq_mul_inv]
    change δ*τ+τ^2 ≤ (δ+τ+ε)*τ
    nlinarith [mul_nonneg hε hτ]
  have hρt (t : ℝ) (ht : t ∈ Icc a (a+T)) :=
    hres (d (τ*(t-a))) α p Mp δ T τ hα hp hMp hδ hτ hαn hpn hαp hscale hpt hpl
      (t-a) (hshift t ht) (z (τ*(t-a))) (zd (τ*(t-a))) (zh (τ*(t-a))) (zhd (τ*(t-a)))
      (hzn (t-a) (hshift t ht)).1 (hzn (t-a) (hshift t ht)).2.1
      (hzn (t-a) (hshift t ht)).2.2.1 (hzn (t-a) (hshift t ht)).2.2.2
      (hq (t-a) (hshift t ht))
  have hρ (t : ℝ) (ht : t ∈ Icc a (a+T)) :
      ‖L (A x t)-b t • Q t-Q t*Q t-Qd t‖ ≤ C*(δ+τ+ε)/T := by
    have hh := (L.le_opNorm
      (A x t-b t • q (t-a)-q (t-a)*q (t-a)-qd (t-a)))
    have he : ‖A x t-b t • q (t-a)-q (t-a)*q (t-a)-qd (t-a)‖ ≤ R*(δ*τ+τ^2) := by
      rw [hAmodel t ht,hbmodel t ht]
      dsimp only [q,qd]
      rw [(hshape (τ*(t-a))).1,(hshape (τ*(t-a))).2.1]
      exact (hρt t ht).1.trans (mul_le_mul_of_nonneg_right (hRj _) (by positivity))
    have hh' := hh.trans (mul_le_mul_of_nonneg_left he (norm_nonneg L))
    change ‖orthogonalMatrix basis _‖ ≤ ‖L‖*(R*(δ*τ+τ^2)) at hh'
    simp only [map_sub,map_smul,orthogonalMatrix_mul] at hh'
    calc
      _ ≤ ‖L‖*(R*(δ*τ+τ^2)) := hh'
      _ = (‖L‖*R)*(δ*τ+τ^2) := by ring
      _ ≤ C*((δ+τ+ε)/T) := mul_le_mul hCR hbound (by positivity) hC
      _ = _ := by ring
  have hρh (t : ℝ) (ht : t ∈ Icc a (a+T)) :
      ‖L (A' x t h)-b t • Qh t-Qh t*Q t-Q t*Qh t-Qhd t‖ ≤ C*(δ+τ+ε)/T := by
    have hh := L.le_opNorm
      (A' x t h-b t • qh (t-a)-qh (t-a)*q (t-a)-q (t-a)*qh (t-a)-qhd (t-a))
    have he : ‖A' x t h-b t • qh (t-a)-qh (t-a)*q (t-a)-q (t-a)*qh (t-a)-qhd (t-a)‖ ≤ R*(δ*τ+τ^2) := by
      rw [hA'model t ht,hbmodel t ht]
      dsimp only [q,qh,qhd]
      rw [(hshape (τ*(t-a))).1,(hshape (τ*(t-a))).2.2.1,(hshape (τ*(t-a))).2.2.2]
      exact (hρt t ht).2.trans (mul_le_mul_of_nonneg_right (hRj _) (by positivity))
    have hh' := hh.trans (mul_le_mul_of_nonneg_left he (norm_nonneg L))
    change ‖orthogonalMatrix basis _‖ ≤ ‖L‖*(R*(δ*τ+τ^2)) at hh'
    simp only [map_sub,map_smul,orthogonalMatrix_mul] at hh'
    calc
      _ ≤ ‖L‖*(R*(δ*τ+τ^2)) := hh'
      _ = (‖L‖*R)*(δ*τ+τ^2) := by ring
      _ ≤ C*((δ+τ+ε)/T) := mul_le_mul hCR hbound (by positivity) hC
      _ = _ := by ring
  have hQhn (t : ℝ) (ht : t ∈ Icc a (a+T)) : ‖Qh t‖ ≤ C/T := by
    calc
      _ ≤ ‖L‖*‖qh (t-a)‖ := L.le_opNorm _
      _ = ‖L‖*(τ*‖Sh (τ*(t-a))‖) := by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hτ]
      _ ≤ ‖L‖*(τ*G) := by gcongr;exact hShn (t-a) (hshift t ht)
      _ = (‖L‖*G)/T := by dsimp [τ] <;> ring
      _ ≤ C/T := div_le_div_of_nonneg_right hCG hT₀.le
  have hQi : Q a=θ • (1:Matrix ι ι ℝ) := by
    dsimp only [Q,q,L,v]
    simp only [sub_self,scalarBaseline_init,mul_zero,hS₀,smul_zero,add_zero,map_smul,orthogonalMatrix_one]
  have hQhi : Qh a=0 := by
    dsimp only [Qh,qh,L]
    simp only [sub_self,mul_zero,hSh₀,smul_zero,map_zero]
  have hini : ‖L (slope (A x) b l a)-Q a‖ ≤ C*(δ+τ+ε) := by
    rw [hQi]
    apply hinit.trans
    have he : ε ≤ δ+τ+ε := by linarith
    exact he.trans (le_mul_of_one_le_left hη hC₁)
  exact actual_slow_pulse_estimates_on basis A b B' A' x h hA hb hB' hA' hBeval
    hMB hMA hMb hnB hnB' hnA hnb hAp hl hAc hbc Q Qd Qh Qhd
    hdQ hdQh hQdc hQhdc ha hT hγ hC hη
    (fun t ht => by rw [hbmodel t ht];exact hpl (t-a) (hshift t ht))
    hQpos hρ hρh hQhn hini (by rw [hjet,hQhi])

end HarmonicCounterexample.LinearODE

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_SmoothWord
attribute [-instance] _root_.OAI.HarmonicCounterexample.ComplexAngular.complexHomogeneous_finite _root_.OAI.HarmonicCounterexample.Control.monomialIndexFintype _root_.OAI.HarmonicCounterexample.Control.piLieRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set
open Set

namespace HarmonicCounterexample.FiniteControl.SmoothWord
open Set Filter
open scoped Topology BigOperators

lemma packet_intervals_disjoint {i j : ℕ} (hij : i ≠ j) :
    Disjoint (Icc (2*(i:ℝ)+1) (2*(i:ℝ)+2)) (Icc (2*(j:ℝ)+1) (2*(j:ℝ)+2)) := by
  rw [Set.disjoint_left]
  intro t hi hj
  rcases lt_or_gt_of_ne hij with h|h
  · have hh : (i:ℝ)+1 ≤ j := by exact_mod_cast h
    linarith [hi.2,hj.1]
  · have hh : (j:ℝ)+1 ≤ i := by exact_mod_cast h
    linarith [hj.2,hi.1]

/-- The selector is independent of every word amplitude and parameter. It may
jump only outside the active pulse support; no derivative of it is taken. -/
theorem exists_packet_selector (n : ℕ) [NeZero n] :
    ∃ d : ℝ → Fin n,∀ t i,i ≠ d t → bump i t=0 ∧ deriv (bump i) t=0 := by
  classical
  have hex (t : ℝ) : ∃ j : Fin n,∀ i : Fin n,i ≠ j → bump i t=0 ∧ deriv (bump i) t=0 := by
    by_cases ht : ∃ j : Fin n,t ∈ Icc (2*(j:ℝ)+1) (2*(j:ℝ)+2)
    · obtain ⟨j,hj⟩ := ht
      refine ⟨j,fun i hij => packet_zero_off_interval ?_⟩
      intro hi
      exact (Set.disjoint_left.1 (packet_intervals_disjoint (Fin.val_injective.ne hij))) hi hj
    · refine ⟨⟨0,NeZero.pos n⟩,fun i _ => packet_zero_off_interval ?_⟩
      exact fun hi => ht ⟨i,hi⟩
  choose d hd using hex
  exact ⟨d,hd⟩

variable {n : ℕ} {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

lemma packetCoefficient_deriv (a : Fin n → ℝ) (X : Fin n → A) (t : ℝ) :
    HasDerivAt (packetCoefficient a X) (packetCoefficientD a X t) t := by
  apply HasDerivAt.fun_sum
  intro j _
  exact (((bump_smooth j).differentiable (by simp) t).hasDerivAt.const_mul (a j)).smul_const (X j)

lemma packetCoefficient_selected (a : Fin n → ℝ) (X : Fin n → A)
    (d : ℝ → Fin n) (hd : ∀ t i,i ≠ d t → bump i t=0 ∧ deriv (bump i) t=0) (t : ℝ) :
    packetCoefficient a X t=packetScalar a t • X (d t) ∧
    packetCoefficientD a X t=packetScalarD a t • X (d t) := by
  classical
  have hb : ∀ i : Fin n,i ≠ d t → a i*bump i t=0 := fun i hi => by rw [(hd t i hi).1,mul_zero]
  have hbd : ∀ i : Fin n,i ≠ d t → a i*deriv (bump i) t=0 := fun i hi => by rw [(hd t i hi).2,mul_zero]
  constructor
  · unfold packetCoefficient packetScalar
    rw [Finset.sum_eq_single (d t),Finset.sum_eq_single (d t)]
    · intro i _ hi;exact hb i hi
    · simp
    · intro i _ hi;rw [hb i hi,zero_smul]
    · simp
  · unfold packetCoefficientD packetScalarD
    rw [Finset.sum_eq_single (d t),Finset.sum_eq_single (d t)]
    · intro i _ hi;exact hbd i hi
    · simp
    · intro i _ hi;rw [hbd i hi,zero_smul]
    · simp

lemma packetCoefficient_zero (a : Fin n → ℝ) (X : Fin n → A) :
    packetCoefficient a X 0=0 := by
  unfold packetCoefficient
  apply Finset.sum_eq_zero
  intro j _
  rw [bump_zero_before (by positivity : (0:ℝ) < 2*(j:ℝ)+1),mul_zero,zero_smul]

end HarmonicCounterexample.FiniteControl.SmoothWord

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set
open Set

namespace HarmonicCounterexample.FiniteControl.SmoothWord
open Set
open scoped BigOperators
variable {n : ℕ} {A H : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

lemma unitPacketCoefficient_deriv (a : Fin n → ℝ) (X : Fin n → A) (t : ℝ) :
    HasDerivAt (unitPacketCoefficient a X) (unitPacketCoefficientD a X t) t := by
  have ht : HasDerivAt (fun s : ℝ => duration n*s) (duration n) t := by
    simpa only [mul_one,id_eq] using (hasDerivAt_id t).const_mul (duration n)
  have hh := ((packetCoefficient_deriv a X (duration n*t)).scomp t ht).fun_const_smul (duration n)
  change HasDerivAt (fun s => duration n • packetCoefficient a X (duration n*s)) _ t
  simpa only [unitPacketCoefficientD,smul_smul,pow_two,Function.comp_def] using hh

lemma packetCoefficientD_smooth (a : Fin n → ℝ) (X : Fin n → A) :
    ContDiff ℝ ∞ (packetCoefficientD a X) := by
  apply ContDiff.sum
  intro j _
  exact (contDiff_const.mul ((contDiff_infty_iff_deriv.1 (bump_smooth j)).2)).smul contDiff_const

lemma unitPacketCoefficientD_smooth (a : Fin n → ℝ) (X : Fin n → A) :
    ContDiff ℝ ∞ (unitPacketCoefficientD a X) :=
  contDiff_const.smul ((packetCoefficientD_smooth a X).comp (contDiff_const.mul contDiff_id))

lemma unitPacketCoefficient_selected (a : Fin n → ℝ) (X : Fin n → A)
    (d : ℝ → Fin n) (hd : ∀ t i,i ≠ d t → bump i t=0 ∧ deriv (bump i) t=0) (t : ℝ) :
    unitPacketCoefficient a X t=unitPacketScalar a t • X (d (duration n*t)) ∧
    unitPacketCoefficientD a X t=unitPacketScalarD a t • X (d (duration n*t)) := by
  obtain ⟨h₁,h₂⟩ := packetCoefficient_selected a X d hd (duration n*t)
  constructor
  · exact congrArg (fun v : A => duration n • v) h₁ |>.trans (by simp only [smul_smul];rfl)
  · exact congrArg (fun v : A => (duration n)^2 • v) h₂ |>.trans (by simp only [smul_smul];rfl)

lemma unitPacketCoefficient_zero (a : Fin n → ℝ) (X : Fin n → A) :
    unitPacketCoefficient a X 0=0 := by
  simp only [unitPacketCoefficient,mul_zero,packetCoefficient_zero,smul_zero]

end HarmonicCounterexample.FiniteControl.SmoothWord

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_Transmission
attribute [-instance] _root_.OAI.HarmonicCounterexample.ComplexAngular.complexHomogeneous_finite _root_.OAI.HarmonicCounterexample.Control.piLieRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set
open Set
open scoped Matrix.Norms.Frobenius

namespace HarmonicCounterexample.LinearODE
variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
lemma bergerSlowGenerator_eq_smul (r B β p₀ θ z : ℝ) (D : R) :
    bergerSlowGenerator r B β p₀ θ z D=z • bergerSlowGenerator r B β p₀ θ 1 D := by
  simp only [bergerSlowGenerator,mul_one,smul_smul]
  rw [mul_comm z]
end HarmonicCounterexample.LinearODE

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set
open Set
open scoped Matrix.Norms.Frobenius

namespace HarmonicCounterexample.FiniteControl.SmoothWord
open HarmonicCounterexample.LinearODE
open Set Filter
open scoped Topology BigOperators
variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] {n : ℕ}

/-- Exact representation of the normalized smooth finite-word coefficient
and its time derivative by the selected Berger angular generator. -/
theorem unitBergerPacket_selected (a : Fin n → ℝ) (D : Fin n → R)
    (r B β p₀ θ : ℝ) (d : ℝ → Fin n)
    (hd : ∀ t i,i ≠ d t → bump i t=0 ∧ deriv (bump i) t=0) (t : ℝ) :
    unitPacketCoefficient a (fun j => bergerSlowGenerator r B β p₀ θ 1 (D j)) t=
      bergerSlowGenerator r B β p₀ θ (unitPacketScalar a t) (D (d (duration n*t))) ∧
    unitPacketCoefficientD a (fun j => bergerSlowGenerator r B β p₀ θ 1 (D j)) t=
      bergerSlowGenerator r B β p₀ θ (unitPacketScalarD a t) (D (d (duration n*t))) := by
  obtain ⟨h₁,h₂⟩ := unitPacketCoefficient_selected a
    (fun j => bergerSlowGenerator r B β p₀ θ 1 (D j)) d hd t
  exact ⟨h₁.trans (bergerSlowGenerator_eq_smul r B β p₀ θ _ _).symm,
    h₂.trans (bergerSlowGenerator_eq_smul r B β p₀ θ _ _).symm⟩

end HarmonicCounterexample.FiniteControl.SmoothWord

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set
open Set
open scoped Matrix.Norms.Frobenius
open MeasureTheory Set
open scoped Matrix.Norms.Frobenius

namespace HarmonicCounterexample.LinearODE
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

omit [CompleteSpace E] in
/-- Peano--Baker construction is causal on the positive half line, before any
existence/summability assumption is imposed. -/
lemma term_history_eq {A B : ℝ → E →L[ℝ] E} {T : ℝ}
    (h : Set.EqOn A B (Set.Icc 0 T)) (x : E) (n : ℕ) :
    Set.EqOn (term A x n) (term B x n) (Set.Icc 0 T) := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    intro t ht
    simp only [term]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le ht.1] at hs
    have hsT : s ∈ Set.Icc 0 T := ⟨hs.1,hs.2.trans ht.2⟩
    change A s (term A x n s)=B s (term B x n s)
    rw [h hsT,ih hsT]

omit [CompleteSpace E] in
lemma flow_history_eq {A B : ℝ → E →L[ℝ] E} {T : ℝ}
    (h : Set.EqOn A B (Set.Icc 0 T)) (x : E) :
    Set.EqOn (flow A x) (flow B x) (Set.Icc 0 T) := by
  intro t ht
  exact tsum_congr (fun n => term_history_eq h x n ht)

omit [CompleteSpace E] in
/-- A control parameter not used in the incoming history has identically zero
actual variational flow throughout that history. -/
lemma termD_history_zero {A : H → ℝ → E →L[ℝ] E}
    {A' : H → ℝ → H →L[ℝ] E →L[ℝ] E} {p : H} {T : ℝ}
    (h : ∀ t ∈ Set.Icc 0 T,A' p t=0) (x : E) (n : ℕ) :
    ∀ t ∈ Set.Icc 0 T,termD A A' x p n t=0 := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    intro t ht
    simp only [termD]
    have hz : (∫ s in (0:ℝ)..t,
        (A p s).comp (termD A A' x p n s)+(A' p s).flip (term (A p) x n s)) =
        ∫ _ in (0:ℝ)..t,(0:H →L[ℝ] E) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [Set.uIcc_of_le ht.1] at hs
      have hsT : s ∈ Set.Icc 0 T := ⟨hs.1,hs.2.trans ht.2⟩
      simp only [h s hsT,ih s hsT,ContinuousLinearMap.comp_zero,
        ContinuousLinearMap.flip_zero,zero_apply,add_zero]
    simpa only [intervalIntegral.integral_zero] using hz

omit [CompleteSpace E] in
lemma flowD_history_zero {A : H → ℝ → E →L[ℝ] E}
    {A' : H → ℝ → H →L[ℝ] E →L[ℝ] E} {p : H} {T : ℝ}
    (h : ∀ t ∈ Set.Icc 0 T,A' p t=0) (x : E) :
    ∀ t ∈ Set.Icc 0 T,flowD A A' x p t=0 := by
  intro t ht
  unfold flowD
  simp only [termD_history_zero h x _ t ht,tsum_zero]

end HarmonicCounterexample.LinearODE

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_InsertedWord
attribute [-instance] _root_.OAI.HarmonicCounterexample.ComplexAngular.complexHomogeneous_finite _root_.OAI.HarmonicCounterexample.Control.monomialIndexFintype _root_.OAI.HarmonicCounterexample.Control.piLieRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set
open Set
open scoped Matrix.Norms.Frobenius
open MeasureTheory Set
open scoped Matrix.Norms.Frobenius

namespace HarmonicCounterexample.FiniteControl.SmoothWord
open Set
open scoped BigOperators ContDiff
variable {E H ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [Fintype ι]

/-- The full parameter jet of the true nonlinear family, not a formal
linearized coefficient supplied as an assumption. -/
lemma nonlinearPacket_hasFDerivAt (r : ℝ) (b : E) (D : ι → E) (q : ι → H → ℝ)
    (q' : ι → H →L[ℝ] ℝ) (x : H) (hq : ∀ j,HasFDerivAt (q j) (q' j) x)
    (hne : ∀ j,q j x ≠ 0) :
    HasFDerivAt (fun y => nonlinearPacket r b D (fun j => q j y))
      (∑ j,(q' j).smulRight (PulseTaylor.angularD r b (D j) (q j x))) x := by
  have hj (j : ι) : HasFDerivAt (fun y => PulseTaylor.angular r b (D j) (q j y)-b)
      ((q' j).smulRight (PulseTaylor.angularD r b (D j) (q j x))) x := by
    have he := ((PulseTaylor.angular_hasDerivAt r b (D j) (hne j)).hasFDerivAt.comp x (hq j)).sub_const b
    convert he using 1 <;> first | (with_reducible_and_instances rfl) | (ext z <;> simp)
  simpa only [nonlinearPacket, Pi.add_apply, Finset.sum_apply] using
    (HasFDerivAt.sum (u := Finset.univ) fun j _ => hj j).const_add b

end HarmonicCounterexample.FiniteControl.SmoothWord

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set
open Set
open scoped Matrix.Norms.Frobenius
open MeasureTheory Set
open scoped Matrix.Norms.Frobenius

namespace HarmonicCounterexample.FiniteControl.SmoothWord
open Set
open scoped BigOperators ContDiff

/-- A fixed amplitude bound gives positive stretches for all sufficiently
long physical packets. The threshold is chosen before the amplitudes and
before any incoming ODE history. -/
theorem packetStretch_uniform_positive (n : ℕ) :
    ∃ C : ℝ,0 ≤ C ∧ ∀ (a : Fin n → ℝ) (U T : ℝ),0 ≤ U →
      (∀ j,|a j| ≤ U) → 0 < T → 2*C*U ≤ T → ∀ t j,
      packetStretch a T t j ∈ Icc (1/2:ℝ) (3/2) := by
  classical
  choose Cs hCs hb using fun j : Fin n => packet_functions_bounded j
  let S : ℝ := ∑ j : Fin n,Cs j
  let C : ℝ := duration n*S
  have hS : 0 ≤ S := Finset.sum_nonneg (fun j _ => hCs j)
  have hC : 0 ≤ C := mul_nonneg (duration_pos n).le hS
  refine ⟨C,hC,?_⟩
  intro a U T hU ha hT hlong t j
  have hjS : Cs j ≤ S := Finset.single_le_sum (fun k _ => hCs k) (Finset.mem_univ j)
  have hbS : |bump j (duration n*t)| ≤ S := (hb j _).1.trans hjS
  have hn : duration n*(|a j| * |bump j (duration n*t)|) ≤ C*U := by
    calc
      _ ≤ duration n*(U*S) := mul_le_mul_of_nonneg_left
        (mul_le_mul (ha j) hbS (abs_nonneg _) hU) (duration_pos n).le
      _ = C*U := by dsimp [C] <;> ring
  have hsmall : |T⁻¹*duration n*(a j*bump j (duration n*t))| ≤ (1/2:ℝ) := by
    calc
      _ = (duration n*(|a j| * |bump j (duration n*t)|))/T := by
        rw [abs_mul,abs_mul,abs_mul,abs_inv,abs_of_pos hT,abs_of_pos (duration_pos n)]
        ring
      _ ≤ (C*U)/T := div_le_div_of_nonneg_right hn hT.le
      _ ≤ 1/2 := (div_le_iff₀ hT).2 (by linarith)
  have hh := abs_le.1 hsmall
  dsimp [packetStretch]
  constructor <;> linarith

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] {n : ℕ}

lemma packetStretch_hasFDerivAt (a : Fin n → H → ℝ) (a' : Fin n → H →L[ℝ] ℝ)
    {x : H} (ha : ∀ j,HasFDerivAt (a j) (a' j) x) (T t : ℝ) (j : Fin n) :
    HasFDerivAt (fun y => packetStretch (fun k => a k y) T t j)
      ((T⁻¹*duration n*bump j (duration n*t)) • a' j) x := by
  have hh := ((ha j).mul_const (bump j (duration n*t))).const_mul (T⁻¹*duration n)
  convert hh.const_add 1 using 1 <;> first | (with_reducible_and_instances rfl) | (ext z <;> simp [packetStretch,mul_assoc,mul_comm,mul_left_comm])

/-- The endpoint family uses the genuine Frechet derivative of the smooth
nonlinear angular coefficient, including parameter variation in the packets. -/
lemma nonlinearBergerWord_hasFDerivAt (r : ℝ) (b : E) (D : Fin n → E)
    (a : Fin n → H → ℝ) (a' : Fin n → H →L[ℝ] ℝ) {x : H}
    (ha : ∀ j,HasFDerivAt (a j) (a' j) x) (T t : ℝ)
    (hne : ∀ j,packetStretch (fun k => a k x) T t j ≠ 0) :
    HasFDerivAt (fun y => nonlinearBergerWord r b D (fun j => a j y) T t)
      (∑ j : Fin n,((T⁻¹*duration n*bump j (duration n*t)) • a' j).smulRight
        (PulseTaylor.angularD r b (D j) (packetStretch (fun k => a k x) T t j))) x :=
  nonlinearPacket_hasFDerivAt r b D
    (fun j y => packetStretch (fun k => a k y) T t j)
    (fun j => (T⁻¹*duration n*bump j (duration n*t)) • a' j) x
    (packetStretch_hasFDerivAt a a' ha T t) hne

end HarmonicCounterexample.FiniteControl.SmoothWord

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set
open Set
open scoped Matrix.Norms.Frobenius
open MeasureTheory Set
open scoped Matrix.Norms.Frobenius

namespace HarmonicCounterexample.FiniteControl.SmoothWord
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

attribute [local instance] OAI.HarmonicCounterexample.FiniteControl.SmoothWord.instNormedAddCommGroupContinuousLinearMapRealId_solutions_1
attribute [local instance] OAI.HarmonicCounterexample.FiniteControl.SmoothWord.instNormedSpaceRealContinuousLinearMapId_solutions_1
/-- Each actual finite pulse is nonnegative for every vector. Positivity
is inherited from exact disjoint-support reduction to the source angular
formula, including the round gaps. -/
lemma nonlinearBergerWord_nonneg {n : ℕ} (r B : ℝ) (D : Fin n → E →L[ℝ] E)
    (a : Fin n → ℝ) (T t : ℝ) (d : Fin n)
    (hd : ∀ j,j ≠ d → bump j (duration n*t)=0)
    (hq : 0 ≤ packetStretch a T t d)
    (hD : ∀ j x,inner ℝ x (D j x) ≤ 0)
    (hBD : ∀ j x,-(B*‖x‖^2) ≤ inner ℝ x (D j x)) (x : E) :
    0 ≤ inner ℝ x (nonlinearBergerWord r (B • (1:E →L[ℝ] E)) D a T t x) := by
  rw [nonlinearBergerWord_selected r (B • (1:E →L[ℝ] E)) D a T t d hd]
  rw [packetStretch_selected a T t d hd] at hq
  exact berger_angular_nonneg r B _ (D d) hq (hD d) (hBD d) x

end HarmonicCounterexample.FiniteControl.SmoothWord

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set
open Set
open scoped Matrix.Norms.Frobenius
open MeasureTheory Set
open scoped Matrix.Norms.Frobenius

namespace HarmonicCounterexample.FiniteControl.SmoothWord
open Set
open scoped ContDiff
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] {n : ℕ}

lemma insertWord_before (history : ℝ → E) (α : ℝ → ℝ) (r : ℝ) (b : E)
    (D : Fin n → E) (amps : Fin n → ℝ) (a T t : ℝ) (hT : 0 < T) (ht : t ≤ a) :
    insertWord history α r b D amps a T t=history t := by
  have hu : (t-a)/T ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ht) hT.le
  have he := nonlinearBergerWord_round_before r b D amps T ((t-a)/T)
    (lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (duration_pos n).le hu) (by norm_num))
  simp only [insertWord,he,sub_self,smul_zero,add_zero]

lemma insertWord_after (history : ℝ → E) (α : ℝ → ℝ) (r : ℝ) (b : E)
    (D : Fin n → E) (amps : Fin n → ℝ) (a T t : ℝ) (hT : 0 < T) (ht : a+T ≤ t) :
    insertWord history α r b D amps a T t=history t := by
  have hu : 1 ≤ (t-a)/T := (le_div_iff₀ hT).2 (by linarith)
  have hu' : duration n ≤ duration n*((t-a)/T) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hu (duration_pos n).le
  have he := nonlinearBergerWord_round_after r b D amps T ((t-a)/T)
    (lt_of_lt_of_le (by simp [duration]) hu')
  simp only [insertWord,he,sub_self,smul_zero,add_zero]

lemma insertWord_on_round (history : ℝ → E) (α : ℝ → ℝ) (r : ℝ) (b : E)
    (D : Fin n → E) (amps : Fin n → ℝ) (a T t : ℝ)
    (hround : history t=α t • b) :
    insertWord history α r b D amps a T t=
      α t • nonlinearBergerWord r b D amps T ((t-a)/T) := by
  simp only [insertWord,hround,smul_sub]
  abel

lemma insertWord_smooth (history : ℝ → E) (α : ℝ → ℝ) (r : ℝ) (b : E)
    (D : Fin n → E) (amps : Fin n → ℝ) (a T : ℝ)
    (hh : ContDiff ℝ ∞ history) (hα : ContDiff ℝ ∞ α)
    (hq : ∀ j t,packetStretch amps T t j ≠ 0) :
    ContDiff ℝ ∞ (insertWord history α r b D amps a T) := by
  exact hh.add (hα.smul (((nonlinearBergerWord_smooth r b D amps T hq).comp
    ((contDiff_id.sub contDiff_const).div_const T)).sub contDiff_const))

end HarmonicCounterexample.FiniteControl.SmoothWord

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set
open Set
open scoped Matrix.Norms.Frobenius
open MeasureTheory Set
open scoped Matrix.Norms.Frobenius

namespace HarmonicCounterexample.FiniteControl.SmoothWord
open scoped BigOperators
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] {n : ℕ}

lemma nonlinearBergerWord_jet_selected (r : ℝ) (b : E) (D : Fin n → E)
    (a : Fin n → ℝ) (a' : Fin n → H →L[ℝ] ℝ) (T t : ℝ) (d : Fin n)
    (hd : ∀ j,j ≠ d → bump j (duration n*t)=0) (v : H) :
    (∑ j : Fin n,((T⁻¹*duration n*bump j (duration n*t)) • a' j).smulRight
      (PulseTaylor.angularD r b (D j) (packetStretch a T t j))) v=
    (T⁻¹*unitPacketScalar (fun j => a' j v) t) •
      PulseTaylor.angularD r b (D d) (1+T⁻¹*unitPacketScalar a t) := by
  have hs : (∑ j : Fin n,((T⁻¹*duration n*bump j (duration n*t)) • a' j).smulRight
      (PulseTaylor.angularD r b (D j) (packetStretch a T t j)))=
      ((T⁻¹*duration n*bump d (duration n*t)) • a' d).smulRight
        (PulseTaylor.angularD r b (D d) (packetStretch a T t d)) := by
    apply Finset.sum_eq_single d
    · intro j _ hj
      simp [hd j hj]
    · simp
  rw [hs]
  simp only [ContinuousLinearMap.smulRight_apply,smul_apply,smul_eq_mul]
  rw [packetStretch_selected a T t d hd]
  have hsum : (∑ j : Fin n,a' j v*bump j (duration n*t))=a' d v*bump d (duration n*t) := by
    apply Finset.sum_eq_single d
    · intro j _ hj
      rw [hd j hj,mul_zero]
    · simp
  simp only [unitPacketScalar,packetScalar,hsum]
  congr 1
  ring

end HarmonicCounterexample.FiniteControl.SmoothWord

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set
open Set
open scoped Matrix.Norms.Frobenius
open MeasureTheory Set
open scoped Matrix.Norms.Frobenius

namespace HarmonicCounterexample.FiniteControl.SmoothWord
open Set
open scoped InnerProductSpace ContDiff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

attribute [local instance] OAI.HarmonicCounterexample.FiniteControl.SmoothWord.instNormedAddCommGroupContinuousLinearMapRealId_solutions_2
attribute [local instance] OAI.HarmonicCounterexample.FiniteControl.SmoothWord.instNormedSpaceRealContinuousLinearMapId_solutions_2
lemma insertWord_nonneg {n : ℕ} (history : ℝ → E →L[ℝ] E) (α : ℝ → ℝ)
    (r B : ℝ) (D : Fin n → E →L[ℝ] E) (amps : Fin n → ℝ)
    (a T : ℝ) (hT : 0 < T)
    (hh : ∀ t x,0 ≤ inner ℝ x (history t x))
    (hα : ∀ t ∈ Icc a (a+T),0 ≤ α t)
    (hr : ∀ t ∈ Icc a (a+T),history t=α t • (B • (1:E →L[ℝ] E)))
    (hw : ∀ t x,0 ≤ inner ℝ x (nonlinearBergerWord r (B • (1:E →L[ℝ] E)) D amps T t x)) :
    ∀ t x,0 ≤ inner ℝ x (insertWord history α r (B • (1:E →L[ℝ] E)) D amps a T t x) := by
  intro t x
  by_cases h₀ : t ≤ a
  · rw [insertWord_before history α r (B • (1:E →L[ℝ] E)) D amps a T t hT h₀]
    exact hh t x
  by_cases h₁ : a+T ≤ t
  · rw [insertWord_after history α r (B • (1:E →L[ℝ] E)) D amps a T t hT h₁]
    exact hh t x
  have ht : t ∈ Icc a (a+T) := ⟨(lt_of_not_ge h₀).le,(lt_of_not_ge h₁).le⟩
  rw [insertWord_on_round history α r (B • (1:E →L[ℝ] E)) D amps a T t (hr t ht)]
  simp only [smul_apply,inner_smul_right]
  exact mul_nonneg (hα t ht) (hw _ x)

end HarmonicCounterexample.FiniteControl.SmoothWord

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set
open Set
open scoped Matrix.Norms.Frobenius
open MeasureTheory Set
open scoped Matrix.Norms.Frobenius

namespace HarmonicCounterexample.LinearODE
open Set
variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedAddCommGroupContinuousLinearMapRealId_solutions_15
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedSpaceRealContinuousLinearMapId_solutions_15
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedAddCommGroupProdContinuousLinearMapRealId_solutions_14
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedSpaceRealProdContinuousLinearMapId_solutions_14
local instance instNormedAddCommGroupContinuousLinearMapRealIdProd_solutions_14_r39c0fb_1 : NormedAddCommGroup (((E →L[ℝ] E)×(E →L[ℝ] E)) →L[ℝ] ((E →L[ℝ] E)×(E →L[ℝ] E))) := ContinuousLinearMap.toNormedAddCommGroup
local instance instNormedSpaceRealContinuousLinearMapIdProd_solutions_14_r39c0fb_1 : NormedSpace ℝ (((E →L[ℝ] E)×(E →L[ℝ] E)) →L[ℝ] ((E →L[ℝ] E)×(E →L[ℝ] E))) := ContinuousLinearMap.toNormedSpace
lemma operator_history_eq {A B : ℝ → E →L[ℝ] E} {T : ℝ}
    (h : EqOn A B (Icc 0 T)) (p : ℝ → ℝ) (l : ℝ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    operatorValue A p l t=operatorValue B p l t ∧
    operatorVelocity A p l t=operatorVelocity B p l t := by
  have hblock : EqOn (block (leftAction A) p) (block (leftAction B) p) (Icc 0 T) := by
    intro s hs
    simp only [block,leftAction,h hs]
  have hh := flow_history_eq hblock (ContinuousLinearMap.id ℝ E,l • ContinuousLinearMap.id ℝ E) ht
  exact ⟨congrArg Prod.fst hh,congrArg Prod.snd hh⟩

/-- The actual center-regular Riccati value is causal, even though it is
represented by one globally defined Peano--Baker sum. -/
lemma slope_history_eq {A B : ℝ → E →L[ℝ] E} {T : ℝ}
    (h : EqOn A B (Icc 0 T)) (p : ℝ → ℝ) (l : ℝ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    slope A p l t=slope B p l t := by
  obtain ⟨hv,hw⟩ := operator_history_eq h p l ht
  rw [slope,slope,hv,hw]

lemma slopeJet_history_zero {A : H → ℝ → E →L[ℝ] E}
    {K : H → ℝ → H →L[ℝ] OperatorPhase E →L[ℝ] OperatorPhase E}
    {x : H} {T : ℝ} (h : ∀ t ∈ Icc 0 T,K x t=0)
    (p : ℝ → ℝ) (l : ℝ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    slopeJet A p K l x t=0 := by
  have hp : phaseJet A p K l x t=0 := flowD_history_zero h (1,l • 1) t ht
  simp only [slopeJet,valueJet,velocityJet,hp,ContinuousLinearMap.comp_zero,sub_self]

/-- The new control never perturbs its incoming center-regular slope. -/
lemma insertWord_incoming_slope {n : ℕ} (history : ℝ → E →L[ℝ] E) (α : ℝ → ℝ)
    (r : ℝ) (b : E →L[ℝ] E) (D : Fin n → E →L[ℝ] E)
    (amps : Fin n → ℝ) (a T : ℝ) (hT : 0 < T) (ha : 0 ≤ a)
    (p : ℝ → ℝ) (l : ℝ) :
    slope (FiniteControl.SmoothWord.insertWord history α r b D amps a T) p l a=
      slope history p l a := by
  apply slope_history_eq (T := a) (t := a) (p := p) (l := l) _ ⟨ha,le_rfl⟩
  intro s hs
  exact FiniteControl.SmoothWord.insertWord_before history α r b D amps a T s hT hs.2

/-- The actual incoming parameter jet vanishes, not merely an arbitrarily
assigned initial derivative for a restarted surrogate equation. -/
lemma insertWord_incoming_slopeJet {n : ℕ} (history : ℝ → E →L[ℝ] E) (α : ℝ → ℝ)
    (r : ℝ) (b : E →L[ℝ] E) (D : Fin n → E →L[ℝ] E)
    (amps : H → Fin n → ℝ) (a T : ℝ) (hT : 0 < T) (ha : 0 ≤ a)
    (p : ℝ → ℝ) (l : ℝ) (x : H) :
    let A := fun y => FiniteControl.SmoothWord.insertWord history α r b D (amps y) a T
    let K := fun y t => fderiv ℝ (fun z => block (leftAction (A z)) p t) y
    slopeJet A p K l x a=0 := by
  dsimp only
  apply slopeJet_history_zero (T := a) (t := a) (p := p) (l := l) _ ⟨ha,le_rfl⟩
  intro t ht
  have he : (fun z => block (leftAction
      (FiniteControl.SmoothWord.insertWord history α r b D (amps z) a T)) p t)=
      (fun _ : H => block (leftAction history) p t) := by
    funext z
    simp only [block,leftAction,
      FiniteControl.SmoothWord.insertWord_before history α r b D (amps z) a T t hT ht.2]
  rw [he]
  exact (hasFDerivAt_const (block (leftAction history) p t) x).fderiv

end HarmonicCounterexample.LinearODE

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set
open Set
open scoped Matrix.Norms.Frobenius
open MeasureTheory Set
open scoped Matrix.Norms.Frobenius

namespace HarmonicCounterexample.FiniteControl.SmoothWord
open scoped BigOperators
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] {n : ℕ}

/-- The history insertion has the genuine full parameter derivative of the
nonlinear Berger coefficient; the preceding history is not differentiated. -/
lemma insertWord_hasFDerivAt (history : ℝ → E) (α : ℝ → ℝ)
    (r : ℝ) (b : E) (D : Fin n → E) (amps : Fin n → H → ℝ)
    (amps' : Fin n → H →L[ℝ] ℝ) {x : H}
    (ha : ∀ j,HasFDerivAt (amps j) (amps' j) x) (a T t : ℝ)
    (hne : ∀ j,packetStretch (fun k => amps k x) T ((t-a)/T) j ≠ 0) :
    HasFDerivAt (fun y => insertWord history α r b D (fun j => amps j y) a T t)
      (α t • ∑ j : Fin n,
        ((T⁻¹*duration n*bump j (duration n*((t-a)/T))) • amps' j).smulRight
          (PulseTaylor.angularD r b (D j)
            (packetStretch (fun k => amps k x) T ((t-a)/T) j))) x := by
  exact (((nonlinearBergerWord_hasFDerivAt r b D amps amps' ha T ((t-a)/T) hne).sub_const b).const_smul (α t)).const_add (history t)

lemma insertWord_fderiv_ray_selected (history : ℝ → E) (α : ℝ → ℝ)
    (r : ℝ) (b : E) (D : Fin n → E) (amps : Fin n → H → ℝ)
    (amps' : Fin n → H →L[ℝ] ℝ) {x : H}
    (ha : ∀ j,HasFDerivAt (amps j) (amps' j) x) (a T t : ℝ)
    (hne : ∀ j,packetStretch (fun k => amps k x) T ((t-a)/T) j ≠ 0)
    (d : Fin n) (hd : ∀ j,j ≠ d → bump j (duration n*((t-a)/T))=0) (v : H) :
    fderiv ℝ (fun y => insertWord history α r b D (fun j => amps j y) a T t) x v=
      (T⁻¹*unitPacketScalar (fun j => amps' j v) ((t-a)/T)) •
        (α t • PulseTaylor.angularD r b (D d)
          (1+T⁻¹*unitPacketScalar (fun j => amps j x) ((t-a)/T))) := by
  rw [(insertWord_hasFDerivAt history α r b D amps amps' ha a T t hne).fderiv]
  simp only [smul_apply]
  rw [nonlinearBergerWord_jet_selected r b D (fun j => amps j x) amps' T ((t-a)/T) d hd v]
  exact smul_comm _ _ _

end HarmonicCounterexample.FiniteControl.SmoothWord

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set
open Set
open scoped Matrix.Norms.Frobenius
open MeasureTheory Set
open scoped Matrix.Norms.Frobenius

namespace HarmonicCounterexample.LinearODE
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedAddCommGroupContinuousLinearMapRealId_solutions_16
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedSpaceRealContinuousLinearMapId_solutions_16
lemma block_parameter_jet_exists {A : H → ℝ → E →L[ℝ] E}
    {A' : H →L[ℝ] E →L[ℝ] E} {x : H} (b : ℝ → ℝ) (t : ℝ)
    (hA : HasFDerivAt (fun q => A q t) A' x) :
    ∃ K : H →L[ℝ] (E×E →L[ℝ] E×E),
      HasFDerivAt (fun q => block (A q) b t) K x ∧
      ∀ h w,K h w=(0,A' h w.1) := by
  have hi := hA.clm_comp (hasFDerivAt_const (ContinuousLinearMap.fst ℝ E E) x)
  have hh := hi.sub_const (b t • ContinuousLinearMap.snd ℝ E E)
  have hj := (hasFDerivAt_const (ContinuousLinearMap.inr ℝ E E) x).clm_comp hh
  have hk := hj.const_add ((ContinuousLinearMap.inl ℝ E E).comp (ContinuousLinearMap.snd ℝ E E))
  have he : (fun q => block (A q) b t) =
      (fun q => (ContinuousLinearMap.inl ℝ E E).comp (ContinuousLinearMap.snd ℝ E E) +
        (ContinuousLinearMap.inr ℝ E E).comp
          ((A q t).comp (ContinuousLinearMap.fst ℝ E E) - b t • ContinuousLinearMap.snd ℝ E E)) :=
    funext fun q => block_eq (A q) b t
  rw [← he] at hk
  refine ⟨_,hk,?_⟩
  intro h w
  simp [ContinuousLinearMap.compL_apply]

end HarmonicCounterexample.LinearODE

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set
open Set
open scoped Matrix.Norms.Frobenius
open MeasureTheory Set
open scoped Matrix.Norms.Frobenius

namespace HarmonicCounterexample.LinearODE
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedAddCommGroupContinuousLinearMapRealId_solutions_17
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedSpaceRealContinuousLinearMapId_solutions_17
local instance instNormedAddCommGroupProdContinuousLinearMapRealId_solutions_15_r39c0fb_1 : NormedAddCommGroup ((E →L[ℝ] E)×(E →L[ℝ] E)) := inferInstance
local instance instNormedSpaceRealProdContinuousLinearMapId_solutions_15_r39c0fb_1 : NormedSpace ℝ ((E →L[ℝ] E)×(E →L[ℝ] E)) := inferInstance
local instance instNormedAddCommGroupContinuousLinearMapRealIdProd_solutions_15_r39c0fb_1 : NormedAddCommGroup (((E →L[ℝ] E)×(E →L[ℝ] E)) →L[ℝ] ((E →L[ℝ] E)×(E →L[ℝ] E))) := ContinuousLinearMap.toNormedAddCommGroup
local instance instNormedSpaceRealContinuousLinearMapIdProd_solutions_15_r39c0fb_1 : NormedSpace ℝ (((E →L[ℝ] E)×(E →L[ℝ] E)) →L[ℝ] ((E →L[ℝ] E)×(E →L[ℝ] E))) := ContinuousLinearMap.toNormedSpace
/-- The precise phase derivative required by the actual endpoint estimates is
produced from differentiation of the angular coefficient. -/
lemma operator_block_parameter_jet_exists {A : H → ℝ → E →L[ℝ] E}
    {A' : H →L[ℝ] E →L[ℝ] E} {x : H} (b : ℝ → ℝ) (t : ℝ)
    (hA : HasFDerivAt (fun q => A q t) A' x) :
    ∃ K : H →L[ℝ] (((E →L[ℝ] E)×(E →L[ℝ] E)) →L[ℝ]
       ((E →L[ℝ] E)×(E →L[ℝ] E))),
      HasFDerivAt (fun q => block (leftAction (A q)) b t) K x ∧
      ∀ h w,K h w=(0,A' h*w.1) := by
  have hleft : HasFDerivAt (fun q => leftAction (A q) t)
      ((ContinuousLinearMap.mul ℝ (E →L[ℝ] E)).comp A') x :=
    (ContinuousLinearMap.mul ℝ (E →L[ℝ] E)).hasFDerivAt.comp x hA
  obtain ⟨K,hK,he⟩ := block_parameter_jet_exists b t hleft
  exact ⟨K,hK,he⟩

end HarmonicCounterexample.LinearODE

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set
open Set
open scoped Matrix.Norms.Frobenius
open MeasureTheory Set
open scoped Matrix.Norms.Frobenius

namespace HarmonicCounterexample.PulseTaylor
open scoped ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma angularD_comp_smooth (r : ℝ) (b D : E) {q : ℝ → ℝ}
    (hq : ContDiff ℝ ∞ q) (hne : ∀ t,q t ≠ 0) :
    ContDiff ℝ ∞ (fun t => angularD r b D (q t)) := by
  exact ((contDiff_const.mul (hq.rpow_const_of_ne hne)).smul contDiff_const).add
    (((contDiff_const.mul (hq.rpow_const_of_ne hne)).sub
      (contDiff_const.mul (hq.rpow_const_of_ne hne))).smul contDiff_const)

end HarmonicCounterexample.PulseTaylor

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open scoped Topology
open scoped Topology
open scoped Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Set
open Set
open scoped Matrix.Norms.Frobenius
open MeasureTheory Set
open scoped Matrix.Norms.Frobenius

namespace HarmonicCounterexample.FiniteControl.SmoothWord
open scoped BigOperators ContDiff
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] {n : ℕ}

/-- The actual full coefficient jet is smooth in time, including the round
collars where the discrete angular selector changes. -/
lemma nonlinearBergerWord_jet_smooth (r : ℝ) (b : E) (D : Fin n → E)
    (amps : Fin n → ℝ) (amps' : Fin n → H →L[ℝ] ℝ) (T : ℝ)
    (hne : ∀ j t,packetStretch amps T t j ≠ 0) :
    ContDiff ℝ ∞ (fun t => ∑ j : Fin n,
      ((T⁻¹*duration n*bump j (duration n*t)) • amps' j).smulRight
        (PulseTaylor.angularD r b (D j) (packetStretch amps T t j))) := by
  apply ContDiff.sum
  intro j _
  apply ContDiff.smulRight
  · exact (contDiff_const.mul ((bump_smooth j).comp (contDiff_const.mul contDiff_id))).smul contDiff_const
  · exact PulseTaylor.angularD_comp_smooth r b (D j) (packetStretch_smooth amps T j) (hne j)

lemma insertWord_actual_jet_smooth (history : ℝ → E) (α : ℝ → ℝ)
    (hα : ContDiff ℝ ∞ α) (r : ℝ) (b : E) (D : Fin n → E)
    (amps : Fin n → H → ℝ) (amps' : Fin n → H →L[ℝ] ℝ) {x : H}
    (ha : ∀ j,HasFDerivAt (amps j) (amps' j) x) (a T : ℝ)
    (hne : ∀ j t,packetStretch (fun k => amps k x) T t j ≠ 0) :
    ContDiff ℝ ∞ (fun t => fderiv ℝ
      (fun y => insertWord history α r b D (fun j => amps j y) a T t) x) := by
  have he : (fun t => fderiv ℝ
      (fun y => insertWord history α r b D (fun j => amps j y) a T t) x)=
      (fun t => α t • ∑ j : Fin n,
        ((T⁻¹*duration n*bump j (duration n*((t-a)/T))) • amps' j).smulRight
          (PulseTaylor.angularD r b (D j)
            (packetStretch (fun k => amps k x) T ((t-a)/T) j))) := by
    funext t
    exact (insertWord_hasFDerivAt history α r b D amps amps' ha a T t (fun j => hne j _)).fderiv
  rw [he]
  exact hα.smul ((nonlinearBergerWord_jet_smooth r b D (fun k => amps k x) amps' T hne).comp
    ((contDiff_id.sub contDiff_const).div_const T))

end HarmonicCounterexample.FiniteControl.SmoothWord

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_EndpointBounds
attribute [-instance] _root_.OAI.HarmonicCounterexample.ComplexAngular.complexHomogeneous_finite _root_.OAI.HarmonicCounterexample.Control.monomialIndexFintype _root_.OAI.HarmonicCounterexample.Control.piLieRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section


namespace HarmonicCounterexample.PulseTaylor
open Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Uniform value and derivative bounds on the fixed positive stretch interval.
These are bounds for the actual nonlinear Berger formula. -/
theorem angular_uniform_bounds (r : ℝ) (b D : E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ Icc (1/2:ℝ) (3/2),
      ‖angular r b D q-b‖ ≤ C*|q-1| ∧ ‖angularD r b D q‖ ≤ C := by
  obtain ⟨C,hC,hest⟩ := angular_remainder r b D
  refine ⟨C+‖r • b+D‖,add_nonneg hC (norm_nonneg _),?_⟩
  intro q hq
  have hq₁ : |q-1| ≤ 1 := (abs_le.2 ⟨by linarith [hq.1],by linarith [hq.2]⟩)
  have hq₂ : (q-1)^2 ≤ |q-1| := by
    nlinarith [sq_abs (q-1),mul_le_mul_of_nonneg_left hq₁ (abs_nonneg (q-1))]
  obtain ⟨hv,hd⟩ := hest q hq
  constructor
  · calc
      ‖angular r b D q-b‖ ≤ ‖angular r b D q-b-(q-1) • (r • b+D)‖+
          ‖(q-1) • (r • b+D)‖ := norm_le_norm_sub_add _ _
      _ ≤ C*(q-1)^2+|q-1| *‖r • b+D‖ := by
        simpa only [norm_smul,Real.norm_eq_abs] using add_le_add hv (le_refl ‖(q-1) • (r • b+D)‖)
      _ ≤ (C+‖r • b+D‖)*|q-1| := by nlinarith [mul_le_mul_of_nonneg_left hq₂ hC]
  · calc
      ‖angularD r b D q‖ ≤ ‖angularD r b D q-(r • b+D)‖+‖r • b+D‖ := norm_le_norm_sub_add _ _
      _ ≤ C*|q-1|+‖r • b+D‖ := add_le_add hd le_rfl
      _ ≤ C+‖r • b+D‖ := by nlinarith [mul_le_mul_of_nonneg_left hq₁ hC]

end HarmonicCounterexample.PulseTaylor

end

noncomputable section


namespace HarmonicCounterexample.FiniteControl.SmoothWord
open Set
open scoped BigOperators
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] {n : ℕ}

/-- The finite C1 amplitude family has one bound on its compact parameter set;
no incoming metric or regular-solution history occurs in this choice. -/
lemma compact_amplitude_jet_bound {K : Set H} (hK : IsCompact K)
    (amps : Fin n → H → ℝ) (amps' : Fin n → H → H →L[ℝ] ℝ)
    (hc : ∀ j,ContinuousOn (amps j) K) (hd : ∀ j,ContinuousOn (amps' j) K) :
    ∃ U : ℝ,0 ≤ U ∧ ∀ x ∈ K,∀ j,|amps j x| ≤ U ∧ ‖amps' j x‖ ≤ U := by
  classical
  choose C hC using fun j => hK.exists_bound_of_continuousOn (hc j)
  choose D hD using fun j => hK.exists_bound_of_continuousOn (hd j)
  let U := ∑ j : Fin n,max (max (C j) (D j)) 0
  have hU : 0 ≤ U := Finset.sum_nonneg (fun _ _ => le_max_right _ _)
  refine ⟨U,hU,?_⟩
  intro x hx j
  have hj : max (max (C j) (D j)) 0 ≤ U :=
    Finset.single_le_sum (f := fun j : Fin n => max (max (C j) (D j)) 0)
      (fun _ _ => le_max_right _ _) (Finset.mem_univ j)
  have hac : |amps j x| ≤ C j := by simpa only [Real.norm_eq_abs] using hC j x hx
  exact ⟨hac.trans
      ((le_max_left _ _).trans ((le_max_left _ _).trans hj)),
    (hD j x hx).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hj))⟩

/-- Quantitative compact-ball-ready C1 bounds for the nonlinear word on ALL
of the time axis. The constants precede amplitudes, parameter jets, and duration. -/
theorem nonlinearBergerWord_uniform_C1_bound (r : ℝ) (b : E) (D : Fin n → E) :
    ∃ C₀ C : ℝ,0 ≤ C₀ ∧ 0 ≤ C ∧
      ∀ (amps : Fin n → ℝ) (jets : Fin n → H →L[ℝ] ℝ) (U T : ℝ),
        0 ≤ U → (∀ j,|amps j| ≤ U) → (∀ j,‖jets j‖ ≤ U) →
        0 < T → 2*C₀*U ≤ T → ∀ t,
        ‖nonlinearBergerWord r b D amps T t-b‖ ≤ C*U/T ∧
        ‖∑ j : Fin n,((T⁻¹*duration n*bump j (duration n*t)) • jets j).smulRight
          (PulseTaylor.angularD r b (D j) (packetStretch amps T t j))‖ ≤ C*U/T := by
  classical
  obtain ⟨C₀,hC₀,hpos⟩ := packetStretch_uniform_positive n
  choose B hB hb using fun j : Fin n => packet_functions_bounded j
  choose K hK hk using fun j : Fin n => PulseTaylor.angular_uniform_bounds r b (D j)
  let C := ∑ j : Fin n,duration n*B j*K j
  have hC : 0 ≤ C := Finset.sum_nonneg (fun j _ =>
    mul_nonneg (mul_nonneg (duration_pos n).le (hB j)) (hK j))
  refine ⟨C₀,C,hC₀,hC,?_⟩
  intro amps jets U T hU ha hj hT hlong t
  have hq (j : Fin n) := hpos amps U T hU ha hT hlong t j
  have hsmall (j : Fin n) : |packetStretch amps T t j-1| ≤ duration n*B j*U/T := by
    calc
      _ = duration n*|bump j (duration n*t)| *|amps j|/T := by
        simp only [packetStretch,add_sub_cancel_left,abs_mul,abs_inv,
          abs_of_pos hT,abs_of_pos (duration_pos n)]
        ring
      _ ≤ duration n*B j*U/T := by
        apply div_le_div_of_nonneg_right _ hT.le
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hb j _).1 (duration_pos n).le)
          (ha j) (abs_nonneg _) (mul_nonneg (duration_pos n).le (hB j))
  have hend : (∑ j : Fin n,(duration n*B j*K j)*U/T)=C*U/T := by
    rw [← Finset.sum_div,← Finset.sum_mul]
  constructor
  · have he : nonlinearBergerWord r b D amps T t-b =
        ∑ j : Fin n,(PulseTaylor.angular r b (D j) (packetStretch amps T t j)-b) := by
      simp only [nonlinearBergerWord,nonlinearPacket,add_sub_cancel_left]
    rw [he]
    calc
      _ ≤ ∑ j : Fin n,‖PulseTaylor.angular r b (D j) (packetStretch amps T t j)-b‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin n,(duration n*B j*K j)*U/T := by
        apply Finset.sum_le_sum
        intro j _
        calc
          _ ≤ K j*|packetStretch amps T t j-1| := (hk j _ (hq j)).1
          _ ≤ K j*(duration n*B j*U/T) := mul_le_mul_of_nonneg_left (hsmall j) (hK j)
          _ = (duration n*B j*K j)*U/T := by ring
      _ = C*U/T := hend
  · calc
      _ ≤ ∑ j : Fin n,‖((T⁻¹*duration n*bump j (duration n*t)) • jets j).smulRight
          (PulseTaylor.angularD r b (D j) (packetStretch amps T t j))‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin n,(duration n*B j*K j)*U/T := by
        apply Finset.sum_le_sum
        intro j _
        rw [ContinuousLinearMap.norm_smulRight_apply,norm_smul,Real.norm_eq_abs,
          abs_mul,abs_mul,abs_inv,abs_of_pos hT,abs_of_pos (duration_pos n)]
        have hw : T⁻¹*duration n*|bump j (duration n*t)| *‖jets j‖ ≤
            T⁻¹*duration n*B j*U :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hb j _).1 (mul_nonneg (inv_nonneg.2 hT.le) (duration_pos n).le))
            (hj j) (norm_nonneg _) (mul_nonneg (mul_nonneg (inv_nonneg.2 hT.le) (duration_pos n).le) (hB j))
        calc
          _ ≤ (T⁻¹*duration n*B j*U)*K j :=
            mul_le_mul hw (hk j _ (hq j)).2 (norm_nonneg _) (mul_nonneg
              (mul_nonneg (mul_nonneg (inv_nonneg.2 hT.le) (duration_pos n).le) (hB j)) hU)
          _ = (duration n*B j*K j)*U/T := by ring
      _ = C*U/T := hend

end HarmonicCounterexample.FiniteControl.SmoothWord

end

noncomputable section


namespace HarmonicCounterexample.FiniteControl.SmoothWord
open Set
open scoped BigOperators
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] {n : ℕ}

/-- One parameter-ball bound for the actual inserted coefficient and its actual
Frechet derivative. Both constants are fixed before ALL histories and time shifts. -/
theorem insertWord_compact_C1_bound {K : Set H} (hK : IsCompact K)
    (r : ℝ) (b : E) (D : Fin n → E)
    (amps : Fin n → H → ℝ) (amps' : Fin n → H → H →L[ℝ] ℝ)
    (ha : ∀ x ∈ K,∀ j,HasFDerivAt (amps j) (amps' j x) x)
    (hc : ∀ j,ContinuousOn (amps j) K) (hd : ∀ j,ContinuousOn (amps' j) K) :
    ∃ T₀ C : ℝ,1 ≤ T₀ ∧ 0 ≤ C ∧ ∀ T ≥ T₀,∀ x ∈ K,
      (∀ j t,packetStretch (fun i => amps i x) T t j ∈ Icc (1/2:ℝ) (3/2)) ∧
      ∀ (history : ℝ → E) (α : ℝ → ℝ) (M a : ℝ),0 ≤ M →
        (∀ t,|α t| ≤ M) → ∀ t,
        ‖insertWord history α r b D (fun i => amps i x) a T t-history t‖ ≤ M*C/T ∧
        ‖fderiv ℝ (fun y => insertWord history α r b D (fun i => amps i y) a T t) x‖ ≤ M*C/T := by
  obtain ⟨U,hU,hbound⟩ := compact_amplitude_jet_bound hK amps amps' hc hd
  obtain ⟨C₀,C,hC₀,hC,hest⟩ := nonlinearBergerWord_uniform_C1_bound (H := H) r b D
  obtain ⟨P,hP,hpos⟩ := packetStretch_uniform_positive n
  let T₀ := max 1 (max (2*C₀*U) (2*P*U))
  refine ⟨T₀,C*U,le_max_left _ _,mul_nonneg hC hU,?_⟩
  intro T hT x hx
  have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hT)
  have hl₀ : 2*C₀*U ≤ T := (le_max_left _ _).trans ((le_max_right _ _).trans hT)
  have hl₁ : 2*P*U ≤ T := (le_max_right _ _).trans ((le_max_right _ _).trans hT)
  have has (j : Fin n) := (hbound x hx j).1
  have hjs (j : Fin n) := (hbound x hx j).2
  have hq (j : Fin n) (t : ℝ) := hpos (fun i => amps i x) U T hU has hTpos hl₁ t j
  refine ⟨hq,?_⟩
  intro history α M a hM hα t
  have he := hest (fun i => amps i x) (fun i => amps' i x) U T hU has hjs hTpos hl₀ ((t-a)/T)
  have hne (j : Fin n) : packetStretch (fun i => amps i x) T ((t-a)/T) j ≠ 0 := by
    have := (hq j ((t-a)/T)).1
    linarith
  constructor
  · change ‖history t+α t • (nonlinearBergerWord r b D (fun i => amps i x) T ((t-a)/T)-b)-history t‖ ≤ _
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
    calc
      _ ≤ M*(C*U/T) := mul_le_mul (hα t) he.1 (norm_nonneg _) hM
      _ = M*(C*U)/T := by ring
  · rw [(insertWord_hasFDerivAt history α r b D amps (fun i => amps' i x)
      (ha x hx) a T t hne).fderiv,norm_smul,Real.norm_eq_abs]
    calc
      _ ≤ M*(C*U/T) := mul_le_mul (hα t) he.2 (norm_nonneg _) hM
      _ = M*(C*U)/T := by ring

end HarmonicCounterexample.FiniteControl.SmoothWord

end

noncomputable section


namespace HarmonicCounterexample.LinearODE
open scoped ContDiff
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedAddCommGroupContinuousLinearMapRealId_solutions_18
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedSpaceRealContinuousLinearMapId_solutions_18
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedAddCommGroupProdContinuousLinearMapRealId_solutions_16
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedSpaceRealProdContinuousLinearMapId_solutions_16
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedAddCommGroupContinuousLinearMapRealIdProd_solutions_16
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedSpaceRealContinuousLinearMapIdProd_solutions_16
lemma block_actual_fderiv_coeff {A : H → ℝ → E →L[ℝ] E} {x : H}
    (b : ℝ → ℝ) (t : ℝ) (hA : DifferentiableAt ℝ (fun q => A q t) x) :
    HasFDerivAt (fun q => block (leftAction (A q)) b t)
      (phaseCoefficientInjection.comp (fderiv ℝ (fun q => A q t) x)) x := by
  obtain ⟨K,hK,he⟩ := operator_block_parameter_jet_exists b t hA.hasFDerivAt
  have hEq : K=phaseCoefficientInjection.comp (fderiv ℝ (fun q => A q t) x) := by
    apply ContinuousLinearMap.ext
    intro h
    apply ContinuousLinearMap.ext
    intro w
    exact he h w
  rwa [hEq] at hK

lemma block_actual_fderiv_smooth {A : H → ℝ → E →L[ℝ] E} {x : H}
    (b : ℝ → ℝ) (hA : ∀ t,DifferentiableAt ℝ (fun q => A q t) x)
    (hs : ContDiff ℝ ∞ (fun t => fderiv ℝ (fun q => A q t) x)) :
    ContDiff ℝ ∞ (fun t => fderiv ℝ (fun q => block (leftAction (A q)) b t) x) := by
  have he : (fun t => fderiv ℝ (fun q => block (leftAction (A q)) b t) x)=
      (fun t => phaseCoefficientInjection.comp (fderiv ℝ (fun q => A q t) x)) := by
    funext t
    exact (block_actual_fderiv_coeff b t (hA t)).fderiv
  rw [he]
  exact (contDiff_const.clm_comp hs)

lemma operator_phase_jet_norm_le (A' : H →L[ℝ] E →L[ℝ] E)
    (K : H →L[ℝ] OperatorPhase E →L[ℝ] OperatorPhase E)
    (hK : ∀ h w,K h w=(0,A' h*w.1)) : ‖K‖ ≤ ‖A'‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro h
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro w
  rw [hK h w,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]
  exact (norm_mul_le _ _).trans (mul_le_mul (A'.le_opNorm h) (norm_fst_le w)
    (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))

lemma block_actual_fderiv_norm {A : H → ℝ → E →L[ℝ] E} {x : H}
    (b : ℝ → ℝ) (t : ℝ) (hA : DifferentiableAt ℝ (fun q => A q t) x) :
    ‖fderiv ℝ (fun q => block (leftAction (A q)) b t) x‖ ≤
      ‖fderiv ℝ (fun q => A q t) x‖ := by
  rw [(block_actual_fderiv_coeff b t hA).fderiv]
  exact operator_phase_jet_norm_le _ _ (fun h w => rfl)

end HarmonicCounterexample.LinearODE

end

noncomputable section


namespace HarmonicCounterexample.LinearODE
open Set HarmonicCounterexample.FiniteControl.SmoothWord
open scoped ContDiff InnerProductSpace
variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] {n : ℕ} [NeZero n]

attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedAddCommGroupContinuousLinearMapRealId_solutions_19
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedSpaceRealContinuousLinearMapId_solutions_19
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedAddCommGroupProdContinuousLinearMapRealId_solutions_17
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedSpaceRealProdContinuousLinearMapId_solutions_17
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedAddCommGroupContinuousLinearMapRealIdProd_solutions_17
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedSpaceRealContinuousLinearMapIdProd_solutions_17
/-- All global coefficient/phase regularity and bounds for a new pulse over
a fixed compact parameter ball, produced by the actual Berger formula.
The duration threshold precedes the incoming history and its time origin. -/
theorem actual_insertWord_compact_producer {K : Set H} (hK : IsCompact K)
    (r B : ℝ) (D : Fin n → E →L[ℝ] E)
    (hD : ∀ j v,inner ℝ v (D j v) ≤ 0)
    (hBD : ∀ j v,-(B*‖v‖^2) ≤ inner ℝ v (D j v))
    (amps : Fin n → H → ℝ) (amps' : Fin n → H → H →L[ℝ] ℝ)
    (ha : ∀ x ∈ K,∀ j,HasFDerivAt (amps j) (amps' j x) x)
    (hc : ∀ j,ContinuousOn (amps j) K) (hd : ∀ j,ContinuousOn (amps' j) K) :
    ∃ T₀ C : ℝ,1 ≤ T₀ ∧ 0 ≤ C ∧ ∀ T ≥ T₀,
    ∀ (history : ℝ → E →L[ℝ] E) (α b : ℝ → ℝ) (M MH a : ℝ),
      ContDiff ℝ ∞ history → ContDiff ℝ ∞ α → 0 ≤ M → 0 ≤ MH →
      (∀ t,|α t| ≤ M) → (∀ t,‖history t‖ ≤ MH) →
      (∀ t v,0 ≤ inner ℝ v (history t v)) →
      (∀ t ∈ Icc a (a+T),0 ≤ α t) →
      (∀ t ∈ Icc a (a+T),history t=α t • (B • (1:E →L[ℝ] E))) →
      let A := fun x => insertWord history α r (B • (1:E →L[ℝ] E)) D (fun j => amps j x) a T
      let A' := fun x t => fderiv ℝ (fun y => A y t) x
      let P' := fun x t => fderiv ℝ (fun y => block (leftAction (A y)) b t) x
      ∀ x ∈ K,
      ContDiff ℝ ∞ (A x) ∧ ContDiff ℝ ∞ (A' x) ∧ ContDiff ℝ ∞ (P' x) ∧
      (∀ t,HasFDerivAt (fun y => A y t) (A' x t) x) ∧
      (∀ t,HasFDerivAt (fun y => block (leftAction (A y)) b t) (P' x t) x) ∧
      (∀ t u w,P' x t u w=(0,A' x t u*w.1)) ∧
      (∀ t v,0 ≤ inner ℝ v (A x t v)) ∧
      (∀ t,‖A x t‖ ≤ MH+M*C) ∧
      (∀ t,‖A' x t‖ ≤ M*C/T) ∧ (∀ t,‖P' x t‖ ≤ M*C/T) := by
  obtain ⟨T₀,C,hT₀,hC,hbound⟩ := insertWord_compact_C1_bound hK r (B • (1:E →L[ℝ] E)) D amps amps' ha hc hd
  obtain ⟨d,hsel⟩ := exists_packet_selector n
  refine ⟨T₀,C,hT₀,hC,?_⟩
  intro T hT history α b M MH a hhistory hα hM hMH hnα hnHistory hhistPos hαpos hround
  dsimp only
  intro x hx
  have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one (hT₀.trans hT)
  obtain ⟨hq,he⟩ := hbound T hT x hx
  have hne (j : Fin n) (t : ℝ) : packetStretch (fun i => amps i x) T t j ≠ 0 := by
    have := (hq j t).1
    linarith
  let A := fun x => insertWord history α r (B • (1:E →L[ℝ] E)) D (fun j => amps j x) a T
  let A' := fun x t => fderiv ℝ (fun y => A y t) x
  let P' := fun x t => fderiv ℝ (fun y => block (leftAction (A y)) b t) x
  have hdiff (t : ℝ) : DifferentiableAt ℝ (fun y => A y t) x :=
    (insertWord_hasFDerivAt history α r (B • (1:E →L[ℝ] E)) D amps (fun j => amps' j x)
      (ha x hx) a T t (fun j => hne j _)).differentiableAt
  have hjet : ContDiff ℝ ∞ (A' x) :=
    insertWord_actual_jet_smooth history α hα r (B • (1:E →L[ℝ] E)) D amps (fun j => amps' j x)
      (ha x hx) a T hne
  have hphase (t : ℝ) := block_actual_fderiv_coeff b t (hdiff t)
  have hPeq (t : ℝ) : P' x t=phaseCoefficientInjection.comp (A' x t) := hphase t |>.fderiv
  refine ⟨insertWord_smooth history α r (B • (1:E →L[ℝ] E)) D (fun j => amps j x) a T hhistory hα hne,
    hjet,block_actual_fderiv_smooth b hdiff hjet,fun t => (hdiff t).hasFDerivAt,?_,?_,?_,?_,?_,?_⟩
  · intro t
    exact (hphase t).differentiableAt.hasFDerivAt
  · intro t u w
    change P' x t u w = (0,A' x t u*w.1)
    rw [hPeq t]
    rfl
  · exact insertWord_nonneg history α r B D (fun j => amps j x) a T hTpos hhistPos hαpos hround
      (fun t v => nonlinearBergerWord_nonneg r B D (fun j => amps j x) T t (d (duration n*t))
        (fun j hj => (hsel _ j hj).1) (le_trans (by norm_num) (hq _ t).1) hD hBD v)
  · intro t
    calc
      ‖A x t‖ ≤ ‖A x t-history t‖+‖history t‖ := norm_le_norm_sub_add _ _
      _ ≤ M*C/T+MH := add_le_add (he history α M a hM hnα t).1 (hnHistory t)
      _ ≤ MH+M*C := by
        have hi : M*C/T ≤ M*C := (div_le_self (mul_nonneg hM hC) (hT₀.trans hT))
        linarith
  · intro t
    exact (he history α M a hM hnα t).2
  · intro t
    exact (block_actual_fderiv_norm b t (hdiff t)).trans (he history α M a hM hnα t).2

end HarmonicCounterexample.LinearODE

end

noncomputable section
open Filter
open scoped Topology

namespace HarmonicCounterexample.LinearODE
open Set Matrix
open scoped BigOperators InnerProductSpace Matrix.Norms.Frobenius
variable {E H ι : Type*} {n : ℕ} [NeZero n] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H]
  [Fintype ι] [DecidableEq ι]

open HarmonicCounterexample.FiniteControl.SmoothWord

attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedAddCommGroupContinuousLinearMapRealId_solutions_20
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedSpaceRealContinuousLinearMapId_solutions_20
local instance instNormedAddCommGroupProdContinuousLinearMapRealId_solutions_18_r39c0fb_1 : NormedAddCommGroup ((E →L[ℝ] E)×(E →L[ℝ] E)) := inferInstance
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedSpaceRealProdContinuousLinearMapId_solutions_18
local instance instNormedAddCommGroupContinuousLinearMapRealIdProd_solutions_18_r39c0fb_1 : NormedAddCommGroup (((E →L[ℝ] E)×(E →L[ℝ] E)) →L[ℝ] ((E →L[ℝ] E)×(E →L[ℝ] E))) := ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedSpaceRealContinuousLinearMapIdProd_solutions_18
local instance instNormedAddCommGroupContinuousLinearMapRealIdMatrix_solutions_3_r39c0fb_1 : NormedAddCommGroup ((E →L[ℝ] E) →L[ℝ] Matrix ι ι ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance instNormedSpaceRealContinuousLinearMapIdMatrix_solutions_3_r39c0fb_1 : NormedSpace ℝ ((E →L[ℝ] E) →L[ℝ] Matrix ι ι ℝ) := ContinuousLinearMap.toNormedSpace
/-- Model-specific value and variational-slope estimates for an EXPLICIT smooth
finite word, with all shape identities and bounds discharged. The selector and
constants are chosen before every history, amplitude vector and duration. -/
theorem selected_finite_berger_word_estimates (basis : OrthonormalBasis ι ℝ E)
    (r B β p₀ θ γ : ℝ) (D : Fin n → E →L[ℝ] E) {M U : ℝ}
    (hM : 0 ≤ M) (hU : 0 ≤ U) (hθ : 0 ≤ θ) (hγ : 0 < γ)
    (hc : p₀+2*θ ≠ 0) (hroot : β*B-p₀*θ-θ^2=0) :
    ∃ Z C : ℝ,∃ d : ℝ → Fin n,0 ≤ Z ∧ 1 ≤ C ∧
      (∀ u j,j ≠ d u → bump j (duration n*u)=0 ∧ deriv (bump j) (duration n*u)=0) ∧
      (∀ t,(∀ᶠ s in 𝓝 t,d s=d t) ∨
        (∀ᶠ s in 𝓝 t,∀ v : Fin n → ℝ,unitPacketScalar v s=0)) ∧ ∀ (A : H → ℝ → E →L[ℝ] E) (b : ℝ → ℝ)
      (B' : H → ℝ → H →L[ℝ] OperatorPhase E →L[ℝ] OperatorPhase E)
      (A' : H → ℝ → H →L[ℝ] E →L[ℝ] E) (x h : H)
      (α p : ℝ → ℝ) (amps rays : Fin n → ℝ) (Mp MB MA Mb l B₀ a T δ ε : ℝ),
      (∀ j,|amps j| ≤ U) → (∀ j,|rays j| ≤ U) →
      Continuous (A x) → Continuous b → Continuous (B' x) →
      Continuous (fun t => A' x t h) →
      (∀ t v w,B' x t v w=(0,A' x t v*w.1)) →
      0 ≤ MB → 0 ≤ MA → 0 ≤ Mb →
      (∀ t,‖block (leftAction (A x)) b t‖ ≤ MB) → (∀ t,‖B' x t‖ ≤ MB) →
      (∀ t,‖A x t‖ ≤ MA) → (∀ t,|b t| ≤ Mb) →
      (∀ t v,0 ≤ inner ℝ v (A x t v)) → 0 < l →
      (∀ t ≤ 0,∀ v,A x t v=(l*(l+B₀)) • v) → (∀ t ≤ 0,b t=B₀) →
      Continuous α → Continuous p → 0 ≤ Mp →
      (∀ t,|α t| ≤ M) → (∀ t,|p t| ≤ Mp) → (∀ t,0 ≤ t → 0 ≤ α t*B) →
      0 ≤ a → 1 ≤ T → 0 ≤ δ → 0 ≤ ε →
      (∀ t ∈ Icc 0 T,|α t-β| ≤ δ) → (∀ t ∈ Icc 0 T,|p t-p₀| ≤ δ) →
      (∀ t ∈ Icc 0 T,γ ≤ p t) →
      2*Z ≤ T →
      ((|B|+|θ|)/γ)*δ+T⁻¹*(∑ j : Fin n,|β/(p₀+2*θ)| *Z*‖r • (B • (1:E →L[ℝ] E))+D j‖) ≤ θ/2 →
      (∀ t ∈ Icc a (a+T),b t=p (t-a)) →
      (∀ t ∈ Icc a (a+T),A x t=
        α (t-a) • PulseTaylor.angular r (B • (1:E →L[ℝ] E)) (D (d (T⁻¹*(t-a)))) (1+T⁻¹*unitPacketScalar amps (T⁻¹*(t-a)))) →
      (∀ t ∈ Icc a (a+T),A' x t h=
        (T⁻¹*unitPacketScalar rays (T⁻¹*(t-a))) • (α (t-a) •
          PulseTaylor.angularD r (B • (1:E →L[ℝ] E)) (D (d (T⁻¹*(t-a)))) (1+T⁻¹*unitPacketScalar amps (T⁻¹*(t-a))))) →
      ‖orthogonalMatrix basis (slope (A x) b l a)-θ • (1:Matrix ι ι ℝ)‖ ≤ ε →
      orthogonalMatrix basis (slopeJet A b B' l x a h)=0 →
      let Q := fun t => orthogonalMatrix basis
        (scalarBaseline (fun s => α s*B) p θ (t-a) • (1:E →L[ℝ] E)+T⁻¹ • unitPacketCoefficient amps (fun j => bergerSlowGenerator r B β p₀ θ 1 (D j)) (T⁻¹*(t-a)))
      let Qh := fun t => orthogonalMatrix basis
        (T⁻¹ • unitPacketCoefficient rays (fun j => bergerSlowGenerator r B β p₀ θ 1 (D j)) (T⁻¹*(t-a)))
      (∀ t ∈ Icc a (a+T),‖orthogonalMatrix basis (slope (A x) b l t)-Q t‖ ≤
        (C+C/γ)*(δ+T⁻¹+ε)) ∧
      (∫ t in a..a+T,‖orthogonalMatrix basis (slope (A x) b l t)-Q t‖) ≤
        2*C*(δ+T⁻¹+ε)/γ ∧
      (∀ t ∈ Icc a (a+T),‖orthogonalMatrix basis (slopeJet A b B' l x t h)-Qh t‖ ≤
        (C+2*C*(C+C/γ))*(δ+T⁻¹+ε)/(γ*T)) ∧
      (∫ t in a..a+T,‖orthogonalMatrix basis (slopeJet A b B' l x t h)-Qh t‖) ≤
        C*(δ+T⁻¹+ε)/γ+4*C^2*(δ+T⁻¹+ε)/γ^2 := by
  obtain ⟨K,hK,hbound⟩ := unitPacketScalar_uniform_bound n
  let Z := K*U
  have hZ : 0 ≤ Z := mul_nonneg hK hU
  obtain ⟨d₀,hd₀,hgap⟩ := exists_round_gap_selector n
  let d : ℝ → Fin n := fun u => d₀ (duration n*u)
  let X : Fin n → E →L[ℝ] E := fun j => bergerSlowGenerator r B β p₀ θ 1 (D j)
  obtain ⟨C,hC,hest⟩ := actual_switched_berger_estimates (H := H) basis r B β p₀ θ γ D hM hZ hθ hγ hc hroot
  refine ⟨Z,C,d,hZ,hC,?_,?_,?_⟩
  · intro u j hj
    exact hd₀ (duration n*u) j hj
  · intro t
    have ht : Tendsto (fun s : ℝ => duration n*s) (𝓝 t) (𝓝 (duration n*t)) :=
      (continuous_const.mul continuous_id).continuousAt
    rcases hgap (duration n*t) with h|h
    · exact Or.inl (ht.eventually h)
    · right
      filter_upwards [ht.eventually h] with s hs
      intro v
      simp only [unitPacketScalar,packetScalar,hs,mul_zero,Finset.sum_const_zero]
  intro A b B' A' x h α p amps rays Mp MB MA Mb l B₀ a T δ ε hamper hray
    hA hb hB' hA' hblock hMB hMA hMb hbblock hbB' hbA hbb hpos hl hcore hcoreb
    hα hp hMp hbα hbp hαpos ha hT hδ hε hαclose hpclose hγp hZT hcoerc hpb hcoeff hjet hinit hjetinit
  have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one hT
  have hshape (u : ℝ) := unitBergerPacket_selected amps D r B β p₀ θ d₀ hd₀ u
  have hrayshape (u : ℝ) := unitBergerPacket_selected rays D r B β p₀ θ d₀ hd₀ u
  have hamps (u : ℝ) := hbound amps U hU hamper u
  have hrays (u : ℝ) := hbound rays U hU hray u
  have hq (t : ℝ) (_ht : t ∈ Icc 0 T) :
      1+T⁻¹*unitPacketScalar amps (T⁻¹*t) ∈ Icc (1/2:ℝ) (3/2) := by
    have hz := (hamps (T⁻¹*t)).1
    have hhalf : |T⁻¹*unitPacketScalar amps (T⁻¹*t)| ≤ (1/2:ℝ) := by
      rw [abs_mul,abs_of_pos (inv_pos.2 hTpos)]
      apply (mul_le_mul_of_nonneg_left hz (inv_nonneg.2 hTpos.le)).trans
      rw [inv_mul_eq_div]
      exact (div_le_iff₀ hTpos).2 (by linarith)
    exact ⟨by linarith [(abs_le.1 hhalf).1],by linarith [(abs_le.1 hhalf).2]⟩
  exact hest A b B' A' x h α p (unitPacketScalar amps) (unitPacketScalarD amps)
    (unitPacketScalar rays) (unitPacketScalarD rays) d
    (unitPacketCoefficient amps X) (unitPacketCoefficientD amps X)
    (unitPacketCoefficient rays X) (unitPacketCoefficientD rays X) Mp MB MA Mb l B₀ a T δ ε
    hA hb hB' hA' hblock hMB hMA hMb hbblock hbB' hbA hbb hpos hl hcore hcoreb
    hα hp hMp hbα hbp hαpos ha hT hδ hε hαclose hpclose hγp
    (unitPacketCoefficient_deriv amps X) (unitPacketCoefficient_deriv rays X)
    (unitPacketCoefficientD_smooth amps X).continuous (unitPacketCoefficientD_smooth rays X).continuous
    (unitPacketCoefficient_zero amps X) (unitPacketCoefficient_zero rays X)
    (fun u => ⟨(hshape u).1,(hshape u).2,(hrayshape u).1,(hrayshape u).2⟩)
    (fun t _ => ⟨(hamps _).1,(hamps _).2,(hrays _).1,(hrays _).2⟩)
    hq hcoerc hpb hcoeff hjet hinit hjetinit

end HarmonicCounterexample.LinearODE

end

noncomputable section


namespace HarmonicCounterexample.LinearODE
open Set HarmonicCounterexample.FiniteControl.SmoothWord
open scoped ContDiff InnerProductSpace BigOperators Matrix.Norms.Frobenius
variable {E H ι : Type*} {n : ℕ} [NeZero n]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [Fintype ι] [DecidableEq ι]

attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedAddCommGroupContinuousLinearMapRealId_solutions_21
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedSpaceRealContinuousLinearMapId_solutions_21
local instance instNormedAddCommGroupProdContinuousLinearMapRealId_solutions_19_r39c0fb_1 : NormedAddCommGroup ((E →L[ℝ] E)×(E →L[ℝ] E)) := inferInstance
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedSpaceRealProdContinuousLinearMapId_solutions_19
local instance instNormedAddCommGroupContinuousLinearMapRealIdProd_solutions_19_r39c0fb_1 : NormedAddCommGroup (((E →L[ℝ] E)×(E →L[ℝ] E)) →L[ℝ] ((E →L[ℝ] E)×(E →L[ℝ] E))) := ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedSpaceRealContinuousLinearMapIdProd_solutions_19
local instance instNormedAddCommGroupContinuousLinearMapRealIdMatrix_solutions_4_r39c0fb_1 : NormedAddCommGroup ((E →L[ℝ] E) →L[ℝ] Matrix ι ι ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance instNormedSpaceRealContinuousLinearMapIdMatrix_solutions_4_r39c0fb_1 : NormedSpace ℝ ((E →L[ℝ] E) →L[ℝ] Matrix ι ι ℝ) := ContinuousLinearMap.toNormedSpace
/-- The actual smooth insertion satisfies all four physical value/ray error
bounds, uniformly on a fixed compact parameter ball. Constants and duration
thresholds precede incoming histories. All incoming jets are proved zero by
causality, and all coefficient identities are obtained by differentiation. -/
theorem compact_inserted_physical_estimates_oai (basis : OrthonormalBasis ι ℝ E)
    {K : Set H} (hK : IsCompact K)
    (r B β p₀ θ γ M : ℝ) (D : Fin n → E →L[ℝ] E)
    (hD : ∀ j v,inner ℝ v (D j v) ≤ 0)
    (hBD : ∀ j v,-(B*‖v‖^2) ≤ inner ℝ v (D j v))
    (hM : 0 ≤ M) (hB : 0 ≤ B) (hθ : 0 ≤ θ) (hγ : 0 < γ)
    (hden : p₀+2*θ ≠ 0) (hroot : β*B-p₀*θ-θ^2=0)
    (amps : Fin n → H → ℝ) (amps' : Fin n → H → H →L[ℝ] ℝ)
    (ha : ∀ x ∈ K,∀ j,HasFDerivAt (amps j) (amps' j x) x)
    (hc : ∀ j,ContinuousOn (amps j) K) (hd : ∀ j,ContinuousOn (amps' j) K) :
    ∃ T₀ Z C : ℝ,1 ≤ T₀ ∧ 0 ≤ Z ∧ 1 ≤ C ∧ ∀ T ≥ T₀,
      ∀ (history : ℝ → E →L[ℝ] E) (α b : ℝ → ℝ) (MH Mb l B₀ a δ ε : ℝ),
      ContDiff ℝ ∞ history → ContDiff ℝ ∞ α → Continuous b → 0 ≤ MH → 0 ≤ Mb →
      (∀ t,|α t| ≤ M) → (∀ t,0 ≤ α t) → (∀ t,|b t| ≤ Mb) →
      (∀ t,‖history t‖ ≤ MH) → (∀ t v,0 ≤ inner ℝ v (history t v)) →
      (∀ t ∈ Icc a (a+T),history t=α t • (B • (1:E →L[ℝ] E))) →
      0 < l → (∀ t ≤ 0,∀ v,history t v=(l*(l+B₀)) • v) → (∀ t ≤ 0,b t=B₀) →
      0 ≤ a → 0 ≤ δ → 0 ≤ ε →
      (∀ t ∈ Icc a (a+T),|α t-β| ≤ δ) → (∀ t ∈ Icc a (a+T),|b t-p₀| ≤ δ) →
      (∀ t ∈ Icc a (a+T),γ ≤ b t) →
      ((|B|+|θ|)/γ)*δ+T⁻¹*(∑ j : Fin n,|β/(p₀+2*θ)| *Z*‖r • (B • (1:E →L[ℝ] E))+D j‖) ≤ θ/2 →
      ‖orthogonalMatrix basis (slope history b l a)-θ • (1:Matrix ι ι ℝ)‖ ≤ ε →
      let A := fun x => insertWord history α r (B • (1:E →L[ℝ] E)) D (fun j => amps j x) a T
      let P' := fun x t => fderiv ℝ (fun y => block (leftAction (A y)) b t) x
      let X := fun j => bergerSlowGenerator r B β p₀ θ 1 (D j)
      ∀ x ∈ K,∀ h : H,‖h‖ ≤ 1 →
      let Q := fun t => orthogonalMatrix basis
        (scalarBaseline (fun s => α (a+s)*B) (fun s => b (a+s)) θ (t-a) • (1:E →L[ℝ] E)+
          T⁻¹ • unitPacketCoefficient (fun j => amps j x) X (T⁻¹*(t-a)))
      let Qh := fun t => orthogonalMatrix basis
        (T⁻¹ • unitPacketCoefficient (fun j => amps' j x h) X (T⁻¹*(t-a)))
      (∀ t ∈ Icc a (a+T),‖orthogonalMatrix basis (slope (A x) b l t)-Q t‖ ≤
        (C+C/γ)*(δ+T⁻¹+ε)) ∧
      (∫ t in a..a+T,‖orthogonalMatrix basis (slope (A x) b l t)-Q t‖) ≤
        2*C*(δ+T⁻¹+ε)/γ ∧
      (∀ t ∈ Icc a (a+T),‖orthogonalMatrix basis (slopeJet A b P' l x t h)-Qh t‖ ≤
        (C+2*C*(C+C/γ))*(δ+T⁻¹+ε)/(γ*T)) ∧
      (∫ t in a..a+T,‖orthogonalMatrix basis (slopeJet A b P' l x t h)-Qh t‖) ≤
        C*(δ+T⁻¹+ε)/γ+4*C^2*(δ+T⁻¹+ε)/γ^2 := by
  obtain ⟨U,hU,hamp⟩ := compact_amplitude_jet_bound hK amps amps' hc hd
  obtain ⟨Z,C,d,hZ,hC,hsel,hgap,hest⟩ := selected_finite_berger_word_estimates (H := H)
    basis r B β p₀ θ γ D hM hU hθ hγ hden hroot
  obtain ⟨T₁,J,hT₁,hJ,hproduce⟩ := actual_insertWord_compact_producer hK r B D hD hBD amps amps' ha hc hd
  obtain ⟨P,hP,hpositive⟩ := packetStretch_uniform_positive n
  let T₀ := max T₁ (max (2*Z) (2*P*U))
  have hT₀ : 1 ≤ T₀ := hT₁.trans (le_max_left _ _)
  refine ⟨T₀,Z,C,hT₀,hZ,hC,?_⟩
  intro T hT history α b MH Mb l B₀ a δ ε hhistory hα hb hMH hMb hnα hαpos hnb
    hnHistory hhPos hround hl hcenter hbcenter ha₀ hδ hε hαclose hbclose hγb hsmall heps
  dsimp only
  intro x hx h hh
  have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one (hT₀.trans hT)
  have hTJ : T₁ ≤ T := (le_max_left _ _).trans hT
  have hTZ : 2*Z ≤ T := (le_max_left _ _).trans ((le_max_right _ _).trans hT)
  have hTP : 2*P*U ≤ T := (le_max_right _ _).trans ((le_max_right _ _).trans hT)
  have hq (j : Fin n) (t : ℝ) : packetStretch (fun i => amps i x) T t j ≠ 0 := by
    have hh := (hpositive (fun i => amps i x) U T hU (fun i => (hamp x hx i).1) hTpos hTP t j).1
    linarith
  let A := fun x => insertWord history α r (B • (1:E →L[ℝ] E)) D (fun j => amps j x) a T
  let A' := fun x t => fderiv ℝ (fun y => A y t) x
  let P' := fun x t => fderiv ℝ (fun y => block (leftAction (A y)) b t) x
  have hprod := hproduce T hTJ history α b M MH a hhistory hα hM hMH hnα hnHistory
    hhPos (fun t _ => hαpos t) hround x hx
  dsimp only at hprod
  obtain ⟨hs,hsA',hsP',hdA,hdP,hPeq,hpos,hnA,hnA',hnP'⟩ := hprod
  let MA := MH+M*J
  let MB := 1+MA+Mb+M*J
  have hMA : 0 ≤ MA := add_nonneg hMH (mul_nonneg hM hJ)
  have hMB : 0 ≤ MB := by dsimp [MB] <;> positivity
  have hnP (t : ℝ) : ‖P' x t‖ ≤ MB := by
    calc
      _ ≤ M*J/T := hnP' t
      _ ≤ M*J := div_le_self (mul_nonneg hM hJ) (hT₀.trans hT)
      _ ≤ MB := by dsimp [MB] <;> linarith
  have hnBlock (t : ℝ) : ‖block (leftAction (A x)) b t‖ ≤ MB := by
    apply (block_bound hMA hMb (fun t => (leftAction_norm_le (A x) t).trans (hnA t)) hnb t).trans
    dsimp [MB]
    linarith [mul_nonneg hM hJ]
  have hray (j : Fin n) : |amps' j x h| ≤ U := by
    calc
      _ ≤ ‖amps' j x‖*‖h‖ := (amps' j x).le_opNorm h
      _ ≤ U*1 := mul_le_mul (hamp x hx j).2 hh (norm_nonneg _) hU
      _ = U := mul_one _
  have htshift (t : ℝ) (ht : t ∈ Icc 0 T) : a+t ∈ Icc a (a+T) :=
    ⟨by linarith [ht.1],by linarith [ht.2]⟩
  apply hest A b P' A' x h (fun s => α (a+s)) (fun s => b (a+s))
    (fun j => amps j x) (fun j => amps' j x h) Mb MB MA Mb l B₀ a T δ ε
    (fun j => (hamp x hx j).1) hray hs.continuous hb hsP'.continuous
    ((hsA'.continuous).clm_apply continuous_const) hPeq hMB hMA hMb hnBlock hnP hnA hnb hpos hl
  · intro t ht v
    change insertWord history α r (B • (1:E →L[ℝ] E)) D (fun j => amps j x) a T t v=_
    rw [insertWord_before _ _ _ _ _ _ _ _ _ hTpos (ht.trans ha₀)]
    exact hcenter t ht v
  · exact hbcenter
  · exact hα.continuous.comp (continuous_const.add continuous_id)
  · exact hb.comp (continuous_const.add continuous_id)
  · exact hMb
  · intro t
    exact hnα _
  · intro t
    exact hnb _
  · intro t ht
    exact mul_nonneg (hαpos _) hB
  · exact ha₀
  · exact hT₀.trans hT
  · exact hδ
  · exact hε
  · intro t ht
    exact hαclose _ (htshift t ht)
  · intro t ht
    exact hbclose _ (htshift t ht)
  · intro t ht
    exact hγb _ (htshift t ht)
  · exact hTZ
  · exact hsmall
  · intro t ht
    congr 1; ring
  · intro t ht
    change insertWord history α r (B • (1:E →L[ℝ] E)) D (fun j => amps j x) a T t=_
    rw [insertWord_on_round _ _ _ _ _ _ _ _ _ (hround t ht)]
    have he := nonlinearBergerWord_selected r (B • (1:E →L[ℝ] E)) D (fun j => amps j x)
      T ((t-a)/T) (d ((t-a)/T)) (fun j hj => (hsel _ j hj).1)
    rw [he]
    congr 2 <;> ring_nf
  · intro t ht
    change fderiv ℝ (fun y => insertWord history α r (B • (1:E →L[ℝ] E)) D (fun j => amps j y) a T t) x h=_
    rw [insertWord_fderiv_ray_selected history α r (B • (1:E →L[ℝ] E)) D amps
      (fun j => amps' j x) (ha x hx) a T t (fun j => hq j _) (d ((t-a)/T))
      (fun j hj => (hsel _ j hj).1) h]
    congr 2 <;> ring_nf
  · simpa only [A,insertWord_incoming_slope history α r (B • (1:E →L[ℝ] E)) D
      (fun j => amps j x) a T hTpos ha₀ b l] using heps
  · have hz := insertWord_incoming_slopeJet history α r (B • (1:E →L[ℝ] E)) D
      (fun y j => amps j y) a T hTpos ha₀ b l x
    change orthogonalMatrix basis ((slopeJet A b P' l x a) h)=0
    change slopeJet A b P' l x a=0 at hz
    rw [hz]
    simp

end HarmonicCounterexample.LinearODE

end

end OAI
end

theorem solution.{u_1, u_2, u_3} : type_of% @OAI.HarmonicCounterexample.LinearODE.compact_inserted_physical_estimates_oai.{u_1, u_2, u_3} := @OAI.HarmonicCounterexample.LinearODE.compact_inserted_physical_estimates_oai.{u_1, u_2, u_3}
