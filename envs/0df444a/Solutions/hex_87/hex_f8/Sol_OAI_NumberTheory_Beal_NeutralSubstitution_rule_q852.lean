-- Prove2me | solution 1 for OAI.NumberTheory.Beal.NeutralSubstitution.rule_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:58:00.936789+00:00
-- url     : https://prove2.me/submissions/f3771a60-7e33-4e17-aa73-e5f06b7f475b

import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Module.Field
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Countable.Defs
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.LinearAlgebra.FreeModule.ModN
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.CountableInter
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.Frobenius
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.Invariant.Galois
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.WithTop
import Definitions.hex_c1.hex_29.Def_OAIQ852BL015
import Theorems.hex_de.hex_b6.Thm_OAI_NumberTheory_Beal_Band_lid_zero_q852
import Theorems.hex_56.hex_16.Thm_OAI_NumberTheory_Beal_NeutralSubstitution_cooled_q852
import Theorems.hex_0c.hex_5f.Thm_OAI_NumberTheory_Beal_NeutralSubstitution_ec76338_5845_1_443_q852
import Theorems.hex_85.hex_13.Thm_OAI_NumberTheory_Beal_NeutralSubstitution_prime_log_pos_q852
import Theorems.hex_84.hex_08.Thm_OAI_NumberTheory_Beal_NeutralSubstitution_tapped_conj_q852
import Theorems.hex_40.hex_77.Thm_OAI_NumberTheory_Beal_ProbeCalculus_World_sees_finset_sup_q852
import Theorems.hex_13.hex_3a.Thm_OAI_NumberTheory_Beal_ScaledModel_RealizesProfile_up_of_exact_q852
import Theorems.hex_ec.hex_bc.Thm_OAI_NumberTheory_Beal_WindowPrice_System_C_transfer_q852
import Theorems.hex_9f.hex_83.Thm_OAI_NumberTheory_Beal_WindowPrice_Tap_sees_read_q852

section
-- module Solutions.OAIQ852BL.Beal_Asymptotic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Prices modulo vanishing errors

The ordered real vector space `OAI.NumberTheory.Beal.Asymptotic u` treats inequalities between
possibly divergent quantities up to errors going to zero along the ultrafilter
`u`. All elements between real constants are real constants.
-/

section
noncomputable section

open Filter Topology

namespace OAI.NumberTheory.Beal

variable {ι : Type*} (u : Ultrafilter ι)

namespace Asymptotic

variable {u} {f g : ι → ℝ} {a b : ℝ}

variable {x y : Asymptotic u}

theorem const_mul (a b : ℝ) : const u (a*b) = a • const u b :=
  map_smul (const u) a b

end Asymptotic

end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Band
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal

namespace Band

variable {I J : Band} {r : ℝ}

variable (I)

theorem len_pos : 0 < I.len := Real.log_pos ((one_lt_div I.pos).mpr I.lt)

theorem width_pos : 0 < I.width := sub_pos.mpr (one_div_lt_one_div_of_lt I.pos I.lt)

end Band
end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_PrimeEstimate_ErrorTerm
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

open Real Filter
open scoped Classical

namespace OAI.NumberTheory.Beal.PrimeEstimate

lemma mem_primes {x : ℝ} {p : Nat.Primes} :
    p ∈ primes x ↔ log p.val ≤ x := by
  simp [primes]

end OAI.NumberTheory.Beal.PrimeEstimate
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_NeutralSubstitution_Denominators
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.leaf_hi _root_.OAI.NumberTheory.Beal.Angle.leaf_lo _root_.OAI.NumberTheory.Beal.Jets.Chart.len _root_.OAI.NumberTheory.Beal.Sensor.bandAt_scale _root_.OAI.NumberTheory.Beal.Sensor.bandAt_zero _root_.OAI.NumberTheory.Beal.Sensor.prob_scale _root_.OAI.NumberTheory.Beal.Sensor.ratio_bandAt _root_.OAI.NumberTheory.Beal.Sensor.ratio_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_win _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.NeutralSubstitution
open Real Filter
open scoped Topology

variable {I D : Band} {p : Nat.Primes}

lemma mem_denominators :
    p ∈ denominators I D ↔
      p.val * I.lo ≤ D.lo ∧ D.hi < p.val * I.hi := by
  simp [denominators, PrimeEstimate.mem_primes, log_le_log_iff (prime_pos _) (div_pos D.pos I.pos),
    log_le_log_iff (prime_pos _) (div_pos D.hi_pos I.hi_pos),
    le_div_iff₀ I.pos, le_div_iff₀ I.hi_pos]

lemma denominators_anti (I : Band) : Antitone (denominators I) := by
  intro D D' h p hp
  exact mem_denominators.mpr
    ⟨(mem_denominators.mp hp).1.trans (Band.le_iff.mp h).1,
      (Band.le_iff.mp h).2.trans_lt (mem_denominators.mp hp).2⟩

lemma denominators_large (I : Band) (A : ℝ) :
    ∃ B : ℝ, ∀ D : Band, B ≤ D.lo → ∀ p ∈ denominators I D, A ≤ (p.val : ℝ) :=
  ⟨A * I.hi, fun D h _p hp => le_of_mul_le_mul_right
    (h.trans (D.lt.trans (mem_denominators.mp hp).2).le) I.hi_pos⟩

variable (h : PrimeEstimate.Result)
include h

private lemma theta_limit :
    Tendsto (fun x => (∑ p ∈ PrimeEstimate.primes (log x), log p.val) / x) atTop (𝓝 1) := by
  obtain ⟨c, hc, hc'⟩ := h.theta
  have hh : Tendsto (fun x => exp (-(c * √(log x)))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp <|
      Tendsto.const_mul_atTop hc (tendsto_sqrt_atTop.comp tendsto_log_atTop)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hh
  filter_upwards [eventually_gt_atTop 0, tendsto_log_atTop.eventually hc'] with x hx h'
  rw [exp_sub, exp_log hx] at h'
  rw [Real.norm_eq_abs, div_sub_one hx.ne', abs_div, abs_of_pos hx, exp_neg, div_le_iff₀ hx,
    mul_comm, ← div_eq_mul_inv]
  exact h'

private lemma scale_limit {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t => (∑ p ∈ PrimeEstimate.primes (log (a * exp t)), log p.val) / exp t)
      atTop (𝓝 a) := by
  have hh := ((theta_limit h).comp (Tendsto.const_mul_atTop ha tendsto_exp_atTop)).mul_const a
  rw [one_mul] at hh
  refine Tendsto.congr' (.of_forall fun t => ?_) hh
  simp only [Function.comp_apply]
  field_simp

lemma denLog_limit (I : Band) {g : ℝ} (hg : 0 < g) (hg' : g < I.len) :
    Tendsto (fun t => denLog I (logBand hg t) / exp t)
      atTop (𝓝 (1 / I.lo - exp g / I.hi)) := by
  refine Tendsto.congr' (.of_forall fun t => ?_)
    ((scale_limit h (one_div_pos.mpr I.pos)).sub
      (scale_limit h (div_pos (exp_pos g) I.hi_pos)))
  have hratio : exp g / I.hi ≤ 1 / I.lo := by
    rw [div_le_div_iff₀ I.hi_pos I.pos, one_mul, ← le_div_iff₀ I.pos, ← Band.exp_len]
    exact exp_le_exp.mpr hg'.le
  dsimp only
  rw [denLog, denominators, logBand_lo, logBand_hi,
      show exp t / I.lo = _ from (one_div_mul_eq_div I.lo (exp t)).symm,
      mul_div_right_comm (exp g), Finset.sum_sdiff_eq_sub, sub_div]
  intro p hp
  rw [PrimeEstimate.mem_primes] at *
  exact hp.trans (log_le_log (mul_pos (div_pos (exp_pos g) I.hi_pos) (exp_pos t))
    (mul_le_mul_of_nonneg_right hratio (exp_pos t).le))

lemma denominators_sum_bound (I : Band) :
    ∃ C > (0 : ℝ), ∃ B : ℝ, ∀ D : Band, B ≤ D.lo →
      (∑ p ∈ denominators I D, log p.val / p.val) ≤ C := by
  obtain ⟨B, hB⟩ := eventually_atTop.1 ((theta_limit h).eventually_le_const one_lt_two)
  have hlo := I.pos
  have hhi := I.hi_pos
  refine ⟨2 * I.hi / I.lo, by positivity, B * I.lo, ?_⟩
  intro D hD
  have h' := (div_le_iff₀ (div_pos D.pos I.pos)).mp (hB _ ((le_div_iff₀ I.pos).mpr hD))
  apply le_of_mul_le_mul_right _ (div_pos D.pos I.hi_pos)
  calc
    _ ≤ ∑ p ∈ denominators I D, log p.val := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun p hp => ?_
      rw [div_mul_eq_mul_div, div_le_iff₀ (prime_pos p)]
      exact mul_le_mul_of_nonneg_left
        ((div_le_iff₀ I.hi_pos).mpr (D.lt.trans (mem_denominators.mp hp).2).le)
        (prime_log_pos_q852 p).le
    _ ≤ 2 * (D.lo / I.lo) :=
      (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
        (fun p _ _ => (prime_log_pos_q852 p).le)).trans h'
    _ = _ := by field_simp

end OAI.NumberTheory.Beal.NeutralSubstitution
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Arith_Gauge_Basic
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.frameCost_self _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-!
# Basic gauge calculus
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Gauge

open Real
open Module (Basis finrank)
open scoped Classical TensorProduct

variable {P K : Type*} [Field K] [System P K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {ι : Type*}

/-! ## Archimedean losses -/

lemma arch_eq {v : P} (h : IsArch v) (c : ℝ) : arch v c = c := ite_eq_left h

lemma arch_eq_zero {v : P} (h : ¬IsArch v) (c : ℝ) : arch v c = 0 := ite_eq_right h

lemma arch_const_mul (v : P) (a b : ℝ) : arch v (a * b) = a * arch v b := by
  by_cases h : IsArch v <;> simp [arch, h]

/-! ## Light functions -/

export Laws (light_arch light_log mean_mono mean_arch mean_mul mean_add product_formula)

section

variable [Laws P] {f g : P → ℝ}

lemma light_zero : Light (fun _ : P => 0) := by
  simpa using (light_arch (P := P) 0)

lemma Light.mono (hg : Light g) (h : ∀ v, |f v| ≤ |g v|) : Light f :=
  Laws.light_of_le hg h

lemma Light.add (hf : Light f) (hg : Light g) : Light fun v => f v + g v :=
  Laws.light_add hf hg

lemma Light.const_mul (c : ℝ) (hf : Light f) : Light fun v => c * f v :=
  Laws.light_mul c hf

lemma Light.abs (hf : Light f) : Light fun v => |f v| :=
  hf.mono (fun _ => (abs_abs _).le)

lemma Light.neg (hf : Light f) : Light fun v => - f v :=
  hf.mono (fun _ => (abs_neg _).le)

lemma Light.sub (hf : Light f) (hg : Light g) : Light fun v => f v - g v := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

lemma light_squeeze {h : P → ℝ} (hf : Light f) (hg : Light g)
    (hl : ∀ v, f v ≤ h v) (hr : ∀ v, h v ≤ g v) : Light h := by
  apply (hf.abs.add hg.abs).mono
  intro v
  rw [abs_of_nonneg (by positivity : 0 ≤ |f v| + |g v|), abs_le]
  exact ⟨le_trans (by linear_combination abs_nonneg (g v) + neg_le_abs (f v)) (hl v),
    (hr v).trans (by linear_combination abs_nonneg (f v) + le_abs_self (g v))⟩

lemma mean_zero : mean (fun _ : P => 0) = 0 := by simpa using (mean_arch (P := P) 0)

lemma mean_neg (hf : Light f) : mean (fun v => -f v) = -mean f := by
  simpa using mean_mul (-1) hf

lemma mean_sub (hf : Light f) (hg : Light g) :
    mean (fun v => f v - g v) = mean f - mean g := by
  simp only [sub_eq_add_neg]
  rw [mean_add hf hg.neg, mean_neg hg]

end

theorem Light.hasMean {f : P → ℝ} (hf : Light f) : HasMean f (mean f) := ⟨hf, rfl⟩

section

variable [Laws P] {f g : P → ℝ} {a b : ℝ}

theorem HasMean.le (hf : HasMean f a) (hg : HasMean g b)
    (h : ∀ v, f v ≤ g v) : a ≤ b := by
  rw [← hf.eq, ← hg.eq]
  exact mean_mono hf.light hg.light h

theorem hasMean_arch (c : ℝ) : HasMean (fun v : P => arch v c) c :=
  ⟨light_arch c, mean_arch c⟩

theorem hasMean_log (x : K) : HasMean (fun v : P => log (abv v x)) 0 :=
  ⟨light_log _, product_formula _⟩

theorem hasMean_zero : HasMean (fun _ : P => 0) 0 := ⟨light_zero, mean_zero⟩

theorem HasMean.neg (hf : HasMean f a) : HasMean (fun v => -f v) (-a) :=
  ⟨hf.light.neg, by rw [mean_neg hf.light, hf.eq]⟩

theorem HasMean.add (hf : HasMean f a) (hg : HasMean g b) :
    HasMean (fun v => f v + g v) (a + b) :=
  ⟨hf.light.add hg.light, by rw [mean_add hf.light hg.light, hf.eq, hg.eq]⟩

theorem HasMean.sub (hf : HasMean f a) (hg : HasMean g b) :
    HasMean (fun v => f v - g v) (a - b) :=
  ⟨hf.light.sub hg.light, by rw [mean_sub hf.light hg.light, hf.eq, hg.eq]⟩

theorem HasMean.const_mul (c : ℝ) (hf : HasMean f a) :
    HasMean (fun v => c * f v) (c * a) :=
  ⟨hf.light.const_mul c, by rw [mean_mul c hf.light, hf.eq]⟩

theorem hasMean_sum {s : Finset ι} {f : ι → P → ℝ} {m : ι → ℝ}
    (h : ∀ i ∈ s, HasMean (f i) (m i)) :
    HasMean (fun v => ∑ i ∈ s, f i v) (∑ i ∈ s, m i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (hasMean_zero (P := P))
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (by simp)).add (ih (fun _ hj => h _ (by simp [hj])))

lemma light_sum {s : Finset ι} {f : ι → P → ℝ}
    (h : ∀ i ∈ s, Light (f i)) : Light (fun v => ∑ i ∈ s, f i v) :=
  (hasMean_sum (fun i hi => (h i hi).hasMean)).light

lemma exists_light_bound [Finite ι] {f : ι → P → ℝ}
    (h : ∀ i, Light (f i)) :
    ∃ g, Light g ∧ (∀ v, 0 ≤ g v) ∧ ∀ v i, f i v ≤ g v := by
  cases nonempty_fintype ι
  refine ⟨_, light_sum (s := Finset.univ) (fun i _ => (h i).abs),
    fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _, fun v i => ?_⟩
  exact (le_abs_self _).trans (Finset.single_le_sum (f := fun j => |f j v|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ i))

end

/-! ## Local seminorms -/

theorem isSeminorm_abv (v : P) : IsSeminorm v (abv v) where
  nonneg := (abv v).nonneg
  add_le := (abv v).add_le
  smul := map_mul (abv v)
  nonarch := System.nonarch v

variable {v : P}

namespace IsSeminorm

variable {g : V → ℝ} (hg : IsSeminorm v g)
include hg

theorem map_zero : g 0 = 0 := by simpa using hg.smul 0 0

theorem map_neg (x : V) : g (-x) = g x := by simpa using hg.smul (-1) x

theorem sub_le (x y : V) : g (x - y) ≤ g x + g y := by
  simpa only [sub_eq_add_neg, hg.map_neg] using hg.add_le x (-y)

theorem comp (f : W →ₗ[K] V) : IsSeminorm v (fun x => g (f x)) where
  nonneg _ := hg.nonneg _
  add_le x y := by rw [map_add]; exact hg.add_le ..
  smul a x := by rw [map_smul, hg.smul]
  nonarch hv x y := by simp only [map_add]; exact hg.nonarch hv _ _

theorem scale {c : ℝ} (hc : 0 ≤ c) : IsSeminorm v (fun x => c * g x) where
  nonneg x := mul_nonneg hc (hg.nonneg x)
  add_le x y := by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (hg.add_le ..) hc
  smul a x := by rw [hg.smul, mul_left_comm]
  nonarch hv x y := by
    beta_reduce
    rw [← mul_max_of_nonneg _ _ hc]
    exact mul_le_mul_of_nonneg_left (hg.nonarch hv _ _) hc

theorem sum_le (s : Finset ι) (f : ι → V) :
    g (∑ i ∈ s, f i) ≤ ∑ i ∈ s, g (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [hg.map_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (hg.add_le ..).trans (add_le_add le_rfl ih)

theorem sum_bound_nonarch (hv : ¬IsArch v) {s : Finset ι} {f : ι → V}
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ i ∈ s, g (f i) ≤ C) : g (∑ i ∈ s, f i) ≤ C := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa [hg.map_zero] using hC
  exact ((hg.nonarch hv).apply_sum_le_sup hs).trans (Finset.sup'_le _ _ h)

theorem sum_bound {s : Finset ι} {f : ι → V}
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ i ∈ s, g (f i) ≤ C) :
    g (∑ i ∈ s, f i) ≤ exp (arch v (log s.card)) * C := by
  by_cases hv : IsArch v
  · refine (hg.sum_le ..).trans ((Finset.sum_le_card_nsmul _ _ _ h).trans ?_)
    rw [arch_eq hv, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (le_exp_log _) hC
  · simpa only [arch_eq_zero hv, exp_zero, one_mul] using hg.sum_bound_nonarch hv hC h

theorem sum_bound' [Fintype ι] {f : ι → V} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i, g (f i) ≤ C) :
    g (∑ i, f i) ≤ exp (arch v (log (Fintype.card ι))) * C :=
  hg.sum_bound hC (fun i _ => h i)

end IsSeminorm

theorem isSeminorm_iSup {g : ι → V → ℝ} (hg : ∀ i, IsSeminorm v (g i))
    (hb : ∀ x, BddAbove (Set.range (fun i => g i x))) :
    IsSeminorm v (fun x => ⨆ i, g i x) := by
  have h0 (x : V) : 0 ≤ ⨆ i, g i x := iSup_nonneg fun i => (hg i).nonneg x
  refine ⟨h0, fun x y => Real.iSup_le ?_ (add_nonneg (h0 _) (h0 _)),
    fun a x => ?_, fun hv x y => Real.iSup_le ?_ ((h0 _).trans (le_max_left ..))⟩
  · exact fun i => ((hg i).add_le x y).trans (add_le_add (le_ciSup (hb x) i) (le_ciSup (hb y) i))
  · rw [mul_iSup_of_nonneg ((abv v).nonneg _)]
    exact iSup_congr (fun i => (hg i).smul a x)
  · exact fun i => ((hg i).nonarch hv x y).trans (max_le_max (le_ciSup (hb x) i) (le_ciSup (hb y) i))

/-! ## Local gauges -/

namespace IsGauge

variable {g : V → ℝ} (hg : IsGauge v g)
include hg

theorem zero_iff (x : V) : g x = 0 ↔ x = 0 := by
  refine ⟨fun h => ?_, by rintro rfl; exact hg.map_zero⟩
  by_contra hx
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one K hx
  obtain ⟨C, hc⟩ := hg.bound f
  specialize hc x
  norm_num [h, hf] at hc

theorem pos {x : V} (hx : x ≠ 0) : 0 < g x :=
  (hg.nonneg _).lt_of_ne' ((hg.zero_iff _).not.mpr hx)

theorem bound_exp (f : V →ₗ[K] K) : ∃ c : ℝ, ∀ x, abv v (f x) ≤ exp c * g x := by
  obtain ⟨C, h⟩ := hg.bound f
  exact ⟨log C, fun x => (h x).trans (mul_le_mul_of_nonneg_right (le_exp_log _) (hg.nonneg _))⟩

theorem bound_finite [Finite ι] (f : ι → V →ₗ[K] K) :
    ∃ c : ℝ, ∀ x i, abv v (f i x) ≤ exp c * g x := by
  choose c h using fun i => hg.bound_exp (f i)
  obtain ⟨d, hd⟩ := (Set.finite_range c).bddAbove
  exact ⟨d, fun x i => (h i x).trans (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr <| hd <| Set.mem_range_self i) (hg.nonneg _))⟩

theorem comp {f : W →ₗ[K] V} (hf : Function.Injective f) :
    IsGauge v (fun x => g (f x)) := by
  obtain ⟨r, hr⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  refine ⟨hg.toIsSeminorm.comp _, fun l => ?_⟩
  obtain ⟨C, h⟩ := hg.bound (l.comp r)
  refine ⟨C, fun x => ?_⟩
  have hr' : r (f x) = x := LinearMap.congr_fun hr x
  simpa only [LinearMap.comp_apply, hr'] using h (f x)

theorem of_le {h : V → ℝ} (hh : IsSeminorm v h) (C : ℝ)
    (hC : ∀ x, g x ≤ C * h x) : IsGauge v h := by
  refine ⟨hh, fun f => ?_⟩
  obtain ⟨c, hc⟩ := hg.bound_exp f
  refine ⟨exp c * C, fun x => (hc x).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC _) (exp_pos _).le

end IsGauge

/-! ## Global gauges -/

namespace Good

variable {g : P → V → ℝ} (hg : Good g)
include hg

theorem isGauge (v) : IsGauge v (g v) := by
  refine ⟨hg.seminorm v, fun f => ?_⟩
  obtain ⟨E, -, h⟩ := hg.lower f
  exact ⟨_, h v⟩

theorem nonneg (v) (x) : 0 ≤ g v x := (hg.seminorm v).nonneg x

theorem pos (v) {x} (hx : x ≠ 0) : 0 < g v x := (hg.isGauge v).pos hx

theorem map_zero (v) : g v 0 = 0 := (hg.seminorm v).map_zero

theorem smul (v) (a : K) (x) : g v (a • x) = abv v a * g v x :=
  (hg.seminorm v).smul ..

theorem comp {f : W →ₗ[K] V} (hf : Function.Injective f) :
    Good (fun v x => g v (f x)) := by
  obtain ⟨r, hr⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  refine ⟨fun v => (hg.seminorm v).comp _, fun _ => hg.upper _, fun l => ?_⟩
  obtain ⟨E, hE, h⟩ := hg.lower (l.comp r)
  refine ⟨E, hE, fun v x => ?_⟩
  have hr' : r (f x) = x := LinearMap.congr_fun hr x
  simpa only [LinearMap.comp_apply, hr'] using h v (f x)

theorem submodule (S : Submodule K V) : Good (fun v (x : S) => g v x) :=
  hg.comp S.subtype_injective

variable [Laws P]

theorem upper_finite [Finite ι] (x : ι → V) :
    ∃ E, Light E ∧ ∀ v i, g v (x i) ≤ exp (E v) := by
  choose E hE h using fun i => hg.upper (x i)
  obtain ⟨F, hF, -, h'⟩ := exists_light_bound hE
  exact ⟨F, hF, fun v i => (h i v).trans (exp_le_exp.mpr <| h' v i)⟩

theorem lower_finite [Finite ι] (f : ι → V →ₗ[K] K) :
    ∃ E, Light E ∧ ∀ v x i, abv v (f i x) ≤ exp (E v) * g v x := by
  choose E hE h using fun i => hg.lower (f i)
  obtain ⟨F, hF, -, h'⟩ := exists_light_bound hE
  exact ⟨F, hF, fun v x i => (h i v x).trans (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr <| h' v i) (hg.nonneg ..))⟩

theorem light_log (x : V) : Light fun v => log (g v x) := by
  by_cases hx : x = 0
  · simpa only [hx, hg.map_zero, log_zero] using (light_zero (P := P))
  obtain ⟨A, hA, ha⟩ := hg.upper x
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one K hx
  obtain ⟨B, hB, hb⟩ := hg.lower f
  refine light_squeeze hB.neg hA (fun v => ?_) (fun v => (log_le_iff_le_exp (hg.pos v hx)).mpr (ha v))
  rw [← exp_le_exp, exp_log (hg.pos v hx), exp_neg, inv_eq_one_div, div_le_iff₀ (exp_pos _), mul_comm]
  simpa [hf] using hb v x

theorem hasMean_height (x : V) : HasMean (fun v => log (g v x)) (height g x) :=
  (hg.light_log _).hasMean

theorem height_zero : height g 0 = 0 := by simp [height, hg.map_zero, mean_zero]

theorem height_smul {a : K} (ha : a ≠ 0) (x : V) :
    height g (a • x) = height g x := by
  by_cases hx : x = 0
  · rw [hx, smul_zero]
  have e v : log (g v (a • x)) = log (abv v a) + log (g v x) := by
    rw [hg.smul, log_mul (by simpa) (hg.pos v hx).ne']
  unfold height
  simp_rw [e]
  exact (((hasMean_log _).add (hg.hasMean_height _)).eq).trans (zero_add _)

theorem height_le {x : V} (hx : x ≠ 0)
    {E : P → ℝ} (hE : Light E) (h : ∀ v, g v x ≤ exp (E v)) :
    height g x ≤ mean E :=
  (hg.hasMean_height x).le hE.hasMean (fun v => (log_le_iff_le_exp (hg.pos v hx)).mpr (h v))

theorem neg_le_height {x : V} {a : K} (ha : a ≠ 0)
    {E : P → ℝ} (hE : Light E) (h : ∀ v, abv v a ≤ exp (E v) * g v x) :
    - mean E ≤ height g x := by
  rw [neg_le_iff_add_nonneg']
  refine (hasMean_log a).le (hE.hasMean.add (hg.hasMean_height _)) (fun v => ?_)
  exact (log_le_iff_le_exp ((abv v).pos ha)).mpr ((h v).trans (by
    rw [exp_add]; exact mul_le_mul_of_nonneg_left (le_exp_log _) (exp_pos _).le))

end Good

/-! ## Sup and test gauges -/

theorem isGauge_abv (v : P) : IsGauge v (abv v) where
  toIsSeminorm := isSeminorm_abv v
  bound f := by
    refine ⟨abv v (f 1), fun x => ?_⟩
    rw [mul_comm, ← map_mul, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]

theorem good_abv [Laws P] : Good (fun v : P => abv v) where
  seminorm := isSeminorm_abv
  upper x := ⟨_, light_log x, fun _ => le_exp_log _⟩
  lower f := by
    refine ⟨_, light_log (f 1), fun v x => ?_⟩
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_exp_log _) ((abv v).nonneg _))
    rw [mul_comm, ← map_mul, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]

omit [AddCommGroup V] [Module K V] in
theorem copies_le {g : V → ℝ} {x : ι → V} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, g (x i) ≤ c) : copies g x ≤ c := Real.iSup_le h hc

omit [AddCommGroup V] [Module K V] in
theorem le_copies [Finite ι] (g : V → ℝ) (x : ι → V) (i : ι) :
    g (x i) ≤ copies g x := le_ciSup (Set.finite_range (fun i => g (x i))).bddAbove i

theorem IsSeminorm.copies [Finite ι] {g : V → ℝ} (hg : IsSeminorm v g) :
    IsSeminorm v (copies (ι := ι) g) :=
  isSeminorm_iSup (fun i => hg.comp (LinearMap.proj (φ := fun _ => V) i))
    (fun _ => (Set.finite_range _).bddAbove)

theorem IsSeminorm.copies_single [Finite ι] [DecidableEq ι] {g : V → ℝ}
    (hg : IsSeminorm v g) (i : ι) (x : V) : Gauge.copies g (Pi.single i x) = g x := by
  apply le_antisymm
  · refine copies_le (hg.nonneg _) fun j => ?_
    by_cases h : j = i
    · rw [h, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne h, hg.map_zero]; exact hg.nonneg _
  · simpa using le_copies g (Pi.single i x) i

theorem IsSeminorm.bound_on_copies [Fintype ι] [DecidableEq ι] {g : V → ℝ}
    (hg : IsSeminorm v g) {h : W → ℝ} (hh : IsSeminorm v h)
    (f : (ι → V) →ₗ[K] W) {c : ℝ}
    (hf : ∀ y i, h (f (Pi.single i y)) ≤ exp c * g y) (x) :
    h (f x) ≤ exp (arch v (log (Fintype.card ι)) + c) * Gauge.copies g x := by
  conv_lhs => rw [← Finset.univ_sum_single x, map_sum]
  rw [exp_add, mul_assoc]
  exact hh.sum_bound' (mul_nonneg (exp_pos _).le (hg.copies.nonneg _))
    (fun i => (hf _ i).trans <| mul_le_mul_of_nonneg_left (le_copies g x i) (exp_pos _).le)

theorem IsGauge.copies [Finite ι] {g : V → ℝ} (hg : IsGauge v g) :
    IsGauge v (copies (ι := ι) g) := by
  refine ⟨hg.toIsSeminorm.copies, fun f => ?_⟩
  cases nonempty_fintype ι
  obtain ⟨c, hc⟩ := hg.bound_finite (fun i => f.comp (LinearMap.single K (fun _ => V) i))
  exact ⟨_, hg.bound_on_copies (isSeminorm_abv _) f (c := c) hc⟩

theorem Good.copies [Laws P] [Finite ι] {g : P → V → ℝ} (hg : Good g) :
    Good (fun v => copies (ι := ι) (g v)) := by
  refine ⟨fun v => (hg.seminorm v).copies, fun x => ?_, fun f => ?_⟩
  · obtain ⟨E, hE, h⟩ := hg.upper_finite x
    exact ⟨E, hE, fun v => copies_le (exp_pos _).le (h v)⟩
  · cases nonempty_fintype ι
    obtain ⟨E, hE, h⟩ := hg.lower_finite (fun i => f.comp (LinearMap.single K (fun _ => V) i))
    exact ⟨_, (light_arch _).add hE,
      fun v => (hg.seminorm v).bound_on_copies (isSeminorm_abv _) f (c := E v) (h v)⟩

theorem sup_nonneg (v : P) (x : ι → K) : 0 ≤ sup v x :=
  iSup_nonneg (fun _ => (abv v).nonneg _)

theorem sup_le {x : ι → K} {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, abv v (x i) ≤ c) :
    sup v x ≤ c := Real.iSup_le h hc

theorem le_sup [Finite ι] (v : P) (x : ι → K) (i : ι) :
    abv v (x i) ≤ sup v x := le_copies _ _ _

theorem isGauge_sup [Finite ι] (v : P) : IsGauge v (sup (ι := ι) v) :=
  (isGauge_abv v).copies

theorem good_sup [Laws P] [Finite ι] : Good (sup (P := P) (ι := ι)) :=
  good_abv.copies

@[simp]
theorem sup_single [Finite ι] [DecidableEq ι] (v : P) (i : ι) (x : K) :
    sup v (Pi.single i x) = abv v x :=
  (isSeminorm_abv v).copies_single i x

theorem height_sup_nonneg [Laws P] [Finite ι] (x : ι → K) :
    0 ≤ height (sup (P := P)) x := by
  by_cases hx : x = 0
  · rw [hx, good_sup.height_zero]
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by simpa [funext_iff] using hx
  have := (good_sup (P := P)).neg_le_height (x := x) hi light_zero
    (fun v => by simpa using le_sup v x i)
  simpa [mean_zero] using this

/-! ## Estimates via a basis -/

theorem isGauge_repr [Finite ι] (v : P) (b : Basis ι K V) :
    IsGauge v (fun x => sup v (b.repr x)) := by
  simpa only [LinearEquiv.coe_coe, Basis.equivFun_apply] using
    (isGauge_sup v).comp (f := b.equivFun.toLinearMap) b.equivFun.injective

theorem good_repr [Laws P] [Finite ι] (b : Basis ι K V) :
    Good (fun v : P => fun x => sup v (b.repr x)) := by
  simpa only [LinearEquiv.coe_coe, Basis.equivFun_apply] using
    (good_sup (P := P)).comp (f := b.equivFun.toLinearMap) b.equivFun.injective

@[simp]
theorem sup_repr_self [Finite ι] (v : P) (b : Basis ι K V) (i) :
    sup v (b.repr (b i)) = 1 := by simp [Finsupp.single_eq_pi_single]

theorem IsSeminorm.le_of_basis [Finite ι] {g : V → ℝ} (hg : IsSeminorm v g)
    (b : Basis ι K V) {x : V} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i, abv v (b.repr x i) * g (b i) ≤ C) :
    g x ≤ exp (arch v (log (finrank K V))) * C := by
  cases nonempty_fintype ι
  rw [← b.sum_repr x, Module.finrank_eq_card_basis b]
  exact hg.sum_bound' hC (fun i => by rw [hg.smul]; exact h i)

theorem IsSeminorm.le_repr [Finite ι] {g : V → ℝ} (hg : IsSeminorm v g)
    (b : Basis ι K V) {c : ℝ} (h : ∀ i, g (b i) ≤ exp c) (x : V) :
    g x ≤ exp (arch v (log (finrank K V)) + c) * sup v (b.repr x) := by
  rw [exp_add, mul_assoc, mul_comm (exp c)]
  exact hg.le_of_basis b (mul_nonneg (sup_nonneg ..) (exp_pos _).le)
    (fun i => mul_le_mul (le_sup v _ i) (h i) (hg.nonneg _) (sup_nonneg ..))

theorem isGauge_of_basis [Finite ι] {g : V → ℝ} (hg : IsSeminorm v g)
    (b : Basis ι K V) (c : ℝ) (h : ∀ x i, abv v (b.repr x i) ≤ exp c * g x) : IsGauge v g :=
  (isGauge_repr v b).of_le hg (exp c) fun x =>
    sup_le (mul_nonneg (exp_pos _).le (hg.nonneg _)) (h x)

theorem exists_exp_upper [Finite ι] (x : ι → ℝ) :
    ∃ c : ℝ, ∀ i, x i ≤ exp c := by
  obtain ⟨C, hC⟩ := (Set.finite_range x).bddAbove
  exact ⟨_, fun i => (hC (Set.mem_range_self i)).trans (le_exp_log _)⟩

theorem IsGauge.lower_basis [Finite ι] {g : V → ℝ} (hg : IsGauge v g) (b : Basis ι K V) :
    ∃ c : ℝ, ∀ x i, abv v (b.repr x i) ≤ exp c * g x :=
  hg.bound_finite b.coord

theorem Good.lower_basis [Laws P] [Finite ι] {g : P → V → ℝ} (hg : Good g) (b : Basis ι K V) :
    ∃ E, Light E ∧ ∀ v x i, abv v (b.repr x i) ≤ exp (E v) * g v x :=
  hg.lower_finite b.coord

theorem IsSeminorm.compare_basis [Finite ι]
    {g h : V → ℝ} (hg : IsSeminorm v g) (hh : IsSeminorm v h)
    (b : Basis ι K V) {c d : ℝ} (hc : ∀ i, g (b i) ≤ exp c)
    (hd : ∀ x i, abv v (b.repr x i) ≤ exp d * h x) (x) :
    g x ≤ exp (arch v (log (finrank K V)) + c + d) * h x := by
  refine (hg.le_repr b hc x).trans ?_
  rw [exp_add _ d, mul_assoc]
  exact mul_le_mul_of_nonneg_left (sup_le (mul_nonneg (exp_pos _).le (hh.nonneg _)) (hd x)) (exp_pos _).le

theorem Good.bound_map [Laws P] [FiniteDimensional K V]
    {g : P → V → ℝ} {h : P → W → ℝ} (hg : Good g) (hh : Good h) (f : V →ₗ[K] W) :
    ∃ E, Light E ∧ ∀ v x, h v (f x) ≤ exp (E v) * g v x := by
  let b := Module.finBasis K V
  obtain ⟨E, hE, he⟩ := hh.upper_finite (fun i => f (b i))
  obtain ⟨F, hF, hf⟩ := hg.lower_basis b
  exact ⟨_, ((light_arch _).add hE).add hF,
    fun v => ((hh.seminorm v).comp f).compare_basis (hg.seminorm v) b (he v) (hf v)⟩

end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Arith_Gauge_Det
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local and global determinant cost

* tests (bounds for the determinant of linear forms),
* change of basis and reindexing,
* height bounds and monotonicity,
* pivoting; existence of near-Auerbach bases.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Gauge

open Real
open Module (Basis finrank)
open scoped Classical TensorProduct

variable {P K : Type*} [Field K] [System P K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {ι κ : Type*} {v : P}

/-! ## Evaluation matrices and determinant bounds -/

theorem evalMatrix_coord (b : Basis ι K V) (x : κ → V) :
    evalMatrix b.coord x = b.toMatrix x := rfl

variable [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
theorem evalMatrix_coord_self (b : Basis ι K V) :
    evalMatrix b.coord b = 1 := by simp [evalMatrix_coord]

section

variable {L : Type*} [Field L] [Algebra K L]

omit [DecidableEq ι] in
theorem evalMatrix_mul (b : Basis ι K V) (f : ι → V →ₗ[K] L) (x : κ → V) :
    evalMatrix f b * (b.toMatrix x).map (algebraMap K L) = evalMatrix f x := by
  ext i j
  simp only [Matrix.mul_apply, evalMatrix_apply, Matrix.map_apply, Basis.toMatrix_apply]
  simp_rw [mul_comm (f i _), ← Algebra.smul_def, ← map_smul, ← map_sum, Basis.sum_repr]

theorem det_evalMatrix_mul (b : Basis ι K V) (f : ι → V →ₗ[K] L) (x : ι → V) :
    (evalMatrix f b).det * algebraMap K L (b.det x) = (evalMatrix f x).det := by
  rw [← evalMatrix_mul b f x, Matrix.det_mul, Basis.det_apply, RingHom.map_det]
  rfl

private theorem log_factorial_le (n : ℕ) : log n.factorial ≤ n * log n := by
  rw [log_le_iff_le_exp (by exact_mod_cast n.factorial_pos), exp_nat_mul]
  exact le_trans (by exact_mod_cast n.factorial_le_pow : (n.factorial : ℝ) ≤ (n : ℝ) ^ n)
    (pow_le_pow_left₀ (by positivity) (le_exp_log _) _)

variable {α : AbsoluteValue L ℝ}

theorem abv_algebraMap (hα : IsSeminorm v α) (x : K) : α (algebraMap K L x) = abv v x := by
  simpa [Algebra.smul_def] using hα.smul x 1

theorem abv_det_le (hα : IsSeminorm v α) (M : Matrix ι ι L) (r c : ι → ℝ)
    (h : ∀ i j, α (M i j) ≤ exp (r i + c j)) :
    α M.det ≤ exp ((∑ i, r i) + (∑ j, c j) +
      Fintype.card ι * arch v (log (Fintype.card ι))) := by
  rw [Matrix.det_apply]
  refine (hα.sum_bound' (C := exp ((∑ i, r i) + (∑ j, c j)))
    (exp_pos _).le (fun σ => ?_)).trans ?_
  · rw [α.map_units_int_smul, map_prod]
    refine (Finset.prod_le_prod (fun _ _ => α.nonneg _) (fun i _ => h (σ i) i)).trans ?_
    rw [← exp_sum, Finset.sum_add_distrib, Equiv.sum_comp σ]
  · rw [← exp_add, exp_le_exp, Fintype.card_perm, add_comm, ← arch_const_mul]
    exact add_le_add le_rfl (arch_mono _ (log_factorial_le _))

end

/-! ## Local lower bound -/

theorem le_logDet {g : V → ℝ} {b : Basis ι K V} {c : ℝ}
    (h : ∀ a, c ≤ frameCost v g b a) : c ≤ logDet v g b :=
  have : Nonempty (Basis ι K V) := ⟨b⟩
  le_ciInf h

theorem det_pos (v : P) (b a : Basis ι K V) : 0 < abv v (b.det a) :=
  (abv v).pos (b.isUnit_det a).ne_zero

section

variable {L : Type*} [Field L] [Algebra K L] {α : AbsoluteValue L ℝ} {g : V → ℝ}

theorem tests_le_frameCost (hα : IsSeminorm v α)
    (f : ι → V →ₗ[K] L) (w : ι → ℝ)
    (hf : ∀ x i, α (f i x) ≤ exp (-w i) * g x)
    (b : Basis ι K V) (hd : (evalMatrix f b).det ≠ 0) (a : Basis ι K V) :
    log (α (evalMatrix f b).det) + (∑ i, w i) -
      finrank K V * arch v (log (finrank K V)) ≤ frameCost v g b a := by
  have h (i j) : α (evalMatrix f a i j) ≤ exp (-w i + log (g (a j))) := by
    rw [exp_add]
    exact (hf _ i).trans (mul_le_mul_of_nonneg_left (le_exp_log _) (exp_pos _).le)
  have H := abv_det_le hα (evalMatrix f a) (fun i => -w i) (fun j => log (g (a j))) h
  have hp := α.pos hd
  have hp' := det_pos v b a
  rw [Finset.sum_neg_distrib, ← Module.finrank_eq_card_basis b,
    ← det_evalMatrix_mul b f a, map_mul, abv_algebraMap hα,
    ← log_le_iff_le_exp (mul_pos hp hp'), log_mul hp.ne' hp'.ne'] at H
  unfold frameCost
  linear_combination H

end

section

variable {g : V → ℝ}

theorem le_frameCost_of_repr (b : Basis ι K V) (w : ι → ℝ)
    (h : ∀ x i, abv v (b.repr x i) ≤ exp (-w i) * g x) (a) :
    (∑ i, w i) - finrank K V * arch v (log (finrank K V)) ≤ frameCost v g b a := by
  simpa [evalMatrix_coord_self] using tests_le_frameCost
    (g := g) (isSeminorm_abv v) b.coord w h b (by simp [evalMatrix_coord_self]) a

theorem le_logDet_of_repr (b : Basis ι K V) (w : ι → ℝ)
    (h : ∀ x i, abv v (b.repr x i) ≤ exp (-w i) * g x) :
    (∑ i, w i) - finrank K V * arch v (log (finrank K V)) ≤ logDet v g b :=
  le_logDet (le_frameCost_of_repr b w h)

theorem le_logDet_of_repr_const (b : Basis ι K V) (c : ℝ)
    (h : ∀ x i, abv v (b.repr x i) ≤ exp c * g x) :
    - (finrank K V * (c + arch v (log (finrank K V)))) ≤ logDet v g b := by
  have H := le_logDet_of_repr (v := v) (g := g) b (fun _ => -c) (by simpa)
  rw [Finset.sum_const, Finset.card_univ, ← Module.finrank_eq_card_basis b, nsmul_eq_mul] at H
  linear_combination H

namespace IsGauge

variable (hg : IsGauge v g)
include hg

theorem bddBelow (b : Basis ι K V) : BddBelow (Set.range (frameCost v g b)) := by
  obtain ⟨c, hc⟩ := hg.lower_basis b
  have h := le_frameCost_of_repr (v := v) (g := g) b (fun _ => -c) (by simpa)
  exact ⟨_, Set.forall_mem_range.mpr h⟩

theorem logDet_le_frameCost (b a : Basis ι K V) :
    logDet v g b ≤ frameCost v g b a :=
  ciInf_le (hg.bddBelow b) a

theorem logDet_le_sum (b : Basis ι K V) : logDet v g b ≤ ∑ i, log (g (b i)) := by
  rw [← frameCost_self v]
  exact hg.logDet_le_frameCost ..

theorem logDet_le_of_basis (b : Basis ι K V) (w : ι → ℝ)
    (h : ∀ i, g (b i) ≤ exp (w i)) : logDet v g b ≤ ∑ i, w i :=
  (hg.logDet_le_sum b).trans <| Finset.sum_le_sum
    fun i _ => (log_le_iff_le_exp (hg.pos (b.ne_zero i))).mpr (h _)

theorem logDet_le_zero (b : Basis ι K V) (h : ∀ i, g (b i) ≤ 1) : logDet v g b ≤ 0 := by
  simpa using hg.logDet_le_of_basis b (fun _ => 0) (by simpa)

end IsGauge

end

/-! ## Change of basis -/

section

variable (v : P) (g : V → ℝ) (h : W → ℝ)

theorem frameCost_change (b b' a : Basis ι K V) :
    frameCost v g b' a = frameCost v g b a + log (abv v (b.det b')) := by
  unfold frameCost
  rw [← Basis.det_mul_det b b' a, map_mul,
    log_mul (det_pos ..).ne' (det_pos ..).ne']
  ring

variable [Fintype κ] [DecidableEq κ]

theorem frameCost_reindex (e : ι ≃ κ) (b a : Basis ι K V) :
    frameCost v g (b.reindex e) (a.reindex e) = frameCost v g b a := by
  unfold frameCost
  rw [Basis.det_reindex, show a.reindex e ∘ e = ⇑a from funext (by simp)]
  rw [← Equiv.sum_comp e]
  simp

theorem logDet_reindex (e : ι ≃ κ) (b : Basis ι K V) :
    logDet v g (b.reindex e) = logDet v g b := by
  have hs : Function.Surjective (fun a : Basis ι K V => a.reindex e) :=
    fun a => ⟨a.reindex e.symm, by ext; simp⟩
  unfold logDet
  rw [← hs.iInf_comp]
  exact iInf_congr (frameCost_reindex v g e b)

end

theorem IsGauge.logDet_change {g : V → ℝ} (hg : IsGauge v g) (b b' : Basis ι K V) :
    logDet v g b' = logDet v g b + log (abv v (b.det b')) := by
  apply le_antisymm
  · rw [← sub_le_iff_le_add]
    exact le_logDet (fun a => sub_le_iff_le_add.mpr
      ((hg.logDet_le_frameCost b' a).trans_eq (frameCost_change v g b b' a)))
  exact le_logDet (fun a => (add_le_add_left (hg.logDet_le_frameCost b a) _).trans_eq
    (frameCost_change v g b b' a).symm)

/-! ## Monotonicity -/

section

variable {g h : V → ℝ}

lemma log_le_of_le_exp_mul {x y c : ℝ} (hx : 0 < x) (h : x ≤ exp c * y) :
    log x ≤ log y + c := by
  rw [log_le_iff_le_exp hx, add_comm, exp_add]
  exact h.trans (mul_le_mul_of_nonneg_left (le_exp_log _) (exp_pos _).le)

end

/-! ## Global cost -/

namespace Good

variable [Laws P] {g h : P → V → ℝ} (hg : Good g)
include hg

theorem light_logDet (b : Basis ι K V) : Light fun v => logDet v (g v) b := by
  obtain ⟨E, hE, he⟩ := hg.lower_basis b
  refine light_squeeze ((hE.add (light_arch _)).const_mul _).neg
    (light_sum (s := Finset.univ) (fun i _ => hg.light_log (b i)))
    (fun v => le_logDet_of_repr_const b (E v) (he v)) ?_
  exact fun v => (hg.isGauge v).logDet_le_sum b

theorem cost_eq (b : Basis ι K V) : cost g = mean (fun v => logDet v (g v) b) := by
  have : FiniteDimensional K V := b.equivFun.symm.finiteDimensional
  rw [cost, dite_eq_left this]
  let a := Module.finBasis K V
  let b' := b.reindex (b.indexEquiv a)
  have e v : logDet v (g v) b = logDet v (g v) a + log (abv v (a.det b')) :=
    (logDet_reindex ..).symm.trans ((hg.isGauge v).logDet_change a b')
  simp_rw [e]
  rw [mean_add (hg.light_logDet a) (Laws.light_log _), product_formula, add_zero]

theorem hasMean_logDet (b : Basis ι K V) :
    HasMean (fun v => logDet v (g v) b) (cost g) :=
  ⟨hg.light_logDet b, (hg.cost_eq b).symm⟩

omit [DecidableEq ι] in
theorem cost_le_sum_height (b : Basis ι K V) : cost g ≤ ∑ i, height g (b i) :=
  (hg.hasMean_logDet b).le (hasMean_sum (fun i _ => hg.hasMean_height (b i)))
    (fun v => (hg.isGauge v).logDet_le_sum b)

end Good

/-! ## Zero and rank one -/

theorem logDet_subsingleton [Subsingleton V] (v : P) (g : V → ℝ) (b : Basis ι K V) :
    logDet v g b = 0 := by
  have : IsEmpty ι := ⟨fun i => b.ne_zero i (Subsingleton.elim ..)⟩
  have : Nonempty (Basis ι K V) := ⟨b⟩
  simp [logDet, frameCost]

theorem cost_subsingleton [Laws P] [Subsingleton V] (g : P → V → ℝ) : cost g = 0 := by
  simp [cost, logDet_subsingleton, mean_zero]

theorem IsGauge.logDet_line [Unique ι] {g : V → ℝ} (hg : IsGauge v g) (b : Basis ι K V) :
    logDet v g b = log (g (b default)) := by
  have : Nonempty (Basis ι K V) := ⟨b⟩
  refine (iInf_congr (fun a => ?_)).trans ciInf_const
  have he := b.sum_repr (a default)
  have he' : (b.det a) • b default = a default := by
    rw [Basis.det_apply, Matrix.det_unique, Basis.toMatrix_apply]
    rwa [Fintype.sum_unique] at he
  unfold frameCost
  rw [Fintype.sum_unique, ← he', hg.smul, log_mul (det_pos ..).ne' (hg.pos (b.ne_zero _)).ne']
  ring

theorem Good.cost_line [Laws P] {g : P → V → ℝ} (hg : Good g) (hr : finrank K V = 1)
    {x : V} (hx : x ≠ 0) : cost g = height g x := by
  have : FiniteDimensional K V := .of_finrank_pos (by rw [hr]; decide)
  let b := Module.finBasisOfFinrankEq K V hr
  have h := b.sum_repr x
  rw [Fintype.sum_unique] at h
  have hne : b.repr x default ≠ 0 := by
    intro hn
    rw [hn, zero_smul] at h
    exact hx h.symm
  conv_rhs => rw [← h]
  rw [hg.height_smul hne, hg.cost_eq b]
  simp_rw [fun v => (hg.isGauge v).logDet_line b]
  rfl

/-! ## The standard sup gauge -/

theorem logDet_sup_le_zero (v : P) :
    logDet v (sup v) (Pi.basisFun K ι) ≤ 0 :=
  (isGauge_sup v).logDet_le_zero _ (fun _ => by simp)

/-! ## Pivoting -/

open Function (update)

theorem det_update (a : Basis ι K V) (i) (x) :
    a.det (update (⇑a) i x) = a.repr x i := by
  rw [Basis.det_apply, Basis.toMatrix_update, ← Matrix.cramer_apply]
  simp [Matrix.cramer_one]

theorem exists_basis_det (b : Basis ι K V) {x : ι → V} (h : b.det x ≠ 0) :
    ∃ a : Basis ι K V, ⇑a = x :=
  let h' := b.is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr h)
  ⟨_, Basis.coe_mk h'.1 h'.2.ge⟩

theorem frameCost_perm (v : P) (g : V → ℝ) (b a : Basis ι K V) (e : ι ≃ ι) :
    frameCost v g b (a.reindex e) = frameCost v g b a := by
  unfold frameCost
  rw [Basis.coe_reindex, AlternatingMap.map_perm _ _ e.symm,
    AbsoluteValue.map_units_int_smul]
  exact congrArg (· - _) (e.symm.sum_comp (fun i => log (g (a i))))

theorem frame_update (v : P) (g : V → ℝ) (b a : Basis ι K V)
    {i} {x} (h : a.repr x i ≠ 0) :
    ∃ a' : Basis ι K V, ⇑a' = update (⇑a) i x ∧
      frameCost v g b a' = frameCost v g b a +
        (log (g x) - (log (abv v (a.repr x i)) + log (g (a i)))) := by
  obtain ⟨a', he⟩ := exists_basis_det (x := update (⇑a) i x) a (by rwa [det_update])
  refine ⟨a', he, ?_⟩
  rw [frameCost_change v g a b a', frameCost_change v g a b a,
    frameCost_self, frameCost, he, det_update]
  have e :
      (∑ j, log (g (update (⇑a) i x j))) - (∑ j, log (g (a j))) =
        log (g x) - log (g (a i)) := by
    rw [← Finset.sum_sub_distrib, Fintype.sum_eq_single i, Function.update_self]
    intro j hj
    rw [Function.update_of_ne hj, sub_self]
  linear_combination e

namespace IsGauge

variable {g : V → ℝ} (hg : IsGauge v g)
include hg

/-- Pivoting with controlled cost. -/
theorem exists_exchange (b a : Basis ι K V) {x : V} (hx : x ≠ 0) :
    ∃ i, a.repr x i ≠ 0 ∧ ∃ a' : Basis ι K V,
      ⇑a' = update (⇑a) i x ∧
      frameCost v g b a' ≤ frameCost v g b a + arch v (log (finrank K V)) := by
  have : Nonempty ι := by
    by_contra! h
    exact hx (by simpa using (a.sum_repr x).symm)
  obtain ⟨i, hi⟩ := Finite.exists_max (fun i => abv v (a.repr x i) * g (a i))
  have h := hg.le_of_basis a (mul_nonneg ((abv v).nonneg _) (hg.nonneg _)) hi
  have hd : a.repr x i ≠ 0 := by
    intro he
    rw [he, map_zero, zero_mul, mul_zero] at h
    exact (hg.pos hx).not_ge h
  obtain ⟨a', he, e⟩ := frame_update v g b a hd
  refine ⟨i, hd, a', he, ?_⟩
  have hl := log_le_of_le_exp_mul (hg.pos hx) h
  rw [log_mul ((abv v).pos hd).ne' (hg.pos (a.ne_zero _)).ne'] at hl
  rw [e]
  linear_combination hl

end IsGauge

end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Arith_Gauge_Operations
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Quotient, dual and tensor gauges
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Gauge

open Real
open Module (Basis finrank)
open scoped Classical TensorProduct

variable {P K : Type*} [Field K] [System P K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {v : P}

open Function (Surjective)

/-! ## Quotient -/

section

variable {p : V →ₗ[K] W} {g : V → ℝ}

theorem le_quotient (hp : Surjective p) {y : W} {c : ℝ}
    (h : ∀ x, p x = y → c ≤ g x) : c ≤ quotient g p y :=
  le_csInf (Set.Nonempty.image _ (hp y)) (by rintro _ ⟨x, hx, rfl⟩; exact h x hx)

theorem le_mul_quotient (hp : Surjective p) {y : W} {c t : ℝ} (hc : 0 ≤ c)
    (h : ∀ x, p x = y → t ≤ c * g x) : t ≤ c * quotient g p y := by
  rcases hc.eq_or_lt with rfl | hc
  · obtain ⟨x, hx⟩ := hp y
    simpa using h x hx
  rw [← div_le_iff₀' hc]
  exact le_quotient hp (fun x hx => (div_le_iff₀' hc).mpr (h x hx))

theorem exists_lift_lt (hp : Surjective p) {y : W} {c : ℝ}
    (h : quotient g p y < c) : ∃ x, p x = y ∧ g x < c := by
  by_contra! hn
  exact h.not_ge (le_quotient hp hn)

namespace IsSeminorm

variable (hg : IsSeminorm v g)
include hg

theorem quotient_le (p : V →ₗ[K] W) (x) : _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.quotient g p (p x) ≤ g x :=
  csInf_le ⟨0, by rintro _ ⟨z, -, rfl⟩; exact hg.nonneg _⟩ ⟨x, rfl, rfl⟩

theorem quotient (hp : Surjective p) : IsSeminorm v (quotient g p) := by
  let q := Gauge.quotient g p
  have h0 (y) : 0 ≤ q y := le_quotient hp (fun _ _ => hg.nonneg _)
  show IsSeminorm v q
  refine ⟨h0, fun y z => ?_, fun a y => ?_, fun hv y z => ?_⟩
  · rw [← sub_le_iff_le_add]
    refine le_quotient hp ?_
    rintro x rfl
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
    refine le_quotient hp ?_
    rintro w rfl
    rw [sub_le_iff_le_add', ← map_add]
    exact (hg.quotient_le p _).trans (hg.add_le ..)
  · have H (a : K) (y : W) : q (a • y) ≤ abv v a * q y := by
      apply le_mul_quotient hp ((abv v).nonneg _)
      rintro x rfl
      rw [← map_smul, ← hg.smul]
      exact hg.quotient_le ..
    apply le_antisymm (H ..)
    by_cases ha : a = 0
    · rw [ha, _root_.map_zero, zero_mul]; exact h0 _
    have h := H a⁻¹ (a • y)
    rw [inv_smul_smul₀ ha, map_inv₀, ← div_eq_inv_mul] at h
    exact (le_div_iff₀' ((abv v).pos ha)).mp h
  · by_contra h
    obtain ⟨h₁, h₂⟩ := max_lt_iff.mp (lt_of_not_ge h)
    obtain ⟨x, rfl, hx⟩ := exists_lift_lt hp h₁
    obtain ⟨w, rfl, hw⟩ := exists_lift_lt hp h₂
    exact (lt_irrefl _) (((hg.quotient_le p (x + w)).trans (hg.nonarch hv _ _)).trans_lt
      (by rw [map_add]; exact max_lt hx hw))

end IsSeminorm

theorem IsGauge.quotient (hg : IsGauge v g) (hp : Surjective p) :
    IsGauge v (quotient g p) := by
  refine ⟨hg.toIsSeminorm.quotient hp, fun f => ?_⟩
  obtain ⟨c, hc⟩ := hg.bound_exp (f.comp p)
  refine ⟨exp c, fun y => le_mul_quotient hp (exp_pos _).le ?_⟩
  rintro x rfl
  exact hc x

theorem Good.quotient {g : P → V → ℝ} (hg : Good g) (hp : Surjective p) :
    Good (fun v => quotient (g v) p) := by
  refine ⟨fun v => (hg.seminorm v).quotient hp, fun y => ?_, fun f => ?_⟩
  · obtain ⟨x, rfl⟩ := hp y
    obtain ⟨E, hE, h⟩ := hg.upper x
    exact ⟨E, hE, fun v => ((hg.seminorm v).quotient_le p _).trans (h v)⟩
  · obtain ⟨E, hE, h⟩ := hg.lower (f.comp p)
    refine ⟨E, hE, fun v y => le_mul_quotient hp (exp_pos _).le ?_⟩
    rintro x rfl
    exact h v x

end

/-! ## Dual -/

/-! ## Tensor seminorm -/

/-! ## Contractions -/

/-! ## Descent to a tensor of quotients -/

end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Arith_Gauge_Exact
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Cost and exact sequences

For induced gauges (restriction and quotient), the cost of the middle term
is at most the sum of costs, and conversely up to a dimension loss at infinity
(affecting only the archimedean places). The latter uses a pivot exchange argument.

Applications include the `Detect` lower bound and its stability under tensor product.

We also prove the cost formulas for tensor product, dual and copies.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Gauge

open Real
open Module (Basis finrank)
open scoped Classical TensorProduct

variable {P K : Type*} [Field K] [System P K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

open Function (Exact Injective Surjective)

variable {U : Type*} [AddCommGroup U] [Module K U] {ι κ : Type*} {v : P}

section
variable {i : U →ₗ[K] V} {p : V →ₗ[K] W}

/-! ## Compatible determinants -/

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem exists_compatibleDet (hi : Injective i) (hp : Surjective p) (hip : Exact i p)
    (b : Basis ι K U) (c : Basis κ K W) : ∃ d, CompatibleDet i p b c d := by
  obtain ⟨s, hs⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  obtain ⟨e, rfl, rfl⟩ := hip.splitInjectiveEquiv hp ⟨s,hs⟩
  refine ⟨(b.prod c).map e.symm, fun x y => ?_⟩
  rw [Basis.det_apply, Basis.det_apply, Basis.det_apply,
    ← Matrix.det_fromBlocks_zero₂₁ _ (b.toMatrix (fun j => (e (y j)).1))]
  congr 1
  ext (j|j) (k|k) <;> simp [Basis.toMatrix_apply, Basis.map_repr]

/-! ## Upper bound -/

variable {b : Basis ι K U} {c : Basis κ K W} {d : Basis (ι ⊕ κ) K V} {g : V → ℝ}

/-! ## Lower bound -/

private theorem IsGauge.adapt (hg : IsGauge v g) (hi : Injective i) (b : Basis ι K U)
    (d e : Basis (ι ⊕ κ) K V) (s : Finset ι) :
    ∃ A : Basis (ι ⊕ κ) K V, (∀ j ∈ s, A (.inl j) ∈ Set.range i) ∧
      frameCost v g d A ≤ frameCost v g d e + s.card * arch v (log (finrank K V)) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨e, by simp, by simp⟩
  | insert j s hj ih =>
    obtain ⟨A, hA, hc⟩ := ih
    let f : U →ₗ[K] (s → K) := LinearMap.pi fun k => (A.coord (.inl k)).comp i
    have := b.equivFun.symm.finiteDimensional
    have hf : LinearMap.ker f ≠ ⊥ := by
      apply LinearMap.ker_ne_bot_of_finrank_lt
      rw [Module.finrank_pi, Fintype.card_coe, Module.finrank_eq_card_basis b]
      exact Finset.card_lt_univ_of_notMem hj
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hf
    obtain ⟨l, hl, a, ha, hca⟩ := hg.exists_exchange d A (x := i x) ((map_ne_zero_iff i hi).mpr hx0)
    refine ⟨a.reindex (Equiv.swap (.inl j) l), ?_, ?_⟩
    · intro k hk
      rw [Basis.reindex_apply, Equiv.symm_swap, ha]
      rcases Finset.mem_insert.mp hk with rfl | hk
      · rw [Equiv.swap_apply_left, Function.update_self]
        exact Set.mem_range_self _
      · have hkl : Sum.inl k ≠ l := by
          rintro rfl
          exact hl (congrFun (LinearMap.mem_ker.mp hx) ⟨k, hk⟩)
        have hkj : k ≠ j := fun he => hj (he ▸ hk)
        rw [Equiv.swap_apply_of_ne_of_ne (by simpa) hkl, Function.update_of_ne hkl]
        exact hA k hk
    · rw [frameCost_perm, Finset.card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one]
      linear_combination hc + hca

theorem IsGauge.le_logDet_exact (hg : IsGauge v g)
    (h : CompatibleDet i p b c d) (hi : Injective i) (hp : Surjective p) :
    logDet v (fun x => g (i x)) b + logDet v (Gauge.quotient g p) c
      ≤ logDet v g d + finrank K U * arch v (log (finrank K V)) := by
  rw [← sub_le_iff_le_add, Module.finrank_eq_card_basis b]
  refine le_logDet fun e => sub_le_iff_le_add.mpr ?_
  obtain ⟨A, hA, he⟩ := hg.adapt hi b d e Finset.univ
  rw [Finset.card_univ] at he
  apply le_trans _ he
  choose x hx using fun j => hA j (Finset.mem_univ j)
  let y := fun j => A (.inr j)
  have hd := h x y
  rw [show Sum.elim (i ∘ x) y = ⇑A from funext <| Sum.forall.mpr ⟨hx, fun _ => rfl⟩] at hd
  have hn := (d.isUnit_det A).ne_zero
  rw [hd, mul_ne_zero_iff] at hn
  obtain ⟨a, rfl⟩ := exists_basis_det b hn.1
  obtain ⟨a', ha⟩ := exists_basis_det c hn.2
  have hq := hg.quotient hp
  apply (add_le_add ((hg.comp hi).logDet_le_frameCost b a) (hq.logDet_le_frameCost c a')).trans
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
    show log (Gauge.quotient g p (a' j)) ≤ log (g (A (.inr j))) from
      Real.log_le_log (hq.pos (a'.ne_zero j)) (by rw [ha]; exact hg.quotient_le p _))
  unfold frameCost
  rw [hd, ← ha, map_mul, log_mul (det_pos ..).ne' (det_pos ..).ne', Fintype.sum_sum_type]
  simp only [hx]
  linear_combination hs

end

/-! ## Global estimates -/

namespace Good

variable [Laws P] [FiniteDimensional K V] {i : U →ₗ[K] V} {p : V →ₗ[K] W}
variable {g : P → V → ℝ} (hg : Good g)
include hg

theorem le_cost_exact (hi : Injective i) (hp : Surjective p) (hip : Exact i p) :
    cost (fun v x => g v (i x)) + cost (fun v => Gauge.quotient (g v) p)
      ≤ cost g + finrank K U * log (finrank K V) := by
  have := FiniteDimensional.of_injective i hi
  have := FiniteDimensional.of_surjective p hp
  obtain ⟨d, hd⟩ := exists_compatibleDet hi hp hip (Module.finBasis K U) (Module.finBasis K W)
  exact (((hg.comp hi).hasMean_logDet _).add ((hg.quotient hp).hasMean_logDet _)).le
    ((hg.hasMean_logDet d).add ((hasMean_arch _).const_mul _))
    (fun v => (hg.isGauge v).le_logDet_exact hd hi hp)

theorem le_cost_submodule_quotient (S : Submodule K V) :
    cost (fun v (x : S) => g v x) + cost (fun v => Gauge.quotient (g v) S.mkQ)
      ≤ cost g + finrank K S * log (finrank K V) :=
  hg.le_cost_exact (i := S.subtype) (p := S.mkQ) S.subtype_injective S.mkQ_surjective
    (LinearMap.exact_subtype_mkQ S)

end Good

/-! ## Detection -/

/-! ## Tensor detection -/

/-! ## Tensor and related cost formulas -/

end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Arith_Place_Defs
attribute [-instance] _root_.OAI.NumberTheory.Beal.ScaledModel.countablyIncomplete _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCountablePlace _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Places of a number field

Common API for all six papers.

* `Place K` consisting of either an `InfinitePlace K` or a `FinPlace K`
  (= a height-one prime); `PPlace K p` for the latter with fixed `p`.
* `Place.abv`, normalized so as to extend the usual absolute values on ℚ;
  `Place.weight` the corresponding weight in the absolute height (local
  degree over global degree).
* `Place.Completion` wraps the completion at `abv`. Use `algebraMap` for the
  embedding (`norm_algebraMap`).
-/

section
noncomputable section

-- APIs intended for uniform use over number fields


open NumberField IsDedekindDomain
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Arith

variable (K : Type*) [Field K] [NumberField K]

variable {K}
variable {L : Type*} [Field L] [NumberField L]

variable {p : ℕ}

namespace Place

variable (v : Place K)

lemma deg_pos : 0 < v.deg := by
  cases v with
  | inf _ => exact InfinitePlace.mult_pos
  | fin w => exact w.deg_pos

lemma weight_pos : 0 < v.weight := by
  rw [weight]
  have := v.deg_pos
  have : 0 < Module.finrank ℚ K := Module.finrank_pos
  positivity

end Place

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Arith_Gauge_NF
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCountablePlace _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Gauges over number fields

* `Place K` as a Gauge system.
* Interface (`MinkowskiLaws`) for adelic minima and counts.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Gauge

open Real
open Module (Basis finrank)
open scoped Classical

universe u v

variable {K : Type u} [Field K] [NumberField K]

theorem mean_place (f : Place K → ℝ) :
    mean f = ∑ᶠ w, w.weight * f w := rfl

variable {V : Type v}

variable [AddCommGroup V] [Module K V]

variable (K)

theorem spanLoss_nonneg : 0 ≤ spanLoss K := le_max_left ..

end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Arith_Place_Value
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ScaledModel.countablyIncomplete _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.freq_zero _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.exact_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.unitDet_std _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.cp_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.cp_one _root_.OAI.NumberTheory.Beal.ScaledModel.cp_zero _root_.OAI.NumberTheory.Beal.ScaledModel.red_emb _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.Weighted.mem_overPrimes _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero _root_.OAI.NumberTheory.Transcendence.Arith.Emb.place_abv _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.abv_ofHom _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_ringEquivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivComplex_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_equivComplex _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Beal.Jets.Fontaine.v_abv
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Place absolute values

* Relate normalized absolute values to Mathlib valuations; formula for the
  value on the residue characteristic.
* Characterize finite-place absolute values by ultrametricity and normalization.
* Pullback, uniqueness, integral elements, finite support.
-/

section
noncomputable section


open NumberField
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Arith

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

open IsDedekindDomain WithZero
open scoped NNReal
variable {p : ℕ}

namespace FinPlace

variable (v : FinPlace K)

lemma abv_eq_step {x : K} (hx : x ≠ 0) :
    v.abv x = v.step ^ log (v.valuation K x) := by
  rw [abv_eq_val, ← valToReal_exp, exp_log (by simpa)]

lemma abv_le_step_zpow_iff (x : K) (n : ℤ) :
    v.abv x ≤ v.step ^ n ↔ v.valuation K x ≤ exp n := by
  rw [abv_eq_val, ← valToReal_exp, v.valToReal_strictMono.le_iff_le]

lemma exists_abv_eq_step_zpow (n : ℤ) : ∃ x, v.abv x = v.step ^ n := by
  simp_rw [abv_eq_step_zpow_iff]
  exact v.valuation_surjective K _

lemma mem_pow_iff (x : 𝓞 K) (n : ℕ) :
    x ∈ v.asIdeal ^ n ↔ v.abv (x:K) ≤ v.step ^ (-(n:ℤ)) := by
  rw [abv_le_step_zpow_iff, RingOfIntegers.coe_eq_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, v.intValuation_le_pow_iff_mem]

lemma isIntegral_iff (x : K) :
    IsIntegral ℤ x ↔ ∀ v : FinPlace K, v.abv x ≤ 1 := by
  refine ⟨fun h v => v.abv_le_one ⟨x,h⟩, ?_⟩
  intro h
  have hval : ∀ v : FinPlace K, v.valuation K x ≤ 1 := fun v => (v.abv_le_one_iff x).mp (h v)
  obtain ⟨y, rfl⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K x hval
  exact y.property

end FinPlace

namespace Place

variable (v : Place K)

lemma not_isEquiv_fin_inf (w : FinPlace K) (z : InfinitePlace K) :
    ¬w.abv.IsEquiv z.val := by
  intro h
  have hp : z w.resPrime.val < 1 := h.lt_one_iff.mp w.abv_resPrime_lt_one
  rw [InfinitePlace.map_natCast] at hp
  exact hp.not_ge (by exact_mod_cast w.resPrime.property.one_lt.le)

lemma isEquiv_iff_eq (w : Place K) : v.abv.IsEquiv w.abv ↔ v = w := by
  refine ⟨fun h => ?_, by rintro rfl; exact AbsoluteValue.IsEquiv.rfl⟩
  cases v <;> cases w
  · exact congrArg inf (InfinitePlace.eq_iff_isEquiv.mpr h)
  · exact False.elim (not_isEquiv_fin_inf _ _ h.symm)
  · exact False.elim (not_isEquiv_fin_inf _ _ h)
  · exact congrArg fin (FinPlace.eq_of_equiv h)

open Filter

lemma hasFiniteMulSupport {x : K} (hx : x ≠ 0) :
    Function.HasFiniteMulSupport (fun v : Place K => v.abv x) :=
  eventually_cofinite.mp (eventually_one hx)

lemma eventually_le_one (x : K) :
    ∀ᶠ v : Place K in cofinite, v.abv x ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  exact (eventually_one hx).mono fun _ h => h.le

lemma eventually_log (x : K) :
    ∀ᶠ v : Place K in cofinite, Real.log (v.abv x) = 0 := by
  by_cases hx : x = 0
  · simp [hx]
  filter_upwards [eventually_one hx] with v hv
  rw [hv, Real.log_one]

lemma hasFiniteSupport_log (x : K) :
    Function.HasFiniteSupport (fun v : Place K => Real.log (v.abv x)) :=
  eventually_cofinite.mp (eventually_log x)

end Place

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Arith_Place_Padic
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.Eisenstein.instEuclideanDomain _root_.OAI.NumberTheory.Beal.ScaledModel.countablyIncomplete _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.freq_zero _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.exact_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.unitDet_std _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.cp_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.cp_one _root_.OAI.NumberTheory.Beal.ScaledModel.cp_zero _root_.OAI.NumberTheory.Beal.ScaledModel.red_emb _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.Weighted.mem_overPrimes _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Beal.Jets.Fontaine.v_abv
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite places, embeddings and completions

* `PPlace.ofHom` for an embedding into any ultrametric field over ℚ_p.
* Normed ℚ_p-algebra and finite dimensionality.
* Local-global correspondence of embeddings.
* `PPlace.finrank` and `PPlace.card_fiber` both giving the degree `e f`,
  proved by applying the norm to a generator of a principal power of a
  prime ideal.
-/

section
noncomputable section


open NumberField
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Arith

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

namespace FinPlace

open scoped nonZeroDivisors

theorem exists_common_principal_pow (K : Type*) [Field K] [NumberField K] :
    ∃ n : ℕ, 0 < n ∧ ∀ w : FinPlace K, ∃ x : 𝓞 K, Ideal.span {x} = w.asIdeal ^ n := by
  let : Fintype (ClassGroup (𝓞 K)) :=
    ClassGroup.fintypeOfAdmissibleOfFinite ℚ K AbsoluteValue.absIsAdmissible
  let n := Fintype.card (ClassGroup (𝓞 K))
  refine ⟨n, Fintype.card_pos, fun w => ?_⟩
  let I : (Ideal (𝓞 K))⁰ := ⟨w.asIdeal, mem_nonZeroDivisors_of_ne_zero w.ne_bot⟩
  have : Submodule.IsPrincipal (w.asIdeal ^ n) := by
    apply (ClassGroup.mk0_eq_one_iff (I ^ n).property).mp
    change ClassGroup.mk0 (I ^ n) = 1
    rw [map_pow]
    exact pow_card_eq_one
  obtain ⟨x,h⟩ := Submodule.IsPrincipal.principal (w.asIdeal ^ n)
  exact ⟨x,h.symm⟩

open IsDedekindDomain

lemma abv_of_span_eq_pow (v : FinPlace K) {x : 𝓞 K} {n : ℕ}
    (h : Ideal.span {x} = v.asIdeal ^ n) :
    v.abv x = (v.step ^ n)⁻¹ := by
  have hx : x ≠ 0 :=
    mt Ideal.span_singleton_eq_bot.mpr (h.symm ▸ pow_ne_zero _ v.ne_bot)
  rw [← zpow_natCast, ← zpow_neg, abv_eq_step_zpow_iff, RingOfIntegers.coe_eq_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, v.intValuation_eq_exp_neg_multiplicity hx,
    h, multiplicity_pow_self v.ne_bot v.irreducible.not_isUnit]

lemma abv_of_span_eq_pow_ne {v w : FinPlace K} {x : 𝓞 K} {n : ℕ}
    (h : Ideal.span {x} = v.asIdeal ^ n) (hw : w ≠ v) :
    w.abv x = 1 := by
  rw [abv_eq_one_iff, ← Ideal.span_singleton_le_iff_mem, h]
  exact fun hle => hw.symm (HeightOneSpectrum.ext
    (v.isMaximal.eq_of_le w.isPrime.ne_top (Ideal.IsPrime.le_of_pow_le hle)))

end FinPlace

namespace PPlace

variable {p : ℕ} [Fact p.Prime] (v : PPlace K p)

lemma card_fiber (F : Type*) [NormedField F] [NormedAlgebra ℚ_[p] F]
    [IsUltrametricDist F] [IsAlgClosed F] :
    Nat.card {σ : K →+* F // ofHom p σ = v} = v.val.deg := by
  have : CharZero F :=
    (RingHom.charZero_iff (algebraMap ℚ_[p] F).injective).mp inferInstance
  obtain ⟨n, hn, h⟩ := FinPlace.exists_common_principal_pow K
  obtain ⟨x, hx⟩ := h v.val
  have hp : ‖(p : F)‖ = (p : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p] F), norm_algebraMap', Padic.norm_p]
  have hq : ‖(v.val.asIdeal.absNorm : F)‖ = (v.val.asIdeal.absNorm : ℝ)⁻¹ := by
    rw [v.val.absNorm_eq, v.property, Nat.cast_pow, Nat.cast_pow, norm_pow, hp, inv_pow]
  have hz (z : ℤ) : ‖(z : F)‖ = ‖(z.natAbs : F)‖ := by
    rcases Int.natAbs_eq z with h | h
    · exact congrArg norm (by conv => lhs; rw [h, Int.cast_natCast])
    · calc ‖(z : F)‖ = ‖-(z.natAbs : F)‖ := congrArg norm (by
              conv => lhs; rw [h, Int.cast_neg, Int.cast_natCast])
           _ = _ := norm_neg _
  rw [Nat.card_eq_fintype_card]
  refine (pow_right_strictAnti₀ (a := v.val.abv x) ?_ ?_).injective ?_
  · rw [v.val.abv_of_span_eq_pow hx]
    exact inv_pos.mpr (pow_pos v.val.step_pos n)
  · rw [v.val.abv_of_span_eq_pow hx]
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ v.val.one_lt_step hn.ne')
  calc
    _ = ∏ _ : {σ : K →+* F // ofHom p σ = v}, v.val.abv x := by simp
    _ = ∏ σ : K →+* F, ‖σ x‖ := by
      rw [← Fintype.prod_subtype_mul_prod_subtype (fun σ => ofHom p σ = v)]
      have h1 (σ : {σ : K →+* F // ofHom p σ = v}) : ‖σ.val x‖ = v.val.abv x :=
        (ofHom_eq_iff _ _).mp σ.property x
      have h2 (σ : {σ : K →+* F // ¬ofHom p σ = v}) : ‖σ.val x‖ = 1 := by
        rw [← abv_ofHom p]
        exact FinPlace.abv_of_span_eq_pow_ne hx fun h => σ.property (Subtype.ext h)
      simp_rw [h1, h2, Finset.prod_const_one, mul_one]
    _ = ‖algebraMap ℚ F (Algebra.norm ℚ (x:K))‖ := by
      rw [Algebra.norm_eq_prod_embeddings, norm_prod,
        ← Equiv.prod_comp (RingHom.equivRatAlgHom K F)]
      rfl
    _ = _ := by
      rw [← Algebra.coe_norm_int, map_intCast, hz, ← Ideal.absNorm_span_singleton, hx, map_pow,
        Nat.cast_pow, norm_pow, hq, v.val.abv_of_span_eq_pow hx, inv_pow, inv_pow,
        ← v.val.step_pow_deg, ← pow_mul, ← pow_mul, mul_comm]

end PPlace

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Arith_Place_Product
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Beal.ScaledModel.countablyIncomplete _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_ringEquivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivComplex_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_equivComplex _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap_real
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Sums over places

* `Place.product_formula` in additive form with weights (for absolute heights).
* `Emb.place` and counting embeddings.
* Invariance of weighted sums under extension of the field.
* Identifying weighted sums with the adelic mean.
-/

section
noncomputable section


open NumberField
open scoped Classical BigOperators

namespace OAI.NumberTheory.Transcendence.Arith

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

namespace Place

omit [NumberField K] in
lemma inf_injective : Function.Injective (inf (K := K)) := fun _ _ => inf.inj
omit [NumberField K] in
lemma fin_injective : Function.Injective (fin (K := K)) := fun _ _ => fin.inj

@[to_additive]
lemma finprod_split {M : Type*} [CommMonoid M] {f : Place K → M}
    (hf : Function.HasFiniteMulSupport f) :
    ∏ᶠ v, f v = (∏ w : InfinitePlace K, f (inf w)) * ∏ᶠ w : FinPlace K, f (fin w) := by
  have he : Set.range (inf (K := K)) ∪ Set.range fin = Set.univ := by
    apply Set.eq_univ_of_forall
    rintro (_ | _)
    · exact Or.inl ⟨_,rfl⟩
    · exact Or.inr ⟨_,rfl⟩
  have hd : Disjoint (Set.range (inf (K := K))) (Set.range fin) := by
    rw [Set.disjoint_left]
    rintro _ ⟨w,rfl⟩ ⟨u,h⟩
    cases h
  rw [← finprod_mem_univ f, ← he, finprod_mem_union' hd (hf.inter_of_right _)
    (hf.inter_of_right _), finprod_mem_range inf_injective, finprod_mem_range fin_injective,
    finprod_eq_prod_of_fintype]

lemma finprod_abv_pow_deg {x : K} (hx : x ≠ 0) :
    ∏ᶠ v : Place K, v.abv x ^ v.deg = 1 := by
  have h : Function.HasFiniteMulSupport (fun v : Place K => v.abv x ^ v.deg) := by
    refine (hasFiniteMulSupport hx).subset ?_
    exact fun v hv (e : v.abv x = 1) => hv (by change v.abv x ^ _ = _; rw [e, one_pow])
  have hf : (∏ᶠ v : FinPlace K, v.mathlib x) = ∏ᶠ v : FinitePlace K, v x :=
    finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm (f := fun v => v x)
  rw [finprod_split h]
  simp_rw [abv_fin, deg_fin, FinPlace.abv_pow_deg]
  rw [hf]
  exact prod_abs_eq_one hx

lemma product_formula (x : K) :
    ∑ᶠ v : Place K, v.weight * Real.log (v.abv x) = 0 := by
  by_cases hx : x = 0
  · simp [hx]
  have h := congrArg Real.log (finprod_abv_pow_deg hx)
  rw [Real.log_one, Real.log_finprod (fun v => pow_pos (v.abv.pos hx) _)] at h
  calc
    _ = (∑ᶠ v : Place K, Real.log (v.abv x ^ v.deg)) *
        (Module.finrank ℚ K : ℝ)⁻¹ := by
          rw [finsum_mul]
          refine finsum_congr fun v => ?_
          rw [weight, Real.log_pow]
          ring
    _ = 0 := by rw [h, zero_mul]

end Place

open Function

section
variable {α β M : Type*} [DecidableEq β] [AddCommMonoid M]
variable (p : α → β) {f : α → M}

lemma finsum_fiber (hf : HasFiniteSupport f) :
    ∑ᶠ b, ∑ᶠ a, (if p a = b then f a else 0) = ∑ᶠ a, f a := by
  rw [finsum_eq_sum f hf, ← finsum_sum_filter p]
  refine finsum_congr fun b => ?_
  rw [Finset.sum_filter]
  apply finsum_eq_sum_of_support_subset
  intro a h
  change (if p a = b then f a else 0) ≠ 0 at h
  exact (Set.Finite.mem_toFinset hf).mpr (fun h0 => h (by simp [h0]))

lemma hasSum_finsum [TopologicalSpace M] (hf : HasFiniteSupport f) :
    HasSum f (∑ᶠ a, f a) := by
  rw [finsum_eq_sum f hf]
  apply hasSum_sum_of_ne_finset_zero
  intro b h
  exact notMem_support.mp (fun hb => h ((Set.Finite.mem_toFinset hf).mpr hb))

end

namespace Emb

attribute [local instance] primes_fact

lemma card_place_fiber (v : Place K) :
    Nat.card {σ : K →+* closureAt v.base // place ⟨v.base,σ⟩ = v} = v.deg := by
  cases v with
  | inf w =>
    have h : Nat.card {σ : K →+* ℂ // InfinitePlace.mk σ = w} = w.mult := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      exact w.card_filter_mk_eq
    exact (Nat.card_congr (Equiv.subtypeEquivRight fun σ => Place.inf.injEq _ _ |>.to_iff)).trans h
  | fin w =>
    let u : PPlace K w.resPrime.val := ⟨w,rfl⟩
    refine Eq.trans ?_ (u.card_fiber (PadicAlgCl w.resPrime.val))
    refine Nat.card_congr (Equiv.subtypeEquivRight fun σ => ?_)
    rw [Subtype.ext_iff]
    exact (Place.fin.injEq _ _).to_iff

lemma expect_place (b : Option Nat.Primes) (f : Place K → ℝ) :
    (𝔼 σ : K →+* closureAt b, f (place ⟨b,σ⟩)) =
      ∑ᶠ v : Place K, if v.base = b then v.weight * f v else 0 := by
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, NumberField.Embeddings.card,
    div_eq_mul_inv, ← finsum_sum_filter (fun σ => place ⟨b,σ⟩), finsum_mul]
  refine finsum_congr fun v => ?_
  split
  · rename_i h
    subst b
    have h := card_place_fiber v
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
    rw [Finset.sum_congr rfl (g := fun _ => f v), Finset.sum_const, h, nsmul_eq_mul,
      Place.weight]
    · ring
    · intro σ hσ
      rw [(Finset.mem_filter.mp hσ).2]
  · rename_i h
    rw [Finset.sum_eq_zero, zero_mul]
    intro σ hσ
    exact (h ((congrArg Place.base (Finset.mem_filter.mp hσ).2.symm).trans
      (base_place _))).elim

end Emb

namespace Place

lemma sum_weight_base (K : Type*) [Field K] [NumberField K] (b : Option Nat.Primes) :
    (∑ᶠ v : Place K, if v.base = b then v.weight else 0) = 1 := by
  simpa [Finset.expect_const] using (Emb.expect_place b (fun _ : Place K => 1)).symm

lemma base_surjective : Surjective (base (K := K)) := by
  intro b
  by_contra! h
  simpa [h] using sum_weight_base K b

lemma hasFiniteSupport_base {M : Type*} [Zero M] {f : Option Nat.Primes → M}
    (hf : HasFiniteSupport f) : HasFiniteSupport (fun v : Place K => f v.base) :=
  hf.preimage' fun b _ => finite_base K b

lemma weighted_base (K : Type*) [Field K] [NumberField K]
    {f : Option Nat.Primes → ℝ} (hf : HasFiniteSupport f) :
    (∑ᶠ v : Place K, v.weight * f v.base) = ∑ᶠ b, f b := by
  rw [← finsum_fiber (f := fun v : Place K => v.weight * f v.base) base
    ((hasFiniteSupport_base (K := K) hf).mul_right weight)]
  refine finsum_congr fun b => ?_
  calc _ = (∑ᶠ v : Place K, if v.base = b then v.weight else 0) * f b := by
          rw [finsum_mul]
          refine finsum_congr fun v => ?_
          change (if _ then v.weight * _ else _) = _
          split <;> simp_all
       _ = _ := by rw [sum_weight_base, one_mul]

end Place

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Arith_Gauge_NFLaws
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Beal.ScaledModel.countablyIncomplete _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.freq_zero _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.exact_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.unitDet_std _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.cp_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.cp_one _root_.OAI.NumberTheory.Beal.ScaledModel.cp_zero _root_.OAI.NumberTheory.Beal.ScaledModel.red_emb _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.Weighted.mem_overPrimes _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_ringEquivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivComplex_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_equivComplex _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Beal.Jets.Fontaine.v_abv
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Gauges and determinants over number fields: basics

* Height comparisons (also general systems).
* `Laws` for `Place K`.
* Gauges good off a finite set.
* Computing determinant norms via tests in the completion.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Gauge

open Real
open Module (Basis finrank)
open scoped Classical TensorProduct

variable {P K : Type*} [Field K] [System P K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-! ## The mean -/

open Filter

variable [NumberField K]

theorem light_iff_eventually {f : Place K → ℝ} :
    Light f ↔ ∀ᶠ v in cofinite, f v = 0 := Iff.rfl

theorem Light.hasFiniteSupport {f : Place K → ℝ} (hf : Light f) :
    Function.HasFiniteSupport f := hf

theorem Light.hasSum {f : Place K → ℝ} (hf : Light f) :
    HasSum (fun v => v.weight * f v) (mean f) :=
  hasSum_finsum (hf.hasFiniteSupport.mul_right _)

instance instLawsPlace : Laws (Place K) where
  light_arch c := Place.finite_isInf.subset fun v hv =>
    of_not_not fun h => hv (arch_eq_zero h c)
  light_log x := Place.hasFiniteSupport_log x
  light_of_le {f g} hg h := light_iff_eventually.mpr
    ((light_iff_eventually.mp hg).mono fun v hv =>
      abs_nonpos_iff.mp ((h v).trans_eq (by rw [hv, abs_zero])))
  light_add hf hg := hf.hasFiniteSupport.add hg.hasFiniteSupport
  light_mul c {_} hf := hf.hasFiniteSupport.mul_right (fun _ => c)
  mean_arch c := by
    rw [mean_place]
    refine Eq.trans ?_ ((congrArg (· * c) (Place.sum_weight_base K none)).trans (one_mul _))
    rw [finsum_mul]
    apply finsum_congr
    intro v
    by_cases h : v.base = none
    · rw [ite_eq_left h, arch_eq h]
    · rw [ite_eq_right h, arch_eq_zero h, mul_zero, zero_mul]
  product_formula := Place.product_formula
  mean_mono hf hg h := hasSum_le
    (fun v => mul_le_mul_of_nonneg_left (h v) v.weight_pos.le) hf.hasSum hg.hasSum
  mean_add hf hg := by
    simp only [mean_place, mul_add]
    exact finsum_add_distrib (hf.hasFiniteSupport.mul_right _) (hg.hasFiniteSupport.mul_right _)
  mean_mul c {_} _ := by
    rw [mean_place, mean_place, mul_finsum]
    exact finsum_congr fun _ => mul_left_comm ..

theorem Light.eventually {f : Place K → ℝ} (hf : Light f) :
    ∀ᶠ v in cofinite, f v = 0 := hf

theorem exists_light_of_eventually {R : Place K → ℝ → Prop}
    (h : ∀ v, ∃ c, R v c) (he : ∀ᶠ v in cofinite, R v 0) :
    ∃ E, Light E ∧ ∀ v, R v (E v) := by
  choose c hc using h
  exact ⟨fun v => if R v 0 then 0 else c v, light_iff_eventually.mpr
    (he.mono fun v hv => ite_eq_left hv), fun v => by beta_reduce; split <;> [assumption; exact hc v]⟩

/-! ## The `Good` predicate via agreement at almost all places -/

theorem good_of_eventuallyEq {g h : Place K → V → ℝ}
    (hg : ∀ v, IsGauge v (g v)) (hh : Good h) (he : g =ᶠ[cofinite] h) : Good g where
  seminorm v := (hg v).toIsSeminorm
  upper x := by
    apply exists_light_of_eventually (R := fun v c => g v x ≤ exp c)
      (fun _ => ⟨_, le_exp_log _⟩)
    obtain ⟨E, hE, hbound⟩ := hh.upper x
    filter_upwards [he, hE.eventually] with v he' hE'
    rw [he', ← hE']
    exact hbound _
  lower f := by
    apply exists_light_of_eventually (R := fun v c => ∀ x, abv v (f x) ≤ exp c * g v x)
      (fun v => (hg v).bound_exp _)
    obtain ⟨E, hE, hbound⟩ := hh.lower f
    filter_upwards [he, hE.eventually] with v he' hE'
    rw [he', ← hE']
    exact hbound _

theorem Good.eventuallyEq [FiniteDimensional K V] {g h : Place K → V → ℝ}
    (hg : Good g) (hh : Good h) : g =ᶠ[cofinite] h := by
  obtain ⟨E, hE, he⟩ := hg.bound_map hh LinearMap.id
  obtain ⟨F, hF, hf⟩ := hh.bound_map hg LinearMap.id
  filter_upwards [hE.eventually, hF.eventually] with v he' hf'
  funext x
  exact le_antisymm (by simpa [hf'] using hf v x) (by simpa [he'] using he v x)

/-! ## Tests in the completion -/

variable {ι : Type*} {v : Place K}

variable [Fintype ι] [DecidableEq ι]
variable {g : V → ℝ}

/-! ## Existence of rounding budgets -/

universe u

theorem exists_roundBudget
    (s : Set (Place K)) (hs : s.Finite) :
    ∃ E, Light E ∧ (∀ v, 0 ≤ E v) ∧
      ∀ {X : Type u} (g : Place K → X → ℝ), (∀ v x, 0 ≤ g v x) →
        (∀ v ∉ s, ¬ v.IsInf → ∀ x, ∃ a : K, v.abv a = g v x) → Rounds g E := by
  let step : Place K → ℝ
    | .inf _ => 0
    | .fin w => log w.step
  let E := s.indicator step
  have hE : Light E := hs.subset (Set.support_indicator_subset ..)
  have hEn (v) : 0 ≤ E v := by
    by_cases hv : v ∈ s
    · rw [show E v = step v from Set.indicator_of_mem hv _]
      cases v with
      | inf => exact le_rfl
      | fin w => exact log_nonneg w.one_lt_step.le
    · simp [E, hv]
  refine ⟨E, hE, hEn, fun {_} g h0 hg => ⟨hE, hEn, fun v hv x => ?_⟩⟩
  by_cases hm : v ∈ s
  · rcases (h0 v x).eq_or_lt with e | e
    · exact ⟨0, by simp [← e]⟩
    cases v with
    | inf => exact (hv rfl).elim
    | fin w =>
      rw [show E _ = log w.step from Set.indicator_of_mem hm step, exp_log w.step_pos]
      obtain ⟨n, h1, h2⟩ := exists_mem_Ico_zpow e w.one_lt_step
      obtain ⟨a, ha⟩ := w.exists_abv_eq_step_zpow (n+1)
      refine ⟨a, ?_⟩
      rw [Place.abv_fin, ha]
      refine ⟨h2.le, ?_⟩
      rw [zpow_add_one₀ w.step_pos.ne', mul_comm]
      exact mul_le_mul_of_nonneg_left h1 w.step_pos.le
  · obtain ⟨a, ha⟩ := hg v hm hv x
    exact ⟨a, by simp [ha, E, hm]⟩

omit [Fintype ι] [DecidableEq ι] in
theorem sup_mem_value [Finite ι] (v : Place K) (x : ι → K) :
    ∃ a : K, v.abv a = sup v x := by
  cases isEmpty_or_nonempty ι with
  | inl h => exact ⟨0, by simp [sup]⟩
  | inr h =>
    obtain ⟨i, hi⟩ := Finite.exists_max (fun j => v.abv (x j))
    exact ⟨x i, le_antisymm (le_sup v x i) (sup_le (v.abv.nonneg _) hi)⟩

theorem Good.eventually_mem_value [FiniteDimensional K V]
    {g : Place K → V → ℝ} (hg : Good g) :
    ∀ᶠ v in cofinite, ∀ x, ∃ a : K, v.abv a = g v x := by
  filter_upwards [hg.eventuallyEq (good_repr (Module.finBasis K V))] with v hv x
  rw [hv]
  exact sup_mem_value _ _

theorem Good.exists_rounds [FiniteDimensional K V]
    {g : Place K → V → ℝ} (hg : Good g) : ∃ E, Rounds g E := by
  obtain ⟨E, -, -, h⟩ := exists_roundBudget _ (eventually_cofinite.mp hg.eventually_mem_value)
  refine ⟨E, h g hg.nonneg (fun v hv _ => ?_)⟩
  exact of_not_not hv

end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Arith_Geometry_MinimaBasic
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Successive minima: attainment
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open Module (Basis finrank)
open scoped Classical

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
  {S : Set V} {h : V → ℝ}

lemma mem_lowSpan {x : V} {t : ℝ} (hm : x ∈ S) (hx : h x ≤ t) :
    x ∈ lowSpan K S h t :=
  Submodule.subset_span ⟨hm, hx⟩

lemma lowSpan_le {t : ℝ} {U : Submodule K V}
    (hU : ∀ x ∈ S, h x ≤ t → x ∈ U) :
    lowSpan K S h t ≤ U :=
  Submodule.span_le.mpr fun _ hx => hU _ hx.1 hx.2

lemma lowSpan_mono : Monotone (lowSpan K S h) :=
  fun _ _ h => lowSpan_le fun _ hx hy => mem_lowSpan hx (hy.trans h)

namespace DiscreteCost

variable (d : DiscreteCost K S h)
include d

lemma exists_min {T : Set V} (hs : T ⊆ S) (hT : T.Nonempty) :
    ∃ x ∈ T, ∀ y ∈ T, h x ≤ h y := by
  obtain ⟨z, hz⟩ := hT
  have hf : (h '' {x ∈ T | h x ≤ h z}).Finite :=
    (d.finite (h z)).subset (Set.image_mono fun x hx => ⟨hs hx.1, hx.2⟩)
  obtain ⟨t, ⟨x, ⟨hx, hxz⟩, rfl⟩, hmin⟩ :=
    Set.exists_min_image _ id hf ⟨_, z, ⟨hz, le_rfl⟩, rfl⟩
  refine ⟨x, hx, fun y hy => ?_⟩
  rcases le_total (h y) (h z) with hyz | hyz
  · exact hmin (h y) ⟨y, ⟨hy, hyz⟩, rfl⟩
  · exact hxz.trans hyz

variable [FiniteDimensional K V]

private lemma greedy {n : ℕ} (hn : n ≤ finrank K V) :
    ∃ b : Fin n → V, LinearIndependent K b ∧
      ∀ i, b i ∈ S ∧
        IsLeast {t | i.val < finrank K (lowSpan K S h t)} (h (b i)) ∧
        ∀ x ∈ S, x ∉ Submodule.span K (Set.range b) → h (b i) ≤ h x := by
  induction n with
  | zero => exact ⟨0, linearIndependent_empty_type, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨b, hb, gb⟩ := ih (Nat.le_of_succ_le hn)
    let U := Submodule.span K (Set.range b)
    have hd : finrank K U = n := (finrank_span_eq_card hb).trans (Fintype.card_fin _)
    have : (S \ U).Nonempty := by
      apply Set.sdiff_nonempty.mpr
      intro hs
      have le := Submodule.span_le.mpr hs
      have q := Submodule.finrank_mono le
      rw [d.span, finrank_top, hd] at q
      exact (not_lt_of_ge q) hn
    obtain ⟨x, ⟨xs, xu⟩, hx⟩ := d.exists_min Set.sdiff_subset this
    have hli := linearIndependent_finSnoc.mpr ⟨hb, xu⟩
    let V' := Submodule.span K (Set.range (Fin.snoc b x))
    have sub : U ≤ V' := Submodule.span_mono (by
      rintro _ ⟨i, rfl⟩
      exact ⟨i.castSucc, Fin.snoc_castSucc ..⟩)
    refine ⟨_, hli, ?_⟩
    refine Fin.lastCases ?_ ?_
    · rw [Fin.snoc_last]
      refine ⟨xs, ⟨?_, ?_⟩, fun y ys yu => hx y ⟨ys, fun h => yu (sub h)⟩⟩
      · have le : V' ≤ lowSpan K S h (h x) := by
          apply Submodule.span_le.mpr
          rintro _ ⟨i, rfl⟩
          induction i using Fin.lastCases with
          | last =>
            rw [Fin.snoc_last]
            exact mem_lowSpan xs le_rfl
          | cast i =>
            rw [Fin.snoc_castSucc]
            exact mem_lowSpan (gb i).1 ((gb i).2.2 x xs xu)
        exact (show n.succ = _ from ((finrank_span_eq_card hli).trans
          (Fintype.card_fin _)).symm).le.trans (Submodule.finrank_mono le)
      · intro t ht
        by_contra! htx
        have le : lowSpan K S h t ≤ U := lowSpan_le fun y ys hy =>
          by_contra fun yu => (not_le_of_gt htx) ((hx y ⟨ys, yu⟩).trans hy)
        exact (not_lt_of_ge ((Submodule.finrank_mono le).trans hd.le)) ht
    · intro i
      rw [Fin.snoc_castSucc]
      exact ⟨(gb i).1, (gb i).2.1, fun y ys yu => (gb i).2.2 y ys (fun h => yu (sub h))⟩

/-- The minima are attained as the costs of a basis in `S`. -/
theorem exists_basis {n : ℕ} (hn : finrank K V = n) :
    ∃ b : Basis (Fin n) K V,
      (∀ i, b i ∈ S) ∧ ∀ i, h (b i) = minimum K S h i := by
  subst n
  obtain ⟨b, hb, gb⟩ := d.greedy le_rfl
  refine ⟨Basis.mk hb
    (hb.span_eq_top_of_card_eq_finrank' (Fintype.card_fin _)).ge, ?_⟩
  rw [Basis.coe_mk]
  exact ⟨fun i => (gb i).1, fun i => (gb i).2.1.csInf_eq.symm⟩

lemma minimum_le_iff {i : ℕ} (hi : i < finrank K V) {t : ℝ} :
    minimum K S h i ≤ t ↔ i < finrank K (lowSpan K S h t) := by
  obtain ⟨b, _, gb⟩ := d.greedy le_rfl
  have hl := (gb ⟨i, hi⟩).2.1
  rw [show minimum K S h i = _ from hl.csInf_eq]
  exact ⟨fun ht => lt_of_lt_of_le hl.1 (Submodule.finrank_mono (lowSpan_mono ht)),
    fun ht => hl.2 ht⟩

lemma lt_finrank (i : ℕ) (hi : i < finrank K V) :
    i < finrank K (lowSpan K S h (minimum K S h i)) :=
  (d.minimum_le_iff hi).mp le_rfl

lemma minimum_le {i : ℕ} {t : ℝ} (ht : i < finrank K (lowSpan K S h t)) :
    minimum K S h i ≤ t :=
  (d.minimum_le_iff (ht.trans_le (Submodule.finrank_le _))).mpr ht

theorem minimum_mono {i j : ℕ} (hij : i ≤ j) (hj : j < finrank K V) :
    minimum K S h i ≤ minimum K S h j :=
  d.minimum_le (lt_of_le_of_lt hij (d.lt_finrank j hj))

lemma range_filter (t : ℝ) :
    (Finset.range (finrank K V)).filter (fun i => minimum K S h i ≤ t) =
      Finset.range (finrank K (lowSpan K S h t)) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨fun ⟨hi, ht⟩ => (d.minimum_le_iff hi).mp ht,
    fun ht => ⟨ht.trans_le (Submodule.finrank_le _), d.minimum_le ht⟩⟩

lemma exists_eq {i : ℕ} (hi : i < finrank K V) :
    ∃ x ∈ S, x ≠ 0 ∧ h x = minimum K S h i := by
  obtain ⟨b, hb, hc⟩ := d.exists_basis rfl
  exact ⟨b ⟨i, hi⟩, hb _, b.ne_zero _, hc _⟩

end DiscreteCost
end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Arith_Geometry_Count
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open Real
open Module (Basis finrank)
open scoped Classical

open Function

universe u

namespace Parity

variable {V : Type u} [AddCommGroup V]

theorem Bound.ncard_le {B : Set V} {r} (h : Bound B r) {s : Set V} (hs : s.Finite)
    (hB : ∀ x ∈ s, ∀ y ∈ s, x - y ∈ B) : s.ncard ≤ r := by
  let := hs.fintype
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  exact h _ _ Subtype.val_injective fun x y => hB x x.prop y y.prop

theorem Bound.mono {B : Set V} {r s : ℝ} (h : Bound B r) (hrs : r ≤ s) : Bound B s :=
  fun _ _ f hf hB => (h _ f hf hB).trans hrs

variable [Module.IsTorsionFree ℤ V]

theorem Bound.split {B B' : Set V} (hB : B.Finite)
    (hstep : ∀ x ∈ Submodule.span ℤ B, x + x ∈ B → x ∈ B')
    {r : ℝ} (h : Bound B' r) :
    Bound B (2 ^ finrank ℤ (Submodule.span ℤ B) * r) := by
  let M := Submodule.span ℤ B
  have : Module.Finite ℤ M := Module.Finite.span_of_finite ℤ hB
  have : Module.Free ℤ M := by infer_instance
  let := Fintype.ofFinite (ModN M 2)
  intro X _ f hf hd
  -- choose a center-or-zero
  have : ∃ v, ∀ x, f x - v ∈ B := by
    cases isEmpty_or_nonempty X
    · exact ⟨0, isEmptyElim⟩
    · exact ⟨f Classical.ofNonempty, fun x => hd x _⟩
  obtain ⟨v, hv⟩ := this
  let g (x) : M := ⟨_, Submodule.subset_span (hv x)⟩
  let color (x) := ModN.mkQ 2 (g x)
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv color), Fintype.card_sigma, Nat.cast_sum]
  have he : ∑ _c : ModN M 2, r = 2 ^ finrank ℤ M * r := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
      ModN.natCard_eq]; norm_cast
  refine le_trans (Finset.sum_le_sum (fun c _ => ?_)) he.le
  obtain ⟨d, rfl⟩ := (show Function.Surjective (ModN.mkQ (G := ↥M) 2) from
    Submodule.mkQ_surjective _) c
  let Y := {x // color x = ModN.mkQ 2 d}
  have lift (x : Y) : ∃ z : M, (z : V) + z = f x - v - d := by
    obtain ⟨z, hz⟩ := (Submodule.Quotient.eq _).mp x.prop
    have hz' : z + z = g x - d := by simpa [two_smul] using hz
    exact ⟨z, congrArg Subtype.val hz'⟩
  choose z hz using lift
  have e (x y : Y) : (z x : V) - z y + ((z x : V) - z y) = f x - f y := by
    rw [sub_add_sub_comm, hz, hz]; abel
  refine h _ (fun x => z x) ?_ (fun x y =>
    hstep _ (M.sub_mem (z x).prop (z y).prop) (by rw [e]; exact hd _ _))
  intro x y hxy
  beta_reduce at hxy
  exact Subtype.ext (hf (sub_eq_zero.mp (by rw [← e, hxy, sub_self, add_zero])))

theorem bound_zero {B : Set V} (hB : B.Finite) (h : finrank ℤ (Submodule.span ℤ B) = 0) :
    Bound B 1 := by
  have := Module.Finite.span_of_finite ℤ hB
  rw [Submodule.finrank_eq_zero] at h
  intro X _ f hf hd
  have : Subsingleton X := ⟨fun x y => by
    have he : f x - f y ∈ Submodule.span ℤ B := Submodule.subset_span (hd x y)
    rw [h] at he
    exact hf (sub_eq_zero.mp he)⟩
  exact_mod_cast Fintype.card_le_one_iff_subsingleton.mpr this

variable {ι : Type*}

private theorem prod_max (s : Finset ι) (q : ι → ℝ) :
    2 ^ (s.filter (fun i => 1 ≤ q i)).card * ∏ i ∈ s, max 1 (q i) ≤
      ∏ i ∈ s, max 1 (2 * q i) := by
  rw [← Finset.prod_const, Finset.prod_filter, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod (fun i _ => by split <;> positivity) (fun i _ => ?_)
  split
  next h => rw [max_eq_right h]; exact le_max_right ..
  next h => rw [max_eq_left (le_of_not_ge h), one_mul]; exact le_max_left ..

/-- Iterated splitting. Think `q t i` = radius at scale t / i-th successive
minimum. The scales can be logarithmic, etc. -/
theorem count {T : Type*} (s : Finset ι) (d : ℕ)
    (B : T → Set V) (q : T → ι → ℝ) (half : T → T)
    (hq : ∀ t i, 2 * q (half t) i = q t i)
    (hB : ∀ t, (B t).Finite)
    (hstep : ∀ t, ∀ x ∈ Submodule.span ℤ (B t), x + x ∈ B t → x ∈ B (half t))
    (hd : ∀ t, finrank ℤ (Submodule.span ℤ (B t)) ≤
      (s.filter (fun i => 1 ≤ q t i)).card * d)
    (t : T) :
    Bound (B t) ((∏ i ∈ s, max 1 (2 * q t i)) ^ d) := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ i ∈ s, q t i < 2 ^ n := by
    obtain ⟨b, hb⟩ := (s.finite_toSet.image (q t)).bddAbove
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt b (by norm_num : (1:ℝ) < 2)
    exact ⟨n, fun i hi => (hb ⟨i, hi, rfl⟩).trans_lt hn⟩
  induction n generalizing t with
  | zero =>
    simp only [pow_zero] at hn
    have h := hd t
    rw [Finset.filter_false_of_mem (fun i hi => (hn i hi).not_ge), Finset.card_empty, zero_mul] at h
    exact (bound_zero (hB t) (Nat.eq_zero_of_le_zero h)).mono
      (one_le_pow₀ (Finset.one_le_prod (fun _ _ => le_max_left ..)))
  | succ n ih =>
    specialize ih (half t) (fun i hi => by
      have h := hn i hi
      rw [← hq, pow_succ] at h
      linarith)
    simp_rw [hq] at ih
    refine (ih.split (hB t) (hstep t)).mono ?_
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (hd t))
      (pow_nonneg (Finset.prod_nonneg (fun _ _ => by positivity)) _)).trans ?_
    rw [pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (by positivity)
      (Finset.prod_nonneg (fun _ _ => by positivity))) (prod_max ..) _

end Parity

/-! ## Lattice counts -/

/-! ## Coordinate case -/

open MeasureTheory Fintype

/-! ## Mahler compactness -/

open Matrix

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Arith_Place_Approx
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ScaledModel.countablyIncomplete _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instLawsPlace _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.freq_zero _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.exact_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.unitDet_std _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.cp_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.cp_one _root_.OAI.NumberTheory.Beal.ScaledModel.cp_zero _root_.OAI.NumberTheory.Beal.ScaledModel.red_emb _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.Weighted.mem_overPrimes _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero _root_.OAI.NumberTheory.Transcendence.Arith.Emb.place_abv _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Beal.Jets.Fontaine.v_abv
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Approximation, fractional ideals and completions

* Weak and strong (all finite places) approximation.
* Finite-place value groups in the completions.
* Fractional ideals via their box radii: membership, factorization,
  absolute norm.
* Maps on completions and relative degrees.
-/

section
noncomputable section


open NumberField Function Filter
open IsDedekindDomain
open scoped Classical nonZeroDivisors

namespace OAI.NumberTheory.Transcendence.Arith

variable {K : Type*} [Field K] [NumberField K] {ι : Type*}

namespace Place

private lemma denseRange_finite [Finite ι] {v : ι → Place K} (hv : Injective v) :
    DenseRange (algebraMap K ((i : ι) → (v i).Completion)) := by
  have h := AbsoluteValue.denseRange_algebraMap_pi (fun i => (v i).isNontrivial)
    (fun _ _ hij he => hij (hv ((isEquiv_iff_eq _ _).mp he)))
  let f (i) := (algebraMap K (v i).Completion).comp (WithAbs.equiv (v i).abv).toRingHom
  have hc i : Continuous (f i) :=
    ((v i).isometry_comp_withAbs _ (v i).norm_algebraMap).continuous
  have hd i : DenseRange (f i) := by
    apply (v i).denseRange_algebraMap.mono
    rintro _ ⟨x,rfl⟩
    exact ⟨WithAbs.toAbs _ x, rfl⟩
  exact (DenseRange.piMap hd).comp h (.piMap hc)

lemma denseRange_algebraMap_pi {v : ι → Place K} (hv : Injective v) :
    DenseRange (algebraMap K ((i : ι) → (v i).Completion)) := by
  intro y
  rw [mem_closure_iff]
  intro s hs hy
  obtain ⟨I,u,h,hle⟩ := isOpen_pi_iff.mp hs y hy
  have ho : IsOpen (Set.univ.pi fun i : I => u i) :=
    isOpen_set_pi Set.finite_univ (fun i _ => (h i i.property).1)
  obtain ⟨x,hx⟩ := (denseRange_finite (v := fun i : I => v i)
    (hv.comp Subtype.val_injective)).exists_mem_open ho
    ⟨fun i => y i, fun i _ => (h i i.property).2⟩
  exact ⟨_, hle (fun i hi => hx (i := ⟨i,hi⟩) trivial), x, rfl⟩

lemma weak_approx {v : ι → Place K} (hv : Injective v) {s : Set ι} (hs : s.Finite)
    (a : (i : ι) → (v i).Completion) {ε : ι → ℝ} (hε : ∀ i ∈ s, 0 < ε i) :
    ∃ x : K, ∀ i ∈ s, ‖algebraMap K _ x - a i‖ < ε i := by
  have ho : IsOpen (s.pi fun i => Metric.ball (a i) (ε i)) :=
    isOpen_set_pi hs (fun _ _ => Metric.isOpen_ball)
  obtain ⟨x,hx⟩ := (denseRange_algebraMap_pi hv).exists_mem_open ho
    ⟨a, fun i hi => Metric.mem_ball_self (hε i hi)⟩
  refine ⟨x, fun i hi => ?_⟩
  rw [← dist_eq_norm]
  exact hx i hi

end Place

namespace FinPlace

lemma exists_small_step (v : FinPlace K) {r : ℝ} (hr : 0 < r) :
    ∃ n : ℕ, v.step ^ (-(n:ℤ)) < r := by
  simp_rw [zpow_neg, zpow_natCast, ← inv_pow]
  exact exists_pow_lt_of_lt_one hr (inv_lt_one_of_one_lt₀ v.one_lt_step)

lemma crt {s : Set (FinPlace K)} (hs : s.Finite)
    (a : FinPlace K → 𝓞 K) {ε : FinPlace K → ℝ} (hε : ∀ v ∈ s, 0 < ε v) :
    ∃ b : 𝓞 K, ∀ v ∈ s, v.abv ((b:K) - a v) < ε v := by
  choose! n hn using (fun v hv => exists_small_step v (hε v hv))
  obtain ⟨b,hb⟩ := exists_forall_sub_mem_ideal (s := hs.toFinset)
    (fun v => v.asIdeal) n (fun v _ => v.prime)
    (fun _ _ _ _ h e => h (HeightOneSpectrum.ext e)) (fun v => a v)
  refine ⟨b, fun v hv => ?_⟩
  exact ((v.mem_pow_iff _ _).mp (hb v (hs.mem_toFinset.mpr hv))).trans_lt (hn v hv)

lemma integral_cutoff {s : Set (FinPlace K)} (hs : s.Finite)
    {ε : FinPlace K → ℝ} (hε : ∀ v ∈ s, 0 < ε v)
    {R : FinPlace K → ℝ} (hR : ∀ v, 0 < R v) (hR' : ∀ᶠ v in cofinite, 1 ≤ R v) :
    ∃ b : 𝓞 K, (∀ v ∈ s, v.abv ((b:K) - 1) < ε v) ∧
      ∀ v ∉ s, v.abv (b:K) ≤ R v := by
  let e v := if v ∈ s then ε v else R v
  obtain ⟨b,hb⟩ := crt (hs.union (eventually_cofinite.mp hR'))
    (fun v => if v ∈ s then 1 else 0) (ε := e)
    (by intro v _; dsimp [e]; split; exact hε v ‹_›; exact hR v)
  refine ⟨b, fun v hv => ?_, fun v hv => ?_⟩
  · simpa [e, hv] using hb v (Or.inl hv)
  · by_cases h : 1 ≤ R v
    · exact (v.abv_le_one b).trans h
    simpa [e, hv] using (hb v (Or.inr h)).le

/-- Approximate at every finite place. The targets are integral and the radii
are at least one at all but finitely many places. -/
lemma strong_approx (a : (v : FinPlace K) → v.place.Completion)
    (ha : ∀ᶠ v in cofinite, ‖a v‖ ≤ 1)
    {R : FinPlace K → ℝ} (hR : ∀ v, 0 < R v) (hR' : ∀ᶠ v in cofinite, 1 ≤ R v) :
    ∃ x : K, ∀ v, ‖algebraMap K _ x - a v‖ ≤ R v := by
  let s := {v | ¬(‖a v‖ ≤ 1 ∧ 1 ≤ R v)}
  have hs : s.Finite := eventually_cofinite.mp (ha.and hR')
  obtain ⟨x,hx⟩ := Place.weak_approx (v := fun v => v.place)
    (fun _ _ => Place.fin.inj) hs a (ε := R) (fun v _ => hR v)
  let d v := R v / max 1 (v.abv x)
  have hd (v) : 0 < d v := div_pos (hR v) (zero_lt_one.trans_le (le_max_left _ _))
  have hd' : ∀ᶠ v in cofinite, 1 ≤ d v := by
    filter_upwards [Place.eventually_iff_fin.mp (Place.eventually_le_one x), hR'] with v hv hv'
    simpa [d, max_eq_left (show v.abv x ≤ 1 from hv)]
  obtain ⟨b,hb,hb'⟩ := integral_cutoff hs (ε := d) (fun v _ => hd v) hd hd'
  refine ⟨b * x, fun v => ?_⟩
  have h {y} (hy : v.abv y ≤ d v) :
      ‖algebraMap K v.place.Completion (y*x)‖ ≤ R v := by
    rw [Place.norm_algebraMap, map_mul]
    exact (mul_le_mul_of_nonneg_left (le_max_right 1 _) (v.abv.nonneg _)).trans
      ((le_div_iff₀ (zero_lt_one.trans_le (le_max_left _ _))).mp hy)
  by_cases hv : v ∈ s
  · rw [show (b:K)*x = ((b:K)-1)*x+x by ring, map_add, add_sub_assoc]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (h (hb v hv).le) (hx v hv).le)
  · rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le (h (hb' v hv)) ?_)
    simp only [s, Set.mem_ofPred_eq, not_not] at hv
    rw [norm_neg]
    exact hv.1.trans hv.2

end FinPlace

/-! ### Fractional ideals and radii -/

open FractionalIdeal

variable {I J : FracIdeal K}

namespace FinPlace

variable (v : FinPlace K)

lemma radius_eq (hI : I ≠ 0) : v.radius I = v.step ^ (- count K v I) :=
  ite_eq_right hI

lemma radius_pos (hI : I ≠ 0) : 0 < v.radius I := by
  rw [radius_eq v hI]
  exact zpow_pos v.step_pos _

lemma radius_nonneg (I : FracIdeal K) : 0 ≤ v.radius I := by
  rcases eq_or_ne I 0 with rfl | h
  · simp
  exact (v.radius_pos h).le

lemma radius_mono : Monotone v.radius := by
  intro I J h
  rcases eq_or_ne I 0 with rfl | hI
  · rw [map_zero]
    exact v.radius_nonneg J
  have hJ : J ≠ 0 := by
    rintro rfl
    exact hI (h.antisymm I.zero_le)
  rw [radius_eq v hI, radius_eq v hJ, zpow_le_zpow_iff_right₀ v.one_lt_step, neg_le_neg_iff]
  exact count_mono K v hI h

lemma radius_span_algebraMap (z : 𝓞 K) :
    v.radius (spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K z)) = v.abv (algebraMap (𝓞 K) K z) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have hz' : algebraMap (𝓞 K) K z ≠ 0 := by simpa
  rw [radius_eq v (spanSingleton_ne_zero_iff.mpr hz'), ← coeIdeal_span_singleton,
    count_coe K v (by simpa), abv_eq_val, HeightOneSpectrum.valuation_of_algebraMap,
    v.intValuation_if_neg hz, valToReal_exp]

@[simp] lemma radius_span (x : K) :
    v.radius (spanSingleton (𝓞 K)⁰ x) = v.abv x := by
  obtain ⟨a,b,hb,e⟩ := IsFractionRing.div_surjective (𝓞 K) x
  have hb' : algebraMap (𝓞 K) K b ≠ 0 := by simpa using hb
  rw [div_eq_iff hb'] at e
  apply mul_right_cancel₀ (v.abv.pos hb').ne'
  rw [← map_mul v.abv, ← radius_span_algebraMap v b, ← map_mul,
    spanSingleton_mul_spanSingleton, ← e, radius_span_algebraMap]

lemma abv_le_radius {x : K} (hx : x ∈ I) : v.abv x ≤ v.radius I := by
  rw [← radius_span]
  exact v.radius_mono (spanSingleton_le_iff_mem.mpr hx)

lemma le_iff_radius_le : I ≤ J ↔ ∀ v : FinPlace K, v.radius I ≤ v.radius J := by
  refine ⟨fun h v => v.radius_mono h, fun h => ?_⟩
  rcases eq_or_ne I 0 with rfl | hI
  · exact J.zero_le
  have hJ : J ≠ 0 := by
    rintro rfl
    let w : FinPlace K := (Classical.ofNonempty : PPlace K 2).val
    exact (w.radius_pos hI).not_ge (by simpa using h w)
  suffices hle : I * J⁻¹ ≤ 1 by
    simpa [mul_assoc, inv_mul_cancel₀ hJ] using mul_le_mul_of_nonneg_right hle J.zero_le
  intro x hx
  have hi : IsIntegral ℤ x := (isIntegral_iff x).mpr (fun v => (v.abv_le_radius hx).trans (by
    rw [map_mul, map_inv₀, ← div_eq_mul_inv, div_le_one (v.radius_pos hJ)]
    exact h v))
  exact (mem_one_iff _).mpr ⟨⟨x,hi⟩,rfl⟩

lemma mem_iff_le_radius {x : K} : x ∈ I ↔ ∀ v : FinPlace K, v.abv x ≤ v.radius I := by
  rw [← spanSingleton_le_iff_mem, le_iff_radius_le]
  simp

lemma absNorm_eq_finprod (hI : I ≠ 0) :
    (absNorm I : ℝ) = ∏ᶠ w : FinPlace K, (w.radius I)⁻¹ ^ w.deg := by
  let f (w : FinPlace K) := (w.asIdeal : FracIdeal K) ^ count K w I
  have hf : HasFiniteMulSupport f := by
    apply (eventually_cofinite (p := fun w => f w = 1)).mp
    filter_upwards [finite_factors I] with w hw
    simp [f,hw]
  have h : ∏ᶠ w, f w = I := finprod_heightOneSpectrum_factorization' K hI
  let g : FracIdeal K →*₀ ℝ := (Rat.castHom ℝ).toMonoidWithZeroHom.comp absNorm
  change g I = _
  conv => lhs; rw [← h, map_finprod g hf]
  refine finprod_congr fun w => ?_
  change (absNorm ((w.asIdeal : FracIdeal K) ^ count K w I) : ℝ) = _
  rw [map_zpow₀, coeIdeal_absNorm, Rat.cast_zpow, Rat.cast_natCast, ← w.step_pow_deg,
    radius_eq w hI, zpow_neg, inv_inv, ← zpow_natCast, ← zpow_mul, mul_comm _ (count ..),
    zpow_mul, zpow_natCast]

lemma log_absNorm (hI : I ≠ 0) :
    Real.log (absNorm I) = ∑ᶠ w : FinPlace K, -(w.deg * Real.log (w.radius I)) := by
  rw [absNorm_eq_finprod hI,
    Real.log_finprod (fun w => pow_pos (inv_pos.mpr (w.radius_pos hI)) _)]
  exact finsum_congr (fun _ => by rw [Real.log_pow, Real.log_inv, mul_neg])

lemma le_floorLog_iff (r : ℝ) (n : ℤ) :
    n ≤ v.floorLog r ↔ v.step ^ n ≤ Real.exp r := by
  rw [floorLog, Int.le_floor, le_div_iff₀ (Real.log_pos v.one_lt_step),
    ← Real.log_le_iff_le_exp (zpow_pos v.step_pos _), Real.log_zpow]

lemma step_floorLog_le (r : ℝ) : v.step ^ (v.floorLog r) ≤ Real.exp r :=
  (v.le_floorLog_iff ..).mp le_rfl

lemma le_step_floorLog_iff (r : ℝ) (x : K) :
    v.abv x ≤ v.step ^ (v.floorLog r) ↔ v.abv x ≤ Real.exp r := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Real.exp_nonneg, (zpow_pos v.step_pos (v.floorLog r)).le]
  rw [v.abv_eq_step hx, zpow_le_zpow_iff_right₀ v.one_lt_step, le_floorLog_iff]

lemma step_floorLog_eq {r : ℝ} (h : ∃ x, v.abv x = Real.exp r) :
    v.step ^ (v.floorLog r) = Real.exp r := by
  obtain ⟨x,hx⟩ := h
  exact (v.step_floorLog_le r).antisymm (hx.ge.trans ((v.le_step_floorLog_iff r x).mpr hx.le))

lemma idealOfBox_ne_zero (R : FinPlace K → ℝ) : idealOfBox R ≠ 0 :=
  finprod_ne_zero (fun w => zpow_ne_zero _ (coeIdeal_ne_zero.mpr w.ne_bot))

variable {R : FinPlace K → ℝ}

lemma count_idealOfBox (hR : HasFiniteSupport R) :
    count K v (idealOfBox R) = - v.floorLog (R v) := by
  refine count_finprod K v (fun w : FinPlace K => - w.floorLog (R w)) ?_
  have h : ∀ᶠ w in cofinite, R w = 0 := eventually_cofinite.mpr hR
  filter_upwards [h] with w hw using (by rw [hw, floorLog_zero, neg_zero])

lemma radius_idealOfBox (hR : HasFiniteSupport R) :
    v.radius (idealOfBox R) = v.step ^ v.floorLog (R v) := by
  rw [radius_eq v (idealOfBox_ne_zero R), count_idealOfBox v hR, neg_neg]

lemma mem_idealOfBox (hR : HasFiniteSupport R) (x : K) :
    x ∈ idealOfBox R ↔ ∀ v : FinPlace K, v.abv x ≤ Real.exp (R v) := by
  simp_rw [mem_iff_le_radius, radius_idealOfBox _ hR, le_step_floorLog_iff]

lemma exists_fracIdeal (hR : HasFiniteSupport R)
    (hex : ∀ w : FinPlace K, ∃ x, w.abv x = Real.exp (R w)) :
    ∃ I : (FracIdeal K)ˣ,
      (∀ x ∈ I.val, ∀ w : FinPlace K, w.abv x ≤ Real.exp (R w)) ∧
      Real.log (absNorm I.val) = ∑ᶠ w : FinPlace K, -(w.deg * R w) := by
  refine ⟨Units.mk0 (idealOfBox R) (idealOfBox_ne_zero R), fun x => (mem_idealOfBox hR x).mp, ?_⟩
  change Real.log (absNorm (idealOfBox R)) = _
  rw [log_absNorm (idealOfBox_ne_zero R)]
  refine finsum_congr fun w => ?_
  rw [radius_idealOfBox w hR, w.step_floorLog_eq (hex w), Real.log_exp]

end FinPlace

/-! ### Maps on completions -/

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Arith_Gauge_Minkowski
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.Eisenstein.instEuclideanDomain _root_.OAI.NumberTheory.Beal.ScaledModel.countablyIncomplete _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.freq_zero _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.exact_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.unitDet_std _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.cp_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.cp_one _root_.OAI.NumberTheory.Beal.ScaledModel.cp_zero _root_.OAI.NumberTheory.Beal.ScaledModel.red_emb _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.Weighted.mem_overPrimes _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Beal.Jets.Fontaine.v_abv
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Minkowski bounds over a number field

We work directly over the field (the target centers in the field itself).
A log-radius will be assumed exact at finite places, not falling strictly
between two values. The homogeneous problem is Minkowski's theorem on a
convex body in a fractional ideal. Multiplying one such small element by
a bounded basis gives the inhomogeneous and counting versions.

For an adelic gauge, we deduce the following (the assembly node `MinkowskiLaws`):
* A representative of each line with good control at every place, and discreteness
  of costs.
* Asymptotic lower bound for counts in terms of the cost: induct by quotienting
  by a line. This uses inhomogeneous scalar counting in fibers. It avoids any
  calculation of a high-rank adelic volume.
* Upper bound by successive minima by parity splitting (as in real GoN).
* Lower bound by successive minima by combining independent vectors.
* Sum of minima estimate by comparing the asymptotic counts.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Gauge

open Real
open Module (Basis finrank)
open scoped Classical

open Filter NumberField

variable {K : Type*} [Field K] [NumberField K]

theorem finrank_pos : (0 : ℝ) < finrank ℚ K :=
  Nat.cast_pos.mpr Module.finrank_pos

theorem finrank_mul_mean {R : Place K → ℝ} (hR : Light R) :
    finrank ℚ K * mean R = (∑ w : InfinitePlace K, w.mult * R (.inf w)) +
      ∑ᶠ w : FinPlace K, w.deg * R (.fin w) := by
  have : finrank ℚ K * mean R = ∑ᶠ v : Place K, v.deg * R v := by
    rw [mean_place, mul_finsum]
    refine finsum_congr fun v => ?_
    rw [Place.weight, ← mul_assoc, mul_div_cancel₀ _ finrank_pos.ne']
  exact this.trans (Place.finsum_split (hR.hasFiniteSupport.mul_right _))

open mixedEmbedding MeasureTheory
open scoped NNReal ENNReal

private theorem minkowskiBound_le (I : (FracIdeal K)ˣ) :
    (minkowskiBound K I).toReal ≤
      exp (log (FractionalIdeal.absNorm I.val) +
        |log (discr K)| + finrank ℚ K) := by
  rw [minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis,
    volume_fundamentalDomain_latticeBasis]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, ENNReal.coe_toReal, Real.coe_sqrt, coe_nnnorm, Int.norm_eq_abs]
  rw [ENNReal.toReal_ofReal (Rat.cast_nonneg.mpr (FractionalIdeal.absNorm_nonneg _)),
    exp_add, exp_add, mixedEmbedding.finrank]
  refine mul_le_mul (mul_le_mul (le_exp_log _) ?_ (by positivity) (by positivity))
    ?_ (by positivity) (by positivity)
  · refine (mul_le_of_le_one_left (sqrt_nonneg _)
      (pow_le_one₀ (by norm_num) (by norm_num))).trans ?_
    refine (le_exp_log _).trans (exp_le_exp.mpr ?_)
    rw [log_sqrt (abs_nonneg _), log_abs]
    linarith [le_abs_self (log (discr K)), abs_nonneg (log (discr K))]
  · rw [← mul_one (finrank ℚ K : ℝ), exp_nat_mul]
    exact pow_le_pow_left₀ zero_le_two (by linarith [add_one_le_exp (1:ℝ)]) _

private theorem exp_le_volume (f : InfinitePlace K → ℝ) :
    exp (∑ w, w.mult * f w) ≤
      (volume (convexBodyLT K fun w => (exp (f w)).toNNReal)).toReal := by
  rw [convexBodyLT_volume, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal,
    NNReal.coe_prod]
  simp_rw [NNReal.coe_pow, Real.coe_toNNReal _ (exp_pos _).le, exp_sum, exp_nat_mul]
  exact le_mul_of_one_le_left (by positivity) (one_le_convexBodyLTFactor _)

theorem exists_small_scalar {R : Place K → ℝ} (hR : Light R)
    (hf : ∀ v : Place K, ¬ v.IsInf → ∃ a : K, v.abv a = exp (R v))
    (hm : |log (discr K)| / finrank ℚ K + 1 < mean R) :
    ∃ a : K, a ≠ 0 ∧ ∀ v, v.abv a ≤ exp (R v) := by
  obtain ⟨I, hI, hlog⟩ := FinPlace.exists_fracIdeal (R := fun v => R (.fin v))
    (Place.eventually_iff_fin.mp hR.eventually)
    (fun v => hf (.fin v) (by simp))
  have h : (minkowskiBound K I).toReal <
      (volume (convexBodyLT K fun w => (exp (R (.inf w))).toNNReal)).toReal := by
    refine lt_of_lt_of_le ?_ (exp_le_volume (fun w => R (.inf w)))
    refine (minkowskiBound_le I).trans_lt (exp_lt_exp.mpr ?_)
    rw [hlog, finsum_neg_distrib]
    have hpos := finrank_pos (K := K)
    linear_combination ↑(finrank ℚ K) * hm + finrank_mul_mean hR -
      mul_div_cancel₀ |log (discr K)| hpos.ne'
  obtain ⟨x, hx, hx0, hx'⟩ := exists_ne_zero_mem_ideal_lt K I
    (lt_of_not_ge (fun he => h.not_ge (ENNReal.toReal_mono (minkowskiBound_lt_top K I).ne he)))
  refine ⟨x, hx0, ?_⟩
  rintro (w | w)
  · exact le_trans (hx' w).le (Real.coe_toNNReal _ (exp_pos _).le).le
  · exact hI x hx w

variable (K) in
theorem exists_basis_spanLoss :
    ∃ b : Basis (Fin (finrank ℚ K)) ℚ K, (∀ i, IsIntegral ℤ (b i)) ∧
      ∀ w : InfinitePlace K, (∑ i, w (b i)) ≤ exp (spanLoss K + 1) := by
  have h := lt_add_one (spanLoss K)
  rw [spanLoss] at h
  refine Exists.elim (exists_lt_of_csInf_lt ?_ ((max_lt_iff.mp h).2))
    (fun t ⟨⟨_, b, hb, h'⟩, ht⟩ => ⟨b, hb, fun w => (h' w).trans (exp_le_exp.mpr ht.le)⟩)
  let e := (integralBasis K).indexEquiv (Module.finBasis ℚ K)
  let b := (integralBasis K).reindex e
  obtain ⟨c, hc⟩ := exists_exp_upper (fun w : InfinitePlace K => ∑ i, w (b i))
  refine ⟨max 0 c, le_max_left .., b, fun i => ?_,
    fun w => (hc w).trans (exp_le_exp.mpr (le_max_right ..))⟩
  rw [show b i = integralBasis K (e.symm i) from Basis.reindex_apply .., integralBasis_apply]
  exact (RingOfIntegers.basis K (e.symm i)).prop

theorem weak_approx_inf (c : InfinitePlace K → K) (r : InfinitePlace K → ℝ)
    (hr : ∀ w, 0 < r w) : ∃ x : K, ∀ w : InfinitePlace K, w (x - c w) < r w := by
  obtain ⟨x, hx⟩ := Place.weak_approx Place.inf_injective Set.finite_univ
    (fun w => algebraMap K _ (c w)) (ε := r) (fun w _ => hr w)
  refine ⟨x, fun w => ?_⟩
  have h := hx w trivial
  rwa [← map_sub, Place.norm_algebraMap] at h

private theorem floor_shift (q : ℚ) {t : ℝ} (ht : 1 ≤ t) (n : Fin (⌊t⌋₊+1)) :
    ‖((⌊q⌋+n : ℤ) : ℚ) - q‖ ≤ t := by
  change |((_ : ℚ) : ℝ)| ≤ _
  push_cast
  have hl : (⌊q⌋ : ℝ) ≤ q := by exact_mod_cast Int.floor_le q
  have hu : (q : ℝ) < ⌊q⌋ + 1 := by exact_mod_cast Int.lt_floor_add_one q
  have hn : (n : ℝ) ≤ t :=
    (Nat.cast_le.mpr (Nat.le_of_lt_succ n.isLt)).trans (Nat.floor_le (by linarith))
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem many_integral_near_inf (c : InfinitePlace K → K) {t : ℝ} (ht : 0 ≤ t) :
    ∃ s : Finset K, exp (finrank ℚ K * t) < s.card ∧
      ∀ x ∈ s, IsIntegral ℤ x ∧ ∀ w : InfinitePlace K, w (x - c w) ≤ exp (t + spanLoss K + 2) := by
  obtain ⟨b, hb, hw⟩ := exists_basis_spanLoss K
  obtain ⟨y, hy⟩ := weak_approx_inf c (fun _ => 1) (fun _ => one_pos)
  let Grid := Fin (finrank ℚ K) → Fin (⌊exp t⌋₊+1)
  let z (n : Grid) (i) : ℤ := ⌊b.repr y i⌋ + (n i)
  let x (n : Grid) := ∑ i, (z n i : ℚ) • b i
  have repr (n : Grid) (i) : b.repr (x n) i = z n i :=
    congrFun (b.repr_sum_self _) i
  have inj : Function.Injective x := by
    intro n m e
    funext i
    have : (z n i : ℚ) = z m i := by rw [← repr, e, repr]
    apply Fin.ext
    simpa [z] using this
  refine ⟨Finset.univ.image x, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, exp_nat_mul]
    push_cast
    exact pow_lt_pow_left₀ (Nat.lt_floor_add_one _) (exp_pos _).le Module.finrank_pos.ne'
  rintro _ hx
  obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hx
  constructor
  · apply IsIntegral.sum
    intro i _
    rw [Rat.smul_def, Rat.cast_intCast]
    exact (isIntegral_algebraMap).mul (hb i)
  intro w
  have h : w (x n - y) ≤ exp (t + (spanLoss K + 1)) := by
    rw [exp_add, ← b.sum_repr (x n - y)]
    refine le_trans (b := ∑ i, w _) (w.1.sum_le ..) ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hw w) (exp_pos _).le)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Rat.smul_def, map_mul, InfinitePlace.map_ratCast, map_sub, Finsupp.sub_apply, repr]
    exact mul_le_mul_of_nonneg_right
      (floor_shift _ (one_le_exp ht) (n i)) (w.1.nonneg _)
  rw [← sub_add_sub_cancel (x n) y,
    show t + spanLoss K + 2 = t + (spanLoss K + 1) + 1 by ring, exp_add]
  refine le_trans (b := w (x n - y) + w (y - c w)) (w.1.add_le ..) ?_
  have h1 := one_le_exp (show 0 ≤ t + (spanLoss K + 1) by linarith [spanLoss_nonneg K])
  linear_combination h + (hy w).le + h1 + exp (t + (spanLoss K + 1)) * add_one_le_exp 1

theorem cover_fin {R : Place K → ℝ} (hR : Light R)
    (c : Place K → K) (hc : ∀ᶠ v : Place K in cofinite, v.abv (c v) ≤ 1) :
    ∃ x : K, ∀ v, ¬ v.IsInf → v.abv (x - c v) ≤ exp (R v) := by
  have hc' : ∀ᶠ w : FinPlace K in cofinite,
      ‖algebraMap K w.place.Completion (c w.place)‖ ≤ 1 := by
    simp_rw [Place.norm_algebraMap]
    exact Place.eventually_iff_fin.mp hc
  obtain ⟨x, hx⟩ := FinPlace.strong_approx _ hc'
    (fun w => exp_pos (R (.fin w)))
    ((Place.eventually_iff_fin.mp hR.eventually).mono (fun w hw => one_le_exp hw.ge))
  refine ⟨x, ?_⟩
  rintro (w | w) h
  · exact (h rfl).elim
  · simpa only [← map_sub, Place.norm_algebraMap] using hx w

theorem cover_many {R : Place K → ℝ} (hR : Light R)
    (hf : ∀ v : Place K, ¬ v.IsInf → ∃ a : K, v.abv a = exp (R v))
    (c : Place K → K) (hc : ∀ᶠ v : Place K in cofinite, v.abv (c v) ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (hm : t + fieldLoss K - 50 ≤ mean R) :
    ∃ s : Finset K, exp (finrank ℚ K * t) < s.card ∧
      ∀ x ∈ s, ∀ v, v.abv (x - c v) ≤ exp (R v) := by
  let C := t + spanLoss K + 2
  have h := hR.hasMean.sub (hasMean_arch C)
  obtain ⟨a, ha0, ha⟩ := exists_small_scalar h.light
    (fun v hv => by rw [arch_eq_zero hv, sub_zero]; exact hf v hv)
    (by rw [h.eq]; unfold fieldLoss at hm; unfold C; linarith)
  obtain ⟨y, hy⟩ := cover_fin hR c hc
  obtain ⟨s, hcard, hs⟩ := many_integral_near_inf (fun w => (c (.inf w) - y) / a) ht
  have inj : Function.Injective (fun z => y + a * z) :=
    fun _ _ e => mul_left_cancel₀ ha0 (add_left_cancel e)
  refine ⟨s.image (fun z => y + a * z), by rw [Finset.card_image_of_injective _ inj]; exact hcard,
    fun x hx v => ?_⟩
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
  specialize ha v
  match v with
  | .inf w =>
    rw [arch_eq (show (Place.inf w).IsInf from rfl)] at ha
    have he (b : K) : y + a*z - b = a * (z - (b-y)/a) := by
      rw [mul_sub, mul_div_cancel₀ _ ha0]; abel
    rw [he, map_mul]
    refine (mul_le_mul ha ((hs z hz).2 w) (w.1.nonneg _) (exp_pos _).le).trans ?_
    rw [← exp_add, sub_add_cancel]
  | .fin w =>
    have hw : ¬ (Place.fin w).IsInf := by simp
    rw [arch_eq_zero hw, sub_zero] at ha
    rw [add_sub_right_comm]
    refine (w.isNonarchimedean ..).trans (max_le (hy _ hw) ?_)
    rw [map_mul]
    exact (mul_le_of_le_one_right (w.abv.nonneg _)
      ((FinPlace.isIntegral_iff z).mp (hs z hz).1 w)).trans ha

/-! ## Finiteness -/

theorem finite_box {R : Place K → ℝ} (hR : Light R) :
    {x : K | ∀ v, v.abv x ≤ exp (R v)}.Finite := by
  have hf : Function.HasFiniteSupport (fun v : FinPlace K => -R (.fin v)) :=
    Place.eventually_iff_fin.mp hR.neg.eventually
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (FractionalIdeal.coeToSubmodule_ne_bot.mpr
      (FinPlace.idealOfBox_ne_zero (fun v => -R (.fin v))))
  obtain ⟨C, hC⟩ := exists_exp_upper
    (fun w : InfinitePlace K => w a * exp (R (.inf w)))
  refine (Embeddings.finite_of_norm_le K ℂ (exp C)).of_injOn ?_ (mul_right_injective₀ ha0).injOn
  intro x hx
  refine ⟨(FinPlace.isIntegral_iff _).mpr (fun v => ?_), fun φ => ?_⟩
  · rw [map_mul]
    refine (mul_le_mul ((FinPlace.mem_idealOfBox hf _).mp ha v) (hx (.fin v))
      (v.abv.nonneg _) (exp_pos _).le).trans ?_
    rw [← exp_add, neg_add_cancel, exp_zero]
  · rw [map_mul, norm_mul]
    exact (mul_le_mul_of_nonneg_left (hx (.inf (.mk φ))) (norm_nonneg _)).trans (hC (.mk φ))

variable {V : Type*}
variable {g : Place K → V → ℝ} {E : Place K → ℝ}

theorem ball_mono : Monotone (ball g) :=
  fun _ _ h _ hx v => (hx v).trans (exp_le_exp.mpr (arch_mono v h))

variable [AddCommGroup V] [Module K V]

theorem Good.zero_mem_ball (hg : Good g) (t) : (0 : V) ∈ ball g t :=
  fun v => (hg.map_zero v).trans_le (exp_pos _).le

theorem Good.height_le_of_mem (hg : Good g) {x : V} {t : ℝ}
    (hx : x ∈ ball g t) (hne : x ≠ 0) : height g x ≤ t :=
  (hg.height_le hne (light_arch t) hx).trans_eq (mean_arch _)

theorem Good.finite [FiniteDimensional K V] (hg : Good g) (t : ℝ) :
    (ball g t).Finite := by
  let b := Module.finBasis K V
  obtain ⟨E, hE, hl⟩ := hg.lower_finite b.coord
  refine (Set.Finite.pi' (fun _ => finite_box (hE.add (light_arch t)))).of_injOn
    ?_ b.equivFun.injective.injOn
  intro x hx i v
  rw [exp_add]
  exact (hl v x i).trans (mul_le_mul_of_nonneg_left (hx v) (exp_pos _).le)

theorem Good.card_pos [FiniteDimensional K V] (hg : Good g) (t : ℝ) :
    (0 : ℝ) < (ball g t).ncard :=
  Nat.cast_pos.mpr ((Set.ncard_pos (hg.finite t)).mpr ⟨_, hg.zero_mem_ball _⟩)

/-! ## Many scalar multiples -/

theorem Good.cover_smul (hg : Good g) (hE : Rounds g E) {x : V} (hx : x ≠ 0)
    {t : ℝ} (ht : height g x + baseLoss E ≤ t)
    (c : Place K → K) (hc : Function.HasFiniteSupport c) :
    ∃ s : Finset K, exp (finrank ℚ K * (t - height g x - baseLoss E)) < s.card ∧
      ∀ a ∈ s, ∀ v, g v ((a - c v) • x) ≤ exp (arch v (t - 1)) := by
  have h (v) : ∃ r, log (g v x) ≤ r ∧ r ≤ log (g v x) + E v ∧
      (¬ v.IsInf → ∃ a, v.abv a = exp r) := by
    by_cases hv : v.IsInf
    · exact ⟨_, le_rfl, le_add_of_nonneg_right (hE.nonneg v), fun hf => absurd hv hf⟩
    obtain ⟨a, ha, ha'⟩ := hE.up v hv x
    have ha0 := (hg.pos v hx).trans_le ha
    exact ⟨_, log_le_log (hg.pos v hx) ha,
      log_le_of_le_exp_mul ha0 ha', fun _ => ⟨a, (exp_log ha0).symm⟩⟩
  choose r rl ru rf using h
  have hr : Light r := by
    rw [light_iff_eventually]
    filter_upwards [(hg.light_log x).eventually, hE.light.eventually] with v h₁ h₂
    linarith [rl v, ru v]
  have hR := (hasMean_arch (t - 1)).sub hr.hasMean
  have hr' := hr.hasMean.le ((hg.hasMean_height x).add hE.light.hasMean) ru
  obtain ⟨s, hcard, hs⟩ := cover_many hR.light
    (fun v hv => by
      obtain ⟨a, ha⟩ := rf v hv
      exact ⟨a⁻¹, by rw [map_inv₀, ha, arch_eq_zero hv, zero_sub, exp_neg]⟩)
    c ((show ∀ᶠ v in cofinite, c v = 0 from hc).mono (fun v hv => by simp [hv]))
    (show 0 ≤ t - height g x - baseLoss E by linarith)
    (by rw [hR.eq, baseLoss]; linarith)
  refine ⟨s, hcard, fun a ha v => ?_⟩
  rw [hg.smul]
  refine (mul_le_mul (hs a ha v)
    ((log_le_iff_le_exp (hg.pos v hx)).mp (rl v))
    (hg.nonneg v _) (exp_pos _).le).trans ?_
  rw [← exp_add, sub_add_cancel]

theorem Good.represent (hg : Good g) (hE : Rounds g E) (x : V) :
    ∃ a : K, a ≠ 0 ∧ a • x ∈ ball g (height g x + fieldLoss K + mean E) := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨1, one_ne_zero, by rw [smul_zero]; exact hg.zero_mem_ball _⟩
  obtain ⟨s, hcard, hs⟩ := hg.cover_smul hE hx le_rfl _ (Function.hasFiniteSupport_zero)
  rw [add_sub_cancel_left, sub_self, mul_zero, exp_zero, Nat.one_lt_cast] at hcard
  obtain ⟨a, ha, hne⟩ := (Finset.one_lt_card_iff_nontrivial.mp hcard).exists_ne 0
  refine ⟨a, hne, ball_mono (a := height g x + baseLoss E - 1)
    (by unfold baseLoss; linarith) (fun v => ?_)⟩
  simpa using hs a ha v

theorem Good.discrete [FiniteDimensional K V] (hg : Good g) :
    DiscreteCost K Set.univ (height g) where
  span := Submodule.span_univ
  finite t := by
    obtain ⟨E, hE⟩ := hg.exists_rounds
    refine ((hg.finite (t + fieldLoss K + mean E)).image (height g)).subset ?_
    rintro _ ⟨x, ⟨_, hx⟩, rfl⟩
    obtain ⟨a, ha, ha'⟩ := hg.represent hE x
    exact ⟨_, ball_mono (by gcongr) ha', hg.height_smul ha x⟩

/-! ## Counting in fibers -/

theorem exists_step_gap (w : FinPlace K) {r : ℝ} (hr : 0 < r) :
    ∃ t : ℝ, r < t ∧ ∀ a, w.abv a < t → w.abv a ≤ r := by
  obtain ⟨i, hl, hu⟩ := exists_mem_Ico_zpow hr w.one_lt_step
  refine ⟨_, hu, fun a ha => ?_⟩
  rcases eq_or_ne a 0 with rfl | ha0
  · simpa using hr.le
  rw [w.abv_eq_step ha0, zpow_lt_zpow_iff_right₀ w.one_lt_step, Int.lt_add_one_iff] at ha
  rw [w.abv_eq_step ha0]
  exact (zpow_right_mono₀ w.one_lt_step.le ha).trans hl

omit [NumberField K] in
theorem sub_of_mkQ_eq {x y z : V} (e : (K ∙ x).mkQ y = (K ∙ x).mkQ z) :
    ∃ a : K, a • x = y - z :=
  Submodule.mem_span_singleton.mp ((Submodule.Quotient.mk_eq_zero (K ∙ x)).mp (by
    rw [← Submodule.mkQ_apply, map_sub, e, sub_self]))

theorem IsGauge.lift_eq_of_nonarch {x : V} {v : Place K} {f : V → ℝ} (hf : IsGauge v f)
    (hv : ¬ v.IsInf) (hx : x ≠ 0) (y : V ⧸ (K ∙ x)) :
    ∃ z, (K ∙ x).mkQ z = y ∧ f z = Gauge.quotient f (K ∙ x).mkQ y := by
  match v with
  | .inf _ => exact (hv rfl).elim
  | .fin w =>
    have hp := (K ∙ x).mkQ_surjective
    have hq := hf.quotient hp
    rcases eq_or_ne y 0 with rfl | hy
    · exact ⟨0, by rw [map_zero], by rw [hf.map_zero, hq.map_zero]⟩
    have hx' := hf.pos hx
    obtain ⟨t, ht, h⟩ := exists_step_gap w (div_pos (hq.pos hy) hx')
    obtain ⟨z, e, hzt⟩ := exists_lift_lt hp ((div_lt_iff₀ hx').mp ht)
    refine ⟨z, e, le_antisymm ?_ (by rw [← e]; exact hf.quotient_le ..)⟩
    by_contra! hz
    obtain ⟨u, e', hu⟩ := exists_lift_lt hp hz
    obtain ⟨a, ha⟩ := sub_of_mkQ_eq (e.trans e'.symm)
    have eaz : w.abv a * f x = f z := by
      rw [show w.abv a * f x = f (a • x) from (hf.smul ..).symm, ha, sub_eq_add_neg]
      refine le_antisymm ((hf.nonarch hv ..).trans
        (max_le le_rfl ((hf.map_neg _).trans_le hu.le))) ?_
      exact (le_max_iff.mp ((show f z = f (z + -u + u) by rw [neg_add_cancel_right]).trans_le
        (hf.nonarch hv ..))).resolve_right hu.not_ge
    have hle := (le_div_iff₀ hx').mp (h a ((mul_lt_mul_iff_left₀ hx').mp (eaz.trans_lt hzt)))
    exact hz.not_ge (eaz.symm.trans_le hle)

theorem Rounds.quotient_line (hE : Rounds g E) (hg : Good g) {x : V} (hx : x ≠ 0) :
    Rounds (fun v => quotient (g v) (K ∙ x).mkQ) E where
  light := hE.light
  nonneg := hE.nonneg
  up v hv y := by
    obtain ⟨z, -, e⟩ := (hg.isGauge v).lift_eq_of_nonarch hv hx y
    rw [← e]; exact hE.up v hv z

theorem Good.fiber_many (hg : Good g) (hE : Rounds g E) {x : V} (hx : x ≠ 0)
    {t : ℝ} (ht : height g x + baseLoss E ≤ t) {s r : ℝ} (hr : exp s + exp t ≤ exp r)
    {y : V ⧸ (K ∙ x)} (hy : y ∈ ball (fun v => Gauge.quotient (g v) (K ∙ x).mkQ) s) :
    ∃ u : Finset V, exp (finrank ℚ K * (t - height g x - baseLoss E)) ≤ u.card ∧
      ∀ z ∈ u, z ∈ ball g r ∧ (K ∙ x).mkQ z = y := by
  have hp := (K ∙ x).mkQ_surjective
  obtain ⟨z, hz⟩ := hp y
  let B (v : Place K) := exp (arch v s) + arch v (exp t / 2)
  have lift (v) : ∃ w, (K ∙ x).mkQ w = y ∧ g v w ≤ B v := by
    by_cases hv : IsArch v
    · obtain ⟨w, hw, h⟩ := exists_lift_lt hp (c := B v)
        ((hy v).trans_lt (lt_add_of_pos_right _ (by rw [arch_eq hv]; positivity)))
      exact ⟨w, hw, h.le⟩
    · obtain ⟨w, hw, e⟩ := (hg.isGauge v).lift_eq_of_nonarch hv hx y
      exact ⟨w, hw, e.trans_le ((hy v).trans (by simp [B, arch_eq_zero hv]))⟩
  choose a ha using (show ∀ v, ∃ a : K, g v (z + a • x) ≤ B v by
    intro v
    obtain ⟨w, hw, h⟩ := lift v
    obtain ⟨a, e⟩ := sub_of_mkQ_eq (hw.trans hz.symm)
    exact ⟨a, by rw [e, add_sub_cancel]; exact h⟩)
  let c (v) := if g v z ≤ B v then 0 else a v
  have hc (v) : g v (z + c v • x) ≤ B v := by
    unfold c; split
    · rwa [zero_smul, add_zero]
    · exact ha v
  have hcf : ∀ᶠ v in cofinite, c v = 0 := by
    obtain ⟨F, hF, h⟩ := hg.upper z
    filter_upwards [hF.eventually, (light_arch s).eventually,
      (light_arch (exp t / 2)).eventually] with v h1 h2 h3
    exact ite_eq_left ((h v).trans (by simp [B, h1, h2, h3]))
  obtain ⟨u, hcard, hu⟩ := hg.cover_smul hE hx ht c hcf
  have inj : Function.Injective (fun b : K => z + b • x) :=
    fun _ _ h => smul_left_injective K hx (add_left_cancel h)
  refine ⟨u.image (fun b => z + b • x), by
    rw [Finset.card_image_of_injective _ inj]; exact hcard.le, ?_⟩
  intro w hw
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hw
  refine ⟨fun v => ?_, ?_⟩
  · rw [show z + b • x = z + c v • x + (b - c v) • x by
      rw [sub_smul]; abel]
    by_cases hv : IsArch v
    · refine ((hg.seminorm v).add_le ..).trans
        ((add_le_add (hc v) (hu b hb v)).trans ?_)
      have hhalf : exp (t - 1) ≤ exp t / 2 := by
        rw [exp_sub]
        gcongr
        linarith [add_one_le_exp (1:ℝ)]
      simp only [B, arch_eq hv]
      linarith only [hr, hhalf]
    · exact ((hg.seminorm v).nonarch hv ..).trans
        ((max_le_max (hc v) (hu b hb v)).trans (by simp [B, arch_eq_zero hv]))
  · have : (K ∙ x).mkQ x = 0 := (Submodule.Quotient.mk_eq_zero _).mpr
      (Submodule.mem_span_singleton_self _)
    rw [map_add, map_smul, this, smul_zero, add_zero, hz]

/-! ## Asymptotic lower count -/

private theorem card_lower {X Y : Type*} [DecidableEq Y] {s : Set X} {u : Set Y}
    (hs : s.Finite) (hu : u.Finite) (f : X → Y) {C : ℝ}
    (h : ∀ y ∈ u, ∃ w : Finset X, C ≤ w.card ∧ ∀ x ∈ w, x ∈ s ∧ f x = y) :
    u.ncard * C ≤ s.ncard := by
  rw [Set.ncard_eq_toFinset_card s hs, Set.ncard_eq_toFinset_card u hu]
  calc
    _ = ∑ _ ∈ hu.toFinset, C := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ y ∈ hu.toFinset, ({x ∈ hs.toFinset | f x = y}.card : ℝ) := by
      refine Finset.sum_le_sum (fun y hy => ?_)
      obtain ⟨w, hw, hw'⟩ := h y (hu.mem_toFinset.mp hy)
      exact hw.trans (Nat.cast_le.mpr (Finset.card_le_card (fun x hx =>
        Finset.mem_filter.mpr ⟨hs.mem_toFinset.mpr (hw' x hx).1, (hw' x hx).2⟩)))
    _ ≤ _ := by
      rw [← Nat.cast_sum, Finset.sum_card_fiberwise_eq_card_filter]
      exact Nat.cast_le.mpr (Finset.card_filter_le ..)

variable [FiniteDimensional K V]

theorem Good.logCount_nonneg (hg : Good g) (t : ℝ) : 0 ≤ logCount g t :=
  div_nonneg (log_nonneg (by exact_mod_cast Nat.cast_pos.mp (hg.card_pos t))) finrank_pos.le

theorem Good.logCount_le_iff (hg : Good g) (t r : ℝ) :
    logCount g t ≤ r ↔ (ball g t).ncard ≤ exp (finrank ℚ K * r) := by
  rw [logCount, div_le_iff₀' finrank_pos, log_le_iff_le_exp (hg.card_pos t)]

theorem Good.le_logCount_iff (hg : Good g) (t r : ℝ) :
    r ≤ logCount g t ↔ exp (finrank ℚ K * r) ≤ (ball g t).ncard := by
  rw [logCount, le_div_iff₀' finrank_pos, le_log_iff_exp_le (hg.card_pos t)]

theorem Good.fiber_count (hg : Good g) (hE : Rounds g E) {x : V} (hx : x ≠ 0)
    {t : ℝ} (ht : height g x + baseLoss E ≤ t) {s r : ℝ} (hr : exp s + exp t ≤ exp r) :
    logCount (fun v => Gauge.quotient (g v) (K ∙ x).mkQ) s +
      (t - height g x - baseLoss E) ≤ logCount g r := by
  have hq := hg.quotient (K ∙ x).mkQ_surjective
  rw [hg.le_logCount_iff, mul_add, exp_add]
  exact (mul_le_mul_of_nonneg_right ((hq.le_logCount_iff s _).mp le_rfl)
    (exp_pos _).le).trans (card_lower (hg.finite r) (hq.finite s) (K ∙ x).mkQ
      (fun _ => hg.fiber_many hE hx ht hr))

theorem Good.eventually_le_logCount (hg : Good g) (hE : Rounds g E)
    {N : ℝ} (hN : finrank K V ≤ N) :
    ∀ᶠ t in atTop,
      finrank K V * (t - baseLoss E - log N) - cost g ≤
        logCount g (t + log (finrank K V + 1)) := by
  induction hr : finrank K V using Nat.strong_induction_on generalizing V with
  | h n ih =>
    cases subsingleton_or_nontrivial V
    · refine Eventually.of_forall fun t => ?_
      rw [cost_subsingleton, ← hr, Module.finrank_zero_of_subsingleton,
        Nat.cast_zero, zero_mul, sub_zero]
      exact hg.logCount_nonneg _
    obtain ⟨x, hx⟩ := exists_ne (0 : V)
    have hq := hg.quotient (K ∙ x).mkQ_surjective
    have hE' := hE.quotient_line hg hx
    have h1 : finrank K (K ∙ x) = 1 := finrank_span_singleton hx
    have hn := (K ∙ x).finrank_quotient_add_finrank
    rw [h1] at hn
    have hN' : finrank K (V ⧸ (K ∙ x)) ≤ N :=
      le_trans (Nat.cast_le.mpr (by omega)) hN
    have ih' := ih _ (show finrank K (V ⧸ (K ∙ x)) < n by omega) hq hE' hN' rfl
    filter_upwards [ih', eventually_ge_atTop (height g x + baseLoss E)] with t hi ht
    let z : K ∙ x := ⟨x, Submodule.mem_span_singleton_self x⟩
    have hc := hg.le_cost_submodule_quotient (K ∙ x)
    rw [(hg.submodule _).cost_line h1 (show z ≠ 0 from fun h => hx (congrArg Subtype.val h)),
      h1, Nat.cast_one, one_mul] at hc
    change height g x + _ ≤ _ at hc
    rw [← hr, ← hn, Nat.cast_add, Nat.cast_one]
    refine le_trans ?_ (hg.fiber_count hE hx ht (s := t + log (finrank K (V ⧸ (K ∙ x)) + 1))
      (by rw [exp_add, exp_add, exp_log (by positivity), exp_log (by positivity), mul_add _ _ 1,
        mul_one]; ring_nf; exact le_rfl))
    linear_combination hi + hc + log_le_log (Nat.cast_pos.mpr (by omega)) hN

/-! ## Parity upper bound -/

theorem finrank_span_int {S : Set V} (hS : S.Finite)
    (W : Submodule K V) (h : S ⊆ W) :
    finrank ℤ (Submodule.span ℤ S) ≤ finrank K W * finrank ℚ K := by
  have : Module.IsTorsionFree ℤ V := Module.IsTorsionFree.trans K
  have := Module.Finite.span_of_finite ℤ hS
  let b := Module.finBasis ℤ (Submodule.span ℤ S)
  let f : Submodule.span ℤ S →ₗ[ℤ] W :=
    Submodule.inclusion (p' := W.restrictScalars ℤ) (Submodule.span_le.mpr h)
  have hf := b.linearIndependent.map' f (LinearMap.ker_eq_bot.mpr (Submodule.inclusion_injective _))
  let := Module.compHom W (algebraMap ℚ K)
  have : Module.Finite ℚ W := Module.Finite.trans K _
  rw [mul_comm, Module.finrank_mul_finrank, ← Fintype.card_fin (finrank ℤ _)]
  exact ((LinearIndependent.iff_fractionRing ℤ ℚ).mp hf).fintype_card_le_finrank

theorem Good.finrank_ball (hg : Good g) (t) :
    finrank ℤ (Submodule.span ℤ (ball g t)) ≤
      finrank K (lowSpan K Set.univ (height g) t) * finrank ℚ K := by
  refine finrank_span_int (hg.finite t) _ (fun x hx => ?_)
  rcases eq_or_ne x 0 with rfl | h
  · exact Submodule.zero_mem _
  exact mem_lowSpan (Set.mem_univ _) (hg.height_le_of_mem hx h)

omit [FiniteDimensional K V] in
theorem Good.half (hg : Good g) (t) (x)
    (hx : x ∈ Submodule.span ℤ (ball g t)) (h : x + x ∈ ball g t) :
    x ∈ ball g (t - log 2) := by
  intro v
  by_cases hv : IsArch v
  · have h' := h v
    have h2 : abv v 2 = 2 := by
      match v with
      | .inf w =>
        change w 2 = _
        rw [← Rat.cast_ofNat, w.map_ratCast]; change |((2:ℚ):ℝ)| = 2; norm_num
      | .fin w => simp at hv
    rw [← two_smul K, hg.smul, h2, arch_eq hv] at h'
    rw [arch_eq hv, exp_sub, exp_log (by norm_num)]
    exact (le_div_iff₀' zero_lt_two).mpr h'
  · let S : AddSubgroup V :=
      { carrier := {x | g v x ≤ 1}
        zero_mem' := (hg.map_zero v).trans_le zero_le_one
        add_mem' := fun ha hb => ((hg.seminorm v).nonarch hv ..).trans (max_le ha hb)
        neg_mem' := fun ha => ((hg.seminorm v).map_neg _).trans_le ha }
    rw [arch_eq_zero hv, exp_zero]
    have hs : Submodule.span ℤ (ball g t) ≤ S.toIntSubmodule :=
      Submodule.span_le.mpr fun y hy =>
        (hy v).trans (by rw [arch_eq_zero hv, exp_zero])
    exact hs hx

theorem Good.bound (hg : Good g) (t) :
    ∀ (Y : Set V), Y.Finite → (∀ x ∈ Y, ∀ y ∈ Y, x - y ∈ ball g t) →
      Y.ncard ≤ exp (finrank ℚ K * profile g (t + log 2)) := by
  have : Module.IsTorsionFree ℤ V := Module.IsTorsionFree.trans K
  have hsplit := Parity.count (Finset.range (finrank K V)) (finrank ℚ K) (ball g)
    (fun s i => exp (s - minHeight g i)) (· - log 2)
    (fun s i => by
      rw [sub_right_comm, exp_sub, exp_log (by norm_num), mul_div_cancel₀ _ two_ne_zero])
    hg.finite hg.half (fun s => by
      simp only [one_le_exp_iff, sub_nonneg]
      rw [minHeight, hg.discrete.range_filter, Finset.card_range]
      exact hg.finrank_ball s) t
  intro Y hY h
  rw [exp_nat_mul, profile, exp_sum]
  refine (hsplit.ncard_le hY h).trans_eq (congrArg (· ^ finrank ℚ K)
    (Finset.prod_congr rfl (fun i _ => ?_)))
  rw [exp_monotone.map_max, exp_zero, add_comm t, add_sub_assoc, exp_add, exp_log (by norm_num)]

omit [FiniteDimensional K V] in
theorem profile_le {s t r : ℝ} (hr : 0 ≤ r) (h : s ≤ t + r) :
    profile g s ≤ profile g t + finrank K V * r := by
  have e : ∑ _ ∈ Finset.range (finrank K V), r = finrank K V * r := by simp
  rw [profile, profile, ← e, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => max_le
    (add_nonneg (le_max_left ..) hr)
    (le_trans (by linarith) (add_le_add_left (le_max_right ..) r))

theorem Good.logCount_le (hg : Good g) (t) :
    logCount g t ≤ profile g t + finrank K V * 2 := by
  have hlog : log 2 ≤ 1 := (log_le_iff_le_exp zero_lt_two).mpr (by linarith [add_one_le_exp (1:ℝ)])
  refine le_trans ?_ (profile_le (s := t + log 2 + log 2) zero_le_two (by linarith))
  refine (hg.logCount_le_iff ..).mpr (hg.bound _ _ (hg.finite t) ?_)
  intro x hx y hy v
  by_cases hv : IsArch v
  · refine ((hg.seminorm v).sub_le ..).trans ((add_le_add (hx v) (hy v)).trans ?_)
    rw [arch_eq hv, arch_eq hv, exp_add, exp_log (by norm_num), mul_two]
  · rw [sub_eq_add_neg, arch_eq_zero hv, ← arch_eq_zero hv t]
    exact ((hg.seminorm v).nonarch hv ..).trans
      (max_le (hx v) (((hg.seminorm v).map_neg y).trans_le (hy v)))

/-! ## Counting for all radii -/

/-! ## Sum of minima -/

theorem Good.cost_le_sum_min (hg : Good g) :
    cost g ≤ ∑ i ∈ Finset.range (finrank K V), minHeight g i := by
  obtain ⟨b, -, he⟩ := hg.discrete.exists_basis rfl
  rw [← Fin.sum_univ_eq_sum_range]
  exact (hg.cost_le_sum_height b).trans_eq (Finset.sum_congr rfl (fun i _ => he i))

theorem Good.sum_minHeight (hg : Good g) (hE : Rounds g E) :
    (∑ i ∈ Finset.range (finrank K V), minHeight g i) - cost g ∈
      Set.Icc 0 (finrank K V * loss (finrank K V) E) := by
  refine ⟨sub_nonneg.mpr hg.cost_le_sum_min, ?_⟩
  obtain ⟨C, hC⟩ := ((Finset.range (finrank K V)).finite_toSet.image (minHeight g)).bddAbove
  have hlog := log_nonneg (show 1 ≤ (finrank K V:ℝ)+1 by simp)
  obtain ⟨t, ht, h⟩ := ((eventually_ge_atTop C).and
    (hg.eventually_le_logCount hE (N := finrank K V + 1) (by simp))).exists
  have h' := h.trans (hg.logCount_le _)
  have he i (hi : i ∈ Finset.range (finrank K V)) :
      max 0 (t + log (finrank K V + 1) - minHeight g i) =
        t + log (finrank K V + 1) - minHeight g i :=
    max_eq_right (sub_nonneg.mpr ((hC ⟨i, hi, rfl⟩).trans
      (ht.trans (le_add_of_nonneg_right hlog))))
  rw [profile, Finset.sum_congr rfl he, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul] at h'
  have he' : baseLoss E + 2 * log (finrank K V + 1) + 2 ≤ loss (finrank K V) E := by
    unfold baseLoss loss; linarith only [hlog]
  linear_combination h' + (finrank K V : ℝ) * he'

end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_NeutralSubstitution_Minkowski
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ScaledModel.countablyIncomplete _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.freq_zero _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.cp_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.cp_one _root_.OAI.NumberTheory.Beal.ScaledModel.cp_zero _root_.OAI.NumberTheory.Beal.ScaledModel.red_emb _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.Weighted.mem_overPrimes _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Beal.Jets.Fontaine.v_abv
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.NeutralSubstitution

open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

open OAI.NumberTheory.Transcendence.Arith.Gauge
open Module (finrank)

private theorem small {g : Place K → Row K → ℝ} (hg : Good g)
    {E} (hE : Rounds g E) :
    ∃ x ≠ 0, x ∈ ball g (cost g / 2 + (loss 2 E + fieldLoss K + mean E)) := by
  have hn : finrank K (Row K) = 2 := by simp [Row]
  have hs := (hg.sum_minHeight hE).2
  rw [hn] at hs
  norm_num [Finset.sum_range_succ] at hs
  have hm : minHeight g 0 ≤ minHeight g 1 :=
    hg.discrete.minimum_mono zero_le_one (by rw [hn]; decide)
  obtain ⟨x, -, hx, hx'⟩ := hg.discrete.exists_eq (i := 0) (by rw [hn]; decide)
  obtain ⟨c, hc, hx''⟩ := hg.represent hE x
  exact ⟨c • x, smul_ne_zero hc hx, ball_mono (by rw [hx']; linarith) hx''⟩

namespace Box

variable (B : Box K) (v : FinPlace K)

omit [NumberField K] in
private lemma det_eq : (Pi.basisFun K _).det B.b = B.det := by
  simp only [Pi.basisFun_repr, Module.Basis.det_apply, Matrix.det_fin_two,
    Module.Basis.toMatrix_apply, det, mul_comm]

lemma integral_std {x : Row K} (h : Contains std v x) (i : Fin 2) :
    v.abv (x i) ≤ 1 := by
  obtain ⟨c, hc, rfl⟩ := h
  simpa [std, Finset.sum_apply, Pi.single_apply] using hc i

local notation "stdBasis" => Pi.basisFun K (Fin 2)

private lemma gauge (hd : B.UnitDet v) :
    ∃ g, IsGauge v.place g ∧ logDet v.place g stdBasis ≤ -B.vol ∧
      (B.Exact v → ∀ x, ∃ a : K, v.abv a = g x) ∧
      (B = std → g = Gauge.sup v.place) ∧ ∀ x, g x ≤ 1 → B.Contains v x := by
  rw [UnitDet, ← det_eq] at hd
  obtain ⟨b, hb⟩ := exists_basis_det stdBasis (x := B.b) (by
    intro h
    rw [h, map_zero] at hd
    exact zero_ne_one hd)
  let g (x : Row K) := ⨆ i, exp (-B.w i) * v.abv (b.repr x i)
  have hs : IsSeminorm v.place g :=
    isSeminorm_iSup (fun i =>
      ((isSeminorm_abv v.place).comp (b.coord i)).scale (exp_pos _).le)
      (fun _ => Set.finite_range _ |>.bddAbove)
  have hl x i : v.abv (b.repr x i) ≤ exp (B.w i) * g x := by
    rw [← inv_mul_le_iff₀ (exp_pos _), ← exp_neg]
    exact le_ciSup (f := fun i => exp (-B.w i) * v.abv (b.repr x i))
      (Set.finite_range _ |>.bddAbove) i
  obtain ⟨c, hc⟩ := exists_exp_upper (exp ∘ B.w)
  have hg : IsGauge v.place g := isGauge_of_basis hs b c fun x i =>
    (hl x i).trans (mul_le_mul_of_nonneg_right (hc i) (hs.nonneg x))
  refine ⟨g, hg, ?_, ?_, ?_, ?_⟩
  · have hd' : abv v.place ((stdBasis).det b) = 1 := by rw [hb]; exact hd
    have h := hg.logDet_change stdBasis b
    rw [hd', log_one, add_zero] at h
    rw [← h, vol, ← Finset.sum_neg_distrib]
    refine hg.logDet_le_of_basis b _ fun i => ciSup_le fun j => ?_
    by_cases h : i = j
    · simp [h]
    · simp [h, (exp_pos _).le]
  · intro e x
    choose a ha using e
    simpa [Gauge.sup, g, ha, exp_neg] using
      sup_mem_value v.place (fun i => (a i)⁻¹ * b.repr x i)
  · rintro rfl
    have hb' : b = stdBasis := DFunLike.coe_injective hb
    funext x
    simp [g, hb', std, Gauge.sup]
  · intro x hx
    exact ⟨_, fun i => (hl x i).trans (mul_le_of_le_one_right (exp_pos _).le hx),
      by rw [← hb, b.sum_repr]⟩

/-- Minkowski bound.

Given local boxes with frames of unit determinant at the finite places, find
a simultaneous nonzero row whose archimedean size (sup norm) is controlled
by mean log-volume. The constant is uniform if the radii are realizable off
a fixed finite set; the boxes are standard off a variable finite set. -/
lemma minkowski (A : Set (FinPlace K)) (hA : A.Finite) :
    ∃ C : ℝ, ∀ (F : FinPlace K → Box K),
      (∀ᶠ v in cofinite, F v = std) →
      (∀ v, (F v).UnitDet v) →
      (∀ v ∉ A, (F v).Exact v) →
      ∀ {r : Place K → ℝ} {m}, HasMean r m →
        (∀ v, r (.fin v) ≤ (F v).vol) → (∀ v, r (.inf v) ≤ 0) →
        ∃ x : Row K, x ≠ 0 ∧ (∀ v, (F v).Contains v x) ∧
          ∀ (v : InfinitePlace K) (i : Fin 2), v (x i) ≤ exp (C - m / 2) := by
  obtain ⟨E, -, -, hE⟩ := exists_roundBudget _ (hA.image Place.fin)
  refine ⟨loss 2 E + fieldLoss K + mean E, ?_⟩
  intro F hc hd he r m hm hf hi
  choose g hg hd' he' hc' hbox using fun v => (F v).gauge v (hd v)
  let G : Place K → Row K → ℝ
    | .inf v => Gauge.sup (.inf v : Place K)
    | .fin v => g v
  have hG : Good G := by
    refine good_of_eventuallyEq ?_ good_sup (Place.eventually_iff_fin.mpr ?_)
    · rintro (v | v)
      · exact isGauge_sup _
      · exact hg v
    · exact hc.mono hc'
  have hcst : cost G ≤ -m := by
    refine (hG.hasMean_logDet stdBasis).le hm.neg ?_
    rintro (v | v)
    · exact (logDet_sup_le_zero _).trans (neg_nonneg.mpr <| hi v)
    · exact (hd' v).trans (neg_le_neg (hf v))
  have heG := hE G hG.nonneg (by
    rintro (v | v) hv hi
    · simp at hi
    · exact he' v (he v fun h => hv ⟨v, h, rfl⟩))
  obtain ⟨x, hx, hx'⟩ := small hG heG
  refine ⟨x, hx, fun v => hbox v x ?_, fun v i => ?_⟩
  · simpa [arch] using hx' (.fin v)
  · refine (Gauge.le_sup (.inf v : Place K) x i).trans <|
      (hx' (.inf v)).trans <| exp_le_exp.mpr ?_
    rw [arch_eq (by simp)]
    linarith

end Box
end OAI.NumberTheory.Beal.NeutralSubstitution
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_NeutralSubstitution_LocalBoxes
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.Eisenstein.instEuclideanDomain _root_.OAI.NumberTheory.Beal.ScaledModel.countablyIncomplete _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.leaf_hi _root_.OAI.NumberTheory.Beal.Angle.leaf_lo _root_.OAI.NumberTheory.Beal.Calibration.State.X_splice _root_.OAI.NumberTheory.Beal.Calibration.State.Z_splice _root_.OAI.NumberTheory.Beal.Calibration.State.scale_ask _root_.OAI.NumberTheory.Beal.Calibration.State.splice_splice _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.Chart.len _root_.OAI.NumberTheory.Beal.Jets.freq_zero _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.cp_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.cp_one _root_.OAI.NumberTheory.Beal.ScaledModel.cp_zero _root_.OAI.NumberTheory.Beal.ScaledModel.red_emb _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.Sensor.bandAt_scale _root_.OAI.NumberTheory.Beal.Sensor.bandAt_zero _root_.OAI.NumberTheory.Beal.Sensor.prob_scale _root_.OAI.NumberTheory.Beal.Sensor.ratio_bandAt _root_.OAI.NumberTheory.Beal.Sensor.ratio_scale _root_.OAI.NumberTheory.Beal.Weighted.mem_overPrimes _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_win _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Beal.Jets.Fontaine.v_abv
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.NeutralSubstitution

open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

open OAI.NumberTheory.Transcendence.Arith.Gauge Spectral

section mean

lemma finitePart_mean (S : Finset (FinPlace K)) (f : FinPlace K → ℝ) :
    HasMean (finitePart S f) (∑ v ∈ S, v.place.weight * f v) := by
  have hl : Light (finitePart S f) := by
    rw [light_iff_eventually, Place.eventually_iff_fin]
    filter_upwards [S.finite_toSet.eventually_cofinite_notMem] with v hv
    exact ite_eq_right hv
  refine ⟨hl, ?_⟩
  have hs : Function.HasFiniteSupport (fun v => v.weight * finitePart S f v) :=
    hl.hasFiniteSupport.mul_right _
  rw [mean_place, Place.finsum_split hs]
  simp only [finitePart, mul_zero, Finset.sum_const_zero, zero_add]
  rw [finsum_eq_sum_of_support_subset _ (s := S)]
  · exact Finset.sum_congr rfl fun v hv => by simp [hv]
  · intro v hv
    by_contra h
    change v ∉ S at h
    exact hv (by simp [h])

variable (K) in
lemma primePart_mean (P : Finset Nat.Primes) (f : Nat.Primes → ℝ) :
    HasMean (primePart (K := K) P f) (∑ p ∈ P, f p) := by
  let g : Option Nat.Primes → ℝ
    | none => 0
    | some p => if p ∈ P then f p else 0
  have hs : Function.support g ⊆ ↑(P.image some) := by
    rintro (_|p) h
    · exact (h rfl).elim
    · by_cases hp : p ∈ P
      · exact Finset.mem_image_of_mem _ hp
      · exact (h (ite_eq_right hp)).elim
  have hf : Function.HasFiniteSupport g := Finset.finite_toSet _ |>.subset hs
  rw [show primePart P f = (fun v : Place K => g v.base) by funext v; cases v <;> rfl]
  refine ⟨Place.hasFiniteSupport_base hf, ?_⟩
  rw [mean_place, Place.weighted_base K hf, finsum_eq_sum_of_support_subset _ hs,
    Finset.sum_image (Option.some_injective _).injOn]
  exact Finset.sum_congr rfl fun _ hp => ite_eq_left hp

lemma finite_primes (P : Finset Nat.Primes) :
    {v : FinPlace K | v.resPrime ∈ P}.Finite :=
  P.finite_toSet.preimage' (fun p _ =>
    (FinPlace.finite_resPrime K p.val).subset fun _ h => congrArg Subtype.val h)

/-- Large denominator places avoid any exceptional set. -/
lemma denominators_eventually (I : Band) {Q : FinPlace K → Prop} (h : ∀ᶠ v in cofinite, Q v) :
    ∃ B : ℝ, ∀ D : Band, B ≤ D.lo → ∀ v, v.resPrime ∈ denominators I D → Q v := by
  obtain ⟨a, ha⟩ := ((eventually_cofinite.mp h).image
    (fun v => (v.resPrime.val : ℝ))).bddAbove
  obtain ⟨B, hB⟩ := denominators_large I (a + 1)
  refine ⟨B, fun D hD v hv => ?_⟩
  by_contra hq
  exact (hB D hD _ hv).not_gt ((ha ⟨v, hq, rfl⟩).trans_lt (lt_add_one _))

end mean

omit [NumberField K] in
lemma flagBox_det (F : Flag) (D : Band) :
    (flagBox (K := K) F D).det = 1 := by
  simpa [flagBox, Box.det, Matrix.det_fin_two] using congrArg (Int.cast (R := K)) F.det

lemma flagBox_unit (F : Flag) (D : Band) (v : FinPlace K) :
    (flagBox F D).UnitDet v := by simp [Box.UnitDet, flagBox_det]

omit [NumberField K] in
lemma flagBox_vol (F : Flag) (D : Band) :
    (flagBox (K := K) F D).vol = (D.lo - D.hi) * (F.w / 2) := by
  simp [Box.vol, flagBox, Fin.sum_univ_two, flagRate, sub_eq_add_neg, add_mul]

lemma flagBox_mono {F : Flag} {D D' : Band} {v : FinPlace K} {x : Row K}
    (hx : (flagBox F D).Contains v x) (h : D' ≤ D) :
    (flagBox F D').Contains v x := by
  obtain ⟨c, hc, hx⟩ := hx
  refine ⟨c, fun i => (hc i).trans <| exp_le_exp.mpr ?_, hx⟩
  have hw := div_nonneg F.w_nonneg zero_le_two
  obtain ⟨hl, hu⟩ := Band.le_iff.mp h
  simp only [flagBox, flagRate]
  split <;> gcongr

lemma flagBox_bound {F : Flag} {D : Band} {v : FinPlace K} {x : Row K}
    (hx : (flagBox F D).Contains v x) (i) :
    v.abv (x i) ≤ exp (D.lo * (F.w / 2)) := by
  obtain ⟨c, hc, rfl⟩ := hx
  have hb (j) : v.abv (c j * (F.mat j i : K)) ≤ exp (D.lo * (F.w / 2)) := by
    rw [map_mul]
    have hm : v.abv (F.mat j i : K) ≤ 1 := by simpa using v.abv_le_one (F.mat j i)
    refine (mul_le_of_le_one_right (v.abv.nonneg _) hm).trans <| (hc j).trans ?_
    apply exp_le_exp.mpr
    simp only [flagBox, flagRate]
    split
    · exact le_rfl
    · exact mul_le_mul_of_nonneg_right
        ((neg_nonpos.mpr D.hi_pos.le).trans D.pos.le) (div_nonneg F.w_nonneg zero_le_two)
  rw [Fin.sum_univ_two, Pi.add_apply]
  exact (v.isNonarchimedean _ _).trans (max_le (hb 0) (hb 1))

lemma flagBox_cross {F : Flag} {D : Band} {v : FinPlace K} {x : Row K}
    (hx : (flagBox F D).Contains v x) :
    v.abv (F.cross x) ≤ exp (-D.hi * (F.w / 2)) := by
  obtain ⟨c, hc, hx⟩ := hx
  have : F.cross x = c 1 := by
    have hd := flagBox_det (K := K) F D
    simp [hx, Flag.cross, flagBox, Fin.sum_univ_two, Flag.α, Box.det] at hd ⊢
    linear_combination c 1 * hd
  rw [this]
  exact hc 1

variable (s : Input K) (φ : FinPlace K → Gal(K/ℚ))

lemma loose_of_integral {v : FinPlace K} {x : Row K} (h : ∀ i, v.abv (x i) ≤ 1) :
    Loose s φ v x :=
  ⟨0, x, by simpa using (exp_pos _).le, h, by simp⟩

lemma Loose.bound {v : FinPlace K} {x : Row K} {s : Input K} {φ}
    (hx : Loose s φ v x) (i) :
    v.abv (x i) ≤ exp (2 * log v.resPrime.val) := by
  obtain ⟨a, b, ha, hb, hx⟩ := hx
  rw [hx i]
  refine (v.isNonarchimedean _ _).trans (max_le ?_ ((hb i).trans ?_))
  · rw [map_mul]
    exact (mul_le_of_le_one_right (v.abv.nonneg _) (v.abv_le_one _)).trans ha
  · exact one_le_exp_iff.mpr (mul_nonneg zero_le_two (prime_log_pos_q852 _).le)

lemma eventually_loose_box :
    ∀ᶠ v in cofinite, ∃ B : Box K, B.UnitDet v ∧ B.Exact v ∧
      B.vol = 2 * log v.resPrime.val ∧ (∀ x, B.Contains v x → Loose s φ v x) := by
  obtain ⟨i, hi⟩ : ∃ i, (s.x i : K) ≠ 0 := by
    by_contra! h
    exact s.x_ne_zero (funext fun i => Subtype.ext (h i))
  have hu : ∀ᶠ v : FinPlace K in cofinite, ∀ τ, v.abv (s.L (s.slot τ) i) = 1 :=
    eventually_all.mpr fun τ => Place.eventually_iff_fin.mp
      (Place.eventually_one (by rw [s.slot_eq]; exact (map_ne_zero _).mpr hi))
  filter_upwards [hu] with v hv
  let B : Box K :=
    { b := ![fun j => (s.L (s.slot (φ v)) j : K), Pi.single (1-i) 1]
      w := ![2 * log v.resPrime.val, 0] }
  refine ⟨B, ?_, ?_, by simp [B, Box.vol, Fin.sum_univ_two], ?_⟩
  · fin_cases i <;> simpa [Box.UnitDet, Box.det, B] using hv (φ v)
  · intro j
    fin_cases j
    · refine ⟨((v.resPrime.val : K)⁻¹)^2, ?_⟩
      simp [v.abv_resPrime, B, two_mul, exp_add, sq, exp_log (prime_pos _)]
    · exact ⟨1, by simp [B]⟩
  · rintro x ⟨c, hc, rfl⟩
    refine ⟨c 0, c 1 • B.b 1, hc 0, ?_, fun j => by rw [Fin.sum_univ_two]; rfl⟩
    intro j
    by_cases hj : j = 1 - i
    · simpa [B, hj] using hc 1
    · simp [B, hj]

variable (S : Finset (FinPlace K)) (D : Band)

variable {s φ S D} in
lemma Admits.restrict {d : ℝ} {D' : Band} {x : Row K} (h : Admits s φ S d D x)
    (hd : 0 ≤ d) (hD : D' ≤ D) : Admits s φ S d D' x where
  ne := h.ne
  small v i := (h.small v i).trans (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (Band.le_iff.mp hD).2) hd))
  fin v := {
    flag hv := flagBox_mono ((h.fin v).flag hv) hD
    integral hv hp := (h.fin v).integral hv (fun he => hp (denominators_anti _ hD he))
    loose := (h.fin v).loose }

lemma denRate_mean : HasMean (denRate s D) (2 * denLog s.band D) := by
  rw [denLog, Finset.mul_sum]
  exact primePart_mean K _ _

lemma denRate_nonneg (v : FinPlace K) : 0 ≤ denRate s D (.fin v) := by
  rw [denRate, primePart]
  split
  · exact mul_nonneg zero_le_two (prime_log_pos_q852 _).le
  · exact le_rfl

variable {s φ S D} in
lemma Local.bound {v : FinPlace K} {x : Row K} (h : Local s φ S D v x) (hv : v ∉ S) (i) :
    v.abv (x i) ≤ exp (denRate s D (.fin v)) := by
  rw [denRate, primePart]
  split
  · exact (h.loose hv).bound _
  · rw [exp_zero]
    exact h.integral hv ‹_› _

lemma flagPart_mean : HasMean (flagPart s S) (flagTotal s S) := finitePart_mean S _

lemma one_box_bound :
    ∃ C B : ℝ, ∀ (D : Band), B ≤ D.lo → ∀ (d : ℝ),
      C - (2 * denLog s.band D + (D.lo - D.hi) * flagTotal s S) / 2 ≤ -D.hi * d →
      ∃ x, Admits s φ S d D x := by
  obtain ⟨C, hC⟩ := Box.minkowski _ S.finite_toSet
  have hns := S.finite_toSet.eventually_cofinite_notMem
  obtain ⟨B, hB⟩ := denominators_eventually s.band (hns.and (eventually_loose_box s φ))
  refine ⟨C, B, ?_⟩
  intro D hD d hd
  have h (v : FinPlace K) :
      ∃ F : Box K, F.UnitDet v ∧ (v ∉ S → F.Exact v) ∧
        denRate s D (.fin v) + (D.lo - D.hi) * flagPart s S (.fin v) ≤ F.vol ∧
        (v ∉ S → v.resPrime ∉ denominators s.band D → F = Box.std) ∧
        (∀ x, F.Contains v x → Local s φ S D v x) := by
    simp only [denRate, primePart, flagPart, finitePart]
    by_cases hp : v.resPrime ∈ denominators s.band D
    · obtain ⟨hn, F, hu, he, hv, hl⟩ := hB D hD v hp
      change v ∉ S at hn
      refine ⟨F, hu, fun _ => he, by simp [hp, hn, hv], by simp [hp], fun x hx => ?_⟩
      exact ⟨fun h => (hn h).elim, fun _ h => (h hp).elim, fun _ => hl _ hx⟩
    by_cases hv : v ∈ S
    · refine ⟨flagBox (s.flag v) D, flagBox_unit .., by simp [hv],
        by simp [hv, hp, flagBox_vol], by simp [hv], fun x hx => ?_⟩
      exact ⟨fun _ => hx, fun h => (h hv).elim, fun h => (h hv).elim⟩
    · refine ⟨Box.std, by simp, by simp, by simp [hv, hp], by simp, fun x hx => ?_⟩
      have hi := Box.integral_std _ hx
      exact ⟨fun h => (hv h).elim, fun _ _ => hi, fun _ => loose_of_integral _ _ hi⟩
  choose F hu he hv hs hl using h
  obtain ⟨x, hx, hf, hi⟩ := hC F
    ((hns.and ((finite_primes _).eventually_cofinite_notMem)).mono
      (fun v h => hs v h.1 h.2))
    hu he ((denRate_mean s D).add ((flagPart_mean s S).const_mul (D.lo - D.hi))) hv
    (by simp [denRate, primePart, flagPart, finitePart])
  exact ⟨x, hx, fun v i => (hi v i).trans (exp_le_exp.mpr hd), fun v => hl v _ (hf v)⟩

open scoped Topology

/-- For any discount strictly below the width, we get an auxiliary row on
every sufficiently narrow and high band. -/
lemma admits_one (hpnt : PrimeEstimate.Result) {d : ℝ} (hd : d < s.band.width) :
    ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ hg : 0 < g,
      ∀ᶠ t in atTop, ∃ x, Admits s φ S d (logBand hg t) x := by
  obtain ⟨C, B, h⟩ := one_box_bound s φ S
  have hnear : ∀ᶠ g in 𝓝 (0 : ℝ),
      0 - (2 * (1 / s.band.lo - exp g / s.band.hi) +
        (1 - exp g) * flagTotal s S) / 2 < -exp g * d := by
    refine ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) ?_
    simp [Band.width] at hd ⊢
    linarith
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds
    (hnear.and (gt_mem_nhds s.band.len_pos))]
    with g hg'
  intro hg
  have hlim := (tendsto_const_nhds (x := C) |>.div_atTop tendsto_exp_atTop).sub
    ((((denLog_limit hpnt s.band hg hg'.2).const_mul 2).add_const
      ((1 - exp g) * flagTotal s S)).div_const 2)
  filter_upwards [hlim.eventually_le_const hg'.1,
    tendsto_exp_atTop.eventually (eventually_ge_atTop B)] with t ht hB
  refine h _ hB _ ?_
  rw [logBand_lo, logBand_hi]
  field_simp at ht ⊢
  linarith

end OAI.NumberTheory.Beal.NeutralSubstitution
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_NeutralSubstitution_Coercive
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ScaledModel.countablyIncomplete _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.leaf_hi _root_.OAI.NumberTheory.Beal.Angle.leaf_lo _root_.OAI.NumberTheory.Beal.Calibration.State.X_splice _root_.OAI.NumberTheory.Beal.Calibration.State.Z_splice _root_.OAI.NumberTheory.Beal.Calibration.State.scale_ask _root_.OAI.NumberTheory.Beal.Calibration.State.splice_splice _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.Chart.len _root_.OAI.NumberTheory.Beal.Jets.freq_zero _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.cp_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.cp_one _root_.OAI.NumberTheory.Beal.ScaledModel.cp_zero _root_.OAI.NumberTheory.Beal.ScaledModel.red_emb _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.Sensor.bandAt_scale _root_.OAI.NumberTheory.Beal.Sensor.bandAt_zero _root_.OAI.NumberTheory.Beal.Sensor.prob_scale _root_.OAI.NumberTheory.Beal.Sensor.ratio_bandAt _root_.OAI.NumberTheory.Beal.Sensor.ratio_scale _root_.OAI.NumberTheory.Beal.Weighted.mem_overPrimes _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_win _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Beal.Jets.Fontaine.v_abv
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.NeutralSubstitution

open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

open OAI.NumberTheory.Transcendence.Arith.Gauge Spectral
open scoped Topology

lemma rowHeight_nonneg (x : Row K) : 0 ≤ rowHeight x := height_sup_nonneg x

variable {s : Input K} {φ : FinPlace K → Gal(K/ℚ)} {S : Finset (FinPlace K)}
  {d : ℝ} {D : Band} {x : Row K}

/-- Combining bounds at flagged places with the other row bounds. -/
lemma Admits.height_estimate (hx : Admits s φ S d D x)
    (f : FinPlace K → ℝ) (hf : ∀ v ∈ S, log (Gauge.sup v.place x) ≤ f v) :
    rowHeight x ≤ -D.hi * d + 2 * denLog s.band D + ∑ v ∈ S, v.place.weight * f v := by
  refine (good_sup.hasMean_height x).le
    (((hasMean_arch _).add (denRate_mean s D)).add (finitePart_mean S f)) ?_
  rintro (v | v)
  · simp only [arch, isArch_place, denRate, primePart, finitePart,
      Place.isInf_inf, ↓reduceIte, add_zero]
    exact (log_le_iff_le_exp (good_sup.pos _ hx.ne)).mpr (sup_le (exp_pos _).le (hx.small v))
  · rw [arch_eq_zero (by simp), zero_add, finitePart]
    split
    · exact (hf _ ‹_›).trans (le_add_of_nonneg_left (denRate_nonneg s D v))
    · rw [add_zero]
      exact (log_le_iff_le_exp (good_sup.pos _ hx.ne)).mpr
        (sup_le (exp_pos _).le ((hx.fin v).bound ‹_›))

lemma Admits.flag_sup (hx : Admits s φ S d D x) (v) (hv : v ∈ S) :
    log (Gauge.sup v.place x) ≤ D.lo * ((s.flag v).w / 2) :=
  (log_le_iff_le_exp (good_sup.pos _ hx.ne)).mpr
    (sup_le (exp_pos _).le (flagBox_bound ((hx.fin v).flag hv)))

lemma Admits.rowHeight_upper (hx : Admits s φ S d D x) (hd : 0 ≤ d)
    (hden : denLog s.band D ≤ D.lo * s.band.width) :
    rowHeight x ≤ D.lo * (2 * s.band.width + flagTotal s S) := by
  refine (hx.height_estimate _ hx.flag_sup).trans ?_
  rw [mul_add, flagTotal, Finset.mul_sum]
  apply add_le_add
  · linarith [mul_nonneg D.hi_pos.le hd]
  · exact Finset.sum_le_sum fun _ _ => (mul_left_comm ..).le

/-- The height controls local proximity to any fixed flag not on the row's line. -/
lemma height_controls_cross (F : Flag) (v : FinPlace K) :
    ∃ C ≥ 0, ∀ x : Row K, F.cross x ≠ 0 →
      log (Gauge.sup v.place x) ≤
        log (v.abv (F.cross x)) + (rowHeight x + C) / v.place.weight := by
  let f : Row K →ₗ[K] K :=
    (F.α 0 : K) • LinearMap.proj 1 - (F.α 1 : K) • LinearMap.proj 0
  obtain ⟨E, hE, hf⟩ := good_sup.lower (P := Place K) f
  let C := mean E - v.place.weight * E v.place
  refine ⟨max C 0, le_max_right _ _, fun x hx => ?_⟩
  let g (w : Place K) :=
    log (Gauge.sup w x) + E w - log (w.abv (F.cross x))
  have hg : HasMean g (rowHeight x + mean E - 0) :=
    ((good_sup.hasMean_height x).add hE.hasMean).sub (hasMean_log _)
  have h : v.place.weight * g v.place ≤ rowHeight x + mean E - 0 := by
    rw [← hg.eq, mean_place]
    refine single_le_finsum _ (hg.light.hasFiniteSupport.mul_right _) fun w =>
      mul_nonneg w.weight_pos.le (sub_nonneg.mpr ?_)
    exact log_le_of_le_exp_mul (w.abv.pos hx) (hf w x)
  rw [← sub_le_iff_le_add', le_div_iff₀ v.place.weight_pos]
  have hc := le_max_left C 0
  change v.place.weight * (log (Gauge.sup v.place x) + _ - log (v.abv (F.cross x))) ≤ _ at h
  dsimp [C] at hc ⊢
  linarith

variable (s φ S)

/-- Stability gives coercivity of the height. -/
lemma rowHeight_lower (hS : ∀ v ∉ S, (s.flag v).w = 0) :
    ∃ ρ > s.band.width, ∃ C : ℝ, ∀ {d : ℝ} {D : Band} {x}, Admits s φ S d D x →
      0 ≤ d → denLog s.band D ≤ D.lo * s.band.width →
      D.lo * (ρ + d - 2 * s.band.width) ≤ S.card * rowHeight x + C := by
  obtain ⟨ρ, hr, hr'⟩ := s.stable
  choose C hc hc' using (fun v => height_controls_cross (s.flag v) v)
  refine ⟨ρ, hr, ∑ v ∈ S, C v, ?_⟩
  intro d D x hx hd hden
  have hrx : ρ ≤ ∑ v ∈ S, v.place.weight * signed (s.flag v) x := by
    refine (hr' x hx.ne).trans ?_
    refine (finsum_eq_sum_of_support_subset (fun v => v.place.weight * signed (s.flag v) x)
      ?_).le
    intro v hv
    by_contra h
    exact hv (by simp [signed, hS v h])
  let f (v : FinPlace K) :=
    -D.lo * signed (s.flag v) x + (rowHeight x + C v) / v.place.weight
  have hn := rowHeight_nonneg x
  have hh := hx.height_estimate f (by
    intro v hv
    dsimp only [f, signed]
    split
    · refine (hx.flag_sup v hv).trans (le_add_of_le_of_nonneg (by linarith) ?_)
      exact div_nonneg (add_nonneg hn (hc v)) v.place.weight_pos.le
    · rename_i hne
      refine (hc' v x hne).trans (add_le_add_left ?_ _)
      refine ((log_le_iff_le_exp (v.abv.pos hne)).mpr
        (flagBox_cross ((hx.fin v).flag hv))).trans ?_
      exact mul_le_mul_of_nonneg_right (neg_le_neg D.lt.le)
        (div_nonneg (s.flag v).w_nonneg zero_le_two))
  have hfv (v : FinPlace K) :
      v.place.weight * f v =
        -D.lo * (v.place.weight * signed (s.flag v) x) + (rowHeight x + C v) := by
    dsimp only [f]
    rw [mul_add, mul_div_cancel₀ _ v.place.weight_pos.ne', mul_left_comm]
  simp only [hfv, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul] at hh
  linarith [mul_le_mul_of_nonneg_left hrx D.pos.le, mul_le_mul_of_nonneg_right D.lt.le hd]

variable {s φ S} in
lemma hasBasis_of_ne {y : Row K} (hx : Admits s φ S d D x) (hy : Admits s φ S d D y)
    (hne : rowHeight x ≠ rowHeight y) : HasBasis s φ S d D := by
  have h : LinearIndependent K ![x, y] := by
    rw [LinearIndependent.pair_iff' hx.ne]
    rintro a rfl
    have ha : a ≠ 0 := by rintro rfl; exact hy.ne (zero_smul ..)
    exact hne (good_sup.height_smul ha x).symm
  refine ⟨basisOfLinearIndependentOfCardEqFinrank h (by simp [Row]), fun i => ?_⟩
  rw [coe_basisOfLinearIndependentOfCardEqFinrank]
  fin_cases i
  · exact hx
  · exact hy

variable {s φ S} in
private lemma overlap {y : Row K} (hd : 0 ≤ d) {g : ℝ} (hg : 0 < g) {b : ℝ} (hb : 0 < b)
    (hbg : g + g = b) {t : ℝ}
    (hx : Admits s φ S d (logBand hb t) x)
    (hy : Admits s φ S d (logBand hb (t+g)) y)
    (hne : rowHeight x ≠ rowHeight y) :
    HasBasis s φ S d (logBand hg (t+g)) := by
  apply hasBasis_of_ne (hx.restrict hd _) (hy.restrict hd _) hne
  all_goals
    simp only [Band.le_iff, logBand_lo, logBand_hi, ← exp_add, exp_le_exp]
    constructor <;> linarith

lemma hasBasis_often (hpnt : PrimeEstimate.Result) (hS : ∀ v ∉ S, (s.flag v).w = 0) :
    ∀ᶠ d in 𝓝[<] s.band.width,
      ∃ (g : ℝ) (hg : 0 < g), ∃ (N : ℕ) (offset : Fin N → ℝ),
        ∀ᶠ t in atTop, ∃ i, HasBasis s φ S d (logBand hg (t + offset i)) := by
  obtain ⟨ρ, hr, C, hL⟩ := rowHeight_lower s φ S hS
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds s.band.width_pos),
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds
      (show 2 * s.band.width - ρ < s.band.width by linarith))]
    with d hd hd₀ hd'
  change 0 < d at hd₀
  change 2 * s.band.width - ρ < d at hd'
  let a := ρ + d - 2 * s.band.width
  have ha : 0 < a := by unfold a; linarith
  obtain ⟨b, hb, hb', had⟩ : ∃ b : ℝ, ∃ hb : 0 < b, b < s.band.len ∧
      ∀ᶠ t in atTop, ∃ x, Admits s φ S d (logBand hb t) x := by
    obtain ⟨b, hb, hb'⟩ := ((admits_one s φ S hpnt hd).and
      (show ∀ᶠ b in 𝓝[>] (0 : ℝ), b ∈ Set.Ioo 0 s.band.len from
        Ioo_mem_nhdsGT s.band.len_pos)).exists
    exact ⟨b, hb'.1, hb'.2, hb _⟩
  let g := b / 2
  have hg : 0 < g := half_pos hb
  have hden : ∀ᶠ t in atTop,
      denLog s.band (logBand hb t) ≤ (logBand hb t).lo * s.band.width := by
    have hlt : 1 / s.band.lo - exp b / s.band.hi < s.band.width := by
      simp only [Band.width, sub_lt_sub_iff_left, div_lt_div_iff_of_pos_right s.band.hi_pos]
      exact one_lt_exp_iff.mpr hb
    filter_upwards [(denLog_limit hpnt s.band hb hb').eventually_le_const hlt] with t ht
    exact (div_le_iff₀' (exp_pos _)).mp ht
  let U := S.card * (2 * s.band.width + flagTotal s S) + |C|
  obtain ⟨N, hN⟩ : ∃ N : ℕ, U < exp (N * g) * a :=
    ((tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hg)).atTop_mul_const ha
      |>.eventually (eventually_gt_atTop U)).exists
  refine ⟨g, hg, N, fun i => i.val * g + g, ?_⟩
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 (had.and hden)
  filter_upwards [eventually_ge_atTop t₀, eventually_ge_atTop 0] with t ht ht'
  let t' (n : ℕ) := t + n * g
  have ht₁ n := ht₀ (t' n) (ht.trans (le_add_of_nonneg_right (by positivity)))
  choose x hx using (fun n => (ht₁ n).1)
  by_contra! hbad
  have heq (n : ℕ) (hn : n ≤ N) : rowHeight (x 0) = rowHeight (x n) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      apply (ih (by omega)).trans
      by_contra hne
      have hn' : t' (n+1) = t' n + g := by simp [t', add_mul, add_assoc]
      have hy := hx (n+1)
      rw [hn'] at hy
      apply hbad ⟨n, hn⟩
      simpa only [t', add_assoc] using overlap hd₀.le hg hb (add_halves _) (hx n) hy hne
  have hlo := hL (hx N) hd₀.le (ht₁ N).2
  have hhi := (hx 0).rowHeight_upper hd₀.le (ht₁ 0).2
  apply (mul_lt_mul_of_pos_left hN (exp_pos t)).not_ge
  calc
    _ = (logBand hb (t' N)).lo * a := by rw [← mul_assoc, ← exp_add]; rfl
    _ ≤ S.card * rowHeight (x N) + C := hlo
    _ ≤ S.card * ((logBand hb (t' 0)).lo * (2 * s.band.width + flagTotal s S)) +
        exp t * |C| := by
      rw [← heq N le_rfl]
      exact add_le_add (mul_le_mul_of_nonneg_left hhi (by positivity))
        ((le_abs_self _).trans (le_mul_of_one_le_left (abs_nonneg _) (one_le_exp_iff.mpr ht')))
    _ = exp t * U := by simp [U, t'] <;> ring

end OAI.NumberTheory.Beal.NeutralSubstitution
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_NeutralSubstitution_Periods
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.leaf_hi _root_.OAI.NumberTheory.Beal.Angle.leaf_lo _root_.OAI.NumberTheory.Beal.Jets.Chart.len _root_.OAI.NumberTheory.Beal.Sensor.bandAt_scale _root_.OAI.NumberTheory.Beal.Sensor.bandAt_zero _root_.OAI.NumberTheory.Beal.Sensor.prob_scale _root_.OAI.NumberTheory.Beal.Sensor.ratio_bandAt _root_.OAI.NumberTheory.Beal.Sensor.ratio_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_win _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.NeutralSubstitution
open Real Filter
open scoped Topology

private lemma add_period (hpnt : PrimeEstimate.Result) {δ : ℝ} (hδ : 0 < δ)
    {ι : Type} [Fintype ι] (L : ι → ℝ) (hL : ∀ i, 0 < L i) (d R : ℝ) :
    ∃ p : Nat.Primes, R ≤ log p.val ∧ ∀ i, Close δ (L i) (log p.val) d := by
  obtain ⟨c, hc, hc'⟩ := hpnt.exists_prime
  have herr : ∀ᶠ x : ℝ in atTop, exp (-c * √x) ≤ δ / 2 := by
    simp only [neg_mul]
    exact (tendsto_exp_neg_atTop_nhds_zero.comp <| tendsto_sqrt_atTop.const_mul_atTop hc)
      |>.eventually_le_const (half_pos hδ)
  have hfact (i) : Fact (0 < L i) := ⟨hL i⟩
  let a (i) : AddCircle (L i) := (1 : ℝ)
  have hrec := (mapClusterPt_zero_atTop_nsmul a).frequently
    (p := fun x => ‖x‖ < δ / 2)
    (continuous_norm.continuousAt.eventually (gt_mem_nhds <| by simpa using half_pos hδ))
  obtain ⟨n, hn, ⟨p, hp, hp'⟩, he, hR⟩ := (hrec.and_eventually
    ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds (g := fun _ => d)).eventually
      (hc'.and <| herr.and (eventually_ge_atTop R)))).exists
  refine ⟨p, hR.trans hp.le, fun i => ?_⟩
  have hi := (norm_le_pi_norm _ i).trans hn.le
  simp only [Pi.smul_apply, a, ← AddCircle.coe_nsmul] at hi
  rw [AddCircle.norm_eq, nsmul_eq_mul, mul_one] at hi
  exact ⟨round ((L i)⁻¹ * n), abs_le.mpr (by constructor <;> linarith [(abs_le.mp hi).1,
    (abs_le.mp hi).2])⟩

private lemma mesh {x d : ℝ} (hx : 0 ≤ x) (hd : 0 < d) :
    ∃ n : ℕ, (n : ℝ) ≤ x/d ∧ |n*d - x| ≤ d := by
  have hlo := Nat.floor_le (div_nonneg hx hd.le)
  have hhi := Nat.lt_floor_add_one (x/d)
  exact ⟨_, hlo, abs_le.mpr (by
    constructor
    · linarith [(div_lt_iff₀ hd).mp hhi]
    · linarith [(le_div_iff₀ hd).mp hlo])⟩

private lemma tune {d δ L y t x D : ℝ} {n : ℕ}
    (hx : Close d L x (y - t)) (hD : Close δ L D d)
    (hδ : n * δ ≤ d) (hn : |n*d - x| ≤ d) :
    Close (3*d) L (t + n*D) y := by
  obtain ⟨k, hk⟩ := hx
  obtain ⟨m, hm⟩ := hD
  refine ⟨k + n * m, ?_⟩
  push_cast
  calc
    _ = |(x - (y-t) - k*L) + n * (D - d - m*L) + (n*d - x)| := by congr 1; ring
    _ ≤ |x - (y-t) - k*L| + |(n:ℝ) * (D - d - m*L)| + |n*d - x| :=
      (abs_add_le _ _).trans (add_le_add_left (abs_add_le ..) _)
    _ ≤ _ := by
      rw [abs_mul, Nat.abs_cast]
      linarith [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) n)]

private lemma approx_crt (hpnt : PrimeEstimate.Result) (R : ℝ) (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Fin N → Nat.Primes, (∀ i, R ≤ log (P i).val) ∧
      ∃ T ≥ (0 : ℝ), ∀ y : Fin N → ℝ, ∃ x ∈ Set.Icc 0 T,
        ∀ i, Close ε (log (P i).val) x (y i) := by
  induction N generalizing ε with
  | zero =>
      exact ⟨Fin.elim0, (fun i => Fin.elim0 i), 0, le_rfl, fun _ =>
        ⟨0, Set.left_mem_Icc.mpr le_rfl, fun i => Fin.elim0 i⟩⟩
  | succ N ih =>
    let d := ε / 3
    have hd : 0 < d := by unfold d; positivity
    obtain ⟨P, hP, T, hT, hc⟩ := ih hd
    let δ := d / (T/d + 1)
    obtain ⟨q, hq, hq'⟩ := add_period hpnt (δ := δ) (by unfold δ; positivity)
      (fun i => log (P i).val) (fun _ => prime_log_pos_q852 _) d R
    let D := log q.val
    have hD : 0 < D := prime_log_pos_q852 _
    refine ⟨Fin.cons q P, ?_, D + (T/d)*D, by positivity, ?_⟩
    · simpa [Fin.forall_fin_succ] using And.intro hq hP
    intro y
    obtain ⟨k, hk⟩ := (existsUnique_add_zsmul_mem_Ico hD (y 0) 0).exists
    rw [zsmul_eq_mul, zero_add] at hk
    let t := y 0 + k * D
    change t ∈ Set.Ico 0 D at hk
    obtain ⟨x, hx, hxy⟩ := hc (fun i => y i.succ - t)
    obtain ⟨n, hn, hn'⟩ := mesh hx.1 hd
    have hnT := hn.trans (div_le_div_of_nonneg_right hx.2 hd.le)
    have hδ : (n : ℝ) * δ ≤ d := by
      unfold δ
      rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm _ d]
      exact mul_le_mul_of_nonneg_left (hnT.trans (lt_add_one _).le) hd.le
    refine ⟨t + n * D, ⟨add_nonneg hk.1 (by positivity),
      add_le_add hk.2.le (mul_le_mul_of_nonneg_right hnT hD.le)⟩, ?_⟩
    simp only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
    constructor
    · refine ⟨k + n, ?_⟩
      dsimp [t, D]
      push_cast
      ring_nf
      simpa using hε.le
    · intro i
      rw [show ε = 3 * d by unfold d; ring]
      exact tune (hxy i) (hq' i) hδ hn'

/-- If finitely many translates cover a tail, we can find a period
(log of a large prime) for which every phase is approximated arbitrarily far out. -/
private lemma dense_period (hpnt : PrimeEstimate.Result) (R : ℝ) {N : ℕ} (f : Fin N → ℝ)
    (A : ℝ → Prop) (h : ∀ᶠ t in atTop, ∃ i, A (t + f i))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ p : Nat.Primes, R ≤ log p.val ∧
      ∀ B y : ℝ, ∃ t ≥ B, A t ∧ Close ε (log p.val) t y := by
  obtain ⟨P, hP, T, -, hc⟩ := approx_crt hpnt R N hε
  by_contra! hbad
  choose B y hy using (fun i => hbad _ (hP i))
  have ht : ∀ᶠ t in atTop, ∀ i, B i ≤ t + f i := by
    rw [eventually_all]
    intro i
    filter_upwards [eventually_ge_atTop (B i - f i)] with t ht
    exact sub_le_iff_le_add.mp ht
  obtain ⟨t, ht⟩ := eventually_atTop.mp (h.and ht)
  obtain ⟨x, hx, hxy⟩ := hc (fun i => y i - f i - t)
  obtain ⟨⟨i, hi⟩, hb⟩ := ht (t + x) (le_add_of_nonneg_right hx.1)
  apply hy i _ (hb i) hi
  obtain ⟨k, hk⟩ := hxy i
  exact ⟨k, by rw [show t+x+f i-y i = x - (y i - f i - t) by ring]; exact hk⟩

lemma Covers.scale {p : Nat.Primes} {ι : Type} {D : ι → Band}
    (h : Covers p D) {c : ℝ} (hc : 0 < c) :
    Covers p (fun i => (D i).scale c hc) := by
  intro u hu
  obtain ⟨i, n, hn⟩ := h (u / c) (div_pos hu hc)
  exact ⟨i, n, by simpa [Band.mem_scale, mul_div_assoc] using hn⟩

/-- Given a band predicate satisfied syndetically at infinity, for bands
of constant log-frequency width, select a cover by controlled number of
such bands. Their frequencies may be shifted above arbitrary thresholds,
even depending on the prime. -/
lemma covering (hpnt : PrimeEstimate.Result) {N : ℕ} (f : Fin N → ℝ)
    {g : ℝ} (hg : 0 < g) (A : ℝ → Prop) (h : ∀ᶠ t in atTop, ∃ i, A (t + f i)) :
    ∃ C > (0 : ℝ), ∀ R : ℝ, ∃ p : Nat.Primes, R ≤ log p.val ∧
      ∃ m : ℕ, (m : ℝ) ≤ C * log p.val ∧
      ∀ B : ℝ, ∃ t : Fin m → ℝ, (∀ i, B ≤ t i ∧ A (t i)) ∧
        Covers p (fun i => logBand hg (t i)) := by
  let d := g / 8
  have hd : 0 < d := by unfold d; positivity
  refine ⟨1/d + 1, by positivity, fun R => ?_⟩
  obtain ⟨p, hp, hc⟩ := dense_period hpnt (max R 1) f A h hd
  let L := log p.val
  have hL : 1 ≤ L := le_trans (le_max_right ..) hp
  have hL' : 0 < L := zero_lt_one.trans_le hL
  let m := ⌊L / d⌋₊ + 1
  refine ⟨p, le_trans (le_max_left ..) hp, m, ?_, ?_⟩
  · rw [add_mul, one_div_mul_eq_div, one_mul]
    simpa [m] using add_le_add (Nat.floor_le (div_pos hL' hd).le) hL
  intro B
  choose t ht ha ht' using (fun i : Fin m => hc B ((i.val : ℝ) * d - g/2))
  refine ⟨t, fun i => ⟨ht i, ha i⟩, ?_⟩
  intro u hu
  obtain ⟨k, hk⟩ := (existsUnique_add_zsmul_mem_Ico hL' (log u) 0).exists
  rw [zsmul_eq_mul, zero_add] at hk
  obtain ⟨n, hn, hn'⟩ := mesh hk.1 hd
  let i : Fin m := ⟨n, Nat.lt_succ_iff.mpr (Nat.le_floor (hn.trans
    (div_le_div_of_nonneg_right hk.2.le hd.le)))⟩
  obtain ⟨j, hj⟩ := ht' i
  refine ⟨i, k + j, ?_⟩
  have hpos := mul_pos (zpow_pos (prime_pos p) (k+j)) hu
  rw [Band.mem_iff, logBand_lo, logBand_hi, ← exp_add, ← le_log_iff_exp_le hpos,
    ← log_lt_iff_lt_exp hpos, log_mul (zpow_pos (prime_pos p) _).ne' hu.ne',
    log_zpow, Int.cast_add]
  rw [abs_le, show i.val = n from rfl] at hj
  rw [abs_le] at hn'
  dsimp [d, L] at hj hn'
  constructor <;> linarith

end OAI.NumberTheory.Beal.NeutralSubstitution
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_NeutralSubstitution_Auxiliary
attribute [-instance] _root_.OAI.NumberTheory.Beal.ScaledModel.countablyIncomplete _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.leaf_hi _root_.OAI.NumberTheory.Beal.Angle.leaf_lo _root_.OAI.NumberTheory.Beal.Calibration.State.X_splice _root_.OAI.NumberTheory.Beal.Calibration.State.Z_splice _root_.OAI.NumberTheory.Beal.Calibration.State.scale_ask _root_.OAI.NumberTheory.Beal.Calibration.State.splice_splice _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.Chart.len _root_.OAI.NumberTheory.Beal.Jets.freq_zero _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.cp_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.cp_one _root_.OAI.NumberTheory.Beal.ScaledModel.cp_zero _root_.OAI.NumberTheory.Beal.ScaledModel.red_emb _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.Sensor.bandAt_scale _root_.OAI.NumberTheory.Beal.Sensor.bandAt_zero _root_.OAI.NumberTheory.Beal.Sensor.prob_scale _root_.OAI.NumberTheory.Beal.Sensor.ratio_bandAt _root_.OAI.NumberTheory.Beal.Sensor.ratio_scale _root_.OAI.NumberTheory.Beal.Weighted.mem_overPrimes _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_win _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.NeutralSubstitution

open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

open Spectral
open scoped Topology

variable (s : Input K) (φ : FinPlace K → Gal(K/ℚ)) (S : Finset (FinPlace K))

theorem auxiliary (hpnt : PrimeEstimate.Result) (hS : ∀ v ∉ S, (s.flag v).w = 0) :
    ∀ᶠ d in 𝓝[<] s.band.width, ∃ z : ℝ, ∃ C > (0 : ℝ),
      ∀ R : ℝ, ∃ p : Nat.Primes, R ≤ log p.val ∧ ∃ m : ℕ, (m : ℝ) ≤ C * log p.val ∧
        ∀ B : ℝ, ∃ a : Aux s φ S d p m,
          (∀ i, B ≤ (a.D i).lo) ∧ (∀ i, (a.D i).lo / (a.D i).hi = z) := by
  filter_upwards [hasBasis_often s φ S hpnt hS] with d hd
  obtain ⟨g, hg, N, f, hf⟩ := hd
  obtain ⟨C, hC, h⟩ := covering hpnt f hg (fun t => HasBasis s φ S d (logBand hg t)) hf
  refine ⟨(exp g)⁻¹, C, hC, fun R => ?_⟩
  obtain ⟨p, hp, m, hm, h'⟩ := h R
  refine ⟨p, hp, m, hm, fun B => ?_⟩
  obtain ⟨t, ht, hc⟩ := h' B
  choose χ hχ using (fun i => (ht i).2)
  refine ⟨⟨_, hc, χ, hχ⟩, fun i => (ht i).1.trans
    ((lt_add_one _).le.trans (add_one_le_exp _)), fun i => ?_⟩
  change exp _ / (exp g * exp (t i)) = _
  field_simp

end OAI.NumberTheory.Beal.NeutralSubstitution
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_NeutralSubstitution_Cooling
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ScaledModel.countablyIncomplete _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.leaf_hi _root_.OAI.NumberTheory.Beal.Angle.leaf_lo _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.Chart.len _root_.OAI.NumberTheory.Beal.Jets.freq_zero _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.cp_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.cp_one _root_.OAI.NumberTheory.Beal.ScaledModel.cp_zero _root_.OAI.NumberTheory.Beal.ScaledModel.red_emb _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.Sensor.bandAt_scale _root_.OAI.NumberTheory.Beal.Sensor.bandAt_zero _root_.OAI.NumberTheory.Beal.Sensor.prob_scale _root_.OAI.NumberTheory.Beal.Sensor.ratio_bandAt _root_.OAI.NumberTheory.Beal.Sensor.ratio_scale _root_.OAI.NumberTheory.Beal.Weighted.mem_overPrimes _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_win _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.NeutralSubstitution

open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

open Spectral Gauge

variable {I D : Band} {δ : ℝ} {p : Nat.Primes}

lemma cooling_pos (hδ : 0 < δ) : 0 < cooling I δ p :=
  mul_pos (div_pos zero_lt_two (mul_pos I.pos hδ))
    (div_pos (prime_log_pos_q852 _) (prime_pos _))

private lemma cooling_sum_band (hpnt : PrimeEstimate.Result) (I : Band) (hδ : 0 < δ) :
    ∃ C > (0 : ℝ), ∃ B : ℝ, ∀ D : Band, B ≤ D.lo →
      ∀ V : Finset (FinPlace K),
        ∑ v ∈ V, v.place.weight *
          (if v.resPrime ∈ denominators I D then cooling I δ v.resPrime else 0) ≤ C := by
  obtain ⟨C, hC, B, h⟩ := denominators_sum_bound hpnt I
  have ha : 0 < 2 / (I.lo * δ) := div_pos zero_lt_two (mul_pos I.pos hδ)
  refine ⟨_, mul_pos ha hC, B, fun D hD V => ?_⟩
  refine ((finitePart_mean V _).le
    (primePart_mean K (denominators I D) (cooling I δ)) ?_).trans ?_
  · rintro (v | v)
    · exact le_rfl
    · rw [finitePart, primePart]
      split
      · exact le_rfl
      · split
        · exact (cooling_pos hδ).le
        · exact le_rfl
  · unfold cooling
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (h D hD) ha.le

lemma cooling_plan (hpnt : PrimeEstimate.Result) (I : Band) (hδ : 0 < δ)
    {G : FinPlace K → Prop} (hG : ∀ᶠ v in cofinite, G v) :
    ∃ C > (0 : ℝ), ∃ B : ℝ, ∀ (m : ℕ) (D : Fin m → Band), (∀ i, B ≤ (D i).lo) →
      Nonempty (Plan I δ G D (m * C)) := by
  obtain ⟨C, hC, B, hB⟩ := cooling_sum_band (K := K) hpnt I hδ
  obtain ⟨A, hA⟩ := denominators_eventually I hG
  obtain ⟨pmin, hpmin⟩ := eventually_atTop.mp
    ((isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul (2 / (I.lo * δ))).eventually_le_const
      (show 2 / (I.lo * δ) * 0 < 1 by simp))
  obtain ⟨R, hR⟩ := denominators_large I pmin
  refine ⟨C, hC, max B (max A R), fun m D hD => ?_⟩
  let hit (v : FinPlace K) := ∃ i, v.resPrime ∈ denominators I (D i)
  refine ⟨⟨fun v => if hit v then cooling I δ v.resPrime else 0, ?_, ?_, ?_⟩⟩
  · intro v
    split
    · rename_i hv
      obtain ⟨i, hi⟩ := hv
      exact ⟨(cooling_pos hδ).le, hpmin _ (hR (D i)
        (le_trans (le_trans (le_max_right ..) (le_max_right ..)) (hD i)) _ hi)⟩
    · exact ⟨le_rfl, zero_le_one⟩
  · intro v i hi
    exact ⟨hA (D i) (le_trans (le_trans (le_max_left ..) (le_max_right ..)) (hD i)) v hi,
      ite_eq_left (show hit v from ⟨i, hi⟩)⟩
  · intro V
    calc
      _ ≤ ∑ v ∈ V, v.place.weight *
          (∑ i, if v.resPrime ∈ denominators I (D i) then cooling I δ v.resPrime else 0) := by
        refine Finset.sum_le_sum fun v _ =>
          mul_le_mul_of_nonneg_left ?_ v.place.weight_pos.le
        have hpos i : 0 ≤ if v.resPrime ∈ denominators I (D i)
            then cooling I δ v.resPrime else 0 :=
          ite_nonneg (cooling_pos hδ).le le_rfl
        split
        · rename_i hv
          obtain ⟨i, hi⟩ := hv
          exact le_trans (by rw [ite_eq_left hi])
            (Finset.single_le_sum (fun j _ => hpos j) (Finset.mem_univ i))
        · exact Finset.sum_nonneg fun i _ => hpos i
      _ ≤ ∑ _i : Fin m, C := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_le_sum fun i _ => hB (D i) (le_trans (le_max_left ..) (hD i)) V
      _ = m * C := by simp

end OAI.NumberTheory.Beal.NeutralSubstitution
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_WindowPrice_Test
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.leaf_hi _root_.OAI.NumberTheory.Beal.Angle.leaf_lo _root_.OAI.NumberTheory.Beal.Calibration.State.scale_ask _root_.OAI.NumberTheory.Beal.Jets.Chart.len _root_.OAI.NumberTheory.Beal.NeutralSubstitution.logBand_hi _root_.OAI.NumberTheory.Beal.NeutralSubstitution.logBand_lo _root_.OAI.NumberTheory.Beal.Packet.markers_zero _root_.OAI.NumberTheory.Beal.Packet.scale_marker _root_.OAI.NumberTheory.Beal.Packet.scale_markers _root_.OAI.NumberTheory.Beal.Packet.scale_tap _root_.OAI.NumberTheory.Beal.Packet.scale_taps _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.cost_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.mk_rep _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_mk _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.cost_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.sees_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.sees_sup _root_.OAI.NumberTheory.Beal.Sensor.bandAt_scale _root_.OAI.NumberTheory.Beal.Sensor.bandAt_zero _root_.OAI.NumberTheory.Beal.Sensor.prob_scale _root_.OAI.NumberTheory.Beal.Sensor.ratio_bandAt _root_.OAI.NumberTheory.Beal.Sensor.ratio_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.strip _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.off_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.page_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.start_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.tap_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.top_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.weight_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.win_scale _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pure_strip _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.strip_run _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
open NumberField OAI.NumberTheory.Transcendence.Arith
open scoped Classical BigOperators

namespace OAI.NumberTheory.Beal.WindowPrice
open Cone

variable {K : Type} [Field K] [NumberField K] {X Y : Type} {A : Env X} {E : Env Y}

namespace Test

variable (t t' : Test K A)

section
omit [NumberField K]

variable (p : Win K A → Prop)

variable {t}

theorem Pure.discount (ht : t.Pure) (κ : ℝ) : t.discount κ = t := by
  induction t using induct2 <;> simp_all
end

end Test

end OAI.NumberTheory.Beal.WindowPrice
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_NeutralSubstitution_Star
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.Cone.instIsOpenPosMeasureRealSlopeVol _root_.OAI.NumberTheory.Beal.Cone.instIsProbabilityMeasureRealSlopeVol _root_.OAI.NumberTheory.Beal.Cone.instNullSingletonClassRealSlopeVol _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ScaledModel.countablyIncomplete _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.leaf_hi _root_.OAI.NumberTheory.Beal.Angle.leaf_lo _root_.OAI.NumberTheory.Beal.Angle.mass_side _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true _root_.OAI.NumberTheory.Beal.Calibration.State.X_splice _root_.OAI.NumberTheory.Beal.Calibration.State.Z_splice _root_.OAI.NumberTheory.Beal.Calibration.State.scale_ask _root_.OAI.NumberTheory.Beal.Calibration.State.splice_splice _root_.OAI.NumberTheory.Beal.Cone.Sector.dot_up _root_.OAI.NumberTheory.Beal.Cone.Sector.dot_zero _root_.OAI.NumberTheory.Beal.Cone.Sector.w_empty _root_.OAI.NumberTheory.Beal.Cone.Sector.w_singleton _root_.OAI.NumberTheory.Beal.Cone.Sector.width_const _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.Chart.len _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.Jets.freq_zero _root_.OAI.NumberTheory.Beal.LocalModel.μShape_id _root_.OAI.NumberTheory.Beal.Packet.markers_zero _root_.OAI.NumberTheory.Beal.Packet.scale_marker _root_.OAI.NumberTheory.Beal.Packet.scale_markers _root_.OAI.NumberTheory.Beal.Packet.scale_tap _root_.OAI.NumberTheory.Beal.Packet.scale_taps _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mk_rep _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.res_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.cost_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.mk_rep _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_mk _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.typed_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.res_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.cost_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.has_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.sees_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.sees_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.cp_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.cp_one _root_.OAI.NumberTheory.Beal.ScaledModel.cp_zero _root_.OAI.NumberTheory.Beal.ScaledModel.red_emb _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.Sensor.bandAt_scale _root_.OAI.NumberTheory.Beal.Sensor.bandAt_zero _root_.OAI.NumberTheory.Beal.Sensor.prob_scale _root_.OAI.NumberTheory.Beal.Sensor.ratio_bandAt _root_.OAI.NumberTheory.Beal.Sensor.ratio_scale _root_.OAI.NumberTheory.Beal.Weighted.mem_overPrimes _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.strip _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.off_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.page_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.start_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.tap_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.top_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.weight_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.win_scale _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pure_strip _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.strip_run _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.NeutralSubstitution

open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

open Cone WindowPrice Spectral

namespace Signals

variable {X : Type} {A : Env X} {J : Type} (Y : Signals K A J)

lemma rowWin_value (j : J) (σ : Gal(K/ℚ)) (χ : Row K) (τ : ℝ) (hτ : 0 ≤ τ) (a : X) :
    ((Y.rowWin j σ χ τ hτ).x a : K) / (Y.rowWin j σ χ τ hτ).d =
      ∑ i, χ i * (σ • Y.y j a i : 𝓞 K) := by
  rw [div_eq_iff, mul_comm, Finset.mul_sum]
  · simp [rowWin, Cleared.eqn, mul_assoc]
  · exact_mod_cast (Y.rowWin j σ χ τ hτ).ne

lemma rowWin_rms [Finite X] [Nonempty X] [Finite J] :
    ∃ C : ℝ, ∀ (j : J) (σ : Gal(K/ℚ)) (χ : Row K) (τ : ℝ) (hτ : 0 ≤ τ),
      (∀ (v : InfinitePlace K) (i : Fin 2), v (χ i) ≤ exp (-τ)) →
      (Y.rowWin j σ χ τ hτ).rms ≤ C := by
  let f (p : J × X × Gal(K/ℚ) × (K →+* ℂ)) : ℝ :=
    ∑ i, ‖p.2.2.2 ((p.2.2.1 • Y.y p.1 p.2.1 i : 𝓞 K) : K)‖
  obtain ⟨C, hC⟩ := (Set.finite_range f).bddAbove
  refine ⟨(3 + C^2) / 2, ?_⟩
  intro j σ χ τ hτ hχ
  unfold Win.rms
  let := Fintype.ofFinite X
  apply div_le_div_of_nonneg_right _ zero_le_two
  refine le_trans (log_le_self ?_) ?_
  · exact add_nonneg (by split <;> norm_num) (mul_nonneg (exp_pos _).le
      (Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ => sq_nonneg _))
  apply add_le_add (by split <;> norm_num)
  change exp (2*τ) * _ ≤ C^2
  rw [Finset.mul_expect]
  apply Finset.expect_le Finset.univ_nonempty
  intro v _
  rw [Finset.mul_expect]
  apply Finset.expect_le Finset.univ_nonempty
  intro a _
  rw [two_mul, exp_add, ← sq, ← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [← le_inv_mul_iff₀ (exp_pos τ), ← exp_neg, rowWin_value, map_sum]
  calc
    _ ≤ exp (-τ) * f (j, a, σ, v) := by
      apply (norm_sum_le _ _).trans
      unfold f
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [map_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right (hχ (.mk v) i) (norm_nonneg _)
    _ ≤ exp (-τ) * C :=
      mul_le_mul_of_nonneg_left (hC (Set.mem_range_self _)) (exp_pos _).le

variable {s : Input K} {φ : FinPlace K → Gal(K/ℚ)} {S : Finset (FinPlace K)}
  {d : ℝ} {p : Nat.Primes} {m : ℕ}
  (a : Aux s φ S d p m) (hd : 0 ≤ d) {κ : ℝ}

variable [Fintype J]

lemma star_discount (hκ : 0 < κ) :
    (Y.star a hd hκ).discount κ = ∑ i, ∑ k, ∑ j, ∑ σ,
      Test.win (Y.auxWin a hd i k j σ) ((a.D i).scale κ hκ) (Y.t j - d) := by
  have h (i : Fin m) : κ * ((a.D i).hi * d / (κ * (a.D i).hi)) = d := by
    have := (a.D i).hi_pos
    field_simp
  simp [star, Test.win, auxWin, rowWin, h]

variable (s φ S p m)
open scoped Topology

/-- For fixed number of bands and frequency ratio, this fee tends to zero. -/
lemma star_fee [Finite X] [Nonempty X] (hκ : 0 < κ) (z : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, ∀ a : Aux s φ S d p m, (∀ i, B ≤ (a.D i).lo) →
      (∀ i, (a.D i).lo / (a.D i).hi = z) →
        κ * (Y.star a hd hκ).fee ≤ ε := by
  obtain ⟨C, hC⟩ := Y.rowWin_rms
  let M := Y.cut.I.mass * |WindowPrice.psi z + C|
  have ht : Tendsto (fun B =>
      ∑ _i : Fin m, ∑ _k : Fin 2, ∑ _j : J, ∑ _σ : Gal(K/ℚ), M / B) atTop (𝓝 0) := by
    simp only [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc]
    exact tendsto_const_nhds.div_atTop tendsto_id
  obtain ⟨B, hB, hB'⟩ := ((eventually_gt_atTop 0).and (ht.eventually_le_const hε)).exists
  refine ⟨B, ?_⟩
  intro a ha hz
  apply le_trans _ hB'
  simp only [star, map_sum, Test.win, Test.fee_run, Cmd.fee, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ =>
    Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun σ _ => ?_
  rw [Band.width_scale, Band.lo_scale, Band.hi_scale, mul_div_mul_left _ _ hκ.ne', hz]
  have hmass : 0 ≤ Y.cut.I.mass := by unfold Sector.mass; positivity
  have hrms : (Y.auxWin a hd i k j σ).rms ≤ C :=
    hC _ _ _ _ _ (by simpa only [← neg_mul] using (a.admits i k).small)
  have hw : (a.D i).width ≤ B⁻¹ := calc
    _ ≤ 1 / (a.D i).lo := sub_le_self _ (one_div_nonneg.mpr (a.D i).hi_pos.le)
    _ ≤ B⁻¹ := by rw [← one_div]; gcongr; exact ha i
  calc
    _ = (a.D i).width *
        (Y.cut.I.mass * (WindowPrice.psi z + (Y.auxWin a hd i k j σ).rms)) := by
          rw [show (Y.auxWin a hd i k j σ).cut = Y.cut from rfl]
          field_simp
    _ ≤ B⁻¹ * M :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        ((add_le_add_right hrms _).trans (le_abs_self _)) hmass) (a.D i).width_pos.le
      |>.trans (mul_le_mul_of_nonneg_right hw (mul_nonneg hmass (abs_nonneg _)))
    _ = M / B := by ring

end Signals
end OAI.NumberTheory.Beal.NeutralSubstitution
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_NeutralSubstitution_Balance
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ScaledModel.countablyIncomplete _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.NeutralSubstitution

open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

open Cone Spectral WindowPrice
open scoped Topology

variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
  {J : Type} [Fintype J] (Y : Signals K A J)
  (s : Input K) (φ : FinPlace K → Gal(K/ℚ)) (S : Finset (FinPlace K))

/-- The choice of a family of bands can accommodate a number of
requirements simultaneously. -/
lemma selection (hpnt : PrimeEstimate.Result) (hS : ∀ v ∉ S, (s.flag v).w = 0)
    {κ δ : ℝ} (hκ : 0 < κ) (hδ : 0 < δ)
    {G : FinPlace K → Prop} (hG : ∀ᶠ v in cofinite, G v) :
    ∀ᶠ d in 𝓝[<] s.band.width,
      ∃ hd : 0 ≤ d, ∃ C > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ∀ R : ℝ,
        ∃ p : Nat.Primes, R ≤ log p.val ∧
          ∃ (m : ℕ) (a : Aux s φ S d p m),
            κ * (Y.star a hd hκ).fee ≤ ε ∧
              Nonempty (Plan s.band δ G a.D (C * log p.val)) := by
  obtain ⟨c, hc, B, hB⟩ := cooling_plan hpnt s.band hδ hG
  filter_upwards [auxiliary s φ S hpnt hS,
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds s.band.width_pos)] with d h hd'
  have hd := (show 0 < d from hd').le
  obtain ⟨z, C, hC, h⟩ := h
  refine ⟨hd, c * C, mul_pos hc hC, fun ε hε R => ?_⟩
  obtain ⟨p, hp, m, hm, ha⟩ := h R
  obtain ⟨B', hB'⟩ := Y.star_fee s φ S p m hd hκ z hε
  obtain ⟨a, hlo, hz⟩ := ha (max B B')
  obtain ⟨P⟩ := hB m a.D (fun i => (le_max_left ..).trans (hlo i))
  refine ⟨p, hp, m, a, hB' a (fun i => (le_max_right ..).trans (hlo i)) hz,
    ⟨{ P with cost := fun V => (P.cost V).trans ?_ }⟩⟩
  rw [mul_comm _ c, mul_assoc]
  exact mul_le_mul_of_nonneg_left hm hc.le

section

variable {ι : Type} (n : ι → ℝ)

lemma charge_pos (hn : ∀ v, 0 ≤ n v) (S H : Finset ι) {C : ℝ} (hC : 0 ≤ C) :
    0 < charge n S H C := by
  unfold charge
  linarith [S.sum_nonneg (fun v _ => hn v), H.sum_nonneg (fun v _ => hn v)]

/-- The summation step in neutral substitution. `c` is cold cost, `w`
thermal cost; unadorned letters refer to the auxiliary test; `0` suffix
to the neutral taps; `cdisc` to discounted taps; `wf` to flagged taps.
Cooling scales `r` may be zero off the denominators. -/
lemma balance (hn : ∀ v, 0 ≤ n v) {S H V : Finset ι}
    (hSH : Disjoint S H) (hSV : S ⊆ V) (hHV : H ⊆ V)
    {c c0 cdisc fee C L ε : ℝ} {w wf w0 r : ι → ℝ}
    (hε : 0 < ε) (hL : 1 ≤ L)
    (hgap : (c0 - c) * L ≤ ε)
    (hpf : ∑ v ∈ V, n v * (c - w v) ≤ cdisc - c + fee + ε)
    (hS : ∀ v ∈ S, w v ≤ wf v)
    (hH : ∀ v ∈ H, w v ≤ w0 v)
    (hr : ∀ v, 0 ≤ r v) (hC : ∀ W : Finset ι, ∑ v ∈ W, n v * r v ≤ C * L)
    (hout : ∀ v ∉ S, v ∉ H → w v ≤ r v * c0 + (1 - r v) * c) :
    (∑ v ∈ S, n v * (c0 - wf v)) + (∑ v ∈ H, n v * (c0 - w0 v)) ≤
      cdisc - c0 + fee + ε * charge n S H C := by
  have hpos := zero_lt_one.trans_le hL
  have hδ := (le_div_iff₀ hpos).mpr hgap
  have hδ' := hδ.trans (div_le_self hε.le hL)
  let g v := n v * (c - w v)
  have inside (A : Finset ι) (f : ι → ℝ) (hf : ∀ v ∈ A, w v ≤ f v) :
      ∑ v ∈ A, n v * (c0 - f v) ≤ (∑ v ∈ A, g v) + (∑ v ∈ A, n v) * ε := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v hv => ?_
    unfold g
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith [hf v hv]) (hn _)
  let W := V \ (S ∪ H)
  have outside : -(∑ v ∈ W, g v) ≤ C * ε := calc
    _ ≤ (∑ v ∈ W, n v * r v) * (ε / L) := by
      rw [← Finset.sum_neg_distrib, Finset.sum_mul]
      refine Finset.sum_le_sum fun v hv => ?_
      have hout' := hout v (fun h => (Finset.mem_sdiff.mp hv).2 (Finset.mem_union_left _ h))
        (fun h => (Finset.mem_sdiff.mp hv).2 (Finset.mem_union_right _ h))
      unfold g
      rw [← mul_neg, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by
        linarith [mul_le_mul_of_nonneg_left hδ (hr v)]) (hn _)
    _ ≤ C * L * (ε / L) := mul_le_mul_of_nonneg_right (hC W) (by positivity)
    _ = C * ε := by field_simp
  change ∑ v ∈ V, g v ≤ _ at hpf
  rw [← Finset.sum_sdiff (Finset.union_subset hSV hHV), Finset.sum_union hSH] at hpf
  unfold charge
  linarith [inside S wf hS, inside H w0 hH]

end
end OAI.NumberTheory.Beal.NeutralSubstitution
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_SaturationAssignments
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.instNonemptySamples _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
open scoped Classical
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {I J K : Sector}
variable {W : World L} {a b : Plane} {s t : ι → Plane}
variable {x x' : W.Val X} {y : W.Val Y}
open Saturation

namespace World

variable [Costs]

theorem At.cool_on (hx : W.At a x) (hi : W.Typed I x)
    (h : ∀ r ∈ I, temp r b ≤ temp r a) :
    W.At b x :=
  AtSeq.cool_on hx hi (.of_forall fun _ => h)

end World
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ProbeRestriction
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.instNonemptySamples _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
open scoped Classical
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {x x' : W.Val X} {y : W.Val Y}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

namespace Probe
open _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World
variable {P Q : Probe L I X}

variable [Costs]

theorem res_shift (P : Probe L I X) (a : Plane) (h : J ≤ I) :
    (P.shift a).res J = (P.res J).shift a := res_shiftSeq P _ h

end Probe
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ProbeFocus
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.instNonemptySamples _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
open scoped Classical
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {x x' : W.Val X} {y : W.Val Y}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

variable [Costs]
variable {P Q R : Probe L I X}
namespace Probe

theorem shift_focus (P : Probe L J X) (a b : Plane) (h : J ≤ I) :
    (P.focus I a).shift b = (P.shift b).focus I (a+b) := by
  apply eq_focus h
  · rw [res_shift _ _ h, res_focus _ _ h]
  · intro K k ha
    rw [res_shift _ _ k, res_focus_apart _ _ h k ha, shift_tap]

/-! ## Masks -/

end Probe
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ReadInterpolation
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.instNonemptySamples _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)} {C : ∀ i, Env (Z i)}
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {D : ι → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
variable {H : ι → Type} [∀ i, Finite (H i)] [∀ i, Nonempty (H i)]
variable {Γ : Ctx L D} {Δ : Ctx L H}

theorem Ctx.price_shift_mix [Costs] (Γ : Ctx L D)
    {t : ℝ} (h : c = (1-t) • a + t • b) :
    (Γ.shift (fun _ => c)).price =
      (1-t) • (Γ.shift (fun _ => a)).price + t • (Γ.shift (fun _ => b)).price := by
  simp only [price_shift, h, Costs.drift_mix, Asymptotic.mk_add, Asymptotic.mk_const_mul, smul_add]
  rw [add_add_add_comm ((1-t) • Γ.price), mix_eq]

namespace Read

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {R₀ R₁ Rm S₀ S₁ Sm : Read L A} {t : ℝ}

variable [Costs] {x : ∀ i, D i → X i}

theorem Interp.mono (h : Interp t R₀ R₁ Rm)
    (h₀ : R₀ ≤ S₀) (h₁ : R₁ ≤ S₁) (hm : Sm ≤ Rm) :
    Interp t S₀ S₁ Sm := by
  intro ε hε
  obtain ⟨_,_,_,k,k₀,k₁,km⟩ := h ε hε
  exact ⟨_,_,_, k, k₀.mono le_rfl h₀, k₁.mono le_rfl h₁, km.mono hm le_rfl⟩

theorem interp_ticket_shift (p : ProbeRequest L X) (h : c = (1 - t) • a + t • b) :
    Interp t (mk A (p.shift (fun _ => a))) (mk A (p.shift (fun _ => b)))
      (mk A (p.shift (fun _ => c))) := by
  refine Blend.interp ⟨_, _, _, _, _, models_ticket _, models_ticket _, models_ticket _, ?_, ?_⟩
  · subst c
    exact .of_forall fun i => ((Body.Slide.refl (p.P.b i)).shift a b).comap _
  · simp only [Rig.ticket_fee, ProbeRequest.shift, Raw.seed_shift]
    exact Ctx.price_shift_mix _ h

end Read

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ReadBridge
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.instNonemptySamples _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)} {C : ∀ i, Env (Z i)}
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {D : ι → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
variable {H : ι → Type} [∀ i, Finite (H i)] [∀ i, Nonempty (H i)]
variable {Γ : Ctx L D} {Δ : Ctx L H}

section

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

theorem Probe.read_mk (p : Raw L Y) {f : ∀ i, X i → Y i}
    (hf : ∀ᶠ i in u, (A i).Typed I (f i)) :
    (mk I p).read f = Read.mk A ⟨_,p,f⟩ :=
  Read.ext fun _ _ hx => by
    rw [World.sees_read hf, World.has_mk, World.sees_mk, and_iff_right (hx.typed hf)]

end

variable [Costs]

namespace Read

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] {t : ℝ}

theorem interp_read_shift [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
    {f : ∀ i, X i → Y i} (hf : ∀ᶠ i in u, (A i).Typed I (f i))
    (P : Probe L I Y) (h : c = (1 - t) • a + t • b) :
    Interp t ((P.shift a).read f : Read L A)
      ((P.shift b).read f) ((P.shift c).read f) := by
  simp only [Probe.shift, Probe.shiftSeq, Probe.read_mk _ hf]
  exact interp_ticket_shift ⟨_,P.rep,f⟩ h

end Read

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ReadingLaws
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.LocalModel.μShape_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The reading calculus (API)

-/

section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Filter
attribute [local instance] Cone.costs

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)} {C : ∀ i, Env (Z i)}
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {x x' : W.Val X} {y : W.Val Y}

/-! ## Worlds, typing, tap supply -/

namespace World

theorem At.cool_on (hx : W.At a x) (hi : W.Typed I x)
    (h : ∀ r ∈ I, temp r b ≤ temp r a) :
    W.At b x :=
  Internal.World.At.cool_on hx hi h

theorem typed_const (W : World L) (I : Sector) (f : ∀ i, X i) :
    W.Typed I (fun i _ => f i) :=
  Internal.World.typed_const W I f

theorem Typed.of_factors (hx : W.Typed I x)
    (h : ∀ᶠ i in u, ∀ w v, x i w = x i v → y i w = y i v) :
    W.Typed I y :=
  Internal.World.Typed.of_factors hx h

@[simp] theorem typed_zero [∀ i, Zero (X i)] : W.Typed I (0 : W.Val X) :=
  W.typed_const _ (fun _ => 0)

theorem Assigns.map (hx : W.Assigns A x) {f : ∀ i, X i → Y i}
    (hf : ∀ᶠ i in u, (A i).Local (B i) (f i)) :
    W.Assigns B (fun i w => f i (x i w)) :=
  Internal.World.Assigns.map hx hf

end World

/-! ## Worlds and probe logic -/

/-! ## Length, lattice, defect -/

namespace Probe

variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
variable {P Q R : Probe L I X}

/-! ## Pull and transfer -/

/-! ## Sector restrictions -/

/-! ## Focus -/

theorem shift_focus (P : Probe L J X) (a b : Plane) (h : J ≤ I) :
    (P.focus I a).shift b = (P.shift b).focus I (a+b) :=
  Internal.Probe.shift_focus P a b h

/-! ## Masks -/

end Probe

/-! ## Reading order and logic -/

/-! ## Read bounds -/

namespace Read

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {R S T R' S' : Read L A} {d e : Asymptotic u}

theorem UB.sup_right (h : R.UB S d) (T : Read L A) :
    (R ⊔ T).UB (S ⊔ T) d :=
  Internal.Read.UB.sup_right h T

/-! ## Basic costs -/

/-! ## Substitution -/

/-! ## Products, decoupling and fresh variables -/

end Read

/-! ## Reading comparison by defect -/

/-! ## Joint convexity -/

namespace Read

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {R₀ R₁ Rm S₀ S₁ Sm : Read L A} {t : ℝ}

theorem Interp.mono (h : Interp t R₀ R₁ Rm)
    (h₀ : R₀ ≤ S₀) (h₁ : R₁ ≤ S₁) (hm : Sm ≤ Rm) :
    Interp t S₀ S₁ Sm :=
  Internal.Read.Interp.mono h h₀ h₁ hm

theorem interp_read_shift [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
    {f : ∀ i, X i → Y i} (hf : ∀ᶠ i in u, (A i).Typed I (f i))
    (P : Probe L I Y) (h : c = (1 - t) • a + t • b) :
    Interp t ((P.shift a).read f : Read L A)
      ((P.shift b).read f) ((P.shift c).read f) :=
  Internal.Read.interp_read_shift hf P h

end Read

end OAI.NumberTheory.Beal.ProbeCalculus
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ScaledModel
attribute [-instance] _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

open NumberField OAI.NumberTheory.Transcendence.Arith Filter Topology

namespace OAI.NumberTheory.Beal

variable {K : Type} [Field K] [NumberField K]

namespace ScaledModel

variable {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)

include L in
theorem nonneg : 0 ≤ κ :=
  ge_of_tendsto' L.tendsto_bt fun i => (mul_pos (L.b_pos i) (L.t_pos i)).le

end ScaledModel
end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Residue
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal
open NumberField

variable {K : Type*} [Field K] {n : ℕ}

namespace ModO

variable {ι : Type*} [Finite ι]

theorem rep_bound (b : Module.Basis ι ℤ (𝓞 K)) [NeZero n] (x : ModO K n) (i : ι) :
    b.equivFun (rep b x) i ∈ Set.Ico 0 (n : ℤ) := by
  rw [rep, b.equivFun.apply_symm_apply, ZMod.cast_eq_val]
  exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (ZMod.val_lt _)⟩

end ModO
end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Profile_Laws
attribute [-instance] _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.ScaledModel
open OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile Filter MeasureTheory

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable {Z : ScaledModel v κ} [WindowLaws Z] {W : World Z.series}
variable {I J : Sector} {c : Cut} {S T V : Shape}
variable {a b t : ℝ} {f g h : ℝ → ℝ}

lemma has_view_scale (hf : Radial a f) {x d} (hx : Z.Val x d) {y}
    (hy : W.Has (Z.view c S a (fun r => max a (f r - d / r))) y) :
    W.Has (Z.view c S a f) (fun j ω => S.scale (x j) (y j ω)) :=
  (World.has_pull.mp (hy.mono (view_pull_scale hf hx).le)).2

/-! ## Capacity and defect -/

end OAI.NumberTheory.Beal.ScaledModel
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_SectorTap_Basic
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.World

open Cone Filter NumberField

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {K : Type} [Field K]
variable {c : Cut} {d e : ℝ} {m n : ℕ}
variable {x y : W.Val (fun _ => 𝓞 K)}

/-- Changing the exterior tap of a focus when the new tap is known. -/
theorem Has.change_focus
    {G : ι → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    {x : W.Val G} {I J : Sector} {a b : Plane} {P : Probe L J G}
    (hx : W.Has (P.focus I a) x) (h : J ≤ I) (hb : W.At b x) :
    W.Has (P.focus I b) x := by
  refine (has_sup.mpr ⟨hx, has_tap.mpr ⟨hx.typed, hb⟩⟩).mono ?_
  rw [Probe.focus_le_iff h le_sup_right, Probe.res_sup _ _ h, Probe.res_focus _ _ h]
  exact le_sup_left

end OAI.NumberTheory.Beal.ProbeCalculus.World
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ScaledModel_ProfileClosure
attribute [-instance] _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.freq_zero _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.exact_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.unitDet_std _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.cp_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.cp_one _root_.OAI.NumberTheory.Beal.ScaledModel.cp_zero _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.Weighted.mem_overPrimes _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.radius_span _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.abv_ofHom _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Beal.Jets.Fontaine.v_abv
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal
open NumberField OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)
open Filter

namespace ScaledModel.RealizesProfile
variable {L} {W : World L.series} {c : Cut}
variable {x y : W.Val (fun _ => 𝓞 K)} {f g : ℝ → ℝ}

theorem const (a : L.ι → 𝓞 K) : L.RealizesProfile W c f (fun j _ => a j) :=
  ⟨W.typed_const _ _, W.at_const _ _, W.has_const _ _⟩

@[simp] theorem zero : L.RealizesProfile W c f 0 := const _

theorem add (hx : L.RealizesProfile W c f x) (hy : L.RealizesProfile W c f y) :
    L.RealizesProfile W c f (x+y) :=
  ⟨hx.typed.add hy.typed, hx.floor.add hy.floor,
    by simpa only [Pi.add_apply, map_add] using! hx.has.add hy.has⟩

theorem sum {ι : Type*} {s : Finset ι} {x : ι → W.Val (fun _ => 𝓞 K)}
    (hx : ∀ i ∈ s, L.RealizesProfile W c f (x i)) : L.RealizesProfile W c f (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero
  | insert i s h ih =>
    rw [Finset.sum_insert h]
    exact (hx _ (by simp)).add (ih fun _ hj => hx _ (by simp [hj]))

variable [WindowLaws L]

/-- Change of scalar, exact including descent. -/
theorem smul_iff (hf : Radial 0 f) {a : 𝓞 K} (ha : a ≠ 0) :
    L.RealizesProfile W c f (a • x) ↔
      L.RealizesProfile W c (fun r => max 0 (f r - (κ * -Real.log (v.abv a)) / r)) x := by
  constructor
  · rintro ⟨tx, fx, px⟩
    have e : ∀ᶠ j in L.U, ∀ i k, (a • x) j i = (a • x) j k → x j i = x j k :=
      Eventually.of_forall fun _ _ _ => mul_left_cancel₀ ha
    have t := tx.of_factors e
    have u := fx.of_factors e
    refine ⟨t, u, ?_⟩
    rw [← view_pull_scale hf (L.val_glob ha), up_zero, World.has_pull, World.has_tap]
    simp only [Pi.smul_apply, smul_eq_mul, map_mul] at px
    exact ⟨⟨t.map _, u.map _⟩, px⟩
  · rintro ⟨tx, fx, px⟩
    refine ⟨tx.map (fun _ z => a*z), fx.map (fun _ z => a*z), ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, map_mul]
    exact has_view_scale hf (L.val_glob ha) px

theorem smul_boost (hx : L.RealizesProfile W c f x) (hf : Radial 0 f) (hg : Radial 0 g)
    {a : 𝓞 K} (h : a ≠ 0 → ∀ r, 0 < r → 0 < g r →
      g r ≤ f r + (κ * -Real.log (v.abv a)) / r) :
    L.RealizesProfile W c g (a • x) := by
  by_cases ha : a = 0
  · simp [ha]
  rw [smul_iff hg ha]
  have hd := (L.val_glob ha).nonneg
  refine hx.mono hf (hg.tilt hd)
    fun r hr => max_le (hf.le hr) (sub_le_iff_le_add.mpr ?_)
  rcases le_or_gt (g r) 0 with hn | hp
  · exact hn.trans (add_nonneg (hf.le hr) (div_nonneg hd hr.le))
  · exact h ha r hr hp

/-- Boost over the existing profile, without introducing new positive support. -/
private theorem boost (hg : Radial 0 g) {d : ℝ} (hd : 0 ≤ d) :
    ∃ h, Radial 0 h ∧ ∀ r, 0 < r → h r = if 0 < g r then g r + d / r else 0 := by
  refine ⟨_, ⟨?_, ?_, ?_, ?_⟩, fun _ _ => rfl⟩
  · exact Measurable.ite (measurableSet_lt measurable_const hg.measurable)
      (hg.measurable.add (measurable_const.div measurable_id')) measurable_const
  · intro r hr
    split
    · exact add_nonneg (hg.le hr) (div_nonneg hd hr.le)
    · exact le_rfl
  · obtain ⟨l, hl, hl'⟩ := hg.lower
    obtain ⟨M, hM⟩ := hg.bdd
    refine ⟨M + d/l, fun r hr => ?_⟩
    split
    · next hp =>
        exact add_le_add (hM _ hr) (div_le_div_of_nonneg_left hd hl
          (le_of_not_gt fun h => hp.ne' (hl' _ hr h)))
    · exact add_nonneg ((hg.le hr).trans (hM _ hr)) (div_nonneg hd hl.le)
  · exact hg.near.mono fun r hr => by simp [hr]

/-- Windows propagate through `K`-linear combinations, whenever on the
support of the target profile each input profile, shifted by the valuation
of its nonzero coefficient, dominates the target.
No separate typing hypothesis on the output is needed. -/
theorem linearCombination {ι : Type*} (s : Finset ι) (a : ι → K)
    {x : ι → W.Val (fun _ => 𝓞 K)} {f : ι → ℝ → ℝ}
    (hx : ∀ i ∈ s, L.RealizesProfile W c (f i) (x i))
    (hy : ∀ j ω, (y j ω : K) = ∑ i ∈ s, a i * x i j ω)
    (hf : ∀ i ∈ s, Radial 0 (f i)) (hg : Radial 0 g)
    (h : ∀ i ∈ s, a i ≠ 0 → ∀ r, 0 < r → 0 < g r →
      g r ≤ f i r + (κ * -Real.log (v.abv (a i))) / r) :
    L.RealizesProfile W c g y := by
  obtain ⟨⟨b, hb⟩, hb'⟩ := IsLocalization.exist_integer_multiples
    (nonZeroDivisors (𝓞 K)) s a
  have b_ne : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have b_ne' : (b : K) ≠ 0 := by simpa
  have hnum : ∀ i ∈ s, ∃ n : 𝓞 K, (n : K) = b * a i := hb'
  choose! n hn using hnum
  have e : b • y = ∑ i ∈ s, n i • x i := by
    funext j ω
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    apply RingOfIntegers.ext
    push_cast
    change (b : K) * (y j ω : K) = ∑ i ∈ s, (n i : K) * (x i j ω : K)
    rw [hy, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => by rw [hn _ hi, mul_assoc]
  have hd := (L.val_glob b_ne).nonneg
  obtain ⟨f', hf', ef'⟩ := boost hg hd
  suffices hs : L.RealizesProfile W c f' (b • y) by
    rw [smul_iff hf' b_ne] at hs
    refine hs.mono (hf'.tilt hd) hg fun r hr => ?_
    rcases le_or_gt (g r) 0 with hn | hp
    · exact le_max_of_le_left hn
    · apply le_max_of_le_right; rw [ef' r hr, ite_eq_left hp, add_sub_cancel_right]
  rw [e]
  refine sum fun i hi => (hx i hi).smul_boost (hf i hi) hf' ?_
  intro hn_ne r hr hp
  have ai_ne : a i ≠ 0 := by
    intro hz
    exact hn_ne (by simpa [hz] using hn _ hi)
  rw [ef' r hr] at hp ⊢
  split
  · next pos =>
      rw [hn _ hi, map_mul, Real.log_mul ((v.abv.pos b_ne').ne') ((v.abv.pos ai_ne).ne'),
        neg_add, mul_add, add_div, add_comm ((κ * _) / r), ← add_assoc]
      exact add_le_add_left (h i hi ai_ne r hr pos) _
  · next hn => simp [hn] at hp

end ScaledModel.RealizesProfile
end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_NeutralSubstitution_RowRealization
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.leaf_hi _root_.OAI.NumberTheory.Beal.Angle.leaf_lo _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.Chart.len _root_.OAI.NumberTheory.Beal.Jets.freq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.cp_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.cp_one _root_.OAI.NumberTheory.Beal.ScaledModel.cp_zero _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.Sensor.bandAt_scale _root_.OAI.NumberTheory.Beal.Sensor.bandAt_zero _root_.OAI.NumberTheory.Beal.Sensor.prob_scale _root_.OAI.NumberTheory.Beal.Sensor.ratio_bandAt _root_.OAI.NumberTheory.Beal.Sensor.ratio_scale _root_.OAI.NumberTheory.Beal.Weighted.mem_overPrimes _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Beal.Jets.Fontaine.v_abv
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.NeutralSubstitution

open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open Cone ProbeCalculus WindowPrice Profile Spectral
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {W : World L.series} {c : Cut}

private lemma clear_eq (χ : Row K) (y : Fin 2 → 𝓞 K) :
    ((∑ i, (clearRow χ).num i * y i : 𝓞 K) : K) = (clearRow χ).d * ∑ i, χ i * y i := by
  simp [Cleared.eqn, mul_add, mul_assoc]

variable {y : Fin 2 → W.Val (fun _ => 𝓞 K)} {D : Band} {t : ℝ} {χ : Row K}
variable [L.WindowLaws]

lemma RealizesRow.of_linearCombination {ι : Type} [Fintype ι] (x : ι → W.Val (fun _ => 𝓞 K))
    (a : ι → K) (f : ι → ℝ → ℝ)
    (hf : ∀ i, Window 0 (f i))
    (hx : ∀ i, L.RealizesProfile W c (f i) (x i))
    (hy : ∀ j ω, ∑ k, χ k * y k j ω = ∑ i, a i * x i j ω)
    (hle : ∀ i, a i ≠ 0 → ∀ r ∈ D, t * r + κ * log (v.abv (a i)) ≤ f i r * r) :
    RealizesRow W c D t χ y := by
  let d := (clearRow χ).d
  refine ScaledModel.RealizesProfile.linearCombination Finset.univ (fun i => d * a i) (fun i _ => hx i)
    ?_ (fun i _ => (hf i).toRadial) (D.window_lid ..).toRadial ?_
  · intro j ω
    rw [clear_eq, hy, Finset.mul_sum]
    simp only [d, mul_assoc]
  intro i _ hai r hr h
  obtain ⟨hd, ha⟩ := mul_ne_zero_iff.mp hai
  by_cases hD : r ∈ D
  · rw [D.lid_of_mem _ _ _ hD] at h ⊢
    rw [max_eq_right ((lt_max_iff.mp h).resolve_left (lt_irrefl _)).le,
      map_mul, log_mul (v.abv.pos hd).ne' (v.abv.pos ha).ne']
    field_simp
    linarith [hle i ha r hD]
  rw [D.lid_of_notMem _ _ _ hD] at h
  exact False.elim (lt_irrefl _ h)

lemma RealizesRow.of_taps (σ : Gal(K/ℚ)) (hy : ∀ k, W.HasTapMod c t 0 (y k))
    (h : κ = 0 ∨ ∀ i, v.abv (χ i) ≤ 1) :
    RealizesRow W c D t χ (σ • y) := by
  refine RealizesRow.of_linearCombination (σ • y) χ (fun _ => D.up 0 t)
    (fun _ => D.window_up ..) (fun i => ScaledModel.RealizesProfile.up_of_exact_q852 (tapped_conj_q852 σ (hy i)) _)
    (fun _ _ => rfl) ?_
  intro i _ r hr
  rw [D.up_of_mem _ _ hr]
  have h' : κ * log (v.abv (χ i)) ≤ 0 := by
    rcases h with h | h
    · simp [h]
    exact mul_nonpos_of_nonneg_of_nonpos L.nonneg (log_nonpos (v.abv.nonneg _) (h i))
  exact (add_le_of_nonpos_right h').trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) (D.pos.le.trans hr.1))

lemma RealizesRow.of_flag {F : Flag} (hk : 0 < κ) (σ : Gal(K/ℚ))
    (hy : ∀ i : Fin 2,
      W.HasTapMod c (t + if i = 0 then F.w / 2 else -(F.w / 2)) 0
        (fun j ω => ∑ k, (F.mat i k : 𝓞 K) * y k j ω))
    (h : (flagBox F D).Contains v χ) :
    RealizesRow W c (D.scale κ hk) t χ (σ • y) := by
  obtain ⟨a, ha, rfl⟩ := h
  refine RealizesRow.of_linearCombination _ a _ (fun i => (D.scale κ hk).window_up ..)
    (fun i => ScaledModel.RealizesProfile.up_of_exact_q852 (tapped_conj_q852 σ (hy i)) _) ?_ ?_
  · intro j ω
    have e (z : ℤ) : σ • (z : 𝓞 K) = z := by
      apply RingOfIntegers.ext
      change σ ((z : 𝓞 K) : K) = _
      simp
    simp [flagBox, Fin.sum_univ_two, e]
    ring!
  intro i hai r hr
  rw [(D.scale κ hk).up_of_mem _ _ hr]
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right ..)
    ((D.scale κ hk).pos.le.trans hr.1))
  have hlog := mul_le_mul_of_nonneg_left ((log_le_iff_le_exp (v.abv.pos hai)).mpr (ha i)) hk.le
  simp only [flagBox, flagRate] at hlog
  have hw := div_nonneg F.w_nonneg zero_le_two
  split
  · next hi =>
      rw [ite_eq_left hi] at hlog
      linarith [mul_le_mul_of_nonneg_right (show κ * D.lo ≤ r from hr.1) hw]
  · next hi =>
      rw [ite_eq_right hi] at hlog
      linarith [mul_le_mul_of_nonneg_right (show r ≤ κ * D.hi from hr.2.le) hw]

/-- At zero temperature, realization on a basis of rows gives realization on each coordinate. -/
lemma realizesProfile_of_basis (hk : κ = 0) (b : Module.Basis (Fin 2) K (Row K))
    (hy : ∀ i, RealizesRow W c D t (b i) y) (k : Fin 2) :
    L.RealizesProfile W c (D.up 0 t) (y k) := by
  subst κ
  simp only [RealizesRow, zero_mul, Band.lid_zero_q852] at hy
  let a i := b.repr (Pi.single k 1) i
  refine ScaledModel.RealizesProfile.linearCombination Finset.univ (fun i => a i / (clearRow (b i)).d)
    (fun i _ => hy i) ?_ (fun _ _ => (D.window_up ..).toRadial)
    (D.window_up ..).toRadial (by simp)
  intro j ω
  calc
    _ = ∑ l : Fin 2, (Pi.single k 1 : Row K) l * y l j ω := by simp [Pi.single_apply]
    _ = ∑ l, ∑ i, a i * (b i l * y l j ω) := by
      refine Finset.sum_congr rfl fun l _ => ?_
      have ha : ∑ i, a i * b i l = (Pi.single k 1 : Row K) l := by
        simpa using congrFun (b.sum_repr (Pi.single k 1)) l
      rw [← ha, Finset.sum_mul]
      simp_rw [mul_assoc]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hd : ((clearRow (b i)).d : K) ≠ 0 := by exact_mod_cast (clearRow (b i)).ne
      rw [clear_eq, ← Finset.mul_sum]
      field_simp

end OAI.NumberTheory.Beal.NeutralSubstitution
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_SectorTap_Tile
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.mass_side _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.Jets.down_modO _root_.OAI.NumberTheory.Beal.Jets.reduce_modO _root_.OAI.NumberTheory.Beal.LocalModel.μShape_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.ScaledModel.RealizesProfile.zero _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.discount _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.fee _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.pull _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.strip _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.off_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.page_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.start_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.tap_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.top_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.weight_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.win_scale _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_discount _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_tap _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_win _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.discount_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pull_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pure_strip _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_one _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.strip_run _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.Read

open Cone SectorTap NumberField Filter Real

variable {ι : Type} {u : Ultrafilter ι}
variable {K S : Type} [Field K] [NumberField K] [Finite S]
variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
variable {c : Cut} {d R ℓ : ℝ} {f : X → 𝓞 K}

-- Cost estimate before choosing the slack parameter.
private theorem tile_bound (L : Series u) (b : Module.Basis S ℤ (𝓞 K))
    (hd : 0 ≤ d) (hR : 0 ≤ R) (hℓ : 0 ≤ ℓ)
    (hf : A.Typed c.I f)
    (hb : ∀ x i, |(b.equivFun (f x) i : ℝ)| ≤ exp R)
    (p : ℕ) [NeZero p] {g : X → ModO K p}
    (hg : A.Typed c.J g) :
    (tapMod c d 0 (fun x => f x + ModO.rep b (g x)) :
      Read L (fun _ => A)).UB ⊥ (Asymptotic.const u
        (c.J.mass * d * (Nat.card S * log (p + 2 * exp (R+ℓ+ℓ))) +
          2 * fee (Nat.card (Unit × S)) d (c.I.hi - c.I.lo) R ℓ)) := by
  obtain ⟨Y,_,_,B,e,proj,k,hs⟩ := exists_cast (c := c) (r := fun _ : Unit => R)
    L b le_rfl hd hR hℓ (hf.post (fun x (_ : Unit) => x)) (fun _ => hR)
    (fun _ => le_rfl) (fun x _ => hb x)
  let z (x : X) := ModO.rep b (g x)
  let v (t : Y × Box S (fun _ : Unit => R+ℓ+ℓ)) := t.2.val b () + z (proj t)
  have hz : A.Typed c.J z := hg.post (ModO.rep b)
  have hv : (B.prod (Env.atom c.J _)).Typed c.J v := by
    intro t t' h
    unfold v
    rw [hz (k.loc h), h.2 le_rfl]
  have hcard : log (Set.range v).ncard ≤ Nat.card S * log (p + 2 * exp (R+ℓ+ℓ)) := by
    let := Fintype.ofFinite S
    refine (log_range_le v b.equivFun b.equivFun.injective
      (fun _ => -exp (R+ℓ+ℓ)) (fun _ => exp (R+ℓ+ℓ) + p - 1) ?_).trans ?_
    · intro t i
      obtain ⟨hz1,hz2⟩ := ModO.rep_bound b (g (proj t)) i
      have hzlo : 0 ≤ (b.equivFun (z (proj t)) i : ℝ) := by exact_mod_cast hz1
      have hzhi : (b.equivFun (z (proj t)) i : ℝ) + 1 ≤ p := by
        exact_mod_cast Int.add_one_le_iff.mpr hz2
      obtain ⟨hl,hh⟩ := abs_le.mp (t.2.val_bound b () i)
      simp only [v, map_add, Pi.add_apply, Int.cast_add]
      exact ⟨by linarith, by linarith⟩
    · simp [Nat.card_eq_fintype_card]
      ring_nf
      exact le_rfl
  rw [map_add]
  refine k.ub ?_
  have hu := tap_ub (L := L) (up d) 0 (.of_forall fun _ => hv)
  simp only [tap_zero, temp_up, temp_zero, sub_zero, max_eq_left hd, Sector.width_const,
    Asymptotic.mk_const] at hu
  refine ((hu.sup_right e).mono ?_ (sup_le_sup_right bot_le _)).weaken
    (Asymptotic.const_le.mpr (mul_le_mul_of_nonneg_left hcard (mul_nonneg c.J.mass_pos.le hd)))
  refine le_iff.mpr fun W t ht => ?_
  obtain ⟨ht,he⟩ := World.sees_sup.mp ht
  obtain ⟨ha,hat⟩ := World.sees_tap.mp ht
  have htv : W.HasTapMod c d 0 (fun i w => v (t i w)) :=
    World.hasTapMod_of_at (ha.typed (.of_forall fun _ => hv.mono c.le)) (ha.zero.map _)
      hat (by simp)
  have hfz : A.Typed c.I (fun x => f x + z x) := fun _ _ h => by
    simp only [hf h, hz.mono c.le h]
  refine k.sees.mpr ⟨ha, World.sees_tapMod_of hfz (ha.map k.loc_ev) ?_⟩
  refine ((hs W t he ()).add htv).congr (.of_forall fun _ => funext fun _ => ?_)
  simp [v, z, ← add_assoc]

private theorem tile_small (a n d D R : ℝ) (ha : 0 ≤ a) (hn : 0 ≤ n)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, ∃ ℓ : ℝ, 0 ≤ ℓ ∧
      a * (n * log (p + 2 * exp (R+ℓ+ℓ))) + 2 * fee n d D R ℓ
        ≤ a * n * log p + ε / log p := by
  let C := a*n*(2*exp R) + 2*(d*n*(R+14+4*D))
  have ht : Tendsto (fun p : ℕ => log p / 9) atTop atTop :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num)
  have he : Tendsto (fun t : ℝ => (9*C) * (t * exp (-t))) atTop (nhds 0) := by
    simpa using (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul (9*C)
  filter_upwards [eventually_gt_atTop 1, (he.comp ht).eventually (ge_mem_nhds hε)] with p hp he
  let t := log p / 9
  change (9*C) * (t * exp (-t)) ≤ ε at he
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := hp1.trans' one_pos
  have hl := log_pos hp1
  have ht : 0 < t := by unfold t; positivity
  refine ⟨4*t, by positivity, ?_⟩
  have hx : log (p + 2 * exp (R+4*t+4*t)) ≤ log p + 2*exp R * exp (-t) := by
    refine log_le_log_add (by positivity) hp0 (le_of_eq ?_)
    rw [show R+4*t+4*t = R + -t + log p by unfold t; ring,
      exp_add, exp_add, exp_log hp0]
    ring
  calc
    _ ≤ a * (n * (log p + 2*exp R * exp (-t))) + 2 * fee n d D R (4*t) := by gcongr
    _ = a*n*log p + C*exp (-t) := by
      unfold C fee
      rw [show -(4*t)/4 = -t by ring]
      ring
    _ ≤ _ := by
      refine add_le_add le_rfl ((le_div_iff₀ hl).mpr ?_)
      rw [show log p = 9*t by unfold t; ring]
      linarith

/-- Add an independent tile to a fixed integral signal and exact-tap the sum on
a subsector. This costs at most the price of tapping the tile alone, plus
`o(1/log p)`; universal bound, uniformly in series. -/
theorem tile_ub (b : Module.Basis S ℤ (𝓞 K))
    (hd : 0 ≤ d) (hf : A.Typed c.I f) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, ∀ [NeZero p] {ι : Type} {u : Ultrafilter ι} (L : Series u),
      (tapMod c d 0 (fun x => f x.1 + ModO.rep b x.2) :
        Read L (fun _ => A.prod (Env.atom c.J (ModO K p)))).UB ⊥
        (Asymptotic.const u (c.J.mass * d * Module.finrank ℚ K * log p + ε / log p)) := by
  obtain ⟨R,hR,hb⟩ := exists_bound b f
  let := Fintype.ofFinite S
  have hcard : Module.finrank ℚ K = Nat.card S := by
    rw [← RingOfIntegers.rank, Module.finrank_eq_card_basis b, Nat.card_eq_fintype_card]
  have ha := mul_nonneg c.J.mass_pos.le hd
  filter_upwards [tile_small _ (Nat.card S) d (c.I.hi - c.I.lo) R ha
    (by positivity) ε hε] with p hp
  obtain ⟨ℓ,hℓ,h⟩ := hp
  intro _ ι u L
  refine (tile_bound L b hd hR hℓ (hf.comp Env.local_fst) (fun x => hb x.1) p
    (Env.local_atom.mp Env.local_snd)).weaken (Asymptotic.const_le.mpr ?_)
  simpa [Nat.card_prod, hcard] using h

end OAI.NumberTheory.Beal.ProbeCalculus.Read
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_SectorTap_Exact
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus

open Cone Filter NumberField

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {K : Type} [Field K]
variable {c : Cut} {d : ℝ}

variable [NumberField K] {X : Type} [Finite X] [Nonempty X] {A : Env X} {f : X → 𝓞 K}

variable [Fact (¬ CountableInterFilter u.toFilter)] {m : ℕ}

namespace Read

theorem tapMod_mono (hf : A.Typed c.I f) {d' : ℝ} (hd : d ≤ d') :
    (tapMod c d m f : Read L (fun _ => A)) ≤ tapMod c d' m f := by
  refine le_iff.mpr fun W x => ?_
  rw [World.sees_tapMod hf, World.sees_tapMod hf]
  exact fun ⟨ha,h⟩ => ⟨ha,h.mono hd⟩

end Read
end OAI.NumberTheory.Beal.ProbeCalculus
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_SectorTap_Interpolation
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.LocalModel.μShape_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.ScaledModel.RealizesProfile.zero _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.discount _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.fee _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.pull _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.strip _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.off_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.page_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.start_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.tap_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.top_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.weight_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.win_scale _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_discount _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_tap _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_win _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.discount_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pull_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pure_strip _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_one _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.strip_run _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.Read

open Cone Filter NumberField

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {t : ℝ}

section

variable {X Y : ι → Type}
variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] {A : ∀ i, Env (X i)}
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
variable {I J : Sector} {f : ∀ i, X i → Y i}
variable (hf : ∀ᶠ i in u, (A i).Typed I (f i)) (hle : J ≤ I)
include hf hle

theorem read_shift_focus (P : Probe L J Y) (a b : Plane)
    (h : ∀ r ∈ I, temp r (b+a) ≤ 0) :
    (((P.focus I b).shift a).read f : Read L A) = ((P.shift a).focus I 0).read f := by
  rw [Probe.shift_focus _ _ _ hle]
  refine Read.ext fun W x hx => ?_
  rw [World.sees_read hf, World.sees_read hf]
  have h0 := hx.zero.map f
  have h1 := h0.cool_on (hx.typed hf) (b := b+a) (by simpa using h)
  exact ⟨fun ⟨_,h⟩ => ⟨hx,h.change_focus hle h0⟩,
    fun ⟨_,h⟩ => ⟨hx,h.change_focus hle h1⟩⟩

theorem interp_read_focus_shift (P : Probe L J Y) {a b c : Plane}
    (h : c = (1 - t) • a + t • b) :
    Interp t (((P.shift a).focus I 0).read f : Read L A)
      (((P.shift b).focus I 0).read f) (((P.shift c).focus I 0).read f) := by
  let g (r : ℝ) := max (temp r a) (max (temp r b) (temp r c))
  have hg : Continuous g := by unfold g temp; fun_prop
  obtain ⟨M,hM⟩ := ((show IsCompact (I : Set ℝ) from isCompact_Icc).image hg).bddAbove
  have hm (r) (hr : r ∈ I) : temp r a ≤ M ∧ temp r b ≤ M ∧ temp r c ≤ M := by
    simpa [g] using hM (Set.mem_image_of_mem g hr)
  have k := interp_read_shift hf (P.focus I (up (-M))) h
  rw [read_shift_focus hf hle, read_shift_focus hf hle, read_shift_focus hf hle] at k
  · exact k
  all_goals
    intro r hr
    obtain ⟨ha,hb,hc⟩ := hm r hr
    rw [temp_add, temp_up]
    linarith

theorem interp_read_mask {a b c : Plane}
    (h : c = (1 - t) • a + t • b) :
    Interp t ((Probe.mask (I := I) J 0 a).read f : Read L A)
      ((Probe.mask (I := I) J 0 b).read f) ((Probe.mask (I := I) J 0 c).read f) := by
  simpa [Probe.mask, Probe.shift_tap] using
    interp_read_focus_shift (L := L) hf hle (Probe.tap 0) h

end

variable {K X : Type} [Field K] [NumberField K]
variable [Finite X] [Nonempty X] {A : Env X} {c : Cut} {f : X → 𝓞 K}

theorem interp_tapMod (hf : A.Typed c.I f) {d₀ d₁ d : ℝ} {m : ℕ}
    (h : d = (1-t) * d₀ + t * d₁) :
    Interp t (tapMod c d₀ m f : Read L (fun _ => A)) (tapMod c d₁ m f) (tapMod c d m f) := by
  have hd : up d = (1-t) • up d₀ + t • up d₁ := by rw [h, up_add, up_mul, up_mul]
  rcases eq_or_ne m 0 with rfl | hm
  · rw [tapMod_exact, tapMod_exact, tapMod_exact]
    exact interp_read_mask (by exact .of_forall fun _ => hf.post _) c.le hd
  · have : NeZero m := ⟨hm⟩
    rw [tapMod_ne_zero, tapMod_ne_zero, tapMod_ne_zero]
    exact interp_read_mask (by exact .of_forall fun _ => hf.post _) c.le hd

end OAI.NumberTheory.Beal.ProbeCalculus.Read
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_WindowPrice_Local
attribute [-instance] _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.leaf_hi _root_.OAI.NumberTheory.Beal.Angle.leaf_lo _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.Chart.len _root_.OAI.NumberTheory.Beal.Jets.freq_zero _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.exact_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.unitDet_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.logBand_hi _root_.OAI.NumberTheory.Beal.NeutralSubstitution.logBand_lo _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.cp_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.cp_one _root_.OAI.NumberTheory.Beal.ScaledModel.cp_zero _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.Sensor.bandAt_scale _root_.OAI.NumberTheory.Beal.Sensor.bandAt_zero _root_.OAI.NumberTheory.Beal.Sensor.prob_scale _root_.OAI.NumberTheory.Beal.Sensor.ratio_bandAt _root_.OAI.NumberTheory.Beal.Sensor.ratio_scale _root_.OAI.NumberTheory.Beal.Weighted.mem_overPrimes _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.strip _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.off_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.page_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.start_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.tap_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.top_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.weight_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.win_scale _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pure_strip _root_.OAI.NumberTheory.Beal.WindowPrice.Test.strip_run _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.radius_span _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.abv_ofHom _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal
open NumberField OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)

namespace WindowPrice.Win
open Filter

variable [L.WindowLaws] {X : Type} [Finite X] [Nonempty X] {A : Env X}
variable (w : Win K A) {D E : Band} {h s h' s' : ℝ}

open MeasureTheory

theorem interp_read_top {t H S : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hle : ∀ r ∈ D, H + S/r ≤ (1-t) * (h + s/r) + t * (h' + s'/r)) :
    Read.Interp t (w.read L D h s) (w.read L D h' s') (w.read L D H S) := by
  refine L.interp_view (D.window_lid ..).toRadial (D.window_lid ..).toRadial
    (D.window_lid ..).toRadial ht ?_ w.glob_typed
  intro r _
  by_cases hr : r ∈ D
  · simp only [D.lid_of_mem _ _ _ hr]
    have ht' : 0 ≤ 1-t := sub_nonneg.mpr ht.2
    exact max_le
      (add_nonneg (mul_nonneg ht' (le_max_left ..)) (mul_nonneg ht.1 (le_max_left ..)))
      ((hle r hr).trans (add_le_add
        (mul_le_mul_of_nonneg_left (le_max_right ..) ht')
        (mul_le_mul_of_nonneg_left (le_max_right ..) ht.1)))
  · simp [D.lid_of_notMem _ _ _ hr]

theorem interp_read {t H : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hle : H ≤ (1-t)*h + t*h') :
    Read.Interp t (w.read L D h s) (w.read L D h' s) (w.read L D H s) :=
  w.interp_read_top L ht fun _ _ => (add_le_add_left hle _).trans_eq (by ring)

end WindowPrice.Win

namespace WindowPrice
open Filter

variable {X : Type} [Finite X] [Nonempty X] {A : Env X}

theorem Tap.read_mono (t : Tap K A) {h h' : ℝ} (hh : h ≤ h') :
    t.read L h ≤ t.read L h' :=
  Read.tapMod_mono t.typed hh

variable {Y : Type} [Finite Y] [Nonempty Y] {E : Env Y} {f : Y → X} (hf : E.Local A f)

theorem Tap.interp_read (x : Tap K A) {t h h' H : ℝ} (hle : H ≤ (1-t)*h + t*h') :
    Read.Interp t (x.read L h) (x.read L h') (x.read L H) :=
  (Read.interp_tapMod x.typed rfl).mono le_rfl le_rfl (x.read_mono L hle)

variable [L.WindowLaws]

theorem Cmd.interp_read (c : Cmd K A) {t h h' H : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hle : H ≤ (1-t)*h + t*h') :
    Read.Interp t (c.read L h) (c.read L h') (c.read L H) := by
  cases c with
  | tap x => exact x.interp_read L hle
  | win w D => exact w.interp_read L ht hle

end WindowPrice
end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_WindowPrice_CostReduction
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tactic `reduce_test_cost`

Convert a goal about prices in a zoom lab to one about reading costs.
-/

namespace OAI.NumberTheory.Beal.WindowPrice.Unbill

-- Helpers: a certificate for a subexpression is just an equality.
section

variable {ι : Type} {u : Ultrafilter ι}
variable {x y : ℝ} {a b : Asymptotic u}

theorem le (h : Asymptotic.const u x = a) (k : Asymptotic.const u y = b) :
    a ≤ b → x ≤ y := by rw [← h, ← k, Asymptotic.const_le]; exact id

theorem add (h : Asymptotic.const u x = a) (k : Asymptotic.const u y = b) :
    Asymptotic.const u (x + y) = a + b := by rw [map_add, h, k]

theorem left (c : ℝ) (h : Asymptotic.const u x = a) :
    Asymptotic.const u (c * x) = c • a := by rw [Asymptotic.const_mul, h]

end

end OAI.NumberTheory.Beal.WindowPrice.Unbill
end

section
-- module Solutions.OAIQ852BL.Beal_WindowPrice_Price
attribute [-instance] _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Calibration.State.scale_ask _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.freq_zero _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.exact_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.unitDet_std _root_.OAI.NumberTheory.Beal.Packet.markers_zero _root_.OAI.NumberTheory.Beal.Packet.scale_marker _root_.OAI.NumberTheory.Beal.Packet.scale_markers _root_.OAI.NumberTheory.Beal.Packet.scale_tap _root_.OAI.NumberTheory.Beal.Packet.scale_taps _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.cp_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.cp_one _root_.OAI.NumberTheory.Beal.ScaledModel.cp_zero _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.Weighted.mem_overPrimes _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.strip _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.off_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.page_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.start_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.tap_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.top_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.weight_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.win_scale _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pure_strip _root_.OAI.NumberTheory.Beal.WindowPrice.Test.strip_run _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.radius_span _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.abv_ofHom _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal
open NumberField OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)
namespace WindowPrice
open Filter

variable {X : Type} [Finite X] [Nonempty X] {A : Env X}

namespace TestPrice.At

variable {b : TestPrice K} (hb : b.At v κ)
include hb

variable [pr : Profiles]
include pr

theorem cost_mono {t t' : Test K A} (h : t ≤ t') : b.cost t ≤ b.cost t' := by
  obtain ⟨x, rfl⟩ := exists_add_of_le h
  exact hb.cost_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem cost_interp {t₀ t₁ t : Test K A} {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ L : ScaledModel v κ, Read.Interp s (t₀.read L) (t₁.read L) (t.read L)) :
    b.cost t ≤ (1-s)*b.cost t₀ + s*b.cost t₁ := by
  exact (by rename_i ec_h0 ec_h1 ec_h2 ec_h3; exact (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.transferLE K ec_h0 b (@OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v κ) (fun (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v κ) ↦ @OAI.NumberTheory.Beal.ScaledModel.testPrice K ec_h0 ec_h1 v κ L) hb (fun (oracle : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 oracle X ec_h2 ec_h3 A t) (fun (oracle : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) s) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 oracle X ec_h2 ec_h3 A t₀)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) s (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 oracle X ec_h2 ec_h3 A t₁))) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff.cost K ec_h0 X ec_h2 ec_h3 A t) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff.add K ec_h0 (fun (b : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) s) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 b X ec_h2 ec_h3 A t₀)) (fun (b : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @HMul.hMul Real Real Real
    (@instHMul Real Real.instMul) s (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 b X ec_h2 ec_h3 A t₁)) (@id (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff K ec_h0 fun (b : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) s) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 b X ec_h2 ec_h3 A t₀)) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff.const_mul K ec_h0 (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) s) (fun (b : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 b X ec_h2 ec_h3 A t₀) (@id (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff K ec_h0 fun (b : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 b X ec_h2 ec_h3 A t₀) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff.cost K ec_h0 X ec_h2 ec_h3 A t₀)))) (@id (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff K ec_h0 fun (b : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @HMul.hMul Real Real Real (@instHMul Real Real.instMul) s (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 b X ec_h2 ec_h3 A t₁)) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff.const_mul K ec_h0 s (fun (b : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 b X ec_h2 ec_h3 A t₁)
    (@id (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff K ec_h0 fun (b : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 b X ec_h2 ec_h3 A t₁) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff.cost K ec_h0 X ec_h2 ec_h3 A t₁))))) fun (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v κ) ↦ @OAI.NumberTheory.Beal.WindowPrice.Unbill.le (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 (@OAI.NumberTheory.Beal.ScaledModel.testPrice K ec_h0 ec_h1 v κ L) X ec_h2 ec_h3 A t) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) s) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 (@OAI.NumberTheory.Beal.ScaledModel.testPrice K ec_h0 ec_h1 v κ L) X ec_h2 ec_h3 A t₀)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) s (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 (@OAI.NumberTheory.Beal.ScaledModel.testPrice K ec_h0 ec_h1 v κ L) X ec_h2 ec_h3 A t₁))) (@OAI.NumberTheory.Beal.ProbeCalculus.Read.cost (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 v κ L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ X)
    (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ ec_h2) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ ec_h3) (@OAI.NumberTheory.Beal.WindowPrice.Test.read K ec_h0 ec_h1 v κ L X A ec_h2 ec_h3 t)) (@HAdd.hAdd (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@instHAdd (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@AddCommMagma.toAdd (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@AddCommSemigroup.toAddCommMagma (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@AddCommMonoid.toAddCommSemigroup (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L))
    (@AddCommGroup.toAddCommMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L))))))) (@HSMul.hSMul Real (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@instHSMul Real (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@SMulZeroClass.toSMul Real (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@AddZero.toZero (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L)
    (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@SubNegMonoid.toAddMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@AddGroup.toSubNegMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@AddCommGroup.toAddGroup (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)))))))) (@DistribSMul.toSMulZeroClass Real (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@SubNegMonoid.toAddMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@AddGroup.toSubNegMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L))
    (@AddCommGroup.toAddGroup (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)))))) (@DistribMulAction.toDistribSMul Real (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) Real.instMonoid (@SubNegMonoid.toAddMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@AddGroup.toSubNegMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@AddCommGroup.toAddGroup (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L))))) (@Module.toDistribMulAction Real (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) Real.semiring (@AddCommGroup.toAddCommMonoid
    (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L))) (@OAI.NumberTheory.Beal.Asymptotic.instModuleReal (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) s) (@OAI.NumberTheory.Beal.ProbeCalculus.Read.cost (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 v κ L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ ec_h2) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ ec_h3) (@OAI.NumberTheory.Beal.WindowPrice.Test.read K ec_h0 ec_h1 v κ L X A ec_h2 ec_h3 t₀))) (@HSMul.hSMul Real (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L)
    (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@instHSMul Real (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@SMulZeroClass.toSMul Real (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@AddZero.toZero (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@SubNegMonoid.toAddMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@AddGroup.toSubNegMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@AddCommGroup.toAddGroup (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup
    (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)))))))) (@DistribSMul.toSMulZeroClass Real (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@SubNegMonoid.toAddMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@AddGroup.toSubNegMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@AddCommGroup.toAddGroup (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)))))) (@DistribMulAction.toDistribSMul Real (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) Real.instMonoid (@SubNegMonoid.toAddMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L)
    (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@AddGroup.toSubNegMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@AddCommGroup.toAddGroup (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L))))) (@Module.toDistribMulAction Real (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) Real.semiring (@AddCommGroup.toAddCommMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L))) (@OAI.NumberTheory.Beal.Asymptotic.instModuleReal (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L))))))) s (@OAI.NumberTheory.Beal.ProbeCalculus.Read.cost (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 v κ L)
    (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ ec_h2) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ ec_h3) (@OAI.NumberTheory.Beal.WindowPrice.Test.read K ec_h0 ec_h1 v κ L X A ec_h2 ec_h3 t₁)))) (@OAI.NumberTheory.Beal.ScaledModel.const_testPrice K ec_h0 ec_h1 v κ L (@OAI.NumberTheory.Beal.Profiles.laws pr K ec_h0 ec_h1 v κ L) X ec_h2 ec_h3 A t) (@OAI.NumberTheory.Beal.WindowPrice.Unbill.add (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) s) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 (@OAI.NumberTheory.Beal.ScaledModel.testPrice K ec_h0 ec_h1 v κ L) X ec_h2 ec_h3 A t₀)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) s (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 (@OAI.NumberTheory.Beal.ScaledModel.testPrice K ec_h0 ec_h1 v κ L) X ec_h2 ec_h3 A t₁)) (@HSMul.hSMul Real (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L)
    (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@instHSMul Real (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@SMulZeroClass.toSMul Real (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@AddZero.toZero (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@SubNegMonoid.toAddMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@AddGroup.toSubNegMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@AddCommGroup.toAddGroup (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup
    (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)))))))) (@DistribSMul.toSMulZeroClass Real (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@SubNegMonoid.toAddMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@AddGroup.toSubNegMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@AddCommGroup.toAddGroup (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)))))) (@DistribMulAction.toDistribSMul Real (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) Real.instMonoid (@SubNegMonoid.toAddMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L)
    (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@AddGroup.toSubNegMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@AddCommGroup.toAddGroup (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L))))) (@Module.toDistribMulAction Real (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) Real.semiring (@AddCommGroup.toAddCommMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L))) (@OAI.NumberTheory.Beal.Asymptotic.instModuleReal (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) s) (@OAI.NumberTheory.Beal.ProbeCalculus.Read.cost (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L)
    (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 v κ L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ ec_h2) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ ec_h3) (@OAI.NumberTheory.Beal.WindowPrice.Test.read K ec_h0 ec_h1 v κ L X A ec_h2 ec_h3 t₀))) (@HSMul.hSMul Real (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@instHSMul Real (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@SMulZeroClass.toSMul Real (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@AddZero.toZero (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L))
    (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@SubNegMonoid.toAddMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@AddGroup.toSubNegMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@AddCommGroup.toAddGroup (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)))))))) (@DistribSMul.toSMulZeroClass Real (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@SubNegMonoid.toAddMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@AddGroup.toSubNegMonoid (@OAI.NumberTheory.Beal.Asymptotic
    (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@AddCommGroup.toAddGroup (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)))))) (@DistribMulAction.toDistribSMul Real (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) Real.instMonoid (@SubNegMonoid.toAddMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@AddGroup.toSubNegMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@AddCommGroup.toAddGroup (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L))))) (@Module.toDistribMulAction Real (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L)
    (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) Real.semiring (@AddCommGroup.toAddCommMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L))) (@OAI.NumberTheory.Beal.Asymptotic.instModuleReal (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L))))))) s (@OAI.NumberTheory.Beal.ProbeCalculus.Read.cost (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 v κ L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ ec_h2) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ ec_h3) (@OAI.NumberTheory.Beal.WindowPrice.Test.read K ec_h0 ec_h1 v κ L X A ec_h2 ec_h3 t₁))) (@OAI.NumberTheory.Beal.WindowPrice.Unbill.left (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 (@OAI.NumberTheory.Beal.ScaledModel.testPrice K ec_h0 ec_h1 v κ L) X ec_h2 ec_h3 A t₀)
    (@OAI.NumberTheory.Beal.ProbeCalculus.Read.cost (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 v κ L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ ec_h2) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ ec_h3) (@OAI.NumberTheory.Beal.WindowPrice.Test.read K ec_h0 ec_h1 v κ L X A ec_h2 ec_h3 t₀)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) s) (@OAI.NumberTheory.Beal.ScaledModel.const_testPrice K ec_h0 ec_h1 v κ L (@OAI.NumberTheory.Beal.Profiles.laws pr K ec_h0 ec_h1 v κ L) X ec_h2 ec_h3 A t₀)) (@OAI.NumberTheory.Beal.WindowPrice.Unbill.left (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 (@OAI.NumberTheory.Beal.ScaledModel.testPrice K ec_h0 ec_h1 v κ L) X ec_h2 ec_h3 A t₁) (@OAI.NumberTheory.Beal.ProbeCalculus.Read.cost (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 v κ L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ X)
    (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ ec_h2) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ ec_h3) (@OAI.NumberTheory.Beal.WindowPrice.Test.read K ec_h0 ec_h1 v κ L X A ec_h2 ec_h3 t₁)) s (@OAI.NumberTheory.Beal.ScaledModel.const_testPrice K ec_h0 ec_h1 v κ L (@OAI.NumberTheory.Beal.Profiles.laws pr K ec_h0 ec_h1 v κ L) X ec_h2 ec_h3 A t₁))) (@OAI.NumberTheory.Beal.ProbeCalculus.Read.Interp.cost (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 v κ L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ ec_h2) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ ec_h3) (@OAI.NumberTheory.Beal.WindowPrice.Test.read K ec_h0 ec_h1 v κ L X A ec_h2 ec_h3 t₀) (@OAI.NumberTheory.Beal.WindowPrice.Test.read K ec_h0 ec_h1 v κ L X A ec_h2 ec_h3 t₁) (@OAI.NumberTheory.Beal.WindowPrice.Test.read K ec_h0 ec_h1 v κ L X A ec_h2 ec_h3 t) s (h L) hs)))

end TestPrice.At

end WindowPrice
end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_WindowPrice_Mix
attribute [-instance] _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Calibration.State.scale_ask _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.freq_zero _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.exact_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.unitDet_std _root_.OAI.NumberTheory.Beal.Packet.markers_zero _root_.OAI.NumberTheory.Beal.Packet.scale_marker _root_.OAI.NumberTheory.Beal.Packet.scale_markers _root_.OAI.NumberTheory.Beal.Packet.scale_tap _root_.OAI.NumberTheory.Beal.Packet.scale_taps _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.cp_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.cp_one _root_.OAI.NumberTheory.Beal.ScaledModel.cp_zero _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.Weighted.mem_overPrimes _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.strip _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.off_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.page_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.start_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.tap_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.top_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.weight_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.win_scale _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pure_strip _root_.OAI.NumberTheory.Beal.WindowPrice.Test.strip_run _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.radius_span _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.abv_ofHom _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal
open NumberField OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)
namespace WindowPrice
open Filter

variable {X : Type} {A : Env X}

namespace Test

namespace Mix
omit [NumberField K]

variable {a b : ℝ}

theorem sum {ι : Type*} {s : Finset ι} {x y z : ι → Test K A}
    (h : ∀ i ∈ s, Mix a b (x i) (y i) (z i)) :
    Mix a b (∑ i ∈ s, x i) (∑ i ∈ s, y i) (∑ i ∈ s, z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h _ (by simp [hj]))

theorem scale (x : Test K A) {r s t : ℝ} (h : t = a*r + b*s) :
    Mix a b (x.scale r) (x.scale s) (x.scale t) := by
  induction x using Test.induct with
  | zero => simpa using (Mix.zero (K := K) (A := A) (a := a) (b := b))
  | run =>
    simp only [scale_run, h]
    exact .run (le_of_eq (by ring))
  | add x y hx hy => simpa using hx.add hy

theorem refl (x : Test K A) (s : ℝ) : Mix (1-s) s x x x := by
  simpa using scale (a := 1-s) (b := s) (r := 1) (s := 1) (t := 1) x (by ring)

end Mix
end Test

variable [Finite X] [Nonempty X] {x y z : Test K A} {a s : ℝ}

theorem Test.Mix.interp [L.WindowLaws] (h : Test.Mix (1-s) s x y z)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    Read.Interp s (x.read L) (y.read L) (z.read L) := by
  induction h with
  | zero => exact Read.interp_refl _ _
  | run h =>
    rw [Test.read_run, Test.read_run, Test.read_run]
    exact Cmd.interp_read L _ hs h
  | add _ _ hx hy => simpa using hx.sup hy

namespace TestPrice.At
variable [Profiles] {b : TestPrice K} (hb : b.At v κ)
include hb

theorem mix (hs : s ∈ Set.Icc (0 : ℝ) 1) (h : Test.Mix (1-s) s x y z) :
    b.cost z ≤ (1-s)*b.cost x + s*b.cost y :=
  hb.cost_interp hs fun L => h.interp L hs

theorem convex_cost {t : ℝ → Test K A}
    (ht : ∀ x y s, s ∈ Set.Icc (0 : ℝ) 1 →
      Test.Mix (1-s) s (t x) (t y) (t ((1-s)*x + s*y))) :
    ConvexOn ℝ Set.univ (fun x => b.cost (t x)) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a s ha hs h
  have hs' : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs, by linarith⟩
  obtain rfl : a = 1-s := by linarith
  exact hb.mix hs' (ht x y s hs')

theorem continuous_cost {t : ℝ → Test K A}
    (ht : ∀ x y s, s ∈ Set.Icc (0 : ℝ) 1 →
      Test.Mix (1-s) s (t x) (t y) (t ((1-s)*x + s*y))) :
    Continuous (fun x => b.cost (t x)) :=
  continuousOn_univ.mp ((hb.convex_cost ht).continuousOn isOpen_univ)

end TestPrice.At

end WindowPrice
end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_NeutralSubstitution_Tile
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.NeutralSubstitution

open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open Cone ProbeCalculus WindowPrice Profile Spectral
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}

variable {ι : Type} [Fintype ι]

variable {I : Sector} {t : ℝ} {D : ι → Band} {n : ℕ} [NeZero n]

variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
  (c : Cut) {f : X → 𝓞 K} {T : Test K A}

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
private theorem ec76338_5845_1_444 :
    ∀ (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (t : Real) (X : Type) (ec_h2 : Finite.{1} X) (ec_h3 : Nonempty.{1} X) (A : OAI.NumberTheory.Beal.Cone.Env X) (c : OAI.NumberTheory.Beal.Cut) (f : X → @NumberField.RingOfIntegers.{0} K ec_h0), OAI.NumberTheory.Beal.Profiles → ∀ (ec_h5 : @IsGalois.{0, 0} Rat Rat.instField K ec_h0 (@DivisionRing.toRatAlgebra.{0} K (@Field.toDivisionRing.{0} K ec_h0) (@NumberField.to_charZero.{0} K ec_h0 ec_h1))), @OAI.NumberTheory.Beal.JetAPI K ec_h0 ec_h1 ec_h5 → ∀ (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (hf : @OAI.NumberTheory.Beal.Cone.Env.Typed X (@NumberField.RingOfIntegers.{0} K ec_h0) A (OAI.NumberTheory.Beal.Cut.I c) f), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) t → ∀ (ε : Real) (N : Nat), (∀ (b : Nat), @LE.le.{0} Nat (@Preorder.toLE.{0} Nat Nat.instPreorder) N b → ∀ [inst : @NeZero.{0} Nat ec76338_5845_1_5 b] {ι : Type} {u : Ultrafilter.{0} ι} (L : @OAI.NumberTheory.Beal.ProbeCalculus.Series ι u), @OAI.NumberTheory.Beal.ProbeCalculus.Read.UB ι u L (fun (x : ι) ↦ Prod.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b)) (fun (x : ι) ↦ @OAI.NumberTheory.Beal.Cone.Env.prod X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) A (ec76338_5845_1_25 c (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b))) (fun (i : ι) ↦ @Finite.instProd.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) ec_h2 (@ec76338_5845_1_28 K ec_h0 b ec_h1 inst)) (fun (i : ι) ↦ @instNonemptyProd.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) ec_h3 (@AddTorsor.nonempty.{0, 0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@AddGroupWithOne.toAddGroup.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@Ring.toAddGroupWithOne.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@CommRing.toRing.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (ec76338_5845_1_4 K ec_h0 b)))) (@AddGroup.instAddTorsor.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@AddGroupWithOne.toAddGroup.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@Ring.toAddGroupWithOne.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@CommRing.toRing.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (ec76338_5845_1_4 K ec_h0 b))))))) (@OAI.NumberTheory.Beal.ProbeCalculus.Read.tapMod ι u L K ec_h0 ec_h1 (Prod.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b)) (@Finite.instProd.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) ec_h2 (@ec76338_5845_1_28 K ec_h0 b ec_h1 inst)) (@instNonemptyProd.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) ec_h3 (@AddTorsor.nonempty.{0, 0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@AddGroupWithOne.toAddGroup.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@Ring.toAddGroupWithOne.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@CommRing.toRing.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (ec76338_5845_1_4 K ec_h0 b)))) (@AddGroup.instAddTorsor.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@AddGroupWithOne.toAddGroup.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@Ring.toAddGroupWithOne.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@CommRing.toRing.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (ec76338_5845_1_4 K ec_h0 b))))))) (@OAI.NumberTheory.Beal.Cone.Env.prod X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) A (ec76338_5845_1_25 c (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b))) c t ec76338_5845_1_62 fun (x : Prod.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b)) ↦ ec76338_5845_1_131 K ec_h0 (f (@Prod.fst.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) x)) (@ec76338_5845_1_22 K ec_h0 b (@Module.Free.ChooseBasisIndex.{0, 0} Int (@NumberField.RingOfIntegers.{0} K ec_h0) Int.instSemiring (ec76338_5845_1_109 K ec_h0) (ec76338_5845_1_102 K ec_h0) (ec76338_5845_1_46 K ec_h0 ec_h1)) (ec76338_5845_1_154 K ec_h0 ec_h1) (ec76338_5845_1_45 K ec_h0 ec_h1) (@Prod.snd.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) x))) (@Bot.bot.{1} (@OAI.NumberTheory.Beal.ProbeCalculus.Read ι u L (fun (x : ι) ↦ Prod.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b)) (fun (x : ι) ↦ @OAI.NumberTheory.Beal.Cone.Env.prod X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) A (ec76338_5845_1_25 c (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b))) (fun (i : ι) ↦ @Finite.instProd.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) ec_h2 (@ec76338_5845_1_28 K ec_h0 b ec_h1 inst)) fun (i : ι) ↦ @instNonemptyProd.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) ec_h3 (@AddTorsor.nonempty.{0, 0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@AddGroupWithOne.toAddGroup.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@Ring.toAddGroupWithOne.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@CommRing.toRing.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (ec76338_5845_1_4 K ec_h0 b)))) (@AddGroup.instAddTorsor.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@AddGroupWithOne.toAddGroup.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@Ring.toAddGroupWithOne.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@CommRing.toRing.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (ec76338_5845_1_4 K ec_h0 b))))))) (@OrderBot.toBot.{1} (@OAI.NumberTheory.Beal.ProbeCalculus.Read ι u L (fun (x : ι) ↦ Prod.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b)) (fun (x : ι) ↦ @OAI.NumberTheory.Beal.Cone.Env.prod X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) A (ec76338_5845_1_25 c (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b))) (fun (i : ι) ↦ @Finite.instProd.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) ec_h2 (@ec76338_5845_1_28 K ec_h0 b ec_h1 inst)) fun (i : ι) ↦ @instNonemptyProd.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) ec_h3 (@AddTorsor.nonempty.{0, 0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@AddGroupWithOne.toAddGroup.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@Ring.toAddGroupWithOne.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@CommRing.toRing.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (ec76338_5845_1_4 K ec_h0 b)))) (@AddGroup.instAddTorsor.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@AddGroupWithOne.toAddGroup.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@Ring.toAddGroupWithOne.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@CommRing.toRing.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (ec76338_5845_1_4 K ec_h0 b))))))) (@Preorder.toLE.{1} (@OAI.NumberTheory.Beal.ProbeCalculus.Read ι u L (fun (x : ι) ↦ Prod.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b)) (fun (x : ι) ↦ @OAI.NumberTheory.Beal.Cone.Env.prod X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) A (ec76338_5845_1_25 c (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b))) (fun (i : ι) ↦ @Finite.instProd.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) ec_h2 (@ec76338_5845_1_28 K ec_h0 b ec_h1 inst)) fun (i : ι) ↦ @instNonemptyProd.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) ec_h3 (@AddTorsor.nonempty.{0, 0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@AddGroupWithOne.toAddGroup.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@Ring.toAddGroupWithOne.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@CommRing.toRing.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (ec76338_5845_1_4 K ec_h0 b)))) (@AddGroup.instAddTorsor.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@AddGroupWithOne.toAddGroup.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@Ring.toAddGroupWithOne.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@CommRing.toRing.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (ec76338_5845_1_4 K ec_h0 b))))))) (@PartialOrder.toPreorder.{1} (@OAI.NumberTheory.Beal.ProbeCalculus.Read ι u L (fun (x : ι) ↦ Prod.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b)) (fun (x : ι) ↦ @OAI.NumberTheory.Beal.Cone.Env.prod X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) A (ec76338_5845_1_25 c (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b))) (fun (i : ι) ↦ @Finite.instProd.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) ec_h2 (@ec76338_5845_1_28 K ec_h0 b ec_h1 inst)) fun (i : ι) ↦ @instNonemptyProd.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) ec_h3 (@AddTorsor.nonempty.{0, 0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@AddGroupWithOne.toAddGroup.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@Ring.toAddGroupWithOne.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@CommRing.toRing.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (ec76338_5845_1_4 K ec_h0 b)))) (@AddGroup.instAddTorsor.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@AddGroupWithOne.toAddGroup.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@Ring.toAddGroupWithOne.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@CommRing.toRing.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (ec76338_5845_1_4 K ec_h0 b))))))) (@SemilatticeSup.toPartialOrder.{1} (@OAI.NumberTheory.Beal.ProbeCalculus.Read ι u L (fun (x : ι) ↦ Prod.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b)) (fun (x : ι) ↦ @OAI.NumberTheory.Beal.Cone.Env.prod X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) A (ec76338_5845_1_25 c (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b))) (fun (i : ι) ↦ @Finite.instProd.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) ec_h2 (@ec76338_5845_1_28 K ec_h0 b ec_h1 inst)) fun (i : ι) ↦ @instNonemptyProd.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) ec_h3 (@AddTorsor.nonempty.{0, 0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@AddGroupWithOne.toAddGroup.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@Ring.toAddGroupWithOne.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@CommRing.toRing.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (ec76338_5845_1_4 K ec_h0 b)))) (@AddGroup.instAddTorsor.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@AddGroupWithOne.toAddGroup.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@Ring.toAddGroupWithOne.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@CommRing.toRing.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (ec76338_5845_1_4 K ec_h0 b))))))) (@OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup ι u L (fun (x : ι) ↦ Prod.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b)) (fun (x : ι) ↦ @OAI.NumberTheory.Beal.Cone.Env.prod X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) A (ec76338_5845_1_25 c (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b))) (fun (i : ι) ↦ @Finite.instProd.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) ec_h2 (@ec76338_5845_1_28 K ec_h0 b ec_h1 inst)) fun (i : ι) ↦ @instNonemptyProd.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) ec_h3 (@AddTorsor.nonempty.{0, 0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@AddGroupWithOne.toAddGroup.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@Ring.toAddGroupWithOne.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@CommRing.toRing.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (ec76338_5845_1_4 K ec_h0 b)))) (@AddGroup.instAddTorsor.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@AddGroupWithOne.toAddGroup.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@Ring.toAddGroupWithOne.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@CommRing.toRing.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (ec76338_5845_1_4 K ec_h0 b)))))))))) (@OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot ι u L (fun (x : ι) ↦ Prod.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b)) (fun (x : ι) ↦ @OAI.NumberTheory.Beal.Cone.Env.prod X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) A (ec76338_5845_1_25 c (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b))) (fun (i : ι) ↦ @Finite.instProd.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) ec_h2 (@ec76338_5845_1_28 K ec_h0 b ec_h1 inst)) fun (i : ι) ↦ @instNonemptyProd.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) ec_h3 (@AddTorsor.nonempty.{0, 0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@AddGroupWithOne.toAddGroup.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@Ring.toAddGroupWithOne.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@CommRing.toRing.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (ec76338_5845_1_4 K ec_h0 b)))) (@AddGroup.instAddTorsor.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@AddGroupWithOne.toAddGroup.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@Ring.toAddGroupWithOne.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@CommRing.toRing.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (ec76338_5845_1_4 K ec_h0 b))))))))) (@DFunLike.coe.{1, 1, 1} (@LinearMap.{0, 0, 0, 0} Real Real Real.semiring Real.semiring ec76338_5845_1_59 Real (@OAI.NumberTheory.Beal.Asymptotic.{0} ι u) Real.instAddCommMonoid (@AddCommGroup.toAddCommMonoid.{0} (@OAI.NumberTheory.Beal.Asymptotic.{0} ι u) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup.{0} ι u)) ec76338_5845_1_8 (@OAI.NumberTheory.Beal.Asymptotic.instModuleReal.{0} ι u)) Real (fun (x : Real) ↦ @OAI.NumberTheory.Beal.Asymptotic.{0} ι u) (@ec76338_5845_1_44 (@OAI.NumberTheory.Beal.Asymptotic.{0} ι u) Real.semiring Real.semiring Real.instAddCommMonoid (@AddCommGroup.toAddCommMonoid.{0} (@OAI.NumberTheory.Beal.Asymptotic.{0} ι u) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup.{0} ι u)) ec76338_5845_1_8 (@OAI.NumberTheory.Beal.Asymptotic.instModuleReal.{0} ι u) ec76338_5845_1_59) (@OAI.NumberTheory.Beal.Asymptotic.const.{0} ι u) (ec76338_5845_1_74 (ec76338_5845_1_147 K ec_h0 ec_h1 t c (Real.log (ec76338_5845_1_34 b))) (ec76338_5845_1_84 ε (Real.log (ec76338_5845_1_34 b)))))) → @Exists.{1} Real fun (R : Real) ↦ ∀ {v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0}, @Eq.{1} Real (@DFunLike.coe.{1, 1, 1} (@AbsoluteValue.{0, 0} K Real (ec76338_5845_1_192 K ec_h0) Real.semiring Real.partialOrder) K (fun (x : K) ↦ Real) (@AbsoluteValue.funLike.{0, 0} K Real (ec76338_5845_1_192 K ec_h0) Real.semiring Real.partialOrder) (@OAI.NumberTheory.Transcendence.Arith.FinPlace.abv.{0} K ec_h0 ec_h1 v) (@Int.cast.{0} K (@AddGroupWithOne.toIntCast.{0} K (@Ring.toAddGroupWithOne.{0} K (@DivisionRing.toRing.{0} K (ec76338_5845_1_13 K ec_h0)))) (@NumberField.discr.{0} K ec_h0 ec_h1))) (ec76338_5845_1_26 (@One.toOfNat1.{0} Real Real.instOne)) → @LE.le.{0} Real Real.instLE R (Real.log (ec76338_5845_1_34 (ec76338_5845_1_61 (ec76338_5845_1_193 K ec_h0 ec_h1 v)))) → ∀ {ι : Type} [Fintype.{0} ι] {D : ι → OAI.NumberTheory.Beal.Band}, @OAI.NumberTheory.Beal.NeutralSubstitution.Covers (ec76338_5845_1_193 K ec_h0 ec_h1 v) ι D → ∀ (T : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A), (∀ (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_194 K ec_h0 ec_h1 P) ec76338_5845_1_65), @OAI.NumberTheory.Beal.NeutralSubstitution.HasWindows K ec_h0 ec_h1 (ec76338_5845_1_194 K ec_h0 ec_h1 P) ec76338_5845_1_65 ι X ec_h2 ec_h3 A c L D t f T) → @LE.le.{0} Real Real.instLE (ec76338_5845_1_195 K ec_h0 ec_h1 X ec_h2 ec_h3 A P (ec76338_5845_1_184 K ec_h0 X A T (ec76338_5845_1_191 K ec_h0 t X A c f hf))) (ec76338_5845_1_74 (ec76338_5845_1_195 K ec_h0 ec_h1 X ec_h2 ec_h3 A P T) (ec76338_5845_1_84 ε (Real.log (ec76338_5845_1_34 (ec76338_5845_1_61 (ec76338_5845_1_193 K ec_h0 ec_h1 v)))))) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (t : Real) (X : Type) (ec_h2 : Finite.{1} X) (ec_h3 : Nonempty.{1} X) (A : OAI.NumberTheory.Beal.Cone.Env X) (c : OAI.NumberTheory.Beal.Cut) (f : X → @NumberField.RingOfIntegers.{0} K ec_h0) (ec_h4 : OAI.NumberTheory.Beal.Profiles) (ec_h5 : @IsGalois.{0, 0} Rat Rat.instField K ec_h0 (@DivisionRing.toRatAlgebra.{0} K (@Field.toDivisionRing.{0} K ec_h0) (@NumberField.to_charZero.{0} K ec_h0 ec_h1))) (ec_h6 : @OAI.NumberTheory.Beal.JetAPI K ec_h0 ec_h1 ec_h5) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (hf : @OAI.NumberTheory.Beal.Cone.Env.Typed X (@NumberField.RingOfIntegers.{0} K ec_h0) A (OAI.NumberTheory.Beal.Cut.I c) f) (ht : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) t) (ε : Real) (N : Nat) (hN : ∀ (b : Nat), @LE.le.{0} Nat (@Preorder.toLE.{0} Nat Nat.instPreorder) N b → ∀ [inst : @NeZero.{0} Nat ec76338_5845_1_5 b] {ι : Type} {u : Ultrafilter.{0} ι} (L : @OAI.NumberTheory.Beal.ProbeCalculus.Series ι u), @OAI.NumberTheory.Beal.ProbeCalculus.Read.UB ι u L (fun (x : ι) ↦ Prod.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b)) (fun (x : ι) ↦ @OAI.NumberTheory.Beal.Cone.Env.prod X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) A (ec76338_5845_1_25 c (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b))) (fun (i : ι) ↦ @Finite.instProd.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) ec_h2 (@ec76338_5845_1_28 K ec_h0 b ec_h1 inst)) (fun (i : ι) ↦ @instNonemptyProd.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) ec_h3 (@AddTorsor.nonempty.{0, 0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@AddGroupWithOne.toAddGroup.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@Ring.toAddGroupWithOne.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@CommRing.toRing.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (ec76338_5845_1_4 K ec_h0 b)))) (@AddGroup.instAddTorsor.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@AddGroupWithOne.toAddGroup.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@Ring.toAddGroupWithOne.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@CommRing.toRing.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (ec76338_5845_1_4 K ec_h0 b))))))) (@OAI.NumberTheory.Beal.ProbeCalculus.Read.tapMod ι u L K ec_h0 ec_h1 (Prod.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b)) (@Finite.instProd.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) ec_h2 (@ec76338_5845_1_28 K ec_h0 b ec_h1 inst)) (@instNonemptyProd.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) ec_h3 (@AddTorsor.nonempty.{0, 0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@AddGroupWithOne.toAddGroup.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@Ring.toAddGroupWithOne.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@CommRing.toRing.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (ec76338_5845_1_4 K ec_h0 b)))) (@AddGroup.instAddTorsor.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@AddGroupWithOne.toAddGroup.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@Ring.toAddGroupWithOne.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@CommRing.toRing.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (ec76338_5845_1_4 K ec_h0 b))))))) (@OAI.NumberTheory.Beal.Cone.Env.prod X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) A (ec76338_5845_1_25 c (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b))) c t ec76338_5845_1_62 fun (x : Prod.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b)) ↦ ec76338_5845_1_131 K ec_h0 (f (@Prod.fst.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) x)) (@ec76338_5845_1_22 K ec_h0 b (@Module.Free.ChooseBasisIndex.{0, 0} Int (@NumberField.RingOfIntegers.{0} K ec_h0) Int.instSemiring (ec76338_5845_1_109 K ec_h0) (ec76338_5845_1_102 K ec_h0) (ec76338_5845_1_46 K ec_h0 ec_h1)) (ec76338_5845_1_154 K ec_h0 ec_h1) (ec76338_5845_1_45 K ec_h0 ec_h1) (@Prod.snd.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) x))) (@Bot.bot.{1} (@OAI.NumberTheory.Beal.ProbeCalculus.Read ι u L (fun (x : ι) ↦ Prod.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b)) (fun (x : ι) ↦ @OAI.NumberTheory.Beal.Cone.Env.prod X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) A (ec76338_5845_1_25 c (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b))) (fun (i : ι) ↦ @Finite.instProd.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) ec_h2 (@ec76338_5845_1_28 K ec_h0 b ec_h1 inst)) fun (i : ι) ↦ @instNonemptyProd.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) ec_h3 (@AddTorsor.nonempty.{0, 0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@AddGroupWithOne.toAddGroup.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@Ring.toAddGroupWithOne.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@CommRing.toRing.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (ec76338_5845_1_4 K ec_h0 b)))) (@AddGroup.instAddTorsor.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@AddGroupWithOne.toAddGroup.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@Ring.toAddGroupWithOne.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@CommRing.toRing.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (ec76338_5845_1_4 K ec_h0 b))))))) (@OrderBot.toBot.{1} (@OAI.NumberTheory.Beal.ProbeCalculus.Read ι u L (fun (x : ι) ↦ Prod.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b)) (fun (x : ι) ↦ @OAI.NumberTheory.Beal.Cone.Env.prod X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) A (ec76338_5845_1_25 c (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b))) (fun (i : ι) ↦ @Finite.instProd.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) ec_h2 (@ec76338_5845_1_28 K ec_h0 b ec_h1 inst)) fun (i : ι) ↦ @instNonemptyProd.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) ec_h3 (@AddTorsor.nonempty.{0, 0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@AddGroupWithOne.toAddGroup.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@Ring.toAddGroupWithOne.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@CommRing.toRing.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (ec76338_5845_1_4 K ec_h0 b)))) (@AddGroup.instAddTorsor.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@AddGroupWithOne.toAddGroup.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@Ring.toAddGroupWithOne.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@CommRing.toRing.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (ec76338_5845_1_4 K ec_h0 b))))))) (@Preorder.toLE.{1} (@OAI.NumberTheory.Beal.ProbeCalculus.Read ι u L (fun (x : ι) ↦ Prod.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b)) (fun (x : ι) ↦ @OAI.NumberTheory.Beal.Cone.Env.prod X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) A (ec76338_5845_1_25 c (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b))) (fun (i : ι) ↦ @Finite.instProd.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) ec_h2 (@ec76338_5845_1_28 K ec_h0 b ec_h1 inst)) fun (i : ι) ↦ @instNonemptyProd.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) ec_h3 (@AddTorsor.nonempty.{0, 0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@AddGroupWithOne.toAddGroup.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@Ring.toAddGroupWithOne.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@CommRing.toRing.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (ec76338_5845_1_4 K ec_h0 b)))) (@AddGroup.instAddTorsor.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@AddGroupWithOne.toAddGroup.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@Ring.toAddGroupWithOne.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@CommRing.toRing.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (ec76338_5845_1_4 K ec_h0 b))))))) (@PartialOrder.toPreorder.{1} (@OAI.NumberTheory.Beal.ProbeCalculus.Read ι u L (fun (x : ι) ↦ Prod.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b)) (fun (x : ι) ↦ @OAI.NumberTheory.Beal.Cone.Env.prod X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) A (ec76338_5845_1_25 c (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b))) (fun (i : ι) ↦ @Finite.instProd.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) ec_h2 (@ec76338_5845_1_28 K ec_h0 b ec_h1 inst)) fun (i : ι) ↦ @instNonemptyProd.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) ec_h3 (@AddTorsor.nonempty.{0, 0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@AddGroupWithOne.toAddGroup.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@Ring.toAddGroupWithOne.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@CommRing.toRing.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (ec76338_5845_1_4 K ec_h0 b)))) (@AddGroup.instAddTorsor.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@AddGroupWithOne.toAddGroup.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@Ring.toAddGroupWithOne.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@CommRing.toRing.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (ec76338_5845_1_4 K ec_h0 b))))))) (@SemilatticeSup.toPartialOrder.{1} (@OAI.NumberTheory.Beal.ProbeCalculus.Read ι u L (fun (x : ι) ↦ Prod.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b)) (fun (x : ι) ↦ @OAI.NumberTheory.Beal.Cone.Env.prod X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) A (ec76338_5845_1_25 c (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b))) (fun (i : ι) ↦ @Finite.instProd.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) ec_h2 (@ec76338_5845_1_28 K ec_h0 b ec_h1 inst)) fun (i : ι) ↦ @instNonemptyProd.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) ec_h3 (@AddTorsor.nonempty.{0, 0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@AddGroupWithOne.toAddGroup.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@Ring.toAddGroupWithOne.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@CommRing.toRing.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (ec76338_5845_1_4 K ec_h0 b)))) (@AddGroup.instAddTorsor.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@AddGroupWithOne.toAddGroup.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@Ring.toAddGroupWithOne.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@CommRing.toRing.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (ec76338_5845_1_4 K ec_h0 b))))))) (@OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup ι u L (fun (x : ι) ↦ Prod.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b)) (fun (x : ι) ↦ @OAI.NumberTheory.Beal.Cone.Env.prod X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) A (ec76338_5845_1_25 c (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b))) (fun (i : ι) ↦ @Finite.instProd.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) ec_h2 (@ec76338_5845_1_28 K ec_h0 b ec_h1 inst)) fun (i : ι) ↦ @instNonemptyProd.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) ec_h3 (@AddTorsor.nonempty.{0, 0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@AddGroupWithOne.toAddGroup.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@Ring.toAddGroupWithOne.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@CommRing.toRing.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (ec76338_5845_1_4 K ec_h0 b)))) (@AddGroup.instAddTorsor.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@AddGroupWithOne.toAddGroup.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@Ring.toAddGroupWithOne.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@CommRing.toRing.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (ec76338_5845_1_4 K ec_h0 b)))))))))) (@OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot ι u L (fun (x : ι) ↦ Prod.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b)) (fun (x : ι) ↦ @OAI.NumberTheory.Beal.Cone.Env.prod X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) A (ec76338_5845_1_25 c (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b))) (fun (i : ι) ↦ @Finite.instProd.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) ec_h2 (@ec76338_5845_1_28 K ec_h0 b ec_h1 inst)) fun (i : ι) ↦ @instNonemptyProd.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) ec_h3 (@AddTorsor.nonempty.{0, 0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@AddGroupWithOne.toAddGroup.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@Ring.toAddGroupWithOne.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@CommRing.toRing.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (ec76338_5845_1_4 K ec_h0 b)))) (@AddGroup.instAddTorsor.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@AddGroupWithOne.toAddGroup.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@Ring.toAddGroupWithOne.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (@CommRing.toRing.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 b) (ec76338_5845_1_4 K ec_h0 b))))))))) (@DFunLike.coe.{1, 1, 1} (@LinearMap.{0, 0, 0, 0} Real Real Real.semiring Real.semiring ec76338_5845_1_59 Real (@OAI.NumberTheory.Beal.Asymptotic.{0} ι u) Real.instAddCommMonoid (@AddCommGroup.toAddCommMonoid.{0} (@OAI.NumberTheory.Beal.Asymptotic.{0} ι u) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup.{0} ι u)) ec76338_5845_1_8 (@OAI.NumberTheory.Beal.Asymptotic.instModuleReal.{0} ι u)) Real (fun (x : Real) ↦ @OAI.NumberTheory.Beal.Asymptotic.{0} ι u) (@ec76338_5845_1_44 (@OAI.NumberTheory.Beal.Asymptotic.{0} ι u) Real.semiring Real.semiring Real.instAddCommMonoid (@AddCommGroup.toAddCommMonoid.{0} (@OAI.NumberTheory.Beal.Asymptotic.{0} ι u) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup.{0} ι u)) ec76338_5845_1_8 (@OAI.NumberTheory.Beal.Asymptotic.instModuleReal.{0} ι u) ec76338_5845_1_59) (@OAI.NumberTheory.Beal.Asymptotic.const.{0} ι u) (ec76338_5845_1_74 (ec76338_5845_1_147 K ec_h0 ec_h1 t c (Real.log (ec76338_5845_1_34 b))) (ec76338_5845_1_84 ε (Real.log (ec76338_5845_1_34 b)))))) ↦ @Exists.intro.{1} Real (fun (R : Real) ↦ ∀ {v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0}, @Eq.{1} Real (@DFunLike.coe.{1, 1, 1} (@AbsoluteValue.{0, 0} K Real (ec76338_5845_1_192 K ec_h0) Real.semiring Real.partialOrder) K (fun (x : K) ↦ Real) (@AbsoluteValue.funLike.{0, 0} K Real (ec76338_5845_1_192 K ec_h0) Real.semiring Real.partialOrder) (@OAI.NumberTheory.Transcendence.Arith.FinPlace.abv.{0} K ec_h0 ec_h1 v) (@Int.cast.{0} K (@AddGroupWithOne.toIntCast.{0} K (@Ring.toAddGroupWithOne.{0} K (@DivisionRing.toRing.{0} K (ec76338_5845_1_13 K ec_h0)))) (@NumberField.discr.{0} K ec_h0 ec_h1))) (ec76338_5845_1_26 (@One.toOfNat1.{0} Real Real.instOne)) → @LE.le.{0} Real Real.instLE R (Real.log (ec76338_5845_1_34 (ec76338_5845_1_61 (ec76338_5845_1_193 K ec_h0 ec_h1 v)))) → ∀ {ι : Type} [Fintype.{0} ι] {D : ι → OAI.NumberTheory.Beal.Band}, @OAI.NumberTheory.Beal.NeutralSubstitution.Covers (ec76338_5845_1_193 K ec_h0 ec_h1 v) ι D → ∀ (T : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A), (∀ (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_194 K ec_h0 ec_h1 P) ec76338_5845_1_65), @OAI.NumberTheory.Beal.NeutralSubstitution.HasWindows K ec_h0 ec_h1 (ec76338_5845_1_194 K ec_h0 ec_h1 P) ec76338_5845_1_65 ι X ec_h2 ec_h3 A c L D t f T) → @LE.le.{0} Real Real.instLE (ec76338_5845_1_195 K ec_h0 ec_h1 X ec_h2 ec_h3 A P (ec76338_5845_1_184 K ec_h0 X A T (ec76338_5845_1_191 K ec_h0 t X A c f hf))) (ec76338_5845_1_74 (ec76338_5845_1_195 K ec_h0 ec_h1 X ec_h2 ec_h3 A P T) (ec76338_5845_1_84 ε (Real.log (ec76338_5845_1_34 (ec76338_5845_1_61 (ec76338_5845_1_193 K ec_h0 ec_h1 v))))))) (ec76338_5845_1_34 N) fun {v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0} (hu : @Eq.{1} Real (@DFunLike.coe.{1, 1, 1} (@AbsoluteValue.{0, 0} K Real (ec76338_5845_1_169 K ec_h0) Real.semiring Real.partialOrder) K (fun (x : K) ↦ Real) (@AbsoluteValue.funLike.{0, 0} K Real (ec76338_5845_1_169 K ec_h0) Real.semiring Real.partialOrder) (@OAI.NumberTheory.Transcendence.Arith.FinPlace.abv.{0} K ec_h0 ec_h1 v) (@Int.cast.{0} K (@AddGroupWithOne.toIntCast.{0} K (@Ring.toAddGroupWithOne.{0} K (@DivisionRing.toRing.{0} K (ec76338_5845_1_13 K ec_h0)))) (@NumberField.discr.{0} K ec_h0 ec_h1))) (ec76338_5845_1_26 (@One.toOfNat1.{0} Real Real.instOne))) (hv : @LE.le.{0} Real Real.instLE (ec76338_5845_1_34 N) (Real.log (ec76338_5845_1_34 (ec76338_5845_1_61 (ec76338_5845_1_177 K ec_h0 ec_h1 v))))) {ι : Type} (x : Fintype.{0} ι) {D : ι → OAI.NumberTheory.Beal.Band} (hc : @OAI.NumberTheory.Beal.NeutralSubstitution.Covers (ec76338_5845_1_177 K ec_h0 ec_h1 v) ι D) (T : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (hw : ∀ (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_181 K ec_h0 ec_h1 P) ec76338_5845_1_65), @OAI.NumberTheory.Beal.NeutralSubstitution.HasWindows K ec_h0 ec_h1 (ec76338_5845_1_181 K ec_h0 ec_h1 P) ec76338_5845_1_65 ι X ec_h2 ec_h3 A c L D t f T) ↦ @le_of_not_gt.{0} Real Real.linearOrder (ec76338_5845_1_270 K ec_h0 ec_h1 t X ec_h2 ec_h3 A c f P hf T) (ec76338_5845_1_264 K ec_h0 ec_h1 X ec_h2 ec_h3 A P ε v T) (ec76338_5845_1_443_q852 K ec_h0 ec_h1 t X ec_h2 ec_h3 A c f ec_h4 ec_h5 ec_h6 P hf ht ε N hN v hu hv ι x D hc T hw)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
private theorem ec76338_5845_1_446 :
    ∀ (K : Type) (ec_h0 : Field.{0} K) {n : Nat}, @NumberField.{0} K ec_h0 → @NeZero.{0} Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass) n → Finite.{1} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 n) :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ @ec76338_5845_1_28 K ec_h0

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
private theorem ec76338_5845_1_456 :
    ∀ (K : Type) (ec_h0 : Field.{0} K), @NumberField.{0} K ec_h0 → ∀ (x : Nat), @NeZero.{0} Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass) x → Finite.{1} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 x) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (x : Nat) ↦ @ec76338_5845_1_28 K ec_h0 x ec_h1

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
private theorem ec76338_5845_1_457 :
    ∀ (K : Type) (ec_h0 : Field.{0} K) (X : Type), Finite.{1} X → ∀ (x : Nat), Finite.{1} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 x) → Finite.{1} (Prod.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 x)) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (X : Type) (ec_h2 : Finite.{1} X) (x : Nat) ↦ @Finite.instProd.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 x) ec_h2

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
private theorem ec76338_5845_1_460 :
    ∀ (K : Type) (ec_h0 : Field.{0} K) (X : Type), Nonempty.{1} X → ∀ (x : Nat), Nonempty.{1} (Prod.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 x)) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (X : Type) (ec_h3 : Nonempty.{1} X) (x : Nat) ↦ @instNonemptyProd.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 x) ec_h3 (@AddTorsor.nonempty.{0, 0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 x) (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 x) (ec76338_5845_1_459 K ec_h0 x) (@AddGroup.instAddTorsor.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 x) (ec76338_5845_1_459 K ec_h0 x)))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
/-- Adding a tap is cheap under window coverage. -/
lemma increment [Profiles] [IsGalois ℚ K] [JetAPI K]
    (P : System K) (hf : A.Typed c.I f) (ht : 0 ≤ t) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ {v : FinPlace K}, v.abv (discr K) = 1 → R ≤ log v.resPrime.val →
      ∀ {ι : Type} [Fintype ι] {D : ι → Band}, Covers v.resPrime D →
      ∀ T : Test K A, (∀ L : ScaledModel P.v₀ 0, HasWindows c L D t f T) →
        P.C.cost (T + Test.tap ⟨c, f, hf, 0⟩ t) ≤ P.C.cost T + ε / log v.resPrime.val := by
  exact (by rename_i ec_h0 ec_h1 ec_h2 ec_h3 ec_h4 ec_h5 ec_h6; exact (@Exists.casesOn Nat (fun (a : Nat) ↦ ∀ (b : Nat), @LE.le Nat (@Preorder.toLE Nat Nat.instPreorder) a b → ∀ [inst : @NeZero Nat ec76338_5845_1_5 b] {ι : Type} {u : Ultrafilter ι} (L : @OAI.NumberTheory.Beal.ProbeCalculus.Series ι u), @OAI.NumberTheory.Beal.ProbeCalculus.Read.UB ι u L (fun (x : ι) ↦ Prod X (@OAI.NumberTheory.Beal.ModO K ec_h0 b)) (fun (x : ι) ↦ @OAI.NumberTheory.Beal.Cone.Env.prod X (@OAI.NumberTheory.Beal.ModO K ec_h0 b) A (ec76338_5845_1_25 c (@OAI.NumberTheory.Beal.ModO K ec_h0 b))) (fun (i : ι) ↦ @Finite.instProd X (@OAI.NumberTheory.Beal.ModO K ec_h0 b) ec_h2 (@ec76338_5845_1_446 K ec_h0 b ec_h1 inst)) (fun (i : ι) ↦ @instNonemptyProd X (@OAI.NumberTheory.Beal.ModO K ec_h0 b) ec_h3 (@AddTorsor.nonempty (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@AddGroupWithOne.toAddGroup (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@Ring.toAddGroupWithOne (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@CommRing.toRing (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (ec76338_5845_1_445 K ec_h0 b)))) (@AddGroup.instAddTorsor (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@AddGroupWithOne.toAddGroup (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@Ring.toAddGroupWithOne (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@CommRing.toRing (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (ec76338_5845_1_445 K ec_h0 b))))))) (@OAI.NumberTheory.Beal.ProbeCalculus.Read.tapMod ι u L K ec_h0 ec_h1 (Prod X (@OAI.NumberTheory.Beal.ModO K ec_h0 b))
    (@Finite.instProd X (@OAI.NumberTheory.Beal.ModO K ec_h0 b) ec_h2 (@ec76338_5845_1_446 K ec_h0 b ec_h1 inst)) (@instNonemptyProd X (@OAI.NumberTheory.Beal.ModO K ec_h0 b) ec_h3 (@AddTorsor.nonempty (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@AddGroupWithOne.toAddGroup (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@Ring.toAddGroupWithOne (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@CommRing.toRing (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (ec76338_5845_1_445 K ec_h0 b)))) (@AddGroup.instAddTorsor (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@AddGroupWithOne.toAddGroup (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@Ring.toAddGroupWithOne (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@CommRing.toRing (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (ec76338_5845_1_445 K ec_h0 b))))))) (@OAI.NumberTheory.Beal.Cone.Env.prod X (@OAI.NumberTheory.Beal.ModO K ec_h0 b) A (ec76338_5845_1_25 c (@OAI.NumberTheory.Beal.ModO K ec_h0 b))) c t ec76338_5845_1_62 fun (x : Prod X (@OAI.NumberTheory.Beal.ModO K ec_h0 b)) ↦ ec76338_5845_1_131 K ec_h0 (f (@Prod.fst X (@OAI.NumberTheory.Beal.ModO K ec_h0 b) x)) (@ec76338_5845_1_22 K ec_h0 b (@Module.Free.ChooseBasisIndex Int (@NumberField.RingOfIntegers K ec_h0) Int.instSemiring (ec76338_5845_1_109 K ec_h0) (ec76338_5845_1_102 K ec_h0) (ec76338_5845_1_46 K ec_h0 ec_h1)) (ec76338_5845_1_154 K ec_h0 ec_h1) (ec76338_5845_1_45 K ec_h0 ec_h1) (@Prod.snd X (@OAI.NumberTheory.Beal.ModO K ec_h0 b) x))) (@Bot.bot (@OAI.NumberTheory.Beal.ProbeCalculus.Read ι u L
    (fun (x : ι) ↦ Prod X (@OAI.NumberTheory.Beal.ModO K ec_h0 b)) (fun (x : ι) ↦ @OAI.NumberTheory.Beal.Cone.Env.prod X (@OAI.NumberTheory.Beal.ModO K ec_h0 b) A (ec76338_5845_1_25 c (@OAI.NumberTheory.Beal.ModO K ec_h0 b))) (fun (i : ι) ↦ @Finite.instProd X (@OAI.NumberTheory.Beal.ModO K ec_h0 b) ec_h2 (@ec76338_5845_1_446 K ec_h0 b ec_h1 inst)) fun (i : ι) ↦ @instNonemptyProd X (@OAI.NumberTheory.Beal.ModO K ec_h0 b) ec_h3 (@AddTorsor.nonempty (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@AddGroupWithOne.toAddGroup (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@Ring.toAddGroupWithOne (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@CommRing.toRing (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (ec76338_5845_1_445 K ec_h0 b)))) (@AddGroup.instAddTorsor (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@AddGroupWithOne.toAddGroup (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@Ring.toAddGroupWithOne (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@CommRing.toRing (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (ec76338_5845_1_445 K ec_h0 b))))))) (@OrderBot.toBot (@OAI.NumberTheory.Beal.ProbeCalculus.Read ι u L (fun (x : ι) ↦ Prod X (@OAI.NumberTheory.Beal.ModO K ec_h0 b)) (fun (x : ι) ↦ @OAI.NumberTheory.Beal.Cone.Env.prod X (@OAI.NumberTheory.Beal.ModO K ec_h0 b) A (ec76338_5845_1_25 c (@OAI.NumberTheory.Beal.ModO K ec_h0 b))) (fun (i : ι) ↦ @Finite.instProd X (@OAI.NumberTheory.Beal.ModO K ec_h0 b) ec_h2 (@ec76338_5845_1_446 K ec_h0 b ec_h1 inst)) fun (i : ι) ↦ @instNonemptyProd X (@OAI.NumberTheory.Beal.ModO K ec_h0 b) ec_h3
    (@AddTorsor.nonempty (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@AddGroupWithOne.toAddGroup (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@Ring.toAddGroupWithOne (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@CommRing.toRing (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (ec76338_5845_1_445 K ec_h0 b)))) (@AddGroup.instAddTorsor (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@AddGroupWithOne.toAddGroup (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@Ring.toAddGroupWithOne (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@CommRing.toRing (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (ec76338_5845_1_445 K ec_h0 b))))))) (@Preorder.toLE (@OAI.NumberTheory.Beal.ProbeCalculus.Read ι u L (fun (x : ι) ↦ Prod X (@OAI.NumberTheory.Beal.ModO K ec_h0 b)) (fun (x : ι) ↦ @OAI.NumberTheory.Beal.Cone.Env.prod X (@OAI.NumberTheory.Beal.ModO K ec_h0 b) A (ec76338_5845_1_25 c (@OAI.NumberTheory.Beal.ModO K ec_h0 b))) (fun (i : ι) ↦ @Finite.instProd X (@OAI.NumberTheory.Beal.ModO K ec_h0 b) ec_h2 (@ec76338_5845_1_446 K ec_h0 b ec_h1 inst)) fun (i : ι) ↦ @instNonemptyProd X (@OAI.NumberTheory.Beal.ModO K ec_h0 b) ec_h3 (@AddTorsor.nonempty (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@AddGroupWithOne.toAddGroup (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@Ring.toAddGroupWithOne (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@CommRing.toRing (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (ec76338_5845_1_445 K ec_h0 b)))) (@AddGroup.instAddTorsor (@OAI.NumberTheory.Beal.ModO K ec_h0 b)
    (@AddGroupWithOne.toAddGroup (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@Ring.toAddGroupWithOne (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@CommRing.toRing (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (ec76338_5845_1_445 K ec_h0 b))))))) (@PartialOrder.toPreorder (@OAI.NumberTheory.Beal.ProbeCalculus.Read ι u L (fun (x : ι) ↦ Prod X (@OAI.NumberTheory.Beal.ModO K ec_h0 b)) (fun (x : ι) ↦ @OAI.NumberTheory.Beal.Cone.Env.prod X (@OAI.NumberTheory.Beal.ModO K ec_h0 b) A (ec76338_5845_1_25 c (@OAI.NumberTheory.Beal.ModO K ec_h0 b))) (fun (i : ι) ↦ @Finite.instProd X (@OAI.NumberTheory.Beal.ModO K ec_h0 b) ec_h2 (@ec76338_5845_1_446 K ec_h0 b ec_h1 inst)) fun (i : ι) ↦ @instNonemptyProd X (@OAI.NumberTheory.Beal.ModO K ec_h0 b) ec_h3 (@AddTorsor.nonempty (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@AddGroupWithOne.toAddGroup (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@Ring.toAddGroupWithOne (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@CommRing.toRing (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (ec76338_5845_1_445 K ec_h0 b)))) (@AddGroup.instAddTorsor (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@AddGroupWithOne.toAddGroup (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@Ring.toAddGroupWithOne (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@CommRing.toRing (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (ec76338_5845_1_445 K ec_h0 b))))))) (@SemilatticeSup.toPartialOrder (@OAI.NumberTheory.Beal.ProbeCalculus.Read ι u L (fun (x : ι) ↦ Prod X (@OAI.NumberTheory.Beal.ModO K ec_h0 b)) (fun (x : ι) ↦ @OAI.NumberTheory.Beal.Cone.Env.prod X
    (@OAI.NumberTheory.Beal.ModO K ec_h0 b) A (ec76338_5845_1_25 c (@OAI.NumberTheory.Beal.ModO K ec_h0 b))) (fun (i : ι) ↦ @Finite.instProd X (@OAI.NumberTheory.Beal.ModO K ec_h0 b) ec_h2 (@ec76338_5845_1_446 K ec_h0 b ec_h1 inst)) fun (i : ι) ↦ @instNonemptyProd X (@OAI.NumberTheory.Beal.ModO K ec_h0 b) ec_h3 (@AddTorsor.nonempty (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@AddGroupWithOne.toAddGroup (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@Ring.toAddGroupWithOne (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@CommRing.toRing (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (ec76338_5845_1_445 K ec_h0 b)))) (@AddGroup.instAddTorsor (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@AddGroupWithOne.toAddGroup (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@Ring.toAddGroupWithOne (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@CommRing.toRing (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (ec76338_5845_1_445 K ec_h0 b))))))) (@OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup ι u L (fun (x : ι) ↦ Prod X (@OAI.NumberTheory.Beal.ModO K ec_h0 b)) (fun (x : ι) ↦ @OAI.NumberTheory.Beal.Cone.Env.prod X (@OAI.NumberTheory.Beal.ModO K ec_h0 b) A (ec76338_5845_1_25 c (@OAI.NumberTheory.Beal.ModO K ec_h0 b))) (fun (i : ι) ↦ @Finite.instProd X (@OAI.NumberTheory.Beal.ModO K ec_h0 b) ec_h2 (@ec76338_5845_1_446 K ec_h0 b ec_h1 inst)) fun (i : ι) ↦ @instNonemptyProd X (@OAI.NumberTheory.Beal.ModO K ec_h0 b) ec_h3 (@AddTorsor.nonempty (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@OAI.NumberTheory.Beal.ModO K ec_h0 b)
    (@AddGroupWithOne.toAddGroup (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@Ring.toAddGroupWithOne (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@CommRing.toRing (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (ec76338_5845_1_445 K ec_h0 b)))) (@AddGroup.instAddTorsor (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@AddGroupWithOne.toAddGroup (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@Ring.toAddGroupWithOne (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@CommRing.toRing (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (ec76338_5845_1_445 K ec_h0 b)))))))))) (@OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot ι u L (fun (x : ι) ↦ Prod X (@OAI.NumberTheory.Beal.ModO K ec_h0 b)) (fun (x : ι) ↦ @OAI.NumberTheory.Beal.Cone.Env.prod X (@OAI.NumberTheory.Beal.ModO K ec_h0 b) A (ec76338_5845_1_25 c (@OAI.NumberTheory.Beal.ModO K ec_h0 b))) (fun (i : ι) ↦ @Finite.instProd X (@OAI.NumberTheory.Beal.ModO K ec_h0 b) ec_h2 (@ec76338_5845_1_446 K ec_h0 b ec_h1 inst)) fun (i : ι) ↦ @instNonemptyProd X (@OAI.NumberTheory.Beal.ModO K ec_h0 b) ec_h3 (@AddTorsor.nonempty (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@AddGroupWithOne.toAddGroup (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@Ring.toAddGroupWithOne (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@CommRing.toRing (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (ec76338_5845_1_445 K ec_h0 b)))) (@AddGroup.instAddTorsor (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@AddGroupWithOne.toAddGroup (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@Ring.toAddGroupWithOne (@OAI.NumberTheory.Beal.ModO K ec_h0 b)
    (@CommRing.toRing (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (ec76338_5845_1_445 K ec_h0 b))))))))) (@DFunLike.coe (@LinearMap Real Real Real.semiring Real.semiring ec76338_5845_1_59 Real (@OAI.NumberTheory.Beal.Asymptotic ι u) Real.instAddCommMonoid (@AddCommGroup.toAddCommMonoid (@OAI.NumberTheory.Beal.Asymptotic ι u) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup ι u)) ec76338_5845_1_8 (@OAI.NumberTheory.Beal.Asymptotic.instModuleReal ι u)) Real (fun (x : Real) ↦ @OAI.NumberTheory.Beal.Asymptotic ι u) (@ec76338_5845_1_44 (@OAI.NumberTheory.Beal.Asymptotic ι u) Real.semiring Real.semiring Real.instAddCommMonoid (@AddCommGroup.toAddCommMonoid (@OAI.NumberTheory.Beal.Asymptotic ι u) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup ι u)) ec76338_5845_1_8 (@OAI.NumberTheory.Beal.Asymptotic.instModuleReal ι u) ec76338_5845_1_59) (@OAI.NumberTheory.Beal.Asymptotic.const ι u) (ec76338_5845_1_74 (ec76338_5845_1_147 K ec_h0 ec_h1 t c (Real.log (ec76338_5845_1_34 b))) (ec76338_5845_1_84 ε (Real.log (ec76338_5845_1_34 b)))))) (fun (x : @Exists Nat fun (a : Nat) ↦ ∀ (b : Nat), @LE.le Nat (@Preorder.toLE Nat Nat.instPreorder) a b → ∀ [inst : @NeZero Nat ec76338_5845_1_5 b] {ι : Type} {u : Ultrafilter ι} (L : @OAI.NumberTheory.Beal.ProbeCalculus.Series ι u), @OAI.NumberTheory.Beal.ProbeCalculus.Read.UB ι u L (fun (x : ι) ↦ Prod X (@OAI.NumberTheory.Beal.ModO K ec_h0 b)) (fun (x : ι) ↦ @OAI.NumberTheory.Beal.Cone.Env.prod X (@OAI.NumberTheory.Beal.ModO K ec_h0 b) A (ec76338_5845_1_25 c
    (@OAI.NumberTheory.Beal.ModO K ec_h0 b))) (fun (i : ι) ↦ @Finite.instProd X (@OAI.NumberTheory.Beal.ModO K ec_h0 b) ec_h2 (@ec76338_5845_1_28 K ec_h0 b ec_h1 inst)) (fun (i : ι) ↦ @instNonemptyProd X (@OAI.NumberTheory.Beal.ModO K ec_h0 b) ec_h3 (@AddTorsor.nonempty (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@AddGroupWithOne.toAddGroup (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@Ring.toAddGroupWithOne (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@CommRing.toRing (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (ec76338_5845_1_4 K ec_h0 b)))) (@AddGroup.instAddTorsor (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@AddGroupWithOne.toAddGroup (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@Ring.toAddGroupWithOne (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@CommRing.toRing (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (ec76338_5845_1_4 K ec_h0 b))))))) (@OAI.NumberTheory.Beal.ProbeCalculus.Read.tapMod ι u L K ec_h0 ec_h1 (Prod X (@OAI.NumberTheory.Beal.ModO K ec_h0 b)) (@Finite.instProd X (@OAI.NumberTheory.Beal.ModO K ec_h0 b) ec_h2 (@ec76338_5845_1_28 K ec_h0 b ec_h1 inst)) (@instNonemptyProd X (@OAI.NumberTheory.Beal.ModO K ec_h0 b) ec_h3 (@AddTorsor.nonempty (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@AddGroupWithOne.toAddGroup (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@Ring.toAddGroupWithOne (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@CommRing.toRing (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (ec76338_5845_1_4 K ec_h0 b)))) (@AddGroup.instAddTorsor
    (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@AddGroupWithOne.toAddGroup (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@Ring.toAddGroupWithOne (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@CommRing.toRing (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (ec76338_5845_1_4 K ec_h0 b))))))) (@OAI.NumberTheory.Beal.Cone.Env.prod X (@OAI.NumberTheory.Beal.ModO K ec_h0 b) A (ec76338_5845_1_25 c (@OAI.NumberTheory.Beal.ModO K ec_h0 b))) c t ec76338_5845_1_62 fun (x : Prod X (@OAI.NumberTheory.Beal.ModO K ec_h0 b)) ↦ ec76338_5845_1_131 K ec_h0 (f (@Prod.fst X (@OAI.NumberTheory.Beal.ModO K ec_h0 b) x)) (@ec76338_5845_1_22 K ec_h0 b (@Module.Free.ChooseBasisIndex Int (@NumberField.RingOfIntegers K ec_h0) Int.instSemiring (ec76338_5845_1_109 K ec_h0) (ec76338_5845_1_102 K ec_h0) (ec76338_5845_1_46 K ec_h0 ec_h1)) (ec76338_5845_1_154 K ec_h0 ec_h1) (ec76338_5845_1_45 K ec_h0 ec_h1) (@Prod.snd X (@OAI.NumberTheory.Beal.ModO K ec_h0 b) x))) (@Bot.bot (@OAI.NumberTheory.Beal.ProbeCalculus.Read ι u L (fun (x : ι) ↦ Prod X (@OAI.NumberTheory.Beal.ModO K ec_h0 b)) (fun (x : ι) ↦ @OAI.NumberTheory.Beal.Cone.Env.prod X (@OAI.NumberTheory.Beal.ModO K ec_h0 b) A (ec76338_5845_1_25 c (@OAI.NumberTheory.Beal.ModO K ec_h0 b))) (fun (i : ι) ↦ @Finite.instProd X (@OAI.NumberTheory.Beal.ModO K ec_h0 b) ec_h2 (@ec76338_5845_1_28 K ec_h0 b ec_h1 inst)) fun (i : ι) ↦ @instNonemptyProd X (@OAI.NumberTheory.Beal.ModO K ec_h0 b) ec_h3 (@AddTorsor.nonempty (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@OAI.NumberTheory.Beal.ModO K ec_h0 b)
    (@AddGroupWithOne.toAddGroup (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@Ring.toAddGroupWithOne (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@CommRing.toRing (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (ec76338_5845_1_4 K ec_h0 b)))) (@AddGroup.instAddTorsor (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@AddGroupWithOne.toAddGroup (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@Ring.toAddGroupWithOne (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@CommRing.toRing (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (ec76338_5845_1_4 K ec_h0 b))))))) (@OrderBot.toBot (@OAI.NumberTheory.Beal.ProbeCalculus.Read ι u L (fun (x : ι) ↦ Prod X (@OAI.NumberTheory.Beal.ModO K ec_h0 b)) (fun (x : ι) ↦ @OAI.NumberTheory.Beal.Cone.Env.prod X (@OAI.NumberTheory.Beal.ModO K ec_h0 b) A (ec76338_5845_1_25 c (@OAI.NumberTheory.Beal.ModO K ec_h0 b))) (fun (i : ι) ↦ @Finite.instProd X (@OAI.NumberTheory.Beal.ModO K ec_h0 b) ec_h2 (@ec76338_5845_1_28 K ec_h0 b ec_h1 inst)) fun (i : ι) ↦ @instNonemptyProd X (@OAI.NumberTheory.Beal.ModO K ec_h0 b) ec_h3 (@AddTorsor.nonempty (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@AddGroupWithOne.toAddGroup (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@Ring.toAddGroupWithOne (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@CommRing.toRing (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (ec76338_5845_1_4 K ec_h0 b)))) (@AddGroup.instAddTorsor (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@AddGroupWithOne.toAddGroup (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@Ring.toAddGroupWithOne (@OAI.NumberTheory.Beal.ModO K ec_h0 b)
    (@CommRing.toRing (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (ec76338_5845_1_4 K ec_h0 b))))))) (@Preorder.toLE (@OAI.NumberTheory.Beal.ProbeCalculus.Read ι u L (fun (x : ι) ↦ Prod X (@OAI.NumberTheory.Beal.ModO K ec_h0 b)) (fun (x : ι) ↦ @OAI.NumberTheory.Beal.Cone.Env.prod X (@OAI.NumberTheory.Beal.ModO K ec_h0 b) A (ec76338_5845_1_25 c (@OAI.NumberTheory.Beal.ModO K ec_h0 b))) (fun (i : ι) ↦ @Finite.instProd X (@OAI.NumberTheory.Beal.ModO K ec_h0 b) ec_h2 (@ec76338_5845_1_28 K ec_h0 b ec_h1 inst)) fun (i : ι) ↦ @instNonemptyProd X (@OAI.NumberTheory.Beal.ModO K ec_h0 b) ec_h3 (@AddTorsor.nonempty (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@AddGroupWithOne.toAddGroup (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@Ring.toAddGroupWithOne (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@CommRing.toRing (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (ec76338_5845_1_4 K ec_h0 b)))) (@AddGroup.instAddTorsor (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@AddGroupWithOne.toAddGroup (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@Ring.toAddGroupWithOne (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@CommRing.toRing (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (ec76338_5845_1_4 K ec_h0 b))))))) (@PartialOrder.toPreorder (@OAI.NumberTheory.Beal.ProbeCalculus.Read ι u L (fun (x : ι) ↦ Prod X (@OAI.NumberTheory.Beal.ModO K ec_h0 b)) (fun (x : ι) ↦ @OAI.NumberTheory.Beal.Cone.Env.prod X (@OAI.NumberTheory.Beal.ModO K ec_h0 b) A (ec76338_5845_1_25 c (@OAI.NumberTheory.Beal.ModO K ec_h0 b))) (fun
    (i : ι) ↦ @Finite.instProd X (@OAI.NumberTheory.Beal.ModO K ec_h0 b) ec_h2 (@ec76338_5845_1_28 K ec_h0 b ec_h1 inst)) fun (i : ι) ↦ @instNonemptyProd X (@OAI.NumberTheory.Beal.ModO K ec_h0 b) ec_h3 (@AddTorsor.nonempty (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@AddGroupWithOne.toAddGroup (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@Ring.toAddGroupWithOne (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@CommRing.toRing (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (ec76338_5845_1_4 K ec_h0 b)))) (@AddGroup.instAddTorsor (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@AddGroupWithOne.toAddGroup (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@Ring.toAddGroupWithOne (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@CommRing.toRing (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (ec76338_5845_1_4 K ec_h0 b))))))) (@SemilatticeSup.toPartialOrder (@OAI.NumberTheory.Beal.ProbeCalculus.Read ι u L (fun (x : ι) ↦ Prod X (@OAI.NumberTheory.Beal.ModO K ec_h0 b)) (fun (x : ι) ↦ @OAI.NumberTheory.Beal.Cone.Env.prod X (@OAI.NumberTheory.Beal.ModO K ec_h0 b) A (ec76338_5845_1_25 c (@OAI.NumberTheory.Beal.ModO K ec_h0 b))) (fun (i : ι) ↦ @Finite.instProd X (@OAI.NumberTheory.Beal.ModO K ec_h0 b) ec_h2 (@ec76338_5845_1_28 K ec_h0 b ec_h1 inst)) fun (i : ι) ↦ @instNonemptyProd X (@OAI.NumberTheory.Beal.ModO K ec_h0 b) ec_h3 (@AddTorsor.nonempty (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@AddGroupWithOne.toAddGroup (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@Ring.toAddGroupWithOne
    (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@CommRing.toRing (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (ec76338_5845_1_4 K ec_h0 b)))) (@AddGroup.instAddTorsor (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@AddGroupWithOne.toAddGroup (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@Ring.toAddGroupWithOne (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@CommRing.toRing (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (ec76338_5845_1_4 K ec_h0 b))))))) (@OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup ι u L (fun (x : ι) ↦ Prod X (@OAI.NumberTheory.Beal.ModO K ec_h0 b)) (fun (x : ι) ↦ @OAI.NumberTheory.Beal.Cone.Env.prod X (@OAI.NumberTheory.Beal.ModO K ec_h0 b) A (ec76338_5845_1_25 c (@OAI.NumberTheory.Beal.ModO K ec_h0 b))) (fun (i : ι) ↦ @Finite.instProd X (@OAI.NumberTheory.Beal.ModO K ec_h0 b) ec_h2 (@ec76338_5845_1_28 K ec_h0 b ec_h1 inst)) fun (i : ι) ↦ @instNonemptyProd X (@OAI.NumberTheory.Beal.ModO K ec_h0 b) ec_h3 (@AddTorsor.nonempty (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@AddGroupWithOne.toAddGroup (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@Ring.toAddGroupWithOne (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@CommRing.toRing (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (ec76338_5845_1_4 K ec_h0 b)))) (@AddGroup.instAddTorsor (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@AddGroupWithOne.toAddGroup (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@Ring.toAddGroupWithOne (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@CommRing.toRing (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (ec76338_5845_1_4 K ec_h0 b))))))))))
    (@OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot ι u L (fun (x : ι) ↦ Prod X (@OAI.NumberTheory.Beal.ModO K ec_h0 b)) (fun (x : ι) ↦ @OAI.NumberTheory.Beal.Cone.Env.prod X (@OAI.NumberTheory.Beal.ModO K ec_h0 b) A (ec76338_5845_1_25 c (@OAI.NumberTheory.Beal.ModO K ec_h0 b))) (fun (i : ι) ↦ @Finite.instProd X (@OAI.NumberTheory.Beal.ModO K ec_h0 b) ec_h2 (@ec76338_5845_1_28 K ec_h0 b ec_h1 inst)) fun (i : ι) ↦ @instNonemptyProd X (@OAI.NumberTheory.Beal.ModO K ec_h0 b) ec_h3 (@AddTorsor.nonempty (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@AddGroupWithOne.toAddGroup (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@Ring.toAddGroupWithOne (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@CommRing.toRing (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (ec76338_5845_1_4 K ec_h0 b)))) (@AddGroup.instAddTorsor (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@AddGroupWithOne.toAddGroup (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@Ring.toAddGroupWithOne (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@CommRing.toRing (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (ec76338_5845_1_4 K ec_h0 b))))))))) (@DFunLike.coe (@LinearMap Real Real Real.semiring Real.semiring ec76338_5845_1_59 Real (@OAI.NumberTheory.Beal.Asymptotic ι u) Real.instAddCommMonoid (@AddCommGroup.toAddCommMonoid (@OAI.NumberTheory.Beal.Asymptotic ι u) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup ι u)) ec76338_5845_1_8 (@OAI.NumberTheory.Beal.Asymptotic.instModuleReal ι u)) Real (fun (x : Real) ↦ @OAI.NumberTheory.Beal.Asymptotic ι u)
    (@ec76338_5845_1_44 (@OAI.NumberTheory.Beal.Asymptotic ι u) Real.semiring Real.semiring Real.instAddCommMonoid (@AddCommGroup.toAddCommMonoid (@OAI.NumberTheory.Beal.Asymptotic ι u) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup ι u)) ec76338_5845_1_8 (@OAI.NumberTheory.Beal.Asymptotic.instModuleReal ι u) ec76338_5845_1_59) (@OAI.NumberTheory.Beal.Asymptotic.const ι u) (ec76338_5845_1_74 (ec76338_5845_1_147 K ec_h0 ec_h1 t c (Real.log (ec76338_5845_1_34 b))) (ec76338_5845_1_84 ε (Real.log (ec76338_5845_1_34 b)))))) ↦ @Exists Real fun (R : Real) ↦ ∀ {v : @OAI.NumberTheory.Transcendence.Arith.FinPlace K ec_h0}, @Eq Real (@DFunLike.coe (@AbsoluteValue K Real (ec76338_5845_1_451 K ec_h0) Real.semiring Real.partialOrder) K (fun (x : K) ↦ Real) (@AbsoluteValue.funLike K Real (ec76338_5845_1_451 K ec_h0) Real.semiring Real.partialOrder) (@OAI.NumberTheory.Transcendence.Arith.FinPlace.abv K ec_h0 ec_h1 v) (@Int.cast K (@AddGroupWithOne.toIntCast K (@Ring.toAddGroupWithOne K (@DivisionRing.toRing K (ec76338_5845_1_13 K ec_h0)))) (@NumberField.discr K ec_h0 ec_h1))) (ec76338_5845_1_26 (@One.toOfNat1 Real Real.instOne)) → @LE.le Real Real.instLE R (Real.log (ec76338_5845_1_34 (ec76338_5845_1_61 (ec76338_5845_1_452 K ec_h0 ec_h1 v)))) → ∀ {ι : Type} [Fintype ι] {D : ι → OAI.NumberTheory.Beal.Band}, @OAI.NumberTheory.Beal.NeutralSubstitution.Covers (ec76338_5845_1_452 K ec_h0 ec_h1 v) ι D → ∀ (T : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A), (∀ (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1
    (ec76338_5845_1_453 K ec_h0 ec_h1 P) ec76338_5845_1_65), @OAI.NumberTheory.Beal.NeutralSubstitution.HasWindows K ec_h0 ec_h1 (ec76338_5845_1_453 K ec_h0 ec_h1 P) ec76338_5845_1_65 ι X ec_h2 ec_h3 A c L D t f T) → @LE.le Real Real.instLE (ec76338_5845_1_454 K ec_h0 ec_h1 X ec_h2 ec_h3 A P (ec76338_5845_1_130 K ec_h0 X A T (ec76338_5845_1_117 K ec_h0 t X A c f hf))) (ec76338_5845_1_74 (ec76338_5845_1_454 K ec_h0 ec_h1 X ec_h2 ec_h3 A P T) (ec76338_5845_1_84 ε (Real.log (ec76338_5845_1_34 (ec76338_5845_1_61 (ec76338_5845_1_452 K ec_h0 ec_h1 v))))))) (@Iff.mp (@Filter.Eventually Nat (fun (x : Nat) ↦ ∀ [inst : @NeZero Nat ec76338_5845_1_5 x] {ι : Type} {u : Ultrafilter ι} (L : @OAI.NumberTheory.Beal.ProbeCalculus.Series ι u), @OAI.NumberTheory.Beal.ProbeCalculus.Read.UB ι u L (fun (x_1 : ι) ↦ Prod X (@OAI.NumberTheory.Beal.ModO K ec_h0 x)) (fun (x_1 : ι) ↦ ec76338_5845_1_458 K ec_h0 X A c x) (fun (i : ι) ↦ ec76338_5845_1_457 K ec_h0 X ec_h2 x (ec76338_5845_1_456 K ec_h0 ec_h1 x inst)) (fun (i : ι) ↦ ec76338_5845_1_460 K ec_h0 X ec_h3 x) (@OAI.NumberTheory.Beal.ProbeCalculus.Read.tapMod ι u L K ec_h0 ec_h1 (Prod X (@OAI.NumberTheory.Beal.ModO K ec_h0 x)) (ec76338_5845_1_457 K ec_h0 X ec_h2 x (ec76338_5845_1_456 K ec_h0 ec_h1 x inst)) (ec76338_5845_1_460 K ec_h0 X ec_h3 x) (ec76338_5845_1_458 K ec_h0 X A c x) c t ec76338_5845_1_62 fun (x_1 : Prod X (@OAI.NumberTheory.Beal.ModO K ec_h0 x)) ↦ ec76338_5845_1_131 K ec_h0 (f (@Prod.fst X (@OAI.NumberTheory.Beal.ModO K ec_h0 x) x_1)) (@ec76338_5845_1_22 K ec_h0 x
    (@Module.Free.ChooseBasisIndex Int (@NumberField.RingOfIntegers K ec_h0) Int.instSemiring (ec76338_5845_1_109 K ec_h0) (ec76338_5845_1_102 K ec_h0) (ec76338_5845_1_46 K ec_h0 ec_h1)) (ec76338_5845_1_154 K ec_h0 ec_h1) (ec76338_5845_1_45 K ec_h0 ec_h1) (@Prod.snd X (@OAI.NumberTheory.Beal.ModO K ec_h0 x) x_1))) (@Bot.bot (@OAI.NumberTheory.Beal.ProbeCalculus.Read ι u L (fun (x_1 : ι) ↦ Prod X (@OAI.NumberTheory.Beal.ModO K ec_h0 x)) (fun (x_1 : ι) ↦ ec76338_5845_1_458 K ec_h0 X A c x) (fun (i : ι) ↦ ec76338_5845_1_457 K ec_h0 X ec_h2 x (ec76338_5845_1_456 K ec_h0 ec_h1 x inst)) fun (i : ι) ↦ ec76338_5845_1_460 K ec_h0 X ec_h3 x) (@OrderBot.toBot (@OAI.NumberTheory.Beal.ProbeCalculus.Read ι u L (fun (x_1 : ι) ↦ Prod X (@OAI.NumberTheory.Beal.ModO K ec_h0 x)) (fun (x_1 : ι) ↦ ec76338_5845_1_458 K ec_h0 X A c x) (fun (i : ι) ↦ ec76338_5845_1_457 K ec_h0 X ec_h2 x (ec76338_5845_1_456 K ec_h0 ec_h1 x inst)) fun (i : ι) ↦ ec76338_5845_1_460 K ec_h0 X ec_h3 x) (@Preorder.toLE (@OAI.NumberTheory.Beal.ProbeCalculus.Read ι u L (fun (x_1 : ι) ↦ Prod X (@OAI.NumberTheory.Beal.ModO K ec_h0 x)) (fun (x_1 : ι) ↦ ec76338_5845_1_458 K ec_h0 X A c x) (fun (i : ι) ↦ ec76338_5845_1_457 K ec_h0 X ec_h2 x (ec76338_5845_1_456 K ec_h0 ec_h1 x inst)) fun (i : ι) ↦ ec76338_5845_1_460 K ec_h0 X ec_h3 x) (@PartialOrder.toPreorder (@OAI.NumberTheory.Beal.ProbeCalculus.Read ι u L (fun (x_1 : ι) ↦ Prod X (@OAI.NumberTheory.Beal.ModO K ec_h0 x)) (fun (x_1 : ι) ↦ ec76338_5845_1_458 K ec_h0 X A c x) (fun (i : ι) ↦ ec76338_5845_1_457 K ec_h0 X ec_h2 x
    (ec76338_5845_1_456 K ec_h0 ec_h1 x inst)) fun (i : ι) ↦ ec76338_5845_1_460 K ec_h0 X ec_h3 x) (@SemilatticeSup.toPartialOrder (@OAI.NumberTheory.Beal.ProbeCalculus.Read ι u L (fun (x_1 : ι) ↦ Prod X (@OAI.NumberTheory.Beal.ModO K ec_h0 x)) (fun (x_1 : ι) ↦ ec76338_5845_1_458 K ec_h0 X A c x) (fun (i : ι) ↦ ec76338_5845_1_457 K ec_h0 X ec_h2 x (ec76338_5845_1_456 K ec_h0 ec_h1 x inst)) fun (i : ι) ↦ ec76338_5845_1_460 K ec_h0 X ec_h3 x) (@OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup ι u L (fun (x_1 : ι) ↦ Prod X (@OAI.NumberTheory.Beal.ModO K ec_h0 x)) (fun (x_1 : ι) ↦ ec76338_5845_1_458 K ec_h0 X A c x) (fun (i : ι) ↦ ec76338_5845_1_457 K ec_h0 X ec_h2 x (ec76338_5845_1_456 K ec_h0 ec_h1 x inst)) fun (i : ι) ↦ ec76338_5845_1_460 K ec_h0 X ec_h3 x)))) (@OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot ι u L (fun (x_1 : ι) ↦ Prod X (@OAI.NumberTheory.Beal.ModO K ec_h0 x)) (fun (x_1 : ι) ↦ ec76338_5845_1_458 K ec_h0 X A c x) (fun (i : ι) ↦ ec76338_5845_1_457 K ec_h0 X ec_h2 x (ec76338_5845_1_456 K ec_h0 ec_h1 x inst)) fun (i : ι) ↦ ec76338_5845_1_460 K ec_h0 X ec_h3 x))) (@DFunLike.coe (@LinearMap Real Real Real.semiring Real.semiring ec76338_5845_1_59 Real (@OAI.NumberTheory.Beal.Asymptotic ι u) Real.instAddCommMonoid (@AddCommGroup.toAddCommMonoid (@OAI.NumberTheory.Beal.Asymptotic ι u) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup ι u)) ec76338_5845_1_8 (@OAI.NumberTheory.Beal.Asymptotic.instModuleReal ι u)) Real (fun (x : Real) ↦ @OAI.NumberTheory.Beal.Asymptotic ι u)
    (@ec76338_5845_1_44 (@OAI.NumberTheory.Beal.Asymptotic ι u) Real.semiring Real.semiring Real.instAddCommMonoid (@AddCommGroup.toAddCommMonoid (@OAI.NumberTheory.Beal.Asymptotic ι u) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup ι u)) ec76338_5845_1_8 (@OAI.NumberTheory.Beal.Asymptotic.instModuleReal ι u) ec76338_5845_1_59) (@OAI.NumberTheory.Beal.Asymptotic.const ι u) (ec76338_5845_1_74 (ec76338_5845_1_147 K ec_h0 ec_h1 t c (ec76338_5845_1_455 x)) (ec76338_5845_1_84 ε (ec76338_5845_1_455 x))))) (@Filter.atTop Nat Nat.instPreorder)) (@Exists Nat fun (a : Nat) ↦ ∀ (b : Nat), @LE.le Nat (@Preorder.toLE Nat Nat.instPreorder) a b → ∀ [inst : @NeZero Nat ec76338_5845_1_5 b] {ι : Type} {u : Ultrafilter ι} (L : @OAI.NumberTheory.Beal.ProbeCalculus.Series ι u), @OAI.NumberTheory.Beal.ProbeCalculus.Read.UB ι u L (fun (x : ι) ↦ Prod X (@OAI.NumberTheory.Beal.ModO K ec_h0 b)) (fun (x : ι) ↦ @OAI.NumberTheory.Beal.Cone.Env.prod X (@OAI.NumberTheory.Beal.ModO K ec_h0 b) A (ec76338_5845_1_25 c (@OAI.NumberTheory.Beal.ModO K ec_h0 b))) (fun (i : ι) ↦ @Finite.instProd X (@OAI.NumberTheory.Beal.ModO K ec_h0 b) ec_h2 (@ec76338_5845_1_446 K ec_h0 b ec_h1 inst)) (fun (i : ι) ↦ @instNonemptyProd X (@OAI.NumberTheory.Beal.ModO K ec_h0 b) ec_h3 (@AddTorsor.nonempty (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@AddGroupWithOne.toAddGroup (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@Ring.toAddGroupWithOne (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@CommRing.toRing (@OAI.NumberTheory.Beal.ModO K ec_h0 b)
    (ec76338_5845_1_445 K ec_h0 b)))) (@AddGroup.instAddTorsor (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@AddGroupWithOne.toAddGroup (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@Ring.toAddGroupWithOne (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@CommRing.toRing (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (ec76338_5845_1_445 K ec_h0 b))))))) (@OAI.NumberTheory.Beal.ProbeCalculus.Read.tapMod ι u L K ec_h0 ec_h1 (Prod X (@OAI.NumberTheory.Beal.ModO K ec_h0 b)) (@Finite.instProd X (@OAI.NumberTheory.Beal.ModO K ec_h0 b) ec_h2 (@ec76338_5845_1_446 K ec_h0 b ec_h1 inst)) (@instNonemptyProd X (@OAI.NumberTheory.Beal.ModO K ec_h0 b) ec_h3 (@AddTorsor.nonempty (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@AddGroupWithOne.toAddGroup (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@Ring.toAddGroupWithOne (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@CommRing.toRing (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (ec76338_5845_1_445 K ec_h0 b)))) (@AddGroup.instAddTorsor (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@AddGroupWithOne.toAddGroup (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@Ring.toAddGroupWithOne (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@CommRing.toRing (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (ec76338_5845_1_445 K ec_h0 b))))))) (@OAI.NumberTheory.Beal.Cone.Env.prod X (@OAI.NumberTheory.Beal.ModO K ec_h0 b) A (ec76338_5845_1_25 c (@OAI.NumberTheory.Beal.ModO K ec_h0 b))) c t ec76338_5845_1_62 fun (x : Prod X (@OAI.NumberTheory.Beal.ModO K ec_h0 b)) ↦ ec76338_5845_1_131 K ec_h0 (f
    (@Prod.fst X (@OAI.NumberTheory.Beal.ModO K ec_h0 b) x)) (@ec76338_5845_1_22 K ec_h0 b (@Module.Free.ChooseBasisIndex Int (@NumberField.RingOfIntegers K ec_h0) Int.instSemiring (ec76338_5845_1_109 K ec_h0) (ec76338_5845_1_102 K ec_h0) (ec76338_5845_1_46 K ec_h0 ec_h1)) (ec76338_5845_1_154 K ec_h0 ec_h1) (ec76338_5845_1_45 K ec_h0 ec_h1) (@Prod.snd X (@OAI.NumberTheory.Beal.ModO K ec_h0 b) x))) (@Bot.bot (@OAI.NumberTheory.Beal.ProbeCalculus.Read ι u L (fun (x : ι) ↦ Prod X (@OAI.NumberTheory.Beal.ModO K ec_h0 b)) (fun (x : ι) ↦ @OAI.NumberTheory.Beal.Cone.Env.prod X (@OAI.NumberTheory.Beal.ModO K ec_h0 b) A (ec76338_5845_1_25 c (@OAI.NumberTheory.Beal.ModO K ec_h0 b))) (fun (i : ι) ↦ @Finite.instProd X (@OAI.NumberTheory.Beal.ModO K ec_h0 b) ec_h2 (@ec76338_5845_1_446 K ec_h0 b ec_h1 inst)) fun (i : ι) ↦ @instNonemptyProd X (@OAI.NumberTheory.Beal.ModO K ec_h0 b) ec_h3 (@AddTorsor.nonempty (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@AddGroupWithOne.toAddGroup (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@Ring.toAddGroupWithOne (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@CommRing.toRing (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (ec76338_5845_1_445 K ec_h0 b)))) (@AddGroup.instAddTorsor (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@AddGroupWithOne.toAddGroup (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@Ring.toAddGroupWithOne (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@CommRing.toRing (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (ec76338_5845_1_445 K ec_h0 b)))))))
    (@OrderBot.toBot (@OAI.NumberTheory.Beal.ProbeCalculus.Read ι u L (fun (x : ι) ↦ Prod X (@OAI.NumberTheory.Beal.ModO K ec_h0 b)) (fun (x : ι) ↦ @OAI.NumberTheory.Beal.Cone.Env.prod X (@OAI.NumberTheory.Beal.ModO K ec_h0 b) A (ec76338_5845_1_25 c (@OAI.NumberTheory.Beal.ModO K ec_h0 b))) (fun (i : ι) ↦ @Finite.instProd X (@OAI.NumberTheory.Beal.ModO K ec_h0 b) ec_h2 (@ec76338_5845_1_446 K ec_h0 b ec_h1 inst)) fun (i : ι) ↦ @instNonemptyProd X (@OAI.NumberTheory.Beal.ModO K ec_h0 b) ec_h3 (@AddTorsor.nonempty (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@AddGroupWithOne.toAddGroup (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@Ring.toAddGroupWithOne (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@CommRing.toRing (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (ec76338_5845_1_445 K ec_h0 b)))) (@AddGroup.instAddTorsor (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@AddGroupWithOne.toAddGroup (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@Ring.toAddGroupWithOne (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@CommRing.toRing (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (ec76338_5845_1_445 K ec_h0 b))))))) (@Preorder.toLE (@OAI.NumberTheory.Beal.ProbeCalculus.Read ι u L (fun (x : ι) ↦ Prod X (@OAI.NumberTheory.Beal.ModO K ec_h0 b)) (fun (x : ι) ↦ @OAI.NumberTheory.Beal.Cone.Env.prod X (@OAI.NumberTheory.Beal.ModO K ec_h0 b) A (ec76338_5845_1_25 c (@OAI.NumberTheory.Beal.ModO K ec_h0 b))) (fun (i : ι) ↦ @Finite.instProd X (@OAI.NumberTheory.Beal.ModO K ec_h0 b) ec_h2 (@ec76338_5845_1_446 K ec_h0 b ec_h1 inst)) fun
    (i : ι) ↦ @instNonemptyProd X (@OAI.NumberTheory.Beal.ModO K ec_h0 b) ec_h3 (@AddTorsor.nonempty (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@AddGroupWithOne.toAddGroup (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@Ring.toAddGroupWithOne (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@CommRing.toRing (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (ec76338_5845_1_445 K ec_h0 b)))) (@AddGroup.instAddTorsor (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@AddGroupWithOne.toAddGroup (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@Ring.toAddGroupWithOne (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@CommRing.toRing (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (ec76338_5845_1_445 K ec_h0 b))))))) (@PartialOrder.toPreorder (@OAI.NumberTheory.Beal.ProbeCalculus.Read ι u L (fun (x : ι) ↦ Prod X (@OAI.NumberTheory.Beal.ModO K ec_h0 b)) (fun (x : ι) ↦ @OAI.NumberTheory.Beal.Cone.Env.prod X (@OAI.NumberTheory.Beal.ModO K ec_h0 b) A (ec76338_5845_1_25 c (@OAI.NumberTheory.Beal.ModO K ec_h0 b))) (fun (i : ι) ↦ @Finite.instProd X (@OAI.NumberTheory.Beal.ModO K ec_h0 b) ec_h2 (@ec76338_5845_1_446 K ec_h0 b ec_h1 inst)) fun (i : ι) ↦ @instNonemptyProd X (@OAI.NumberTheory.Beal.ModO K ec_h0 b) ec_h3 (@AddTorsor.nonempty (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@AddGroupWithOne.toAddGroup (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@Ring.toAddGroupWithOne (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@CommRing.toRing (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (ec76338_5845_1_445 K ec_h0 b))))
    (@AddGroup.instAddTorsor (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@AddGroupWithOne.toAddGroup (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@Ring.toAddGroupWithOne (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@CommRing.toRing (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (ec76338_5845_1_445 K ec_h0 b))))))) (@SemilatticeSup.toPartialOrder (@OAI.NumberTheory.Beal.ProbeCalculus.Read ι u L (fun (x : ι) ↦ Prod X (@OAI.NumberTheory.Beal.ModO K ec_h0 b)) (fun (x : ι) ↦ @OAI.NumberTheory.Beal.Cone.Env.prod X (@OAI.NumberTheory.Beal.ModO K ec_h0 b) A (ec76338_5845_1_25 c (@OAI.NumberTheory.Beal.ModO K ec_h0 b))) (fun (i : ι) ↦ @Finite.instProd X (@OAI.NumberTheory.Beal.ModO K ec_h0 b) ec_h2 (@ec76338_5845_1_446 K ec_h0 b ec_h1 inst)) fun (i : ι) ↦ @instNonemptyProd X (@OAI.NumberTheory.Beal.ModO K ec_h0 b) ec_h3 (@AddTorsor.nonempty (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@AddGroupWithOne.toAddGroup (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@Ring.toAddGroupWithOne (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@CommRing.toRing (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (ec76338_5845_1_445 K ec_h0 b)))) (@AddGroup.instAddTorsor (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@AddGroupWithOne.toAddGroup (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@Ring.toAddGroupWithOne (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@CommRing.toRing (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (ec76338_5845_1_445 K ec_h0 b))))))) (@OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup ι u L (fun (x : ι) ↦ Prod X
    (@OAI.NumberTheory.Beal.ModO K ec_h0 b)) (fun (x : ι) ↦ @OAI.NumberTheory.Beal.Cone.Env.prod X (@OAI.NumberTheory.Beal.ModO K ec_h0 b) A (ec76338_5845_1_25 c (@OAI.NumberTheory.Beal.ModO K ec_h0 b))) (fun (i : ι) ↦ @Finite.instProd X (@OAI.NumberTheory.Beal.ModO K ec_h0 b) ec_h2 (@ec76338_5845_1_446 K ec_h0 b ec_h1 inst)) fun (i : ι) ↦ @instNonemptyProd X (@OAI.NumberTheory.Beal.ModO K ec_h0 b) ec_h3 (@AddTorsor.nonempty (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@AddGroupWithOne.toAddGroup (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@Ring.toAddGroupWithOne (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@CommRing.toRing (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (ec76338_5845_1_445 K ec_h0 b)))) (@AddGroup.instAddTorsor (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@AddGroupWithOne.toAddGroup (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@Ring.toAddGroupWithOne (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@CommRing.toRing (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (ec76338_5845_1_445 K ec_h0 b)))))))))) (@OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot ι u L (fun (x : ι) ↦ Prod X (@OAI.NumberTheory.Beal.ModO K ec_h0 b)) (fun (x : ι) ↦ @OAI.NumberTheory.Beal.Cone.Env.prod X (@OAI.NumberTheory.Beal.ModO K ec_h0 b) A (ec76338_5845_1_25 c (@OAI.NumberTheory.Beal.ModO K ec_h0 b))) (fun (i : ι) ↦ @Finite.instProd X (@OAI.NumberTheory.Beal.ModO K ec_h0 b) ec_h2 (@ec76338_5845_1_446 K ec_h0 b ec_h1 inst)) fun (i : ι) ↦ @instNonemptyProd X (@OAI.NumberTheory.Beal.ModO K ec_h0 b) ec_h3
    (@AddTorsor.nonempty (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@AddGroupWithOne.toAddGroup (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@Ring.toAddGroupWithOne (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@CommRing.toRing (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (ec76338_5845_1_445 K ec_h0 b)))) (@AddGroup.instAddTorsor (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@AddGroupWithOne.toAddGroup (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@Ring.toAddGroupWithOne (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (@CommRing.toRing (@OAI.NumberTheory.Beal.ModO K ec_h0 b) (ec76338_5845_1_445 K ec_h0 b))))))))) (@DFunLike.coe (@LinearMap Real Real Real.semiring Real.semiring ec76338_5845_1_59 Real (@OAI.NumberTheory.Beal.Asymptotic ι u) Real.instAddCommMonoid (@AddCommGroup.toAddCommMonoid (@OAI.NumberTheory.Beal.Asymptotic ι u) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup ι u)) ec76338_5845_1_8 (@OAI.NumberTheory.Beal.Asymptotic.instModuleReal ι u)) Real (fun (x : Real) ↦ @OAI.NumberTheory.Beal.Asymptotic ι u) (@ec76338_5845_1_44 (@OAI.NumberTheory.Beal.Asymptotic ι u) Real.semiring Real.semiring Real.instAddCommMonoid (@AddCommGroup.toAddCommMonoid (@OAI.NumberTheory.Beal.Asymptotic ι u) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup ι u)) ec76338_5845_1_8 (@OAI.NumberTheory.Beal.Asymptotic.instModuleReal ι u) ec76338_5845_1_59) (@OAI.NumberTheory.Beal.Asymptotic.const ι u) (ec76338_5845_1_74 (ec76338_5845_1_147 K ec_h0 ec_h1 t c (Real.log (ec76338_5845_1_34 b)))
    (ec76338_5845_1_84 ε (Real.log (ec76338_5845_1_34 b)))))) (@Filter.eventually_atTop Nat Nat.instPreorder (@instIsDirectedOrder Nat Nat.instSemiring Nat.instPartialOrder (@StarOrderedRing.toIsOrderedRing Nat Nat.instCommSemiring Nat.instPartialOrder Nat.instStarRing Nat.instStarOrderedRing) instArchimedeanNat) (fun (x : Nat) ↦ ∀ [inst : @NeZero Nat ec76338_5845_1_5 x] {ι : Type} {u : Ultrafilter ι} (L : @OAI.NumberTheory.Beal.ProbeCalculus.Series ι u), @OAI.NumberTheory.Beal.ProbeCalculus.Read.UB ι u L (fun (x_1 : ι) ↦ Prod X (@OAI.NumberTheory.Beal.ModO K ec_h0 x)) (fun (x_1 : ι) ↦ ec76338_5845_1_458 K ec_h0 X A c x) (fun (i : ι) ↦ ec76338_5845_1_457 K ec_h0 X ec_h2 x (ec76338_5845_1_456 K ec_h0 ec_h1 x inst)) (fun (i : ι) ↦ ec76338_5845_1_460 K ec_h0 X ec_h3 x) (@OAI.NumberTheory.Beal.ProbeCalculus.Read.tapMod ι u L K ec_h0 ec_h1 (Prod X (@OAI.NumberTheory.Beal.ModO K ec_h0 x)) (ec76338_5845_1_457 K ec_h0 X ec_h2 x (ec76338_5845_1_456 K ec_h0 ec_h1 x inst)) (ec76338_5845_1_460 K ec_h0 X ec_h3 x) (ec76338_5845_1_458 K ec_h0 X A c x) c t ec76338_5845_1_62 fun (x_1 : Prod X (@OAI.NumberTheory.Beal.ModO K ec_h0 x)) ↦ ec76338_5845_1_131 K ec_h0 (f (@Prod.fst X (@OAI.NumberTheory.Beal.ModO K ec_h0 x) x_1)) (@ec76338_5845_1_22 K ec_h0 x (@Module.Free.ChooseBasisIndex Int (@NumberField.RingOfIntegers K ec_h0) Int.instSemiring (ec76338_5845_1_109 K ec_h0) (ec76338_5845_1_102 K ec_h0) (ec76338_5845_1_46 K ec_h0 ec_h1)) (ec76338_5845_1_154 K ec_h0 ec_h1) (ec76338_5845_1_45 K ec_h0 ec_h1)
    (@Prod.snd X (@OAI.NumberTheory.Beal.ModO K ec_h0 x) x_1))) (@Bot.bot (@OAI.NumberTheory.Beal.ProbeCalculus.Read ι u L (fun (x_1 : ι) ↦ Prod X (@OAI.NumberTheory.Beal.ModO K ec_h0 x)) (fun (x_1 : ι) ↦ ec76338_5845_1_458 K ec_h0 X A c x) (fun (i : ι) ↦ ec76338_5845_1_457 K ec_h0 X ec_h2 x (ec76338_5845_1_456 K ec_h0 ec_h1 x inst)) fun (i : ι) ↦ ec76338_5845_1_460 K ec_h0 X ec_h3 x) (@OrderBot.toBot (@OAI.NumberTheory.Beal.ProbeCalculus.Read ι u L (fun (x_1 : ι) ↦ Prod X (@OAI.NumberTheory.Beal.ModO K ec_h0 x)) (fun (x_1 : ι) ↦ ec76338_5845_1_458 K ec_h0 X A c x) (fun (i : ι) ↦ ec76338_5845_1_457 K ec_h0 X ec_h2 x (ec76338_5845_1_456 K ec_h0 ec_h1 x inst)) fun (i : ι) ↦ ec76338_5845_1_460 K ec_h0 X ec_h3 x) (@Preorder.toLE (@OAI.NumberTheory.Beal.ProbeCalculus.Read ι u L (fun (x_1 : ι) ↦ Prod X (@OAI.NumberTheory.Beal.ModO K ec_h0 x)) (fun (x_1 : ι) ↦ ec76338_5845_1_458 K ec_h0 X A c x) (fun (i : ι) ↦ ec76338_5845_1_457 K ec_h0 X ec_h2 x (ec76338_5845_1_456 K ec_h0 ec_h1 x inst)) fun (i : ι) ↦ ec76338_5845_1_460 K ec_h0 X ec_h3 x) (@PartialOrder.toPreorder (@OAI.NumberTheory.Beal.ProbeCalculus.Read ι u L (fun (x_1 : ι) ↦ Prod X (@OAI.NumberTheory.Beal.ModO K ec_h0 x)) (fun (x_1 : ι) ↦ ec76338_5845_1_458 K ec_h0 X A c x) (fun (i : ι) ↦ ec76338_5845_1_457 K ec_h0 X ec_h2 x (ec76338_5845_1_456 K ec_h0 ec_h1 x inst)) fun (i : ι) ↦ ec76338_5845_1_460 K ec_h0 X ec_h3 x) (@SemilatticeSup.toPartialOrder (@OAI.NumberTheory.Beal.ProbeCalculus.Read ι u L (fun (x_1 : ι) ↦ Prod X (@OAI.NumberTheory.Beal.ModO K ec_h0 x))
    (fun (x_1 : ι) ↦ ec76338_5845_1_458 K ec_h0 X A c x) (fun (i : ι) ↦ ec76338_5845_1_457 K ec_h0 X ec_h2 x (ec76338_5845_1_456 K ec_h0 ec_h1 x inst)) fun (i : ι) ↦ ec76338_5845_1_460 K ec_h0 X ec_h3 x) (@OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup ι u L (fun (x_1 : ι) ↦ Prod X (@OAI.NumberTheory.Beal.ModO K ec_h0 x)) (fun (x_1 : ι) ↦ ec76338_5845_1_458 K ec_h0 X A c x) (fun (i : ι) ↦ ec76338_5845_1_457 K ec_h0 X ec_h2 x (ec76338_5845_1_456 K ec_h0 ec_h1 x inst)) fun (i : ι) ↦ ec76338_5845_1_460 K ec_h0 X ec_h3 x)))) (@OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot ι u L (fun (x_1 : ι) ↦ Prod X (@OAI.NumberTheory.Beal.ModO K ec_h0 x)) (fun (x_1 : ι) ↦ ec76338_5845_1_458 K ec_h0 X A c x) (fun (i : ι) ↦ ec76338_5845_1_457 K ec_h0 X ec_h2 x (ec76338_5845_1_456 K ec_h0 ec_h1 x inst)) fun (i : ι) ↦ ec76338_5845_1_460 K ec_h0 X ec_h3 x))) (@DFunLike.coe (@LinearMap Real Real Real.semiring Real.semiring ec76338_5845_1_59 Real (@OAI.NumberTheory.Beal.Asymptotic ι u) Real.instAddCommMonoid (@AddCommGroup.toAddCommMonoid (@OAI.NumberTheory.Beal.Asymptotic ι u) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup ι u)) ec76338_5845_1_8 (@OAI.NumberTheory.Beal.Asymptotic.instModuleReal ι u)) Real (fun (x : Real) ↦ @OAI.NumberTheory.Beal.Asymptotic ι u) (@ec76338_5845_1_44 (@OAI.NumberTheory.Beal.Asymptotic ι u) Real.semiring Real.semiring Real.instAddCommMonoid (@AddCommGroup.toAddCommMonoid (@OAI.NumberTheory.Beal.Asymptotic ι u) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup ι u)) ec76338_5845_1_8
    (@OAI.NumberTheory.Beal.Asymptotic.instModuleReal ι u) ec76338_5845_1_59) (@OAI.NumberTheory.Beal.Asymptotic.const ι u) (ec76338_5845_1_74 (ec76338_5845_1_147 K ec_h0 ec_h1 t c (ec76338_5845_1_455 x)) (ec76338_5845_1_84 ε (ec76338_5845_1_455 x))))) (@instNonemptyOfInhabited Nat instInhabitedNat)) (@OAI.NumberTheory.Beal.ProbeCalculus.Read.tile_ub K (@Module.Free.ChooseBasisIndex Int (@NumberField.RingOfIntegers K ec_h0) Int.instSemiring (ec76338_5845_1_109 K ec_h0) (ec76338_5845_1_102 K ec_h0) (ec76338_5845_1_46 K ec_h0 ec_h1)) ec_h0 ec_h1 (ec76338_5845_1_154 K ec_h0 ec_h1) X ec_h2 ec_h3 A c t f (ec76338_5845_1_45 K ec_h0 ec_h1) ht hf ε hε)) (ec76338_5845_1_444 K ec_h0 ec_h1 t X ec_h2 ec_h3 A c f ec_h4 ec_h5 ec_h6 P hf ht ε)))

end OAI.NumberTheory.Beal.NeutralSubstitution
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_NeutralSubstitution_Transmission
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.NeutralSubstitution

open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open Cone ProbeCalculus WindowPrice Profile Spectral
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
  {J : Type} [Fintype J] (Y : Signals K A J)

variable {s : Input K} {S : Finset (FinPlace K)} {d : ℝ} {p : Nat.Primes} {m : ℕ}
  (a : Aux s frob S d p m) (hd : 0 ≤ d) {κ : ℝ} (hk : 0 < κ)
  {v : FinPlace K}

section
variable {κ₀ : ℝ} {L : ScaledModel v κ₀} {W : World L.series} {x : W.Val (fun _ => X)}

private lemma sees_taps (ha : W.Assigns (fun _ => A) x) (d : ℝ) :
    W.Sees ((Y.taps d).read L) x ↔
      ∀ j k, W.HasTapMod Y.cut (Y.t j - d) 0 (signal Y x j k) := by
  simp only [Signals.taps, Test.read_sum, World.sees_finset_sup_q852, Test.read_tap, Tap.sees_read_q852,
    ha, true_and, Finset.mem_univ, forall_true_left]
  rfl

private lemma sees_flag (ha : W.Assigns (fun _ => A) x) (F : Flag) :
    W.Sees ((Y.flagTaps F).read L) x ↔
      ∀ j (i : Fin 2), W.HasTapMod Y.cut (Y.t j + if i = 0 then F.w / 2 else -(F.w / 2)) 0
        (fun n ω => ∑ k, (F.mat i k : 𝓞 K) * signal Y x j k n ω) := by
  simp only [Signals.flagTaps, Test.read_sum, World.sees_finset_sup_q852, Test.read_tap,
    Tap.sees_read_q852, ha, true_and, Finset.mem_univ, forall_true_left]
  rfl

private lemma sees_aux (ha : W.Assigns (fun _ => A) x) (t : J → ℝ) :
    W.Sees ((∑ i, ∑ k, ∑ j, ∑ σ, Test.win (Y.auxWin a hd i k j σ)
      ((a.D i).scale κ hk) (t j)).read L) x ↔
      ∀ i k j σ, RealizesRow W Y.cut ((a.D i).scale κ hk) (t j) (a.χ i k)
        ((σ : Gal(K/ℚ)) • signal Y x j) := by
  simp only [Test.read_sum, World.sees_finset_sup_q852, Test.read_win, Win.sees_read, ha,
    true_and, Finset.mem_univ, forall_true_left]
  rfl

lemma sees_star (ha : W.Assigns (fun _ => A) x) :
    W.Sees ((Y.star a hd hk).read L) x ↔
      ∀ i k j σ, RealizesRow W Y.cut ((a.D i).scale κ hk) (Y.t j) (a.χ i k)
        ((σ : Gal(K/ℚ)) • signal Y x j) :=
  sees_aux Y a hd hk ha _

end

lemma extract {L : ScaledModel v 0} [L.WindowLaws] {W : World L.series} {x : W.Val (fun _ => X)}
    (hx : W.Sees ((Y.star a hd hk).read L) x)
    (i : Fin m) (j : J) (σ : Gal(K/ℚ)) (k : Fin 2) :
    L.RealizesProfile W Y.cut (((a.D i).scale κ hk).up 0 (Y.t j)) (σ • signal Y x j k) :=
  realizesProfile_of_basis rfl (a.χ i) (fun l => (sees_star Y a hd hk hx.assigns).mp hx i l j σ) k

variable [Profiles] (P : System K) (T : Test K A)

lemma discount (hT : T.Pure) :
    P.C.cost ((T + Y.star a hd hk).discount κ) ≤ P.C.cost (T + Y.taps d) := by
  rw [map_add, hT.discount, Y.star_discount]
  refine P.C_transfer_q852.cost_le fun L => ?_
  rw [Test.read_add, Test.read_add]
  refine sup_le_sup le_rfl (Read.le_iff.mpr fun W x hx => ?_)
  exact (sees_aux Y a hd hk hx.assigns (fun j => Y.t j - d)).mpr fun _ _ j σ =>
    RealizesRow.of_taps σ ((sees_taps Y hx.assigns d).mp hx j) (.inl rfl)

lemma flagged (hv : v ∈ S) :
    (P.W v κ).cost (T + Y.star a hd hk) ≤ (P.W v κ).cost (T + Y.flagTaps (s.flag v)) := by
  refine (P.W_transfer v hk).cost_le fun L => ?_
  rw [Test.read_add, Test.read_add]
  refine sup_le_sup le_rfl (Read.le_iff.mpr fun W x hx => ?_)
  exact (sees_star Y a hd hk hx.assigns).mpr fun i k j σ =>
    RealizesRow.of_flag hk σ ((sees_flag Y hx.assigns _).mp hx j) (((a.admits i k).fin v).flag hv)

lemma plain (hv : v ∉ S) (hi : ∀ i, v.resPrime ∉ denominators s.band (a.D i)) :
    (P.W v κ).cost (T + Y.star a hd hk) ≤ (P.W v κ).cost (T + Y.taps 0) := by
  refine (P.W_transfer v hk).cost_le fun L => ?_
  rw [Test.read_add, Test.read_add]
  refine sup_le_sup le_rfl (Read.le_iff.mpr fun W x hx => ?_)
  have hy := (sees_taps Y hx.assigns 0).mp hx
  simp only [sub_zero] at hy
  exact (sees_star Y a hd hk hx.assigns).mpr fun i k j σ =>
    RealizesRow.of_taps σ (hy j) (.inr (((a.admits i k).fin v).integral hv (hi i)))

end OAI.NumberTheory.Beal.NeutralSubstitution
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_NeutralSubstitution_Gap
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.NeutralSubstitution

open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open Cone ProbeCalculus WindowPrice Profile Spectral
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

lemma discr_unit : ∀ᶠ v : FinPlace K in cofinite, v.abv (discr K) = 1 :=
  Place.eventually_iff_fin.mp (Place.eventually_one (Int.cast_ne_zero.mpr (discr_ne_zero K)))

private lemma good_place :
    ∃ R : ℝ, ∀ p : Nat.Primes, R ≤ log p.val →
      ∃ v : FinPlace K, v.resPrime = p ∧ v.abv (discr K) = 1 := by
  obtain ⟨b, hb⟩ := ((eventually_cofinite.mp (discr_unit (K := K))).image
    (fun v => log v.resPrime.val)).bddAbove
  refine ⟨b+1, fun p hp => ?_⟩
  obtain ⟨_ | v, he⟩ := Place.base_surjective (K := K) (some p)
  · contradiction
  obtain rfl : v.resPrime = p := Option.some.inj he
  exact ⟨v, rfl, of_not_not fun hv => (lt_add_one b).not_ge (hp.trans (hb ⟨v, hv, rfl⟩))⟩

variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
  {J : Type} [Fintype J] (Y : Signals K A J)

variable {s : Input K} {S : Finset (FinPlace K)} {d : ℝ} {p : Nat.Primes} {m : ℕ}
  (a : Aux s frob S d p m) (hd : 0 ≤ d) {κ : ℝ} (hk : 0 < κ)
  {v : FinPlace K}

omit [Finite X] [Nonempty X] in
private lemma tap_induction (Q : Test K A → Prop) (h0 : Q 0)
    (ht : ∀ j k, Q (Test.tap (Y.arg j k) (Y.t j)))
    (ha : ∀ x y, Q x → Q y → Q (x+y)) : Q (Y.taps 0) := by
  simp only [Signals.taps, sub_zero]
  exact Finset.sum_induction _ _ ha h0 fun j _ => Finset.sum_induction _ _ ha h0 fun k _ => ht j k

variable [Profiles] [IsGalois ℚ K] [JetAPI K]
  (s S) (P : System K)

private lemma total (ht : ∀ j, 0 ≤ Y.t j) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ (p : Nat.Primes), R ≤ log p.val →
      ∀ {m} (a : Aux s frob S d p m) (T : Test K A),
      P.C.cost (T + Y.star a hd hk + Y.taps 0) ≤
        P.C.cost (T + Y.star a hd hk) + ε / log p.val := by
  refine tap_induction Y (fun t =>
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ (p : Nat.Primes), R ≤ log p.val →
      ∀ {m} (a : Aux s frob S d p m) (T : Test K A),
      P.C.cost (T + Y.star a hd hk + t) ≤
        P.C.cost (T + Y.star a hd hk) + ε / log p.val) ?_ ?_ ?_
  · intro ε hε
    exact ⟨0, fun p _ _ a T => by
      rw [add_zero]; exact le_add_of_nonneg_right (div_nonneg hε.le (prime_log_pos_q852 p).le)⟩
  · intro j k ε hε
    obtain ⟨R, hR⟩ := increment Y.cut P (Y.arg j k).typed (ht j) hε
    obtain ⟨B, hB⟩ := good_place (K := K)
    refine ⟨max R B, fun p hp m a T => ?_⟩
    obtain ⟨v, rfl, hu⟩ := hB p (le_trans (le_max_right ..) hp)
    refine hR hu (le_trans (le_max_left ..) hp) (a.cover.scale hk) (T + Y.star a hd hk) ?_
    intro L W x hx σ i
    rw [Test.read_add, World.sees_sup] at hx
    exact extract Y a hd hk hx.2 i j σ k
  · intro x y hx hy ε hε
    obtain ⟨R, hx⟩ := hx _ (half_pos hε)
    obtain ⟨R', hy⟩ := hy _ (half_pos hε)
    refine ⟨max R R', fun p hp m a T => ?_⟩
    have h₁ := hx p (le_trans (le_max_left ..) hp) a T
    have h₂ := hy p (le_trans (le_max_right ..) hp) a (T+x)
    rw [add_right_comm T x] at h₂
    rw [← add_assoc]
    linear_combination h₁ + h₂

lemma gap (T : Test K A) (ht : ∀ j, 0 ≤ Y.t j) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ (p : Nat.Primes), R ≤ log p.val → ∀ {m} (a : Aux s frob S d p m),
      (P.C.cost (T + Y.taps 0) - P.C.cost (T + Y.star a hd hk)) * log p.val ≤ ε := by
  obtain ⟨R, hR⟩ := total Y s S hd hk P ht ε hε
  refine ⟨R, fun p hp m a => (le_div_iff₀ (prime_log_pos_q852 p)).mp ?_⟩
  rw [sub_le_iff_le_add']
  apply le_trans _ (hR p hp a T)
  exact P.C_transfer_q852.cost_mono (by gcongr; exact le_self_add)

end OAI.NumberTheory.Beal.NeutralSubstitution
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_NeutralSubstitution
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Calibration.State.X_splice _root_.OAI.NumberTheory.Beal.Calibration.State.Z_splice _root_.OAI.NumberTheory.Beal.Calibration.State.scale_ask _root_.OAI.NumberTheory.Beal.Calibration.State.splice_splice _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.Chart.len _root_.OAI.NumberTheory.Beal.Jets.freq_zero _root_.OAI.NumberTheory.Beal.Packet.markers_zero _root_.OAI.NumberTheory.Beal.Packet.scale_marker _root_.OAI.NumberTheory.Beal.Packet.scale_markers _root_.OAI.NumberTheory.Beal.Packet.scale_tap _root_.OAI.NumberTheory.Beal.Packet.scale_taps _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.cp_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.cp_one _root_.OAI.NumberTheory.Beal.ScaledModel.cp_zero _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.Sensor.bandAt_scale _root_.OAI.NumberTheory.Beal.Sensor.bandAt_zero _root_.OAI.NumberTheory.Beal.Sensor.prob_scale _root_.OAI.NumberTheory.Beal.Sensor.ratio_bandAt _root_.OAI.NumberTheory.Beal.Sensor.ratio_scale _root_.OAI.NumberTheory.Beal.Weighted.mem_overPrimes _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.off_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.page_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.start_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.tap_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.top_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.weight_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.win_scale _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Beal.Jets.Fontaine.v_abv
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.NeutralSubstitution

open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open Cone ProbeCalculus WindowPrice Profile Spectral
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

open scoped Topology

private lemma covered {X : Type} {A : Env X} (T : Test K A) :
    ∀ᶠ V : Finset (FinPlace K) in atTop, T.Covered V := by
  induction T using Test.induct2 with
  | zero => simp [Test.Covered]
  | tap => simp [Test.Covered]
  | win w =>
    have h : ∀ᶠ v : FinPlace K in cofinite, v.abv w.d = 1 :=
      Place.eventually_iff_fin.mp (Place.eventually_one (by exact_mod_cast w.ne))
    filter_upwards [eventually_ge_atTop (eventually_cofinite.mp h).toFinset] with V hV
    simp only [Test.Covered, Test.all_win]
    exact fun v hv => of_not_not fun hn =>
      hv (hV ((eventually_cofinite.mp h).mem_toFinset.mpr hn))
  | add x y hx hy =>
    filter_upwards [hx, hy] with V h k
    exact (Test.all_add ..).mpr ⟨h, k⟩

private lemma remove_error (c : ℝ) {x y : ℝ} (hc : 0 < c)
    (h : ∀ ε : ℝ, 0 < ε → x ≤ y + ε * c) : x ≤ y :=
  le_of_forall_pos_le_add fun _ ha => by
    simpa [div_mul_cancel₀ _ hc.ne'] using h _ (div_pos ha hc)

theorem rule_q852_oai [IsGalois ℚ K] [Profiles] [JetAPI K]
    (hpnt : PrimeEstimate.Result) (P : System K) (s : Input K) : Rule P s := by
  intro X J _ _ _ A Y T hY hT κ hk δ hδ hs S H hS hSH
  have ht (j) := (s.band.width_pos.trans_le (hY.1 j)).le
  -- It suffices to take the discount slightly smaller.
  have hc : Continuous (fun d => P.C.cost (T + Y.taps d)) :=
    P.C_transfer_q852.continuous_cost fun x y t _ =>
      (Test.Mix.refl T t).add (Test.Mix.sum fun _ _ => Test.Mix.sum fun _ _ =>
        .run (le_of_eq (by ring)))
  have htt := hc.continuousWithinAt (x := s.band.width) (s := Set.Iio s.band.width)
  apply ge_of_tendsto ((htt.tendsto.sub_const _).add_const _)
  have hgood := (discr_unit.and hs).and
    (show ∀ᶠ v in cofinite, v ∉ H by simp [eventually_cofinite])
  filter_upwards [selection Y s frob S hpnt (fun v hv => of_not_not fun h => hv (hS v h))
    hk hδ hgood] with d sel
  obtain ⟨hd, C, hC, choose⟩ := sel
  let n (v : FinPlace K) := v.place.weight
  have hn : ∀ v, 0 ≤ n v := fun v => v.place.weight_pos.le
  refine remove_error _ (charge_pos n hn S H hC.le) fun ε hε => ?_
  -- Choose a covering family with period large enough for the gap estimate.
  obtain ⟨R, hR⟩ := gap Y s S hd hk P T ht hε
  obtain ⟨p, hp, m, a, fee, ⟨r⟩⟩ := choose ε hε (max R 1)
  obtain ⟨hpr, hp1⟩ := max_le_iff.mp hp
  obtain ⟨V, hV, hSV, hHV⟩ := ((covered (T + Y.star a hd hk)).and
    ((eventually_ge_atTop S).and (eventually_ge_atTop H))).exists
  -- Product formula and local comparisons.
  refine balance n hn hSH hSV hHV (w := fun v => (P.W v κ).cost (T + Y.star a hd hk))
    (wf := fun v => (P.W v κ).cost (T + Y.flagTaps (s.flag v)))
    (w0 := fun v => (P.W v κ).cost (T + Y.taps 0))
    hε hp1 (hR p hpr a) ?_ ?_ ?_ (fun v => (r.range v).1) r.cost ?_
  · apply (P.pf hk hV).trans
    rw [map_add Test.fee, mul_add, ← add_assoc]
    exact add_le_add (add_le_add (sub_le_sub (discount Y a hd hk P T hT) le_rfl) le_rfl) fee
  · exact fun v hv => flagged Y a hd hk P T hv
  · exact fun v hv => plain Y a hd hk P T (fun h => Finset.disjoint_left.mp hSH h hv)
      (fun i hi => (r.hits v i hi).1.2 hv)
  · exact fun v hv _ => cooled_q852 Y a hd hk P T hv ht hT hδ (r.range v)
      (fun i hi => ⟨(r.hits v i hi).1.1, (r.hits v i hi).2⟩)

end OAI.NumberTheory.Beal.NeutralSubstitution
end
end
end

theorem solution : type_of% @OAI.NumberTheory.Beal.NeutralSubstitution.rule_q852_oai := @OAI.NumberTheory.Beal.NeutralSubstitution.rule_q852_oai
