-- Prove2me | solution 1 for OAI.Combinatorics.Sunflower.erdosRadoSunflower
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T20:09:25.288438+00:00
-- url     : https://prove2.me/submissions/75c2e5ba-4868-43d4-9174-9dfca7482844
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Subadditive
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Data.Finset.Lattice.Union
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Logic.Equiv.Sum
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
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
import Mathlib.Tactic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Definitions.hex_af.hex_00.Def_OAIQ552S000
import Theorems.hex_71.hex_21.Thm_OAI_Combinatorics_Sunflower_exists_planar_point

section
-- module Solutions.OAIQ552.Compat
namespace OAI

/-! Compatibility with the newer Lean core OpenAI's code was written against: lemmas it uses by
names this environment (Lean 4.33.1, Mathlib 0df444a) does not have yet. Each is the
corresponding `if_pos` / `if_neg` / `dif_pos` / `dif_neg`. The `dite` forms are stated as
`dite p a b`, not with the `if hp : p then …` notation: its eta-expanded lambdas form is a higher-order pattern
that `rw` cannot find (DepthThree, PeriodicTiling 2026-10-25). -/
section OAICompat434
theorem dite_eq_left {α : Sort _} {c : Prop} {_ : Decidable c} {a : c → α} {b : ¬c → α} (h : c) :
    dite c a b = a h := dif_pos h
end OAICompat434

end OAI
end

section
-- module Solutions.OAIQ552.SpectralBooks_Crossing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Expanding a restriction of a power of a direct sum of wires

A wire is given by the sum of the coordinate basis tensors indexed by its possible
bit strings. Direct sum tags those basis tensors at every site, while tensor power
takes tuples of independently chosen basis tensors. We expand arbitrary local linear
images of these tensors into an ordinary sum of networks with the same output legs.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical

namespace Crossing

noncomputable section

variable {I : Type*} [Fintype I] {F : Type*} [CommSemiring F]

/-- Applying matrices to a sum of basis tensors sums the transformed pure tensors. -/
theorem restriction_basisTensor_iff {A B : I → Type*} [∀ i, Fintype (A i)]
    {S : Type*} [Fintype S] (term : S → ∀ i, A i) (X : (∀ i, B i) → F) :
    IsRestriction X (basisTensor term) ↔
      ∃ M : ∀ i, B i → A i → F, ∀ x, X x = ∑ s, ∏ i, M i (x i) (term s i) := by
  unfold IsRestriction basisTensor
  congr! 3 with M x
  simp_rw [Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

end
end Crossing

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ552.SpectralBooks_PolynomialOverhead
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Removing polynomial overheads from tensor-power inequalities -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter
open scoped Topology NNReal

/-- A uniformly bounded error between all natural multiples forces equality. -/
theorem eq_of_nat_mul_close {a b C : ℝ}
    (h : ∀ m : ℕ, |(m : ℝ) * (a - b)| ≤ C) : a = b := by
  by_contra hab
  obtain ⟨m, hm⟩ := exists_lt_nsmul (abs_pos.mpr (sub_ne_zero.mpr hab)) C
  rw [nsmul_eq_mul] at hm
  have hbound := h m
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m)] at hbound
  exact hm.not_ge hbound

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ552.SpectralBooks_DimensionLaw
attribute [-instance] _root_.OAI.Combinatorics.Sunflower.Placement.instNontrivialSiteQ552
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Logarithmic dependence on wire dimension

Restricting a wire to fewer labels is monotone, and tensoring wires multiplies
the number of labels. Comparing powers with consecutive powers of two then
determines every positive-dimensional value from the binary wire.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

/-- Every nondecreasing wire price that adds on products of positive dimensions
equals its binary price times the logarithm of the dimension. -/
theorem dimension_price_eq_logb {p : ℕ → ℝ} (hmono : ∀ i j, 0 < i → i ≤ j → p i ≤ p j)
    (hone : p 1 = 0) (hmul : ∀ i j, 0 < i → 0 < j → p (i * j) = p i + p j)
    {q : ℕ} (hq : 0 < q) : p q = p 2 * Real.logb 2 q := by
  have hp (i : ℕ) (hi : 0 < i) (n : ℕ) : p (i ^ n) = n * p i := by
    induction n with
    | zero => simp [hone]
    | succ n ih => rw [pow_succ, hmul _ _ (pow_pos hi _) hi, ih, Nat.cast_succ, add_mul, one_mul]
  have hp2 : 0 ≤ p 2 := by simpa [hone] using hmono 1 2 (by decide) (by decide)
  have happrox (k : ℕ) : k * p q ≤ k * (p 2 * Real.logb 2 q) + p 2 ∧
      k * (p 2 * Real.logb 2 q) ≤ k * p q + p 2 := by
    let b := Nat.log 2 (q ^ k)
    have hlo : 2 ^ b ≤ q ^ k := Nat.pow_log_le_self _ (pow_pos hq _).ne'
    have hhi : q ^ k ≤ 2 ^ (b + 1) := (Nat.lt_pow_succ_log_self (by decide) _).le
    have hplo := hmono _ _ (pow_pos (by decide : 0 < 2) _) hlo
    have hphi := hmono _ _ (pow_pos hq _) hhi
    rw [hp _ (by decide) _, hp _ hq _] at hplo
    rw [hp _ hq _, hp _ (by decide) _, Nat.cast_add_one] at hphi
    have hl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by positivity : 0 < (2 : ℝ) ^ b) (by exact_mod_cast hlo : (2 : ℝ)^b ≤ (q : ℝ)^k)
    have hu := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by positivity : 0 < (q : ℝ)^k) (by exact_mod_cast hhi : (q : ℝ)^k ≤ (2 : ℝ)^(b+1))
    simp only [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2),
      Nat.cast_add_one, mul_one] at hl hu
    constructor <;> nlinarith only [hphi, hplo, mul_le_mul_of_nonneg_left hl hp2,
      mul_le_mul_of_nonneg_left hu hp2]
  apply eq_of_nat_mul_close (C := p 2)
  intro k
  rw [abs_le, mul_sub]
  obtain ⟨hu, hl⟩ := happrox k
  constructor <;> linarith

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ552.SpectralBooks_GaussianAbsolute
attribute [-instance] _root_.OAI.Combinatorics.Sunflower.Placement.instNontrivialSiteQ552
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Absolute first moment of the standard Gaussian -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open MeasureTheory ProbabilityTheory Real Set

section

/-- The Gaussian normalization used for the mean width gives a segment of length two
when its endpoints are the two unit vectors on the real line. -/
theorem normalized_integral_abs_gaussianReal :
    √(2 * π) * (∫ x : ℝ, |x| ∂(gaussianReal 0 1)) = 2 := by
  have hpos : (∫ x : ℝ in Ioi 0, x * exp (-(1 / 2) * x ^ 2)) = 1 := by
    have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 1) (b := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
    norm_num [Real.Gamma_one] at h
    simpa only [neg_mul] using h
  have hfull : (∫ x : ℝ, |x| * exp (-(1 / 2) * x ^ 2)) = 2 := by
    have h := integral_comp_abs (f := fun x : ℝ ↦ x * exp (-(1 / 2) * x ^ 2))
    change (∫ x : ℝ, |x| * exp (-(1 / 2) * |x| ^ 2)) =
      2 * ∫ x : ℝ in Ioi 0, x * exp (-(1 / 2) * x ^ 2) at h
    simpa only [sq_abs, hpos, mul_one] using h
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero, ← integral_const_mul]
  convert hfull using 1
  all_goals try with_reducible_and_instances rfl
  congr 1
  ext x
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul]
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, mul_comm]
  congr 2
  ring

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ552.SpectralBooks_NatSpectralExponent
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Natural diagonal evaluations

Monotonicity on positive integer diagonals and multiplicativity force their
evaluation to be a single power, determined by the binary diagonal.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Real
open scoped NNReal

variable {A : Type*} [Semiring A] (v : A →* ℝ≥0)
  (hmono : ∀ {a b : ℕ}, 0 < a → a ≤ b → v (a : A) ≤ v (b : A))

include hmono in
theorem spectral_natCast_one_le (n : ℕ) (hn : 0 < n) : 1 ≤ v (n : A) := by
  simpa using hmono (a := 1) (b := n) (by decide) hn

include hmono in
private theorem spectral_natCast_logb_mono {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    logb 2 (v (a : A)) ≤ logb 2 (v (b : A)) :=
  logb_le_logb_of_le (by norm_num)
    (by exact_mod_cast zero_lt_one.trans_le (spectral_natCast_one_le v hmono a ha))
    (by exact_mod_cast hmono ha hab)

include hmono in
/-- The logarithmic price of the `n`-diagonal is the binary price times
`log₂ n`. -/
theorem spectral_natCast_logb (n : ℕ) (hn : 0 < n) :
    logb 2 (v (n : A)) = logb 2 (v (2 : A)) * logb 2 n := by
  refine dimension_price_eq_logb (p := fun i => logb 2 (v (i : A)))
    (fun _ _ => spectral_natCast_logb_mono v hmono) (by simp) ?_ hn
  intro i j hi hj
  have hpos {k : ℕ} (hk : 0 < k) : (v (k : A) : ℝ) ≠ 0 := by
    exact_mod_cast (zero_lt_one.trans_le (spectral_natCast_one_le v hmono k hk)).ne'
  rw [Nat.cast_mul, map_mul, NNReal.coe_mul, logb_mul (hpos hi) (hpos hj)]

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ552.SpectralBooks_PriceSelection
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Doubling via the normalized spectrum

The rank bound makes the space of normalized spectral points compact. On the
multiplicative monoid of nonzero tensors, taking logarithms gives additive
real-valued maps. The subsequent selection argument uses the restriction
expansion from strict comparison and the permutation-stretch estimate.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

section
open scoped NNReal

variable {A : Type*} [CommSemiring A] {res : A → A → Prop} {P : Submonoid A}

/-- The log price is nonnegative because every nonzero tensor restricts to the unit. -/
theorem one_le_spectral_value (f : normalizedSpectrum res) {t : A} (ht : res 1 t) :
    1 ≤ f.val t := by
  simpa only [f.property.2.1] using f.property.2.2.2.2 1 t ht

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ552.SpectralBooks_SiteSpectrum
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite-party diagonal bounds and simultaneous extension constraints

Each coordinate tensor is a restriction of the full diagonal indexed by its
coordinate positions. Conversely a nonzero coefficient supplies a restriction
to the scalar unit. The resulting bounds give compactness for spectral
evaluations, which lets the old tensor prices in a site extension be prescribed
simultaneously once every finite list can be matched.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical NNReal
noncomputable section

section

namespace Crossing

variable {I K : Type*} [Fintype I] [Nonempty I] [Field K]
variable {B : I → Type*} [∀ i, Fintype (B i)]

/-- A single nonzero coefficient makes the scalar unit a local linear image. -/
theorem unit_restricts_of_nonzero {T : (∀ i, B i) → K} (h : T ≠ 0) :
    IsRestriction (fun _ : I → PUnit ↦ (1 : K)) T := by
  classical
  obtain ⟨a, ha⟩ : ∃ a, T a ≠ 0 := by
    by_contra! hn
    exact h (funext hn)
  let o : I := Classical.choice inferInstance
  let M (i : I) (_ : PUnit) (b : B i) : K :=
    (if b = a i then 1 else 0) * (if i = o then (T a)⁻¹ else 1)
  refine ⟨M, fun _ ↦ ?_⟩
  have hprod (b : ∀ i, B i) :
      (∏ i, M i PUnit.unit (b i)) = if b = a then (T a)⁻¹ else 0 := by
    simp only [M, Finset.prod_mul_distrib, Fintype.prod_boole, ← funext_iff]
    simp
  simp [hprod, mul_ite, ha]

end Crossing

namespace SiteTensor.Raw

universe v

/-- Conversely the multiplicative unit is a restriction of every nonzero tensor. -/
theorem one_restricts_of_nonzero {I : Type*} [Fintype I] [Nonempty I]
    {K : Type*} [Field K] (X : Raw.{v} I K) (h : X.coeff ≠ 0) :
    (one I K).Restricts X :=
  Crossing.unit_restricts_of_nonzero h

end SiteTensor.Raw

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ552.SpectralBooks_SiteTensor_Nonzero
attribute [-simp] _root_.OAI.Combinatorics.Sunflower.spectralValue_add _root_.OAI.Combinatorics.Sunflower.spectralValue_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Nonzero tensors up to restriction -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

universe v u w

variable {I : Type u} [Fintype I] {K : Type w}

section Semiring

variable [CommSemiring K]

/-- A tensor represents zero precisely when every coefficient vanishes. -/
theorem ofRaw_eq_zero_iff (X : Raw.{v} I K) : ofRaw X = 0 ↔ X.coeff = 0 := by
  change ofRaw X = ofRaw (Raw.zero I K) ↔ _
  rw [ofRaw_eq_iff]
  constructor
  · rintro ⟨⟨M, hM⟩, _⟩
    funext x
    simpa [Raw.zero] using hM x
  · intro h
    constructor
    · refine ⟨fun _ _ _ => 0, fun x => ?_⟩
      simp [Raw.zero, h]
    · refine ⟨fun _ _ _ => 0, fun y => ?_⟩
      simp [Raw.zero, h]

instance instNontrivialTensorClassOfNonempty [Nonempty I] [Nontrivial K] : Nontrivial (TensorClass.{v} I K) := by
  refine ⟨⟨1, 0, fun h => ?_⟩⟩
  have h' := (ofRaw_eq_zero_iff (Raw.one.{v} I K)).mp h
  exact one_ne_zero (congrFun h' (fun _ => PUnit.unit))

instance instNoZeroDivisorsTensorClassOfNonempty [Nonempty I] [NoZeroDivisors K] : NoZeroDivisors (TensorClass.{v} I K) where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} := by
    induction a using Quotient.inductionOn with | h X =>
    induction b using Quotient.inductionOn with | h Y =>
    change ofRaw (X.mul Y) = 0 → ofRaw X = 0 ∨ ofRaw Y = 0
    simp only [ofRaw_eq_zero_iff]
    intro h
    by_cases hX : X.coeff = 0
    · exact Or.inl hX
    · apply Or.inr
      obtain ⟨x, hx⟩ : ∃ x, X.coeff x ≠ 0 := by
        by_contra! h0
        exact hX (funext h0)
      funext y
      exact (mul_eq_zero.mp (congrFun h (fun i => (x i, y i)))).resolve_left hx

end Semiring

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ552.SpectralBooks_RawLogPrice
attribute [-simp] _root_.OAI.Combinatorics.Sunflower.spectralValue_add _root_.OAI.Combinatorics.Sunflower.spectralValue_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scaled logarithmic prices on finite-site tensor classes

A nonzero field tensor restricts to the scalar unit, so every normalized point takes
values in `{0} ∪ [1,∞)`. Lean's convention `log 0 = 0` therefore extends a log
price monotonically to the zero tensor.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open scoped NNReal

namespace SiteTensor

universe v
variable {I K : Type*} [Fintype I] [Nonempty I] [Field K]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} I K → _ → _))

/-- The positivity needed when taking the logarithm of a nonzero tensor. -/
theorem one_le_raw_spectralValue (X : Raw.{v} I K) (h : X.coeff ≠ 0) :
    1 ≤ φ.val (ofRaw X) :=
  one_le_spectral_value φ (X.one_restricts_of_nonzero h)

/-- The zero tensor has price zero. -/
theorem rawLogPrice_zero (c : ℝ) (X : Raw.{v} I K) (h : X.coeff = 0) :
    rawLogPrice φ c X = 0 := by
  simp [rawLogPrice, (ofRaw_eq_zero_iff X).mpr h, φ.property.1]

/-- At a nonnegative scale every tensor has nonnegative price. -/
theorem rawLogPrice_nonneg {c : ℝ} (hc : 0 ≤ c) (X : Raw.{v} I K) :
    0 ≤ rawLogPrice φ c X := by
  by_cases h : X.coeff = 0
  · rw [rawLogPrice_zero φ c X h]
  · apply mul_nonneg hc (Real.logb_nonneg (by norm_num) _)
    exact_mod_cast one_le_raw_spectralValue φ X h

/-- Scaled log price respects the actual local-matrix restriction preorder,
including when a restriction annihilates the input. -/
theorem rawLogPrice_mono {c : ℝ} (hc : 0 ≤ c) {X Y : Raw.{v} I K}
    (h : X.Restricts Y) : rawLogPrice φ c X ≤ rawLogPrice φ c Y := by
  by_cases hX : X.coeff = 0
  · rw [rawLogPrice_zero φ c X hX]
    exact rawLogPrice_nonneg φ hc _
  · apply mul_le_mul_of_nonneg_left _ hc
    apply Real.logb_le_logb_of_le (by norm_num)
    · exact_mod_cast zero_lt_one.trans_le (one_le_raw_spectralValue φ X hX)
    · exact_mod_cast φ.property.2.2.2.2 (ofRaw X) (ofRaw Y) h

/-- Multiplicativity of a normalized point gives additivity of price on nonzero
tensor factors. -/
theorem rawLogPrice_mul (c : ℝ) (X Y : Raw.{v} I K)
    (hX : X.coeff ≠ 0) (hY : Y.coeff ≠ 0) :
    rawLogPrice φ c (X.mul Y) = rawLogPrice φ c X + rawLogPrice φ c Y := by
  have pos (T : Raw.{v} I K) (h : T.coeff ≠ 0) : (φ.val (ofRaw T) : ℝ) ≠ 0 := by
    exact_mod_cast (zero_lt_one.trans_le (one_le_raw_spectralValue φ T h)).ne'
  simp only [rawLogPrice, ofRaw_mul, φ.property.2.2.2.1, NNReal.coe_mul,
    Real.logb_mul (pos X hX) (pos Y hY), mul_add]

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ552.SpectralBooks_MaskDiagonalPrice
attribute [-instance] _root_.OAI.Combinatorics.Sunflower.Placement.instNontrivialSiteQ552
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Prices of partial diagonals on a fixed set of sites

The same spectral point evaluates all the partial diagonals. Their positive
label dimensions form a monotone multiplicative family, so its entire
logarithmic price law is determined by the binary label.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace SiteTensor

open scoped Classical NNReal

variable {I K : Type*} [Fintype I] [DecidableEq I] [Field K]

variable [Nonempty I]

/-- Increasing dimension gives a restriction comparison inside the fixed ambient format. -/
theorem maskDiagonalHom_mono (S : Finset I) (hS : S.Nonempty) : Monotone (maskDiagonalHom K S hS) :=
  fun _ _ h ↦ Raw.maskDiagonal_restricts_of_embedding S hS (Fin.castLEEmb h)

/-- Exact base-two price of a common label on a nonempty support. -/
theorem maskDiagonal_log_price
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I K → _ → Prop))
    (S : Finset I) (hS : S.Nonempty) {q : ℕ} (hq : 0 < q) :
    Real.logb 2 (φ.val (ofRaw (Raw.maskDiagonal K S (Fin q))) : ℝ) =
      Real.logb 2 (φ.val (ofRaw (Raw.maskDiagonal K S (Fin 2))) : ℝ) * Real.logb 2 q := by
  let v := (normalizedSpectrum.toRingHom φ).toMonoidHom.comp (maskDiagonalHom K S hS)
  apply spectral_natCast_logb (A := ℕ) (v := v) _ q hq
  intro a b _ hab
  exact φ.property.2.2.2.2 _ _ (maskDiagonalHom_mono S hS hab)

omit [Nonempty I] in
/-- A partial diagonal on a nonempty support with at least one label is nonzero. -/
theorem Raw.maskDiagonal_ne_zero (S : Finset I) (hS : S.Nonempty)
    (α : Type) [Fintype α] [Nonempty α] : (Raw.maskDiagonal K S α).coeff ≠ 0 := by
  obtain ⟨i, hi⟩ := hS
  let a : α := Classical.choice inferInstance
  intro hzero
  have h := congrFun hzero (fun _ _ ↦ a)
  change (Raw.maskDiagonal K S α).coeff (fun _ _ ↦ a) = 0 at h
  exact one_ne_zero (by simpa only [Raw.maskDiagonal_coeff_at (K := K) S hi (fun _ _ ↦ a),
    implies_true, ite_true, if_true] using h)

omit [Nonempty I] in
/-- Deleting occurrences of the common label is a local restriction. -/
theorem Raw.maskDiagonal_restricts_of_subset {S T : Finset I} (h : S ⊆ T)
    (α : Type) [Fintype α] :
    (Raw.maskDiagonal K S α).Restricts (Raw.maskDiagonal K T α) := by
  let c (a : α) (i : I) (_ : i ∈ T) := a
  let : ∀ i, Fintype (MaskLeg T α i) := (Raw.maskDiagonal K T α).finiteLeg
  apply (Crossing.restriction_basisTensor_iff (F := K) (A := MaskLeg T α) (B := MaskLeg S α)
    c (Raw.maskDiagonal K S α).coeff).mpr
  refine ⟨fun i x y ↦ if x = (fun hi ↦ y (h hi)) then 1 else 0, fun x ↦ ?_⟩
  simp only [Raw.maskDiagonal, Crossing.basisTensor, Fintype.prod_boole, c, funext_iff]

variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I K → _ → Prop))

theorem rawLogPrice_maskDiagonal (c : ℝ) (S : Finset I) (hS : S.Nonempty) {q : ℕ} (hq : 0 < q) :
    rawLogPrice φ c (Raw.maskDiagonal K S (Fin q)) = maskDiagonalPrice φ c S * Real.logb 2 q := by
  unfold maskDiagonalPrice rawLogPrice
  rw [maskDiagonal_log_price φ S hS hq, mul_assoc]

theorem maskDiagonalPrice_mono {c : ℝ} (hc : 0 ≤ c) : Monotone (maskDiagonalPrice φ c) :=
  fun _ _ h ↦ rawLogPrice_mono φ hc (Raw.maskDiagonal_restricts_of_subset h (Fin 2))

omit [DecidableEq I] in
theorem maskDiagonalPrice_nonneg {c : ℝ} (hc : 0 ≤ c) (S : Finset I) :
    0 ≤ maskDiagonalPrice φ c S := rawLogPrice_nonneg φ hc _

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ552.SpectralBooks_Width
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Mean width of a finite Euclidean configuration

We use the Gaussian normalization of the manuscript. The first variation when a
site leaves the origin is an integral over the directions supported at the origin.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology RealInnerProductSpace Classical

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem integrable_support (S : Finset E) (hS : S.Nonempty) :
    Integrable (support S hS) (stdGaussian E) := by
  have heq : support S hS = S.sup' hS (fun x u ↦ ⟪u, x⟫) := by
    funext u
    exact (Finset.sup'_apply hS (fun (x u : E) ↦ ⟪u, x⟫) u).symm
  rw [heq]
  refine Finset.sup'_induction hS _ (p := fun f : E → ℝ ↦ Integrable f (stdGaussian E))
    (fun _ hf _ hg ↦ hf.sup hg) (fun x _ ↦ ?_)
  exact (IsGaussian.integrable_fun_id (μ := stdGaussian E)).inner_const x

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ552.SpectralBooks_MinkowskiSupport
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Support functions of Minkowski sums and continuity of Gaussian mean width -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open MeasureTheory ProbabilityTheory Metric Filter
open scoped RealInnerProductSpace Pointwise Classical

noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Support functions add under Minkowski addition of finite configurations. -/
theorem support_add (S T : Finset E) (hS : S.Nonempty) (hT : T.Nonempty) (u : E) :
    support (S + T) (hS.add hT) u = support S hS u + support T hT u := by
  unfold support
  apply le_antisymm
  · apply Finset.sup'_le
    intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hz
    rw [inner_add_right]
    exact add_le_add (S.le_sup' (fun v ↦ ⟪u, v⟫) hx) (T.le_sup' (fun v ↦ ⟪u, v⟫) hy)
  · obtain ⟨x, hx, ex⟩ := Finset.exists_mem_eq_sup' hS (fun v ↦ ⟪u, v⟫)
    obtain ⟨y, hy, ey⟩ := Finset.exists_mem_eq_sup' hT (fun v ↦ ⟪u, v⟫)
    rw [ex, ey, ← inner_add_right]
    exact (S + T).le_sup' (fun v ↦ ⟪u, v⟫) (Finset.add_mem_add hx hy)

/-- Adjoining sites in the convex hull preserves the support function. -/
theorem support_union_of_subset_convexHull {S T : Finset E} (hS : S.Nonempty)
    (hT : (T : Set E) ⊆ convexHull ℝ (S : Set E)) (u : E) :
    support (S ∪ T) (hS.mono Finset.subset_union_left) u = support S hS u := by
  have hc : Convex ℝ {v : E | ⟪u, v⟫ ≤ support S hS u} :=
    convex_halfSpace_le (innerSL ℝ u).toLinearMap.isLinear _
  have hbound : (S : Set E) ⊆ {v : E | ⟪u, v⟫ ≤ support S hS u} :=
    fun _ hx ↦ Finset.le_sup' (fun w : E ↦ ⟪u, w⟫) hx
  apply le_antisymm
  · apply Finset.sup'_le
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact hbound h
    · exact convexHull_min hbound hc (hT h)
  · apply Finset.sup'_le
    intro x hx
    exact Finset.le_sup' _ (Finset.mem_union_left T hx)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [BorelSpace E] in
/-- Adjoining finitely many points in the convex hull preserves mean width. -/
theorem meanWidth_union_of_subset_convexHull {S T : Finset E} (hS : S.Nonempty)
    (hT : (T : Set E) ⊆ convexHull ℝ (S : Set E)) :
    meanWidth (S ∪ T) (hS.mono Finset.subset_union_left) = meanWidth S hS := by
  simp only [meanWidth, funext (support_union_of_subset_convexHull hS hT)]

theorem meanWidth_add (S T : Finset E) (hS : S.Nonempty) (hT : T.Nonempty) :
    meanWidth (S + T) (hS.add hT) = meanWidth S hS + meanWidth T hT := by
  simp only [meanWidth, support_add S T hS hT, integral_add (integrable_support S hS) (integrable_support T hT),
    mul_add]

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ552.SpectralBooks_SiteTensor_DiagonalRaw
attribute [-simp] _root_.OAI.Combinatorics.Sunflower.spectralValue_add _root_.OAI.Combinatorics.Sunflower.spectralValue_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_add _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_eq_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_le_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Diagonal tensors and their direct sums -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical

namespace SiteTensor.Raw

universe v
variable (I K : Type*) [Fintype I] [CommSemiring K]

/-- The common-label diagonal only depends on the label type up to equivalence. -/
theorem diagonal_equiv {α β : Type v} [Fintype α] [Fintype β] (e : α ≃ β) :
    (diagonal I K α).Equivalent (diagonal I K β) := by
  classical
  apply reindex_equivalent (fun _ => e)
  intro (x : I → α)
  simp only [diagonal]
  refine Fintype.sum_equiv e _ _ fun a => ?_
  have h : (fun i => e (x i)) = (fun _ => e a) ↔ x = (fun _ => a) := by
    simp [funext_iff]
  congr! 1
  exact h.symm

/-- The empty diagonal is the zero tensor. -/
theorem diagonal_empty_equivalent :
    (diagonal I K PEmpty.{v + 1}).Equivalent (zero I K) := by
  classical
  apply reindex_equivalent (fun _ => Equiv.refl _)
  intro x
  simp [diagonal]

/-- The one-label diagonal is the scalar unit. -/
theorem diagonal_unit_equivalent :
    (diagonal I K PUnit.{v + 1}).Equivalent (one I K) := by
  classical
  apply reindex_equivalent (X := diagonal I K _) (Y := one I K) (fun _ => Equiv.refl _)
  intro (x : I → PUnit.{v + 1})
  simp [diagonal, one, Subsingleton.elim x (fun _ => PUnit.unit)]

private theorem push_constant_labels (α : Type v) [Fintype α] {Y : Type*}
    (f : (I → α) → Y) (y : Y) :
    pushCoeff f (diagonal I K α).coeff y =
      ∑ a : α, if f (fun _ => a) = y then 1 else 0 := by
  classical
  let c (a : α) : I → α := fun _ => a
  have hc : (diagonal I K α).coeff = pushCoeff c (fun _ => 1) := by
    funext x
    apply Finset.sum_congr rfl
    intro a _
    change (if x = c a then (1 : K) else 0) = (if c a = x then 1 else 0)
    congr! 1
    exact eq_comm
  rw [hc, pushCoeff_comp]
  rfl

/-- A direct sum of diagonals has all the labels of the disjoint union. -/
theorem diagonal_sum_equivalent (α β : Type v) [Fintype α] [Fintype β] :
    ((diagonal I K α).add (diagonal I K β)).Equivalent (diagonal I K (α ⊕ β)) := by
  classical
  apply reindex_equivalent (X := (diagonal I K α).add (diagonal I K β))
    (Y := diagonal I K (α ⊕ β)) (fun _ => Equiv.refl _)
  intro (x : I → α ⊕ β)
  let f (y : I → α) (i : I) : α ⊕ β := Sum.inl (y i)
  let g (y : I → β) (i : I) : α ⊕ β := Sum.inr (y i)
  change pushCoeff f (diagonal I K α).coeff x +
    pushCoeff g (diagonal I K β).coeff x = (diagonal I K (α ⊕ β)).coeff x
  rw [push_constant_labels I K α, push_constant_labels I K β]
  simp only [diagonal, Fintype.sum_sum_type]
  apply congrArg₂ (· + ·) <;> apply Finset.sum_congr rfl <;> intro a _ <;>
    congr! 1 <;> exact eq_comm

end SiteTensor.Raw

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ552.SpectralBooks_SiteTensor_Diagonal
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNoZeroDivisorsTensorClassOfNonempty _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNontrivialTensorClassOfNonempty
attribute [-simp] _root_.OAI.Combinatorics.Sunflower.spectralValue_add _root_.OAI.Combinatorics.Sunflower.spectralValue_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Natural numbers in the tensor semiring -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

universe v
variable (I K : Type*) [Fintype I] [Nonempty I] [CommSemiring K]

/-- A natural number in the tensor semiring is the class of the common-label
diagonal of that size. -/
@[simp] theorem ofRaw_diagonal_eq_natCast (α : Type v) [Fintype α] :
    ofRaw (Raw.diagonal I K α) = (Fintype.card α : TensorClass.{v} I K) := by
  classical
  refine Fintype.induction_empty_option (P := fun β _ =>
    ofRaw (Raw.diagonal I K β) = (Fintype.card β : TensorClass.{v} I K)) ?_ ?_ ?_ α
  · intro β γ _ e ih
    let := Fintype.ofEquiv γ e.symm
    rw [← Fintype.card_congr e, ← ih]
    exact ofRaw_eq_iff.mpr (Raw.diagonal_equiv I K e.symm)
  · rw [Fintype.card_pempty, Nat.cast_zero, ← ofRaw_zero]
    exact ofRaw_eq_iff.mpr (Raw.diagonal_empty_equivalent I K)
  · intro β _ ih
    rw [Fintype.card_option, Nat.cast_add, Nat.cast_one, ← ih, ← ofRaw_one]
    have h := Raw.diagonal_equiv I K (Equiv.optionEquivSumPUnit.{v} β)
    rw [ofRaw_eq_iff.mpr h, ← ofRaw_eq_iff.mpr (Raw.diagonal_sum_equivalent I K β PUnit.{v + 1}),
      ofRaw_add, ofRaw_eq_iff.mpr (Raw.diagonal_unit_equivalent I K)]

@[simp] theorem ofRaw_diagonal_fin_eq_natCast (n : ℕ) :
    ofRaw (Raw.diagonal I K (Fin n)) = (n : TensorClass.{0} I K) := by
  simpa only [Fintype.card_fin] using ofRaw_diagonal_eq_natCast I K (Fin n)

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ552.SpectralBooks_PlacedSpectralWires
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Matrix multiplication wires at an injective placement

All three edge prices and the full diagonal price are evaluated at the same
three-site spectral point. This converts the binary metric-price law of a
spectral space into wire evaluations in every positive dimension.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped Classical NNReal
noncomputable section

section

open SiteTensor

/-- When every site is occupied, the masked diagonal is the full diagonal. -/
theorem SiteTensor.ofRaw_maskDiagonal_univ {I F : Type*} [Fintype I] [Field F]
    (α : Type) [Fintype α] :
    ofRaw (Raw.maskDiagonal F (Finset.univ : Finset I) α) = ofRaw (Raw.diagonal I F α) := by
  let e (i : I) : MaskLeg Finset.univ α i ≃ α :=
    { toFun := fun g => g (Finset.mem_univ i)
      invFun := fun a _ => a
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  apply ofRaw_eq_iff.mpr (Raw.reindex_equivalent e ?_)
  intro x
  simp only [Raw.maskDiagonal, Crossing.basisTensor, Raw.diagonal]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  apply propext
  constructor
  · rintro rfl
    rfl
  · exact fun h => funext (fun i => funext (fun _ => congrFun h i))

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ552.SpectralBooks_TriangleWidth
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Gaussian mean width of segments and triangles -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem normalized_integral_abs_inner (x : E) :
    Real.sqrt (2 * Real.pi) * ∫ u, |⟪u, x⟫| ∂(stdGaussian E) = 2 * ‖x‖ := by
  let L := innerSL ℝ x
  have hmap : (stdGaussian E).map L = (gaussianReal 0 1).map (‖x‖ * ·) := by
    rw [IsGaussian.map_eq_gaussianReal, gaussianReal_map_const_mul,
      integral_strongDual_stdGaussian, variance_dual_stdGaussian]
    simp [L, Real.toNNReal_of_nonneg (sq_nonneg ‖x‖)]
  have hi : (∫ u, |⟪u, x⟫| ∂(stdGaussian E)) =
      ‖x‖ * ∫ t : ℝ, |t| ∂(gaussianReal 0 1) := by
    calc
      _ = ∫ t : ℝ, |t| ∂((stdGaussian E).map L) := by
        rw [integral_map L.continuous.aemeasurable (by fun_prop)]
        simp only [L, innerSL_apply_apply, real_inner_comm x]
      _ = ∫ t : ℝ, |‖x‖ * t| ∂(gaussianReal 0 1) := by
        rw [hmap, integral_map (by fun_prop) (by fun_prop)]
      _ = _ := by simp [abs_mul, integral_const_mul]
  rw [hi, mul_left_comm, normalized_integral_abs_gaussianReal, mul_comm]

private theorem twice_range_of_three (a b c : ℝ) :
    2 * (max a (max b c) + max (-a) (max (-b) (-c))) =
      |a - b| + |b - c| + |c - a| := by
  grind [abs_eq_max_neg]

private theorem integral_precomp_neg (f : E → ℝ) (hf : AEStronglyMeasurable f (stdGaussian E)) :
    (∫ u, f (-u) ∂(stdGaussian E)) = ∫ u, f u ∂(stdGaussian E) := by
  let e : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
  have he := stdGaussian_map e
  calc
    _ = ∫ u, f u ∂((stdGaussian E).map e) :=
      (integral_map e.continuous.aemeasurable (by simpa only [he] using hf)).symm
    _ = _ := by rw [he]

/-- The Gaussian mean width of three vertices equals their half-perimeter, allowing
repeated or collinear vertices. -/
theorem meanWidth_triangle [DecidableEq E] (a b c : E) :
    meanWidth {a, b, c} (Finset.insert_nonempty _ _) =
      (dist a b + dist b c + dist c a) / 2 := by
  let f (u : E) := max ⟪u, a⟫ (max ⟪u, b⟫ ⟪u, c⟫)
  have hproj (v : E) : Integrable (fun u : E ↦ ⟪u, v⟫) (stdGaussian E) :=
    (IsGaussian.integrable_fun_id (μ := stdGaussian E)).inner_const v
  have hf : Integrable f (stdGaussian E) := (hproj a).sup ((hproj b).sup (hproj c))
  have hf' : Integrable (fun u ↦ f (-u)) (stdGaussian E) := by
    simp only [f, inner_neg_left]
    exact (hproj a).neg.sup ((hproj b).neg.sup (hproj c).neg)
  have hwidth (u : E) :
      2 * (f u + f (-u)) = |⟪u, a - b⟫| + |⟪u, b - c⟫| + |⟪u, c - a⟫| := by
    simpa only [f, inner_neg_left, inner_sub_right] using
      twice_range_of_three ⟪u, a⟫ ⟪u, b⟫ ⟪u, c⟫
  have heq := congrArg (fun g : E → ℝ ↦ ∫ u, g u ∂(stdGaussian E)) (funext hwidth)
  rw [integral_const_mul, integral_add hf hf', integral_precomp_neg f hf.aestronglyMeasurable,
    integral_add ((hproj (a - b)).abs.fun_add (hproj (b - c)).abs) (hproj (c - a)).abs,
    integral_add (hproj (a - b)).abs (hproj (b - c)).abs] at heq
  have hs : support {a, b, c} (Finset.insert_nonempty _ _) = f := by
    funext u
    simp only [support, Finset.sup'_insert (Finset.insert_nonempty _ _),
      Finset.sup'_insert (Finset.singleton_nonempty _), Finset.sup'_singleton, f]
  unfold meanWidth
  rw [hs]
  simp only [dist_eq_norm]
  linarith only [congrArg (Real.sqrt (2 * Real.pi) * ·) heq,
    normalized_integral_abs_inner (a - b), normalized_integral_abs_inner (b - c),
    normalized_integral_abs_inner (c - a)]

/-- A segment has normalized mean width equal to its length. -/
theorem meanWidth_pair [DecidableEq E] (a b : E) :
    meanWidth {a, b} (Finset.insert_nonempty _ _) = dist a b := by
  simpa [dist_comm b a] using meanWidth_triangle a b b

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ552.Sunflower_Basic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Sunflowers in set families and in word families -/

namespace OAI
namespace Combinatorics
namespace Sunflower

variable {ι I α β : Type*}

theorem WordAdmissible.isConstant_of_repeat {w : ι → I → β} (h : WordAdmissible w)
    {i j : ι} (hne : i ≠ j) (hw : w i = w j) : IsConstant w := by
  intro a b
  funext c
  rcases h c with hc | hc
  · exact hc a b
  · exact (hne (hc (congrFun hw c))).elim

theorem WordAdmissible.injective_of_not_isConstant {w : ι → I → β}
    (h : WordAdmissible w) (hn : ¬ IsConstant w) : Function.Injective w := by
  intro i j heq
  by_contra hne
  exact hn (h.isConstant_of_repeat hne heq)

theorem hasSunflower_of_indexed [DecidableEq α] {r : ℕ} {F : Finset (Finset α)}
    {w : Fin r → Finset α} (hmem : ∀ i, w i ∈ F) (hinj : Function.Injective w)
    {K : Finset α} (hcore : ∀ i j, i ≠ j → w i ∩ w j = K) : HasSunflower r F := by
  let e : Fin r ↪ Finset α := ⟨w, hinj⟩
  refine ⟨Finset.univ.map e, ?_, by simp, K, ?_⟩
  · intro A hA
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hA
    exact hmem i
  · intro A hA B hB hne
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hA
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hB
    exact hcore i j (fun heq => hne (congrArg e heq))

/-- A zero-uniform family of distinct finite sets has at most one member. -/
theorem zero_uniform_card_le_one {F : Finset (Finset α)} (hF : ∀ A ∈ F, A.card = 0) :
    F.card ≤ 1 :=
  Finset.card_le_one.mpr fun A hA B hB =>
    (Finset.card_eq_zero.mp (hF A hA)).trans (Finset.card_eq_zero.mp (hF B hB)).symm

end Sunflower
end Combinatorics
end OAI
end

section
-- module Solutions.OAIQ552.Sunflower_Binary
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Pair names for the binary equality filter

For a nonzero direction, eliminate one pivot coordinate by adding a multiple of the
direction. Deleting this coordinate then names the coset of the two-element subgroup.
-/

namespace OAI
namespace Combinatorics
namespace Sunflower
namespace Binary

theorem pairName_eq_iff {b : ℕ} (p : Direction (b + 1)) (x y : Word (b + 1)) :
    pairName p x = pairName p y ↔ x = y ∨ p.val = x + y := by
  constructor
  · intro he
    have hn (i) : x i + x (pivot p) * p.val i = y i + y (pivot p) * p.val i := by
      rcases (pivot p).eq_self_or_eq_succAbove i with rfl | ⟨j, rfl⟩
      · rw [pivot_bit]
        exact (show ∀ a b : ZMod 2, a + a * 1 = b + b * 1 by decide) _ _
      · exact congrFun he j
    by_cases hs : x (pivot p) = y (pivot p)
    · exact Or.inl (funext fun i => add_right_cancel ((hs ▸ hn i) : _))
    · exact Or.inr (funext fun i =>
        (show ∀ a b c d e : ZMod 2, a ≠ b → c + a * e = d + b * e → e = c + d by decide)
          _ _ _ _ _ hs (hn i))
  · rintro (rfl | he)
    · rfl
    · have hp : 1 = x (pivot p) + y (pivot p) := (pivot_bit p).symm.trans (congrFun he _)
      funext i
      simp only [pairName, he, Pi.add_apply]
      exact (show ∀ a b c d : ZMod 2, 1 = a + b →
        c + a * (c + d) = d + b * (c + d) by decide) _ _ _ _ hp

end Binary
end Sunflower
end Combinatorics
end OAI
end

section
-- module Solutions.OAIQ552.Sunflower_BroadcastCode
attribute [-instance] _root_.OAI.Combinatorics.Sunflower.Binary.instNonemptyDirectionHAddNatOfNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite codes for broadcasting a common label -/

namespace OAI
namespace Combinatorics
namespace Sunflower

namespace BroadcastCode

private theorem exists_constant_embedding {α β : Type*} [Fintype α] [Fintype β]
    [Nonempty β] {N : ℕ} (f : α → β)
    (h : Fintype.card β * N ≤ Fintype.card α) :
    ∃ e : Fin N ↪ α, ∀ x y, f (e x) = f (e y) := by
  classical
  obtain ⟨v, hv⟩ := Fintype.exists_le_card_fiber_of_mul_le_card f h
  obtain ⟨e, he⟩ := Function.Embedding.exists_of_card_le_finset
    (α := Fin N) (by simpa using hv)
  have hf (x : Fin N) : f (e x) = v := by
    simpa using he (Set.mem_range_self x)
  exact ⟨e, fun x y => (hf x).trans (hf y).symm⟩

private theorem dot_le {m q : ℕ} (a b : Fin m → Fin q) :
    dot a b ≤ m * (q - 1) ^ 2 := by
  have hab (j : Fin m) : (a j : ℕ) * (b j : ℕ) ≤ (q - 1) ^ 2 := by
    have ha := (a j).isLt
    have hb := (b j).isLt
    rw [pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  calc
    _ ≤ ∑ _j : Fin m, (q - 1) ^ 2 := Finset.sum_le_sum fun j _ => hab j
    _ = _ := by simp

/-- Squared norms and inner products take at most `1 + m * (q-1)^2`
values each. The product bound guarantees enough labels even when both are
prescribed by a common fiber. -/
theorem nonempty_of_card {m q N : ℕ}
    (h : (1 + m * (q - 1) ^ 2) ^ 2 * N ≤ q ^ m) :
    Nonempty (BroadcastCode m q N) := by
  let B := 1 + m * (q - 1) ^ 2
  have hB : 0 < B := by dsimp [B]; omega
  let : NeZero B := ⟨Nat.ne_of_gt hB⟩
  let val (a b : Fin m → Fin q) : Fin B := ⟨dot a b, by
    have := dot_le a b
    dsimp [B]
    omega⟩
  let radius (b : Fin m → Fin q) := val b b
  have h₂ : Fintype.card (Fin B × Fin B) * N ≤ Fintype.card (Fin m → Fin q) := by
    simpa [B, pow_two] using h
  obtain ⟨H, hH⟩ := exists_constant_embedding
    (fun b : Fin m → Fin q => (radius b, radius b)) h₂
  have hV (x : Fin N) := exists_constant_embedding
    (fun b : Fin m → Fin q => (radius b, val (H x) b)) h₂
  choose V hV using hV
  refine ⟨⟨H, V, ?_, ?_, ?_⟩⟩
  · intro x y
    simpa [radius, val, dot, pow_two] using
      congrArg (fun z : Fin B × Fin B => z.1.val) (hH x y)
  · intro x y z
    simpa [radius, val, dot, pow_two] using
      congrArg (fun p : Fin B × Fin B => p.1.val) (hV x y z)
  · intro x y z
    exact congrArg (fun p : Fin B × Fin B => p.2.val) (hV x y z)

end BroadcastCode
end Sunflower
end Combinatorics
end OAI
end

section
-- module Solutions.OAIQ552.Sunflower_BroadcastParameters
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Parameter bounds for broadcasting a shared label

For the qualitative sunflower theorem, the broadcast slope may exceed one by
any prescribed positive amount.  Fix the box dimension `h + 6` in advance,
then increase its side length with the number of bits.  This gives slope
`1 + 6 / h` with an additive constant independent of the alphabet.
-/

namespace OAI
namespace Combinatorics
namespace Sunflower
namespace BroadcastParameters

theorem modulus_pos (h b sites : ℕ) : 0 < modulus h b sites := by
  unfold modulus
  positivity

theorem side_pos (h b : ℕ) : 0 < side h b := by
  unfold side
  positivity

theorem modulus_pow_dim (h b sites : ℕ) :
    modulus h b sites ^ dim h = 2 ^ bits h b sites := by
  rw [modulus, bits, pow_mul]

theorem no_wrap (h b sites : ℕ) :
    sites * (side h b - 1) < modulus h b sites := by
  rw [modulus, pow_add, mul_comm (2 ^ depth h b)]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.sub_le (side h b) 1))
    (Nat.mul_lt_mul_of_pos_right (Nat.lt_two_pow_self (n := sites)) (side_pos h b))

private theorem box_bucket_bound (h b : ℕ) :
    1 + dim h * (side h b - 1)^2 ≤ (side h b)^3 := by
  let m := dim h
  let q := side h b
  have hmq : m + 1 ≤ q := by
    have hmd : m ≤ depth h b :=
      (Nat.le_add_left m (b / h)).trans (Nat.le_add_right _ 2)
    have hd := Nat.lt_two_pow_self (n := depth h b)
    exact Nat.succ_le_of_lt (lt_of_le_of_lt hmd hd)
  have hq : 0 < q := side_pos h b
  have sq : 1 ≤ q^2 := Nat.succ_le_of_lt (pow_pos hq 2)
  calc
    1 + m * (q - 1)^2 ≤ q^2 + m * q^2 := by
      gcongr
      exact Nat.sub_le _ _
    _ = (m + 1) * q^2 := by ring
    _ ≤ q * q^2 := Nat.mul_le_mul_right _ hmq
    _ = q^3 := by ring

theorem code_capacity {h : ℕ} (hh : 0 < h) (b : ℕ) :
    (1 + dim h * (side h b - 1)^2)^2 * 2^b ≤ side h b ^ dim h := by
  have hb : b ≤ depth h b * h := by
    have hr := Nat.mod_lt b hh
    have hdiv := Nat.div_add_mod b h
    unfold depth
    rw [Nat.add_mul, Nat.add_mul, mul_comm (b / h)]
    omega
  have hcap : 2^b ≤ side h b ^ h := by
    rw [side, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) hb
  calc
    _ ≤ ((side h b)^3)^2 * side h b ^ h := by
      gcongr
      exact box_bucket_bound h b
    _ = side h b ^ (h + 6) := by rw [← pow_mul, pow_add, mul_comm]

/-- A size bound on the exponent of the diagonal resource. The overhead is
independent of the bit length once the slope parameter and sites are fixed. -/
theorem bits_le {h : ℕ} (hh : 0 < h) (b sites : ℕ) :
    (bits h b sites : ℝ) ≤ (1 + 6 / (h : ℝ)) * b +
      (dim h : ℝ) * ((dim h : ℝ) + 2 + sites) := by
  have hh' : (h : ℝ) ≠ 0 := by exact_mod_cast hh.ne'
  have hdiv : ((b / h : ℕ) : ℝ) ≤ b / h := Nat.cast_div_le
  unfold bits depth
  push_cast
  calc
    _ ≤ ((b : ℝ) / h + dim h + 2 + sites) * dim h := by gcongr
    _ = _ := by
      unfold dim
      push_cast
      field_simp
      ring

end BroadcastParameters
end Sunflower
end Combinatorics
end OAI
end

section
-- module Solutions.OAIQ552.Sunflower_Tensor
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Coefficient calculus for simultaneous local maps

A local matrix is indexed by its output basis followed by its input basis.
The coefficient formulas retain the matrices, which allows each site to choose
its matrix as a function of a control.
-/

open scoped BigOperators Classical
open OAI.LinearAlgebra.SpectralBooks
open OAI.LinearAlgebra.SpectralBooks.SiteTensor

namespace OAI
namespace Combinatorics
namespace Sunflower

noncomputable section

variable {S K : Type*} [Fintype S]
variable {A B C D : S → Type*}

/-- Expand a tensor given as a sum of coordinate basis tensors before applying local matrices. -/
theorem contract_basisTensor [CommSemiring K] [∀ i, Fintype (A i)]
    {L : Type*} [Fintype L] (M : ∀ i, B i → A i → K) (f : L → ∀ i, A i) (x : ∀ i, B i) :
    contract M (Crossing.basisTensor f) x =
      ∑ l, ∏ i, M i (x i) (f l i) := by
  unfold contract Crossing.basisTensor
  simp_rw [Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

/-- A common label is summed once, also when only a subset of the sites holds it. -/
theorem contract_maskDiagonal [Field K] (P : Finset S) (L : Type) [Fintype L]
    (M : ∀ i, B i → (Raw.maskDiagonal K P L).Leg i → K) (x : ∀ i, B i) :
    contract M (Raw.maskDiagonal K P L).coeff x =
      ∑ l : L, ∏ i, M i (x i) (fun _ => l) :=
  contract_basisTensor M (fun (l : L) _ _ => l) x

/-- Independent resources transform under the Kronecker products of their local matrices. -/
theorem contract_mul [CommSemiring K] [∀ i, Fintype (A i)] [∀ i, Fintype (C i)]
    (M : ∀ i, B i → A i → K) (N : ∀ i, D i → C i → K)
    (T : (∀ i, A i) → K) (U : (∀ i, C i) → K) (x : ∀ i, B i × D i) :
    contract (fun i (v : B i × D i) (a : A i × C i) => M i v.1 a.1 * N i v.2 a.2)
        (fun a => T (fun i => (a i).1) * U (fun i => (a i).2)) x =
      contract M T (fun i => (x i).1) * contract N U (fun i => (x i).2) := by
  unfold contract
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow S A C) _ _ fun a => ?_
  simp only [Finset.prod_mul_distrib]
  ac_rfl

/-- Map each diagonal block into the same target and add its image. -/
theorem contract_addBlocks [CommSemiring K] [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    (M : ∀ i, C i → A i → K) (N : ∀ i, C i → B i → K)
    (T : (∀ i, A i) → K) (U : (∀ i, B i) → K) :
    contract (fun i c => Sum.elim (M i c) (N i c)) (sumCoeff T U) =
      contract M T + contract N U := by
  funext x
  simp only [contract, sumCoeff, add_mul, Finset.sum_add_distrib, sum_pushCoeff_mul,
    Pi.add_apply, Sum.elim_inl, Sum.elim_inr]

/-- Multiplying a single site's matrix by a scalar scales the output. -/
theorem contract_scaleAt [CommSemiring K] [∀ i, Fintype (A i)]
    (j : S) (z : K) (M : ∀ i, B i → A i → K) (T : (∀ i, A i) → K) (x : ∀ i, B i) :
    contract (fun i b a => (if i = j then z else 1) * M i b a) T x = z * contract M T x := by
  simp only [contract, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ,
    ite_true, if_true, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ac_rfl

/-- Subtract the second block by changing the sign at one site. -/
theorem contract_subBlocks [CommRing K] [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    (j : S) (M : ∀ i, C i → A i → K) (N : ∀ i, C i → B i → K)
    (T : (∀ i, A i) → K) (U : (∀ i, B i) → K) (x : ∀ i, C i) :
    contract (fun i c => Sum.elim (M i c) (fun b => (if i = j then -1 else 1) * N i c b))
        (sumCoeff T U) x =
      contract M T x - contract N U x := by
  rw [contract_addBlocks, Pi.add_apply, contract_scaleAt]
  ring

end

end Sunflower
end Combinatorics
end OAI
end

section
-- module Solutions.OAIQ552.Sunflower_Control
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! A local matrix may be chosen by a symbol at the same site. A symbol carried
as a basis index can itself select such a matrix while being retained. -/

open scoped BigOperators Classical
open OAI.LinearAlgebra.SpectralBooks.SiteTensor

namespace OAI
namespace Combinatorics
namespace Sunflower
namespace Control

noncomputable section

variable {I : Type*} {C D A B E : I → Type*}

/-- Only the selected rows influence an output coefficient. -/
theorem eval_congr_at [Fintype I] [∀ i, Fintype (A i)]
    {M : Map C A B} {N : Map D A B} {c : ∀ i, C i} {d : ∀ i, D i}
    (X : (∀ i, A i) → ℂ) {b : ∀ i, B i}
    (h : ∀ i a, M i (c i) (b i) a = N i (d i) (b i) a) :
    eval M c X b = eval N d X b := by
  simp only [eval, contract, h]

/-- A block diagonal matrix acts on each slice with precisely its own controls.
The input tensor may correlate the retained labels with the auxiliary indices. -/
theorem eval_retainMap [Fintype I] [∀ i, Fintype (A i)] [∀ i, Fintype (C i)]
    (M : Map (fun i => D i × C i) A B) (d : ∀ i, D i)
    (X : (∀ i, C i × A i) → ℂ) (y : ∀ i, C i × B i) :
    eval (retainMap M) d X y =
      eval M (fun i => (d i, (y i).1))
        (fun a => X (fun i => ((y i).1, a i))) (fun i => (y i).2) := by
  classical
  change (∑ x, X x * ∏ i, (if (x i).1 = (y i).1 then M i (d i, (y i).1) (y i).2 (x i).2 else 0)) = _
  let e := Equiv.arrowProdEquivProdArrow I C A
  calc
    _ = ∑ p : (∀ i, C i) × (∀ i, A i),
        X (fun i => (p.1 i,p.2 i)) *
          ∏ i, (if p.1 i = (y i).1 then M i (d i,(y i).1) (y i).2 (p.2 i) else 0) :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = _ := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp_rw [Fintype.prod_ite_zero, ← funext_iff, mul_ite, mul_zero]
      simp [eval, contract]

theorem eval_prodMap [Fintype I] {A' B' : I → Type*}
    [∀ i, Fintype (A i)] [∀ i, Fintype (A' i)]
    (M : Map C A B) (N : Map C A' B') (c : ∀ i, C i)
    (X : (∀ i, A i) → ℂ) (Y : (∀ i, A' i) → ℂ) (b : ∀ i, B i × B' i) :
    eval (prodMap M N) c (fun a => X (fun i => (a i).1) * Y (fun i => (a i).2)) b =
      eval M c X (fun i => (b i).1) * eval N c Y (fun i => (b i).2) :=
  contract_mul (fun i => M i (c i)) (fun i => N i (c i)) X Y b

theorem eval_diffMap [Fintype I] {A' : I → Type*}
    [∀ i, Fintype (A i)] [∀ i, Fintype (A' i)]
    (j : I) (M : Map C A B) (N : Map C A' B) (c : ∀ i, C i)
    (X : (∀ i, A i) → ℂ) (Y : (∀ i, A' i) → ℂ) (b : ∀ i, B i) :
    eval (diffMap j M N) c (sumCoeff X Y) b = eval M c X b - eval N c Y b :=
  contract_subBlocks j (fun i => M i (c i)) (fun i => N i (c i)) X Y b

end
end Control
end Sunflower
end Combinatorics
end OAI
end

section
-- module Solutions.OAIQ552.Sunflower_Fourier
attribute [-simp] _root_.OAI.Combinatorics.Sunflower.spectralValue_add _root_.OAI.Combinatorics.Sunflower.spectralValue_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Character matrices for a shared-label resource

A mask diagonal with the character group as labels implements a zero-sum
constraint. Each matrix can depend on a local control and a local output index.
-/

namespace OAI
namespace Combinatorics
namespace Sunflower

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped BigOperators Classical

noncomputable section

variable {I : Type*} [Fintype I]

/-- Contracting matrices with a partial diagonal only sums over its shared label. -/
theorem maskDiagonal_apply {α : Type} [Fintype α] (K : Finset I)
    (M : ∀ i, MaskLeg K α i → ℂ) :
    (∑ a : ∀ i, (Raw.maskDiagonal ℂ K α).Leg i,
      (Raw.maskDiagonal ℂ K α).coeff a * ∏ i, M i (a i)) =
      ∑ t : α, ∏ i, M i (fun _ ↦ t) :=
  contract_maskDiagonal (K := ℂ) (B := fun _ ↦ Unit) K α (fun i _ ↦ M i) (fun _ ↦ ())

variable {Γ : Type} [AddCommGroup Γ] [Fintype Γ] {C B : I → Type*}

omit [Fintype Γ] in
private theorem char_sum {ι : Type*} (s : Finset ι) (f : ι → Γ) (χ : AddChar Γ ℂ) :
    χ (∑ i ∈ s, f i) = ∏ i ∈ s, χ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi, AddChar.map_add_eq_mul, ih]

/-- Fourier contraction implements the indicator that the sum of the local
contributions in the mask vanishes. -/
theorem fourierMatrix_apply (K : Finset I) (i₀ : I) (phase : ∀ i, C i → B i → Γ)
    (c : ∀ i, C i) (x : ∀ i, B i) :
    (∑ a : ∀ i, (Raw.maskDiagonal ℂ K (AddChar Γ ℂ)).Leg i,
      (Raw.maskDiagonal ℂ K (AddChar Γ ℂ)).coeff a *
        ∏ i, fourierMatrix K i₀ phase i (c i) (x i) (a i)) =
      if (∑ i ∈ K, phase i (c i) (x i)) = 0 then (1 : ℂ) else 0 := by
  classical
  rw [maskDiagonal_apply]
  have hterm (χ : AddChar Γ ℂ) :
      (∏ i, fourierMatrix K i₀ phase i (c i) (x i) (fun _ ↦ χ)) =
        (Fintype.card Γ : ℂ)⁻¹ * χ (∑ i ∈ K, phase i (c i) (x i)) := by
    simp only [fourierMatrix, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ,
      ite_true, if_true, char_sum]
    congr 1
    simp [Finset.prod_ite_mem, Finset.univ_inter]
  simp_rw [hterm]
  rw [← Finset.mul_sum, AddChar.sum_apply_eq_ite]
  split_ifs <;> simp [Fintype.card_ne_zero]

/-- The controlled-map form used for composing the zero-sum predicate with
other restrictions. -/
theorem eval_fourierMatrix (K : Finset I) (i₀ : I) (phase : ∀ i, C i → B i → Γ)
    (c : ∀ i, C i) (x : ∀ i, B i) :
    @Control.eval I C (Raw.maskDiagonal ℂ K (AddChar Γ ℂ)).Leg B _
        (Raw.maskDiagonal ℂ K (AddChar Γ ℂ)).finiteLeg
        (fourierMatrix K i₀ phase) c (Raw.maskDiagonal ℂ K (AddChar Γ ℂ)).coeff x =
      if (∑ i ∈ K, phase i (c i) (x i)) = 0 then (1 : ℂ) else 0 :=
  fourierMatrix_apply K i₀ phase c x

end

end Sunflower
end Combinatorics
end OAI
end

section
-- module Solutions.OAIQ552.Sunflower_Prices
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Diagonal prices and the equality-filter cost recurrence -/

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor

namespace OAI
namespace Combinatorics
namespace Sunflower

noncomputable section

variable {I F : Type*} [Fintype I] [Nonempty I] [Field F]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I F → _ → Prop))

/-- Naming the labels by any finite nonempty alphabet preserves the price formula. -/
theorem rawLogPrice_maskDiagonal_card (c : ℝ) (S : Finset I) (hS : S.Nonempty)
    (α : Type) [Fintype α] [Nonempty α] :
    rawLogPrice φ c (Raw.maskDiagonal F S α) =
      maskDiagonalPrice φ c S * Real.logb 2 (Fintype.card α) := by
  classical
  have he := ofRaw_maskDiagonal_equiv (K := F) S hS (Fintype.equivFin α)
  calc
    _ = rawLogPrice φ c (Raw.maskDiagonal F S (Fin (Fintype.card α))) :=
      congrArg (fun z ↦ c * Real.logb 2 (φ.val z : ℝ)) he
    _ = _ := rawLogPrice_maskDiagonal φ c S hS Fintype.card_pos

/-- The value before taking logarithms, for an arbitrary finite alphabet. -/
theorem spectralValue_maskDiagonal_card (S : Finset I) (hS : S.Nonempty)
    (α : Type) [Fintype α] [Nonempty α] :
    (φ.val (ofRaw (Raw.maskDiagonal F S α)) : ℝ) =
      (Fintype.card α : ℝ) ^ maskDiagonalPrice φ 1 S := by
  classical
  have hp : 0 < (φ.val (ofRaw (Raw.maskDiagonal F S α)) : ℝ) := by
    exact_mod_cast zero_lt_one.trans_le
      (one_le_raw_spectralValue φ _ (Raw.maskDiagonal_ne_zero S hS α))
  have hc : 0 < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos
  apply (Real.strictMonoOn_logb (by norm_num : (1 : ℝ) < 2)).injOn hp
    (Real.rpow_pos_of_pos hc _)
  rw [Real.logb_rpow_eq_mul_logb_of_pos hc]
  simpa only [rawLogPrice, one_mul] using rawLogPrice_maskDiagonal_card φ 1 S hS α

/-- The full support costs one unit per shared bit at every normalized point. -/
@[simp] theorem maskDiagonalPrice_univ (c : ℝ) :
    maskDiagonalPrice φ c (Finset.univ : Finset I) = c := by
  have hv := map_natCast (normalizedSpectrum.toRingHom φ) 2
  change φ.val (2 : TensorClass.{0} I F) = 2 at hv
  simp [maskDiagonalPrice, rawLogPrice, ofRaw_maskDiagonal_univ, hv]

theorem maskDiagonalPrice_le_one (S : Finset I) : maskDiagonalPrice φ 1 S ≤ 1 := by
  classical
  simpa only [maskDiagonalPrice_univ] using
    maskDiagonalPrice_mono φ (zero_le_one : (0 : ℝ) ≤ 1) (Finset.subset_univ S)

theorem spectralValue_pos {X : Raw.{0} I F} (h : X.coeff ≠ 0) : 0 < spectralValue φ X := by
  exact_mod_cast zero_lt_one.trans_le (one_le_raw_spectralValue φ X h)

/-- The exact ratio recurrence for one equality-filter step, with `D` the
diagonal bearing the nonzero matching index. The direct sum is taken on the
whole set of sites, so the denominator retains the ambient price of `D`. -/
theorem spectralRatio_filter_step (R Q U V D : Raw.{0} I F)
    (hQ : Q.coeff ≠ 0) (hV : V.coeff ≠ 0) (hD : D.coeff ≠ 0) :
    spectralValue φ ((R.mul (V.mul D)).add (Q.mul U)) /
        spectralValue φ (Q.mul (V.mul D)) =
      spectralValue φ R / spectralValue φ Q +
        spectralValue φ U / (spectralValue φ V * spectralValue φ D) := by
  simp only [spectralValue_add, spectralValue_mul]
  field_simp [(spectralValue_pos φ hQ).ne', (spectralValue_pos φ hV).ne',
    (spectralValue_pos φ hD).ne']

end
end Sunflower
end Combinatorics
end OAI
end

section
-- module Solutions.OAIQ552.Sunflower_Rigidity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Rigidity of the integer relation used to broadcast a shared label. -/
namespace OAI
namespace Combinatorics
namespace Sunflower

open Finset

private theorem sphere_rigidity_int {D Z : Type*} [Fintype D] [Fintype Z]
    (u : D → ℤ) (w : Z → D → ℤ)
    (hn : ∀ z, ∑ i, (w z i)^2 = ∑ i, (u i)^2)
    (hd : ∑ z, ∑ i, u i * w z i = Fintype.card Z * ∑ i, (u i)^2) :
    ∀ z, w z = u := by
  classical
  have hdist (z : Z) :
      ∑ i, (w z i - u i)^2 = 2 * ((∑ i, (u i)^2) - ∑ i, u i * w z i) := by
    calc
      _ = ∑ i, ((w z i)^2 + (u i)^2 - 2 * (u i * w z i)) :=
        sum_congr rfl fun i _ => by ring
      _ = _ := by rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, hn]; ring
  have hz : ∑ z, ∑ i, (w z i - u i)^2 = 0 := by
    simp_rw [hdist]
    rw [← mul_sum, sum_sub_distrib, hd, sum_const, card_univ, nsmul_eq_mul]
    ring
  intro z
  have hz' := (sum_eq_zero_iff_of_nonneg (fun z _ => sum_nonneg
    fun i _ => sq_nonneg (w z i - u i))).mp hz z (mem_univ _)
  funext i
  have hi := (sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (w z i - u i))).mp
    hz' i (mem_univ _)
  exact sub_eq_zero.mp ((sq_eq_zero_iff).mp hi)

private theorem sphere_rigidity {D Z : Type*} [Fintype D] [Fintype Z]
    (u : D → ℕ) (w : Z → D → ℕ)
    (hn : ∀ z, ∑ i, (w z i)^2 = ∑ i, (u i)^2)
    (hd : ∑ z, ∑ i, u i * w z i = Fintype.card Z * ∑ i, (u i)^2) :
    ∀ z, w z = u := by
  classical
  have he := sphere_rigidity_int (fun i => (u i : ℤ)) (fun z i => (w z i : ℤ))
    (fun z => by exact_mod_cast hn z) (by exact_mod_cast hd)
  intro z
  funext i
  exact_mod_cast congrFun (he z) i

private theorem dot_sum {D Z : Type*} [Fintype D] [Fintype Z]
    (u : D → ℕ) (w : Z → D → ℕ) :
    ∑ i, u i * (∑ z, w z i) = ∑ z, ∑ i, u i * w z i := by
  simp_rw [mul_sum]
  exact sum_comm

private theorem dot_multiple {D : Type*} [Fintype D]
    (u v : D → ℕ) (c : ℕ) :
    ∑ i, u i * (c * v i) = c * ∑ i, u i * v i := by
  rw [mul_sum]
  exact sum_congr rfl fun i _ => Nat.mul_left_comm _ _ _

/-- On a common sphere for targets and a common spherical slice for sources,
the integer broadcast relation picks out the desired diagonal exactly.
The distinguished source has value `v₀` and the other sources are indexed by `J`. -/
theorem broadcast_relation_iff {D Z J : Type*} [Fintype D] [Fintype Z] [Fintype J]
    (u v₀ : D → ℕ) (g : Z → D → ℕ) (v : J → D → ℕ)
    (hg : ∀ z, ∑ i, (g z i)^2 = ∑ i, (u i)^2)
    (hv : ∀ j, ∑ i, (v j i)^2 = ∑ i, (v₀ i)^2)
    (huv : ∀ j, ∑ i, u i * v j i = ∑ i, u i * v₀ i) :
    (∀ i, (∑ z, g z i) + Fintype.card J * v₀ i = Fintype.card Z * u i + ∑ j, v j i) ↔
      (∀ z, g z = u) ∧ ∀ j, v j = v₀ := by
  classical
  constructor
  · intro h
    have hpair := sum_congr (s₁ := (univ : Finset D)) rfl
      (fun i _ => congrArg (u i * ·) (h i))
    simp only [Nat.mul_add, sum_add_distrib, dot_sum, dot_multiple] at hpair
    simp_rw [huv] at hpair
    simp only [sum_const, card_univ, nsmul_eq_mul] at hpair
    have htarget : ∀ z, g z = u := by
      apply sphere_rigidity u g hg
      simpa only [sq, Nat.cast_id, Nat.add_right_cancel_iff] using hpair
    have hsource (i : D) : (∑ j, v j i) = Fintype.card J * v₀ i := by
      simpa only [htarget, sum_const, card_univ, nsmul_eq_mul, Nat.cast_id, Nat.add_left_cancel_iff]
        using (h i).symm
    refine ⟨htarget, sphere_rigidity v₀ v hv ?_⟩
    simp_rw [sq]
    rw [← dot_sum, ← dot_multiple]
    simp_rw [hsource]
  · rintro ⟨ht, hs⟩ i
    simp [ht, hs]

private theorem sum_box_le {q : ℕ} {I : Type*} [Fintype I] (f : I → ℕ) (hf : ∀ x, f x ≤ q - 1) :
    ∑ x, f x ≤ Fintype.card I * (q - 1) := by
  simpa [nsmul_eq_mul] using sum_le_sum (s := (univ : Finset I))
    (g := fun _ => q - 1) (fun x _ => hf x)

/-- The same test inside a product of cyclic groups. The modulus exceeds
both sides of the coordinatewise integer equation. -/
theorem broadcast_mod_relation_iff {D Z J : Type*} [Fintype D] [Fintype Z] [Fintype J]
    {q L : ℕ} (hL : (Fintype.card Z + Fintype.card J) * (q - 1) < L)
    (u v₀ : D → ℕ) (g : Z → D → ℕ) (v : J → D → ℕ)
    (bu : ∀ i, u i ≤ q - 1) (bv₀ : ∀ i, v₀ i ≤ q - 1)
    (bg : ∀ z i, g z i ≤ q - 1) (bv : ∀ j i, v j i ≤ q - 1)
    (hg : ∀ z, ∑ i, (g z i)^2 = ∑ i, (u i)^2)
    (hv : ∀ j, ∑ i, (v j i)^2 = ∑ i, (v₀ i)^2)
    (huv : ∀ j, ∑ i, u i * v j i = ∑ i, u i * v₀ i) :
    ((∑ z, fun i => (g z i : ZMod L)) + Fintype.card J • (fun i => (v₀ i : ZMod L)) =
       Fintype.card Z • (fun i => (u i : ZMod L)) + ∑ j, fun i => (v j i : ZMod L)) ↔
      (∀ z, g z = u) ∧ ∀ j, v j = v₀ := by
  classical
  rw [← broadcast_relation_iff u v₀ g v hg hv huv]
  rw [add_mul] at hL
  constructor
  · intro h i
    have h₁ := lt_of_le_of_lt (Nat.add_le_add (sum_box_le (g · i) (bg · i))
      (Nat.mul_le_mul_left _ (bv₀ i))) hL
    have h₂ := lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul_left _ (bu i))
      (sum_box_le (v · i) (bv · i))) hL
    have e : (((∑ z, g z i) + Fintype.card J * v₀ i : ℕ) : ZMod L) =
        ((Fintype.card Z * u i + ∑ j, v j i : ℕ) : ZMod L) := by
      simpa only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, nsmul_eq_mul,
        Pi.mul_apply, Pi.natCast_apply, Nat.cast_mul, Nat.cast_add, Nat.cast_sum] using congrFun h i
    simpa only [ZMod.val_natCast_of_lt h₁, ZMod.val_natCast_of_lt h₂] using
      congrArg ZMod.val e
  · intro h
    funext i
    simpa only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, nsmul_eq_mul,
      Pi.mul_apply, Pi.natCast_apply, Nat.cast_mul, Nat.cast_add, Nat.cast_sum] using
      congrArg (Nat.cast (R := ZMod L)) (h i)

end Sunflower
end Combinatorics
end OAI
end

section
-- module Solutions.OAIQ552.Sunflower_Broadcast
attribute [-instance] _root_.OAI.Combinatorics.Sunflower.Binary.instNonemptyDirectionHAddNatOfNat _root_.OAI.Combinatorics.Sunflower.Placement.instNontrivialSiteQ552
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Controlled broadcasting by character orthogonality -/

namespace OAI
namespace Combinatorics
namespace Sunflower

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped BigOperators Classical

noncomputable section

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]

omit [Fintype I] [Fintype A] in
private theorem sum_phase {Γ : Type} [AddCommGroup Γ] (P T : Finset I)
    (hPT : Disjoint P T) (s : I) (hs : s ∈ P)
    (H : A → Γ) (V : A → A → Γ) (a : A) (c : I → A)
    (hc : ∀ i ∈ P, c i = a) (y : ∀ i, MaskLeg P A i × MaskLeg T A i) :
    (∑ i ∈ P ∪ T, phase P T s H V i (c i) (y i)) = 0 ↔
      (∑ z : T, H ((y z).2 z.property)) + (P.erase s).card • V a ((y s).1 hs) =
        T.card • H a + ∑ j : P.erase s, V a ((y j).1 (Finset.mem_of_mem_erase j.property)) := by
  classical
  let f (i : I) := phase P T s H V i (c i) (y i)
  have hex : (∑ i ∈ P.erase s, f i) =
      -(∑ j : P.erase s, V a ((y j).1 (Finset.mem_of_mem_erase j.property))) := by
    rw [← Finset.sum_coe_sort, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have h := Finset.mem_erase.mp j.property
    simp [f, phase, h.1, h.2, hc j h.2]
  have htar : (∑ i ∈ T, f i) = ∑ z : T, H ((y z).2 z.property) := by
    rw [← Finset.sum_coe_sort]
    apply Finset.sum_congr rfl
    intro z _
    have hz : (z : I) ∉ P := fun hp => Finset.disjoint_left.mp hPT hp z.property
    simp [f, phase, hz, z.property]
  have hsrc : f s = (P.erase s).card • V a ((y s).1 hs) - T.card • H a := by
    simp [f, phase, hs, hc s hs]
  change (∑ i ∈ P ∪ T, f i) = 0 ↔ _
  rw [Finset.sum_union hPT, ← Finset.sum_erase_add P f hs, hex, hsrc, htar]
  constructor
  · intro h
    apply sub_eq_zero.mp
    convert h using 1 <;> first | (with_reducible_and_instances rfl) | (abel)
  · intro h
    convert sub_eq_zero.mpr h using 1 <;> first | (with_reducible_and_instances rfl) | (abel)

omit [Fintype I] [Fintype A] in
private theorem zero_sum_agrees {m q N L : ℕ} (d : BroadcastCode m q N) (e : A ≃ Fin N)
    (P T : Finset I) (hPT : Disjoint P T) (s : I) (hs : s ∈ P)
    (hL : (T.card + (P.erase s).card) * (q-1) < L)
    (a : A) (c : I → A) (hc : ∀ i ∈ P, c i = a)
    (y : ∀ i, MaskLeg P A i × MaskLeg T A i) :
    (∑ i ∈ P ∪ T, phase P T s
      (fun x j => ((d.H (e x) j : ℕ) : ZMod L))
      (fun x t j => ((d.V (e x) (e t) j : ℕ) : ZMod L)) i (c i) (y i)) = 0 ↔
      (∀ i (hi : i ∈ P), (y i).1 hi = (y s).1 hs) ∧
      ((fun i => (y i).2) = (fun _ _ => a)) := by
  classical
  rw [sum_phase P T hPT s hs _ _ a c hc]
  let h (x : A) (i : Fin m) : ℕ := d.H (e x) i
  let v (x : A) (i : Fin m) : ℕ := d.V (e a) (e x) i
  let idx (j : P.erase s) := (y j).1 (Finset.mem_of_mem_erase j.property)
  let tar (z : T) := (y z).2 z.property
  let t₀ := (y s).1 hs
  have hinj : Function.Injective h := by
    intro x z he
    exact e.injective (d.H.injective (funext fun i => Fin.ext (congrFun he i)))
  have vinj : Function.Injective v := by
    intro x z he
    exact e.injective ((d.V (e a)).injective (funext fun i => Fin.ext (congrFun he i)))
  have hb (x : Fin q) : x.val ≤ q - 1 := by have := x.isLt; omega
  have rel := broadcast_mod_relation_iff (D := Fin m) (Z := T) (J := P.erase s)
    (q := q) (L := L) (by simpa using hL) (h a) (v t₀)
    (fun z => h (tar z)) (fun j => v (idx j))
    (fun i => hb _) (fun i => hb _) (fun z i => hb _) (fun j i => hb _)
    (fun z => d.H_norm _ _) (fun j => d.V_norm _ _ _) (fun j => d.dot_eq _ _ _)
  simp only [Fintype.card_coe] at rel
  refine rel.trans ?_
  constructor
  · rintro ⟨ht,hp⟩
    constructor
    · intro i hi
      by_cases hsame : i = s
      · subst i; rfl
      · exact vinj (hp ⟨i, Finset.mem_erase.mpr ⟨hsame, hi⟩⟩)
    · funext i hi
      exact hinj (ht ⟨i, hi⟩)
  · rintro ⟨hp, ht⟩
    exact ⟨fun z => congrArg h (congrFun (congrFun ht z) z.property),
      fun j => congrArg v (hp j (Finset.mem_of_mem_erase j.property))⟩

private theorem broadcasts_code {m q N L : ℕ} [NeZero L]
    (d : BroadcastCode m q N) (e : A ≃ Fin N) (P T : Finset I) (hPT : Disjoint P T)
    (s : I) (hs : s ∈ P) (hL : (T.card + (P.erase s).card) * (q-1) < L) :
    Broadcasts P T A (Raw.maskDiagonal ℂ (P ∪ T) (AddChar (Fin m → ZMod L) ℂ))
      (Raw.maskDiagonal ℂ P A) := by
  classical
  let H (x : A) (j : Fin m) : ZMod L := (d.H (e x) j : ℕ)
  let V (x t : A) (j : Fin m) : ZMod L := (d.V (e x) (e t) j : ℕ)
  refine ⟨fourierMatrix (P ∪ T) s (phase P T s H V), ?_⟩
  intro a c hc y
  change ∀ i, MaskLeg P A i × MaskLeg T A i at y
  refine (eval_fourierMatrix (P ∪ T) s (phase P T s H V) c y).trans ?_
  rw [Raw.maskDiagonal_coeff_at (K := ℂ) P hs (fun i => (y i).1)]
  have hz : (∑ i ∈ P ∪ T, phase P T s H V i (c i) (y i)) = 0 ↔ _ :=
    zero_sum_agrees d e P T hPT s hs hL a c hc y
  rw [hz]
  split_ifs <;> simp_all

/-- On a shared control, broadcast its label to every target and recover a
fixed tensor at the sources. Increasing the fixed parameter h makes the excess
slope arbitrarily small, uniformly in b. -/
theorem exists_broadcast [Nonempty I] [Nonempty A]
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I ℂ → _ → Prop))
    (P T : Finset I) (hP : P.Nonempty) (_hT : T.Nonempty) (hPT : Disjoint P T)
    {h : ℕ} (hh : 0 < h) (b : ℕ) (hA : Fintype.card A = 2^b) :
    ∃ R Q : Raw.{0} I ℂ, R.coeff ≠ 0 ∧ Q.coeff ≠ 0 ∧ Broadcasts P T A R Q ∧
      rawLogPrice φ 1 R - rawLogPrice φ 1 Q ≤
        (maskDiagonalPrice φ 1 (P ∪ T) - maskDiagonalPrice φ 1 P + 6/(h:ℝ)) * b +
          broadcastOverhead (Fintype.card I) h := by
  classical
  obtain ⟨s, hs⟩ := hP
  let sites := Fintype.card I
  let L := BroadcastParameters.modulus h b sites
  let m := BroadcastParameters.dim h
  let q := BroadcastParameters.side h b
  let : NeZero L := ⟨(BroadcastParameters.modulus_pos _ _ _).ne'⟩
  obtain ⟨code⟩ := BroadcastCode.nonempty_of_card (BroadcastParameters.code_capacity hh b)
  let e : A ≃ Fin (2^b) := Fintype.equivOfCardEq (by simpa using hA)
  have hcard : T.card + (P.erase s).card ≤ sites := by
    have hle := (P ∪ T).card_le_univ
    rw [Finset.card_union_of_disjoint hPT] at hle
    have he := Finset.card_erase_le (s := P) (a := s)
    omega
  have hn : (T.card + (P.erase s).card) * (q-1) < L :=
    (Nat.mul_le_mul_right _ hcard).trans_lt (BroadcastParameters.no_wrap h b sites)
  let D := AddChar (Fin m → ZMod L) ℂ
  have hk : (P ∪ T).Nonempty := ⟨s, Finset.mem_union_left _ hs⟩
  refine ⟨Raw.maskDiagonal ℂ (P ∪ T) D, Raw.maskDiagonal ℂ P A,
    Raw.maskDiagonal_ne_zero _ hk _, Raw.maskDiagonal_ne_zero _ ⟨s,hs⟩ _,
    broadcasts_code code e P T hPT s hs hn, ?_⟩
  have dcard : Fintype.card D = 2 ^ BroadcastParameters.bits h b sites := by
    simp [D, AddChar.card_eq, ZMod.card, L, m, BroadcastParameters.modulus_pow_dim]
  rw [rawLogPrice_maskDiagonal_card φ 1 _ hk D,
    rawLogPrice_maskDiagonal_card φ 1 _ ⟨s, hs⟩ A, dcard, hA]
  push_cast
  simp only [Real.logb_pow, Real.logb_self_eq_one (by norm_num : 1 < (2:ℝ)), mul_one]
  have wpos := maskDiagonalPrice_nonneg φ (by norm_num : 0 ≤ (1:ℝ)) (P ∪ T)
  have wle := maskDiagonalPrice_le_one φ (P ∪ T)
  have hbits := BroadcastParameters.bits_le hh b sites
  change _ ≤ _ + broadcastOverhead sites h
  have costnn : 0 ≤ broadcastOverhead sites h := by unfold broadcastOverhead; positivity
  have hover : 0 ≤ 6 / (h : ℝ) * (b : ℝ) + broadcastOverhead sites h := by positivity
  have hu := mul_le_mul_of_nonneg_left hbits wpos
  have hv := mul_le_mul_of_nonneg_right wle hover
  unfold broadcastOverhead at *
  linarith only [hu, hv]

end
end Sunflower
end Combinatorics
end OAI
end

section
-- module Solutions.OAIQ552.Sunflower_ColorCount
attribute [-instance] _root_.OAI.Combinatorics.Sunflower.Binary.instNonemptyDirectionHAddNatOfNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Counting rainbow members of uniform set families -/

open Finset

namespace OAI
namespace Combinatorics
namespace Sunflower

/-- Fixing a bijection on a member of the family leaves all colors on its complement free. -/
private theorem card_good_colors {α : Type*} [DecidableEq α] {k : ℕ} (hk : 0 < k)
    (A U : Finset α) (hAU : A ⊆ U) (hA : A.card = k) :
    k.factorial * k ^ U.card ≤
      (univ.filter (fun f : U → Fin k =>
        Function.Bijective (fun x : A => extendColor hk U f x))).card * k ^ k := by
  classical
  let Good := fun f : U → Fin k => Function.Bijective (fun x : A => extendColor hk U f x)
  let join : (A ≃ Fin k) × ((U \ A : Finset α) → Fin k) → (U → Fin k) :=
    fun p u => if h : u.val ∈ A then p.1 ⟨u, h⟩
      else p.2 ⟨u, mem_sdiff.mpr ⟨u.property, h⟩⟩
  have hjoin (p) : Good (join p) := by
    change Function.Bijective (fun x : A => extendColor hk U (join p) x)
    convert p.1.bijective using 1
    all_goals try with_reducible_and_instances rfl
    funext x
    simp [extendColor, join, x.property, hAU x.property]
  have hinj : Function.Injective join := by
    intro p q h
    apply Prod.ext
    · apply Equiv.ext
      intro x
      have he := congrFun h (⟨x, hAU x.property⟩ : U)
      simpa [join, x.property] using he
    · funext x
      obtain ⟨hxU, hxA⟩ := mem_sdiff.mp x.property
      have he := congrFun h (⟨x, hxU⟩ : U)
      simpa [join, hxA] using he
  have hcount := Fintype.card_le_of_injective
    (fun p => (⟨join p, hjoin p⟩ : {f // Good f})) (fun _ _ h => hinj (congrArg Subtype.val h))
  have e : A ≃ Fin k := Fintype.equivFinOfCardEq (by simpa using hA)
  rw [Fintype.card_prod, Fintype.card_equiv e, Fintype.card_fun] at hcount
  simp only [Fintype.card_coe, hA, Fintype.card_fin] at hcount
  rw [Fintype.card_of_subtype (univ.filter Good) (by simp)] at hcount
  have hsum : (U \ A).card + k = U.card := hA ▸ card_sdiff_add_card_eq_card hAU
  calc
    k.factorial * k ^ U.card =
        (k.factorial * k ^ (U \ A).card) * k ^ k := by rw [← hsum, pow_add, mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_right _ hcount

/-- Some coloring retains at least the fraction `k! / k^k` of a finite uniform family. -/
theorem exists_rainbow_subfamily {α : Type*} {k : ℕ} (hk : 0 < k)
    (F : Finset (Finset α)) (hF : ∀ A ∈ F, A.card = k) :
    ∃ (c : α → Fin k) (G : Finset (Finset α)), G ⊆ F ∧
      (∀ A ∈ G, Function.Bijective (fun x : A => c x)) ∧
      F.card * k.factorial ≤ G.card * k ^ k := by
  classical
  let U : Finset α := F.biUnion id
  let Good := fun (c : U → Fin k) (A : Finset α) =>
    Function.Bijective (fun x : A => extendColor hk U c x)
  let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  obtain ⟨c, _, hc⟩ := (univ : Finset (U → Fin k)).exists_max_image
    (fun c => (F.filter (Good c)).card) univ_nonempty
  refine ⟨extendColor hk U c, F.filter (Good c), filter_subset _ _, ?_, ?_⟩
  · exact fun _ hA => (mem_filter.mp hA).2
  · have hcount (A) (hA : A ∈ F) := card_good_colors hk A U
        (subset_biUnion_of_mem id hA) (hF A hA)
    have hswap :
        ∑ A ∈ F, (univ.filter (fun c => Good c A)).card =
          ∑ f : U → Fin k, (F.filter (Good f)).card := by
      simp only [card_filter]
      rw [sum_comm]
    have allColors : Fintype.card (U → Fin k) = k ^ U.card := by
      simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    have htotal :
        F.card * (k.factorial * k ^ U.card) ≤
          (k ^ U.card * (F.filter (Good c)).card) * k ^ k := calc
      _ = ∑ _A ∈ F, k.factorial * k ^ U.card := by simp
      _ ≤ ∑ A ∈ F, (univ.filter (fun c => Good c A)).card * k ^ k :=
        sum_le_sum hcount
      _ = (∑ f : U → Fin k, (F.filter (Good f)).card) * k ^ k := by rw [← sum_mul, hswap]
      _ ≤ (∑ _f : U → Fin k, (F.filter (Good c)).card) * k ^ k :=
        Nat.mul_le_mul_right _ (sum_le_sum hc)
      _ = _ := by simp [allColors]
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < k ^ U.card from Nat.pow_pos hk)
    · simpa only [mul_left_comm, mul_assoc, mul_comm] using htotal

end Sunflower
end Combinatorics
end OAI
end

section
-- module Solutions.OAIQ552.Sunflower_Rules
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The two-anchor implication system -/

namespace OAI
namespace Combinatorics
namespace Sunflower

variable {G I α : Type*}

theorem Rule.not_holds_iff (q : Rule G) (f : G → α) :
    ¬ q.Holds f ↔ f q.left = f q.right ∧ f q.left ≠ f q.target := by
  classical
  simp [Rule.Holds]

theorem IsAnchorRule.distinct [Preorder G] {A B : G} {q : Rule G}
    (hq : IsAnchorRule A B q) (hAB : A ≠ B) :
    q.left ≠ q.right ∧ q.left ≠ q.target ∧ q.right ≠ q.target := by
  cases hq with
  | anchors i hiA hiB => exact ⟨hAB, hiA.symm, hiB.symm⟩
  | left i hiA hiB => exact ⟨hiA.symm, hAB, hiB⟩
  | right i hiA hiB => exact ⟨hiB.symm, hAB.symm, hiA⟩
  | satellites i j hiA _ hjA _ hij => exact ⟨ne_of_lt hij, hiA, hjA⟩

/-- With groups numbered by `Fin (n+2)`, the four geometric constructions
suffice to discharge a property of every rule. -/
theorem anchorRules_fin_cases {n : ℕ} {P : Rule (Fin (n + 2)) → Prop}
    (ab : ∀ i : Fin n, P ⟨0, 1, i.succ.succ⟩)
    (az : ∀ i : Fin n, P ⟨0, i.succ.succ, 1⟩)
    (bz : ∀ i : Fin n, P ⟨1, i.succ.succ, 0⟩)
    (zz : ∀ i j : Fin n, i < j → P ⟨i.succ.succ, j.succ.succ, 0⟩)
    {q : Rule (Fin (n + 2))} (hq : q ∈ anchorRules 0 1) : P q := by
  have satellite (i : Fin (n + 2)) (hi0 : i ≠ 0) (hi1 : i ≠ 1) :
      ∃ j : Fin n, j.succ.succ = i := by
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hi0
    have hj : j ≠ 0 := fun h => hi1 (h ▸ Fin.succ_zero_eq_one)
    obtain ⟨j', rfl⟩ := Fin.exists_succ_eq_of_ne_zero hj
    exact ⟨j', rfl⟩
  cases mem_anchorRules.mp hq with
  | anchors i hiA hiB =>
    obtain ⟨i, rfl⟩ := satellite i hiA hiB
    exact ab i
  | left i hiA hiB =>
    obtain ⟨i, rfl⟩ := satellite i hiA hiB
    exact az i
  | right i hiA hiB =>
    obtain ⟨i, rfl⟩ := satellite i hiA hiB
    exact bz i
  | satellites i j hiA hiB hjA hjB hij =>
    obtain ⟨i, rfl⟩ := satellite i hiA hiB
    obtain ⟨j, rfl⟩ := satellite j hjA hjB
    exact zz i j (by simpa using hij)

/-- For unequal anchor symbols, every remaining group has a symbol different from either
anchor, and the satellite-pair rules make these remaining symbols pairwise different. -/
theorem admissible_of_isAnchorRule [LinearOrder G] {A B : G} (f : G → α)
    (hr : ∀ q, IsAnchorRule A B q → q.Holds f) : Admissible f := by
  classical
  by_cases hab : f A = f B
  · left
    have hall (i : G) : f A = f i := by
      by_cases hiA : i = A
      · rw [hiA]
      by_cases hiB : i = B
      · simpa only [hiB] using hab
      exact hr _ (.anchors i hiA hiB) hab
    exact fun i j => (hall i).symm.trans (hall j)
  · right
    have left_ne {i : G} (hiA : i ≠ A) : f A ≠ f i := by
      by_cases hiB : i = B
      · simpa only [hiB] using hab
      exact fun h => hab (hr _ (.left i hiA hiB) h)
    have right_ne {i : G} (hiB : i ≠ B) : f B ≠ f i := by
      by_cases hiA : i = A
      · simpa only [hiA] using (Ne.symm hab)
      exact fun h => hab (hr _ (.right i hiA hiB) h).symm
    intro i j hij
    by_contra hne
    by_cases hiA : i = A
    · subst i
      exact left_ne (Ne.symm hne) hij
    by_cases hjA : j = A
    · subst j
      exact left_ne hne hij.symm
    by_cases hiB : i = B
    · subst i
      exact right_ne (Ne.symm hne) hij
    by_cases hjB : j = B
    · subst j
      exact right_ne hne hij.symm
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact left_ne hiA (hr _ (.satellites i j hiA hiB hjA hjB hlt) hij).symm
    · exact left_ne hjA (hr _ (.satellites j i hjA hjB hiA hiB hgt) hij.symm).symm

theorem admissible_of_anchorRules [Fintype G] [LinearOrder G] {A B : G} (_hAB : A ≠ B)
    (f : G → α) (h : ∀ q ∈ anchorRules A B, q.Holds f) : Admissible f :=
  admissible_of_isAnchorRule f fun q hq => h q (mem_anchorRules.mpr hq)

/-- A nonconstant assignment of words from a free family must violate some rule at some
coordinate. This gives the zero factor in the expansion of the controlled restriction. -/
theorem exists_violated_anchorRule {r : ℕ} {W : Finset (I → α)} (hfree : WordFree r W)
    {A B : Fin r} (hAB : A ≠ B) (w : Fin r → I → α) (hmem : ∀ i, w i ∈ W)
    (h : ¬ IsConstant w) :
    ∃ c q, q ∈ anchorRules A B ∧ ¬ q.Holds (fun i => w i c) := by
  classical
  by_contra hn
  apply h
  apply hfree w hmem
  intro c
  apply admissible_of_anchorRules hAB
  intro q hq
  by_contra hv
  exact hn ⟨c, q, hq, hv⟩

end Sunflower
end Combinatorics
end OAI
end

section
-- module Solutions.OAIQ552.Sunflower_Comparison
attribute [-simp] _root_.OAI.Combinatorics.Sunflower.maskDiagonalPrice_univ _root_.OAI.Combinatorics.Sunflower.spectralValue_add _root_.OAI.Combinatorics.Sunflower.spectralValue_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Comparing a word family with the full diagonal

The input word indices agree inside each group of sites. Keeping these
indices while applying the local tests leaves exactly the full diagonal.
-/

noncomputable section
open scoped Classical BigOperators
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor

namespace OAI
namespace Combinatorics
namespace Sunflower
namespace Comparison

variable {S G : Type*} [Fintype S]

theorem fiber_nonempty {group : S → G} (h : Function.Surjective group) (j : G) :
    (fiber group j).Nonempty := by
  obtain ⟨s, hs⟩ := h j
  exact ⟨s, mem_fiber.mpr hs⟩

omit [Fintype S] in
theorem groupTensor_ne_zero (group : S → G) (J : Finset G)
    (L : Type) [Fintype L] [Nonempty L] : (groupTensor group J L).coeff ≠ 0 := by
  classical
  let l : L := Classical.choice inferInstance
  intro h
  have H := congrFun h (fun _ => l)
  change (if Compatible group J (fun _ => l) then (1 : ℂ) else 0) = 0 at H
  simp [Compatible] at H

theorem groupTensor_insert_restricts_mul [DecidableEq S] [DecidableEq G]
    (group : S → G) (hsur : Function.Surjective group) (j : G) (J : Finset G)
    (L : Type) [Fintype L] :
    (groupTensor group (insert j J) L).Restricts
      ((groupTensor group J L).mul (Raw.maskDiagonal ℂ (fiber group j) L)) := by
  classical
  obtain ⟨s₀, hs₀⟩ := fiber_nonempty hsur j
  apply Raw.restrict_by_read (fun s x => (x, fun _ => x))
  intro (x : S → L)
  change (if Compatible group (insert j J) x then (1 : ℂ) else 0) =
    (if Compatible group J x then 1 else 0) *
      (Raw.maskDiagonal ℂ (fiber group j) L).coeff (fun s _ => x s)
  rw [Raw.maskDiagonal_coeff_at (K := ℂ) (α := L) _ hs₀ (fun s _ => x s)]
  have hh : Compatible group (insert j J) x ↔ Compatible group J x ∧
      ∀ s, s ∈ fiber group j → x s = x s₀ := by
    constructor
    · intro H
      exact ⟨fun s t hs hst => H s t (Finset.mem_insert_of_mem hs) hst,
        fun s hs => H s s₀ (by simp [mem_fiber.mp hs])
          ((mem_fiber.mp hs).trans (mem_fiber.mp hs₀).symm)⟩
    · rintro ⟨H, Hj⟩ s t hs hst
      rcases Finset.mem_insert.mp hs with he | he
      · exact (Hj s (mem_fiber.mpr he)).trans (Hj t (mem_fiber.mpr (hst.symm.trans he))).symm
      · exact H s t he hst
  split_ifs <;> simp_all

theorem groupTensor_price_le [DecidableEq S] [Nonempty S] [DecidableEq G]
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} S ℂ → _ → Prop))
    (group : S → G) (hsur : Function.Surjective group) (J : Finset G)
    (L : Type) [Fintype L] [Nonempty L] :
    rawLogPrice φ 1 (groupTensor group J L) ≤
      ∑ j ∈ J, rawLogPrice φ 1 (Raw.maskDiagonal ℂ (fiber group j) L) := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    have h : (groupTensor group ∅ L).Restricts (Raw.one S ℂ) := by
      apply Raw.restrict_by_read (fun _ _ => PUnit.unit)
      intro x
      simp [groupTensor, Compatible, Raw.one]
    simpa [rawLogPrice, ofRaw_one, φ.property.2.1] using
      rawLogPrice_mono φ (by norm_num : (0 : ℝ) ≤ 1) h
  | @insert j J hj ih =>
    have h := rawLogPrice_mono φ (by norm_num : (0 : ℝ) ≤ 1)
      (groupTensor_insert_restricts_mul group hsur j J L)
    rw [rawLogPrice_mul φ 1 _ _ (groupTensor_ne_zero _ _ _)
      (Raw.maskDiagonal_ne_zero _ (fiber_nonempty hsur j) L)] at h
    rw [Finset.sum_insert hj, add_comm]
    exact h.trans (add_le_add_left ih _)


variable {C : Type*}

variable [Nonempty S]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} S ℂ → _ → Prop))

omit [Nonempty S] in
theorem Device.out_parallel (D E : Device S C) (c : S → C)
    (b : ∀ s, D.Q.Leg s × E.Q.Leg s) :
    (D.parallel E).out c b = D.out c (fun s => (b s).1) * E.out c (fun s => (b s).2) :=
  contract_mul _ _ _ _ _

theorem Device.cost_parallel (D E : Device S C) :
    (D.parallel E).cost φ = D.cost φ + E.cost φ := by
  unfold Device.cost
  change rawLogPrice _ _ (D.R.mul E.R) - rawLogPrice _ _ (D.Q.mul E.Q) = _
  rw [rawLogPrice_mul _ _ _ _ D.R_ne E.R_ne, rawLogPrice_mul _ _ _ _ D.Q_ne E.Q_ne]
  ring

omit [Nonempty S] in
theorem Device.out_unit (c : S → C) : (Device.unit S C).out c = (Raw.one S ℂ).coeff := by
  funext b
  change (∑ _ : S → PUnit, (1 : ℂ) * ∏ _ : S, (1 : ℂ)) = 1
  simp

/-- Parallel execution of the tests preserves the return tensor on all good
controls. A single failed test annihilates the entire output. -/
theorem parallel_tests {J : Type*} (ids : Finset J)
    (D : J → Device S C) (good : (S → C) → Prop) (bad : J → (S → C) → Prop)
    (hgood : ∀ j ∈ ids, ∀ c, good c → (D j).out c = (D j).Q.coeff)
    (hbad : ∀ j ∈ ids, ∀ c, bad j c → (D j).out c = 0) :
    ∃ T : Device S C, T.cost φ = ∑ j ∈ ids, (D j).cost φ ∧
      (∀ c, good c → T.out c = T.Q.coeff) ∧
      ∀ j ∈ ids, ∀ c, bad j c → T.out c = 0 := by
  classical
  induction ids using Finset.induction_on with
  | empty =>
    exact ⟨Device.unit S C, by simp [Device.cost, Device.unit],
      fun c _ => Device.out_unit c, by simp⟩
  | @insert j ids hj ih =>
    obtain ⟨T, hcost, hpres, hkill⟩ := ih
      (fun k hk => hgood k (Finset.mem_insert_of_mem hk))
      (fun k hk => hbad k (Finset.mem_insert_of_mem hk))
    refine ⟨(D j).parallel T, by rw [Device.cost_parallel, hcost, Finset.sum_insert hj], ?_, ?_⟩
    · intro c hc
      funext b
      rw [Device.out_parallel (D j) T c b, hgood j (Finset.mem_insert_self ..) c hc, hpres c hc]
      rfl
    · intro k hk c hc
      funext b
      rw [Device.out_parallel (D j) T c b]
      rcases Finset.mem_insert.mp hk with rfl | hk
      · rw [hbad k (Finset.mem_insert_self ..) c hc]
        simp
      · rw [hkill k hk c hc]
        simp

omit [Fintype S] in
private theorem diagonal_coeff (L : Type) [Fintype L] (x : S → L) :
    (Raw.diagonal S ℂ L).coeff x = if IsConstant x then 1 else 0 := by
  classical
  let s : S := Classical.choice inferInstance
  simp only [Raw.diagonal]
  rw [Finset.sum_eq_single (x s)]
  · have he : x = (fun _ => x s) ↔ IsConstant x :=
      ⟨fun h i j => (congrFun h i).trans (congrFun h j).symm, fun h => funext fun i => h i s⟩
    simp [he]
  · intro b _ hbs
    exact ite_eq_right (fun h => (hbs (congrFun h s).symm).elim)
  · simp

/-- The retained word indices give an ordinary local restriction. A coefficient
of the input already vanishes if its indices disagree within a group. On all
remaining nonconstant indices at least one local test gives zero. -/
theorem diagonal_restricts_filtered [Fintype G] (group : S → G)
    {L : Type} [Fintype L] (D : Device S L)
    (hpres : ∀ c, IsConstant c → D.out c = D.Q.coeff)
    (hkill : ∀ c, Compatible group Finset.univ c → ¬ IsConstant c → D.out c = 0) :
    ((Raw.diagonal S ℂ L).mul D.Q).Restricts ((groupTensor group Finset.univ L).mul D.R) := by
  classical
  let N : Control.Map (fun _ : S => Unit × L) D.R.Leg D.Q.Leg := fun i p => D.M i p.2
  refine ⟨fun s => Control.retainMap N s (), ?_⟩
  intro (y : ∀ s, L × D.Q.Leg s)
  let c : S → L := fun s => (y s).1
  let b : ∀ s, D.Q.Leg s := fun s => (y s).2
  change (Raw.diagonal S ℂ L).coeff c * D.Q.coeff b =
    Control.eval (Control.retainMap N) (fun _ => ())
      ((groupTensor group Finset.univ L).mul D.R).coeff y
  rw [Control.eval_retainMap N (fun _ => ()) ((groupTensor group Finset.univ L).mul D.R).coeff y]
  change _ = ∑ a, ((if Compatible group Finset.univ c then (1 : ℂ) else 0) * D.R.coeff a) *
    ∏ s, D.M s (c s) (b s) (a s)
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  change _ = (if Compatible group Finset.univ c then (1 : ℂ) else 0) * D.out c b
  rw [diagonal_coeff]
  by_cases he : IsConstant c
  · have hm : Compatible group Finset.univ c := fun s t _ _ => he s t
    simp [he, hm, hpres c he]
  · by_cases hm : Compatible group Finset.univ c
    · simp [he, hm, hkill c hm he]
    · simp [he, hm]

/-- Monotonicity of the spectral point applied to the restriction, followed by
the log-price laws for word labels and independent resources. -/
theorem diagonal_price_bound [Fintype G] [DecidableEq S] [DecidableEq G]
    (group : S → G) (hsur : Function.Surjective group)
    {L : Type} [Fintype L] [Nonempty L] (D : Device S L)
    (hpres : ∀ c, IsConstant c → D.out c = D.Q.coeff)
    (hkill : ∀ c, Compatible group Finset.univ c → ¬ IsConstant c → D.out c = 0) :
    (1 - ∑ j, maskDiagonalPrice φ 1 (fiber group j)) * Real.logb 2 (Fintype.card L) ≤
      D.cost φ := by
  classical
  have h := rawLogPrice_mono φ (by norm_num : (0 : ℝ) ≤ 1)
    (diagonal_restricts_filtered group D hpres hkill)
  have dne : (Raw.diagonal S ℂ L).coeff ≠ 0 := by
    let l : L := Classical.choice inferInstance
    intro hz
    have H := congrFun hz (fun _ => l)
    change (Raw.diagonal S ℂ L).coeff (fun _ => l) = 0 at H
    rw [diagonal_coeff] at H
    simp [IsConstant] at H
  rw [rawLogPrice_mul φ 1 _ _ dne D.Q_ne, rawLogPrice_mul φ 1 _ _
    (groupTensor_ne_zero group Finset.univ L) D.R_ne] at h
  have hdf : rawLogPrice φ 1 (Raw.diagonal S ℂ L) = Real.logb 2 (Fintype.card L) := by
    have hv := map_natCast (normalizedSpectrum.toRingHom φ) (Fintype.card L)
    change φ.val (Fintype.card L : TensorClass.{0} S ℂ) = (Fintype.card L : NNReal) at hv
    simp [rawLogPrice, ofRaw_diagonal_eq_natCast, hv]
  rw [hdf] at h
  have hm := groupTensor_price_le φ group hsur Finset.univ L
  have price (j : G) : rawLogPrice φ 1 (Raw.maskDiagonal ℂ (fiber group j) L) =
      maskDiagonalPrice φ 1 (fiber group j) * Real.logb 2 (Fintype.card L) := by
    have hh := ofRaw_maskDiagonal_equiv (K := ℂ) (fiber group j) (fiber_nonempty hsur j)
      (Fintype.equivFin L)
    calc
      _ = rawLogPrice φ 1 (Raw.maskDiagonal ℂ (fiber group j) (Fin (Fintype.card L))) :=
        congrArg (fun x => (1 : ℝ) * Real.logb 2 (φ.val x : ℝ)) hh
      _ = _ := rawLogPrice_maskDiagonal φ 1 _ (fiber_nonempty hsur j) Fintype.card_pos
  simp_rw [price] at hm
  rw [← Finset.sum_mul] at hm
  unfold Device.cost
  linarith


/-- Proposition 2.1 for the two-anchor forcing rules. One fixed device for
each rule is used once at each coordinate. The index type for the diagonal
is small even when the coordinate alphabet lies in a higher universe. -/
theorem wordComparison [DecidableEq S] {r k : ℕ} {α : Type*}
    (group : S → Fin r) (hsur : Function.Surjective group)
    (A B : Fin r) (hAB : A ≠ B) (W : Finset (Fin k → α))
    (hW : W.Nonempty) (hfree : WordFree r W) (cost : Rule (Fin r) → ℝ)
    (tests : ∀ q ∈ anchorRules A B, ∃ D : Device S α, D.cost φ ≤ cost q ∧
      (∀ x, D.out (fun _ => x) = D.Q.coeff) ∧
      ∀ f : Fin r → α, ¬ q.Holds f → D.out (f ∘ group) = 0) :
    (1 - ∑ j, maskDiagonalPrice φ 1 (fiber group j)) * Real.logb 2 W.card ≤
      (k : ℝ) * ∑ q ∈ anchorRules A B, cost q := by
  classical
  let Q := ↥(anchorRules A B)
  let L := Fin W.card
  let : Nonempty L := Fin.pos_iff_nonempty.mp (Finset.card_pos.mpr hW)
  let e : L ≃ W := W.equivFin.symm
  let word (i : L) : Fin k → α := (e i).val
  have inj : Function.Injective word := Subtype.val_injective.comp e.injective
  have hw (i : L) : word i ∈ W := (e i).property
  choose D hcost hpres hkill using fun q : Q => tests q.val q.property
  let test (z : Fin k × Q) : Device S L := (D z.2).pre (fun a => word a z.1)
  let bad (z : Fin k × Q) (c : S → L) := ∃ v : Fin r → L,
      c = v ∘ group ∧ ¬ z.2.val.Holds (fun i => word (v i) z.1)
  have hg (z : Fin k × Q) (c : S → L) (hc : IsConstant c) :
      (test z).out c = (test z).Q.coeff := by
    let s₀ : S := Classical.choice inferInstance
    change (D z.2).out (fun s => word (c s) z.1) = (D z.2).Q.coeff
    have he : (fun s => word (c s) z.1) = (fun _ => word (c s₀) z.1) :=
      funext fun s => congrArg (fun x => word x z.1) (hc s s₀)
    rw [he, hpres]
  have hb (z : Fin k × Q) (c : S → L) (hc : bad z c) : (test z).out c = 0 := by
    obtain ⟨v, rfl, hv⟩ := hc
    exact hkill z.2 (fun i => word (v i) z.1) hv
  obtain ⟨T, hprice, hpass, hfail⟩ := parallel_tests φ Finset.univ test IsConstant bad
    (fun z _ => hg z) (fun z _ => hb z)
  have hd (c : S → L) (hm : Compatible group Finset.univ c) (hc : ¬ IsConstant c) :
      T.out c = 0 := by
    choose rep hrep using hsur
    let v : Fin r → L := c ∘ rep
    have he : c = v ∘ group := funext fun s =>
      hm s (rep (group s)) (Finset.mem_univ _) (hrep _).symm
    have hnc : ¬ IsConstant (fun i => word (v i)) := by
      intro hconstant
      apply hc
      intro s t
      rw [congrFun he s, congrFun he t]
      exact inj (hconstant (group s) (group t))
    obtain ⟨i, q, hq, hqv⟩ := exists_violated_anchorRule hfree hAB (fun g => word (v g))
      (fun g => hw (v g)) hnc
    exact hfail (i, ⟨q, hq⟩) (Finset.mem_univ _) c ⟨v, he, hqv⟩
  have hdiag := diagonal_price_bound φ group hsur T hpass hd
  rw [hprice] at hdiag
  have hcst : ∑ z : Fin k × Q, (test z).cost φ ≤ (k : ℝ) * ∑ q ∈ anchorRules A B, cost q := by
    calc
      _ ≤ ∑ z : Fin k × Q, cost z.2.val := Finset.sum_le_sum fun z _ => hcost z.2
      _ = _ := by
        rw [Fintype.sum_prod_type]
        simp [Q, Finset.sum_attach]
  exact (by simpa [L] using hdiag.trans hcst)

end Comparison
end Sunflower
end Combinatorics
end OAI
end
end

section
-- module Solutions.OAIQ552.Sunflower_Copy
attribute [-instance] _root_.OAI.Combinatorics.Sunflower.Placement.instNontrivialSiteQ552
attribute [-simp] _root_.OAI.Combinatorics.Sunflower.maskDiagonalPrice_univ _root_.OAI.Combinatorics.Sunflower.spectralValue_add _root_.OAI.Combinatorics.Sunflower.spectralValue_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_diagonal_eq_natCast _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_diagonal_fin_eq_natCast
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The single-target convex-hull copying construction. A shared binary string indexed
by the alphabet supplies a sign at each possible label. Deleting the control position
at each source leaves a shared string just one bit shorter. -/

noncomputable section
open scoped Classical BigOperators
open OAI.LinearAlgebra.SpectralBooks
open OAI.LinearAlgebra.SpectralBooks.SiteTensor

namespace OAI
namespace Combinatorics
namespace Sunflower
namespace Copy

private theorem sign_average {n : ℕ} (i j : Fin (n + 1)) (v : Bits n) :
    (∑ b : Bool, sign b / 2 * sign ((i.insertNth (α := fun _ ↦ Bool) b v) j)) =
      if i = j then 1 else 0 := by
  cases j using i.succAboveCases with
  | x => norm_num [Fintype.sum_bool, sign]
  | p j =>
    simp only [Fin.insertNth_apply_succAbove, Fin.ne_succAbove, ite_false, if_false, Fintype.sum_bool]
    cases v j <;> norm_num [sign]

variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem basis_product {P : Finset I} {z s₀ : I} (h₀ : s₀ ∈ P)
    {n : ℕ} (control : I → Fin (n+1)) (i : Fin (n+1)) (hc : ∀ s ∈ P, control s = i)
    (x : ∀ s, (returned P n).Leg s) (t : Bits (n+1)) :
    (∏ s, matrix P z s₀ n s (control s) (x s) (fun _ ↦ t)) =
      (if x = (fun _ _ ↦ i.removeNth t) then 1 else 0) *
      (sign (t i) / 2) * sign (t (control z)) := by
  classical
  have hlocal (s : I) :
      matrix P z s₀ n s (control s) (x s) (fun _ ↦ t) =
        (if (∀ h : s ∈ P, x s h = i.removeNth t) then 1 else 0) *
        (if s = s₀ then sign (t i) / 2 else 1) *
        (if s = z then sign (t (control z)) else 1) := by
    by_cases h : s ∈ P
    · have hi := hc s h
      have h' : s ∈ insert z P := Finset.mem_insert_of_mem h
      by_cases hz : s = z
      · subst s; simp [matrix, hi, h']
      · simp [matrix, hi, h', hz]
    · have hne : s ≠ s₀ := fun he ↦ h (he ▸ h₀)
      by_cases hz : s = z
      · subst s; simp [matrix, h, hne]
      · simp [matrix, h, hne, hz]
  simp_rw [hlocal]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Fintype.prod_boole]
  have hh : (∀ s (h : s ∈ P), x s h = i.removeNth t) ↔ x = (fun _ _ ↦ i.removeNth t) :=
    ⟨fun H ↦ funext fun s ↦ funext fun h ↦ H s h, fun H ↦ by rw [H]; simp⟩
  simp [hh]

private theorem sum_delete {n : ℕ} (i j : Fin (n+1)) (u : Bits n → ℂ) :
    (∑ t : Bits (n+1), u (i.removeNth t) * (sign (t i) / 2) * sign (t j)) =
      (if i = j then 1 else 0) * ∑ v, u v := by
  classical
  let term (t : Bits (n+1)) := u (i.removeNth t) * (sign (t i) / 2) * sign (t j)
  let e := Fin.insertNthEquiv (fun _ : Fin (n+1) ↦ Bool) i
  calc
    _ = ∑ bv : Bool × Bits n, term (e bv) := (e.sum_comp term).symm
    _ = ∑ v : Bits n, ∑ b : Bool, term (e (b,v)) :=
      (Fintype.sum_prod_type _).trans Finset.sum_comm
    _ = ∑ v : Bits n, u v * (if i = j then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro v _
      calc
        _ = ∑ b : Bool, u v * (sign b / 2 * sign ((i.insertNth (α := fun _ ↦ Bool) b v) j)) := by
          apply Finset.sum_congr rfl
          intro b _
          change u (i.removeNth (i.insertNth (α := fun _ ↦ Bool) b v)) *
            (sign ((i.insertNth (α := fun _ ↦ Bool) b v) i) / 2) * _ = _
          simp only [Fin.removeNth_insertNth, Fin.insertNth_apply_same, mul_assoc]
          rfl
        _ = _ := by rw [← Finset.mul_sum, sign_average]
    _ = _ := (Finset.sum_mul _ _ _).symm.trans (mul_comm _ _)

private theorem deleted_sum {P : Finset I} {z s₀ : I} (h₀ : s₀ ∈ P) {n : ℕ}
    (control : I → Fin (n+1)) (i : Fin (n+1)) (hc : ∀ s ∈ P, control s = i)
    (x : ∀ s, (returned P n).Leg s) :
    (∑ t : Bits (n+1), ∏ s, matrix P z s₀ n s (control s) (x s) (fun _ ↦ t)) =
      (if i = control z then 1 else 0) * (returned P n).coeff x := by
  classical
  calc
    _ = ∑ t : Bits (n+1), (if x = (fun _ _ ↦ i.removeNth t) then 1 else 0) *
        (sign (t i) / 2) * sign (t (control z)) :=
      Finset.sum_congr rfl (fun t _ ↦ basis_product h₀ control i hc x t)
    _ = _ := by
      simp only [returned, Raw.maskDiagonal, Crossing.basisTensor]
      convert sum_delete i (control z)
        (fun v ↦ if x = (fun (s : I) (_ : s ∈ P) ↦ v) then 1 else 0) using 1
      all_goals try with_reducible_and_instances rfl
      all_goals congr 1
      apply Finset.sum_congr
      · ext t
        simp
      · intro t _
        split_ifs with h₁ h₂ h₂
        · rfl
        · exact (h₂ (h₁.trans (by funext s h; rfl))).elim
        · exact (h₁ (h₂.trans (by funext s h; rfl))).elim
        · rfl

/-- The coefficient identity for the controlled conversion. It gives a basis vector
at the target, tensored with the returned partial diagonal, on the common-source promise. -/
theorem matrix_apply {P : Finset I} {z s₀ : I} (h₀ : s₀ ∈ P) {n : ℕ}
    (control : I → Fin (n+1)) (i : Fin (n+1)) (hc : ∀ s ∈ P, control s = i)
    (x : ∀ s, (returned P n).Leg s) :
    contract (fun s ↦ matrix P z s₀ n s (control s)) (input P z n).coeff x =
      (if i = control z then 1 else 0) * (returned P n).coeff x := by
  classical
  exact (contract_maskDiagonal (K := ℂ) (B := fun s ↦ (returned P n).Leg s)
    (insert z P) (Bits (n+1)) (fun s ↦ matrix P z s₀ n s (control s)) x).trans
      (deleted_sum h₀ control i hc x)

variable [Nonempty I]

private theorem price_bits (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I ℂ → _ → Prop))
    (c : ℝ) {P : Finset I} (hP : P.Nonempty) (n : ℕ) :
    rawLogPrice φ c (Raw.maskDiagonal ℂ P (Fin n → Bool)) = maskDiagonalPrice φ c P * n := by
  classical
  have hcard : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
  let e : (Fin n → Bool) ≃ Fin (2 ^ n) := Fintype.equivFinOfCardEq hcard
  have hp : rawLogPrice φ c (Raw.maskDiagonal ℂ P (Fin n → Bool)) =
      rawLogPrice φ c (Raw.maskDiagonal ℂ P (Fin (2 ^ n))) :=
    congrArg (fun x ↦ c * Real.logb 2 (φ.val x : ℝ)) (ofRaw_maskDiagonal_equiv P hP e)
  rw [hp, rawLogPrice_maskDiagonal φ c P hP (by positivity)]
  simp [Real.logb_pow]

/-- When adjoining the target preserves the diagonal price, testing an alphabet
of any size costs exactly the price of one extra source bit. -/
theorem cost_eq {P : Finset I} {z : I}
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I ℂ → _ → Prop)) (hP : P.Nonempty)
    (c : ℝ) (h : maskDiagonalPrice φ c (insert z P) = maskDiagonalPrice φ c P) (n : ℕ) :
    rawLogPrice φ c (input P z n) - rawLogPrice φ c (returned P n) = maskDiagonalPrice φ c P := by
  unfold input returned
  rw [price_bits φ c (Finset.insert_nonempty z P), price_bits φ c hP, h]
  push_cast
  ring

end Copy
end Sunflower
end Combinatorics
end OAI
end
end

section
-- module Solutions.OAIQ552.Sunflower_Correction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The error correction in one equality-test step. A row of the output contains
a proposed direction at each site. At a target this row and the external symbol
determine the row to read from the first broadcast, and its direction selects
the local map of the return broadcast. -/

open scoped Classical BigOperators
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor

noncomputable section

namespace OAI
namespace Combinatorics
namespace Sunflower

variable {I : Type*} [Fintype I] {A D : Type}

/-- A nonzero direction survives exactly when all its local labels agree with
the announced difference. -/
private theorem sum_label_eq_indicator [Fintype D]
    (K : Finset I) (hK : K.Nonempty) (code : D → A) (hc : Function.Injective code)
    (q : ∀ i, MaskLeg K D i) (z : A) :
    (∑ d : D, if code d = z then (if q = (fun _ _ => d) then (1 : ℂ) else 0) else 0) =
      if ∀ i (h : i ∈ K), code (q i h) = z then 1 else 0 := by
  classical
  obtain ⟨j,hj⟩ := hK
  by_cases ha : ∀ i (h : i ∈ K), code (q i h) = z
  · let d := q j hj
    have hd : code d = z := ha j hj
    have hq : q = fun _ _ => d := by
      funext i hi
      exact hc ((ha i hi).trans hd.symm)
    rw [ite_eq_left ha]
    rw [Finset.sum_eq_single d]
    · simp [hd, hq]
    · intro e _ he
      exact ite_eq_right (fun h => he (hc (h.trans hd.symm)))
    · simp
  · rw [ite_eq_right ha]
    apply Finset.sum_eq_zero
    intro d _
    by_cases hd : code d = z
    · have hn : q ≠ (fun _ _ => d) := by
        intro h
        apply ha
        intro i hi
        simpa [h] using hd
      simp [hd, hn]
    · simp [hd]

/-- Two common-label broadcasts implement the nonzero correction term.
The label decoder may omit a symbol, as it does for the omitted zero direction
in a binary matching. -/
theorem correction_maps_general [Fintype D]
    (P T : Finset I) (hT : T.Nonempty)
    (code : D → A) (hc : Function.Injective code)
    (decode : D → A → A) (delta : A → A → A)
    (hdecode : ∀ p x y, decode p y = x ↔ code p = delta x y)
    (R₁ Q₁ R₂ Q₂ : Raw.{0} I ℂ)
    (M : Control.Map (fun _ : I => A) R₁.Leg (fun i => Q₁.Leg i × MaskLeg T A i))
    (N : Control.Map (fun _ : I => A) R₂.Leg (fun i => Q₂.Leg i × MaskLeg P A i))
    (hM : ∀ x c, (∀ i ∈ P, c i = x) → ∀ o,
      Control.eval M c R₁.coeff o =
        Q₁.coeff (fun i => (o i).1) * (if (fun i => (o i).2) = (fun _ _ => x) then 1 else 0))
    (hN : ∀ x c, (∀ i ∈ T, c i = x) → ∀ o,
      Control.eval N c R₂.coeff o =
        Q₂.coeff (fun i => (o i).1) * (if (fun i => (o i).2) = (fun _ _ => x) then 1 else 0)) :
    ∃ W : Control.Map (fun _ : I => A) (R₁.mul R₂).Leg
      (fun i => (Q₁.mul Q₂).Leg i × MaskLeg (P ∪ T) D i),
      ∀ x y c, (∀ i ∈ P, c i = x) → (∀ i ∈ T, c i = y) → ∀ o,
        Control.eval W c (R₁.mul R₂).coeff o =
          (Q₁.mul Q₂).coeff (fun i => (o i).1) *
          ∑ p : D, if code p = delta x y then
            (if (fun i => (o i).2) = (fun _ _ => p) then 1 else 0) else 0 := by
  classical
  let left (i : I) (c : A) (q : MaskLeg (P ∪ T) D i) : MaskLeg T A i :=
    fun hi => decode (q (Finset.mem_union_right P hi)) c
  let right (i : I) (q : MaskLeg (P ∪ T) D i) : MaskLeg P A i :=
    fun hi => code (q (Finset.mem_union_left T hi))
  let control (i : I) (c : A) (q : MaskLeg (P ∪ T) D i) :=
    if hi : i ∈ T then code (q (Finset.mem_union_right P hi)) else c
  refine ⟨fun i c o a =>
    M i c (o.1.1, left i c o.2) a.1 *
      N i (control i c o.2) (o.1.2, right i o.2) a.2, ?_⟩
  intro x y c hP hT' o
  let q (i : I) := (o i).2
  let a₁ (i : I) := ((o i).1.1, left i (c i) (q i))
  let a₂ (i : I) := ((o i).1.2, right i (q i))
  let c₂ (i : I) := control i (c i) (q i)
  have hfac :
      Control.eval (fun i c o a =>
        M i c (o.1.1, left i c o.2) a.1 *
        N i (control i c o.2) (o.1.2, right i o.2) a.2) c (R₁.mul R₂).coeff o =
        Control.eval M c R₁.coeff a₁ * Control.eval N c₂ R₂.coeff a₂ := by
    exact contract_mul (fun i => M i (c i)) (fun i => N i (c₂ i))
      R₁.coeff R₂.coeff (fun i => (a₁ i, a₂ i))
  rw [hfac, hM x c hP]
  rw [sum_label_eq_indicator (P ∪ T) (hT.mono (Finset.subset_union_right)) code hc q]
  let z := delta x y
  have ht : ((fun i => (a₁ i).2) = fun _ _ => x) ↔
      ∀ i (hi : i ∈ T), code (q i (Finset.mem_union_right P hi)) = z := by
    constructor
    · intro hh i hi
      apply (hdecode _ x y).1
      rw [← hT' i hi]
      exact congrFun (congrFun hh i) hi
    · intro hh
      funext i hi
      change decode _ (c i) = x
      rw [hT' i hi]
      exact (hdecode _ x y).2 (hh i hi)
  have hp : ((fun i => (a₂ i).2) = fun _ _ => z) ↔
      ∀ i (hi : i ∈ P), code (q i (Finset.mem_union_left T hi)) = z := by
    constructor
    · exact fun hh i hi => congrFun (congrFun hh i) hi
    · exact fun hh => funext fun i => funext (hh i)
  have hu : (∀ i (hi : i ∈ P ∪ T), code (q i hi) = z) ↔
      ((∀ i (hi : i ∈ P), code (q i (Finset.mem_union_left T hi)) = z) ∧
        (∀ i (hi : i ∈ T), code (q i (Finset.mem_union_right P hi)) = z)) := by
    constructor
    · exact fun h => ⟨fun i hi => h i _, fun i hi => h i _⟩
    · rintro ⟨p,t⟩ i hi
      rcases Finset.mem_union.1 hi with hip | hit
      · exact p i hip
      · exact t i hit
  rw [if_congr ht rfl rfl]
  by_cases h : ∀ i (hi : i ∈ T), code (q i (Finset.mem_union_right P hi)) = z
  · have hc₂ : ∀ i ∈ T, c₂ i = z := by
      intro i hi
      simpa [c₂, control, hi] using h i hi
    rw [ite_eq_left h, hN z c₂ hc₂, if_congr hp rfl rfl]
    change _ = _ * (if ∀ i (hi : i ∈ P ∪ T), code (q i hi) = z then 1 else 0)
    rw [if_congr hu rfl rfl]
    rw [if_congr (and_iff_left h) rfl rfl]
    simp only [mul_one, mul_assoc, Raw.mul, a₁, a₂]
  · have hn : ¬ ∀ i (hi : i ∈ P ∪ T), code (q i hi) = z := fun H => h (hu.1 H).2
    rw [ite_eq_right h, ite_eq_right hn]
    simp only [mul_zero, zero_mul]

private theorem binary_decode {b : ℕ} (p : Binary.Direction b) (x y : Binary.Word b) :
    p.val + y = x ↔ p.val = x + y := by
  have bit : ∀ a v w : ZMod 2, a + w = v ↔ a = v + w := by decide
  exact ⟨fun h => funext fun i => (bit _ _ _).mp (congrFun h i),
    fun h => funext fun i => (bit _ _ _).mpr (congrFun h i)⟩

/-- Pairing the forward and return broadcasts produces the binary correction. -/
theorem correction_maps {J : Type} [Fintype J] [DecidableEq J] {b : ℕ}
    (P T : Finset J) (hT : T.Nonempty)
    (R₁ Q₁ R₂ Q₂ : Raw.{0} J ℂ)
    (h₁ : Broadcasts P T (Binary.Word (b+1)) R₁ Q₁)
    (h₂ : Broadcasts T P (Binary.Word (b+1)) R₂ Q₂) :
    CorrectionMaps P T b (R₁.mul R₂) (Q₁.mul Q₂) := by
  classical
  obtain ⟨M,hM⟩ := h₁
  obtain ⟨N,hN⟩ := h₂
  obtain ⟨W,hW⟩ := correction_maps_general (A := Binary.Word (b+1)) (D := Binary.Direction (b+1))
    P T hT Subtype.val Subtype.val_injective
    (fun p y => p.val + y) (· + ·) (binary_decode (b := b+1)) R₁ Q₁ R₂ Q₂ M N
    (fun x c hc o => by
      rw [hM x c hc o]
      split_ifs <;> rfl)
    (fun x c hc o => by
      rw [hN x c hc o]
      split_ifs <;> rfl)
  refine ⟨W, ?_⟩
  intro x y c hp ht o
  refine (hW x y c hp ht o).trans ?_
  apply congrArg (_ * ·)
  apply Finset.sum_congr rfl
  intro p _
  split_ifs <;> try rfl
  all_goals
    rename_i h₁ h₂
    first | exact False.elim (h₂ h₁) | exact False.elim (h₁ h₂)

private theorem nonzero_product {J : Type} [Fintype J] [Nonempty J] (X Y : Raw.{0} J ℂ)
    (hX : X.coeff ≠ 0) (hY : Y.coeff ≠ 0) : (X.mul Y).coeff ≠ 0 := by
  apply (ofRaw_eq_zero_iff _).not.mp
  rw [ofRaw_mul]
  exact mul_ne_zero ((ofRaw_eq_zero_iff _).not.mpr hX) ((ofRaw_eq_zero_iff _).not.mpr hY)

/-- The positive gap reduces the cost slope of the two broadcasts below the
price of the shared correction index once the fixed parameter is large enough. -/
theorem exists_correction {J : Type} [Fintype J] [Nonempty J] [DecidableEq J]
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J ℂ → _ → Prop))
    (P T : Finset J) (hP : P.Nonempty) (hT : T.Nonempty) (hPT : Disjoint P T)
    {h : ℕ} (hh : 0 < h) (b : ℕ) :
    ∃ U V : Raw.{0} J ℂ, U.coeff ≠ 0 ∧ V.coeff ≠ 0 ∧ CorrectionMaps P T b U V ∧
      rawLogPrice φ 1 U - rawLogPrice φ 1 V ≤
        (maskDiagonalPrice φ 1 (P ∪ T) -
          (maskDiagonalPrice φ 1 P + maskDiagonalPrice φ 1 T - maskDiagonalPrice φ 1 (P ∪ T)) +
          12 / (h : ℝ)) * (b+1 : ℕ) + 2 * broadcastOverhead (Fintype.card J) h := by
  classical
  obtain ⟨R₁,Q₁,hR₁,hQ₁,hB₁,e₁⟩ :=
    exists_broadcast (A := Binary.Word (b+1)) φ P T hP hT hPT hh _ (Binary.card_word _)
  obtain ⟨R₂,Q₂,hR₂,hQ₂,hB₂,e₂⟩ :=
    exists_broadcast (A := Binary.Word (b+1)) φ T P hT hP hPT.symm hh _ (Binary.card_word _)
  refine ⟨_, _, nonzero_product _ _ hR₁ hR₂, nonzero_product _ _ hQ₁ hQ₂,
    correction_maps P T hT R₁ Q₁ R₂ Q₂ hB₁ hB₂, ?_⟩
  rw [rawLogPrice_mul φ 1 _ _ hR₁ hR₂, rawLogPrice_mul φ 1 _ _ hQ₁ hQ₂]
  rw [Finset.union_comm T P] at e₂
  linear_combination e₁ + e₂

end Sunflower
end Combinatorics
end OAI
end
end

section
-- module Solutions.OAIQ552.Sunflower_Filter
attribute [-simp] _root_.OAI.Combinatorics.Sunflower.spectralValue_add _root_.OAI.Combinatorics.Sunflower.spectralValue_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # One recursive step of the binary equality filter

The first input block preserves a shared direction and runs the smaller filter on the
pair names in that direction. The second block removes the direction left by a mismatch.
-/

open scoped Classical BigOperators
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor

namespace OAI
namespace Combinatorics
namespace Sunflower

noncomputable section

open Binary Control

variable {I : Type*} [Fintype I]

private theorem matchMap_eval {P T : Finset I} {b : ℕ} {R Q : Raw.{0} I ℂ}
    (V : Raw.{0} I ℂ) (M : Map (fun _ : I => Word b) R.Leg Q.Leg)
    (hM : ∀ x y (c : I → Word b), (∀ i ∈ P, c i = x) → (∀ i ∈ T, c i = y) → ∀ o,
      eval M c R.coeff o = if x = y then Q.coeff o else 0)
    (x y : Word (b+1)) (c : I → Word (b+1))
    (hcP : ∀ i ∈ P, c i = x) (hcT : ∀ i ∈ T, c i = y) :
    let K := P ∪ T
    let D := Raw.maskDiagonal ℂ K (Direction (b+1))
    ∀ o : ∀ i, (Q.mul (V.mul D)).Leg i,
      eval (matchMap K V M) c (R.mul (V.mul D)).coeff o =
        Q.coeff (fun i => (o i).1) * V.coeff (fun i => (o i).2.1) *
        ∑ p : Direction (b+1), if pairName p x = pairName p y then
          (if (fun i => (o i).2.2) = (fun _ _ => p) then 1 else 0) else 0 := by
  classical
  intro K D o
  let dir (i : I) := readDir (K := K) i (o i).2.2
  let names (i : I) := pairName (dir i) (c i)
  let N := pre (fun i w => pairName (dir i) w) M
  have h :
      eval (matchMap K V M) c (R.mul (V.mul D)).coeff o =
        eval M names R.coeff (fun i => (o i).1) *
          (V.coeff (fun i => (o i).2.1) * D.coeff (fun i => (o i).2.2)) := by
    calc
      _ = eval (prodMap N idMap) c (R.mul (V.mul D)).coeff o := by
        apply eval_congr_at
        intros
        rfl
      _ = _ := by
        change eval (prodMap N idMap) c
          (fun a => R.coeff (fun i => (a i).1) * (V.mul D).coeff (fun i => (a i).2)) o = _
        erw [eval_prodMap N idMap c R.coeff (V.mul D).coeff o, eval_idMap]
        rfl
  rw [h]
  dsimp only [D, Raw.maskDiagonal, Crossing.basisTensor]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : (fun i => (o i).2.2) = (fun _ _ => p)
  · have hd (i) (hi : i ∈ K) : dir i = p := by
      simp [dir, readDir, hi, congrFun hp i]
    have hP (i) (hi : i ∈ P) : names i = pairName p x := by
      simp [names, hd i (Finset.mem_union_left T hi), hcP i hi]
    have hT (i) (hi : i ∈ T) : names i = pairName p y := by
      simp [names, hd i (Finset.mem_union_right P hi), hcT i hi]
    rw [hM _ _ names hP hT]
    by_cases hxy : pairName p x = pairName p y <;> simp [hp, hxy]
  · by_cases hn : pairName p x = pairName p y
    all_goals simp only [hn, ↓reduceIte]
    all_goals repeat' split
    all_goals first | contradiction | simp
    exact Or.inr (ite_eq_right hp)

/-- Zero-bit labels are all equal, so the scalar identity is the starting filter. -/
theorem equalityMaps_one (P T : Finset I) :
    EqualityMaps P T (Word 0) (Raw.one I ℂ) (Raw.one I ℂ) := by
  refine ⟨idMap, fun x y c _ _ o => ?_⟩
  simp [Subsingleton.elim x y]

/-- A direct sum runs the smaller filter in each matching direction and
subtracts its unique erroneous output on unequal inputs. -/
theorem filter_step_maps (j : I) {P T : Finset I} {b : ℕ} {R Q U V : Raw.{0} I ℂ}
    (hM : EqualityMaps P T (Word b) R Q) (hC : CorrectionMaps P T b U V) :
    let D := Raw.maskDiagonal ℂ (P ∪ T) (Direction (b+1))
    EqualityMaps P T (Word (b+1)) ((R.mul (V.mul D)).add (Q.mul U)) (Q.mul (V.mul D)) := by
  classical
  intro D
  obtain ⟨M, hM⟩ := hM
  obtain ⟨C, hC⟩ := hC
  let L := matchMap (P ∪ T) V M
  let N := prodMap (idMap (A := Q.Leg)) C
  refine ⟨diffMap j L N, fun x y c hcP hcT o => ?_⟩
  erw [eval_diffMap j L N c (R.mul (V.mul D)).coeff (Q.mul U).coeff o]
  rw [show eval L c (R.mul (V.mul D)).coeff o = _ from
    matchMap_eval V M (fun a d e h1 h2 z => by
      have h := hM a d e h1 h2 z
      by_cases h' : a = d <;> simpa [h'] using h) x y c hcP hcT o]
  change _ - eval (prodMap (idMap (A := Q.Leg)) C) c
    (fun a => Q.coeff (fun i => (a i).1) * U.coeff (fun i => (a i).2)) o = _
  erw [eval_prodMap (idMap (A := Q.Leg)) C c Q.coeff U.coeff o, eval_idMap, hC x y c hcP hcT]
  by_cases he : x = y
  · subst y
    have hn (p : Direction (b+1)) : p.val ≠ 0 := p.property
    simp only [word_add_self, hn, ↓reduceIte, Finset.sum_const_zero, mul_zero, sub_zero]
    dsimp only [Raw.mul, D, Raw.maskDiagonal, Crossing.basisTensor]
    rw [← mul_assoc]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    split
    · exact ite_eq_left ‹_›
    · exact ite_eq_right ‹_›

  · simp only [pairName_eq_iff, he, false_or, ite_false, if_false]
    ring

end
end Sunflower
end Combinatorics
end OAI
end

section
-- module Solutions.OAIQ552.Sunflower_Summability
attribute [-instance] _root_.OAI.Combinatorics.Sunflower.Placement.instNontrivialSiteQ552
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Summing the costs of recursive equality tests -/

namespace OAI
namespace Combinatorics
namespace Sunflower

/-- Each increment uses up at most the difference between two successive
terms of a geometrically decreasing reserve. -/
theorem filterRatio_bounded_of_affine {f : ℕ → ℝ} {A d : ℝ} (hd : 0 < d)
    (hstep : ∀ b : ℕ, f (b + 1) ≤ f b + (2 : ℝ) ^ (A - d * (b : ℝ))) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ b, f b ≤ M := by
  let q := (2 : ℝ) ^ (-d)
  have hq : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hd)
  have hq₀ : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  let reserve := (2 : ℝ) ^ A / (1 - q)
  have hr : reserve * (1 - q) = (2 : ℝ) ^ A := by
    exact div_mul_cancel₀ _ (sub_ne_zero.mpr hq.ne')
  have hr₀ : 0 ≤ reserve := div_nonneg (Real.rpow_nonneg (by norm_num) _) (sub_nonneg.mpr hq.le)
  have budget (b : ℕ) : f b + reserve * q ^ b ≤ f 0 + reserve := by
    induction b with
    | zero => simp
    | succ b ih =>
      have h := hstep b
      rw [show A - d * (b : ℝ) = A + -d * (b : ℝ) by ring,
        Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_mul_natCast (by norm_num)] at h
      change f (b + 1) ≤ f b + (2 : ℝ) ^ A * q ^ b at h
      rw [← hr] at h
      rw [pow_succ]
      linarith only [h, ih]
  refine ⟨max 1 (f 0 + reserve), le_max_left .., fun b => ?_⟩
  exact (le_add_of_nonneg_right (mul_nonneg hr₀ (pow_nonneg hq₀ _))).trans
    ((budget b).trans (le_max_right ..))

/-- There are at least `2^b` nonzero matching indices on `b+1` bits. -/
theorem matchingIndex_log_lower (b : ℕ) :
    (b : ℝ) ≤ Real.logb 2 ((2 ^ (b + 1) - 1 : ℕ) : ℝ) := by
  have h : 2 ^ b ≤ 2 ^ (b + 1) - 1 := by
    have hp : 0 < 2 ^ b := pow_pos (by decide) _
    rw [pow_succ]
    omega
  have h' : (2 : ℝ) ^ b ≤ ((2 ^ (b + 1) - 1 : ℕ) : ℝ) := by exact_mod_cast h
  have hp : 0 < ((2 ^ (b + 1) - 1 : ℕ) : ℝ) := (pow_pos (by norm_num) _).trans_le h'
  apply (Real.le_logb_iff_rpow_le (by norm_num) hp).2
  simpa using h'

/-- Dividing a correction by the price of all nonzero matching indices
leaves an exponentially decaying increment. The correction cost is measured
in base-two logarithms. -/
theorem filterIncrement_le_of_cost (b : ℕ) {u v θ d B : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hθ : 0 ≤ θ)
    (hc : Real.logb 2 u - Real.logb 2 v ≤ (θ - d) * ((b : ℝ) + 1) + B) :
    u / (v * ((2 ^ (b + 1) - 1 : ℕ) : ℝ) ^ θ) ≤
      (2 : ℝ) ^ ((B + θ - d) - d * (b : ℝ)) := by
  have hl : 0 < ((2 ^ (b + 1) - 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega : b + 1 ≠ 0))
  have hpow := Real.rpow_pos_of_pos hl θ
  apply (Real.logb_le_iff_le_rpow (by norm_num) (div_pos hu (mul_pos hv hpow))).1
  rw [Real.logb_div hu.ne' (mul_pos hv hpow).ne', Real.logb_mul hv.ne' hpow.ne',
    Real.logb_rpow_eq_mul_logb_of_pos hl]
  linarith only [hc, mul_le_mul_of_nonneg_left (matchingIndex_log_lower b) hθ]

/-- For any strictly positive gap a single integral coding parameter makes
the two broadcast overhead slopes strictly smaller than half the gap. -/
theorem exists_broadcastParameter {θ g : ℝ} (hg : 0 < g) :
    ∃ h : ℕ, 1 ≤ h ∧ (12 / (h : ℝ)) * θ < g / 2 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (24 * θ / g)
  refine ⟨n + 1, by omega, ?_⟩
  have hn' : 24 * θ < (n : ℝ) * g := (div_lt_iff₀ hg).mp hn
  rw [div_mul_eq_mul_div]
  apply (div_lt_iff₀ (by positivity : (0 : ℝ) < (↑(n + 1) : ℝ))).mpr
  push_cast
  linarith

end Sunflower
end Combinatorics
end OAI
end

section
-- module Solutions.OAIQ552.Sunflower_FilterBound
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A uniform price for testing equality

The resource ratio at each step increases by the cost of one correction divided
by the value of the diagonal of all nonzero directions. A strictly positive
gap makes the resulting increments summable independently of the alphabet.
-/

open scoped Classical BigOperators
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor

namespace OAI
namespace Combinatorics
namespace Sunflower

noncomputable section

open Binary Control

variable {I : Type*} [Fintype I] [Nonempty I]

private theorem coeff_ne_zero_of_value_pos
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I ℂ → _ → Prop))
    {X : Raw.{0} I ℂ} (hX : 0 < spectralValue φ X) : X.coeff ≠ 0 := by
  intro h
  simp [spectralValue, (ofRaw_eq_zero_iff X).mpr h, φ.property.1] at hX

omit [Nonempty I] in
/-- A filter remains correct after restricting its controls to an embedded alphabet. -/
theorem EqualityMaps.precompose {P T : Finset I} {R Q : Raw.{0} I ℂ}
    {A B : Type} (e : B ↪ A) (h : EqualityMaps P T A R Q) :
    EqualityMaps P T B R Q := by
  obtain ⟨M, hM⟩ := h
  refine ⟨pre (fun _ => e) M, ?_⟩
  intro x y c hc₁ hc₂ o
  rw [eval_pre, hM (e x) (e y) (fun i => e (c i))
    (fun i hi => congrArg e (hc₁ i hi)) (fun i hi => congrArg e (hc₂ i hi))]
  simp

private theorem bounded_filter_induction
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I ℂ → _ → Prop))
    (P T : Finset I) (hK : (P ∪ T).Nonempty) {d B : ℝ} (hd : 0 < d)
    (hbase : EqualityMaps P T (Word 0) (Raw.one I ℂ) (Raw.one I ℂ))
    (hstep : ∀ (b : ℕ) (R Q : Raw.{0} I ℂ), EqualityMaps P T (Word b) R Q →
      ∃ U V : Raw.{0} I ℂ, U.coeff ≠ 0 ∧ V.coeff ≠ 0 ∧
        rawLogPrice φ 1 U - rawLogPrice φ 1 V ≤
          (maskDiagonalPrice φ 1 (P ∪ T) - d) * ((b : ℝ) + 1) + B ∧
        let D := Raw.maskDiagonal ℂ (P ∪ T) (Direction (b + 1))
        EqualityMaps P T (Word (b + 1))
          ((R.mul (V.mul D)).add (Q.mul U)) (Q.mul (V.mul D))) :
    ∃ C : ℝ, ∀ n : ℕ, ∃ R Q : Raw.{0} I ℂ, R.coeff ≠ 0 ∧ Q.coeff ≠ 0 ∧
      rawLogPrice φ 1 R - rawLogPrice φ 1 Q ≤ C ∧ EqualityMaps P T (Fin n) R Q := by
  classical
  let θ := maskDiagonalPrice φ 1 (P ∪ T)
  let f : ℕ → ℝ := Nat.rec 1 (fun b f => f + (2 : ℝ) ^ ((B + θ - d) - d * (b : ℝ)))
  have hf (b : ℕ) : f (b + 1) = f b + (2 : ℝ) ^ ((B + θ - d) - d * (b : ℝ)) := rfl
  obtain ⟨M, hM, hbound⟩ := filterRatio_bounded_of_affine hd (fun b => (hf b).le)
  have hlevels (b : ℕ) : ∃ R Q : Raw.{0} I ℂ, R.coeff ≠ 0 ∧ Q.coeff ≠ 0 ∧
      spectralValue φ R / spectralValue φ Q ≤ f b ∧ EqualityMaps P T (Word b) R Q := by
    induction b with
    | zero =>
      have hn : (Raw.one.{0} I ℂ).coeff ≠ 0 := by
        exact fun he => one_ne_zero (congrFun he (fun _ => PUnit.unit))
      refine ⟨_, _, hn, hn, ?_, hbase⟩
      simp [f, (spectralValue_pos φ hn).ne']
    | succ b ih =>
      obtain ⟨R, Q, hR, hQ, hratio, hmaps⟩ := ih
      obtain ⟨U, V, hU, hV, hc, hnext⟩ := hstep b R Q hmaps
      let D := Raw.maskDiagonal ℂ (P ∪ T) (Direction (b+1))
      have hD : D.coeff ≠ 0 := Raw.maskDiagonal_ne_zero _ hK _
      have hvalD : spectralValue φ D = ((2 ^ (b+1) - 1 : ℕ) : ℝ) ^ θ := by
        simpa [D, θ] using spectralValue_maskDiagonal_card φ (P ∪ T) hK (Direction (b+1))
      have hinc := filterIncrement_le_of_cost b (d := d) (B := B) (spectralValue_pos φ hU)
        (spectralValue_pos φ hV) (maskDiagonalPrice_nonneg φ zero_le_one (P ∪ T))
        (by simpa [rawLogPrice, spectralValue] using hc)
      have hR' : 0 < spectralValue φ ((R.mul (V.mul D)).add (Q.mul U)) := by
        simp only [spectralValue_add, spectralValue_mul]
        exact add_pos (mul_pos (spectralValue_pos φ hR)
          (mul_pos (spectralValue_pos φ hV) (spectralValue_pos φ hD)))
          (mul_pos (spectralValue_pos φ hQ) (spectralValue_pos φ hU))
      have hQ' : 0 < spectralValue φ (Q.mul (V.mul D)) := by
        simp only [spectralValue_mul]
        exact mul_pos (spectralValue_pos φ hQ)
          (mul_pos (spectralValue_pos φ hV) (spectralValue_pos φ hD))
      refine ⟨_, _, coeff_ne_zero_of_value_pos φ hR', coeff_ne_zero_of_value_pos φ hQ', ?_, hnext⟩
      rw [spectralRatio_filter_step φ R Q U V D hQ hV hD, hvalD, hf]
      exact add_le_add hratio hinc
  refine ⟨Real.logb 2 M, fun n => ?_⟩
  obtain ⟨R, Q, hR, hQ, hratio, hmaps⟩ := hlevels n
  refine ⟨R, Q, hR, hQ, ?_, hmaps.precompose (alphabetEmbedding n)⟩
  have hposR := spectralValue_pos φ hR
  have hposQ := spectralValue_pos φ hQ
  have hl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (div_pos hposR hposQ) (hratio.trans (hbound n))
  simpa [rawLogPrice, spectralValue, Real.logb_div hposR.ne' hposQ.ne'] using hl

/-- Corrections with a strictly smaller slope than the price of the direction
diagonal yield bounded-cost equality filters for every finite alphabet. -/
theorem exists_equality_filter_of_corrections
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I ℂ → _ → Prop))
    (P T : Finset I) (hK : (P ∪ T).Nonempty) {d B : ℝ} (hd : 0 < d)
    (hcorr : ∀ b : ℕ, ∃ U V : Raw.{0} I ℂ, U.coeff ≠ 0 ∧ V.coeff ≠ 0 ∧
      rawLogPrice φ 1 U - rawLogPrice φ 1 V ≤
        (maskDiagonalPrice φ 1 (P ∪ T) - d) * ((b : ℝ) + 1) + B ∧
      CorrectionMaps P T b U V) :
    ∃ C : ℝ, ∀ n : ℕ, ∃ R Q : Raw.{0} I ℂ, R.coeff ≠ 0 ∧ Q.coeff ≠ 0 ∧
      rawLogPrice φ 1 R - rawLogPrice φ 1 Q ≤ C ∧ EqualityMaps P T (Fin n) R Q := by
  apply bounded_filter_induction φ P T hK hd (B := B)
  · exact equalityMaps_one P T
  · intro b R Q hmaps
    obtain ⟨U, V, hU, hV, hc, hC⟩ := hcorr b
    exact ⟨U, V, hU, hV, hc, filter_step_maps (Classical.choice inferInstance) hmaps hC⟩

end
end Sunflower
end Combinatorics
end OAI
end

section
-- module Solutions.OAIQ552.Sunflower_Placement_Sites
attribute [-instance] _root_.OAI.Combinatorics.Sunflower.Placement.instNontrivialSiteQ552
attribute [-simp] _root_.OAI.Combinatorics.Sunflower.Placement.coe_embedding _root_.OAI.Combinatorics.Sunflower.Placement.image_endsA _root_.OAI.Combinatorics.Sunflower.Placement.image_endsB _root_.OAI.Combinatorics.Sunflower.Placement.position_a _root_.OAI.Combinatorics.Sunflower.Placement.position_b _root_.OAI.Combinatorics.Sunflower.Placement.position_z
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Sites, groups, and fibers for the planar sunflower placement. -/

namespace OAI
namespace Combinatorics
namespace Sunflower
namespace Placement

variable {n : ℕ}

private theorem zero_ne_one : (0 : Fin (n + 2)) ≠ 1 := by
  intro h
  have h' := congrArg Fin.val h
  simp at h'

private theorem sat_ne_zero (i : Fin n) : i.succ.succ ≠ (0 : Fin (n + 2)) := by
  intro h
  have h' := congrArg Fin.val h
  simp at h'

private theorem sat_ne_one (i : Fin n) : i.succ.succ ≠ (1 : Fin (n + 2)) := by
  intro h
  have h' := congrArg Fin.val h
  simp at h'

theorem fiber_zero : fiber (0 : Fin (n + 2)) = Finset.univ.image a := by
  ext s
  rcases s with j | (j | i)
  · exact iff_of_true (mem_fiber.mpr (group_a j)) (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
  · simp [group, a, zero_ne_one.symm]
  · simp [group, a]

theorem fiber_one : fiber (1 : Fin (n + 2)) = Finset.univ.image b := by
  ext s
  rcases s with j | (j | i)
  · simp [group, b]
  · exact iff_of_true (mem_fiber.mpr (group_b j)) (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
  · simp [group, b, sat_ne_one]

@[simp] theorem fiber_satellite (i : Fin n) : fiber i.succ.succ = {z i} := by
  ext s
  rcases s with j | (j | k)
  · simp [group, z, (sat_ne_zero i).symm]
  · simp [group, z, (sat_ne_one i).symm]
  · simp [group, z]

theorem fiber_nonempty (g : Fin (n + 2)) : (fiber g).Nonempty := by
  refine Fin.cases ?_ (fun g' => ?_) g
  · exact ⟨a 0, mem_fiber.mpr rfl⟩
  refine Fin.cases ?_ (fun i => ?_) g'
  · exact ⟨b 0, mem_fiber.mpr rfl⟩
  · exact ⟨z i, mem_fiber.mpr rfl⟩

theorem group_surjective : Function.Surjective (@group n) :=
  fun g => let ⟨s, hs⟩ := fiber_nonempty g; ⟨s, mem_fiber.mp hs⟩

end Placement
end Sunflower
end Combinatorics
end OAI
end

section
-- module Solutions.OAIQ552.Sunflower_Planar
attribute [-simp] _root_.OAI.Combinatorics.Sunflower.Placement.coe_embedding _root_.OAI.Combinatorics.Sunflower.Placement.image_endsA _root_.OAI.Combinatorics.Sunflower.Placement.image_endsB _root_.OAI.Combinatorics.Sunflower.Placement.position_a _root_.OAI.Combinatorics.Sunflower.Placement.position_b _root_.OAI.Combinatorics.Sunflower.Placement.position_z
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The finite planar configurations used for the anchor and satellite rules. -/

noncomputable section
open scoped Classical Pointwise
open OAI.LinearAlgebra.SpectralBooks

namespace OAI
namespace Combinatorics
namespace Sunflower
namespace Planar

theorem xy_add (x y u v : ℝ) : xy x y + xy u v = xy (x+u) (y+v) := by
  ext i
  fin_cases i <;> rfl

theorem dist_xy (x y u v : ℝ) :
    dist (xy x y) (xy u v) = Real.sqrt ((x-u)^2 + (y-v)^2) := by
  simp [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq]

@[simp] theorem dist_xy_horiz (x u y : ℝ) : dist (xy x y) (xy u y) = |x-u| := by
  simp [dist_xy, Real.sqrt_sq_eq_abs]

@[simp] theorem dist_xy_vert (x y v : ℝ) : dist (xy x y) (xy x v) = |y-v| := by
  simp [dist_xy, Real.sqrt_sq_eq_abs]

theorem meanWidth_congr {S T : Finset Plane} (h : S = T) (hS : S.Nonempty) (hT : T.Nonempty) :
    meanWidth S hS = meanWidth T hT := by subst T; rfl

theorem meanWidth_rectangle (a b c d : ℝ) :
    meanWidth (rectangle a b c d) (rectangle_nonempty ..) = |a-b| + |c-d| := by
  let : DecidableEq Plane := Classical.decEq _
  let H : Finset Plane := {xy a 0,xy b 0}
  let V : Finset Plane := {xy 0 c,xy 0 d}
  have he : H + V = rectangle a b c d := by
    ext z
    simp only [H,V,rectangle,Finset.mem_add,Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨x, (rfl|rfl), y, (rfl|rfl), rfl⟩ <;> simp [xy_add]
    · rintro (rfl|rfl|rfl|rfl)
      · exact ⟨_,Or.inl rfl,_,Or.inl rfl, by simp [xy_add]⟩
      · exact ⟨_,Or.inl rfl,_,Or.inr rfl, by simp [xy_add]⟩
      · exact ⟨_,Or.inr rfl,_,Or.inl rfl, by simp [xy_add]⟩
      · exact ⟨_,Or.inr rfl,_,Or.inr rfl, by simp [xy_add]⟩
  have h := meanWidth_add H V (Finset.insert_nonempty _ _) (Finset.insert_nonempty _ _)
  have hH : H.Nonempty := Finset.insert_nonempty _ _
  have hV : V.Nonempty := Finset.insert_nonempty _ _
  refine (meanWidth_congr he.symm _ (hH.add hV)).trans ?_
  simpa only [H,V,meanWidth_pair,dist_xy_horiz,dist_xy_vert] using h

private theorem vertical_mem_of_convex {C : Set Plane} (hC : Convex ℝ C) {x a y b : ℝ}
    (ha : a ≤ y) (hb : y ≤ b) (h1 : xy x a ∈ C) (h2 : xy x b ∈ C) : xy x y ∈ C := by
  have hseg : y ∈ segment ℝ a b := by rw [segment_eq_Icc (ha.trans hb)]; exact ⟨ha,hb⟩
  obtain ⟨s,t,hs,ht,hst,hy⟩ := hseg
  have h := hC h1 h2 hs ht hst
  have he : s • xy x a + t • xy x b = xy x y := by
    ext i
    fin_cases i
    · change s*x+t*x = x
      rw [← add_mul,hst,one_mul]
    · exact hy
  rwa [he] at h

private theorem horizontal_mem_of_convex {C : Set Plane} (hC : Convex ℝ C) {a x b y : ℝ}
    (ha : a ≤ x) (hb : x ≤ b) (h1 : xy a y ∈ C) (h2 : xy b y ∈ C) : xy x y ∈ C := by
  have hseg : x ∈ segment ℝ a b := by rw [segment_eq_Icc (ha.trans hb)]; exact ⟨ha,hb⟩
  obtain ⟨s,t,hs,ht,hst,hx⟩ := hseg
  have h := hC h1 h2 hs ht hst
  have he : s • xy a y + t • xy b y = xy x y := by
    ext i
    fin_cases i
    · exact hx
    · change s*y+t*y = y
      rw [← add_mul,hst,one_mul]
  rwa [he] at h

theorem xy_mem_hull_vpair (x : ℝ) {a y b : ℝ} (ha : a ≤ y) (hb : y ≤ b) :
    xy x y ∈ convexHull ℝ (↑({xy x a, xy x b} : Finset Plane) : Set Plane) :=
  vertical_mem_of_convex (convex_convexHull ℝ _) ha hb
    (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))

theorem xy_mem_hull_hpair {a x b : ℝ} (y : ℝ) (ha : a ≤ x) (hb : x ≤ b) :
    xy x y ∈ convexHull ℝ (↑({xy a y, xy b y} : Finset Plane) : Set Plane) :=
  horizontal_mem_of_convex (convex_convexHull ℝ _) ha hb
    (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))

theorem xy_mem_hull_rectangle {a x b c y d : ℝ} (ha : a ≤ x) (hb : x ≤ b)
    (hc : c ≤ y) (hd : y ≤ d) :
    xy x y ∈ convexHull ℝ (rectangle a b c d : Set Plane) := by
  apply horizontal_mem_of_convex (convex_convexHull ℝ _) ha hb
  all_goals
    apply vertical_mem_of_convex (convex_convexHull ℝ _) hc hd <;>
      apply subset_convexHull ℝ _ <;> simp [rectangle]

private theorem vertical_offset_cost {y t h : ℝ} (hy : y ≤ 1) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) (hh : t ≤ |h|) :
    y + t^2/4 ≤ Real.sqrt (h^2 + y^2) := by
  apply Real.le_sqrt_of_sq_le
  have hth : t^2 ≤ h^2 := by simpa only [sq_abs] using (sq_le_sq₀ ht0 (abs_nonneg h)).2 hh
  have htt : t^2 ≤ 1 := by nlinarith [mul_nonneg ht0 (sub_nonneg.mpr ht1)]
  nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hy),
    mul_nonneg (sq_nonneg t) (sub_nonneg.mpr htt)]

theorem meanWidth_triangle_vertical_lower {a z y t : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hz : t ≤ |a-z|) :
    1+t^2/4 ≤ meanWidth {xy a 0,xy a 1,xy z y} (Finset.insert_nonempty _ _) := by
  rw [meanWidth_triangle, dist_xy_vert, dist_xy, dist_comm (xy z y), dist_xy]
  have h₁ := vertical_offset_cost (h := a-z) (y := 1-y) (by linarith) ht0 ht1 hz
  have h₂ := vertical_offset_cost (h := a-z) hy1 ht0 ht1 hz
  simp only [zero_sub, neg_sq, abs_neg, abs_one]
  linarith

end Planar
end Sunflower
end Combinatorics
end OAI
end
end

section
-- module Solutions.OAIQ552.Sunflower_Placement
attribute [-instance] _root_.OAI.Combinatorics.Sunflower.Placement.instNontrivialSiteQ552
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The planar anchor and satellite placement

The anchor lines are one unit tall and slightly more than one unit apart.
The satellites have evenly spaced heights.  The perturbation of the right
anchor is quadratic in the distance from the left anchor to the satellites. -/

noncomputable section
open scoped Classical
open OAI.LinearAlgebra.SpectralBooks OAI.Combinatorics.Sunflower.Planar

namespace OAI
namespace Combinatorics
namespace Sunflower
namespace Placement

variable {n : ℕ}

theorem height_nonneg (j : Fin (n+2)) : 0 ≤ height j := by unfold height; positivity

theorem height_le_one (j : Fin (n+2)) : height j ≤ 1 := by
  rw [height, div_le_one (by positivity)]
  exact_mod_cast Nat.le_of_lt_succ j.isLt

theorem row_spacing {i j : Fin n} (hij : i < j) :
    offset n < height (interior j) - height (interior i) := by
  have h : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hij
  simp only [offset, height, interior, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
  have d : 0 < (n:ℝ)+1 := by positivity
  field_simp
  linarith

theorem width_eq (S : Finset (Site n)) (h : S.Nonempty) :
    width S = meanWidth (S.map (embedding n)) h.map := by simp [width, h]

private theorem width_of_hull {S : Finset (Site n)} {V : Finset Plane} (hV : V.Nonempty)
    (hVS : V ⊆ S.map (embedding n))
    (hh : (↑(S.map (embedding n)) : Set Plane) ⊆ convexHull ℝ (V : Set Plane)) :
    width S = meanWidth V hV := by
  have hs : S.Nonempty := Finset.map_nonempty.mp (hV.mono hVS)
  rw [width_eq _ hs]
  have h := meanWidth_union_of_subset_convexHull hV hh
  refine (meanWidth_congr ?_ _ _).trans h
  ext p
  simp only [Finset.mem_union]
  exact ⟨Or.inr, fun hp ↦ hp.elim (fun hv ↦ hVS hv) id⟩

@[simp] theorem width_endsA (n : ℕ) : width (endsA n) = 1 := by
  rw [width_eq (endsA n) (Finset.insert_nonempty _ _)]
  simp [meanWidth_pair]
@[simp] theorem width_endsB (n : ℕ) : width (endsB n) = 1 := by
  rw [width_eq (endsB n) (Finset.insert_nonempty _ _)]
  simp [meanWidth_pair]

private theorem position_in_rect (s : Site n) :
    position s ∈ convexHull ℝ (rectangle 0 (spanX n) 0 1 : Set Plane) := by
  have h := (offset_lt_spanX n).le
  have h' := (offset_pos n).le
  rcases s with j | j | i <;> apply xy_mem_hull_rectangle <;>
    first | exact height_nonneg _ | exact height_le_one _ | linarith

private theorem rectangle_eq_ends (n : ℕ) :
    rectangle 0 (spanX n) 0 1 = ((endsA n ∪ endsB n).map (embedding n)) := by
  ext p
  simp only [rectangle, Finset.map_union, image_endsA, image_endsB, Finset.mem_insert,
    Finset.mem_singleton, Finset.mem_union]
  tauto

theorem width_of_corners {S : Finset (Site n)} (h : endsA n ∪ endsB n ⊆ S) :
    width S = 1 + spanX n := by
  have hsub : rectangle 0 (spanX n) 0 1 ⊆ S.map (embedding n) := by
    rw [rectangle_eq_ends]
    exact Finset.map_subset_map.mpr h
  have hh : (↑(S.map (embedding n)) : Set Plane) ⊆
      convexHull ℝ (rectangle 0 (spanX n) 0 1 : Set Plane) := by
    intro p hp
    obtain ⟨s, -, rfl⟩ := Finset.mem_map.mp hp
    exact position_in_rect s
  rw [width_of_hull (rectangle_nonempty ..) hsub hh, meanWidth_rectangle]
  simp [abs_of_pos (by linarith [one_lt_spanX n] : 0 < spanX n), add_comm]

@[simp] theorem width_univ (n : ℕ) : width (Finset.univ : Finset (Site n)) = 1 + spanX n :=
  width_of_corners (Finset.subset_univ _)


private theorem width_fiber_of_anchor (u : Fin (n+2) → Site n) (x : ℝ)
    (hu : ∀ j, position (u j) = xy x (height j)) :
    width (Finset.univ.image u) = 1 := by
  have he (j : Fin (n+2)) : xy x (height j) ∈ (Finset.univ.image u).map (embedding n) :=
    Finset.mem_map.mpr ⟨u j, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩, hu _⟩
  have hsub : {xy x 0,xy x 1} ⊆ (Finset.univ.image u).map (embedding n) := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · simpa only [height_zero] using he 0
    · obtain rfl := Finset.mem_singleton.mp hp
      simpa only [height_top] using he (Fin.last (n+1))
  have hh : (↑((Finset.univ.image u).map (embedding n)) : Set Plane) ⊆
      convexHull ℝ (↑({xy x 0,xy x 1} : Finset Plane) : Set Plane) := by
    intro p hp
    obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hs
    change position (u j) ∈ _
    rw [hu]
    exact xy_mem_hull_vpair x (height_nonneg _) (height_le_one _)
  rw [width_of_hull (Finset.insert_nonempty _ _) hsub hh, meanWidth_pair]
  simp

@[simp] theorem width_fiber_zero (n : ℕ) : width (fiber (0 : Fin (n+2))) = 1 := by
  rw [fiber_zero]
  exact width_fiber_of_anchor a 0 position_a

@[simp] theorem width_fiber_one (n : ℕ) : width (fiber (1 : Fin (n+2))) = 1 := by
  rw [fiber_one]
  exact width_fiber_of_anchor b (spanX n) position_b

@[simp] theorem width_singleton (s : Site n) : width {s} = 0 := by
  rw [width_eq _ (Finset.singleton_nonempty _)]
  simpa using meanWidth_pair (position s) (position s)

theorem width_groups_sum (n : ℕ) : ∑ g : Fin (n+2), width (fiber g) = 2 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  norm_num

theorem deficit_pos (n : ℕ) :
    0 < width (Finset.univ : Finset (Site n)) - ∑ g : Fin (n+2), width (fiber g) := by
  rw [width_univ, width_groups_sum]
  linarith [one_lt_spanX n]

theorem bracket_copy (i : Fin n) :
    width (bracket i ∪ {z i}) = width (bracket i) := by
  let V := (bracket i).map (embedding n)
  have hb : (bracket i).Nonempty := Finset.insert_nonempty _ _
  have hV : V.Nonempty := hb.map
  have hV' : V =
      {xy 0 (height (interior i)), xy (spanX n) (height (interior i))} := by simp [V,bracket]
  have hh : (↑(({z i} : Finset _).map (embedding n)) : Set Plane) ⊆
      convexHull ℝ (V : Set Plane) := by
    intro p hp
    have hp' : p = position (z i) := by simpa using hp
    rw [hp', position_z, hV']
    exact xy_mem_hull_hpair _ (offset_pos n).le (offset_lt_spanX n).le
  have hh' := meanWidth_union_of_subset_convexHull hV hh
  rw [width_eq _ (hb.mono Finset.subset_union_left), width_eq _ hb]
  refine (meanWidth_congr ?_ _ _).trans hh'
  ext p
  simp [V]

private theorem triangle_bound (u : Fin (n+2) → Site n) (x : ℝ) (i : Fin n)
    (hu : ∀ j, position (u j) = xy x (height j)) (hx : offset n ≤ |x-offset n|) :
    1 + (offset n)^2/4 ≤ width {z i, u 0, u (Fin.last (n+1))} := by
  rw [width_eq _ (Finset.insert_nonempty _ _)]
  have h := meanWidth_triangle_vertical_lower (a := x) (z := offset n)
    (height_nonneg (interior i)) (height_le_one _)
    (offset_pos n).le (by linarith [offset_le_quarter n]) hx
  refine h.trans_eq (meanWidth_congr ?_ _ _)
  ext p
  simp only [Finset.map_insert,Finset.map_singleton,coe_embedding,hu,height_zero,height_top,
    position_z,Finset.mem_insert,Finset.mem_singleton]
  tauto

theorem gap_left (i : Fin n) :
    0 < width (triA i) + width (endsB n) - width (triA i ∪ endsB n) := by
  have hh : endsA n ∪ endsB n ⊆ triA i ∪ endsB n :=
    Finset.union_subset_union (Finset.subset_insert _ _) (Finset.Subset.refl _)
  rw [width_of_corners hh, width_endsB]
  have h := triangle_bound a 0 i position_a (by simpa using (le_abs_self (offset n)))
  change 1 + (offset n)^2/4 ≤ width (triA i) at h
  unfold spanX
  nlinarith [sq_pos_of_pos (offset_pos n)]

theorem gap_right (i : Fin n) :
    0 < width (triB i) + width (endsA n) - width (triB i ∪ endsA n) := by
  have hh : endsA n ∪ endsB n ⊆ triB i ∪ endsA n := by
    rw [Finset.union_comm]
    exact Finset.union_subset_union (Finset.subset_insert _ _) (Finset.Subset.refl _)
  rw [width_of_corners hh, width_endsA]
  have hx : offset n ≤ |spanX n - offset n| := by
    rw [abs_of_pos (sub_pos.mpr (offset_lt_spanX n))]
    linarith [one_lt_spanX n, offset_le_quarter n]
  have h := triangle_bound b (spanX n) i position_b hx
  change 1 + (offset n)^2/4 ≤ width (triB i) at h
  unfold spanX
  nlinarith [sq_pos_of_pos (offset_pos n)]

theorem gap_satellites {i j : Fin n} (hij : i < j) :
    0 < width (satPair i j) + width (matchPair i j) -
      width (satPair i j ∪ matchPair i j) := by
  have S : (satPair i j).Nonempty := Finset.insert_nonempty _ _
  have M : (matchPair i j).Nonempty := Finset.insert_nonempty _ _
  have hrect : (satPair i j ∪ matchPair i j).map (embedding n) =
      rectangle (offset n) 0 (height (interior i)) (height (interior j)) := by
    ext p
    simp only [satPair,matchPair,rectangle,Finset.map_union,Finset.map_insert,Finset.map_singleton,
      coe_embedding,position_z,position_a,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
    tauto
  rw [width_eq _ S, width_eq _ M, width_eq _ (S.mono Finset.subset_union_left)]
  have he := meanWidth_rectangle (offset n) 0 (height (interior i)) (height (interior j))
  rw [(meanWidth_congr hrect _ (rectangle_nonempty ..)).trans he]
  simp only [satPair,matchPair,Finset.map_insert,Finset.map_singleton,
    coe_embedding,position_z,position_a,meanWidth_pair,dist_xy_vert,
    sub_zero,abs_of_pos (offset_pos n)]
  rw [abs_of_neg (by linarith [row_spacing hij,offset_pos n] :
    height (interior i) - height (interior j) < 0)]
  linarith [row_spacing hij]

end Placement
end Sunflower
end Combinatorics
end OAI
end
end

section
-- module Solutions.OAIQ552.Sunflower_Placement_RuleSites
attribute [-instance] _root_.OAI.Combinatorics.Sunflower.Placement.instNontrivialSiteQ552
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Source and target sites of an anchor rule -/

namespace OAI
namespace Combinatorics
namespace Sunflower
namespace Placement

variable {n : ℕ} {q : Rule (Fin (n + 2))}

namespace RuleSites

variable (d : RuleSites q)

theorem disjoint (hlt : q.left ≠ q.target) (hrt : q.right ≠ q.target) :
    Disjoint (d.L ∪ d.R) d.T := by
  refine Finset.disjoint_left.mpr ?_
  intro x hx ht
  have he := mem_fiber.mp (d.target_sub ht)
  rcases Finset.mem_union.mp hx with h | h
  · exact hlt ((mem_fiber.mp (d.left_sub h)).symm.trans he)
  · exact hrt ((mem_fiber.mp (d.right_sub h)).symm.trans he)

theorem antecedent_const {α : Type*} (f : Fin (n + 2) → α) (h : f q.left = f q.right) :
    ∀ s ∈ d.L ∪ d.R, f (group s) = f q.left := by
  intro s hs
  rcases Finset.mem_union.mp hs with hL | hR
  · rw [mem_fiber.mp (d.left_sub hL)]
  · rw [mem_fiber.mp (d.right_sub hR), h]

theorem target_const {α : Type*} (f : Fin (n + 2) → α) :
    ∀ s ∈ d.T, f (group s) = f q.target :=
  fun _ hs => congrArg f (mem_fiber.mp (d.target_sub hs))

theorem works_normalize {w v : Finset (Site n) → ℝ} {D : ℝ} (hD : 0 < D)
    (h : ∀ s : Finset (Site n), s.Nonempty → v s = w s / D)
    (hw : d.Works w) : d.Works v := by
  have hp := d.hL.mono (Finset.subset_union_left (s₂ := d.R))
  rcases hw with hg | ⟨s, hs, he⟩
  · left
    rw [h _ hp, h _ d.hT, h _ (hp.mono Finset.subset_union_left), ← add_div, ← sub_div]
    exact div_pos hg hD
  · right
    exact ⟨s, hs, by rw [h _ (Finset.insert_nonempty ..), he, h _ hp]⟩

end RuleSites

end Placement
end Sunflower
end Combinatorics
end OAI
end

section
-- module Solutions.OAIQ552.Sunflower_Placement_Rules
attribute [-instance] _root_.OAI.Combinatorics.Sunflower.Binary.instNonemptyDirectionHAddNatOfNat
attribute [-simp] _root_.OAI.Combinatorics.Sunflower.maskDiagonalPrice_univ _root_.OAI.Combinatorics.Sunflower.spectralValue_add _root_.OAI.Combinatorics.Sunflower.spectralValue_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_diagonal_eq_natCast _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_diagonal_fin_eq_natCast
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The finite planar placement realizes the geometric condition for every anchor rule
and has a positive global comparison deficit, all in one complex spectral point. -/

namespace OAI
namespace Combinatorics
namespace Sunflower
namespace Placement

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor

variable {n : ℕ}

private theorem endsA_subset_fiber (n : ℕ) : endsA n ⊆ fiber 0 := by
  simp [endsA, Finset.insert_subset_iff]

private theorem endsB_subset_fiber (n : ℕ) : endsB n ⊆ fiber 1 := by
  simp [endsB, Finset.insert_subset_iff]

theorem exists_rule_sites (q : Rule (Fin (n + 2))) (hq : q ∈ anchorRules 0 1) :
    ∃ d : RuleSites q, d.Works width := by
  apply anchorRules_fin_cases (P := fun q => ∃ d : RuleSites q, d.Works width) _ _ _ _ hq
  · intro i
    refine ⟨⟨{a (interior i)}, {b (interior i)}, {z i}, by simp, by simp, by simp,
        by simp, by simp, by simp⟩, Or.inr ⟨z i, rfl, ?_⟩⟩
    change width (insert (z i) ({a (interior i)} ∪ {b (interior i)})) =
      width ({a (interior i)} ∪ {b (interior i)})
    rw [Finset.singleton_union]
    simpa only [bracket, Finset.union_singleton] using bracket_copy i
  · intro i
    refine ⟨⟨endsA n, {z i}, endsB n, by simp [endsA], by simp, by simp [endsB],
        endsA_subset_fiber n, by simp, endsB_subset_fiber n⟩, Or.inl ?_⟩
    simpa [triA, Finset.union_singleton] using gap_left i
  · intro i
    refine ⟨⟨endsB n, {z i}, endsA n, by simp [endsB], by simp, by simp [endsA],
        endsB_subset_fiber n, by simp, endsA_subset_fiber n⟩, Or.inl ?_⟩
    simpa [triB, Finset.union_singleton] using gap_right i
  · intro i j hij
    refine ⟨⟨{z i}, {z j}, matchPair i j, by simp, by simp, by simp [matchPair],
        by simp, by simp, by simp [matchPair, Finset.insert_subset_iff]⟩, Or.inl ?_⟩
    simpa [satPair] using gap_satellites hij

/-- A fixed complex point and placement for the `n+2` groups, chosen before the
alphabet or word length. -/
theorem exists_priced_placement (n : ℕ) :
    ∃ φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Site n) ℂ → _ → Prop),
      0 < 1 - ∑ g : Fin (n + 2), maskDiagonalPrice φ 1 (fiber g) ∧
      ∀ q ∈ anchorRules (0 : Fin (n + 2)) 1,
        ∃ d : RuleSites q, d.Works (maskDiagonalPrice φ 1) := by
  classical
  obtain ⟨φ, hD, hφ⟩ := exists_planar_point (embedding n)
  let D := width (Finset.univ : Finset (Site n))
  have hD' : 0 < D := by simpa [D, width_eq _ Finset.univ_nonempty] using hD
  have price (s : Finset (Site n)) (hs : s.Nonempty) :
      maskDiagonalPrice φ 1 s = width s / D := by
    simpa [maskDiagonalPrice, rawLogPrice, D, width_eq s hs,
      width_eq _ Finset.univ_nonempty] using hφ s hs
  refine ⟨φ, ?_, ?_⟩
  · simp_rw [fun g => price (fiber g) (fiber_nonempty g)]
    rw [← Finset.sum_div, sub_pos, div_lt_one hD']
    exact sub_pos.mp (deficit_pos n)
  · intro q hq
    obtain ⟨d, hd⟩ := exists_rule_sites q hq
    exact ⟨d, d.works_normalize hD' price hd⟩

end Placement
end Sunflower
end Combinatorics
end OAI
end

section
-- module Solutions.OAIQ552.Sunflower_PositiveFilter
attribute [-instance] _root_.OAI.Combinatorics.Sunflower.Placement.instNontrivialSiteQ552
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Alphabet-uniform filtering at a positive diagonal gap -/

open scoped Classical
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor

namespace OAI
namespace Combinatorics
namespace Sunflower

/-- A positive partial-diagonal gap admits equality tests at a common bounded
price for all finite alphabets. Each local matrix uses only its own control. -/
theorem exists_equality_filter {I : Type} [Fintype I] [Nonempty I] [dec : DecidableEq I]
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I ℂ → _ → Prop))
    (P T : Finset I) (hP : P.Nonempty) (hT : T.Nonempty) (hPT : Disjoint P T)
    (hg : 0 < maskDiagonalPrice φ 1 P + maskDiagonalPrice φ 1 T - maskDiagonalPrice φ 1 (P ∪ T)) :
    ∃ C : ℝ, ∀ n : ℕ, ∃ R Q : Raw.{0} I ℂ, R.coeff ≠ 0 ∧ Q.coeff ≠ 0 ∧
      rawLogPrice φ 1 R - rawLogPrice φ 1 Q ≤ C ∧ EqualityMaps P T (Fin n) R Q := by
  have hdec := Subsingleton.elim dec (Classical.decEq I)
  subst dec
  let g := maskDiagonalPrice φ 1 P + maskDiagonalPrice φ 1 T - maskDiagonalPrice φ 1 (P ∪ T)
  have hpos : 0 < g := hg
  obtain ⟨h, hh, he⟩ := exists_broadcastParameter (θ := 1) hpos
  rw [mul_one] at he
  apply exists_equality_filter_of_corrections φ P T
    (hP.mono Finset.subset_union_left) (half_pos hpos)
    (B := 2 * broadcastOverhead (Fintype.card I) h)
  intro b
  obtain ⟨U,V,hU,hV,hcor,hcost⟩ := exists_correction φ P T hP hT hPT (by omega : 0 < h) b
  refine ⟨U,V,hU,hV,hcost.trans ?_,hcor⟩
  push_cast
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  dsimp [g] at he ⊢
  linarith only [he]

end Sunflower
end Combinatorics
end OAI
end

section
-- module Solutions.OAIQ552.Sunflower_RuleDevices
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform controlled tests for the planar anchor rules

The local matrices read the control at their own site. Under a violated implication
the selected antecedent sites have one common symbol and the target sites another.
The same device preserves its return tensor when all controls agree.
-/

open scoped Classical
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor

namespace OAI
namespace Combinatorics
namespace Sunflower
namespace RuleDevices

open Comparison Placement

noncomputable section

variable {S : Type} [Fintype S] [DecidableEq S] [Nonempty S]

/-- A width-preserving copy to a single target gives an equality test. The extra
unused symbol lets every finite alphabet, including the empty one, embed in the
positive-sized label set of the copying construction. -/
private theorem copyFilter
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} S ℂ → _ → Prop))
    (P : Finset S) (s : S) (hP : P.Nonempty)
    (hw : maskDiagonalPrice φ 1 (insert s P) = maskDiagonalPrice φ 1 P) :
    ∃ B : ℝ, ∀ m : ℕ, ∃ R Q : Raw.{0} S ℂ,
      R.coeff ≠ 0 ∧ Q.coeff ≠ 0 ∧ rawLogPrice φ 1 R - rawLogPrice φ 1 Q ≤ B ∧
      EqualityMaps P {s} (Fin m) R Q := by
  obtain ⟨t, ht⟩ := hP
  refine ⟨maskDiagonalPrice φ 1 P, fun m =>
    ⟨Copy.input P s m, Copy.returned P m,
      Raw.maskDiagonal_ne_zero _ (Finset.insert_nonempty ..) _,
      Raw.maskDiagonal_ne_zero _ ⟨t, ht⟩ _,
      (Copy.cost_eq φ ⟨t, ht⟩ 1 hw m).le, ?_⟩⟩
  refine ⟨fun j u => Copy.matrix P s t m j u.castSucc, ?_⟩
  intro x y c hL hT o
  have hc : c s = y := hT s (Finset.mem_singleton_self s)
  have h := Copy.matrix_apply (z := s) ht (fun j => (c j).castSucc) x.castSucc
    (fun j hj => congrArg Fin.castSucc (hL j hj)) o
  refine h.trans ?_
  by_cases he : x = y <;> simp [hc, he]

variable {n : ℕ} {q : Rule (Fin (n+2))}
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Site n) ℂ → _ → Prop))

theorem exists_rule_device (hq : q ∈ anchorRules 0 1) (d : RuleSites q)
    (hw : d.Works (maskDiagonalPrice φ 1)) : UniformRule φ q := by
  classical
  have hP := d.hL.mono (Finset.subset_union_left (s₂ := d.R))
  have hd := (mem_anchorRules.mp hq).distinct (Fin.zero_ne_one : (0 : Fin (n+2)) ≠ 1)
  have hex : ∃ B : ℝ, ∀ m : ℕ, ∃ R Q : Raw.{0} (Site n) ℂ,
      R.coeff ≠ 0 ∧ Q.coeff ≠ 0 ∧ rawLogPrice φ 1 R - rawLogPrice φ 1 Q ≤ B ∧
      EqualityMaps (d.L ∪ d.R) d.T (Fin m) R Q := by
    rcases hw with hgap | ⟨s, hT, he⟩
    · exact exists_equality_filter φ _ _ hP d.hT (d.disjoint hd.2.1 hd.2.2) hgap
    · rw [hT]
      exact copyFilter φ _ _ hP he
  obtain ⟨B, hB⟩ := hex
  refine ⟨B, fun m => ?_⟩
  obtain ⟨R, Q, hR, hQ, hcost, M, hM⟩ := hB m
  let D : Comparison.Device (Site n) (Fin m) := ⟨R, Q, hR, hQ, M⟩
  refine ⟨D, hcost, ?_, ?_⟩
  · intro u
    funext o
    exact (hM u u (fun _ => u) (fun _ _ => rfl) (fun _ _ => rfl) o).trans (by simp [D])
  · intro f hv
    obtain ⟨he, hne⟩ := (q.not_holds_iff f).mp hv
    funext o
    exact (hM _ _ (f ∘ group) (d.antecedent_const f he) (d.target_const f) o).trans
      (by simp [hne])

/-- One spectral point supplies positive group deficit and all rule tests with
bounds chosen before the alphabet size. -/
theorem exists_devices (n : ℕ) :
    ∃ φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Site n) ℂ → _ → Prop),
      0 < 1 - ∑ g, maskDiagonalPrice φ 1 (Placement.fiber g) ∧
        ∀ q ∈ anchorRules (0 : Fin (n+2)) 1, UniformRule φ q := by
  obtain ⟨φ, hdef, hgeo⟩ := exists_priced_placement n
  refine ⟨φ, hdef, fun q hq => ?_⟩
  obtain ⟨d, hw⟩ := hgeo q hq
  exact exists_rule_device φ hq d hw

end

end RuleDevices
end Sunflower
end Combinatorics
end OAI
end

section
-- module Solutions.OAIQ552.Sunflower_Rounding
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Exponential bounds for coloring and word comparisons -/

namespace OAI
namespace Combinatorics
namespace Sunflower

/-- A uniformly random coloring with `k` colors is rainbow on a fixed `k`-set
with probability at least `3⁻ᵏ`. -/
theorem pow_self_le_three_pow_mul_factorial (k : ℕ) :
    k ^ k ≤ 3 ^ k * k.factorial := by
  have hk : 0 < (k.factorial : ℝ) := by exact_mod_cast k.factorial_pos
  have hExp : Real.exp k ≤ (3 : ℝ) ^ k := by
    calc
      Real.exp k = (Real.exp 1) ^ k := by simp
      _ ≤ 3 ^ k := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
  have h := (div_le_iff₀ hk).mp ((Real.pow_div_factorial_le_exp k (Nat.cast_nonneg k) k).trans hExp)
  exact_mod_cast h

/-- A positive coefficient of `log₂ N` in a uniform word comparison gives a
single natural base for every word length and alphabet. -/
theorem exists_natBase_of_logb_bound {ρ : ℝ} (hρ : 0 < ρ) (c : ℝ) :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ k N : ℕ,
      (0 < N → ρ * Real.logb 2 N ≤ (k : ℝ) * c) → N ≤ D ^ k := by
  obtain ⟨D, hD⟩ := exists_nat_gt ((2 : ℝ) ^ (c / ρ))
  have hpos : 0 < (D : ℝ) := (Real.rpow_pos_of_pos (by norm_num) _).trans hD
  have hD' : 0 < D := by exact_mod_cast hpos
  refine ⟨D, hD', ?_⟩
  intro k N h
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact Nat.zero_le _
  have hlog : Real.logb 2 N ≤ (c / ρ) * k := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hρ]
    simpa only [mul_comm] using h hN
  have hcard := (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2)
    (by exact_mod_cast hN)).mp hlog
  rw [Real.rpow_mul_natCast (by norm_num)] at hcard
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _) hD.le k
  exact_mod_cast hcard.trans hpow

end Sunflower
end Combinatorics
end OAI
end

section
-- module Solutions.OAIQ552.Sunflower_Transfer
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Transferring word bounds to uniform set families -/

namespace OAI
namespace Combinatorics
namespace Sunflower

/-- Ordering each rainbow member by color gives a word. A finite alphabet suffices
even when the ground type is infinite. -/
private theorem rainbow_encoding {α : Type*} [DecidableEq α] {k : ℕ}
    (G : Finset (Finset α)) (c : α → Fin k)
    (hc : ∀ A ∈ G, Function.Bijective (fun x : A => c x)) :
    ∃ (n : ℕ) (encode : G → Fin k → Fin n) (decode : Fin n → α),
      Function.Injective decode ∧
      ∀ (A : G) (x : α), x ∈ (A : Finset α) ↔ decode (encode A (c x)) = x := by
  classical
  let U := G.biUnion id
  let e (A : G) : (A : Finset α) ≃ Fin k := Equiv.ofBijective _ (hc A A.property)
  let point (A : G) (j : Fin k) : U :=
    ⟨(e A).symm j, Finset.mem_biUnion.mpr ⟨A, A.property, ((e A).symm j).property⟩⟩
  let encode (A : G) (j : Fin k) := U.equivFin (point A j)
  let decode (u : Fin U.card) : α := U.equivFin.symm u
  have hdecode (A : G) (j : Fin k) :
      decode (encode A j) = ((e A).symm j).val := by
    simp [decode, encode, point]
  refine ⟨U.card, encode, decode, Subtype.val_injective.comp U.equivFin.symm.injective, ?_⟩
  intro A x
  rw [hdecode]
  constructor
  · intro hx
    have he : (e A) ⟨x, hx⟩ = c x := rfl
    rw [← he, Equiv.symm_apply_apply]
  · intro hx
    exact hx ▸ ((e A).symm (c x)).property

/-- A rainbow subfamily of a sunflower-free family embeds as an equally large
sunflower-free family of words over one finite alphabet. -/
theorem exists_word_family_of_rainbow {α : Type*} [DecidableEq α] {k r : ℕ}
    {G F : Finset (Finset α)} (hGF : G ⊆ F) (c : α → Fin k)
    (hc : ∀ A ∈ G, Function.Bijective (fun x : A => c x))
    (hfree : ¬ HasSunflower r F) :
    ∃ (n : ℕ) (W : Finset (Fin k → Fin n)), W.card = G.card ∧ WordFree r W := by
  classical
  obtain ⟨n, encode, decode, hd, hmem⟩ := rainbow_encoding G c hc
  have hinj : Function.Injective encode := by
    intro A B hab
    apply Subtype.ext
    ext x
    rw [hmem, hmem, hab]
  let W := Finset.univ.image encode
  refine ⟨n, W, ?_, ?_⟩
  · simp [W, Finset.card_image_of_injective _ hinj]
  intro w hw hadm
  by_contra hnc
  have hwi := hadm.injective_of_not_isConstant hnc
  have hlift (i : Fin r) : ∃ A : G, encode A = w i := by
    obtain ⟨A, _, ha⟩ := Finset.mem_image.mp (hw i)
    exact ⟨A, ha⟩
  choose A hA using hlift
  have hAinj : Function.Injective (fun i => (A i : Finset α)) := by
    intro i j hij
    apply hwi
    rw [← hA i, ← hA j, Subtype.ext hij]
  have hAmem (i : Fin r) (x : α) :
      x ∈ (A i : Finset α) ↔ decode (w i (c x)) = x := by rw [← hA, hmem]
  let K := (G.biUnion id).filter fun x => ∀ i, x ∈ (A i : Finset α)
  apply hfree
  apply hasSunflower_of_indexed (K := K) (fun i => hGF (A i).property) hAinj
  intro i j hij
  ext x
  constructor
  · intro hx
    obtain ⟨hi, hj⟩ := Finset.mem_inter.mp hx
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_biUnion.mpr ⟨A i, (A i).property, hi⟩, ?_⟩
    have heq : w i (c x) = w j (c x) :=
      hd (((hAmem i x).mp hi).trans ((hAmem j x).mp hj).symm)
    rcases hadm (c x) with hall | hdistinct
    · intro t
      exact (hAmem t x).mpr ((congrArg decode (hall t i)).trans ((hAmem i x).mp hi))
    · exact (hij (hdistinct heq)).elim
  · intro hx
    have hAll := (Finset.mem_filter.mp hx).2
    exact Finset.mem_inter.mpr ⟨hAll i, hAll j⟩

universe u

/-- A uniform fixed base for finite word alphabets gives a uniform fixed base for
set families on every ground type in a specified universe. -/
theorem fixedBase_of_wordBound {r D : ℕ}
    (hWord : ∀ (k n : ℕ) (W : Finset (Fin k → Fin n)), WordFree r W → W.card ≤ D ^ k) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ (k : ℕ) (α : Type u) [DecidableEq α] (F : Finset (Finset α)),
      (∀ A ∈ F, A.card = k) → C ^ k < F.card → HasSunflower r F := by
  refine ⟨3 * max 1 D, by omega, ?_⟩
  intro k α _ F hF hlarge
  by_cases hk : k = 0
  · subst k
    simp only [pow_zero] at hlarge
    exact (hlarge.not_ge (zero_uniform_card_le_one hF)).elim
  obtain ⟨c, G, hGF, hc, hcount⟩ := exists_rainbow_subfamily (Nat.pos_of_ne_zero hk) F hF
  by_contra hfree
  obtain ⟨n, W, hcard, hW⟩ := exists_word_family_of_rainbow hGF c hc hfree
  have hG : G.card ≤ (max 1 D) ^ k :=
    hcard ▸ (hWord k n W hW).trans (Nat.pow_le_pow_left (le_max_right 1 D) _)
  apply hlarge.not_ge
  apply Nat.le_of_mul_le_mul_right (c := k.factorial) _ (Nat.factorial_pos _)
  calc
    F.card * k.factorial ≤ G.card * k ^ k := hcount
    _ ≤ (max 1 D) ^ k * (3 ^ k * k.factorial) :=
      Nat.mul_le_mul hG (pow_self_le_three_pow_mul_factorial k)
    _ = (3 * max 1 D) ^ k * k.factorial := by rw [mul_pow]; ac_rfl

end Sunflower
end Combinatorics
end OAI
end

section
-- module Solutions.OAIQ552.Sunflower_FixedBase
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The fixed-base Erdős–Rado sunflower theorem -/

open scoped Classical BigOperators
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor

namespace OAI
namespace Combinatorics
namespace Sunflower

/-- For each number of petals, the planar configuration gives one base for all
word lengths and all finite alphabets. -/
theorem fixedBase_words (r : ℕ) (hr : 3 ≤ r) :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ (k m : ℕ) (W : Finset (Fin k → Fin m)),
      WordFree r W → W.card ≤ D ^ k := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 2 := ⟨r - 2, by omega⟩
  obtain ⟨φ, hgap, htests⟩ := RuleDevices.exists_devices n
  let rules := anchorRules (0 : Fin (n + 2)) 1
  let cost (q : Rule (Fin (n + 2))) : ℝ :=
    if h : q ∈ rules then (htests q h).choose else 0
  let ρ := 1 - ∑ j, maskDiagonalPrice φ 1 (Placement.fiber j)
  obtain ⟨D, hD, hbound⟩ := exists_natBase_of_logb_bound (ρ := ρ) hgap (∑ q ∈ rules, cost q)
  refine ⟨D, hD, fun k m W hfree => hbound k W.card (fun hpos => ?_)⟩
  have hfiber (j : Fin (n + 2)) :
      Comparison.fiber Placement.group j = Placement.fiber j := by
    ext s
    simp only [Comparison.mem_fiber, Placement.mem_fiber]
  have hc := Comparison.wordComparison φ Placement.group Placement.group_surjective 0 1
    Fin.zero_ne_one W (Finset.card_pos.mp hpos) hfree cost (by
      intro q hq
      simpa only [cost, dite_eq_left (show q ∈ rules from hq)] using (htests q hq).choose_spec m)
  simpa only [ρ, rules, hfiber] using hc

universe u

/-- A family of more than `C ^ k` distinct `k`-sets contains an `r`-sunflower.
The natural base is chosen before the uniformity and ground type. -/
theorem erdosRadoSunflower_oai (r : ℕ) (hr : 3 ≤ r) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ (k : ℕ) (α : Type u) (F : Finset (Finset α)),
      (∀ A ∈ F, A.card = k) → C ^ k < F.card →
      ∃ G ⊆ F, G.card = r ∧ ∃ K : Finset α,
        ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = K := by
  obtain ⟨D, _, hword⟩ := fixedBase_words r hr
  obtain ⟨C, hC, hsets⟩ := fixedBase_of_wordBound.{u} (D := D) hword
  exact ⟨C, hC, fun k α F => hsets k α F⟩

end Sunflower
end Combinatorics
end OAI
end

theorem solution.{u} : type_of% @OAI.Combinatorics.Sunflower.erdosRadoSunflower_oai.{u} := @OAI.Combinatorics.Sunflower.erdosRadoSunflower_oai.{u}
