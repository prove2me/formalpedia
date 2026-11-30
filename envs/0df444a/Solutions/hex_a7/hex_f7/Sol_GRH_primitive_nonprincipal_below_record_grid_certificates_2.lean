-- Prove2me | solution 2 for GRH.primitive_nonprincipal_below_record_grid_certificates
-- status  : ACCEPTED   (prove)
-- author  : @hacv16
-- created : 2026-11-29T21:52:57.178029+00:00
-- url     : https://prove2.me/submissions/8858dfbc-0435-4c7f-a433-de5714cd66f2

/-
SPDX-License-Identifier: Apache-2.0
The compact-route proof below is adapted from Prove2Me accepted submission
5cb94522-8d39-4209-8865-3d4178322be2 by dbenbenn, itself a faithful port of
lsernau/grh-lean, commit72fead102f663d5c7a407964a13dc0cf9d977207,
grh-compact/src/New/Main.lean (New.grh). Changes: preserve this independent
proof route as local helper declarations; replace its terminal solution with
the exact finite-grid certificate target, using the proved completeness iff.
No source proof body is weakened or replaced by an additional hypothesis.
-/
import Theorems.hex_6e.hex_67.Thm_GRH_dirichlet_band_nonzero_iff_cofinal_finite_grids
import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.DirectSum.Internal
import Mathlib.Algebra.GradedMonoid
import Mathlib.Algebra.Group.Action.Units
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.Lie.Basic
import Mathlib.Algebra.LieRinehartAlgebra.Defs
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.NonAssoc.LieAdmissible.Defs
import Mathlib.Algebra.NonAssoc.PreLie.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Group.Cone
import Mathlib.Algebra.Order.Quantale
import Mathlib.Algebra.Order.Ring.Cast
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Pointwise.Stabilizer
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Algebra.Ring.Action.Basic
import Mathlib.Algebra.Ring.Action.End
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Algebra.Ring.CentroidHom
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Reproducing
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
import Mathlib.CategoryTheory.Action.Concrete
import Mathlib.CategoryTheory.Countable
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Basic
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Grp
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FinEnum
import Mathlib.Data.FunLike.Fintype
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Int.Star
import Mathlib.Data.Rat.Star
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.GroupTheory.SpecificGroups.KleinFour
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.RootSystem.Defs
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.CMField
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Ideal.Basic
import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.NumberTheory.NumberField.Units.Basic
import Mathlib.NumberTheory.RamificationInertia.Valuation
import Mathlib.Order.CompletePartialOrder
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.RepresentationTheory.Basic
import Mathlib.RepresentationTheory.Invariants
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Bialgebra.Hom
import Mathlib.RingTheory.Coalgebra.Hom
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.IdealFilter.Basic
import Mathlib.RingTheory.IsGaloisGroup.Defs
import Mathlib.RingTheory.LittleWedderburn
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.Valuation.Discrete.Basic
import Mathlib.RingTheory.Valuation.Extension
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Tactic.Algebra.Basic
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Have
import Mathlib.Tactic.Monotonicity.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Qify
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.TopologicalAbelianization
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.Algebra.Nonarchimedean.Basic
import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.Topology.Algebra.ValuativeRel.ValuativeTopology
import Mathlib.Topology.Algebra.Valued.ValuationTopology
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Separation.CompletelyRegular
import Definitions.hex_22.hex_43.Def_GRHLeanT001
import Theorems.hex_4c.hex_d1.Thm_GRHLean_entireL_ne_zero_of_primeError_le
import Theorems.hex_87.hex_ce.Thm_GRHLean_eventually_primeError_le_rpow

section
-- module Solutions.GRHLean.Lib.General.NumberTheory.QuadField
attribute [-instance] _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! General lemmas of algebraic number theory (textbook or folklore).

This file: Imaginary quadratic field Q(√-d): degree, CM structure, integers, different, quadratic
character. -/

noncomputable section

open _root_.NumberField _root_.Complex _root_.Polynomial _root_.NumberField.InfinitePlace _root_.Module _root_.IntermediateField _root_.AddChar


variable {N} [NeZero N] (χ : DirichletCharacter ℂ N) (d : ℕ) [Fact d.Prime]

lemma chiK_eq_legendreSym (n : ℕ) : chiK d n = legendreSym d n := by simp [chiK, legendreSym]

attribute [local simp] neg_eq_self NeZero.ne NeZero.pos mul_pow RingOfIntegers.ext_iff
attribute [local simp ←] ofReal_pow

end

end GRHLean
end

section
-- module Solutions.GRHLean.New.Data.Different
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Set-up for this proof: records of the data and parameters of this proof, names for its objects.

Set-up for this proof: dictionaries between two encodings of the same objects.

This file: Parameters N₀, d; fields K, E; infinite places as a group; CM type. Dictionary between
places, Galois elements and residue classes; counts of all infinite places of E and of those
congruent to 1 modulo N₀. Permutation of infinite
places of E by an automorphism of ℂ over K. Roots of unity of K(ζ) are powers of ζ; the norm to K.
Different of K(ζ) over K and ℚ, monogenicity, imaginary generator, its size. -/

noncomputable section

section

open _root_.NumberField _root_.Polynomial _root_.IsCyclotomicExtension _root_.jacobiSym _root_.NumberField.InfinitePlace _root_.GRHLean.IsAlgClosed _root_.IsAlgClosed _root_.Polynomial.cyclotomic
  _root_.NeZero _root_.IsMulCommutative

namespace Parameters

variable (P : Parameters) (s) {p : ℕ}

attribute [local grind] _root_.GRHLean.Parameters
attribute [local grind! .] _root_.GRHLean.Parameters.instHeegD
/-- Every prime p dividing N₁ divides (d + 1)/4, the norm of (1 + √−d)/2. -/
lemma dvd_norm_c₀ {s} (hp : p.Prime) (h : p ∣ P.N₁ s) : p ∣ (P.d + 1) / 4 := (hp.dvd_or_dvd
  (m := 2 ^ 3) (.trans (by grind [hp.dvd_mul, hp.dvd_of_dvd_pow, dvd_trans, towerDeg]) (P.5.1.trans
  ⟨1, by grind [PrimeSevenModEight]⟩))).elim (by grind [hp.dvd_of_dvd_pow ·, dvd_trans,
  PrimeSevenModEight]) id

/-- Every prime p dividing N₁ = 3^c 2^s N₀ has χ_K(p) = (p/d) = 1, so it splits in K = ℚ(√−d). -/
lemma chiK_eq_one_of_dvd {s} (hp : p.Prime) (h : p ∣ P.N₁ s) : chiK P.d p = 1 := by
  rw [chiK_eq_legendreSym, legendreSym.to_jacobiSym, mod_right', (Nat.mod_eq_sub_iff one_pos _).2,
    ← one_left (4 * p - 1), ← mod_left' (Int.add_emod_right 1 _)] <;>
    grind [hp.pos, Nat.mul_dvd_of_dvd_div, dvd_norm_c₀, =_ div_four_left, PrimeSevenModEight]

lemma coprime_N₁_d : (P.N₁ s).Coprime P.d :=
  (P.4.coprime_iff_not_dvd.2 ((P.chiK_eq_one_of_dvd P.4).mt (by simp [chiK]))).symm

end Parameters

open _root_.GRHLean.Finset _root_.Finset _root_.Fintype _root_.IsCoprime _root_.ZMod

end

end

end GRHLean
end

section
-- module Solutions.GRHLean.TopCut.Level1
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

/-! The top of the compact GRH proof, cut for prove2.me. The source proves the goal in
`New/Main.lean` as `New.grh`, from `eventually_primeError_le_rpow` (`New/Main.lean`) and
`entireL_ne_zero_of_primeError_le` (`New/Endgame/OneSidedCriterion.lean`), which are published as
statements stated exactly as in the source; `New.grh` and the goal keep the source's proofs. -/

namespace GRHLean
open GRHLean

section Main
open _root_.DirichletCharacter _root_.Real _root_.GRHLean.Finset _root_.Finset _root_.Filter _root_.GRHLean.Parameters _root_.ZMod _root_.Module

/-- `New/Main.lean`'s `New.grh`, with the source's proof (one `simp` call names `NeZero.ne`, which the
source's larger import set supplied). -/
lemma New.grh : DirichletLNonvanishingRightOfHalf := fun q _ χ ρ hρ pole zero ↦ by
  -- `51` gives `ε < 1 / 100` and `8 ε + 1 / 2 < re ρ`
  set ε := (ρ.re ⊓ 1 - 2⁻¹) / 51
  -- pass to the modulus `N₀ = 18480 q` and the class `N₀ / 2 - 1`, whose square is `1`
  have induced : entireL (χ.changeLevel (dvd_mul_left q 18480)) ρ = 0 := by
    rw [entireL]
    grind [LFunction_changeLevel, changeLevel_eq_one_iff]
  refine entireL_ne_zero_of_primeError_le (β := 8 * ε + 2⁻¹) (by grind)
    (.of_mul_eq_one (9240 * q - 1) (by grind [natCast_self (18480 * q)]) :
    IsUnit (9240 * q - 1 : ZMod (_ * q))) (fun d h ↦ ?_) ρ (by grind) _ induced
  -- each prime `d` of the class gives parameters, and `eventually_primeError_le_rpow` is the bound
  -- that is asked for
  let P := mk _ d ⟨q, rfl⟩ d.2 (by
    simp [← natCast_eq_zero_iff, h]; norm_cast; simp [↓natCast_eq_zero_iff, ← mul_assoc,
      mul_dvd_mul_iff_right, NeZero.ne])
  exact ⟨⟨P.instHeegD.2, (P.coprime_N₁_d 0).coprime_mul_right⟩,
    eventually_primeError_le_rpow P (by grind)⟩

/-- The goal, as `Goal.lean` proves it (`LFunction_ne_zero_of_half_lt_re` is `New.grh` in `Main.lean`). -/
theorem dirichlet_zero_free_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : (1 / 2 : ℝ) < s.re) (hpole : ¬ (χ = 1 ∧ s = 1)) :
    DirichletCharacter.LFunction χ s ≠ 0 :=
  New.grh q χ s hs (not_and_or.mp hpole)

end Main

end GRHLean
end


/- The finite-grid completeness equivalence turns the independently assembled
compact-route nonvanishing result into the original exact certificate target.
The primitive hypothesis is part of the target but is not required by this route. -/
theorem solution
    (d : ℕ) [NeZero d] (ψ : DirichletCharacter ℂ d) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1)
    (h : ℕ) : ∃ m : ℕ, GRH.DirichletGrid.Passes ψ
      (1/2 + ((0.8749570698:ℝ)-1/2)/((h:ℝ)+1)) (0.8749570698:ℝ) ((h:ℝ)+1) m := by
  apply (GRH.dirichlet_band_nonzero_iff_cofinal_finite_grids d ψ hψ
    (0.8749570698:ℝ) (by norm_num) (by norm_num)).mp ?_ h
  intro z hz _
  exact GRHLean.dirichlet_zero_free_bound ψ hz (by
    intro hp
    exact hψ hp.1)
