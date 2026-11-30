-- Prove2me | solution 1 for GRHLean.sobolev_chain
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-28T22:51:52.437552+00:00
-- url     : https://prove2.me/submissions/7599874e-e8c1-4f18-8c3f-97ae82c728b1

import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.DirectSum.Internal
import Mathlib.Algebra.GradedMonoid
import Mathlib.Algebra.Lie.Basic
import Mathlib.Algebra.LieRinehartAlgebra.Defs
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.NonAssoc.LieAdmissible.Defs
import Mathlib.Algebra.NonAssoc.PreLie.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Group.Cone
import Mathlib.Algebra.Order.Quantale
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Algebra.Ring.CentroidHom
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Reproducing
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
import Mathlib.Data.FinEnum
import Mathlib.Data.FunLike.Fintype
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.GroupTheory.SpecificGroups.KleinFour
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.RootSystem.Defs
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.Order.CompletePartialOrder
import Mathlib.RepresentationTheory.Basic
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Bialgebra.Hom
import Mathlib.RingTheory.Coalgebra.Hom
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.LittleWedderburn
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.Valuation.Discrete.Basic
import Mathlib.RingTheory.Valuation.Extension
import Mathlib.Tactic.Have
import Mathlib.Tactic.Monotonicity.Basic
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.Algebra.Nonarchimedean.Basic
import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.Topology.Algebra.ValuativeRel.ValuativeTopology
import Mathlib.Topology.Algebra.Valued.ValuationTopology
import Mathlib.Topology.Connected.Separation
import Definitions.hex_a7.hex_a9.Def_GRHLeanT000

section
-- module Solutions.GRHLean.Lib.General.Analysis.ZpowSum
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! General lemmas (textbook or folklore) of algebraic number theory, commutative algebra and
analysis.

This file: General facts on differents, root discriminants; ramified ideals divide the different.
One-dimensional Sobolev trace inequality, iterated at a cube corner for families. -/

open _root_.Ideal _root_.Set _root_.ENNReal _root_.Fintype _root_.Function _root_.MeasureTheory _root_.Module _root_.NumberField _root_.MeasureTheory.Measure

open scoped _root_.Algebra _root_.Polynomial

variable (K) {L} [Field K] [Field L] [NumberField K] [NumberField L] [IsTotallyComplex K] {x : 𝓞 L}

/-- One-dimensional Sobolev trace inequality: for g differentiable at every point of [0, ε], 0 <
ε ≤ 1, with values in a real inner product space, ‖g(0)‖² ≤ (2/ε) ∫₀^ε (‖g‖² + ‖g'‖²). -/
lemma sobolev_trace {E} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {g : ℝ → E} {b : ℝ → _} {ε}
    (hε : 0 < ε) (hε' : ε ≤ 1) (h : ∀ t ∈ Icc 0 ε, ∃ c, HasDerivAt g c t ∧ ‖c‖ ≤ b t) :
    ‖g 0‖ₑ ^ 2 ≤ ∫⁻ t in Icc 0 ε, .ofReal (2 / ε * (‖g t‖ ^ 2 + b t ^ 2)) := by
  choose! g' h k using h; let := HasDerivAt.continuousOn h
  grw [← setLIntegral_mono', ← addHaar_image_le_lintegral_abs_det_fderiv _ _ (h · · |>.norm_sq.mul
    ((hasDerivAt_id _).sub_const ε) |>.hasDerivWithinAt.mul_const ε⁻¹), ← intermediate_value_Icc
    hε.le (by fun_prop)] <;> simp [↓ofReal_le_ofReal_iff', ne_of_gt, abs_of_pos, field, *]
  grw [← k, abs_add_le, (abs_mul ..).le, mul_le_of_le_one_right, ← add_sq_le] <;>
    grind [abs_sq, abs_real_inner_le_norm]

/-- Let measurable f_i(x, ω), i words in L, have ‖∂_d f_i‖ ≤ Λ∑_l ‖f_{li}‖ on the cube [0, ε]^D,
0 < ε ≤ 1, for almost all ω. If ∬‖f_i‖² ≤ K on the cube for |i| ≤ |D|, then ∫‖f_∅(0, ω)‖² ≤
(2(1+(|L|Λ)²)/ε)^{|D|}K. -/
lemma sobolev_chain_oai {Ω I L D} [MeasurableSpace Ω] {σ : Measure Ω} [SFinite σ] [Fintype L] [Fintype
    I] [Fintype D] (f : _ → (D → ℝ) → Ω → EuclideanSpace ℂ I) (hm : ∀ i, Measurable ↿(f i)) {ε Λ K}
    (hε : 0 < ε) (hε' : ε ≤ 1) (hd : ∀ᵐ ω ∂σ, ∀ i d x t, update x d t ∈ Icc 0 (fun _ ↦ ε) → ∃ c,
    HasDerivAt (update x d · |> f i <| ω) c t ∧ ‖c‖ ≤ ∑ l : L, Λ * ‖f (l :: i) (update x d t) ω‖) :
    (∀ i, i.length ≤ card D → ∫⁻ x in Icc 0 fun _ ↦ ε, ∫⁻ ω, ‖f i x ω‖ₑ ^ 2 ∂σ ≤ K) → ∫⁻ ω, ‖f [] 0
    ω‖ₑ ^ 2 ∂σ ≤ .ofReal ((2 / ε * (1 + (card L * Λ) ^ 2)) ^ card D) * K := by
  simp_rw [volume_pi, ← pi_univ_Icc, restrict_pi_pi, lintegral_eq_lmarginal_univ 0, card]
  refine' Finset.univ.induction (by simp) (fun d s e ih K h ↦ (ih (id ..) fun i _ ↦ _).trans_eq _) K
  grw [lmarginal, ← restrict_pi_pi, setLIntegral_mono' _ fun y _ ↦ (lintegral_mono_ae (hd.mono
    fun ω hd ↦ (sobolev_trace hε hε' (hd i d (updateFinset 0 _ y) · ∘ by
    simp_all [Pi.le_def, updateFinset_def]; grind)).trans_eq' (by congr; simp [e, updateFinset]))
    ).trans_eq (lintegral_lintegral_swap (by fun_prop)), restrict_pi_pi, sq_sum_le_card_mul_sum_sq]
  any_goals simp (disch := intros; with_unfolding_all first | positivity | fun_prop) [lmarginal,
    mul_pow, ↓lmarginal_insert' _ _ e, lintegral_finsetSum, ofReal_add, ofReal_sum_of_nonneg] at h ⊢
  grw [h, h] <;> grind; simp [*]; ring

end GRHLean
end

theorem solution.{u_1, u_2, u_3, u_4} : type_of% @GRHLean.sobolev_chain_oai.{u_1, u_2, u_3, u_4} := @GRHLean.sobolev_chain_oai.{u_1, u_2, u_3, u_4}
