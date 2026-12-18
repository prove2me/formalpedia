-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Width.of_saturated_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:57:11.953017+00:00
-- url     : https://prove2.me/submissions/3b021673-ac78-4fc9-a19d-7c5bbb342a53

import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Module.Field
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Analysis.BoxIntegral.UnitPartition
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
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
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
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
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.WithTop
import Definitions.hex_c1.hex_29.Def_OAIQ852BL015
import Theorems.hex_de.hex_b6.Thm_OAI_NumberTheory_Beal_Band_lid_zero_q852
import Theorems.hex_12.hex_52.Thm_OAI_NumberTheory_Beal_ProbeCalculus_Read_UB_sup_left_q852
import Theorems.hex_c2.hex_50.Thm_OAI_NumberTheory_Beal_ProbeCalculus_Read_cost_tap_id_atom_up_q852
import Theorems.hex_08.hex_80.Thm_OAI_NumberTheory_Beal_ProbeCalculus_World_HasTapMod_sub_q852
import Theorems.hex_40.hex_77.Thm_OAI_NumberTheory_Beal_ProbeCalculus_World_sees_finset_sup_q852
import Theorems.hex_91.hex_7e.Thm_OAI_NumberTheory_Beal_ProbeCalculus_World_sees_left_q852
import Theorems.hex_fd.hex_a8.Thm_OAI_NumberTheory_Beal_ProbeCalculus_World_sees_right_q852
import Theorems.hex_11.hex_4f.Thm_OAI_NumberTheory_Beal_ScaledModel_RealizesProfile_sub_q852
import Theorems.hex_13.hex_3a.Thm_OAI_NumberTheory_Beal_ScaledModel_RealizesProfile_up_of_exact_q852
import Theorems.hex_1a.hex_0b.Thm_OAI_NumberTheory_Beal_Width_Slices_price_q852
import Theorems.hex_ec.hex_bc.Thm_OAI_NumberTheory_Beal_WindowPrice_System_C_transfer_q852
import Theorems.hex_9f.hex_83.Thm_OAI_NumberTheory_Beal_WindowPrice_Tap_sees_read_q852

section
-- module Solutions.OAIQ852BL.Beal_Angle
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal
open Cone

namespace Angle
variable (g : Angle)

lemma omega_pos : 0 < g.ω := by
  rw [g.omega_eq]
  have := g.pos
  positivity

lemma left_lt_mid : g.left.hi < g.mid.lo :=
  g.left_lt_wide.trans_le (Sector.le_iff.mp g.mid_le_wide).1

lemma mid_lt_right : g.mid.hi < g.right.lo :=
  lt_of_le_of_lt (Sector.le_iff.mp g.mid_le_wide).2 g.wide_lt_right

lemma left_lt_right : g.left.hi < g.right.lo :=
  (g.left_lt_mid.trans g.mid.lt).trans g.mid_lt_right

end Angle
end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Angle_Small
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.leaf_hi _root_.OAI.NumberTheory.Beal.Angle.leaf_lo _root_.OAI.NumberTheory.Beal.Cone.Env.atom_rel _root_.OAI.NumberTheory.Beal.Cone.Env.local_atom _root_.OAI.NumberTheory.Beal.Cone.Env.pi_rel _root_.OAI.NumberTheory.Beal.Cone.Env.prod_rel _root_.OAI.NumberTheory.Beal.Cone.Env.rel_refl _root_.OAI.NumberTheory.Beal.Cone.Env.typed_atom _root_.OAI.NumberTheory.Beal.Cone.Rows.env_atom _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.LocalModel.μShape_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mk_rep _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.res_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.typed_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.res_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.has_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.Width.Family.packet_angle _root_.OAI.NumberTheory.Beal.Width.widen_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
## Making small equal-mass sectors

Continuation of `OAI.NumberTheory.Beal.Angle`. Establish the equalities by solving for
the three endpoint pairs separately by continuity. Keep all three near 0.
-/

section
noncomputable section

namespace OAI.NumberTheory.Beal.Angle
open Cone

private lemma abs_error (u : ℝ) : |sin u - u| ≤ |u|^3 := by
  let s := Real.sqrt (1+u^2)
  change |u/s - u| ≤ _
  have hs : 1 ≤ s := Real.one_le_sqrt.mpr (by nlinarith)
  have hsq : s^2 = 1 + u^2 := Real.sq_sqrt (by positivity)
  have hs0 : 0 < s := by linarith
  rw [div_sub' hs0.ne', abs_div, abs_of_pos hs0, div_le_iff₀ hs0]
  calc |u - s*u| = |u| * (s-1) := by
        rw [abs_sub_comm, show s*u - u = u * (s-1) by ring, abs_mul,
          abs_of_nonneg (sub_nonneg.mpr hs)]
    _ ≤ |u| * u^2 := mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg _)
    _ ≤ |u| ^ 3 * s := by
        rw [← sq_abs u, ← pow_succ']
        exact le_mul_of_one_le_right (by positivity) hs

variable {η R : ℝ}

private lemma interval
    (he : 0 < η) (hR : R = (1+η)*(η^2/100)) (hR' : R ≤ η/24)
    (c : ℝ) (hc : |c| ≤ η/8) :
    ∃ I : Sector, c-R < I.lo ∧ I.hi < c+R ∧ I.mass = η^2/100 := by
  have hR0 : 0 < R := by rw [hR]; positivity
  have err (u : ℝ) (hu : |u| ≤ η/6) : |sin u - u| ≤ (η/6)^3 :=
    (abs_error u).trans (pow_le_pow_left₀ (abs_nonneg _) hu 3)
  let f (r : ℝ) := (sin (c+r) - sin (c-r))/2
  have low : f 0 < η^2/100 := by simp [f] <;> positivity
  have high : η^2/100 < f R := by
    have h₁ := err (c+R) (by rw [abs_le]; constructor <;> linarith [abs_le.mp hc])
    have h₂ := err (c-R) (by rw [abs_le]; constructor <;> linarith [abs_le.mp hc])
    unfold f
    linarith [abs_le.mp h₁, abs_le.mp h₂, pow_pos he 3]
  have cont : Continuous f := by unfold f sin; fun_prop (disch := intro; positivity)
  obtain ⟨r, ⟨hr, hr'⟩, hm⟩ :=
    intermediate_value_Ioo hR0.le cont.continuousOn ⟨low, high⟩
  refine ⟨⟨c-r,c+r,by linarith⟩, sub_lt_sub_left hr' c, by simpa using hr',
    (Sector.mass_eq _).trans hm⟩

private lemma share {x y z r₁ r₂ r : ℝ} (he : 0 < η)
    (hR : R ≤ η/24) (hR' : R ≤ η^2/50)
    (x₁ : -η/8-R ≤ x) (x₂ : x ≤ -η/8+R)
    (y₁ : η/8-R ≤ y) (y₂ : y ≤ η/8+R)
    (z₁ : -R ≤ z) (z₂ : z ≤ R)
    (hr : 0 ≤ r) (heq : r₁+r₂=r) (hv : r₁*x+r₂*y=r*z) :
    r₁ ∈ Set.Icc ((1-η)/2*r) ((1+η)/2*r) ∧ r₂ ∈ Set.Icc ((1-η)/2*r) ((1+η)/2*r) := by
  have hy : η/6 ≤ y-x := by linarith
  have key : |r₁-r₂| ≤ r*η := by
    apply le_of_mul_le_mul_right ?_ (show 0 < y-x by linarith)
    rw [← abs_of_pos (show 0 < y-x by linarith)] -- both sides
    rw [← abs_mul, abs_of_pos (show 0 < y-x by linarith)]
    have e : (r₁-r₂)*(y-x) = r*(x+y-2*z) := by
      linear_combination -2 * hv + (x+y) * heq
    rw [e, abs_mul, abs_of_nonneg hr, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hr
    have ηhy := mul_le_mul_of_nonneg_left hy he.le
    rw [abs_le]
    constructor <;> linarith
  rw [abs_le] at key
  constructor <;> constructor <;> linarith

theorem exists_angle (he : 0 < η) (he' : η ≤ 1/10) :
    ∃ g : Angle, g.η = η := by
  obtain ⟨R,hReq⟩ := @exists_eq ℝ ((1+η)*(η^2/100))
  have hR0 : 0 < R := by rw [hReq]; positivity
  have hR' : R ≤ η^2/50 := by
    rw [hReq]
    linarith [mul_le_mul_of_nonneg_right he' (sq_nonneg η)]
  have hR : R ≤ η/24 := by linarith [mul_le_mul_of_nonneg_left he' he.le]
  obtain ⟨l, l₁, l₂, lm⟩ := interval he hReq hR (-η/8) (by rw [abs_le]; constructor <;> linarith)
  obtain ⟨r, r₁, r₂, rm⟩ := interval he hReq hR (η/8) (by rw [abs_le]; constructor <;> linarith)
  obtain ⟨m, m₁, m₂, mm⟩ := interval he hReq hR 0 (by rw [abs_zero]; positivity)
  exact ⟨{
    η := η
    pos := he
    small := he'
    ω := η^2/100
    omega_eq := rfl
    all := ⟨-1,1,by norm_num⟩
    left := l
    right := r
    mid := m
    wide := ⟨-R,R,by linarith⟩

    left_le := by simp only [Sector.le_iff]; constructor <;> linarith
    right_le := by simp only [Sector.le_iff]; constructor <;> linarith
    mid_le_wide := by simp only [Sector.le_iff]; constructor <;> linarith
    wide_le := by simp only [Sector.le_iff]; constructor <;> linarith
    all_lo := le_rfl
    all_hi := le_rfl
    left_lt_wide := by dsimp; linarith
    wide_lt_right := by dsimp; linarith
    mass_left := lm
    mass_right := rm
    mass_mid := mm
    mass_wide_le := by
      rw [Sector.mass_eq, ← hReq]
      simp only [neg_sq, neg_div]
      have : R / Real.sqrt (1 + R^2) ≤ R :=
        div_le_self hR0.le (Real.one_le_sqrt.mpr (by nlinarith))
      linarith
    mean_lo := by dsimp; linarith
    mean_hi := by dsimp; linarith
    radii_wide := fun hx hy hz =>
      share he hR hR' (l₁.le.trans hx.1) (hx.2.trans l₂.le)
        (r₁.le.trans hy.1) (hy.2.trans r₂.le) hz.1 hz.2
  }, rfl⟩

end OAI.NumberTheory.Beal.Angle
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_RawProducts
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Saturation.instIsDirectedOrderElemChartIci _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Saturation.instPreorderChart _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.instNeBotChartCharts _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.instNonemptySamples _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {D : ι → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
variable {E : ι → Type} [∀ i, Finite (E i)] [∀ i, Nonempty (E i)]
variable {Γ : Ctx L C} {Δ : Ctx L D} {Θ : Ctx L E}
variable {I J : Sector} {s t : ι → Plane}
variable {f : ∀ i, D i → C i} {e : ∀ i, D i ≃ C i}
variable {x x' : ∀ i, C i → X i} {y : ∀ i, C i → Y i}

variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

variable [Costs]

section

variable {κ : Type} [Fintype κ] {X : κ → ι → Type}
    [∀ j i, Finite (X j i)] [∀ j i, AddCommGroup (X j i)]

theorem Ctx.inc_pi {C : κ → ι → Type}
    [∀ j i, Finite (C j i)] [∀ j i, Nonempty (C j i)]
    (Γ : ∀ j, Ctx L (C j)) (P : ∀ j, Raw L (X j))
    (x : ∀ j i, C j i → X j i) :
    (Ctx.pi Γ).inc (Raw.pi P) (fun i z j => x j i (z j)) =
      ∑ j, (Γ j).inc (P j) (x j) := by
  have he : ((Ctx.pi Γ).att (Raw.pi P) (fun i z j => x j i (z j))).Iso
      (Ctx.pi (fun j => (Γ j).att (P j) (x j)))
      (fun _ => Equiv.arrowProdEquivProdArrow ..) :=
    ⟨Eventually.of_forall fun _ _ _ _ => forall_and,
     Eventually.of_forall fun _ => by
       simp only [pi_b, att_b, Raw.pi, Body.comap_add, Body.comap_sum,
         Body.comap_comap, Finset.sum_add_distrib]
       rfl⟩
  unfold inc
  rw [← he.price, price_pi, price_pi, Raw.seed_price_pi, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib]

end
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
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

theorem assigns_pi {κ : Type} [Finite κ] {X : κ → ι → Type}
    {A : ∀ j i, Env (X j i)} {x : W.Val (fun i => ∀ j, X j i)} :
    W.Assigns (fun i => Env.pi (fun j => A j i)) x ↔
      ∀ j, W.Assigns (A j) (fun i w => x i w j) := by
  simp_rw [assigns_iff]
  rw [local_pi, at_pi, forall_and]

end World
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ProbeTap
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

namespace World

omit [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]

theorem assigns_shiftSeq_iff (hx : W.Assigns A x) :
    (W.shiftSeq s).Assigns A x ↔ W.AtSeq (-s) x := by
  rw [assigns_shift, and_iff_right hx.loc]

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

theorem shift_mask (a b c : Plane) (h : J ≤ I) :
    (mask J a b : Probe L I X).shift c = mask J (a+c) (b+c) := by
  rw [mask, mask, shift_focus _ _ _ h, shift_tap]

end Probe
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ReadLogic
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.instNonemptySamples _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mk_rep _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.res_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.cost_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.res_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.cost_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.has_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.sees_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.sees_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.discount _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.fee _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.pull _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.strip _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.off_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.page_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.start_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.tap_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.top_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.weight_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.win_scale _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_discount _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_tap _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_win _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.discount_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pull_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pure_strip _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_one _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.strip_run _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero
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

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {R S : Read L A} {p q : ProbeRequest L X} {x x' : W.Val X}

variable [Costs]

namespace World

theorem sees_finset_sup {κ : Type*} {d : Finset κ} {R : κ → Read L A} :
    W.Sees (d.sup R) x ↔ W.Assigns A x ∧ ∀ j ∈ d, W.Sees (R j) x := by
  classical
  induction d using Finset.induction with
  | empty => simp
  | @insert j d hj ih =>
    rw [Finset.sup_insert,sees_sup,ih,Finset.forall_mem_insert]
    exact and_left_comm

end World

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ReadBounds
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.instNonemptySamples _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mk_rep _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.res_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.res_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.cost_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.has_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.sees_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.sees_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.discount _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.fee _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.pull _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.strip _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.off_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.page_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.start_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.tap_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.top_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.weight_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.win_scale _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_discount _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_tap _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_win _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.discount_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pull_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pure_strip _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_one _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.strip_run _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero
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

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {R S T R' S' : Read L A} {d e : Asymptotic u}
variable {x : ∀ i, D i → X i}

namespace Read

variable [Costs]

theorem ub_finset_sup {κ : Type*} {d : Finset κ} {R S : κ → Read L A} {e : κ → Asymptotic u}
    (h : ∀ j ∈ d, (R j).UB (S j) (e j)) :
    (d.sup R).UB (d.sup S) (d.sum e) := by
  classical
  induction d using Finset.induction with
  | empty => simpa using ub_refl (⊥ : Read L A)
  | @insert j d hj ih =>
    rw [Finset.sup_insert, Finset.sup_insert, Finset.sum_insert hj]
    exact (h j (by simp)).sup (ih fun k hk => h k (by simp [hk]))

end Read

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ReadComap
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.instNonemptySamples _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {R S T R' S' : Read L A} {d e : Asymptotic u}
variable {x : ∀ i, D i → X i}

variable [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]

variable [Costs]

namespace Read
open _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World

theorem cost_comap {f : ∀ i, Y i ≃ X i}
    (hf : ∀ᶠ i in u, (B i).IsIso (A i) (f i))
    (R : Read L A) :
    (R.comap (fun i => f i) : Read L B).cost = R.cost := by
  have he : (Ctx.base L A).Iso (Ctx.base L B) f := by
    refine ⟨hf, Eventually.of_forall fun i => ?_⟩
    rw [Ctx.base_b, Ctx.base_b, Body.comap_tap]
    apply le_antisymm <;> apply Body.tap_mono
    · exact fun _ _ h => (f i).injective h
    · exact fun _ _ h => congrArg (f i) h
  rw [cost, cost, Ctx.eval_comap (Ctx.assigns_base ..)]
  exact he.eval R (fun _ => id)

end Read

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ReadModel
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.instNonemptySamples _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]
variable [∀ i, Finite (Z i)] [∀ i, Nonempty (Z i)]
variable {R S : Read L A} {x : ∀ i, D i → X i}

namespace Read
open Ctx

variable [Costs] {r : Rig L X B}

theorem models_basic {b : ∀ i, Body (L.lab i) (X i)} :
    R.Models (.basic b) ↔ R.Realizes b := by
  unfold Models Realizes
  refine forall_congr' fun D => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun Γ => forall_congr' fun x => imp_congr_right fun hx => ?_
  have e : (Γ.more (fun i => (b i).comap (x i))).Iso (Γ.run (.basic b) x)
      (fun _ => Equiv.prodPUnit _) :=
    ⟨.of_forall fun _ _ _ _ => ⟨And.left, fun h => ⟨h, Env.rel_refl⟩⟩,
      .of_forall fun _ => by
        simp only [run_b, Rig.basic_b, more_b, Body.comap_add, Body.comap_comap]
        rfl⟩
  rw [e.price, Rig.basic_fee, sub_zero]

end Read

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ReadInterpolation
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.instNonemptySamples _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.LocalModel.μShape_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mk_rep _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.res_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.res_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.cost_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.has_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.sees_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.sees_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.discount _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.fee _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.pull _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.strip _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.off_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.page_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.start_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.tap_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.top_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.weight_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.win_scale _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_discount _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_tap _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_win _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.discount_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pull_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pure_strip _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_one _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.strip_run _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero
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

theorem interp_finset_sup {κ : Type*} {d : Finset κ} {R₀ R₁ Rm : κ → Read L A}
    (h : ∀ j ∈ d, Interp t (R₀ j) (R₁ j) (Rm j)) :
    Interp t (d.sup R₀) (d.sup R₁) (d.sup Rm) := by
  classical
  induction d using Finset.induction with
  | empty => simpa using interp_refl t (⊥ : Read L A)
  | @insert j d hj ih =>
    simp only [Finset.sup_insert]
    exact (h j (by simp)).sup (ih fun k hk => h k (by simp [hk]))

section
variable {R S : Read L A} {b c bm : ∀ i, Body (L.lab i) (X i)}

theorem interp_of_slide
    (h : R.Realizes b) (k : S.Realizes c) (hm : Rm.Realizes bm)
    (he : ∀ᶠ i in u, Body.Slide t (b i) (c i) (bm i)) :
    Interp t R S Rm := by
  exact Blend.interp ⟨_, _, _, _, _, models_basic.mpr h, models_basic.mpr k,
    models_basic.mpr hm, he.mono (fun _ hi => hi.comap _), by simp⟩

end

theorem interp_tap (f : ∀ i, X i → Y i) (h : c = (1 - t) • a + t • b) :
    Interp t (tap a f : Read L A) (tap b f) (tap c f) := by
  subst c
  exact interp_of_slide (realizes_tap ..) (realizes_tap ..) (realizes_tap ..)
    (.of_forall fun _ => Body.slide_tap ..)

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
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ReadProduct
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

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {R S T R' S' : Read L A} {d e : Asymptotic u}
variable {x : ∀ i, D i → X i}

variable [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]
variable {y : ∀ i, H i → Y i}

variable [Costs]

namespace Ctx
open _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read

theorem eval_prod (hx : Γ.Assigns A x) (hy : Δ.Assigns B y)
    (S : Read L A) (T : Read L B) :
    (Γ.prod Δ).eval (S.left B ⊔ T.right A) (grid x y) =
      Γ.eval S x + Δ.eval T y := by
  rw [sup_comm, eval_sup_right hx hy, eval_left hx (hy.ext (Δ.request_ext T.rep y)),
    add_comm]

end Ctx

namespace Read
open Ctx

theorem cost_prod (R : Read L A) (S : Read L B) :
    (R.left B ⊔ S.right A).cost = R.cost + S.cost := by
  rw [cost_on_prod, eval_prod (assigns_base ..) (assigns_base ..)]; rfl

end Read

section Pi

variable {κ : Type} [Fintype κ] {X : κ → ι → Type}
variable [∀ j i, Finite (X j i)] [∀ j i, Nonempty (X j i)]
variable {A : ∀ j i, Env (X j i)}

omit [Costs] in
theorem Ctx.base_pi (L : Series u) (A : ∀ j i, Env (X j i)) :
    base L (fun i => Env.pi (fun j => A j i)) =
      pi (fun j => base L (A j)) := by
  refine Ctx.ext rfl ?_
  funext i
  simp only [pi_b, base_b, Body.comap_tap, Function.id_comp]
  exact tap_pi ..

open _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World

theorem Read.sup_pi (R : ∀ j, Read L (A j)) :
    (Finset.univ.sup (fun j => (R j).comap (fun _ x => x j)) :
      Read L (fun i => Env.pi (fun j => A j i))) =
      Read.mk _ (ProbeRequest.pi (fun j => (R j).rep)) := by
  refine ext fun W x hx => ?_
  simp only [sees_finset_sup, Finset.mem_univ, forall_true_left,
    sees_mk, hx, true_and, ProbeRequest.pi, supplies_pi]
  refine forall_congr' fun j => ?_
  rw [sees_comap, and_iff_right hx]
  conv_lhs => rw [← Read.mk_rep (R j)]
  rw [sees_mk, and_iff_right (assigns_pi.mp hx j)]
  exact Eventually.of_forall fun _ _ _ _ h => h j

end Pi

theorem Read.cost_pi {κ : Type} [Fintype κ] {X : κ → ι → Type}
    [∀ j i, Finite (X j i)] [∀ j i, Nonempty (X j i)]
    {A : ∀ j i, Env (X j i)}
    (R : ∀ j, Read L (A j)) :
    (Finset.univ.sup (fun j => (R j).comap (fun _ x => x j)) :
      Read L (fun i => Env.pi (fun j => A j i))).cost =
        ∑ j, (R j).cost := by
  rw [sup_pi, cost, Ctx.eval_mk (Ctx.assigns_base ..), Ctx.base_pi]
  exact Ctx.inc_pi (fun j => Ctx.base L (A j))
    (fun j => (R j).rep.P) (fun j => (R j).rep.f)

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ReadingLaws
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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

theorem At.cool (hx : W.At a x) (h : ∀ r, temp r b ≤ temp r a) :
    W.At b x :=
  Internal.World.At.cool hx h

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

theorem assigns_pi {κ : Type} [Finite κ] {X : κ → ι → Type}
    {A : ∀ j i, Env (X j i)} {x : W.Val (fun i => ∀ j, X j i)} :
    W.Assigns (fun i => Env.pi (fun j => A j i)) x ↔
      ∀ j, W.Assigns (A j) (fun i w => x i w j) :=
  Internal.World.assigns_pi

end World

/-! ## Worlds and probe logic -/

/-! ## Length, lattice, defect -/

namespace Probe

variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
variable {P Q R : Probe L I X}

/-! ## Pull and transfer -/

/-! ## Sector restrictions -/

theorem res_pull (Q : Probe L I Y) (a : Plane) (f : ∀ i, X i →+ Y i) (h : J ≤ I) :
    (Q.pull a f).res J = (Q.res J).pull a f :=
  Internal.Probe.res_pull Q a f h

/-! ## Focus -/

theorem shift_focus (P : Probe L J X) (a b : Plane) (h : J ≤ I) :
    (P.focus I a).shift b = (P.shift b).focus I (a+b) :=
  Internal.Probe.shift_focus P a b h

/-! ## Masks -/

theorem shift_mask (a b c : Plane) (h : J ≤ I) :
    (mask J a b : Probe L I X).shift c = mask J (a+c) (b+c) :=
  Internal.Probe.shift_mask a b c h

end Probe

/-! ## Reading order and logic -/

/-! ## Read bounds -/

namespace Read

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {R S T R' S' : Read L A} {d e : Asymptotic u}

theorem ub_finset_sup {κ : Type*} {d : Finset κ} {R S : κ → Read L A} {e : κ → Asymptotic u}
    (h : ∀ j ∈ d, (R j).UB (S j) (e j)) :
    (d.sup R).UB (d.sup S) (d.sum e) :=
  Internal.Read.ub_finset_sup h

/-! ## Basic costs -/

/-! ## Substitution -/

variable [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]

theorem cost_comap {f : ∀ i, Y i ≃ X i}
    (hf : ∀ᶠ i in u, (B i).IsIso (A i) (f i))
    (R : Read L A) :
    (R.comap (fun i => f i) : Read L B).cost = R.cost :=
  Internal.Read.cost_comap hf R

/-! ## Products, decoupling and fresh variables -/

theorem cost_prod (R : Read L A) (S : Read L B) :
    (R.left B ⊔ S.right A).cost = R.cost + S.cost :=
  Internal.Read.cost_prod R S

theorem cost_pi {κ : Type} [Fintype κ] {X : κ → ι → Type}
    [∀ j i, Finite (X j i)] [∀ j i, Nonempty (X j i)]
    {A : ∀ j i, Env (X j i)}
    (R : ∀ j, Read L (A j)) :
    (Finset.univ.sup (fun j => (R j).comap (fun _ x => x j)) :
      Read L (fun i => Env.pi (fun j => A j i))).cost =
        ∑ j, (R j).cost :=
  Internal.Read.cost_pi R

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

theorem interp_finset_sup {κ : Type*} {d : Finset κ} {R₀ R₁ Rm : κ → Read L A}
    (h : ∀ j ∈ d, Interp t (R₀ j) (R₁ j) (Rm j)) :
    Interp t (d.sup R₀) (d.sup R₁) (d.sup Rm) :=
  Internal.Read.interp_finset_sup h

theorem interp_tap (f : ∀ i, X i → Y i) (h : c = (1 - t) • a + t • b) :
    Interp t (tap a f : Read L A) (tap b f) (tap c f) :=
  Internal.Read.interp_tap f h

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
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_zero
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

theorem hasTapMod_const (W : World L) (c : Cut) (d : ℝ) (m : ℕ) (x : ι → 𝓞 K) :
    W.HasTapMod c d m (fun i _ => x i) where
  typed := typed_const ..
  floor := at_const ..
  send _ _ := has_const ..

@[simp] theorem hasTapMod_zero : W.HasTapMod c d m (0 : W.Val (fun _ => 𝓞 K)) :=
  hasTapMod_const _ _ _ _ 0

theorem HasTapMod.dvd (hx : W.HasTapMod c d m x) (h : n ∣ m) :
    W.HasTapMod c d n x where
  typed := hx.typed
  floor := hx.floor
  send φ hφ := hx.send φ <| by
    obtain ⟨k, rfl⟩ := h
    intro i z
    rw [mul_smul, hφ]

theorem HasTapMod.map {K' : Type} [Field K']
    (hx : W.HasTapMod c d m x) (f : ι → (𝓞 K →+ 𝓞 K')) :
    W.HasTapMod c d m (fun i w => f i (x i w)) where
  typed := hx.typed.map _
  floor := hx.floor.map _
  send φ hφ := hx.send (fun i => (φ i).comp (f i)) (by
    intro i z
    rw [AddMonoidHom.comp_apply, map_nsmul, hφ])

theorem HasTapMod.mul_left (hx : W.HasTapMod c d m x) (a : 𝓞 K) :
    W.HasTapMod c d m (fun i w => a * x i w) :=
  hx.map fun _ => AddMonoidHom.mulLeft a

theorem hasTapMod_sum {κ : Type*} {x : κ → W.Val (fun _ => 𝓞 K)} {s : Finset κ}
    (h : ∀ j ∈ s, W.HasTapMod c d m (x j)) :
    W.HasTapMod c d m (∑ j ∈ s, x j) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert j s hj hs =>
    rw [Finset.sum_insert hj]
    exact (h j (by simp)).add <| hs (fun k hk => h k (by simp [hk]))

theorem hasTapMod_pointwise_sum {κ : Type*} {x : κ → W.Val (fun _ => 𝓞 K)} {s : Finset κ}
    (h : ∀ j ∈ s, W.HasTapMod c d m (x j)) :
    W.HasTapMod c d m (fun i w => ∑ j ∈ s, x j i w) := by
  simpa only [← Finset.sum_apply] using hasTapMod_sum h

/-- Exact sector taps allow division by any nonzero scalar.
To recover a finite image, choose an auxiliary quotient in which the scaled
residue distinguishes that image. -/
theorem HasTapMod.of_mul [NumberField K] {a : 𝓞 K}
    (hx : W.HasTapMod c d 0 (fun i w => a * x i w)) (ha : a ≠ 0) :
    W.HasTapMod c d 0 x where
  typed := hx.typed.of_factors <| .of_forall fun _ _ _ => mul_left_cancel₀ ha
  floor := hx.floor.of_factors <| .of_forall fun _ _ _ => mul_left_cancel₀ ha
  send {G} _ _ φ _ := by
    let p (i : ι) := Ideal.span {a * Nat.card (G i)}
    have (i : ι) : Finite (𝓞 K ⧸ p i) :=
      Ideal.finiteQuotientOfFreeOfNeBot _ (by simp [p, ha, Nat.card_pos.ne'])
    let q (i : ι) := (Ideal.Quotient.mk (p i)).toAddMonoidHom
    refine has_mask_of_ker_le c.le
      (fun i => (q i).comp (AddMonoidHom.mulLeft a)) φ ?_ (hx.send_exact q)
    intro i z hz
    have : a * Nat.card (G i) ∣ a * z :=
      Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz)
    obtain ⟨t, rfl⟩ := (mul_dvd_mul_iff_left ha).mp this
    rw [← nsmul_eq_mul, map_nsmul, card_nsmul_eq_zero']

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

theorem add (hx : L.RealizesProfile W c f x) (hy : L.RealizesProfile W c f y) :
    L.RealizesProfile W c f (x+y) :=
  ⟨hx.typed.add hy.typed, hx.floor.add hy.floor,
    by simpa only [Pi.add_apply, map_add] using! hx.has.add hy.has⟩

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

end ScaledModel.RealizesProfile
end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_SectorTap_Interpolation
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.LocalModel.μShape_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.discount _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.fee _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.pull _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.strip _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.off_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.page_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.start_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.tap_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.top_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.weight_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.win_scale _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_discount _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_tap _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_win _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.discount_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pull_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pure_strip _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_one _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.strip_run _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero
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

end OAI.NumberTheory.Beal.ProbeCalculus.Read
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Packet_Sees
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Calibration.State.X_splice _root_.OAI.NumberTheory.Beal.Calibration.State.Z_splice _root_.OAI.NumberTheory.Beal.Calibration.State.scale_ask _root_.OAI.NumberTheory.Beal.Calibration.State.splice_splice _root_.OAI.NumberTheory.Beal.Calibration.Tree.Frame.slots_erase _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.Jets.freq_zero _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.exact_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.unitDet_std _root_.OAI.NumberTheory.Beal.Packet.markers_zero _root_.OAI.NumberTheory.Beal.Packet.scale_marker _root_.OAI.NumberTheory.Beal.Packet.scale_markers _root_.OAI.NumberTheory.Beal.Packet.scale_tap _root_.OAI.NumberTheory.Beal.Packet.scale_taps _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.cp_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.cp_one _root_.OAI.NumberTheory.Beal.ScaledModel.cp_zero _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.Weighted.mem_overPrimes _root_.OAI.NumberTheory.Beal.Width.Family.packet_angle _root_.OAI.NumberTheory.Beal.Width.Family.packet_leaf _root_.OAI.NumberTheory.Beal.Width.Family.packet_stage _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.strip _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.off_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.page_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.start_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.tap_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.top_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.weight_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.win_scale _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pure_strip _root_.OAI.NumberTheory.Beal.WindowPrice.Test.strip_run _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.abv_ofHom _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Packet
open NumberField OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus WindowPrice

variable {K : Type} [Field K] [NumberField K] {q : ℕ} {A : Type} [Fintype A]
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
variable (P : Packet K q A) {x : W.Val (fun _ => P.Assign)}
variable {a : A} {s : Slot K} {u : A → 𝓞 K} {h : ℝ} {m : ℕ}

theorem sees_tap :
    W.Sees ((P.tap u h m).read L) x ↔ W.Assigns (fun _ => P.env) x ∧
      ∀ i, W.HasTapMod P.angle.cut h m (fun k w => P.row u i (x k w)) := by
  rw [tap, Test.read_sum, World.sees_finset_sup_q852]
  simp only [Test.read_tap, Tap.sees_read_q852, rowTap, Finset.mem_univ, forall_true_left]
  exact and_congr_right fun hx => forall_congr' fun _ => and_iff_right hx

theorem sees_taps {B : Matrix A A (𝓞 K)} {h : A → ℝ} :
    W.Sees ((P.taps B h m).read L) x ↔ W.Assigns (fun _ => P.env) x ∧
      ∀ a i, W.HasTapMod P.angle.cut (h a) m (fun k w => P.row (B a) i (x k w)) := by
  rw [taps, Test.read_sum, World.sees_finset_sup_q852]
  exact and_congr_right fun hx => by simp only [P.sees_tap, hx, Finset.mem_univ,
    forall_true_left, true_and]

theorem sees_markers_iff {slots : A → Multiset (Slot K)} :
    W.Sees ((P.markers slots h).read L) x ↔ W.Assigns (fun _ => P.env) x ∧
      ∀ a, ∀ s ∈ slots a, W.Sees ((P.marker a s h).read L) x := by
  rw [markers, Test.read_sum, World.sees_finset_sup_q852]
  refine and_congr_right fun hx => forall_congr' fun a => ?_
  rw [forall_prop_of_true (Finset.mem_univ _)]
  induction slots a using Multiset.induction_on with
  | empty => simp [hx]
  | cons s m ih => simp [ih, forall_eq_or_imp]

/-- Recognizing the marker reading with zero lid slope. -/
theorem read_marker (L : ScaledModel v κ) (a : A) (s : Slot K) (h : ℝ) :
    (P.marker a s h).read L =
      Finset.univ.sup fun b => Finset.univ.sup fun i =>
        (P.markerWin a s b i).read L (P.angle.leaf s.band) h 0 := by
  simp only [marker, Test.read_sum, Test.read_win, Win.slope_one (w :=
    P.markerWin _ _ _ _) rfl]

theorem sees_marker :
    W.Sees ((P.marker a s h).read L) x ↔ W.Assigns (fun _ => P.env) x ∧
      ∀ b i, L.RealizesProfile W (.full (P.angle.side b)) ((P.angle.leaf s.band).up 0 h)
        (fun k w => s.σ⁻¹ • P.sig a b i (x k w)) := by
  rw [P.read_marker, World.sees_finset_sup_q852]
  refine and_congr_right fun hx => ?_
  simp only [World.sees_finset_sup_q852, Win.sees_read, hx, true_and,
    Band.lid_zero_q852, Finset.mem_univ, forall_true_left]
  rfl

theorem sees_markers {slots : A → Multiset (Slot K)} :
    W.Sees ((P.markers slots h).read L) x ↔ W.Assigns (fun _ => P.env) x ∧
      ∀ a, ∀ s ∈ slots a, ∀ b i,
      L.RealizesProfile W (.full (P.angle.side b)) ((P.angle.leaf s.band).up 0 h)
        (fun k w => s.σ⁻¹ • P.sig a b i (x k w)) := by
  rw [P.sees_markers_iff]
  exact and_congr_right fun hx => by simp only [P.sees_marker, hx, true_and]

end OAI.NumberTheory.Beal.Packet
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ResidueBound
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.mass_side _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.Jets.down_modO _root_.OAI.NumberTheory.Beal.Jets.reduce_modO _root_.OAI.NumberTheory.Beal.LocalModel.μShape_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.discount _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.fee _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.pull _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.strip _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.off_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.page_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.start_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.tap_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.top_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.weight_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.win_scale _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_discount _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_tap _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_win _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.discount_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pull_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pure_strip _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_one _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.strip_run _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.ProbeCalculus

open Probe Cone Real NumberField

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}

section

variable {X Y : ι → Type}
  [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
  [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
  {I J : Sector} {W : World L}
  {p a : Plane}

/-- Pulling with a sector-local floor: sufficiency (when the
corresponding exterior floor is supplied everywhere). -/
lemma World.has_focus_pull_of (h : J ≤ I) (f : ∀ i, X i →+ Y i)
    {Q : Probe L J Y} {x : W.Val X}
    (hf : W.Has (tap p : Probe L I X) x)
    (hx : W.Has (mask J p a : Probe L I X) x)
    (hy : W.Has (Q.focus I p) (fun i w => f i (x i w))) :
    W.Has ((Q.pull a f).focus I p) x := by
  refine (World.has_sup.mpr ⟨hx, (World.has_pull (f := f)).mpr ⟨hf, hy⟩⟩).mono ?_
  rw [focus_le_iff h (le_sup_of_le_right (tap_le_pull _ _ _)), res_sup _ _ h,
      res_mask _ _ h, res_pull _ _ _ h, res_focus _ _ h]
  refine Probe.le_iff.mpr ?_
  intro W z hz
  obtain ⟨h₁, h₂⟩ := World.has_sup.mp hz
  exact World.has_pull.mpr ⟨h₁, (World.has_pull.mp h₂).2⟩

variable {b : Plane}
  {Z : ι → Type} [∀ i, Finite (Z i)] [∀ i, Nonempty (Z i)] {A : ∀ i, Env (Z i)}
  {g : ∀ i, Z i → X i}

open Filter

/-- Upgrade ambient-sector floor to a ceiling. If an auxiliary
quotient of the signal is already read by a probe `Q` in the interval,
then the cost is reduced by the capacity of `Q`. -/
lemma Probe.mask_upgrade (h : J ≤ I) (hg : ∀ᶠ i in u, (A i).Typed I (g i))
    (hab : ∀ r ∈ J, temp r a ≤ temp r b)
    (f : ∀ i, X i →+ Y i) (hf : ∀ᶠ i in u, Function.Surjective (f i))
    {Q : Probe L J Y} (h₀ : tap a ≤ Q) (h₁ : Q ≤ tap b) :
    ((mask (I := I) J 0 b).read g : Read L A).UB
      ((mask (I := I) J 0 a).read g ⊔
       (Q.focus I 0).read (fun i z => f i (g i z)))
      ((tap b : Probe L J X).cap a - Q.cap a) := by
  have hle : Q.pull a f ≤ tap b := by
    apply (pull_mono _ h₁).trans
    exact sup_le_iff.mp (by rw [← pull_raise _ _ hab, pull_tap]) |>.1
  have hu := read_ub hg (mask J 0 b) ((Q.pull a f).focus I 0)
  rw [← cap_pull_of_surjective f Q h₀ hf, cap, cap, sub_sub_sub_cancel_right]
  rw [mask, defect_focus _ _ _ h, defect_of_ge hle] at hu
  refine hu.mono le_rfl (Read.le_iff.mpr fun W z => ?_)
  rw [World.sees_sup, World.sees_read hg, World.sees_read hg,
    World.sees_read (by exact hg.mono fun i hi => hi.post _)]
  rintro ⟨⟨ha, hx⟩, -, hy⟩
  exact ⟨ha, World.has_focus_pull_of h f
    (World.has_tap.mpr ⟨hx.typed, ha.zero.map _⟩) hx hy⟩

end

variable {K : Type} [Field K] [NumberField K]
  {c : Cut} {Z : Type} [Finite Z] [Nonempty Z] {A : Env Z}
  {g : Z → 𝓞 K} {a b : ℝ} {M m : ℕ}

open Module

lemma Probe.cap_modO (I : Sector) (M : ℕ) [NeZero M] (a b : ℝ) :
    (Probe.tap (up b) : Probe L I (fun _ => ModO K M)).cap (up a) =
      Asymptotic.const u (I.mass * (b - a) * (finrank ℚ K * log M)) := by
  rw [cap, len_tap, len_tap, Asymptotic.mk_const, Asymptotic.mk_const, ← map_sub,
      ModO.card, Nat.cast_pow, Real.log_pow, I.dot_up, I.dot_up]
  congr 1
  ring

open Read (tapMod) in
/-- Cost to upgrade residue height, given auxiliary quotient precision. -/
lemma Read.tapMod_upgrade_probe (hg : A.Typed c.I g) (hab : a ≤ b)
    (hM : M ≠ 0) (hm : m ∣ M) [NeZero m]
    {Q : Probe L c.J (fun _ => ModO K m)}
    (h₀ : Probe.tap (up a) ≤ Q) (h₁ : Q ≤ Probe.tap (up b)) :
    (tapMod c b M g : Read L (fun _ => A)).UB
      (tapMod c a M g ⊔ (Q.focus c.I 0).read (fun _ z => modO m (g z)))
      (Asymptotic.const u (c.J.mass * (b - a) * (finrank ℚ K * log M)) - Q.cap (up a)) := by
  let : NeZero M := ⟨hM⟩
  have hk (y : ModO K m) : M • y = 0 := by
    obtain ⟨k, ek⟩ := hm
    rw [ek, mul_smul, ModO.smul_self]
  let f := ModO.liftAdd (modO m).toAddMonoidHom hk
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨x, rfl⟩ := modO_surjective y
    exact ⟨modO M x, ModO.liftAdd_modO ..⟩
  rw [Read.tapMod_ne_zero, Read.tapMod_ne_zero]
  simpa only [cap_modO, f, Function.comp_apply, ModO.liftAdd_modO] using!
    (mask_upgrade (A := fun _ => A) c.le
      (.of_forall fun _ => hg.post (modO M)) (by simp [hab])
      (fun _ => f) (.of_forall fun _ => hs) h₀ h₁)

namespace Read

/-- Cost of raising residue height. -/
lemma tapMod_grow (hg : A.Typed c.I g) (hab : a ≤ b) (hM : M ≠ 0) :
    (tapMod c b M g : Read L (fun _ => A)).UB
      (tapMod c a M g)
      (Asymptotic.const u (c.J.mass * (b - a) * (finrank ℚ K * log M))) := by
  let : NeZero M := ⟨hM⟩
  have h := tapMod_upgrade_probe (L := L) hg hab hM dvd_rfl le_rfl
    (Probe.tap_mono (by simp [hab]))
  rw [cap_modO, sub_self, mul_zero, zero_mul, map_zero, sub_zero,
      ← mask, ← tapMod_ne_zero, sup_idem] at h
  exact h

end Read

end OAI.NumberTheory.Beal.ProbeCalculus
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_Shift
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Shifting worlds with assignments
-/

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.ProbeCalculus.World
open OAI.NumberTheory.Beal.Cone Filter
attribute [local instance] Cone.costs

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X : ι → Type} {A : ∀ i, Env (X i)} {x : W.Val X} {s : ι → Plane} {a : Plane}

theorem assigns_shiftSeq_iff (hx : W.Assigns A x) :
    (W.shiftSeq s).Assigns A x ↔ W.AtSeq (-s) x :=
  Internal.World.assigns_shiftSeq_iff hx

theorem assigns_shift_iff (hx : W.Assigns A x) :
    (W.shift a).Assigns A x ↔ W.At (-a) x :=
  assigns_shiftSeq_iff hx

end OAI.NumberTheory.Beal.ProbeCalculus.World
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_TapMatrix
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.ProbeCalculus.World

open NumberField Matrix

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {K : Type} [Field K] {c : Cut} {d : ℝ} {m : ℕ}

variable {A B : Type} [Fintype B] {x : W.Val (fun _ => B → 𝓞 K)}

lemma hasTapMod_mulVec (M : Matrix A B (𝓞 K))
    (h : ∀ j, W.HasTapMod c d m (fun i w => x i w j)) (k : A) :
    W.HasTapMod c d m (fun i w => (M *ᵥ x i w) k) := by
  unfold mulVec dotProduct
  exact hasTapMod_pointwise_sum fun j _ => (h j).mul_left _

lemma hasTapMod_mulVec_iff [DecidableEq B] {M : Matrix B B (𝓞 K)} (hM : IsUnit M) :
    (∀ j, W.HasTapMod c d m (fun i w => (M *ᵥ x i w) j)) ↔
      ∀ j, W.HasTapMod c d m (fun i w => x i w j) := by
  refine ⟨?_, hasTapMod_mulVec M⟩
  obtain ⟨M, rfl⟩ := hM
  intro h
  simpa only [mulVec_mulVec, Units.inv_mul, one_mulVec] using hasTapMod_mulVec (A := B) ↑M⁻¹ h

end OAI.NumberTheory.Beal.ProbeCalculus.World
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_Tuples
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.ProbeCalculus
open Cone Filter

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}

section Prod

variable {X Y : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]
variable {z : W.Val (fun i => X i × Y i)}

theorem World.sees_prod {R : Read L A} {S : Read L B} :
    W.Sees (R.prod S) z ↔ W.Sees R (fun i w => (z i w).1) ∧ W.Sees S (fun i w => (z i w).2) := by
  rw [Read.prod, sees_sup, sees_left_q852, sees_right_q852]
  constructor
  · exact fun h => ⟨h.1.2, h.2.2⟩
  · rintro ⟨h, k⟩
    have hz := assigns_prod (z := z) |>.mpr ⟨h.assigns, k.assigns⟩
    exact ⟨⟨hz, h⟩, ⟨hz, k⟩⟩

theorem Read.prod_cost (R : Read L A) (S : Read L B) :
    (R.prod S).cost = R.cost + S.cost :=
  cost_prod R S

end Prod
section Pi

variable {κ : Type} [Fintype κ] {X : κ → ι → Type}
variable [∀ j i, Finite (X j i)] [∀ j i, Nonempty (X j i)]
variable {A : ∀ j i, Env (X j i)}

theorem World.sees_pi {R : ∀ j, Read L (A j)} {x : W.Val (fun i => ∀ j, X j i)} :
    W.Sees (Read.pi R) x ↔ ∀ j, W.Sees (R j) (fun i w => x i w j) := by
  have hloc (j) : ∀ᶠ i in u, (Env.pi (fun j => A j i)).Local (A j i) (fun x => x j) :=
    .of_forall fun _ _ _ _ h => h j
  rw [Read.pi, sees_finset_sup_q852]
  constructor
  · exact fun h j => ((sees_comap (hloc j)).mp (h.2 j (Finset.mem_univ j))).2
  · intro h
    have hx := assigns_pi (x := x) |>.mpr fun j => (h j).assigns
    exact ⟨hx, fun j _ => (sees_comap (hloc j)).mpr ⟨hx, h j⟩⟩

theorem Read.pi_cost (R : ∀ j, Read L (A j)) :
    (pi R).cost = ∑ j, (R j).cost :=
  cost_pi R

theorem Read.pi_tap_id (a : Plane) :
    pi (fun j => (tap a (fun _ => id) : Read L (A j))) = tap a (fun _ => id) := by
  refine Read.ext fun W x hx => ?_
  rw [World.sees_pi, World.sees_tap, World.at_pi]
  constructor
  · exact fun h => ⟨hx, fun j => (World.sees_tap.mp (h j)).2⟩
  · exact fun h j => World.sees_tap.mpr ⟨World.assigns_pi.mp hx j, h.2 j⟩

theorem Read.cost_tap_id_pi (a : Plane) :
    (tap a (fun _ => id) : Read L (fun i => Env.pi (fun j => A j i))).cost =
      ∑ j, (tap a (fun _ => id) : Read L (A j)).cost := by
  rw [← pi_tap_id, pi_cost]

end Pi

end OAI.NumberTheory.Beal.ProbeCalculus
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Rate
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

namespace OAI.NumberTheory.Beal

open Filter
open scoped Topology

noncomputable section

namespace Rate

variable (s : Rate)

theorem one_lt_cast_base : (1 : ℝ) < s.base := by exact_mod_cast s.one_lt_base

theorem r_strictMono : StrictMono s.r := by
  intro i j h
  rw [r_eq, r_eq]
  exact zpow_right_strictMono₀ s.one_lt_cast_base h

theorem r_one : s.r 1 = s.base := by rw [r_eq, zpow_one]
theorem r_add (i j) : s.r (i+j) = s.r i * s.r j := by
  simp only [r_eq, zpow_add₀ s.cast_base_pos.ne']
theorem r_neg (i) : s.r (-i) = (s.r i)⁻¹ := by simp only [r_eq, zpow_neg]
theorem r_mul (i j) : s.r (i*j) = s.r i ^ j := by simp only [r_eq, zpow_mul]
theorem r_pow (i) (k : ℕ) : (s.r i) ^ k = s.r (i*k) := by rw [r_mul, zpow_natCast]

theorem log_r (k) : Real.log (s.r k) = k * Real.log (s.r 1) := by
  rw [r_one, r_eq, Real.log_zpow]
theorem log_big' : 10^30 ≤ Real.log (s.r 1) := s.r_one ▸ s.log_big

theorem big : 10^30 < s.r 1 :=
  s.log_big'.trans_lt <|
    (Real.log_le_sub_one_of_pos (s.r_pos 1)).trans_lt (sub_lt_self _ zero_lt_one)

theorem n_pos (k) : 0 < s.n k := by rw [n_eq]; exact pow_pos s.base_pos k

instance instNeZeroNatN (k) : NeZero (s.n k) := ⟨(s.n_pos k).ne'⟩

theorem n_strictMono : StrictMono s.n := by
  intro i j h
  rw [n_eq, n_eq]
  exact Nat.pow_lt_pow_right s.one_lt_base h

theorem n_one : s.n 1 = s.base := by rw [n_eq, pow_one]
theorem n_add (i j) : s.n (i+j) = s.n i * s.n j := by simp only [n_eq, pow_add]

theorem exists_lt_base (k : ℕ) : ∃ s : Rate, k < s.base := by
  have h : Tendsto (fun b : ℕ => Real.log b) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨b,hk,h1,h2⟩ := ((eventually_gt_atTop k).and
    ((eventually_gt_atTop 1).and (h.eventually (eventually_ge_atTop (10^30))))).exists
  exact ⟨⟨b, h1, h2, _, fun _ => rfl, _, fun _ => rfl⟩, hk⟩

instance instNonempty : Nonempty Rate := by obtain ⟨s,_⟩ := exists_lt_base 0; exact ⟨s⟩

instance instNoMaxOrder : NoMaxOrder Rate := ⟨fun s => exists_lt_base s.base⟩

theorem tendsto_base : Tendsto base atTop atTop :=
  _root_.Filter.tendsto_atTop.mpr fun k => by
    obtain ⟨s,h⟩ := exists_lt_base k
    exact (eventually_ge_atTop s).mono fun _ ht => le_trans h.le ht

theorem tendsto_n {k : ℕ} (h : 0 < k) :
    Tendsto (fun s : Rate => s.n k) atTop atTop :=
  tendsto_atTop_mono (fun s => (s.n_one.ge).trans (s.n_strictMono.monotone h))
    tendsto_base

theorem tendsto_atTop {k : ℤ} (h : 0 < k) :
    Tendsto (fun s : Rate => s.r k) atTop atTop := by
  have h₁ : 1 ≤ k := Int.add_one_le_iff.mpr h
  exact tendsto_atTop_mono (fun s => s.r_one.ge.trans (s.r_strictMono.monotone h₁))
    (tendsto_natCast_atTop_atTop.comp tendsto_base)

theorem tendsto_zero {k : ℤ} (h : k < 0) :
    Tendsto (fun s : Rate => s.r k) atTop (𝓝 0) := by
  have t := tendsto_inv_atTop_zero.comp (Rate.tendsto_atTop (neg_pos.mpr h))
  simpa only [Function.comp_def, Rate.r_neg, inv_inv] using t

theorem big_r (x : ℝ) : ∀ᶠ s : Rate in atTop, x ≤ s.r 1 :=
  (Rate.tendsto_atTop zero_lt_one).eventually (eventually_ge_atTop x)

theorem big_n (x : ℕ) : ∀ᶠ s : Rate in atTop, x ≤ s.n 1 :=
  (tendsto_n Nat.zero_lt_one).eventually (eventually_ge_atTop x)

theorem small {x : ℝ} (h : 0 < x) : ∀ᶠ s : Rate in atTop, s.r (-1) ≤ x :=
  (Rate.tendsto_zero (neg_neg_of_pos zero_lt_one)).eventually (ge_mem_nhds h)

end Rate

end

end OAI.NumberTheory.Beal

namespace OAI.NumberTheory.Beal.Rate

open Lean Qq Mathlib.Meta.Positivity

/-- Positivity on rate powers. -/
@[positivity Rate.r _ _, Rate.n _ _]
meta def evalRate : PositivityExt where
  eval {u α} _ inst e :=
    match inst with
    | none => pure .none
    | some _ => match u, α, e with
      | 0, ~q(ℝ), ~q(Rate.r $s $k) => do
        assertInstancesCommute
        return .positive q(Rate.r_pos $s $k)
      | 0, ~q(ℕ), ~q(Rate.n $s $k) => do
        assertInstancesCommute
        return .positive q(Rate.n_pos $s $k)
      | _, _, _ => pure .none

end OAI.NumberTheory.Beal.Rate
end
end

section
-- module Solutions.OAIQ852BL.Beal_Segre_Laws
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Segre

open ProbeCalculus Cone Real

lemma typed {g : Angle} {n : ℕ} {R Y : Type} (f : (Bool × Fin n → R) → Y) :
    (env g n R).Typed g.all f :=
  fun _ _ he => congrArg f <| funext fun i => he i (g.side_le i.1)

end OAI.NumberTheory.Beal.Segre
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Segre_Read
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Segre

open Cone ProbeCalculus Filter

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable (g : Angle) (n : ℕ) {R : ι → Type}
variable [∀ i, CommRing (R i)] [∀ i, Finite (R i)]

variable {g n}

omit [∀ i, Finite (R i)] in
lemma typed_output (k : ℕ) :
    ∀ᶠ z in u, (env g n (R z)).Typed g.all (fun x => coeff x k) :=
  Eventually.of_forall fun _ => typed _

variable {x y : Vector W n R} {P Q : Probe L g.all R}

lemma sees_outputs :
    W.Sees (outputs g n P) x ↔ W.Assigns (envs g n R) x ∧
      ∀ k : Fin (2*n-1), W.Has P (prodCoeff W x k) := by
  rw [outputs, World.sees_finset_sup_q852]
  apply and_congr_right
  intro hx
  simp only [World.sees_read (typed_output _), hx, true_and, Finset.mem_univ, forall_true_left]

end OAI.NumberTheory.Beal.Segre
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Width_Sphere
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Width
open NumberField Module Matrix Filter MeasureTheory Real
open scoped Topology Pointwise Kronecker

/-! ### Integer vectors counted for a real matrix -/

section Ellipsoid
variable {ι : Type} [Fintype ι]

private theorem count_convex {s : Set (ι → ℝ)} (hk : IsCompact s) (hc : Convex ℝ s)
    (hz : 0 ∈ s) {L : ℝ} (hL : 0 ≤ L) (hv : L < volume.real s) :
    ∀ᶠ t : ℝ in atTop, ∃ S : Finset (ι → ℤ),
      L * t ^ Fintype.card ι < S.card ∧
        ∀ a ∈ S, (fun i => (a i : ℝ)) ∈ t • s := by
  have hm : ∀ ⦃x y : ℝ⦄, 0 < x → x ≤ y → x • s ⊆ y • s := by
    rintro x y hx hxy _ ⟨u, hu, rfl⟩
    have hy := hx.trans_le hxy
    refine ⟨_, hc.smul_mem_of_zero_mem hz hu
      ⟨div_nonneg hx.le hy.le, (div_le_one hy).mpr hxy⟩, ?_⟩
    simp only [smul_smul, mul_div_cancel₀ _ hy.ne']
  have lim := tendsto_card_div_pow_atTop_volume' s hk.isBounded hk.measurableSet
    (hc.addHaar_frontier _) hm
  filter_upwards [eventually_gt_atTop 0, lim.eventually (lt_mem_nhds hv)] with t ht h
  let A := s ∩ t⁻¹ • (Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι)) : Set (ι → ℝ))
  have ha : L * t ^ Fintype.card ι < Nat.card A := (lt_div_iff₀ (pow_pos ht _)).mp h
  have haf := (Nat.card_pos_iff.mp
    (Nat.cast_pos.mp ((mul_nonneg hL (pow_pos ht _).le).trans_lt ha))).2
  let := Fintype.ofFinite A
  have key (x : A) (i : ι) : ∃ n : ℤ, (n : ℝ) = (t • x.1) i := by
    have hx := (Set.mem_inv_smul_set_iff₀ ht.ne' _ _).mp x.2.2
    simpa using ((Pi.basisFun ℝ ι).mem_span_iff_repr_mem ℤ _).mp hx i
  choose a he using key
  have inj : Function.Injective a := by
    intro x y h
    apply Subtype.ext
    exact smul_right_injective _ ht.ne' (funext fun i => by simp only [← he, h])
  refine ⟨Finset.univ.map ⟨a, inj⟩, by simpa [Nat.card_eq_fintype_card] using ha, ?_⟩
  intro z hz
  obtain ⟨x, -, rfl⟩ := Finset.mem_map.mp hz
  exact ⟨x, x.2.1, (funext (he x)).symm⟩

variable [Nonempty ι] [DecidableEq ι]

private theorem volume_ellipsoid {M : Matrix ι ι ℝ} (hM : M.det ≠ 0)
    {k : ℕ} (hk : Fintype.card ι = 2 * k) {r : ℝ} (hr : 0 ≤ r) :
    volume.real ((toLin' M) ⁻¹' (WithLp.toLp 2 ⁻¹'
      (Metric.closedBall (0 : EuclideanSpace ℝ ι) r))) =
        |M.det|⁻¹ * (r ^ (2 * k) * (π ^ k / k.factorial)) := by
  rw [Measure.real, Measure.addHaar_preimage_linearMap _ (by rwa [LinearMap.det_toLin']),
    LinearMap.det_toLin', abs_inv,
    (PiLp.volume_preserving_toLp ι).measure_preimage measurableSet_closedBall.nullMeasurableSet,
    InnerProductSpace.volume_closedBall_of_dim_even (E := EuclideanSpace ℝ ι)
      (finrank_euclideanSpace.trans hk),
    finrank_euclideanSpace, hk,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]

private theorem count_ellipsoid {M : Matrix ι ι ℝ} (hM : M.det ≠ 0)
    {k : ℕ} (hk : Fintype.card ι = 2 * k) {r : ℝ} (hr : 0 ≤ r)
    {L : ℝ} (hL : 0 ≤ L)
    (hv : L < |M.det|⁻¹ * (r ^ (2 * k) * (π ^ k / k.factorial))) :
    ∀ᶠ t : ℝ in atTop, ∃ S : Finset (ι → ℤ),
      L * t ^ (2 * k) < S.card ∧
        ∀ a ∈ S, ∑ i, ((M *ᵥ fun j => (a j : ℝ)) i) ^ 2 ≤ (t * r) ^ 2 := by
  let e := (M.toLinearEquiv' (M.invertibleOfIsUnitDet (Ne.isUnit hM))).toContinuousLinearEquiv.trans
    (EuclideanSpace.equiv ι ℝ).symm
  let s := e ⁻¹' Metric.closedBall 0 r
  have hk' : IsCompact s := e.toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall _ _)
  have hc : Convex ℝ s :=
    (convex_closedBall (0 : EuclideanSpace ℝ ι) r).linear_preimage e.toLinearMap
  have hz : 0 ∈ s := by simpa [s] using hr
  rw [← volume_ellipsoid hM hk hr] at hv
  filter_upwards [eventually_gt_atTop 0, count_convex hk' hc hz hL hv] with t ht h
  obtain ⟨S, hS, hs⟩ := h
  refine ⟨S, by rwa [← hk], ?_⟩
  intro a ha
  suffices h : ‖e (fun j => (a j : ℝ))‖ ^ 2 ≤ (t * r) ^ 2 by
    rw [EuclideanSpace.norm_sq_eq] at h
    simp only [Real.norm_eq_abs, sq_abs] at h
    exact h
  obtain ⟨x, hx, he⟩ := hs a ha
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [← he, map_smul, norm_smul, Real.norm_of_nonneg ht.le]
  exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx) ht.le

end Ellipsoid

/-! ### Real domain coordinates on algebraic integers -/

variable (K : Type) [Field K] [NumberField K]
local notation "ΣK" => K →+* ℂ

open scoped ComplexConjugate

private theorem fold_pair (z w : ℂ) :
    ((fold z * fold w : ℝ) : ℂ) + ((fold (conj z) * fold (conj w) : ℝ) : ℂ) =
      conj z * w + conj (conj z) * conj w := by
  apply Complex.ext <;> simp [fold] <;> ring

private theorem sum_fold (x y : K) :
    ((∑ σ : ΣK, fold (σ x) * fold (σ y) : ℝ) : ℂ) =
      ∑ σ : ΣK, conj (σ x) * σ y := by
  let e := (ComplexEmbedding.involutive_conjugate K).toPerm
  let f (σ : ΣK) := ((fold (σ x) * fold (σ y) : ℝ) : ℂ)
  let g (σ : ΣK) := conj (σ x) * σ y
  rw [Complex.ofReal_sum]
  have h : ∑ σ, (f σ + f (e σ)) = ∑ σ, (g σ + g (e σ)) :=
    Finset.sum_congr rfl fun σ _ => fold_pair (σ x) (σ y)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Equiv.sum_comp e, Equiv.sum_comp e,
    ← two_mul, ← two_mul] at h
  exact mul_left_cancel₀ two_ne_zero h

private theorem sum_fold_sq (x : K) :
    ∑ σ : ΣK, fold (σ x) ^ 2 = ∑ σ : ΣK, ‖σ x‖ ^ 2 := by
  apply Complex.ofReal_injective
  simpa only [← pow_two, Complex.conj_mul', Complex.ofReal_sum, Complex.ofReal_pow]
    using sum_fold K x x

private theorem basis_apply (i σ : ΣK) :
    basisMatrix K i σ = σ (base K i) := by
  rw [basisMatrix, of_apply, canonicalEmbedding.latticeBasis_apply, integralBasis_apply,
    base, Basis.reindex_apply]
  rfl

private theorem Rmat_gram [DecidableEq ΣK] :
    Complex.ofRealHom.mapMatrix ((Rmat K)ᵀ * Rmat K) =
      (basisMatrix K)ᵀᴴ * (basisMatrix K)ᵀ := by
  ext1 i j
  simp only [RingHom.mapMatrix_apply, map_apply, Complex.ofRealHom_eq_coe, mul_apply,
    conjTranspose_apply, transpose_apply, basis_apply]
  exact sum_fold K (base K i) (base K j)

private theorem Rmat_det [DecidableEq ΣK] :
    |(Rmat K).det| ^ 2 = |(discr K : ℝ)| := by
  have h := congrArg (fun A => ‖det A‖) (Rmat_gram K)
  simp only [← RingHom.map_det, det_mul, det_conjTranspose, det_transpose,
    Complex.ofRealHom_eq_coe, Complex.norm_real, norm_mul, Real.norm_eq_abs,
    norm_star, ← pow_two] at h
  rw [← abs_pow, h, ← norm_pow, ← discr_eq_basisMatrix_det_sq, Complex.norm_intCast]

private theorem Rmat_mulVec (a : ΣK → ℤ) (σ : ΣK) :
    (Rmat K *ᵥ fun i => (a i : ℝ)) σ = fold (σ ((base K).equivFun.symm a)) := by
  let f := ((Complex.reAddGroupHom + Complex.imAddGroupHom).comp
    (σ.comp (algebraMap (𝓞 K) K)).toAddMonoidHom)
  change ∑ i, f (base K i) * (a i : ℝ) = f _
  rw [Basis.equivFun_symm_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul, zsmul_eq_mul, mul_comm]

private theorem block_det [DecidableEq ΣK] (k : ℕ) :
    |(block K (2 * k)).det| = |(discr K : ℝ)| ^ k := by
  rw [block, det_kronecker, det_one, one_pow, one_mul, abs_pow, Fintype.card_fin, pow_mul, Rmat_det]

private theorem block_mulVec {n : ℕ} (a : Fin n × ΣK → ℤ) (i : Fin n) (σ : ΣK) :
    (block K n *ᵥ fun j => (a j : ℝ)) (i, σ) = fold (σ (pack K n a i)) := by
  refine Eq.trans ?_ (Rmat_mulVec K (fun j => a (i, j)) σ)
  simp [block, mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply]

/-! ### Sharp volume constant -/

private theorem tendsto_normalizedVol {ε : ℝ} (hε : 0 < ε) :
    Tendsto (normalizedVol ε) atTop atTop := by
  have pos (n : ℕ) (hn : 0 < n) : 0 < normalizedVol ε n := by
    unfold normalizedVol
    positivity
  have ev : ∀ᶠ n in atTop, 0 < normalizedVol ε n ∧
      exp ε * normalizedVol ε n ≤ normalizedVol ε (n + 1) := by
    have hx : exp ε < exp (2 * ε - 1) * exp 1 := by
      rw [← exp_add, exp_lt_exp, sub_add_cancel, two_mul]
      exact lt_add_of_pos_right _ hε
    filter_upwards [eventually_gt_atTop 0,
      ((tendsto_one_add_div_pow_exp 1).const_mul _).eventually (lt_mem_nhds hx)] with n hn h
    change exp ε < exp (2 * ε - 1) * (1 + 1 / (n : ℝ)) ^ n at h
    refine ⟨pos n hn, (mul_le_mul_of_nonneg_right h.le (pos n hn).le).trans_eq ?_⟩
    rw [normalizedVol, normalizedVol, pow_succ, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp
    rw [← mul_pow]
    congr 1
    field_simp
  obtain ⟨N, hN⟩ := eventually_atTop.mp ev
  apply (tendsto_add_atTop_iff_nat N).mp
  refine tendsto_atTop_of_geom_le (hN _ (by omega)).1 (one_lt_exp_iff.mpr hε) (fun n => ?_)
  rw [add_right_comm]
  exact (hN _ (by omega)).2

local notation "eK" => finrank ℚ K

private theorem abs_discr_pos : 0 < |(discr K : ℝ)| :=
  abs_pos.mpr (by exact_mod_cast discr_ne_zero K)

private theorem volume_eq [DecidableEq ΣK] (k : ℕ) (ε : ℝ) :
    |(block K (2 * k)).det|⁻¹ * (radius K ε (k * eK) ^ (2 * (k * eK)) *
      (π ^ (k * eK) / (k * eK).factorial)) =
      normalizedVol ε (k * eK) := by
  have h : |(discr K : ℝ)| ^ k = exp (OAI.NumberTheory.ABC.logRootDiscriminant K) ^ (k * eK) := by
    have he : (eK : ℝ) ≠ 0 := (Nat.cast_pos.mpr Module.finrank_pos).ne'
    rw [mul_comm k, pow_mul, ← exp_nat_mul, OAI.NumberTheory.ABC.logRootDiscriminant, mul_div_cancel₀ _ he,
      exp_log (abs_discr_pos K)]
  rw [block_det, h, pow_mul _ 2, ← mul_div_assoc, ← mul_div_assoc, ← inv_pow, ← mul_pow,
    ← mul_pow, normalizedVol]
  congr 2
  rw [radius, mul_pow, sq_sqrt (by positivity), ← exp_nat_mul,
    show ((2 : ℕ) : ℝ) * (sphereTerm K + ε) =
      OAI.NumberTheory.ABC.logRootDiscriminant K + (2 * ε - 1) - log (2 * π) by
        rw [sphereTerm, log_mul (by positivity) (exp_ne_zero _), log_exp]; push_cast; ring,
    exp_sub, exp_add, exp_log (by positivity)]
  field_simp

/-! ### Conclusion -/

open scoped BigOperators

variable {K} in
theorem ms_eq_sum {n : ℕ} (x : Fin n → 𝓞 K) :
    ms x = (∑ i, ∑ σ : ΣK, ‖σ (x i)‖ ^ 2) / (n * eK) := by
  simp only [ms, Fintype.expect_eq_sum_div_card, Fintype.card_fin, Embeddings.card,
    ← Finset.sum_div, div_div, mul_comm (eK : ℝ)]

private theorem ms_pack {n : ℕ} (a : Fin n × ΣK → ℤ) :
    ms (pack K n a) =
      (∑ i, ((block K n *ᵥ fun j => (a j : ℝ)) i) ^ 2) / (n * eK) := by
  rw [ms_eq_sum, Fintype.sum_prod_type]
  simp only [block_mulVec, sum_fold_sq]

/-- With a fixed positive shaping slack, some fixed even block length gives
arbitrarily prescribed excess factor `L` in sphere count at all large scales. -/
theorem exists_sphere_block {ε L : ℝ} (hε : 0 < ε) (hL : 0 ≤ L) :
    ∃ k : ℕ, 0 < k ∧ ∀ᶠ t : ℝ in atTop,
      ∃ S : Finset (Fin (2 * k) → 𝓞 K),
        L * (t ^ (2 * eK)) ^ k < S.card ∧
          ∀ x ∈ S, ms x ≤ (t * exp (sphereTerm K + ε)) ^ 2 := by
  classical
  have he : 0 < eK := Module.finrank_pos
  obtain ⟨k, hk, hv⟩ : ∃ k : ℕ, 0 < k ∧ L < normalizedVol ε (k * eK) := by
    obtain ⟨k, hk⟩ := eventually_atTop.mp
      ((tendsto_normalizedVol hε).eventually (eventually_gt_atTop L))
    exact ⟨k + 1, Nat.succ_pos _, hk _ ((Nat.le_succ k).trans (Nat.le_mul_of_pos_right _ he))⟩
  refine ⟨k, hk, ?_⟩
  have hM : (block K (2 * k)).det ≠ 0 := abs_pos.mp (by
    rw [block_det]
    exact pow_pos (abs_discr_pos K) _)
  have hd : Fintype.card (Fin (2 * k) × ΣK) = 2 * (k * eK) := by
    rw [Fintype.card_prod, Fintype.card_fin, Embeddings.card, mul_assoc]
  have := Fintype.card_pos_iff.mp (hd.symm ▸ show 0 < 2 * (k * eK) by positivity)
  rw [← volume_eq K] at hv
  filter_upwards [count_ellipsoid hM hd (by unfold radius; positivity) hL hv] with t h
  obtain ⟨S, hS, hs⟩ := h
  refine ⟨S.map (pack K _), ?_, ?_⟩
  · rwa [Finset.card_map, ← pow_mul, mul_assoc, mul_comm eK]
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
    rw [ms_pack, div_le_iff₀ (by positivity)]
    refine (hs a ha).trans_eq ?_
    rw [radius, ← mul_assoc, mul_pow, sq_sqrt (by positivity)]
    simp only [Nat.cast_mul, Nat.cast_ofNat, mul_assoc]

end OAI.NumberTheory.Beal.Width
end
end

section
-- module Solutions.OAIQ852BL.Beal_Width_Shape
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.Eisenstein.instEuclideanDomain _root_.OAI.NumberTheory.Beal.ScaledModel.countablyIncomplete _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.freq_zero _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.exact_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.unitDet_std _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.cp_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.cp_one _root_.OAI.NumberTheory.Beal.ScaledModel.cp_zero _root_.OAI.NumberTheory.Beal.ScaledModel.red_emb _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.Weighted.mem_overPrimes _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Width

open NumberField Module OAI.NumberTheory.Transcendence.Arith Real Matrix Filter
open scoped BigOperators

/-! ### Projecting the candidate set -/

section Project
open scoped Classical

section

variable {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y]

private theorem expect_ker (x : Y) : 𝔼 y, ker x y = 0 := by
  have : Nonempty Y := ⟨x⟩
  rw [Fintype.expect_eq_sum_div_card]
  simp [ker, Finset.sum_sub_distrib]

private theorem correlate_ker (x z : Y) : 𝔼 y, ker x y * ker z y = ker x z := by
  have : Nonempty Y := ⟨x⟩
  simp only [ker.eq_def z, mul_sub, mul_one, Finset.expect_sub_distrib, expect_ker, sub_zero,
    mul_ite, mul_zero]
  rw [Fintype.expect_eq_sum_div_card, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _),
    mul_div_cancel_right₀ _ (by positivity)]

private theorem miss_le (p : X → Y) :
    𝔼 y, miss p y ≤ 𝔼 x, 𝔼 z, ker (p x) (p z) := by
  calc
    _ ≤ 𝔼 y, (𝔼 x, ker (p x) y) ^ 2 := by
      refine Finset.expect_le_expect (fun y _ => ?_)
      unfold miss
      split
      · exact sq_nonneg _
      · rename_i h
        have hn (x) : p x ≠ y := fun he => h ⟨x, he⟩
        simp [ker, hn]
    _ = _ := by
      simp_rw [pow_two, Finset.expect_mul, Finset.mul_expect]
      rw [Finset.expect_comm]
      refine Finset.expect_congr rfl (fun x _ => ?_)
      rw [Finset.expect_comm]
      simp only [correlate_ker]

private theorem exists_projection {I : Type} [Fintype I] [Nonempty I] (p : I → X → Y)
    (h : ∀ x z, x ≠ z → 𝔼 i, ker (p i x) (p i z) = 0) :
    ∃ i, 𝔼 y, miss (p i) y ≤ (Fintype.card Y : ℝ) / Fintype.card X := by
  have aux : 𝔼 i, 𝔼 y, miss (p i) y ≤ (Fintype.card Y : ℝ) / Fintype.card X := by
    refine (Finset.expect_le_expect (fun i _ => miss_le (p i))).trans ?_
    rw [Finset.expect_comm]
    refine Finset.expect_le Finset.univ_nonempty (fun x _ => ?_)
    rw [Finset.expect_comm, Fintype.expect_eq_sum_div_card]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [Fintype.sum_eq_single x (fun z hz => h x z (Ne.symm hz))]
    simp [ker]
  simpa using Finset.exists_le_of_expect_le Finset.univ_nonempty aux

omit [Fintype X] [Nonempty X] in
private theorem exists_pair [AddCommGroup Y] {p : X → Y} (h : 𝔼 y, miss p y < 1 / 2)
    (z : Y) : ∃ x y, p x - p y = z := by
  have h₁ : 𝔼 y, (miss p (z + y) + miss p y) < 1 := by
    rw [Finset.expect_add_distrib,
      Fintype.expect_equiv (Equiv.addLeft z) (fun i => miss p (z + i)) (miss p) (fun _ => rfl)]
    exact (add_lt_add h h).trans_eq (add_halves _)
  obtain ⟨y, -, hy⟩ := Finset.exists_lt_of_expect_lt Finset.univ_nonempty h₁
  unfold miss at hy
  split_ifs at hy with h₁ h₂ <;> try norm_num at hy
  obtain ⟨y', rfl⟩ := h₂
  obtain ⟨x, hx⟩ := h₁
  exact ⟨x, y', sub_eq_iff_eq_add.mpr hx⟩

end

private theorem expect_ker_zero {I Y : Type} [Fintype I] [AddCommGroup I]
    [Fintype Y] [AddCommGroup Y] (f g : I → Y)
    (h : ∀ y, ∃ j, ∀ i, g (i + j) - f (i + j) = g i - f i + y) :
    𝔼 i, ker (f i) (g i) = 0 := by
  have e (y : Y) : 𝔼 i, ker (f i) (g i + y) = 𝔼 i, ker (f i) (g i) := by
    obtain ⟨j, hj⟩ := h y
    refine Fintype.expect_equiv (Equiv.addRight j) _ _ (fun i => ?_)
    have he : f i = g i + y ↔ f (i + j) = g (i + j) := by
      rw [eq_comm, ← sub_eq_zero, add_sub_right_comm, ← hj, sub_eq_zero, eq_comm]
    simp [ker, he]
    split <;> simp_all
  rw [← Fintype.expect_const (ι := Y) (𝔼 i, ker (f i) (g i)),
    ← Finset.expect_congr rfl (fun y _ => e y), Finset.expect_comm]
  have a (i : I) : 𝔼 y, ker (f i) (g i + y) = 0 :=
    (Fintype.expect_equiv (Equiv.addLeft _) _ _ (fun _ => rfl)).trans (expect_ker (f i))
  simp_rw [a, Fintype.expect_const]

private theorem matrix_project {X F : Type} [Fintype X] [Nonempty X] [Field F] [Fintype F]
    {q d : ℕ} (v : X → Fin q → F) (hv : Function.Injective v) :
    ∃ M : Matrix (Fin d) (Fin q) F,
      𝔼 y, miss (fun x => M *ᵥ v x) y ≤ (Fintype.card F : ℝ) ^ d / Fintype.card X := by
  rw [show (Fintype.card F : ℝ) ^ d = Fintype.card (Fin d → F) by simp]
  apply exists_projection
  intro x z h
  apply expect_ker_zero
  obtain ⟨j, hj⟩ := Function.ne_iff.mp (hv.ne h.symm)
  intro y
  let T : Matrix (Fin d) (Fin q) F :=
    of fun i j' => if j' = j then y i / (v z j - v x j) else 0
  have hT : T *ᵥ (v z - v x) = y := by
    funext i
    simpa [mulVec, dotProduct, T, ite_mul] using div_mul_cancel₀ (y i) (sub_ne_zero.mpr hj)
  refine ⟨T, fun M => ?_⟩
  simp only [← mulVec_sub]
  rw [add_mulVec, hT]

end Project

/-! ### Auxiliary prime -/

variable {K : Type} [Field K] [NumberField K]

local notation "eK" => finrank ℚ K
local notation "ΣK" => K →+* ℂ

section

namespace Res

variable (v : FinPlace K)

theorem card : Fintype.card (Res v) = Ideal.absNorm v.asIdeal :=
  (Nat.card_eq_fintype_card (α := Res v)).symm

end Res

end

private theorem start_pow (v : FinPlace K) :
    exp (start v) ^ (2 * eK) = Fintype.card (Res v) := by
  have he : 0 < eK := Module.finrank_pos
  rw [← exp_nat_mul, Nat.cast_mul, Nat.cast_ofNat, start, mul_div_cancel₀ _ (by positivity),
    exp_log (by positivity)]

private theorem choose_prime {D : ℕ} (hD : 0 < D) {P : ℝ → Prop}
    (h : ∀ᶠ t in atTop, P t) :
    ∃ v : FinPlace K, (D : 𝓞 K) ∉ v.asIdeal ∧ P (exp (start v)) := by
  obtain ⟨t, ht⟩ := eventually_atTop.mp h
  obtain ⟨N, hN⟩ := exists_nat_gt (t ^ (2 * eK))
  obtain ⟨p, hp, hp'⟩ := Nat.exists_infinite_primes (D + N + 1)
  have : Fact p.Prime := ⟨hp'⟩
  obtain ⟨v, hv⟩ := Classical.ofNonempty (α := PPlace K p)
  refine ⟨v, ?_, ht _ ?_⟩
  · rw [v.natCast_mem, hv]
    exact fun h => (Nat.le_of_dvd hD h).not_gt (by omega)
  · have le : N ≤ Fintype.card (Res v) := by
      rw [Res.card, v.absNorm_eq, hv]
      exact (show N ≤ p by omega).trans (Nat.le_self_pow (by have := v.f_pos; omega) p)
    by_contra! h
    exact hN.not_ge (by
      calc
        _ ≤ exp (start v) ^ (2 * eK) := by rw [start_pow]; exact_mod_cast le
        _ ≤ _ := pow_le_pow_left₀ (exp_pos _).le h.le _)

private theorem vanish_short {v : FinPlace K} {x : 𝓞 K} (hx : Res.red v x = 0)
    {r : ℝ} (h : ∀ σ : ΣK, ‖σ x‖ ≤ r) (hr : r < exp (start v) ^ 2) : x = 0 := by
  by_contra hne
  have hn : Algebra.norm ℤ x ≠ 0 := Algebra.norm_ne_zero_iff.mpr hne
  suffices (Ideal.absNorm v.asIdeal : ℝ) < Ideal.absNorm v.asIdeal from (lt_irrefl _ this)
  calc
    _ ≤ |(Algebra.norm ℤ x : ℝ)| := by
      exact_mod_cast Int.le_of_dvd (abs_pos.mpr hn)
        (by simpa only [Int.natCast_natAbs] using
          Int.dvd_natAbs.mpr (Ideal.absNorm_dvd_norm_of_mem ((Res.red_eq_zero v).mp hx)))
    _ = ‖algebraMap ℚ ℂ (Algebra.norm ℚ (x : K))‖ := by
      rw [← Algebra.coe_norm_int, map_intCast, Complex.norm_intCast]
    _ ≤ r ^ eK := by
      rw [Algebra.norm_eq_prod_embeddings, norm_prod]
      refine (Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun σ _ => h σ.toRingHom)).trans_eq ?_
      rw [Finset.prod_const, Finset.card_univ, AlgHom.card]
    _ < (exp (start v) ^ 2) ^ eK :=
      pow_lt_pow_left₀ hr ((norm_nonneg _).trans (h Classical.ofNonempty)) Module.finrank_pos.ne'
    _ = _ := by rw [← pow_mul, start_pow, Res.card]

/-! ### Candidates -/

variable {q : ℕ}

omit [NumberField K] in
private theorem Small.sub {C : ℝ} {x y : Fin q → 𝓞 K}
    (hx : Small C x) (hy : Small C y) : Small (2 * C) (x - y) := by
  intro i σ
  rw [Pi.sub_apply, map_sub, two_mul]
  exact (norm_sub_le ..).trans (add_le_add (hx i σ) (hy i σ))

private theorem power_sub {B : ℝ} (hB : 0 ≤ B) (x y : Fin q → 𝓞 K) :
    power B (x - y) ≤ 2 * (power B x + power B y) := by
  have h (z w : ℂ) :
      1 + (‖z - w‖ + B) ^ 2 ≤ 2 * (1 + (‖z‖ + B) ^ 2 + (1 + (‖w‖ + B) ^ 2)) := by
    have e : ‖z - w‖ + B ≤ (‖z‖ + B) + (‖w‖ + B) := by linarith [norm_sub_le z w]
    linarith only [(pow_le_pow_left₀ (by positivity) e 2).trans add_sq_le]
  simp only [power, ← Finset.expect_add_distrib, Finset.mul_expect, Pi.sub_apply, map_sub]
  exact Finset.expect_le_expect fun _ _ => Finset.expect_le_expect fun _ _ => h _ _

private theorem small_of_ms {W : ℝ} (hW : 0 ≤ W) {x : Fin q → 𝓞 K}
    (hx : ms x ≤ W ^ 2) : Small (W * √((q : ℝ) * eK)) x := by
  intro i σ
  have hq := i.pos
  have he : 0 < eK := Module.finrank_pos
  rw [ms_eq_sum, div_le_iff₀ (by positivity)] at hx
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, sq_sqrt (by positivity)]
  refine le_trans ?_ hx
  exact (Finset.single_le_sum (f := fun τ : ΣK => ‖τ (x i)‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ σ)).trans (Finset.single_le_sum
    (f := fun i => ∑ τ : ΣK, ‖τ (x i)‖ ^ 2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))

private theorem power_bound [NeZero q] {C B : ℝ} (hB : 0 ≤ B) {x : Fin q → 𝓞 K}
    (h : Small C x) : power B x ≤ ms x + (1 + B ^ 2 + 2 * C * B) := by
  calc
    _ ≤ 𝔼 i, 𝔼 σ : ΣK, (‖embO σ (x i)‖ ^ 2 + (1 + B ^ 2 + 2 * C * B)) := by
      unfold power
      refine Finset.expect_le_expect fun i _ => Finset.expect_le_expect fun σ _ => ?_
      linarith only [mul_le_mul_of_nonneg_right (h i σ) hB]
    _ = _ := by
      rw [Finset.expect_congr rfl (fun _ _ => Finset.expect_add_distrib ..),
        Finset.expect_add_distrib, Fintype.expect_const, Fintype.expect_const]
      rfl

private theorem enlarge {A A' : ℝ} (hA : 0 < A) (h : A < A') (B C : ℝ) :
    ∀ᶠ t in atTop, (t * A) ^ 2 + (1 + B ^ 2 + 2 * (t * C) * B) ≤ (t * A') ^ 2 := by
  have hp := sub_pos.mpr (pow_lt_pow_left₀ h hA.le two_ne_zero)
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop ((1 + B ^ 2 + 2 * C * B) / (A' ^ 2 - A ^ 2))] with t ht h
  have ht' := zero_le_one.trans ht
  linarith only [mul_le_mul_of_nonneg_left ((div_le_iff₀ hp).mp h) ht',
    le_mul_of_one_le_left (show 0 ≤ 1 + B ^ 2 by positivity) ht]

private theorem exists_candidates {D : ℕ} (hD : 0 < D) {B L ε : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hε : 0 < ε) :
    ∃ (v : FinPlace K), (D : 𝓞 K) ∉ v.asIdeal ∧
    ∃ C : ℝ, 0 ≤ C ∧ 2 * C < exp (start v) ^ 2 ∧
    ∃ k : ℕ, 0 < k ∧
      Nonempty (Candidates v B L (exp (start v) * exp (sphereTerm K + ε)) C (2 * k) k) := by
  obtain ⟨k, hk, hs⟩ := exists_sphere_block K (half_pos hε) hL
  let A := exp (sphereTerm K + ε / 2)
  let C := A * √(((2 * k : ℕ) : ℝ) * eK)
  have hA : A < exp (sphereTerm K + ε) := exp_lt_exp.mpr (by linarith)
  obtain ⟨v, hv, ht, he, S, hS, hms⟩ := choose_prime (K := K) hD
    ((eventually_gt_atTop (2 * C)).and ((enlarge (exp_pos _) hA B C).and hs))
  let t := exp (start v)
  have hsmall x (hx : x ∈ S) : Small (t * C) x := by
    unfold C
    rw [← mul_assoc]
    exact small_of_ms (by positivity) (hms x hx)
  refine ⟨v, hv, t * C, by positivity, ?_, k, hk, ?_⟩
  · rw [mul_left_comm, pow_two]
    exact mul_lt_mul_of_pos_left ht (exp_pos _)
  · have : NeZero (2 * k) := ⟨by positivity⟩
    exact ⟨{ X := S
             vec := Function.Embedding.subtype _
             size := by rw [Fintype.card_coe, ← start_pow]; exact hS.le
             small := fun x => hsmall _ x.2
             bound := fun x => (power_bound hB (hsmall _ x.2)).trans
               ((add_le_add_left (hms _ x.2) _).trans he) }⟩

section
variable {v : FinPlace K} {B L W C : ℝ} {d : ℕ}

private theorem Candidates.repeatBlock (s : Candidates v B L W C q d)
    (hL : 1 ≤ L) {m : ℕ} (hm : 0 < m) :
    Nonempty (Candidates v B L W C (m * q) (m * d)) := by
  let e : Fin (m * q) ≃ Fin m × Fin q := finProdFinEquiv.symm
  let u (x : Fin m → s.X) (i : Fin (m * q)) := s.vec (x (e i).1) (e i).2
  have hu : Function.Injective u := by
    intro x y h
    funext j
    apply s.vec.injective
    funext k
    simpa [u] using congrFun h (e.symm (j, k))
  refine ⟨⟨_, ⟨u, hu⟩, ?_, fun x i => s.small _ _, ?_⟩⟩
  · rw [mul_comm m d, pow_mul, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    refine (mul_le_mul_of_nonneg_right (le_self_pow₀ hL hm.ne') (by positivity)).trans ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (zero_le_one.trans hL) (by positivity)) s.size _
  · intro x
    have : NeZero m := ⟨hm.ne'⟩
    calc
      _ = 𝔼 j, power B (s.vec (x j)) := by
        unfold power
        rw [← Finset.expect_product' (ι := Fin m), Finset.univ_product_univ]
        exact Fintype.expect_equiv e _ _ (fun _ => rfl)
      _ ≤ _ := Finset.expect_le Finset.univ_nonempty (fun _ _ => s.bound _)

private theorem Candidates.inj_mod (s : Candidates v B L W C q d)
    (hshort : 2 * C < exp (start v) ^ 2) :
    Function.Injective (fun x i => Res.red v (s.vec x i)) := by
  intro x y h
  apply s.vec.injective
  funext i
  exact sub_eq_zero.mp (vanish_short
    (by rw [map_sub]; exact sub_eq_zero.mpr (congrFun h i))
    ((s.small x).sub (s.small y) i) hshort)

/-- Short vectors representing every target after matrix and reduction. -/
private theorem Candidates.encode (s : Candidates v B L W C q d)
    (hB : 0 ≤ B) (hL : 2 < L) (hC : 0 ≤ C) (hshort : 2 * C < exp (start v) ^ 2) :
    ∃ (T : Matrix (Fin d) (Fin q) (Res v))
      (f : (Fin d → Res v) → Fin q → 𝓞 K),
      (∀ y, T *ᵥ (fun i => Res.red v (f y i)) = y) ∧
      (∀ y, Small (2 * C) (f y)) ∧
      𝔼 y, power B (f y) ≤ (1 + 3 * L⁻¹) * W ^ 2 := by
  have hL' := two_pos.trans hL
  have : Nonempty s.X := Fintype.card_pos_iff.mp
    (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) s.size))
  obtain ⟨T, h⟩ := matrix_project (d := d) _ (s.inj_mod hshort)
  let P (x : Fin q → 𝓞 K) := T *ᵥ (fun i => Res.red v (x i))
  let p (x : s.X) := P (s.vec x)
  have hm : 𝔼 y, miss p y ≤ L⁻¹ := h.trans (by
    rw [← one_div, div_le_div_iff₀ (by positivity) hL', one_mul, mul_comm]
    exact s.size)
  have e (y : Fin d → Res v) :
      ∃ z, P z = y ∧ Small (2 * C) z ∧ power B z ≤ (1 + 3 * miss p y) * W ^ 2 := by
    unfold miss
    by_cases hy : y ∈ Set.range p
    · rw [ite_eq_left hy, mul_zero, add_zero, one_mul]
      obtain ⟨x, rfl⟩ := hy
      exact ⟨s.vec x, rfl, fun i σ => (s.small x i σ).trans (by linarith only [hC]), s.bound x⟩
    · rw [ite_eq_right hy]
      have hl : L⁻¹ < 1 / 2 := by rw [← one_div]; exact one_div_lt_one_div_of_lt two_pos hL
      obtain ⟨a, b, rfl⟩ := exists_pair (hm.trans_lt hl) y
      refine ⟨_, ?_, (s.small a).sub (s.small b), ?_⟩
      · simp only [P, p, Pi.sub_apply, map_sub, ← mulVec_sub]
        rfl
      · exact (power_sub hB _ _).trans (by linarith only [s.bound a, s.bound b])
  choose f hf hsmall hpow using e
  refine ⟨T, f, hf, hsmall, (Finset.expect_le_expect (fun y _ => hpow y)).trans ?_⟩
  rw [← Finset.expect_mul, Finset.expect_add_distrib, Fintype.expect_const, ← Finset.mul_expect]
  gcongr

end

/-! ### Shape and existence -/

variable {v : FinPlace K} {D : ℕ}

namespace Shape

variable (S : Shape v D q)

theorem width (hq : 0 < q) : S.leaf.width = start v := by
  have hd : 0 < S.d := Nat.pos_of_mul_pos_left (S.len ▸ hq)
  have he : 0 < eK := Module.finrank_pos
  change log (Fintype.card (Fin S.d → Res v)) / (q * (eK : ℝ)) = _
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, log_pow, start]
  rw [show (q : ℝ) = 2 * S.d by exact_mod_cast S.len]
  field_simp

end Shape

private theorem lift_matrix (h : (D : 𝓞 K) ∉ v.asIdeal) :
    ∃ C : ℝ, ∀ {q d : ℕ} (T : Matrix (Fin d) (Fin q) (Res v)),
      ∃ M : Matrix (Fin q) (Fin q) (𝓞 K),
        (∀ i, Small C (M i)) ∧
        (∀ x i, (D : 𝓞 K) ^ 2 ∣ (M *ᵥ x) i - x i) ∧
        ∀ x (i : Fin q), Res.red v ((M *ᵥ x) i) =
          if h : i.val < d then (T *ᵥ (fun j => Res.red v (x j))) ⟨i, h⟩ else 0 := by
  have hn : (Res.red v (D : 𝓞 K)) ^ 2 ≠ 0 :=
    pow_ne_zero _ (mt (Res.red_eq_zero v).mp h)
  have hlift (y : Res v) : ∃ z, Res.red v z = y ∧ (D : 𝓞 K) ^ 2 ∣ z := by
    obtain ⟨a, ha⟩ := Res.red_surjective v (y / (Res.red v (D : 𝓞 K)) ^ 2)
    exact ⟨_ * a, by rw [map_mul, map_pow, ha, mul_div_cancel₀ _ hn], dvd_mul_right _ _⟩
  choose f hf hdvd using hlift
  obtain ⟨C, hC⟩ := Finite.exists_le fun (x : Res v × ΣK) => ‖embO x.2 (f x.1)‖
  refine ⟨1 + C, fun {q d} T => ?_⟩
  let I : Matrix (Fin q) (Fin q) (𝓞 K) := 1
  let F := of fun i j => f ((if h : (i : Fin q).val < d then T ⟨i, h⟩ j else 0) -
    Res.red v (I i j))
  refine ⟨I + F, fun i j σ => ?_, fun x i => ?_, fun x i => ?_⟩
  · rw [Matrix.add_apply, map_add]
    refine (norm_add_le ..).trans (add_le_add ?_ (hC (_, σ)))
    simp only [I, Matrix.one_apply]
    split <;> simp
  · rw [add_mulVec, show I = 1 from rfl, one_mulVec, Pi.add_apply, add_sub_cancel_left]
    simp only [mulVec, dotProduct, F, of_apply]
    exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_left (hdvd _) _
  · simp only [mulVec, dotProduct, Matrix.add_apply, F, of_apply, map_sum, map_mul, map_add, hf,
      add_sub_cancel]
    by_cases hi : i.val < d <;> simp only [hi, ↓reduceDIte, zero_mul, Finset.sum_const_zero]
    rfl

/-- Shapes in every positive multiple of a certain block length, with a fixed
auxiliary prime and uniform bounds on entries. -/
theorem exists_shapes (hD : 0 < D) {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) :
    ∃ (v : FinPlace K) (C : ℝ), 0 ≤ C ∧ ∃ b : ℕ, 0 < b ∧
      ∀ m : ℕ, 0 < m → ∃ S : Shape v D (m * b), S.Bounds B ε C := by
  obtain ⟨L, hL, hLe⟩ : ∃ L : ℝ, 2 < L ∧ 1 + 3 * L⁻¹ ≤ exp ε := by
    have he := one_lt_exp_iff.mpr hε
    obtain ⟨L, hL⟩ := exists_gt (max 2 (3 / (exp ε - 1)))
    obtain ⟨h₂, h₃⟩ := max_lt_iff.mp hL
    refine ⟨L, h₂, ?_⟩
    rw [← div_eq_mul_inv, add_comm, ← le_sub_iff_add_le, div_le_iff₀ (two_pos.trans h₂),
      mul_comm]
    exact ((div_lt_iff₀ (sub_pos.mpr he)).mp h₃).le
  obtain ⟨v, hv, C, hC, hshort, k, hk, ⟨s⟩⟩ :=
    exists_candidates (K := K) hD hB (two_pos.trans hL).le (half_pos hε)
  obtain ⟨R, hR⟩ := lift_matrix hv
  refine ⟨v, max R (2 * C), le_max_of_le_right (by positivity),
    2 * k, by positivity, fun m hm => ?_⟩
  obtain ⟨s'⟩ := s.repeatBlock (one_lt_two.trans hL).le hm
  obtain ⟨T, f, hf, hsmall, hp⟩ := s'.encode hB hL hC hshort
  obtain ⟨M, hM, hdvd, ht⟩ := hR T
  refine ⟨⟨m * k, mul_left_comm .., M, f, fun x i => by rw [ht, hf], hdvd⟩, ?_⟩
  refine ⟨fun i j σ => le_max_of_le_left (hM i j σ),
    fun x i σ => le_max_of_le_right (hsmall x i σ),
    hp.trans ((mul_le_mul_of_nonneg_right hLe (sq_nonneg _)).trans_eq ?_)⟩
  rw [← exp_add, ← exp_nat_mul, ← exp_nat_mul, ← exp_add]
  congr 1
  push_cast
  ring

end OAI.NumberTheory.Beal.Width
end
end

section
-- module Solutions.OAIQ852BL.Beal_Width_Low
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ScaledModel.countablyIncomplete _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.freq_zero _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.exact_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.unitDet_std _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.cp_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.cp_one _root_.OAI.NumberTheory.Beal.ScaledModel.cp_zero _root_.OAI.NumberTheory.Beal.ScaledModel.red_emb _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.Weighted.mem_overPrimes _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Width

open NumberField Module OAI.NumberTheory.Transcendence.Arith Real
open IsDedekindDomain

variable {K : Type} [Field K] [NumberField K] {D : ℕ}

theorem low_exists (hD : 1 < D) : Nonempty (Low K D) := by
  classical
  let I := Ideal.span {(D : 𝓞 K)}
  have hI : I ≠ 0 := mt Ideal.span_singleton_eq_bot.mp (by exact_mod_cast (by omega : D ≠ 0))
  let m (v : FinPlace K) := (Associates.mk v.asIdeal).count (Associates.mk I).factors
  let s := Set.Finite.toFinset (Ideal.hasFiniteMulSupport hI)
  refine ⟨⟨hD, s, Subtype.val, Subtype.val_injective, fun i => m i, ?_, ?_⟩⟩
  · intro i
    have h : i.val.asIdeal ^ m i ≠ 1 := Set.Finite.mem_toFinset _ |>.mp i.property
    exact Nat.pos_of_ne_zero fun he => h (by rw [he, pow_zero])
  · have h := Ideal.finprod_heightOneSpectrum_factorization hI
    rw [finprod_def, dite_eq_left (Ideal.hasFiniteMulSupport hI), ← Finset.prod_attach] at h
    exact h.symm

namespace Low
variable (L : Low K D)

theorem dvd_iff (x : 𝓞 K) : (D : 𝓞 K) ∣ x ↔ ∀ i, x ∈ L.prime i ^ L.m i := by
  rw [← Ideal.mem_span_singleton, L.factor, Ideal.prod_eq_iInf_of_pairwise_isCoprime]
  · simp [prime]
  · exact fun _ _ _ _ h => (HeightOneSpectrum.isCoprime_of_ne _ _ (L.inj.ne h)).pow

theorem mem (i : L.ι) : (D : 𝓞 K) ∈ L.prime i ^ L.m i :=
  (L.dvd_iff _).mp dvd_rfl i

theorem prod_card :
    ∏ i, Fintype.card (L.k i) ^ L.m i = D ^ finrank ℚ K := by
  have h := congrArg Ideal.absNorm L.factor
  rw [Ideal.absNorm_span_singleton, Algebra.norm_natCast, RingOfIntegers.rank, Int.natAbs_pow,
    Int.natAbs_natCast, map_prod] at h
  simpa only [k, Res.card, map_pow] using h.symm

theorem delta_pow_mem (i : L.ι) (b : ℕ) : L.δ ^ b ∈ L.prime i ^ b :=
  ((L.v i).intValuation_le_pow_iff_mem ..).mp (L.val_delta_pow i b).le

theorem dvd_delta_pow : ∃ b : ℕ, (D : 𝓞 K) ∣ L.δ ^ b := by
  obtain ⟨b, h⟩ := Finite.exists_le L.m
  exact ⟨b, (L.dvd_iff _).mpr fun i => Ideal.pow_le_pow_right (h i) (L.delta_pow_mem i b)⟩

/-! ### Reading leading terms -/

theorem prefix_char {i : L.ι} {b : ℕ} (hb : b < 2 * L.m i) :
    ((D ^ 2 : ℕ) : L.Prefix i b) = 0 := by
  rw [← map_natCast (L.clip i b), clip_zero, Nat.cast_pow]
  apply Ideal.pow_le_pow_right hb
  rw [two_mul, pow_add, pow_two]
  exact Ideal.mul_mem_mul (L.mem i) (L.mem i)

theorem insertLast_red (i : L.ι) (b : ℕ) (x : 𝓞 K) :
    L.insertLast i b (L.red i x) = L.clip i b (L.δ ^ b * x) :=
  AddMonoidHom.liftOfRightInverse_comp_apply ..

theorem insertLast_inj (i : L.ι) (b : ℕ) : Function.Injective (L.insertLast i b) := by
  rw [injective_iff_map_eq_zero]
  intro y
  obtain ⟨x, rfl⟩ := (Res.red_surjective (L.v i) : Function.Surjective (L.red i)) y
  rw [insertLast_red]
  exact (L.clip_shift_zero ..).mp

/-! ### Low signal -/

theorem red_rep (i : L.ι) (y : L.k i) : L.red i (L.rep i y) = y :=
  (Res.red_surjective _ y).choose_spec

variable {q : ℕ}

theorem signal_lead (z : L.Digits q) (j : Fin q) (i : L.ι) :
    L.signal z j -
        (∑ k : Fin (L.m i), L.δ ^ k.val * L.rep i (z i (finProdFinEquiv (k, j)))) ∈
      L.prime i ^ L.m i :=
  (L.crt _ _).choose_spec i

theorem bound_signal : ∃ B : ℝ, 0 ≤ B ∧ ∀ {q} (z : L.Digits q), Small B (L.signal z) := by
  obtain ⟨B, h⟩ := Finite.exists_le
    (fun (p : (K →+* ℂ) × (∀ i, Fin (L.m i) → L.k i)) => ‖embO p.1 (L.table p.2)‖)
  exact ⟨max 0 B, le_max_left .., fun z j σ => le_max_of_le_right (h (σ, _))⟩

theorem card_digits : Nat.card (L.Digits q) = (D ^ finrank ℚ K) ^ q := by
  classical
  rw [Digits, Nat.card_eq_fintype_card, Fintype.card_pi, ← L.prod_card, ← Finset.prod_pow]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [Fintype.card_fun, Fintype.card_fin, len, pow_mul]

theorem log_sum :
    ∑ i, L.m i * log (Nat.card (L.k i)) = finrank ℚ K * log D := by
  have h := congrArg (fun n : ℕ => log (n : ℝ)) L.prod_card
  simp only [Nat.cast_prod, Nat.cast_pow] at h
  rw [Real.log_prod (by intros; positivity)] at h
  simpa only [Nat.card_eq_fintype_card, log_pow] using h

end Low

end OAI.NumberTheory.Beal.Width
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Width_Setup
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.Eisenstein.instEuclideanDomain _root_.OAI.NumberTheory.Beal.ScaledModel.countablyIncomplete _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Width

open NumberField Module OAI.NumberTheory.Transcendence.Arith Real Filter Matrix
open scoped BigOperators

section

variable {K : Type} [Field K] [NumberField K] {D : ℕ}
local notation "eK" => finrank ℚ K

namespace Setup
variable (P : Setup K D)

theorem leaf_zero : P.leaf 0 = P.S.leaf := rfl
theorem leaf_succ (n) : P.leaf (n+1) = P.expand (P.leaf n) := rfl

include P in
theorem D_two : (2 : ℝ) ≤ D := by exact_mod_cast P.L.gt
include P in
theorem D_pos : (0 : ℝ) < D := two_pos.trans_le P.D_two

theorem width_expand (l) : (P.expand l).width = l.width + log D := by
  have hc : Fintype.card (P.expand l).α = Fintype.card l.α * (D ^ eK) ^ P.q := by
    rw [← Nat.card_eq_fintype_card]
    change Nat.card (l.α × P.L.Digits P.q) = _
    rw [Nat.card_prod, P.L.card_digits, Nat.card_eq_fintype_card]
  have hD := P.D_pos
  have he : 0 < eK := Module.finrank_pos
  rw [Leaf.width, Leaf.width, hc, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
    log_mul (by positivity) (by positivity), log_pow, log_pow, add_div, ← mul_assoc,
    mul_div_cancel_left₀ _ (mul_ne_zero (Nat.cast_ne_zero.mpr P.pos.ne')
      (Nat.cast_ne_zero.mpr he.ne'))]

theorem width (n) : (P.leaf n).width = start P.aux + n * log D := by
  induction n with
  | zero => rw [leaf_zero, Shape.width _ P.pos, Nat.cast_zero, zero_mul, add_zero]
  | succ n ih =>
    rw [leaf_succ, width_expand, ih, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_assoc]

end Setup

end

variable {K : Type} [Field K] [NumberField K] {D : ℕ}

namespace Setup
variable (P : Setup K D)

/-! ### Preserving margins -/

section
variable {B : ℝ} (hB : 0 ≤ B) (hlo : ∀ z : P.L.Digits P.q, Small B (P.L.signal z))
include hB hlo

private theorem margin_mix (x z j σ) :
    ‖embO σ (P.mix x z j)‖ + B ≤ D * (‖embO σ (x j)‖ + B) := by
  rw [mix, map_add, map_mul, map_natCast]
  refine (add_le_add_left (norm_add_le ..) _).trans ?_
  rw [norm_mul, Complex.norm_natCast, mul_add, add_assoc]
  exact add_le_add_right
    ((add_le_add_left (hlo z j σ) _).trans (by rw [← two_mul]; gcongr; exact P.D_two)) _

private theorem power_mix (x z) :
    power B (P.mix x z) ≤ (D : ℝ) ^ 2 * power B x := by
  simp only [power, Finset.mul_expect]
  refine Finset.expect_le_expect fun j _ => Finset.expect_le_expect fun σ _ => ?_
  rw [mul_add, mul_one, ← mul_pow]
  exact add_le_add (one_le_pow₀ (one_le_two.trans P.D_two))
    (pow_le_pow_left₀ (by positivity) (P.margin_mix hB hlo x z j σ) _)

open scoped Classical in
private theorem power_expand (l : Leaf K P.q) :
    𝔼 y, power B ((P.expand l).sig y) ≤ (D : ℝ) ^ 2 * 𝔼 x, power B (l.sig x) := by
  change 𝔼 y : l.α × P.L.Digits P.q, power B (P.mix (l.sig y.1) y.2) ≤ _
  rw [← Finset.univ_product_univ, Finset.expect_product, Finset.mul_expect]
  exact Finset.expect_le_expect fun x _ =>
    Finset.expect_le Finset.univ_nonempty (fun z _ => P.power_mix hB hlo (l.sig x) z)

variable {C ε : ℝ} (hs : P.S.Bounds B ε C)
include hs

private theorem power_le (n) :
    𝔼 x, power B ((P.leaf n).sig x) ≤ exp ((P.leaf n).width + sphereTerm K + ε) ^ 2 := by
  induction n with
  | zero =>
    rw [leaf_zero, P.S.width P.pos]
    exact hs.power_le
  | succ n ih =>
    rw [leaf_succ, width_expand]
    refine (P.power_expand hB hlo _).trans <|
      (mul_le_mul_of_nonneg_left ih (sq_nonneg _)).trans_eq ?_
    rw [add_comm _ (log D), add_assoc (log D), add_assoc (log D), exp_add (log D),
      exp_log P.D_pos, mul_pow]

private theorem shaped (n) : (P.leaf n).Shaped ε := by
  rw [Leaf.Shaped, div_le_iff₀' two_pos, log_le_iff_le_exp (by positivity),
    two_mul, exp_add, ← pow_two, add_sub_assoc]
  refine le_trans ?_ (P.power_le hB hlo hs n)
  calc
    _ = 𝔼 x, 𝔼 i, 𝔼 σ : K →+* ℂ, (1 + ‖embO σ ((P.leaf n).sig x i)‖ ^ 2) := by
      simp only [Finset.expect_add_distrib, Fintype.expect_const]
      congr 1
      refine Eq.trans ?_ (Finset.expect_comm ..).symm
      exact Finset.expect_congr rfl fun _ _ => Finset.expect_comm ..
    _ ≤ _ := by
      unfold power
      gcongr
      exact le_add_of_nonneg_right hB

private theorem signal_le {R : ℝ} (hR : 0 ≤ R) (hR' : C + B ≤ R) (n x) :
    Small (R * exp (P.leaf n).width) ((P.leaf n).sig x) := by
  intro j σ
  refine (le_add_of_nonneg_right hB).trans ?_
  induction n with
  | zero =>
    have e : 1 ≤ exp (start P.aux) := one_le_exp_iff.mpr (by
      unfold start
      exact div_nonneg (log_nonneg (by exact_mod_cast Fintype.card_pos)) (by positivity))
    refine (add_le_add_left (hs.signal x j σ) _).trans (hR'.trans ?_)
    rw [leaf_zero, P.S.width P.pos]
    exact le_mul_of_one_le_right hR e
  | succ n ih =>
    refine (P.margin_mix hB hlo ((P.leaf n).sig x.1) x.2 j σ).trans <|
      (mul_le_mul_of_nonneg_left (ih x.1) P.D_pos.le).trans_eq ?_
    rw [leaf_succ, width_expand, exp_add, exp_log P.D_pos, mul_comm (D : ℝ), mul_assoc]

end

/-! ### Gate size -/

section
variable {R : ℝ} (hR : 1 ≤ R) (hq : (P.q : ℝ) ≤ R)
include hR hq

omit hR in
private theorem sum_le {f : Fin P.q → 𝓞 K} {σ : K →+* ℂ} {u : ℝ} (hu : 0 ≤ u)
    (h : ∀ i, ‖embO σ (f i)‖ ≤ u) :
    ‖embO σ (∑ i, f i)‖ ≤ R * u := by
  rw [map_sum]
  refine (norm_sum_le_of_le _ (fun i _ => h i)).trans ?_
  simpa using mul_le_mul_of_nonneg_right hq hu

private theorem gate_le (hM : ∀ i, Small R (P.S.M i)) (hd : ∀ σ, ‖embO σ P.L.δ‖ ≤ R)
    {x y : Fin P.q → 𝓞 K} {u : ℝ} (hu : 0 ≤ u)
    (hx : Small (R * u) x) (hy : Small (R * u) y) :
    Small (R ^ 9 * u ^ 2) (P.stage.gate x y) := by
  have hR₀ := zero_le_one.trans hR
  let V := R * (R * (R * u))
  have hV : 0 ≤ V := by positivity
  intro k σ
  have hv (z : Fin P.q → 𝓞 K) (hz : Small (R * u) z) (i) :
      ‖embO σ ((P.stage.M *ᵥ z) i)‖ ≤ V := by
    rw [mulVec, dotProduct]
    refine P.sum_le hq (by positivity) (fun j => ?_)
    rw [map_mul, norm_mul]
    exact mul_le_mul (hM i j σ) (hz j σ) (norm_nonneg _) hR₀
  rw [Stage.gate, Stage.mul, show R ^ 9 * u ^ 2 = R * (R * (R * (V * V))) by unfold V; ring]
  refine P.sum_le hq (by positivity) (fun i =>
    P.sum_le hq (by positivity) (fun j => ?_))
  have h := mul_le_mul (hv x hx i) (hv y hy j) (norm_nonneg _) hV
  split_ifs
  · rw [map_mul, norm_mul]
    exact h.trans (le_mul_of_one_le_left (by positivity) hR)
  · rw [map_mul, norm_mul, map_mul, norm_mul]
    exact mul_le_mul (hd σ) h (by positivity) hR₀
  · rw [map_zero, norm_zero]
    positivity

private theorem tame {B ε C c : ℝ} (hB : 0 ≤ B)
    (hlo : ∀ z : P.L.Digits P.q, Small B (P.L.signal z))
    (hs : P.S.Bounds B ε C)
    (hR' : C + B ≤ R) (hd : ∀ σ, ‖embO σ P.L.δ‖ ≤ R) (hc : R ^ 9 ≤ exp c)
    (n : ℕ) : P.stage.Tame (P.leaf n) c := by
  have hx := P.signal_le hB hlo hs (zero_le_one.trans hR) hR' n
  constructor
  · intro σ x i
    rw [exp_add, mul_comm]
    exact (hx x i σ).trans (mul_le_mul_of_nonneg_right
      ((le_self_pow₀ hR (by decide)).trans hc) (exp_pos _).le)
  · intro σ x y i
    rw [exp_add, two_mul, exp_add, ← pow_two, mul_comm]
    have hM : ∀ i, Small R (P.S.M i) := fun i j τ =>
      (hs.mat i j τ).trans ((le_add_of_nonneg_right hB).trans hR')
    exact (P.gate_le hR hq hM hd (exp_pos _).le (hx x) (hx y) i σ).trans
      (mul_le_mul_of_nonneg_right hc (sq_nonneg _))

end

end Setup

private theorem rate_pow (g : Rate) :
    g.r 100000000 ^ 9 ≤ exp (g.r 10) := by
  rw [g.r_pow, ← log_le_iff_le_exp (by positivity), g.log_r]
  have h1 : ((100000000 * (9 : ℤ) : ℤ) : ℝ) ≤ g.r 1 :=
    le_trans (by norm_num) g.big.le
  exact le_trans (mul_le_mul_of_nonneg_left (log_le_self (by positivity)) (by positivity))
    ((mul_le_mul_of_nonneg_right h1 (by positivity)).trans (by
      rw [← g.r_add]; exact g.r_strictMono.monotone (by decide)))

/-- Static constraints are achievable, independently of angle. -/
theorem exists_setup (hD : 1 < D) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ g in atTop, ∀ a : Angle, ∃ P : Setup K D, P.angle = a ∧ P.Static g ε := by
  obtain ⟨L⟩ := low_exists (K := K) hD
  obtain ⟨B, hB, hlo⟩ := L.bound_signal
  obtain ⟨v, C, _hC, b, hb, hs⟩ := exists_shapes (K := K) (one_pos.trans hD) hB hε
  obtain ⟨M, hM⟩ := Finite.exists_le L.m
  obtain ⟨E, hE⟩ := Finite.exists_le fun σ => ‖embO σ L.δ‖
  filter_upwards [Rate.big_n b, Rate.big_n M, Rate.big_r E,
    Rate.big_r (C + B), Rate.big_r (start v), Rate.big_r (log (Nat.card (Res v))),
    Rate.big_r (finrank ℚ K * log D)] with g hb' hm he hc hw hl hd a
  obtain ⟨S, hS⟩ := hs _ (g.n_pos 10000000)
  let P : Setup K D := ⟨a, _, Nat.mul_pos (g.n_pos _) hb, v, L, S⟩
  have hq : P.q ≤ g.n 100000000 := (Nat.mul_le_mul_left _ hb').trans (by
    rw [← g.n_add]; exact g.n_strictMono.monotone (by decide))
  have hr : g.r 1 ≤ g.r 100000000 := g.r_strictMono.monotone (by decide)
  refine ⟨P, rfl, {
    q_lo := Nat.le_mul_of_pos_right _ hb
    q_hi := hq
    m_le := fun i => (hM i).trans hm
    step_log := hd
    launch_log := hl
    width_zero := ?_
    shaped := P.shaped hB hlo hS
    tame := P.tame ?_ ?_ hB hlo hS (hc.trans hr)
      (fun σ => (hE σ).trans (he.trans hr)) (rate_pow g)
  }⟩
  · rw [P.leaf_zero, P.S.width P.pos]
    exact hw.trans (g.r_strictMono.monotone (by decide))
  · rw [← g.r_zero]
    exact g.r_strictMono.monotone (by decide)
  · exact (Nat.cast_le (α := ℝ)).mpr hq |>.trans_eq (g.cast_n _)

end OAI.NumberTheory.Beal.Width
end
end

section
-- module Solutions.OAIQ852BL.Beal_Width_Algebra
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Width

open NumberField Matrix

variable {K : Type} [Field K] {q : ℕ}

theorem mul_sum (S : Stage K q) (x y) (k) :
    S.mul x y k = ∑ i, ∑ j, twist S k i j * (x i * y j) := by
  simp [Stage.mul, twist, ite_mul]

variable [NumberField K] {D : ℕ}

namespace Setup
variable (P : Setup K D)

theorem gate_mix (x y z w k) :
    P.stage.gate (P.mix x z) (P.mix y w) k =
      D ^ 2 * P.stage.gate x y k +
      D * P.stage.gate x (P.L.signal w) k +
      P.stage.gate (P.L.signal z) (P.mix y w) k := by
  have h (x z) : P.mix x z = (D : 𝓞 K) • x + P.L.signal z := rfl
  simp only [Stage.gate, mul_sum, h, mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Exact ordinary convolution at launch. -/
theorem launch_red (x : Bool × Fin P.S.d → Res P.aux) (k : Fin P.q) :
    Res.red P.aux (P.stage.gate (P.S.sig (fun i => x (false, i)))
      (P.S.sig (fun i => x (true, i))) k) = Segre.coeff x k := by
  have h := P.S.len
  have hd : P.S.d ≤ P.q := by omega
  have miss (i : Fin P.q) (hi : i ∉ Set.range (Fin.castLE hd)) :
      ¬i.val < P.S.d := fun e => hi ⟨⟨_, e⟩, rfl⟩
  simp only [Stage.gate, mul_sum, map_sum, map_mul, stage, P.S.target, Segre.coeff]
  symm
  refine Fintype.sum_of_injective _ (Fin.castLE_injective hd) _ _ (fun i hi => ?_) (fun i => ?_)
  · simp [miss i hi]
  refine Fintype.sum_of_injective _ (Fin.castLE_injective hd) _ _ (fun j hj => ?_) (fun j => ?_)
  · simp [miss j hj]
  have e : i.val + j.val ≠ k.val + P.q := by omega
  by_cases a : i.val + j.val = k.val
  · simp [twist, a]
  · simp [twist, a, e]

/-! ### Carry expansion of pre-gate inputs -/

private theorem twist_slot (r a b : ℕ) :
    ∃ c : ℕ, (a + b) / P.q = a / P.q + b / P.q + c ∧
      twist P.stage (P.slot r) (P.slot a) (P.slot b) =
        if (a + b) % P.q = r % P.q then P.L.δ ^ c else 0 := by
  refine ⟨_, Nat.add_div P.pos, ?_⟩
  have hr := Nat.mod_lt r P.pos
  simp only [twist, slot, stage, Nat.add_mod_eq_sub]
  by_cases hc : a % P.q + b % P.q < P.q
  · simp [hc, not_le.mpr hc, show a % P.q + b % P.q ≠ r % P.q + P.q by omega]
  · have he : a % P.q + b % P.q - P.q = r % P.q ↔
        a % P.q + b % P.q = r % P.q + P.q := by omega
    simp [hc, le_of_not_gt hc, he, show a % P.q + b % P.q ≠ r % P.q by omega]
    split <;> simp_all

variable (i : P.L.ι)

private theorem term_mem (x z) (a : P.Idx i) :
    P.term i x z a ∈ P.L.prime i ^ (P.deg a / P.q) := by
  cases a with
  | inl a => exact Ideal.mul_mem_right _ _ (P.L.delta_pow_mem i _)
  | inr j =>
    have hd : (P.N i + j.val) / P.q = P.L.m i := by
      rw [N, Low.len, mul_comm, Nat.mul_add_div P.pos, Nat.div_eq_of_lt j.isLt, add_zero]
    rw [term, deg, hd]
    have h : (P.stage.M *ᵥ P.mix x z) j - P.L.signal z j ∈ P.L.prime i ^ P.L.m i := by
      refine (P.L.dvd_iff _).mp ?_ i
      rw [← sub_add_sub_cancel _ (P.mix x z j)]
      exact dvd_add (dvd_trans (dvd_pow_self _ two_ne_zero) (P.S.sub_dvd ..))
        (by rw [mix, add_sub_cancel_right]; exact dvd_mul_right _ _)
    rw [← sub_add_sub_cancel _ (P.L.signal z j)]
    exact add_mem h (P.L.signal_lead z j i)

private theorem sum_term (x z) (j : Fin P.q) :
    (∑ a, if P.slot (P.deg a) = j then P.term i x z a else 0) =
      (P.stage.M *ᵥ P.mix x z) j := by
  have s1 (k : Fin (P.L.m i)) (j : Fin P.q) :
      P.slot (finProdFinEquiv (k, j)).val = j :=
    congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (k, j))
  have s2 (j : Fin P.q) : P.slot (P.N i + j.val) = j := by
    ext
    rw [slot]
    change _ % _ = _
    rw [N, Low.len, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  have s3 (k : Fin (P.L.m i)) (j : Fin P.q) :
      (finProdFinEquiv (k, j)).val / P.q = k.val :=
    congrArg (fun a => a.1.val) (finProdFinEquiv.symm_apply_apply (k, j))
  rw [Fintype.sum_sum_type, ← Equiv.sum_comp (finProdFinEquiv
    (m := P.L.m i) (n := P.q)), Fintype.sum_prod_type]
  simp only [deg, term, s1, s2, s3, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, add_sub_cancel]

private theorem gate_contrib (x y) (z w) (r : ℕ) :
    P.stage.gate (P.mix x z) (P.mix y w) (P.slot r) =
      ∑ a, ∑ b, P.contrib i x y z w r a b := by
  have row (j : Fin P.q) :
      (∑ k, twist P.stage (P.slot r) j k *
        ((P.stage.M *ᵥ P.mix x z) j * (P.stage.M *ᵥ P.mix y w) k)) =
      ∑ b, twist P.stage (P.slot r) j (P.slot (P.deg b)) *
        ((P.stage.M *ᵥ P.mix x z) j * P.term i y w b) := by
    simp only [← P.sum_term i y w, Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    simp
  simp only [Stage.gate, mul_sum, row]
  rw [Finset.sum_comm]
  refine Eq.trans ?_ (Finset.sum_comm (f := fun b a => P.contrib i x y z w r a b))
  refine Finset.sum_congr rfl (fun b _ => ?_)
  simp only [← P.sum_term i x z, Finset.sum_mul, Finset.mul_sum, ite_mul, zero_mul, mul_ite,
    mul_zero]
  rw [Finset.sum_comm]
  simp [contrib]

private theorem contrib_high (x y) (z w) (r : ℕ) (a b : P.Idx i)
    (h : r < P.deg a + P.deg b) :
    P.L.clip i (r / P.q) (P.contrib i x y z w r a b) = 0 := by
  obtain ⟨c, hc, ht⟩ := P.twist_slot r (P.deg a) (P.deg b)
  rw [contrib, ht]
  split
  · rename_i he
    have hs : r / P.q < (P.deg a + P.deg b) / P.q := by
      apply lt_of_not_ge
      intro hf
      have e := Nat.mul_le_mul_left P.q hf
      apply h.not_ge
      simpa only [Nat.mod_add_div] using Nat.add_le_add he.le e
    rw [Low.clip_zero]
    apply Ideal.pow_le_pow_right hs
    rw [hc, pow_add, pow_add, mul_comm _ (_ ^ c)]
    exact Ideal.mul_mem_mul (P.L.delta_pow_mem ..)
      (Ideal.mul_mem_mul (P.term_mem ..) (P.term_mem ..))
  · rw [zero_mul, map_zero]

private theorem contrib_head (x y) (z w) (r : ℕ) (a b : Fin (P.N i)) (h : a.val + b.val = r) :
    P.L.clip i (r / P.q) (P.contrib i x y z w r (.inl a) (.inl b)) =
      P.L.insertLast i (r / P.q) (z i a * w i b) := by
  obtain ⟨c, hc, ht⟩ := P.twist_slot r a.val b.val
  rw [contrib, deg, deg, term, term, ht, ite_eq_left (by rw [h])]
  conv_rhs =>
    rw [← P.L.red_rep i (z i a), ← P.L.red_rep i (w i b), ← map_mul, Low.insertLast_red]
  rw [h] at hc
  congr 1
  rw [hc, pow_add, pow_add]
  ac_rfl

end Setup

namespace Setup
variable (P : Setup K D) (i : P.L.ι)

/-- Reading a gate through output digit of degree `r`. This equals the
pure convolution of low digits plus terms whose combined input weights
strictly exceed the output threshold. (The high remainder terms have
weight zero.) -/
theorem carry (x : Bool → Fin P.q → 𝓞 K) (z : Bool → P.L.Digits P.q)
    (r : ℕ) (hr : r < 2 * P.N i - 1) :
    P.L.clip i (r / P.q)
      (P.stage.gate (P.mix (x false) (z false)) (P.mix (x true) (z true)) (P.slot r)) =
    P.L.insertLast i (r / P.q) (Segre.coeff (fun v : Bool × Fin (P.N i) => z v.1 i v.2) r) +
      ∑ a, ∑ b,
        if 2 * wo (P.N i) r < wi (P.N i) (P.deg a) + wi (P.N i) (P.deg b) then
          P.L.clip i (r / P.q) (P.contrib i (x false) (x true) (z false) (z true) r a b)
        else 0 := by
  rw [P.gate_contrib i, ← sub_eq_iff_eq_add, eq_comm]
  simp only [Segre.coeff, map_sum, ← Finset.sum_sub_distrib]
  have high (a : P.Idx i) (ha : a ∉ Set.range Sum.inl) : P.N i ≤ P.deg a := by
    cases a with
    | inl a => exact (ha ⟨_, rfl⟩).elim
    | inr j => exact Nat.le_add_right ..
  unfold wo wi
  refine Fintype.sum_of_injective _ Sum.inl_injective _ _ ?_ (fun a => ?_)
  · intro a ha
    refine Finset.sum_eq_zero fun b _ => ?_
    split
    · exact sub_self _
    rw [sub_zero]
    exact P.contrib_high i _ _ _ _ _ _ _ (by have := high a ha; omega)
  refine Fintype.sum_of_injective _ Sum.inl_injective _ _ ?_ (fun b => ?_)
  · intro b hb
    split
    · exact sub_self _
    rw [sub_zero]
    exact P.contrib_high i _ _ _ _ _ _ _ (by have := high b hb; omega)
  rw [deg, deg]
  split
  · rename_i h
    rw [ite_eq_right (by omega), sub_zero, P.contrib_head _ _ _ _ _ _ _ _ h]
  rw [map_zero]
  split
  · exact (sub_self _).symm
  rw [sub_zero]
  exact (P.contrib_high i _ _ _ _ _ _ _ (by rw [deg, deg]; omega)).symm

end Setup

end OAI.NumberTheory.Beal.Width
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Width_Gradient
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Width

open Real

variable {n : ℕ} {s H : ℝ}

theorem ig_nonneg (hs : 0 ≤ s) (n a : ℕ) : 0 ≤ ig n s a := by
  unfold ig; positivity

theorem ig_lb (hs : 0 ≤ s) (a : Fin n) : 2 * s ≤ ig n s a :=
  le_mul_of_one_le_right (by positivity) (by exact_mod_cast (show 1 ≤ wi n a by unfold wi; omega))

theorem ig_high {a : ℕ} (ha : n ≤ a) : ig n s a = 0 := by
  rw [ig, show wi n a = 0 by unfold wi; omega, Nat.cast_zero, mul_zero]

theorem center_nonneg (hs : 0 ≤ s) (n : ℕ) : 0 ≤ center n s := by
  unfold center; positivity

theorem ig_rev (s) (a : Fin n) :
    ig n s a + ig n s a.rev = 2 * center n s := by
  have h : wi n a + wi n a.rev = 2 * n := by
    unfold wi
    rw [Fin.val_rev]
    omega
  rw [ig, ig, ← mul_add, ← Nat.cast_add, h, Nat.cast_mul, Nat.cast_ofNat, center]
  ring

theorem og_rev (s H) (r : Fin (2 * n - 1)) :
    og n s H r + og n s H r.rev = 2 * (center n s + H) := by
  have h : wo n r + wo n r.rev = 2 * n := by
    unfold wo
    rw [Fin.val_rev]
    omega
  rw [og, og, add_add_add_comm, ← mul_add, ← Nat.cast_add, h, Nat.cast_mul, Nat.cast_ofNat,
    center]
  ring

/-- Correction terms at scale `s ≥ H` are covered by input gradients. -/
theorem correction_le (hs : 0 ≤ s) (hs' : H ≤ s) {a b r : ℕ}
    (h : 2 * wo n r < wi n a + wi n b) :
    2 * og n s H r ≤ ig n s a + ig n s b := by
  have h' : (2 : ℝ) * wo n r + 1 ≤ wi n a + (wi n b : ℝ) := by exact_mod_cast h
  unfold og ig
  linarith only [hs', mul_le_mul_of_nonneg_left h' hs]

/-- If the input gradients are bumped up by `H`, they cover
the output height also on the leading terms. -/
theorem leading_eq (s H) (a b : Fin n) :
    2 * og n s H (a.val + b.val) = (ig n s a + H) + (ig n s b + H) := by
  have h : wi n a + wi n b = 2 * wo n (a.val + b.val) := by unfold wi wo; omega
  rw [og, ig, ig, add_add_add_comm _ H, ← mul_add, ← Nat.cast_add, h, Nat.cast_mul, Nat.cast_ofNat]
  ring

variable (g : Angle)

theorem widen_mono : Monotone (widen g) :=
  fun _ _ h => mul_le_mul_of_nonneg_left h (by have := g.pos; positivity)

theorem le_widen (hx : 0 ≤ s) : s ≤ widen g s :=
  le_mul_of_one_le_left hx (by linarith [g.pos])

/-- Widening compensates for angular loss. -/
theorem widen_compensates (hx : 0 ≤ s) :
    s ≤ (1 - g.η) * widen g s := by
  rw [widen, ← mul_assoc]
  apply le_mul_of_one_le_left hx
  linarith only [mul_nonneg g.pos.le (show 0 ≤ 1 - 2 * g.η by linarith [g.small])]

theorem le_cap (hH : 0 ≤ H) (n a : ℕ) : widen g (ig n (2 * H) a) ≤ cap g n H a :=
  widen_mono g (le_add_of_nonneg_right hH)

theorem cap_nonneg (hH : 0 ≤ H) (n a : ℕ) : 0 ≤ cap g n H a := by
  rw [← widen_zero g]
  exact (widen_mono g (ig_nonneg (by positivity) n a)).trans (le_cap g hH n a)

/-- Reverse both input strings to reverse the convolution output. -/
theorem coeff_rev {F : Type} [NonUnitalNonAssocSemiring F] (x : Bool × Fin n → F)
    (r : Fin (2 * n - 1)) :
    Segre.coeff (fun v => x (v.1, v.2.rev)) r = Segre.coeff x r.rev := by
  unfold Segre.coeff
  refine Fintype.sum_equiv Fin.revPerm _ _ (fun a =>
    Fintype.sum_equiv Fin.revPerm _ _ (fun b => ?_))
  have e : a.val + b.val = r.val ↔ a.rev.val + b.rev.val = r.rev.val := by
    rw [Fin.val_rev, Fin.val_rev, Fin.val_rev]
    omega
  simp only [e]
  rfl

/-! ### Budgets -/

private theorem sum_ig (n : ℕ) (s : ℝ) :
    ∑ a : Fin n, ig n s a = n * center n s := by
  apply mul_left_cancel₀ (show (2 : ℝ) ≠ 0 from two_ne_zero)
  calc
    _ = (∑ a : Fin n, ig n s a) + ∑ a : Fin n, ig n s a.rev := by
      rw [two_mul, Fintype.sum_equiv Fin.revPerm (fun a : Fin n => ig n s a.rev)
        (fun a => ig n s a) (fun _ => rfl)]
    _ = _ := by
      simp only [← Finset.sum_add_distrib, ig_rev, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      ring

theorem spent_eq (n : ℕ) (H h : ℝ) :
    spent g n H h = 2 * n * H * (4 * n + 1) * (1 + 2 * g.η) * g.ω * h := by
  rw [spent, Fintype.sum_prod_type]
  dsimp only
  rw [Finset.sum_const, ← Finset.sum_mul, ← Finset.sum_mul]
  simp only [cap, widen, ← Finset.mul_sum, Finset.sum_add_distrib, sum_ig, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Fintype.card_bool, Nat.cast_ofNat]
  unfold center
  ring

theorem gain_eq (n : ℕ) (H h : ℝ) :
    gain g n H h =
      g.ω * h * (2 * n * H - H * loss g (2 * n)) := by
  rw [gain, val, seg, center, spent_eq, loss]
  ring

theorem gain_le_seg (n : ℕ) {H h : ℝ} (hH : 0 ≤ H) (hh : 0 ≤ h) :
    gain g n H h ≤ seg g n H h := by
  have e : 2 * (n : ℝ) - loss g (2 * n) ≤
      2 * n * (1 - 10 * g.η) - √(2 * (n : ℝ)) := by
    have hp := g.pos
    unfold loss
    linarith only [show 0 ≤ (12 * g.η + 4 * (g.η * (2 * n))) * (2 * n) + √(2 * (n : ℝ))
      by positivity]
  rw [gain_eq, mul_comm _ H, ← mul_sub, ← mul_assoc, mul_comm _ H, ← mul_assoc, seg]
  exact mul_le_mul_of_nonneg_left e (by have := g.omega_pos; positivity)

/-! ### Price target -/

open NumberField WindowPrice

end OAI.NumberTheory.Beal.Width
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Width_Cross
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.LocalModel.μShape_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Width
open ProbeCalculus Cone

private theorem weight_lb (g : Angle) {x y r : ℝ}
    (hx : x ∈ g.left) (hy : y ∈ g.right) (hr : r ∈ g.mid) :
    (1 - g.η) / 2 ≤ (y-r)/(y-x) ∧ (1 - g.η) / 2 ≤ (r-x)/(y-x) := by
  have hxy : 0 < y - x := sub_pos.mpr <| hx.2.trans_lt (g.left_lt_right.trans_le hy.1)
  have e := g.radii (r₁ := (y-r)/(y-x)) (r₂ := (r-x)/(y-x))
    hx hy hr zero_le_one (by field_simp <;> ring) (by field_simp <;> ring)
  rw [mul_one] at e
  exact ⟨e.1.1, e.2.1⟩

theorem exists_site (g : Angle) {s t h : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hh : 2 * h ≤ s + t) :
    ∃ a : Plane,
      (∀ r ∈ g.left, temp r a ≤ widen g s) ∧
      (∀ r ∈ g.right, temp r a ≤ widen g t) ∧
      ∀ r ∈ g.mid, h ≤ temp r a := by
  let X := g.right.lo - g.left.lo
  let Y := g.right.hi - g.left.hi
  have hx : 0 < X := sub_pos.mpr (g.left.lt.trans g.left_lt_right)
  have hy : 0 < Y := sub_pos.mpr (g.left_lt_right.trans g.right.lt)
  let u : Plane := WithLp.toLp 2 ![-1/X, g.right.lo/X]
  let v : Plane := WithLp.toLp 2 ![1/Y, -g.left.hi/Y]
  let a := widen g s • u + widen g t • v
  have hws := hs.trans (le_widen g hs)
  have hwt := ht.trans (le_widen g ht)
  have e (r) : temp r a =
      widen g s * ((g.right.lo - r) / X) + widen g t * ((r - g.left.hi) / Y) := by
    simp [a, temp, u, v]
    ring
  refine ⟨a, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩
  · rw [e]
    have hp := mul_nonpos_of_nonneg_of_nonpos hwt
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr.2) hy.le)
    exact (add_le_of_nonpos_right hp).trans (mul_le_of_le_one_right hws
      ((div_le_one hx).mpr (sub_le_sub_left hr.1 _)))
  · rw [e]
    have hp := mul_nonpos_of_nonneg_of_nonpos hws
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr.1) hx.le)
    exact (add_le_of_nonpos_left hp).trans (mul_le_of_le_one_right hwt
      ((div_le_one hy).mpr (sub_le_sub_right hr.2 _)))
  · rw [e]
    have hs' := mul_le_mul_of_nonneg_left
      (weight_lb g g.left.lo_mem g.right.lo_mem hr).1 hws
    have ht' := mul_le_mul_of_nonneg_left
      (weight_lb g g.left.hi_mem g.right.hi_mem hr).2 hwt
    refine le_trans ?_ (add_le_add hs' ht')
    linarith only [hh, widen_compensates g hs, widen_compensates g ht]

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {X Y : Type}

namespace Side

variable {W : World L} {g : Angle} {b : Bool} {s t h : ℝ}
  {x : W.Val (fun _ => X)} {y : W.Val (fun _ => Y)}

theorem lower (hx : Side W g b s x) (ht : 0 ≤ t) (hle : t ≤ s) : Side W g b t x :=
  ⟨ht, hx.typed, hx.high.cool (by simpa using widen_mono g hle)⟩

theorem floor (hx : Side W g b s x) : W.At 0 x := by
  simpa using (hx.lower le_rfl hx.nonneg).high

theorem all (hx : Side W g b s x) : W.Typed g.all x := hx.typed.mono (g.side_le b)

theorem combine (hx : Side W g false s x) (hy : Side W g true t y)
    (hh : 2 * h ≤ s + t) {G : ι → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    (f : ∀ i, X → Y → G i) :
    W.Has (Probe.mask (I := g.all) g.mid 0 (up h)) (fun i w => f i (x i w) (y i w)) := by
  obtain ⟨a, ha, hb, hc⟩ := exists_site g hx.nonneg hy.nonneg hh
  have typed := hx.all.map₂ hy.all f
  have hx' := hx.high.cool_on (b := a) hx.typed (by simpa using ha)
  have hy' := hy.high.cool_on (b := a) hy.typed (by simpa using hb)
  have site := World.has_tap.mpr ⟨typed, hx'.map₂ hy' f⟩
  rw [← Probe.focus_tap _ g.mid_le] at site
  exact (site.change_focus g.mid_le (hx.floor.map₂ hy.floor f)).mono
    (Probe.mask_mono g.mid_le (by simpa using hc))

open NumberField

theorem combine_exact (hx : Side W g false s x) (hy : Side W g true t y)
    (hh : 2 * h ≤ s + t) {K : Type} [Field K] (f : X → Y → 𝓞 K) :
    W.HasTapMod g.cut h 0 (fun i w => f (x i w) (y i w)) where
  typed := hx.all.map₂ hy.all (fun _ => f)
  floor := hx.floor.map₂ hy.floor (fun _ => f)
  send φ _ := hx.combine hy hh (fun i a b => φ i (f a b))

end Side

end OAI.NumberTheory.Beal.Width
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Width_Prefixes
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.LocalModel.μShape_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Width
open ProbeCalculus Cone NumberField

variable {K : Type} [Field K] [NumberField K] {D : ℕ}
variable {P : Setup K D} {A : Type} [Fintype A] [DecidableEq A] (r : Run P A)

namespace Run

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}

variable (W : World L) (x : W.Val (fun _ => r.large.Assign))

variable {r W x} {s : ℝ}

private theorem typed
    (hx : W.Assigns (fun _ => r.large.env) x)
    (a : A) (b : Bool) {Y : Type} (f : (r.large.leaf a).α → Y) :
    W.Typed (P.angle.side b) (fun z w => f (x z w a b)) :=
  hx.typed (.of_forall fun _ => (r.large.typed_proj a b).post f)

private theorem has_sum {Y : Type} [Finite Y] [AddCommGroup Y]
    {I : Sector} {T : Probe L I (fun _ => Y)}
    {J : Type} [Fintype J] {f : J → W.Val (fun _ => Y)}
    (hf : ∀ j, W.Has T (f j)) :
    W.Has T (fun i w => ∑ j, f j i w) := by
  simpa only [← Finset.sum_apply] using
    World.has_sum (d := Finset.univ) fun j _ => hf j

private theorem has_iff_of_sub {Y : Type} [Finite Y] [AddCommGroup Y]
    {I : Sector} {T : Probe L I (fun _ => Y)}
    {f g : W.Val (fun _ => Y)} (h : W.Has T (f - g)) :
    W.Has T f ↔ W.Has T g :=
  ⟨fun hf => by simpa using hf.sub h, fun hg => by simpa using h.add hg⟩

namespace Loaded
variable (h : r.Loaded W x s)
include h

theorem nonneg : 0 ≤ s := r.nonneg.trans h.high

/-- A side function is tapped at zero. -/
theorem bottom (a : A) (b : Bool) {Y : Type} (f : (r.large.leaf a).α → Y) :
    Side W P.angle b 0 (fun z w => f (x z w a b)) where
  nonneg := le_rfl
  typed := typed h.ax a b f
  high := by rw [widen_zero, up_zero]; exact h.ax.zero.map (fun _ y => f (y a b))

/-- The low part is tapped through height 2H. -/
theorem low (a : A) (b : Bool) {Y : Type} (f : P.L.Digits P.q → Y) :
    Side W P.angle b (2 * r.H) (fun z w => f (x z w a b).2) where
  nonneg := mul_nonneg two_pos.le r.nonneg
  typed := typed h.ax a b (fun y => f y.2)
  high := by
    have hw : W.At (up (widen P.angle (2 * r.H))) (fun z w => (x z w a b).2) := by
      refine World.at_pi.mpr fun i => World.at_pi.mpr fun j => (h.given a i (b, j)).cool ?_
      simp only [temp_up]
      exact fun _ => widen_mono _ ((by gcongr; exact h.high : 2 * r.H ≤ 2 * s).trans
        (ig_lb h.nonneg j))
    exact hw.map (fun _ => f)

private theorem part (a : A) (i : P.L.ι) (b : Bool) (d : P.Idx i) :
    Side W P.angle b (ig (P.N i) s (P.deg d)) (fun z w =>
      P.term i ((r.l a).sig (x z w a b).1) (x z w a b).2 d) := by
  cases d with
  | inr j =>
    rw [Setup.deg, ig_high (Nat.le_add_right ..)]
    exact h.bottom a b (fun y => P.term i ((r.l a).sig y.1) y.2 (.inr j))
  | inl j =>
    exact ⟨ig_nonneg h.nonneg ..,
      typed h.ax a b (fun y => P.term i ((r.l a).sig y.1) y.2 (.inl j)),
      (h.given a i (b, j)).map (fun _ p => P.L.δ ^ (j.val / P.q) * P.L.rep i p)⟩

/-- Carries are supplied by the input taps, so prefixes are equivalent
to pure coefficients. -/
theorem prefix_iff (a : A) (i : P.L.ι) (k : P.CO i) :
    W.Has (r.mask s i k) (fun z w => r.pfx a i k (x z w)) ↔
      W.Has (r.mask s i k) (fun z w => Segre.coeff (r.digits a i (x z w)) k) := by
  let ins := P.L.insertLast i (k.val / P.q)
  refine Iff.trans (b := W.Has (r.mask s i k)
    (fun z w => ins (Segre.coeff (r.digits a i (x z w)) k))) (has_iff_of_sub ?_)
    ⟨World.has_mask_of_injective P.angle.mid_le (fun _ => ins)
        (.of_forall fun _ => P.L.insertLast_inj ..), fun hy =>
      hy.mask_map P.angle.mid_le (fun _ => ins)⟩
  let X z w b := (r.l a).sig (x z w a b).1
  let Z z w b := (x z w a b).2
  let c (d e : P.Idx i) z w :=
    if 2 * wo (P.N i) k < wi (P.N i) (P.deg d) + wi (P.N i) (P.deg e) then
      P.L.clip i (k.val / P.q) (P.contrib i (X z w false) (X z w true)
        (Z z w false) (Z z w true) k d e)
    else 0
  suffices W.Has (r.mask s i k) (fun z w => ∑ d, ∑ e, c d e z w) by
    refine this.congr (.of_forall fun z => funext fun w => ?_)
    rw [Pi.sub_apply, Pi.sub_apply, eq_sub_iff_add_eq, add_comm]
    exact (P.carry i (X z w) (Z z w) k k.isLt).symm
  refine has_sum fun d => has_sum fun e => ?_
  unfold c
  split
  · rename_i hh
    exact (h.part a i false d).combine (h.part a i true e)
      (correction_le h.nonneg h.high hh)
      (fun _ u v => P.L.clip _ _ (twist P.stage (P.slot k) (P.slot (P.deg d))
        (P.slot (P.deg e)) * (u * v)))
  · exact World.has_zero

end Loaded

theorem of_bump (hx : W.Assigns (fun _ => r.large.env) x)
    (hb : r.Given W x (P.bump r.H)) :
    r.Loaded W x (2 * r.H) ∧ r.Prefixes W x (2 * r.H) := by
  have hl : r.Loaded W x (2 * r.H) := by
    refine ⟨hx, by linarith [r.nonneg], fun a i j => (hb a i j).cool fun _ => ?_⟩
    rw [temp_up, temp_up]
    exact le_cap _ r.nonneg ..
  refine ⟨hl, fun a i k => (hl.prefix_iff ..).mpr ?_⟩
  have side (b) (j : Fin (P.N i)) :
      Side W P.angle b (ig (P.N i) (2 * r.H) j + r.H)
        (fun z w => r.digits a i (x z w) (b, j)) :=
    ⟨add_nonneg (ig_nonneg hl.nonneg ..) r.nonneg,
      typed hx a b (fun y => y.2 i j), hb a i (b, j)⟩
  unfold Segre.coeff
  refine has_sum fun d => has_sum fun e => ?_
  split
  · rename_i he
    exact (side false d).combine (side true e)
      (by rw [← he, leading_eq]) (fun _ => (· * ·))
  · exact World.has_zero

end Run

end OAI.NumberTheory.Beal.Width
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Width_Core
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Calibration.State.X_splice _root_.OAI.NumberTheory.Beal.Calibration.State.Z_splice _root_.OAI.NumberTheory.Beal.Calibration.State.scale_ask _root_.OAI.NumberTheory.Beal.Calibration.State.splice_splice _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.Chart.len _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.Jets.freq_zero _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.exact_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.unitDet_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.logBand_hi _root_.OAI.NumberTheory.Beal.NeutralSubstitution.logBand_lo _root_.OAI.NumberTheory.Beal.Packet.markers_zero _root_.OAI.NumberTheory.Beal.Packet.scale_marker _root_.OAI.NumberTheory.Beal.Packet.scale_markers _root_.OAI.NumberTheory.Beal.Packet.scale_tap _root_.OAI.NumberTheory.Beal.Packet.scale_taps _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.cp_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.cp_one _root_.OAI.NumberTheory.Beal.ScaledModel.cp_zero _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.Sensor.bandAt_scale _root_.OAI.NumberTheory.Beal.Sensor.bandAt_zero _root_.OAI.NumberTheory.Beal.Sensor.prob_scale _root_.OAI.NumberTheory.Beal.Sensor.ratio_bandAt _root_.OAI.NumberTheory.Beal.Sensor.ratio_scale _root_.OAI.NumberTheory.Beal.Weighted.mem_overPrimes _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_ask _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Beal.Jets.Fontaine.v_abv
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Width
open ProbeCalculus Cone NumberField OAI.NumberTheory.Transcendence.Arith WindowPrice

variable {K : Type} [Field K] [NumberField K] {D : ℕ}
variable {P : Setup K D} {A : Type} [Fintype A] [DecidableEq A] {r : Run P A}
variable {v : FinPlace K} {L : ScaledModel v 0} {W : World L.series}

namespace Run

variable {x : W.Val (fun _ => r.large.Assign)}

/-- Reserve taps supply prefixes at the flat gradient. -/
theorem prefixes_zero (hx : W.Sees (r.reserve.read L) x) : r.Prefixes W x 0 := by
  intro a i k
  have hp := (r.large.sees_taps.mp hx).2
  have ho : W.HasTapMod P.angle.cut r.H (D ^ 2)
      (fun z w => r.large.out a (P.slot k) (x z w)) :=
    (World.hasTapMod_mulVec_iff (x := fun z w a => r.large.out a (P.slot k) (x z w))
      r.unit).mp (fun a => hp a (P.slot k)) a
  rw [mask, og_zero]
  apply ho.send (fun _ => (P.L.clip i (k.val / P.q)).toAddMonoidHom)
  intro _ _
  rw [map_nsmul, nsmul_eq_mul, P.L.prefix_char, zero_mul]
  rw [Nat.div_lt_iff_lt_mul P.pos, mul_assoc]
  exact k.isLt.trans_le (Nat.sub_le ..)

include P in
private theorem D_ne : (D : 𝓞 K) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.ne_zero_of_lt P.L.gt)

namespace Loaded
variable {s : ℝ} (h : r.Loaded W x s)
include h

/-- The cross terms are tapped by the input gradients. -/
private theorem out_sub {t : ℝ} (ht : t ≤ r.H) (a : A) (j : Fin P.q) :
    W.HasTapMod P.angle.cut t 0 (fun z w =>
      r.large.out a j (x z w) - (D : 𝓞 K) ^ 2 * r.old.out a j (r.ori (x z w))) := by
  have first := (h.bottom a false (fun y => (r.l a).sig y.1)).combine_exact
    (h.low a true P.L.signal) (h := t) (by linarith) (fun u v => (D : 𝓞 K) * P.stage.gate u v j)
  have second := (h.low a false P.L.signal).combine_exact
    (h.bottom a true (r.large.leaf a).sig) (h := t) (by linarith)
    (fun u v => P.stage.gate u v j)
  refine (first.add second).congr (.of_forall fun z => funext fun w => ?_)
  rw [eq_sub_iff_add_eq, add_comm, Pi.add_apply, Pi.add_apply, ← add_assoc]
  exact (P.gate_mix ((r.l a).sig _) ((r.l a).sig _) _ _ j).symm

private theorem row_iff {t : ℝ} (ht : t ≤ r.H) (u : A → 𝓞 K) (j : Fin P.q) :
    W.HasTapMod P.angle.cut t 0 (fun z w => r.large.row u j (x z w)) ↔
      W.HasTapMod P.angle.cut t 0 (fun z w => r.old.row u j (r.ori (x z w))) := by
  let d := (D : 𝓞 K) ^ 2
  let p := fun z w => r.large.row u j (x z w)
  let q := fun z w => d * r.old.row u j (r.ori (x z w))
  have hs : W.HasTapMod P.angle.cut t 0 (p - q) := by
    refine (World.hasTapMod_pointwise_sum (s := Finset.univ) fun a _ =>
      (h.out_sub ht a j).mul_left (u a)).congr (.of_forall fun z => funext fun w => ?_)
    simp only [Pi.sub_apply, p, q, d, Packet.row, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  refine Iff.trans (b := W.HasTapMod P.angle.cut t 0 q) ?_
    ⟨fun hq => hq.of_mul (pow_ne_zero _ (D_ne (P := P))), fun hy => hy.mul_left d⟩
  change W.HasTapMod _ _ _ p ↔ _
  exact ⟨fun hp => by simpa using hp.sub_q852 hs, fun hq => by simpa using hs.add hq⟩

variable [L.WindowLaws]

-- q852 port: OpenAI's ProbeCalculus.Definitions hides these bodies from importers (module system); this proof relies on that
seal OAI.NumberTheory.Beal.ProbeCalculus.Probe OAI.NumberTheory.Beal.ProbeCalculus.Probe.focus OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice OAI.NumberTheory.Beal.ProbeCalculus.Probe.len OAI.NumberTheory.Beal.ProbeCalculus.Probe.pi OAI.NumberTheory.Beal.ProbeCalculus.Probe.prod OAI.NumberTheory.Beal.ProbeCalculus.Probe.pull OAI.NumberTheory.Beal.ProbeCalculus.Probe.read OAI.NumberTheory.Beal.ProbeCalculus.Probe.res OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq OAI.NumberTheory.Beal.ProbeCalculus.Probe.tapSeq OAI.NumberTheory.Beal.ProbeCalculus.Probe.transfer OAI.NumberTheory.Beal.ProbeCalculus.Read OAI.NumberTheory.Beal.ProbeCalculus.Read.comap OAI.NumberTheory.Beal.ProbeCalculus.Read.cost OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup OAI.NumberTheory.Beal.ProbeCalculus.Read.Interp OAI.NumberTheory.Beal.ProbeCalculus.Read.raise OAI.NumberTheory.Beal.ProbeCalculus.Read.tapSeq OAI.NumberTheory.Beal.ProbeCalculus.Read.UB OAI.NumberTheory.Beal.ProbeCalculus.Samples OAI.NumberTheory.Beal.ProbeCalculus.World OAI.NumberTheory.Beal.ProbeCalculus.World.Assigns OAI.NumberTheory.Beal.ProbeCalculus.World.AtSeq OAI.NumberTheory.Beal.ProbeCalculus.World.Has OAI.NumberTheory.Beal.ProbeCalculus.World.Sees OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq OAI.NumberTheory.Beal.ProbeCalculus.World.Typed in
private theorem realizesProfile_iff (a : A) (b : Bool) (j : Fin P.q) (σ : K ≃ₐ[ℚ] K)
    (I : Band) :
    L.RealizesProfile W (.full (P.angle.side b)) (I.up 0 r.top)
        (fun z w => σ • r.large.sig a b j (x z w)) ↔
      L.RealizesProfile W (.full (P.angle.side b)) (I.up 0 r.top)
        (fun z w => σ • r.old.sig a b j (r.ori (x z w))) := by
  let new := fun z w => σ • r.large.sig a b j (x z w)
  let old := fun z w => σ • r.old.sig a b j (r.ori (x z w))
  let y := (D : 𝓞 K) • old
  let c := Cut.full (P.angle.side b)
  let f := I.up 0 r.top
  have e : new - y = (fun z w => σ • P.L.signal (x z w a b).2 j) := by
    funext z w
    let o := r.old.sig a b j (r.ori (x z w))
    change σ • ((D : 𝓞 K) * o + _) - (D : 𝓞 K) * σ • o = _
    rw [← nsmul_eq_mul, ← nsmul_eq_mul, smul_add, smul_comm σ D, add_sub_cancel_left]
  have hs : L.RealizesProfile W c f (new - y) := by
    rw [e]
    have hl := h.low a b (fun g => σ • P.L.signal g j)
    refine ScaledModel.RealizesProfile.up_of_exact_q852 (World.hasTapMod_of_at hl.typed hl.floor hl.high
      (fun _ _ => ?_)) I
    rw [temp_up]
    exact (r.top_le.trans (by linarith [r.nonneg])).trans
      (le_widen _ (show 0 ≤ 2 * r.H by linarith [r.nonneg]))
  change L.RealizesProfile _ c f new ↔ L.RealizesProfile _ c f old
  refine Iff.trans (b := L.RealizesProfile W c f y)
    ⟨fun hn => by simpa using hn.sub_q852 hs, fun hy => by simpa using hs.add hy⟩ ?_
  have nn (u) : 0 ≤ f u := by
    by_cases hu : u ∈ I
    · rw [show f u = _ from I.up_of_mem 0 r.top hu]
      exact le_max_left ..
    · exact (I.up_of_notMem 0 r.top hu).ge
  have hr : Profile.Radial 0 f := (I.window_up ..).toRadial
  unfold y
  rw [ScaledModel.RealizesProfile.smul_iff hr (D_ne (P := P))]
  simp [nn]

/-- Core at increased width is equivalent to the old request,
in presence of the gradient digit taps. -/
theorem core_iff :
    W.Sees (r.core.read L) x ↔ W.Sees (r.base.read L) (fun z w => r.ori (x z w)) := by
  have hx : W.Assigns (fun _ => r.old.env) (fun z w => r.ori (x z w)) :=
    h.ax.map (.of_forall fun _ _ _ _ e a b hr => congrArg Prod.fst (e a b hr))
  rw [base, core, Test.read_add, Test.read_add, World.sees_sup, World.sees_sup]
  refine and_congr ?_ ?_
  · rw [Packet.sees_markers, Packet.sees_markers, and_iff_right h.ax, and_iff_right hx]
    exact forall_congr' fun a => forall_congr' fun _ => forall_congr' fun _ =>
      forall_congr' fun b => forall_congr' fun j => h.realizesProfile_iff a b j _ _
  · rw [Packet.sees_taps, Packet.sees_taps, and_iff_right h.ax, and_iff_right hx]
    exact forall_congr' fun a => forall_congr' fun j => h.row_iff (r.depth_le a) _ j

end Loaded

end Run

end OAI.NumberTheory.Beal.Width
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Width_Pure
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.LocalModel.μShape_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.strip _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.off_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.page_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.start_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.tap_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.top_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.weight_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.win_scale _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pure_strip _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.strip_run _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Width
open ProbeCalculus Cone Filter

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}

theorem up_mid {a b c : ℝ} (h : a + b = 2 * c) :
    up c = (1 - (1:ℝ)/2) • up a + ((1:ℝ)/2) • up b := by
  rw [← up_mul, ← up_mul, ← up_add]
  congr 1
  linarith

namespace Pure

variable (L) (g : Angle) (n : ℕ) (F : Type) [Field F] [Finite F]

variable {L g n F} {x : W.Val (fun _ => Bool × Fin n → F)}
  {h : Fin n → ℝ} {k : Fin (2*n-1) → ℝ}

theorem sees_digits (hx : W.Assigns (fun _ => Segre.env g n F) x) :
    W.Sees (digits L g n F h) x ↔ ∀ i : Bool × Fin n,
      W.At (up (h i.2)) (fun j w => x j w i) := by
  simp only [digits, World.sees_finset_sup_q852, World.sees_tap, Finset.mem_univ, forall_true_left,
    hx, true_and]

theorem sees_pair (hx : W.Assigns (fun _ => Segre.env g n F) x) :
    W.Sees (pair L g n F h k) x ↔
      (∀ i : Bool × Fin n, W.At (up (h i.2)) (fun j w => x j w i)) ∧
      ∀ r, W.Has (Probe.mask (I := g.all) g.mid 0 (up (k r))) (fun j w => Segre.coeff (x j w) r) := by
  simp only [pair, World.sees_sup, sees_digits hx, World.sees_finset_sup_q852, Finset.mem_univ,
    forall_true_left, World.sees_read (Segre.typed_output _), hx, true_and]

theorem interp_digits {p q : Fin n → ℝ} (e : ∀ i, p i + q i = 2 * h i) :
    Read.Interp (1/2) (digits L g n F p) (digits L g n F q) (digits L g n F h) :=
  Read.interp_finset_sup fun i _ => Read.interp_tap _ (up_mid (e i.2))

variable (L g n F)

theorem cost_digits (hh : ∀ i, 0 ≤ h i) :
    (digits L g n F h).cost =
      Asymptotic.const u (∑ i : Bool × Fin n, h i.2 * g.ω * Real.log (Nat.card F)) := by
  let A (i : Bool × Fin n) (_ : ι) := Env.atom (g.side i.1) F
  let d (i) : Read L (A i) := Read.tap (up (h i.2)) (fun _ => id)
  have he : digits L g n F h = Read.pi d := by
    refine Read.ext fun W x hx => ?_
    have hx' := World.assigns_pi.mp hx
    simp only [sees_digits hx, World.sees_pi, d, World.sees_tap, A, hx', true_and, id_eq]
  rw [he, Read.pi_cost, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold d A
  rw [Read.cost_tap_id_atom_up_q852 (hh i.2), Angle.mass_side, mul_comm g.ω]

/-- A pair of constant heights supplies raised taps. -/
private theorem raise_le (c H : ℝ) (hc : 0 ≤ c) :
    (Segre.taps L g n F H).raise c ≤ pair L g n F (fun _ => c) (fun _ => c + H) := by
  refine Read.le_iff.mpr fun W x hx => ?_
  obtain ⟨hi, ho⟩ := (sees_pair hx.assigns).mp hx
  have hs : (W.shift (-up c)).Assigns (fun _ => Segre.env g n F) x := by
    rw [World.assigns_shift_iff hx.assigns, neg_neg, World.at_pi]
    exact hi
  rw [World.sees_raise hc, Segre.taps, Segre.sees_outputs]
  refine ⟨hs, fun r => ?_⟩
  have hr := (World.has_shift (a := -up c)).mpr (ho r)
  rw [Probe.shift_mask _ _ _ g.mid_le, up_add, add_comm (up c), add_neg_cancel_right] at hr
  exact hr.change_focus g.mid_le (hs.zero.map fun _ y => Segre.coeff y r)

/-- Reversing both inputs. -/
private theorem cost_rev_le (h : Fin n → ℝ) (k : Fin (2*n-1) → ℝ) :
    (pair L g n F (fun i => h i.rev) (fun r => k r.rev)).cost ≤
      (pair L g n F h k).cost := by
  let f : (Bool × Fin n → F) → (Bool × Fin n → F) := fun x i => x (i.1, i.2.rev)
  have inv : Function.Involutive f := fun x => funext fun i => by simp [f]
  let A (_ : ι) := Segre.env g n F
  have he (j) : (A j).Local (A j) f := fun _ _ _ h i => h (i.1, i.2.rev)
  have hi (j) : (A j).IsIso (A j) inv.toPerm := fun _ x y =>
    ⟨fun h => he j h, fun h => by simpa only [inv x, inv y] using (he j (x := f x) (x' := f y) h)⟩
  refine le_trans (Read.cost_mono ?_)
    (Read.cost_comap (Eventually.of_forall hi) (pair L g n F h k)).le
  refine Read.le_iff.mpr fun W x hx => (sees_pair hx.assigns).mpr ?_
  have hx' := ((World.sees_comap (Eventually.of_forall he)).mp hx).2
  obtain ⟨hi, ho⟩ := (sees_pair hx'.assigns).mp hx'
  exact ⟨fun i => by simpa [f] using hi (i.1, i.2.rev),
    fun r => by simpa only [f, coeff_rev, Fin.rev_rev] using ho r.rev⟩

theorem val_le (sat : Segre.Saturated L) {H : ℝ} (hH : 0 ≤ H) :
    Asymptotic.const u (val g n H (Real.log (Nat.card F))) ≤ (plus L g n F H).cost := by
  let p (i : Fin n) := ig n H i
  let t (r : Fin (2*n-1)) := og n H H r
  let hi := plus L g n F H
  let rev := pair L g n F (fun i => p i.rev) (fun r => t r.rev)
  let c := center n H
  let mid := pair L g n F (fun _ => c) (fun _ => c + H)
  have hc : 0 ≤ c := center_nonneg hH n
  have interp : Read.Interp (1/2) hi rev mid :=
    (interp_digits (ig_rev H)).sup <| Read.interp_finset_sup fun r _ =>
      Read.interp_read_mask (Segre.typed_output _) g.mid_le (up_mid (og_rev H H r))
  have hcost : mid.cost ≤ hi.cost := by
    calc
      _ ≤ _ := interp.cost ⟨by norm_num, by norm_num⟩
      _ ≤ (1 - (1:ℝ)/2) • hi.cost + ((1:ℝ)/2) • hi.cost := add_le_add le_rfl <|
        smul_le_smul_of_nonneg_left (cost_rev_le L g n F p t) (by norm_num)
      _ = hi.cost := by rw [← add_smul, sub_add_cancel, one_smul]
  refine le_trans ?_ ((Read.cost_mono (raise_le L g n F c H hc)).trans hcost)
  rw [Read.cost_raise _ hc, val, map_add]
  refine add_le_add (sat g n F H hH) (le_of_eq ?_)
  rw [Read.cost_tap_id_pi]
  simp only [Read.cost_tap_id_atom_up_q852 hc, Angle.mass_side, ← map_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_mul, Nat.cast_ofNat, c]
  congr 1
  ring

end Pure

end OAI.NumberTheory.Beal.Width
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Width_Reduction
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Calibration.State.X_splice _root_.OAI.NumberTheory.Beal.Calibration.State.Z_splice _root_.OAI.NumberTheory.Beal.Calibration.State.scale_ask _root_.OAI.NumberTheory.Beal.Calibration.State.splice_splice _root_.OAI.NumberTheory.Beal.Calibration.Tree.Frame.slots_erase _root_.OAI.NumberTheory.Beal.Packet.markers_zero _root_.OAI.NumberTheory.Beal.Packet.scale_marker _root_.OAI.NumberTheory.Beal.Packet.scale_markers _root_.OAI.NumberTheory.Beal.Packet.scale_tap _root_.OAI.NumberTheory.Beal.Packet.scale_taps _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.cost_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.mk_rep _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_mk _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.cost_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.sees_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.sees_sup _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.strip _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.off_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.page_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.start_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.tap_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.top_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.weight_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.win_scale _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pure_strip _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.strip_run _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Width

open Real Filter NumberField Module

variable {g : Rate}

private theorem loss_bound {a : Angle} (ha : a.η = g.r (-1000000000)) {H : ℝ}
    (hH : 0 ≤ H) (hh : H ≤ g.r 500000) {u : ℝ} (lo : g.r 10000000 ≤ u)
    (hi : u ≤ g.r 200000000) :
    H * loss a u ≤ u * ρ g := by
  have u0 := (g.r_pos _).trans_le lo
  have e : a.η ≤ g.r (-5000000) := by
    rw [ha]
    exact g.r_strictMono.monotone (by decide)
  have eu : a.η * u ≤ g.r (-5000000) :=
    (mul_le_mul_of_nonneg_left hi a.pos.le).trans (by
      rw [ha, ← g.r_add]
      exact g.r_strictMono.monotone (by decide))
  have s : √u ≤ g.r (-5000000) * u := by
    rw [g.r_neg, le_inv_mul_iff₀ (g.r_pos _)]
    have h : g.r 5000000 ≤ √u := by
      rw [le_sqrt (by positivity) u0.le, g.r_pow]
      exact lo
    exact (mul_le_mul_of_nonneg_right h (sqrt_nonneg _)).trans_eq (mul_self_sqrt u0.le)
  have b : loss a u ≤ 28 * g.r (-5000000) * u := by
    calc
      _ ≤ (22 * g.r (-5000000) + 4 * g.r (-5000000)) * u + 2 * (g.r (-5000000) * u) := by
        unfold loss
        gcongr
      _ = _ := by ring
  have c : 28 ≤ g.r 1 := le_trans (by norm_num) g.big.le
  refine (mul_le_mul_of_nonneg_left b hH).trans ?_
  rw [← mul_assoc, mul_comm u]
  apply mul_le_mul_of_nonneg_right _ u0.le
  calc
    _ ≤ g.r 500000 * (g.r 1 * g.r (-5000000)) := by gcongr
    _ ≤ ρ g := by
      rw [← g.r_add, ← g.r_add]
      exact g.r_strictMono.monotone (by decide)

private theorem gain_bound {a : Angle} (ha : a.η = g.r (-1000000000)) {H : ℝ}
    (hH : 0 ≤ H) (hh : H ≤ g.r 500000) {n : ℕ} (lo : g.r 10000000 ≤ 2 * n)
    (hi : 2 * n ≤ g.r 200000000) (F : Type) [Finite F] [Nonempty F] :
    a.ω * log (Nat.card F) * (2 * n * (H - ρ g)) ≤ gain a n H (log (Nat.card F)) := by
  have h := mul_nonneg a.omega_pos.le
    (log_nonneg (show (1 : ℝ) ≤ Nat.card F by exact_mod_cast Nat.card_pos))
  rw [gain_eq, mul_sub (2 * _)]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (loss_bound ha hH hh lo hi) _) h

variable {K : Type} [Field K] [NumberField K] {D : ℕ} {c : Cost K}

local notation "eK" => finrank ℚ K

private theorem start_eq (P : Setup K D) :
    2 * eK * (P.leaf 0).width = log (Nat.card (Res P.aux)) := by
  have he : 0 < eK := Module.finrank_pos
  rw [P.leaf_zero, P.S.width P.pos, start, mul_div_cancel₀ _ (by positivity),
    Nat.card_eq_fintype_card]

section
variable (P : Setup K D) {ε : ℝ} (hs : P.Static g ε)
include hs

private theorem q_lo : g.r 10000000 ≤ P.q :=
  (g.cast_n 10000000).symm.le.trans (Nat.cast_le.mpr hs.q_lo)

private theorem q_hi : (P.q : ℝ) ≤ g.r 100000000 :=
  (Nat.cast_le.mpr hs.q_hi).trans_eq (g.cast_n 100000000)

private theorem N_lo (i) : g.r 10000000 ≤ 2 * P.N i := by
  refine (q_lo P hs).trans ?_
  exact_mod_cast (show P.q ≤ 2 * P.N i from
    (Nat.le_mul_of_pos_left _ (P.L.pos i)).trans (Nat.le_mul_of_pos_left _ two_pos))

private theorem N_hi (i) : 2 * P.N i ≤ g.r 200000000 := by
  rw [Setup.N, Low.len, Nat.cast_mul]
  have h2 : 2 ≤ g.r 1 := le_trans (by norm_num) g.big.le
  have hm : (P.L.m i : ℝ) ≤ g.r 1 := (Nat.cast_le.mpr (hs.m_le i)).trans_eq (g.cast_n 1)
  have hq := q_hi P hs
  calc
    _ ≤ g.r 1 * (g.r 1 * g.r 100000000) := by gcongr
    _ ≤ _ := by
      rw [← g.r_add, ← g.r_add]
      exact g.r_strictMono.monotone (by decide)

omit hs in
private theorem absorb (t w : ℝ) (hw : 2 * eK * w ≤ g.r 600000) :
    t * 2 * eK * w - g.r (-10000) ≤ 2 * eK * w * (t - ρ g) := by
  rw [mul_sub, show t * 2 * (eK : ℝ) * w = 2 * eK * w * t by ring]
  refine sub_le_sub_left ?_ _
  exact (mul_le_mul_of_nonneg_right hw (g.r_pos _).le).trans (by
    rw [← g.r_add]
    exact g.r_strictMono.monotone (by decide))

private theorem step_absorb : 2 * eK * log D ≤ g.r 2 := by
  have h2 : 2 ≤ g.r 1 := le_trans (by norm_num) g.big.le
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hs.step_log two_pos.le).trans <|
    (mul_le_mul_of_nonneg_right h2 (g.r_pos _).le).trans_eq (g.r_add 1 1).symm

private theorem launch_absorb (n) (hn : n ≤ g.n 510000) :
    2 * eK * (P.leaf n).width ≤ g.r 600000 := by
  have h2 : 2 ≤ g.r 1 := le_trans (by norm_num) g.big.le
  have hn' : (n : ℝ) ≤ g.r 510000 := (Nat.cast_le.mpr hn).trans_eq (g.cast_n _)
  rw [P.width, ← P.S.width P.pos, ← P.leaf_zero, mul_add, start_eq, mul_left_comm _ (n : ℝ)]
  calc
    _ ≤ g.r 1 + n * g.r 2 := add_le_add hs.launch_log
      (mul_le_mul_of_nonneg_left (step_absorb P hs) (Nat.cast_nonneg _))
    _ ≤ g.r 510002 + g.r 510000 * g.r 2 :=
      add_le_add (g.r_strictMono.monotone (by decide))
        (mul_le_mul_of_nonneg_right hn' (g.r_pos _).le)
    _ ≤ _ := by
      rw [← g.r_add]
      change g.r 510002 + g.r 510002 ≤ _
      rw [← two_mul]
      refine (mul_le_mul_of_nonneg_right h2 (g.r_pos _).le).trans ?_
      rw [← g.r_add]
      exact g.r_strictMono.monotone (by decide)

variable (ha : P.angle.η = g.r (-1000000000))
include ha

private theorem total {H : ℝ} (hH : 0 ≤ H) (hh : H ≤ g.r 500000) :
    P.angle.ω * P.q * (2 * eK * log D * (H - ρ g)) ≤ P.totalGain H := by
  rw [mul_assoc (2 : ℝ) (eK : ℝ), ← P.L.log_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  refine le_trans ?_ (gain_bound ha hH hh (N_lo P hs i) (N_hi P hs i) (P.L.k i))
  rw [Setup.N, Low.len, Nat.cast_mul]
  exact le_of_eq (by ring)

end

section
variable (hp : Pricing c) (P : Setup K D)
include hp

/-- At full exact-tap depth the reserve is free, so we get
a gain step for solo taps themselves. -/
private theorem solo_gain (n) {t} (ht : 0 ≤ t) :
    c (solo P n t) + P.totalGain t ≤ c (solo P (n + 1) t) := by
  let r : Run P Unit :=
    ⟨t, ht, fun _ => P.leaf n, 1, isUnit_one, fun _ => t, fun _ => le_rfl,
      fun _ => 0, t, le_rfl⟩
  have hD : D ≠ 0 := (one_pos.trans P.L.gt).ne'
  have h₂ : c (r.core + r.reserve) ≤ c r.core := by
    simpa [r, Run.core, Run.reserve] using hp.reserve r.large
      (r.large.markers r.s r.top) r.B r.h r.H r.depth_le (D ^ 2) (pow_ne_zero _ hD)
  have h := (hp.step r).trans h₂
  rw [Fintype.card_unit, Nat.cast_one, one_mul] at h
  have m {q : ℕ} (p : Packet K q Unit) : p.markers r.s r.top = 0 :=
    Finset.sum_eq_zero (fun _ _ => by simp [r])
  rw [Run.base, Run.core, m, zero_add, m, zero_add] at h
  exact h

variable {ε : ℝ} (hs : P.Static g ε) (ha : P.angle.η = g.r (-1000000000))
include hs ha

private theorem solo_bound (t) (ht : 0 ≤ t) (hh : t ≤ g.r 500000) (n) :
    P.angle.ω * P.q * (2 * eK * (P.leaf n).width * (t - ρ g)) ≤ c (solo P n t) := by
  induction n with
  | zero =>
    have hlog : 0 ≤ log (Nat.card (Res P.aux)) :=
      log_nonneg (by exact_mod_cast Nat.card_pos)
    refine le_trans ?_ ((gain_le_seg _ _ ht hlog).trans (hp.launch P t ht))
    have hd : (2 : ℝ) * P.S.d = P.q := by exact_mod_cast P.S.len.symm
    refine le_trans ?_ (gain_bound ha ht hh (by rw [hd]; exact q_lo P hs)
      (by rw [hd]; exact (q_hi P hs).trans (g.r_strictMono.monotone (by decide))) _)
    rw [hd, start_eq]
    exact le_of_eq (by ring)
  | succ n ih =>
    refine le_trans ?_ ((add_le_add ih (total P hs ha ht hh)).trans (solo_gain hp P n ht))
    rw [P.leaf_succ, P.width_expand, ← mul_add, ← add_mul, ← mul_add]

private theorem good : P.family.Good c g D ε := by
  have hω := mul_nonneg P.angle.omega_pos.le (Nat.cast_nonneg P.q)
  exact {
    q_lo := hs.q_lo
    q_hi := hs.q_hi
    eta_eq := ha
    dvd_pow := P.L.dvd_delta_pow
    width_zero := hs.width_zero
    width_eq := fun n => (P.width n).trans (by
      rw [Setup.family]; dsimp; rw [P.leaf_zero, P.S.width P.pos])
    shaped := hs.shaped
    tame := hs.tame
    launch := fun n hn t ht hh =>
      (mul_le_mul_of_nonneg_left (absorb t _ (launch_absorb P hs n hn)) hω).trans
        (solo_bound hp P hs ha t ht (hh.trans (g.r_strictMono.monotone (by decide))) n)
    step := by
      intro A _ _ n B hB s top htop h hh _ _ H
      let r : Run P A := ⟨H, (g.r_pos _).le, fun a => P.leaf (n a), B, hB, h, hh, s, top, htop⟩
      refine (add_le_add le_rfl ?_).trans (hp.step r)
      rw [mul_comm _ (Fintype.card A : ℝ), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      exact (mul_le_mul_of_nonneg_left (absorb H _ ((step_absorb P hs).trans
            (g.r_strictMono.monotone (by decide)))) hω).trans (total P hs ha r.nonneg le_rfl)
  }

end

theorem Pricing.eventual (hp : Pricing c) (D : ℕ) (hD : 1 < D) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ g in atTop, ∃ F : Family K, F.Good c g D ε := by
  filter_upwards [exists_setup (K := K) hD hε, Rate.small (by norm_num : (0:ℝ) < 1/10)]
    with g h hs
  obtain ⟨a, ha⟩ := Angle.exists_angle (g.r_pos (-1000000000))
    ((g.r_strictMono.monotone (by decide)).trans hs)
  obtain ⟨P, rfl, hP⟩ := h a
  exact ⟨_, good hp P hP ha⟩

end OAI.NumberTheory.Beal.Width
end
end

section
-- module Solutions.OAIQ852BL.Beal_Width_Step
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Calibration.State.X_splice _root_.OAI.NumberTheory.Beal.Calibration.State.Z_splice _root_.OAI.NumberTheory.Beal.Calibration.State.scale_ask _root_.OAI.NumberTheory.Beal.Calibration.State.splice_splice _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.freq_zero _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.exact_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.unitDet_std _root_.OAI.NumberTheory.Beal.Packet.markers_zero _root_.OAI.NumberTheory.Beal.Packet.scale_marker _root_.OAI.NumberTheory.Beal.Packet.scale_markers _root_.OAI.NumberTheory.Beal.Packet.scale_tap _root_.OAI.NumberTheory.Beal.Packet.scale_taps _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.cp_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.cp_one _root_.OAI.NumberTheory.Beal.ScaledModel.cp_zero _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.Weighted.mem_overPrimes _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.strip _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pure_strip _root_.OAI.NumberTheory.Beal.WindowPrice.Test.strip_run _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Width
open ProbeCalculus Cone NumberField OAI.NumberTheory.Transcendence.Arith WindowPrice Filter

namespace Run

variable {K : Type} [Field K] [NumberField K] {D : ℕ}
variable {P : Setup K D} {A : Type} [Fintype A] [DecidableEq A] (r : Run P A)

variable {v : FinPlace K} (L : ScaledModel v 0) {W : World L.series}
variable {x : W.Val (fun _ => r.large.Assign)}

theorem pfx_typed (a i k) : ∀ᶠ _ : L.ι in L.U, r.large.env.Typed P.angle.all (r.pfx a i k) :=
  .of_forall fun _ => r.large.typed _

theorem interp_path :
    Read.Interp (1/2) (r.path L 0) (r.path L (2 * r.H)) (r.path L r.H) := by
  refine (Read.interp_refl _ _).sup (.sup ?_ ?_)
  · exact Read.interp_finset_sup fun _ _ => Read.interp_finset_sup fun _ _ =>
      Read.interp_finset_sup fun _ _ => Read.interp_tap _
        (up_mid (by unfold Setup.inp widen ig; ring))
  · exact Read.interp_finset_sup fun _ _ => Read.interp_finset_sup fun _ _ =>
      Read.interp_finset_sup fun _ _ => Read.interp_read_mask (r.pfx_typed L ..)
        P.angle.mid_le (up_mid (by unfold og; ring))

theorem sees_path {s : ℝ} (hx : W.Assigns (fun _ => r.large.env) x) :
    W.Sees (r.path L s) x ↔ W.Sees (r.core.read L) x ∧
      r.Given W x (P.inp s) ∧ r.Prefixes W x s := by
  simp only [path, World.sees_sup, World.sees_finset_sup_q852, Finset.mem_univ, forall_true_left,
    World.sees_tap, World.sees_read (r.pfx_typed L ..), hx, true_and]
  rfl

/-! ### Separating the letters -/

theorem iso : r.large.env.IsIso r.sepEnv r.separate := by
  intro I x y
  refine ⟨fun h => ⟨fun a b hr => congrArg Prod.fst (h a b hr),
    fun a i j hr => congrArg (fun z => z.2 i j.2) (h a j.1 hr)⟩, ?_⟩
  exact fun h a b hr => Prod.ext (h.1 a b hr)
    (funext fun i => funext fun j => h.2 a i (b, j) hr)

theorem assigns_digits (hx : W.Assigns (fun _ => r.large.env) x) (a i) :
    W.Assigns (fun _ => Segre.env P.angle (P.N i) (P.L.k i))
      (fun z w => r.digits a i (x z w)) :=
  hx.map (.of_forall fun _ _ _ _ h => (r.iso.local h).2 a i)

theorem cost_independent (T) :
    (r.independent L T).cost =
      (r.base.read L).cost + ∑ _a : A, ∑ i, (T i).cost := by
  rw [independent, Read.cost_comap (.of_forall fun _ => r.iso),
    Read.prod_cost, Read.pi_cost]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun _ _ => Read.pi_cost T)

theorem sees_independent (hx : W.Assigns (fun _ => r.large.env) x) (T) :
    W.Sees (r.independent L T) x ↔
      W.Sees (r.base.read L) (fun z w => r.ori (x z w)) ∧
      ∀ a i, W.Sees (T i) (fun z w => r.digits a i (x z w)) := by
  rw [independent, World.sees_comap (.of_forall fun _ => r.iso.local),
    and_iff_right hx, World.sees_prod, World.sees_pi]
  simp only [World.sees_pi]
  rfl

/-! ### Left, middle, right -/

theorem left : r.path L 0 ≤ (r.core + r.reserve).read L := by
  rw [Test.read_add]
  refine Read.le_iff.mpr fun W x hx => ?_
  have h := World.sees_sup.mp hx
  refine (r.sees_path L hx.assigns).mpr ⟨h.1, fun a i j => ?_, prefixes_zero h.2⟩
  rw [Setup.inp, ig_zero, widen_zero, up_zero]
  exact hx.assigns.zero.map (fun _ x => r.digits a i x j)

variable [L.WindowLaws]

theorem middle :
    r.independent L (fun _ => Pure.plus L.series _ _ _ r.H) ≤ r.path L r.H := by
  refine Read.le_iff.mpr fun W x hx => ?_
  have hxa := hx.assigns
  obtain ⟨hc, hd, hp⟩ := (r.sees_path L hxa).mp hx
  have h : r.Loaded W x r.H := ⟨hxa, le_rfl, hd⟩
  refine (r.sees_independent L hxa _).mpr ⟨h.core_iff.mp hc,
    fun a i => (Pure.sees_pair (r.assigns_digits L hxa a i)).mpr
      ⟨fun j => ?_, fun k => (h.prefix_iff a i k).mp (hp a i k)⟩⟩
  exact (hd a i j).cool fun _ => by
    rw [temp_up, temp_up]
    exact le_widen _ (ig_nonneg r.nonneg ..)

theorem right :
    r.path L (2 * r.H) ≤
      r.independent L (fun i => Pure.digits L.series _ _ _ (P.bump r.H i)) := by
  refine Read.le_iff.mpr fun W x hx => ?_
  have hxa := hx.assigns
  obtain ⟨hb, ht⟩ := (r.sees_independent L hxa _).mp hx
  obtain ⟨h, hp⟩ := of_bump hxa
    (fun a i => (Pure.sees_digits (r.assigns_digits L hxa a i)).mp (ht a i))
  exact (r.sees_path L hxa).mpr ⟨h.core_iff.mpr hb, h.given, hp⟩

omit [L.WindowLaws] in
private theorem twice {x y z : Asymptotic L.U}
    (h : y ≤ (1 - (1:ℝ)/2) • x + ((1:ℝ)/2) • z) :
    y + y - z ≤ x := by
  rw [sub_le_iff_le_add]
  refine (add_le_add h h).trans_eq ?_
  rw [add_add_add_comm, ← add_smul, ← add_smul]
  norm_num

/-- Price bound for the width step in one laboratory. -/
theorem step (sat : Segre.Saturated L.series) :
    (r.base.read L).cost + Asymptotic.const L.U (Fintype.card A * P.totalGain r.H) ≤
      ((r.core + r.reserve).read L).cost := by
  have h := twice L (((r.interp_path L).mono (r.left L) (r.right L) (r.middle L)).cost
    ⟨by norm_num, by norm_num⟩)
  rw [cost_independent, cost_independent, add_add_add_comm, add_sub_add_comm,
    add_sub_cancel_right] at h
  refine le_trans (add_le_add le_rfl ?_) h
  rw [show Fintype.card A * P.totalGain r.H = ∑ _a : A, ∑ i,
    gain P.angle (P.N i) r.H (Real.log (Nat.card (P.L.k i))) by simp [Setup.totalGain]]
  simp only [map_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun i _ => ?_
  rw [gain, two_mul, map_sub, map_add]
  have hp := Pure.val_le L.series P.angle (P.N i) (P.L.k i) sat r.nonneg
  exact sub_le_sub (add_le_add hp hp) (Pure.cost_digits _ _ _ _
    (h := P.bump r.H i) (fun j => cap_nonneg _ r.nonneg _ j)).le

end Run

end OAI.NumberTheory.Beal.Width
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

theorem refl (u : Ultrafilter ι) (x : ℝ) : Asymptotic.const u x = Asymptotic.const u x := rfl

theorem add (h : Asymptotic.const u x = a) (k : Asymptotic.const u y = b) :
    Asymptotic.const u (x + y) = a + b := by rw [map_add, h, k]

end

end OAI.NumberTheory.Beal.WindowPrice.Unbill
end

section
-- module Solutions.OAIQ852BL.Beal_Width_Result
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Calibration.State.X_splice _root_.OAI.NumberTheory.Beal.Calibration.State.Z_splice _root_.OAI.NumberTheory.Beal.Calibration.State.scale_ask _root_.OAI.NumberTheory.Beal.Calibration.State.splice_splice _root_.OAI.NumberTheory.Beal.Packet.markers_zero _root_.OAI.NumberTheory.Beal.Packet.scale_marker _root_.OAI.NumberTheory.Beal.Packet.scale_markers _root_.OAI.NumberTheory.Beal.Packet.scale_tap _root_.OAI.NumberTheory.Beal.Packet.scale_taps
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Width
open ProbeCalculus Cone NumberField OAI.NumberTheory.Transcendence.Arith WindowPrice

variable {K : Type} [Field K] [NumberField K]

namespace Setup

variable {D : ℕ} (P : Setup K D)
variable {v : FinPlace K} (L : ScaledModel v 0)

theorem reshape_iso :
    P.solo.env.IsIso (Segre.env P.angle P.S.d (Res P.aux)) P.reshape :=
  fun _ _ _ => ⟨fun h i hi => congrFun (h () i.1 hi) i.2, fun h _ b hb =>
    funext fun j => h (b,j) hb⟩

/-- At launch the gate outputs mod the auxiliary place are the pure
convolution coefficients on the reshaped words. -/
theorem launch_row (k : Fin P.q) (x : P.solo.Assign) :
    Res.red P.aux (P.solo.row ((1 : Matrix Unit Unit (𝓞 K)) ()) k x) =
      Segre.coeff (P.reshape x) k := by
  simp [Packet.row]
  exact P.launch_red (P.reshape x) k

theorem launch (sat : Segre.Saturated L.series) (t : ℝ) (ht : 0 ≤ t) :
    Asymptotic.const L.U (seg P.angle P.S.d t (Real.log (Nat.card (Res P.aux)))) ≤
      ((P.solo.taps 1 (fun _ => t)).read L).cost := by
  refine (sat P.angle P.S.d (Res P.aux) t ht).trans ?_
  rw [← Read.cost_comap (.of_forall fun _ => P.reshape_iso)]
  refine Read.cost_mono (Read.le_iff.mpr fun W x hx => ?_)
  obtain ⟨hx, hp⟩ := P.solo.sees_taps.mp hx
  rw [World.sees_comap (.of_forall fun _ => P.reshape_iso.local),
    Segre.taps, Segre.sees_outputs]
  refine ⟨hx, hx.map (.of_forall fun _ => P.reshape_iso.local), fun k => ?_⟩
  let j : Fin P.q := ⟨k, k.isLt.trans_le ((Nat.sub_le ..).trans P.S.len.ge)⟩
  exact ((hp () j).send_exact (fun _ => (Res.red P.aux).toAddMonoidHom)).congr
    (.of_forall fun _ => funext fun _ => P.launch_row j _)

end Setup

variable {q : ℕ} {A : Type} [Fintype A]

/-! ### Reserve and pricing -/

theorem reserve [Profiles] (C : WindowPrice.System K)
    (P : Packet K q A) (base : Test K P.env)
    (B : Matrix A A (𝓞 K)) (h : A → ℝ) (H : ℝ) (hh : ∀ a, h a ≤ H)
    (m : ℕ) (hm : m ≠ 0) :
    C.C.cost (base + P.taps B h + P.taps B (fun _ => H) m) ≤ C.C.cost (base + P.taps B h) +
      P.angle.ω * q * ∑ a, ((H - h a) * (Module.finrank ℚ K * Real.log m)) := by
  refine C.C_transfer_q852.cost_le_of_ub fun L => ?_
  let c (a : A) := P.angle.cut.J.mass * (H - h a) * (Module.finrank ℚ K * Real.log m)
  have e : P.angle.ω * q * ∑ a, ((H - h a) * (Module.finrank ℚ K * Real.log m))
      = ∑ a, ∑ _i : Fin q, c a := by
    rw [Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      c, Angle.cut_J, Angle.mass_mid]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [Test.read_add, Test.read_add, e]
  have grow : ((P.taps B (fun _ => H) m).read L).UB ((P.taps B h m).read L)
      (Asymptotic.const L.U (∑ a, ∑ _i : Fin q, c a)) := by
    simp only [Packet.taps, Packet.tap, Test.read_sum, Test.read_tap, map_sum]
    exact Read.ub_finset_sup fun a _ => Read.ub_finset_sup fun i _ =>
      Read.tapMod_grow (c := P.angle.cut) (P.typed_row (B a) i) (hh a) hm
  refine (grow.sup_left_q852 _).mono le_rfl (sup_le le_rfl (le_sup_of_le_right ?_))
  refine Read.le_iff.mpr fun W x hx => ?_
  obtain ⟨hx, hp⟩ := P.sees_taps.mp hx
  exact P.sees_taps.mpr ⟨hx, fun a i => (hp a i).dvd (dvd_zero _)⟩

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem pricing [Profiles] (C : WindowPrice.System K)
    (sat : ∀ L : ScaledModel C.v₀ 0, L.testPrice.SameTaps C.C → Segre.Saturated L.series) :
    Pricing C.C.cost where
  launch P t ht := by
    exact (by rename_i ec_h0 ec_h1 ec_h2 ec_h3; exact (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.transferLE K ec_h0 (@OAI.NumberTheory.Beal.WindowPrice.System.C K ec_h0 ec_h1 C) (@Subtype (@OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) fun (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) ↦ @OAI.NumberTheory.Beal.WindowPrice.TestPrice.SameTaps K ec_h0 (@OAI.NumberTheory.Beal.ScaledModel.testPrice K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.WindowPrice.System.C K ec_h0 ec_h1 C)) (fun (L : @Subtype (@OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) fun (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) ↦ @OAI.NumberTheory.Beal.WindowPrice.TestPrice.SameTaps K ec_h0 (@OAI.NumberTheory.Beal.ScaledModel.testPrice K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)
    (@OAI.NumberTheory.Beal.WindowPrice.System.C K ec_h0 ec_h1 C)) ↦ @OAI.NumberTheory.Beal.ScaledModel.testPrice K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Subtype.val (@OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (fun (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) ↦ @OAI.NumberTheory.Beal.WindowPrice.TestPrice.SameTaps K ec_h0 (@OAI.NumberTheory.Beal.ScaledModel.testPrice K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.WindowPrice.System.C K ec_h0 ec_h1 C)) L)) (@OAI.NumberTheory.Beal.WindowPrice.System.C_transfer' K ec_h0 ec_h1 C) (fun (oracle : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ OAI.NumberTheory.Beal.Width.seg (@OAI.NumberTheory.Beal.Width.Setup.angle K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Width.Shape.d K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.Width.Setup.aux K ec_h0 ec_h1 ec_h3 P) ec_h3 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Width.Setup.S K ec_h0 ec_h1 ec_h3 P)) t (Real.log (@Nat.cast Real Real.instNatCast (Nat.card
    (@OAI.NumberTheory.Beal.Width.Res K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.aux K ec_h0 ec_h1 ec_h3 P)))))) (fun (oracle : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 oracle (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) Unit (@OAI.NumberTheory.Beal.Width.Setup.packet K ec_h0 ec_h1 ec_h3 P Unit fun (x : Unit) ↦ @OAI.NumberTheory.Beal.Width.Shape.leaf K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Width.Setup.aux K ec_h0 ec_h1 ec_h3 P) ec_h3 (@OAI.NumberTheory.Beal.Width.Setup.S K ec_h0 ec_h1 ec_h3 P))) (@Pi.finite Unit (fun (a : Unit) ↦ Bool → @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) Unit (@OAI.NumberTheory.Beal.Width.Setup.packet K ec_h0 ec_h1 ec_h3 P Unit fun (x : Unit) ↦ @OAI.NumberTheory.Beal.Width.Shape.leaf K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Width.Setup.aux K ec_h0 ec_h1 ec_h3 P) ec_h3 (@OAI.NumberTheory.Beal.Width.Setup.S K ec_h0 ec_h1 ec_h3 P)) a)) (@Finite.of_fintype Unit PUnit.fintype) fun (a : Unit) ↦ @Pi.finite Bool (fun (a_1 : Bool) ↦ @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0
    (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) Unit (@OAI.NumberTheory.Beal.Width.Setup.packet K ec_h0 ec_h1 ec_h3 P Unit fun (x : Unit) ↦ @OAI.NumberTheory.Beal.Width.Shape.leaf K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Width.Setup.aux K ec_h0 ec_h1 ec_h3 P) ec_h3 (@OAI.NumberTheory.Beal.Width.Setup.S K ec_h0 ec_h1 ec_h3 P)) a)) Bool.instFinite fun (a_1 : Bool) ↦ @Finite.of_fintype (@OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) Unit (@OAI.NumberTheory.Beal.Width.Setup.packet K ec_h0 ec_h1 ec_h3 P Unit fun (x : Unit) ↦ @OAI.NumberTheory.Beal.Width.Shape.leaf K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Width.Setup.aux K ec_h0 ec_h1 ec_h3 P) ec_h3 (@OAI.NumberTheory.Beal.Width.Setup.S K ec_h0 ec_h1 ec_h3 P)) a)) (@OAI.NumberTheory.Beal.Leaf.fin K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) Unit (@OAI.NumberTheory.Beal.Width.Setup.packet K ec_h0 ec_h1 ec_h3 P Unit fun (x : Unit) ↦ @OAI.NumberTheory.Beal.Width.Shape.leaf K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Width.Setup.aux K ec_h0 ec_h1 ec_h3 P) ec_h3 (@OAI.NumberTheory.Beal.Width.Setup.S K ec_h0 ec_h1 ec_h3 P)) a)))
    (@Pi.instNonempty Unit (fun (a : Unit) ↦ Bool → @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) Unit (@OAI.NumberTheory.Beal.Width.Setup.packet K ec_h0 ec_h1 ec_h3 P Unit fun (x : Unit) ↦ @OAI.NumberTheory.Beal.Width.Shape.leaf K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Width.Setup.aux K ec_h0 ec_h1 ec_h3 P) ec_h3 (@OAI.NumberTheory.Beal.Width.Setup.S K ec_h0 ec_h1 ec_h3 P)) a)) fun (a : Unit) ↦ @Pi.instNonempty Bool (fun (a_1 : Bool) ↦ @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) Unit (@OAI.NumberTheory.Beal.Width.Setup.packet K ec_h0 ec_h1 ec_h3 P Unit fun (x : Unit) ↦ @OAI.NumberTheory.Beal.Width.Shape.leaf K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Width.Setup.aux K ec_h0 ec_h1 ec_h3 P) ec_h3 (@OAI.NumberTheory.Beal.Width.Setup.S K ec_h0 ec_h1 ec_h3 P)) a)) fun (a_1 : Bool) ↦ @OAI.NumberTheory.Beal.Leaf.ne K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) Unit (@OAI.NumberTheory.Beal.Width.Setup.packet K ec_h0 ec_h1 ec_h3 P Unit fun
    (x : Unit) ↦ @OAI.NumberTheory.Beal.Width.Shape.leaf K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Width.Setup.aux K ec_h0 ec_h1 ec_h3 P) ec_h3 (@OAI.NumberTheory.Beal.Width.Setup.S K ec_h0 ec_h1 ec_h3 P)) a)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) Unit (@OAI.NumberTheory.Beal.Width.Setup.packet K ec_h0 ec_h1 ec_h3 P Unit fun (x : Unit) ↦ @OAI.NumberTheory.Beal.Width.Shape.leaf K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Width.Setup.aux K ec_h0 ec_h1 ec_h3 P) ec_h3 (@OAI.NumberTheory.Beal.Width.Setup.S K ec_h0 ec_h1 ec_h3 P)) (@Finite.of_fintype Unit PUnit.fintype)) (@OAI.NumberTheory.Beal.Packet.taps K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) Unit (@OAI.NumberTheory.Beal.Width.Setup.packet K ec_h0 ec_h1 ec_h3 P Unit fun (x : Unit) ↦ @OAI.NumberTheory.Beal.Width.Shape.leaf K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Width.Setup.aux K ec_h0 ec_h1 ec_h3 P) ec_h3 (@OAI.NumberTheory.Beal.Width.Setup.S K ec_h0 ec_h1 ec_h3 P)) PUnit.fintype (@OfNat.ofNat (Matrix Unit Unit (@NumberField.RingOfIntegers K ec_h0)) (nat_lit 1) (@One.toOfNat1 (Matrix Unit Unit (@NumberField.RingOfIntegers K ec_h0)) (@Matrix.one Unit (@NumberField.RingOfIntegers K ec_h0) instDecidableEqPUnit (@MulZeroClass.toZero (@NumberField.RingOfIntegers K ec_h0) (@instMulZeroClassOfSemiring
    (@NumberField.RingOfIntegers K ec_h0) (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K ec_h0) (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K ec_h0) (@NumberField.instCommRingRingOfIntegers K ec_h0))))) (@AddMonoidWithOne.toOne (@NumberField.RingOfIntegers K ec_h0) (@AddGroupWithOne.toAddMonoidWithOne (@NumberField.RingOfIntegers K ec_h0) (@Ring.toAddGroupWithOne (@NumberField.RingOfIntegers K ec_h0) (@CommRing.toRing (@NumberField.RingOfIntegers K ec_h0) (@NumberField.instCommRingRingOfIntegers K ec_h0)))))))) (fun (x : Unit) ↦ t) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff.const K ec_h0 (OAI.NumberTheory.Beal.Width.seg (@OAI.NumberTheory.Beal.Width.Setup.angle K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Width.Shape.d K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.Width.Setup.aux K ec_h0 ec_h1 ec_h3 P) ec_h3 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Width.Setup.S K ec_h0 ec_h1 ec_h3 P)) t (Real.log (@Nat.cast Real Real.instNatCast (Nat.card (@OAI.NumberTheory.Beal.Width.Res K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.aux K ec_h0 ec_h1 ec_h3 P))))))) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff.cost K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) Unit (@OAI.NumberTheory.Beal.Width.Setup.packet K ec_h0 ec_h1 ec_h3 P Unit fun (x : Unit) ↦ @OAI.NumberTheory.Beal.Width.Shape.leaf K ec_h0 ec_h1
    (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Width.Setup.aux K ec_h0 ec_h1 ec_h3 P) ec_h3 (@OAI.NumberTheory.Beal.Width.Setup.S K ec_h0 ec_h1 ec_h3 P))) (@Pi.finite Unit (fun (a : Unit) ↦ Bool → @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) Unit (@OAI.NumberTheory.Beal.Width.Setup.packet K ec_h0 ec_h1 ec_h3 P Unit fun (x : Unit) ↦ @OAI.NumberTheory.Beal.Width.Shape.leaf K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Width.Setup.aux K ec_h0 ec_h1 ec_h3 P) ec_h3 (@OAI.NumberTheory.Beal.Width.Setup.S K ec_h0 ec_h1 ec_h3 P)) a)) (@Finite.of_fintype Unit PUnit.fintype) fun (a : Unit) ↦ @Pi.finite Bool (fun (a_1 : Bool) ↦ @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) Unit (@OAI.NumberTheory.Beal.Width.Setup.packet K ec_h0 ec_h1 ec_h3 P Unit fun (x : Unit) ↦ @OAI.NumberTheory.Beal.Width.Shape.leaf K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Width.Setup.aux K ec_h0 ec_h1 ec_h3 P) ec_h3 (@OAI.NumberTheory.Beal.Width.Setup.S K ec_h0 ec_h1 ec_h3 P)) a)) Bool.instFinite fun (a_1 : Bool) ↦ @Finite.of_fintype (@OAI.NumberTheory.Beal.Leaf.α K ec_h0
    (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) Unit (@OAI.NumberTheory.Beal.Width.Setup.packet K ec_h0 ec_h1 ec_h3 P Unit fun (x : Unit) ↦ @OAI.NumberTheory.Beal.Width.Shape.leaf K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Width.Setup.aux K ec_h0 ec_h1 ec_h3 P) ec_h3 (@OAI.NumberTheory.Beal.Width.Setup.S K ec_h0 ec_h1 ec_h3 P)) a)) (@OAI.NumberTheory.Beal.Leaf.fin K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) Unit (@OAI.NumberTheory.Beal.Width.Setup.packet K ec_h0 ec_h1 ec_h3 P Unit fun (x : Unit) ↦ @OAI.NumberTheory.Beal.Width.Shape.leaf K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Width.Setup.aux K ec_h0 ec_h1 ec_h3 P) ec_h3 (@OAI.NumberTheory.Beal.Width.Setup.S K ec_h0 ec_h1 ec_h3 P)) a))) (@Pi.instNonempty Unit (fun (a : Unit) ↦ Bool → @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) Unit (@OAI.NumberTheory.Beal.Width.Setup.packet K ec_h0 ec_h1 ec_h3 P Unit fun (x : Unit) ↦ @OAI.NumberTheory.Beal.Width.Shape.leaf K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P)
    (@OAI.NumberTheory.Beal.Width.Setup.aux K ec_h0 ec_h1 ec_h3 P) ec_h3 (@OAI.NumberTheory.Beal.Width.Setup.S K ec_h0 ec_h1 ec_h3 P)) a)) fun (a : Unit) ↦ @Pi.instNonempty Bool (fun (a_1 : Bool) ↦ @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) Unit (@OAI.NumberTheory.Beal.Width.Setup.packet K ec_h0 ec_h1 ec_h3 P Unit fun (x : Unit) ↦ @OAI.NumberTheory.Beal.Width.Shape.leaf K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Width.Setup.aux K ec_h0 ec_h1 ec_h3 P) ec_h3 (@OAI.NumberTheory.Beal.Width.Setup.S K ec_h0 ec_h1 ec_h3 P)) a)) fun (a_1 : Bool) ↦ @OAI.NumberTheory.Beal.Leaf.ne K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) Unit (@OAI.NumberTheory.Beal.Width.Setup.packet K ec_h0 ec_h1 ec_h3 P Unit fun (x : Unit) ↦ @OAI.NumberTheory.Beal.Width.Shape.leaf K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Width.Setup.aux K ec_h0 ec_h1 ec_h3 P) ec_h3 (@OAI.NumberTheory.Beal.Width.Setup.S K ec_h0 ec_h1 ec_h3 P)) a)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) Unit (@OAI.NumberTheory.Beal.Width.Setup.packet K ec_h0 ec_h1 ec_h3 P Unit fun (x : Unit) ↦ @OAI.NumberTheory.Beal.Width.Shape.leaf K ec_h0 ec_h1
    (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Width.Setup.aux K ec_h0 ec_h1 ec_h3 P) ec_h3 (@OAI.NumberTheory.Beal.Width.Setup.S K ec_h0 ec_h1 ec_h3 P)) (@Finite.of_fintype Unit PUnit.fintype)) (@OAI.NumberTheory.Beal.Packet.taps K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) Unit (@OAI.NumberTheory.Beal.Width.Setup.packet K ec_h0 ec_h1 ec_h3 P Unit fun (x : Unit) ↦ @OAI.NumberTheory.Beal.Width.Shape.leaf K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Width.Setup.aux K ec_h0 ec_h1 ec_h3 P) ec_h3 (@OAI.NumberTheory.Beal.Width.Setup.S K ec_h0 ec_h1 ec_h3 P)) PUnit.fintype (@OfNat.ofNat (Matrix Unit Unit (@NumberField.RingOfIntegers K ec_h0)) (nat_lit 1) (@One.toOfNat1 (Matrix Unit Unit (@NumberField.RingOfIntegers K ec_h0)) (@Matrix.one Unit (@NumberField.RingOfIntegers K ec_h0) instDecidableEqPUnit (@MulZeroClass.toZero (@NumberField.RingOfIntegers K ec_h0) (@instMulZeroClassOfSemiring (@NumberField.RingOfIntegers K ec_h0) (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K ec_h0) (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K ec_h0) (@NumberField.instCommRingRingOfIntegers K ec_h0))))) (@AddMonoidWithOne.toOne (@NumberField.RingOfIntegers K ec_h0) (@AddGroupWithOne.toAddMonoidWithOne (@NumberField.RingOfIntegers K ec_h0) (@Ring.toAddGroupWithOne (@NumberField.RingOfIntegers K ec_h0) (@CommRing.toRing (@NumberField.RingOfIntegers K ec_h0) (@NumberField.instCommRingRingOfIntegers K ec_h0))))))))
    (fun (x : Unit) ↦ t) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) fun (i : @Subtype (@OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) fun (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) ↦ @OAI.NumberTheory.Beal.WindowPrice.TestPrice.SameTaps K ec_h0 (@OAI.NumberTheory.Beal.ScaledModel.testPrice K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.WindowPrice.System.C K ec_h0 ec_h1 C)) ↦ @Subtype.casesOn (@OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (fun (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) ↦ @OAI.NumberTheory.Beal.WindowPrice.TestPrice.SameTaps K ec_h0 (@OAI.NumberTheory.Beal.ScaledModel.testPrice K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.WindowPrice.System.C K ec_h0 ec_h1 C))
    (fun (x : @Subtype (@OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) fun (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) ↦ @OAI.NumberTheory.Beal.WindowPrice.TestPrice.SameTaps K ec_h0 (@OAI.NumberTheory.Beal.ScaledModel.testPrice K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.WindowPrice.System.C K ec_h0 ec_h1 C)) ↦ @LE.le Real Real.instLE (OAI.NumberTheory.Beal.Width.seg (@OAI.NumberTheory.Beal.Width.Setup.angle K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Width.Shape.d K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.Width.Setup.aux K ec_h0 ec_h1 ec_h3 P) ec_h3 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Width.Setup.S K ec_h0 ec_h1 ec_h3 P)) t (Real.log (@Nat.cast Real Real.instNatCast (Nat.card (@OAI.NumberTheory.Beal.Width.Res K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.aux K ec_h0 ec_h1 ec_h3 P)))))) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 (@OAI.NumberTheory.Beal.ScaledModel.testPrice K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Subtype.val
    (@OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (fun (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) ↦ @OAI.NumberTheory.Beal.WindowPrice.TestPrice.SameTaps K ec_h0 (@OAI.NumberTheory.Beal.ScaledModel.testPrice K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.WindowPrice.System.C K ec_h0 ec_h1 C)) x)) (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) Unit (@OAI.NumberTheory.Beal.Width.Setup.packet K ec_h0 ec_h1 ec_h3 P Unit fun (x : Unit) ↦ @OAI.NumberTheory.Beal.Width.Shape.leaf K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Width.Setup.aux K ec_h0 ec_h1 ec_h3 P) ec_h3 (@OAI.NumberTheory.Beal.Width.Setup.S K ec_h0 ec_h1 ec_h3 P))) (@Pi.finite Unit (fun (a : Unit) ↦ Bool → @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) Unit (@OAI.NumberTheory.Beal.Width.Setup.packet K ec_h0 ec_h1 ec_h3 P Unit fun (x : Unit) ↦ @OAI.NumberTheory.Beal.Width.Shape.leaf K ec_h0 ec_h1
    (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Width.Setup.aux K ec_h0 ec_h1 ec_h3 P) ec_h3 (@OAI.NumberTheory.Beal.Width.Setup.S K ec_h0 ec_h1 ec_h3 P)) a)) (@Finite.of_fintype Unit PUnit.fintype) fun (a : Unit) ↦ @Pi.finite Bool (fun (a_1 : Bool) ↦ @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) Unit (@OAI.NumberTheory.Beal.Width.Setup.packet K ec_h0 ec_h1 ec_h3 P Unit fun (x : Unit) ↦ @OAI.NumberTheory.Beal.Width.Shape.leaf K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Width.Setup.aux K ec_h0 ec_h1 ec_h3 P) ec_h3 (@OAI.NumberTheory.Beal.Width.Setup.S K ec_h0 ec_h1 ec_h3 P)) a)) Bool.instFinite fun (a_1 : Bool) ↦ @Finite.of_fintype (@OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) Unit (@OAI.NumberTheory.Beal.Width.Setup.packet K ec_h0 ec_h1 ec_h3 P Unit fun (x : Unit) ↦ @OAI.NumberTheory.Beal.Width.Shape.leaf K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Width.Setup.aux K ec_h0 ec_h1 ec_h3 P) ec_h3 (@OAI.NumberTheory.Beal.Width.Setup.S K ec_h0 ec_h1 ec_h3 P)) a)) (@OAI.NumberTheory.Beal.Leaf.fin K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P)
    (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) Unit (@OAI.NumberTheory.Beal.Width.Setup.packet K ec_h0 ec_h1 ec_h3 P Unit fun (x : Unit) ↦ @OAI.NumberTheory.Beal.Width.Shape.leaf K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Width.Setup.aux K ec_h0 ec_h1 ec_h3 P) ec_h3 (@OAI.NumberTheory.Beal.Width.Setup.S K ec_h0 ec_h1 ec_h3 P)) a))) (@Pi.instNonempty Unit (fun (a : Unit) ↦ Bool → @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) Unit (@OAI.NumberTheory.Beal.Width.Setup.packet K ec_h0 ec_h1 ec_h3 P Unit fun (x : Unit) ↦ @OAI.NumberTheory.Beal.Width.Shape.leaf K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Width.Setup.aux K ec_h0 ec_h1 ec_h3 P) ec_h3 (@OAI.NumberTheory.Beal.Width.Setup.S K ec_h0 ec_h1 ec_h3 P)) a)) fun (a : Unit) ↦ @Pi.instNonempty Bool (fun (a_1 : Bool) ↦ @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) Unit (@OAI.NumberTheory.Beal.Width.Setup.packet K ec_h0 ec_h1 ec_h3 P Unit fun (x : Unit) ↦ @OAI.NumberTheory.Beal.Width.Shape.leaf K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P)
    (@OAI.NumberTheory.Beal.Width.Setup.aux K ec_h0 ec_h1 ec_h3 P) ec_h3 (@OAI.NumberTheory.Beal.Width.Setup.S K ec_h0 ec_h1 ec_h3 P)) a)) fun (a_1 : Bool) ↦ @OAI.NumberTheory.Beal.Leaf.ne K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) Unit (@OAI.NumberTheory.Beal.Width.Setup.packet K ec_h0 ec_h1 ec_h3 P Unit fun (x : Unit) ↦ @OAI.NumberTheory.Beal.Width.Shape.leaf K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Width.Setup.aux K ec_h0 ec_h1 ec_h3 P) ec_h3 (@OAI.NumberTheory.Beal.Width.Setup.S K ec_h0 ec_h1 ec_h3 P)) a)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) Unit (@OAI.NumberTheory.Beal.Width.Setup.packet K ec_h0 ec_h1 ec_h3 P Unit fun (x : Unit) ↦ @OAI.NumberTheory.Beal.Width.Shape.leaf K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Width.Setup.aux K ec_h0 ec_h1 ec_h3 P) ec_h3 (@OAI.NumberTheory.Beal.Width.Setup.S K ec_h0 ec_h1 ec_h3 P)) (@Finite.of_fintype Unit PUnit.fintype)) (@OAI.NumberTheory.Beal.Packet.taps K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) Unit (@OAI.NumberTheory.Beal.Width.Setup.packet K ec_h0 ec_h1 ec_h3 P Unit fun (x : Unit) ↦ @OAI.NumberTheory.Beal.Width.Shape.leaf K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Width.Setup.aux K ec_h0 ec_h1 ec_h3 P) ec_h3
    (@OAI.NumberTheory.Beal.Width.Setup.S K ec_h0 ec_h1 ec_h3 P)) PUnit.fintype (@OfNat.ofNat (Matrix Unit Unit (@NumberField.RingOfIntegers K ec_h0)) (nat_lit 1) (@One.toOfNat1 (Matrix Unit Unit (@NumberField.RingOfIntegers K ec_h0)) (@Matrix.one Unit (@NumberField.RingOfIntegers K ec_h0) instDecidableEqPUnit (@MulZeroClass.toZero (@NumberField.RingOfIntegers K ec_h0) (@instMulZeroClassOfSemiring (@NumberField.RingOfIntegers K ec_h0) (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K ec_h0) (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K ec_h0) (@NumberField.instCommRingRingOfIntegers K ec_h0))))) (@AddMonoidWithOne.toOne (@NumberField.RingOfIntegers K ec_h0) (@AddGroupWithOne.toAddMonoidWithOne (@NumberField.RingOfIntegers K ec_h0) (@Ring.toAddGroupWithOne (@NumberField.RingOfIntegers K ec_h0) (@CommRing.toRing (@NumberField.RingOfIntegers K ec_h0) (@NumberField.instCommRingRingOfIntegers K ec_h0)))))))) (fun (x : Unit) ↦ t) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))) i fun (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (hL : @OAI.NumberTheory.Beal.WindowPrice.TestPrice.SameTaps K ec_h0 (@OAI.NumberTheory.Beal.ScaledModel.testPrice K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.WindowPrice.System.C K ec_h0 ec_h1 C)) ↦ @OAI.NumberTheory.Beal.WindowPrice.Unbill.le
    (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (OAI.NumberTheory.Beal.Width.seg (@OAI.NumberTheory.Beal.Width.Setup.angle K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Width.Shape.d K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.Width.Setup.aux K ec_h0 ec_h1 ec_h3 P) ec_h3 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Width.Setup.S K ec_h0 ec_h1 ec_h3 P)) t (Real.log (@Nat.cast Real Real.instNatCast (Nat.card (@OAI.NumberTheory.Beal.Width.Res K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.aux K ec_h0 ec_h1 ec_h3 P)))))) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 (@OAI.NumberTheory.Beal.ScaledModel.testPrice K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) Unit (@OAI.NumberTheory.Beal.Width.Setup.packet K ec_h0 ec_h1 ec_h3 P Unit fun (x : Unit) ↦ @OAI.NumberTheory.Beal.Width.Shape.leaf K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Width.Setup.aux K ec_h0 ec_h1 ec_h3 P) ec_h3
    (@OAI.NumberTheory.Beal.Width.Setup.S K ec_h0 ec_h1 ec_h3 P))) (@Pi.finite Unit (fun (a : Unit) ↦ Bool → @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) Unit (@OAI.NumberTheory.Beal.Width.Setup.packet K ec_h0 ec_h1 ec_h3 P Unit fun (x : Unit) ↦ @OAI.NumberTheory.Beal.Width.Shape.leaf K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Width.Setup.aux K ec_h0 ec_h1 ec_h3 P) ec_h3 (@OAI.NumberTheory.Beal.Width.Setup.S K ec_h0 ec_h1 ec_h3 P)) a)) (@Finite.of_fintype Unit PUnit.fintype) fun (a : Unit) ↦ @Pi.finite Bool (fun (a_1 : Bool) ↦ @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) Unit (@OAI.NumberTheory.Beal.Width.Setup.packet K ec_h0 ec_h1 ec_h3 P Unit fun (x : Unit) ↦ @OAI.NumberTheory.Beal.Width.Shape.leaf K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Width.Setup.aux K ec_h0 ec_h1 ec_h3 P) ec_h3 (@OAI.NumberTheory.Beal.Width.Setup.S K ec_h0 ec_h1 ec_h3 P)) a)) Bool.instFinite fun (a_1 : Bool) ↦ @Finite.of_fintype (@OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) Unit
    (@OAI.NumberTheory.Beal.Width.Setup.packet K ec_h0 ec_h1 ec_h3 P Unit fun (x : Unit) ↦ @OAI.NumberTheory.Beal.Width.Shape.leaf K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Width.Setup.aux K ec_h0 ec_h1 ec_h3 P) ec_h3 (@OAI.NumberTheory.Beal.Width.Setup.S K ec_h0 ec_h1 ec_h3 P)) a)) (@OAI.NumberTheory.Beal.Leaf.fin K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) Unit (@OAI.NumberTheory.Beal.Width.Setup.packet K ec_h0 ec_h1 ec_h3 P Unit fun (x : Unit) ↦ @OAI.NumberTheory.Beal.Width.Shape.leaf K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Width.Setup.aux K ec_h0 ec_h1 ec_h3 P) ec_h3 (@OAI.NumberTheory.Beal.Width.Setup.S K ec_h0 ec_h1 ec_h3 P)) a))) (@Pi.instNonempty Unit (fun (a : Unit) ↦ Bool → @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) Unit (@OAI.NumberTheory.Beal.Width.Setup.packet K ec_h0 ec_h1 ec_h3 P Unit fun (x : Unit) ↦ @OAI.NumberTheory.Beal.Width.Shape.leaf K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Width.Setup.aux K ec_h0 ec_h1 ec_h3 P) ec_h3 (@OAI.NumberTheory.Beal.Width.Setup.S K ec_h0 ec_h1 ec_h3 P)) a)) fun (a : Unit) ↦ @Pi.instNonempty Bool
    (fun (a_1 : Bool) ↦ @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) Unit (@OAI.NumberTheory.Beal.Width.Setup.packet K ec_h0 ec_h1 ec_h3 P Unit fun (x : Unit) ↦ @OAI.NumberTheory.Beal.Width.Shape.leaf K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Width.Setup.aux K ec_h0 ec_h1 ec_h3 P) ec_h3 (@OAI.NumberTheory.Beal.Width.Setup.S K ec_h0 ec_h1 ec_h3 P)) a)) fun (a_1 : Bool) ↦ @OAI.NumberTheory.Beal.Leaf.ne K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) Unit (@OAI.NumberTheory.Beal.Width.Setup.packet K ec_h0 ec_h1 ec_h3 P Unit fun (x : Unit) ↦ @OAI.NumberTheory.Beal.Width.Shape.leaf K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Width.Setup.aux K ec_h0 ec_h1 ec_h3 P) ec_h3 (@OAI.NumberTheory.Beal.Width.Setup.S K ec_h0 ec_h1 ec_h3 P)) a)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) Unit (@OAI.NumberTheory.Beal.Width.Setup.packet K ec_h0 ec_h1 ec_h3 P Unit fun (x : Unit) ↦ @OAI.NumberTheory.Beal.Width.Shape.leaf K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Width.Setup.aux K ec_h0 ec_h1 ec_h3 P) ec_h3
    (@OAI.NumberTheory.Beal.Width.Setup.S K ec_h0 ec_h1 ec_h3 P)) (@Finite.of_fintype Unit PUnit.fintype)) (@OAI.NumberTheory.Beal.Packet.taps K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) Unit (@OAI.NumberTheory.Beal.Width.Setup.packet K ec_h0 ec_h1 ec_h3 P Unit fun (x : Unit) ↦ @OAI.NumberTheory.Beal.Width.Shape.leaf K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Width.Setup.aux K ec_h0 ec_h1 ec_h3 P) ec_h3 (@OAI.NumberTheory.Beal.Width.Setup.S K ec_h0 ec_h1 ec_h3 P)) PUnit.fintype (@OfNat.ofNat (Matrix Unit Unit (@NumberField.RingOfIntegers K ec_h0)) (nat_lit 1) (@One.toOfNat1 (Matrix Unit Unit (@NumberField.RingOfIntegers K ec_h0)) (@Matrix.one Unit (@NumberField.RingOfIntegers K ec_h0) instDecidableEqPUnit (@MulZeroClass.toZero (@NumberField.RingOfIntegers K ec_h0) (@instMulZeroClassOfSemiring (@NumberField.RingOfIntegers K ec_h0) (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K ec_h0) (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K ec_h0) (@NumberField.instCommRingRingOfIntegers K ec_h0))))) (@AddMonoidWithOne.toOne (@NumberField.RingOfIntegers K ec_h0) (@AddGroupWithOne.toAddMonoidWithOne (@NumberField.RingOfIntegers K ec_h0) (@Ring.toAddGroupWithOne (@NumberField.RingOfIntegers K ec_h0) (@CommRing.toRing (@NumberField.RingOfIntegers K ec_h0) (@NumberField.instCommRingRingOfIntegers K ec_h0)))))))) (fun (x : Unit) ↦ t) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (@DFunLike.coe
    (@LinearMap Real Real Real.semiring Real.semiring (@RingHom.id Real (@Semiring.toNonAssocSemiring Real Real.semiring)) Real (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) Real.instAddCommMonoid (@AddCommGroup.toAddCommMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L))) (@Semiring.toModule Real Real.semiring) (@OAI.NumberTheory.Beal.Asymptotic.instModuleReal
    (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L))) Real (fun (x : Real) ↦ @OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@LinearMap.instFunLike Real Real Real (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) Real.semiring Real.semiring Real.instAddCommMonoid (@AddCommGroup.toAddCommMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real
    (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L))) (@Semiring.toModule Real Real.semiring) (@OAI.NumberTheory.Beal.Asymptotic.instModuleReal (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@RingHom.id Real (@Semiring.toNonAssocSemiring Real Real.semiring))) (@OAI.NumberTheory.Beal.Asymptotic.const (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C)
    (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (OAI.NumberTheory.Beal.Width.seg (@OAI.NumberTheory.Beal.Width.Setup.angle K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Width.Shape.d K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.Width.Setup.aux K ec_h0 ec_h1 ec_h3 P) ec_h3 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Width.Setup.S K ec_h0 ec_h1 ec_h3 P)) t (Real.log (@Nat.cast Real Real.instNatCast (Nat.card (@OAI.NumberTheory.Beal.Width.Res K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.aux K ec_h0 ec_h1 ec_h3 P))))))) (@OAI.NumberTheory.Beal.ProbeCalculus.Read.cost (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ @OAI.NumberTheory.Beal.Packet.Assign K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) Unit (@OAI.NumberTheory.Beal.Width.Setup.packet K ec_h0 ec_h1 ec_h3 P Unit fun
    (x : Unit) ↦ @OAI.NumberTheory.Beal.Width.Shape.leaf K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Width.Setup.aux K ec_h0 ec_h1 ec_h3 P) ec_h3 (@OAI.NumberTheory.Beal.Width.Setup.S K ec_h0 ec_h1 ec_h3 P))) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ @OAI.NumberTheory.Beal.Packet.env K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) Unit (@OAI.NumberTheory.Beal.Width.Setup.packet K ec_h0 ec_h1 ec_h3 P Unit fun (x : Unit) ↦ @OAI.NumberTheory.Beal.Width.Shape.leaf K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Width.Setup.aux K ec_h0 ec_h1 ec_h3 P) ec_h3 (@OAI.NumberTheory.Beal.Width.Setup.S K ec_h0 ec_h1 ec_h3 P)) (@Finite.of_fintype Unit PUnit.fintype)) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ @Pi.finite Unit (fun (a : Unit) ↦ Bool → @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) Unit (@OAI.NumberTheory.Beal.Width.Setup.packet K ec_h0 ec_h1 ec_h3 P Unit fun (x : Unit) ↦ @OAI.NumberTheory.Beal.Width.Shape.leaf K ec_h0 ec_h1
    (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Width.Setup.aux K ec_h0 ec_h1 ec_h3 P) ec_h3 (@OAI.NumberTheory.Beal.Width.Setup.S K ec_h0 ec_h1 ec_h3 P)) a)) (@Finite.of_fintype Unit PUnit.fintype) fun (a : Unit) ↦ @Pi.finite Bool (fun (a_1 : Bool) ↦ @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) Unit (@OAI.NumberTheory.Beal.Width.Setup.packet K ec_h0 ec_h1 ec_h3 P Unit fun (x : Unit) ↦ @OAI.NumberTheory.Beal.Width.Shape.leaf K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Width.Setup.aux K ec_h0 ec_h1 ec_h3 P) ec_h3 (@OAI.NumberTheory.Beal.Width.Setup.S K ec_h0 ec_h1 ec_h3 P)) a)) Bool.instFinite fun (a_1 : Bool) ↦ @Finite.of_fintype (@OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) Unit (@OAI.NumberTheory.Beal.Width.Setup.packet K ec_h0 ec_h1 ec_h3 P Unit fun (x : Unit) ↦ @OAI.NumberTheory.Beal.Width.Shape.leaf K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Width.Setup.aux K ec_h0 ec_h1 ec_h3 P) ec_h3 (@OAI.NumberTheory.Beal.Width.Setup.S K ec_h0 ec_h1 ec_h3 P)) a)) (@OAI.NumberTheory.Beal.Leaf.fin K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P)
    (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) Unit (@OAI.NumberTheory.Beal.Width.Setup.packet K ec_h0 ec_h1 ec_h3 P Unit fun (x : Unit) ↦ @OAI.NumberTheory.Beal.Width.Shape.leaf K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Width.Setup.aux K ec_h0 ec_h1 ec_h3 P) ec_h3 (@OAI.NumberTheory.Beal.Width.Setup.S K ec_h0 ec_h1 ec_h3 P)) a))) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ @Pi.instNonempty Unit (fun (a : Unit) ↦ Bool → @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) Unit (@OAI.NumberTheory.Beal.Width.Setup.packet K ec_h0 ec_h1 ec_h3 P Unit fun (x : Unit) ↦ @OAI.NumberTheory.Beal.Width.Shape.leaf K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Width.Setup.aux K ec_h0 ec_h1 ec_h3 P) ec_h3 (@OAI.NumberTheory.Beal.Width.Setup.S K ec_h0 ec_h1 ec_h3 P)) a)) fun (a : Unit) ↦ @Pi.instNonempty Bool (fun (a_1 : Bool) ↦ @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) Unit
    (@OAI.NumberTheory.Beal.Width.Setup.packet K ec_h0 ec_h1 ec_h3 P Unit fun (x : Unit) ↦ @OAI.NumberTheory.Beal.Width.Shape.leaf K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Width.Setup.aux K ec_h0 ec_h1 ec_h3 P) ec_h3 (@OAI.NumberTheory.Beal.Width.Setup.S K ec_h0 ec_h1 ec_h3 P)) a)) fun (a_1 : Bool) ↦ @OAI.NumberTheory.Beal.Leaf.ne K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) Unit (@OAI.NumberTheory.Beal.Width.Setup.packet K ec_h0 ec_h1 ec_h3 P Unit fun (x : Unit) ↦ @OAI.NumberTheory.Beal.Width.Shape.leaf K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Width.Setup.aux K ec_h0 ec_h1 ec_h3 P) ec_h3 (@OAI.NumberTheory.Beal.Width.Setup.S K ec_h0 ec_h1 ec_h3 P)) a)) (@OAI.NumberTheory.Beal.WindowPrice.Test.read K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) Unit (@OAI.NumberTheory.Beal.Width.Setup.packet K ec_h0 ec_h1 ec_h3 P Unit fun (x : Unit) ↦ @OAI.NumberTheory.Beal.Width.Shape.leaf K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Width.Setup.aux K ec_h0 ec_h1 ec_h3 P) ec_h3 (@OAI.NumberTheory.Beal.Width.Setup.S K ec_h0 ec_h1 ec_h3 P)))
    (@OAI.NumberTheory.Beal.Packet.env K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) Unit (@OAI.NumberTheory.Beal.Width.Setup.packet K ec_h0 ec_h1 ec_h3 P Unit fun (x : Unit) ↦ @OAI.NumberTheory.Beal.Width.Shape.leaf K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Width.Setup.aux K ec_h0 ec_h1 ec_h3 P) ec_h3 (@OAI.NumberTheory.Beal.Width.Setup.S K ec_h0 ec_h1 ec_h3 P)) (@Finite.of_fintype Unit PUnit.fintype)) (@Pi.finite Unit (fun (a : Unit) ↦ Bool → @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) Unit (@OAI.NumberTheory.Beal.Width.Setup.packet K ec_h0 ec_h1 ec_h3 P Unit fun (x : Unit) ↦ @OAI.NumberTheory.Beal.Width.Shape.leaf K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Width.Setup.aux K ec_h0 ec_h1 ec_h3 P) ec_h3 (@OAI.NumberTheory.Beal.Width.Setup.S K ec_h0 ec_h1 ec_h3 P)) a)) (@Finite.of_fintype Unit PUnit.fintype) fun (a : Unit) ↦ @Pi.finite Bool (fun (a_1 : Bool) ↦ @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) Unit (@OAI.NumberTheory.Beal.Width.Setup.packet K ec_h0 ec_h1 ec_h3 P Unit fun (x : Unit) ↦ @OAI.NumberTheory.Beal.Width.Shape.leaf K ec_h0 ec_h1
    (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Width.Setup.aux K ec_h0 ec_h1 ec_h3 P) ec_h3 (@OAI.NumberTheory.Beal.Width.Setup.S K ec_h0 ec_h1 ec_h3 P)) a)) Bool.instFinite fun (a_1 : Bool) ↦ @Finite.of_fintype (@OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) Unit (@OAI.NumberTheory.Beal.Width.Setup.packet K ec_h0 ec_h1 ec_h3 P Unit fun (x : Unit) ↦ @OAI.NumberTheory.Beal.Width.Shape.leaf K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Width.Setup.aux K ec_h0 ec_h1 ec_h3 P) ec_h3 (@OAI.NumberTheory.Beal.Width.Setup.S K ec_h0 ec_h1 ec_h3 P)) a)) (@OAI.NumberTheory.Beal.Leaf.fin K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) Unit (@OAI.NumberTheory.Beal.Width.Setup.packet K ec_h0 ec_h1 ec_h3 P Unit fun (x : Unit) ↦ @OAI.NumberTheory.Beal.Width.Shape.leaf K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Width.Setup.aux K ec_h0 ec_h1 ec_h3 P) ec_h3 (@OAI.NumberTheory.Beal.Width.Setup.S K ec_h0 ec_h1 ec_h3 P)) a))) (@Pi.instNonempty Unit (fun (a : Unit) ↦ Bool → @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0
    (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) Unit (@OAI.NumberTheory.Beal.Width.Setup.packet K ec_h0 ec_h1 ec_h3 P Unit fun (x : Unit) ↦ @OAI.NumberTheory.Beal.Width.Shape.leaf K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Width.Setup.aux K ec_h0 ec_h1 ec_h3 P) ec_h3 (@OAI.NumberTheory.Beal.Width.Setup.S K ec_h0 ec_h1 ec_h3 P)) a)) fun (a : Unit) ↦ @Pi.instNonempty Bool (fun (a_1 : Bool) ↦ @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) Unit (@OAI.NumberTheory.Beal.Width.Setup.packet K ec_h0 ec_h1 ec_h3 P Unit fun (x : Unit) ↦ @OAI.NumberTheory.Beal.Width.Shape.leaf K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Width.Setup.aux K ec_h0 ec_h1 ec_h3 P) ec_h3 (@OAI.NumberTheory.Beal.Width.Setup.S K ec_h0 ec_h1 ec_h3 P)) a)) fun (a_1 : Bool) ↦ @OAI.NumberTheory.Beal.Leaf.ne K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) Unit (@OAI.NumberTheory.Beal.Width.Setup.packet K ec_h0 ec_h1 ec_h3 P Unit fun (x : Unit) ↦ @OAI.NumberTheory.Beal.Width.Shape.leaf K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Width.Setup.aux K ec_h0 ec_h1 ec_h3 P) ec_h3
    (@OAI.NumberTheory.Beal.Width.Setup.S K ec_h0 ec_h1 ec_h3 P)) a)) (@OAI.NumberTheory.Beal.Packet.taps K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) Unit (@OAI.NumberTheory.Beal.Width.Setup.packet K ec_h0 ec_h1 ec_h3 P Unit fun (x : Unit) ↦ @OAI.NumberTheory.Beal.Width.Shape.leaf K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Width.Setup.aux K ec_h0 ec_h1 ec_h3 P) ec_h3 (@OAI.NumberTheory.Beal.Width.Setup.S K ec_h0 ec_h1 ec_h3 P)) PUnit.fintype (@OfNat.ofNat (Matrix Unit Unit (@NumberField.RingOfIntegers K ec_h0)) (nat_lit 1) (@One.toOfNat1 (Matrix Unit Unit (@NumberField.RingOfIntegers K ec_h0)) (@Matrix.one Unit (@NumberField.RingOfIntegers K ec_h0) instDecidableEqPUnit (@MulZeroClass.toZero (@NumberField.RingOfIntegers K ec_h0) (@instMulZeroClassOfSemiring (@NumberField.RingOfIntegers K ec_h0) (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K ec_h0) (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K ec_h0) (@NumberField.instCommRingRingOfIntegers K ec_h0))))) (@AddMonoidWithOne.toOne (@NumberField.RingOfIntegers K ec_h0) (@AddGroupWithOne.toAddMonoidWithOne (@NumberField.RingOfIntegers K ec_h0) (@Ring.toAddGroupWithOne (@NumberField.RingOfIntegers K ec_h0) (@CommRing.toRing (@NumberField.RingOfIntegers K ec_h0) (@NumberField.instCommRingRingOfIntegers K ec_h0)))))))) (fun (x : Unit) ↦ t) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))) (@OAI.NumberTheory.Beal.WindowPrice.Unbill.refl
    (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (OAI.NumberTheory.Beal.Width.seg (@OAI.NumberTheory.Beal.Width.Setup.angle K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Width.Shape.d K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.Width.Setup.aux K ec_h0 ec_h1 ec_h3 P) ec_h3 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Width.Setup.S K ec_h0 ec_h1 ec_h3 P)) t (Real.log (@Nat.cast Real Real.instNatCast (Nat.card (@OAI.NumberTheory.Beal.Width.Res K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.aux K ec_h0 ec_h1 ec_h3 P))))))) (@OAI.NumberTheory.Beal.ScaledModel.const_testPrice K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L (@OAI.NumberTheory.Beal.Profiles.laws ec_h2 K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) Unit (@OAI.NumberTheory.Beal.Width.Setup.packet K ec_h0 ec_h1 ec_h3 P Unit fun (x : Unit) ↦ @OAI.NumberTheory.Beal.Width.Shape.leaf K ec_h0 ec_h1
    (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Width.Setup.aux K ec_h0 ec_h1 ec_h3 P) ec_h3 (@OAI.NumberTheory.Beal.Width.Setup.S K ec_h0 ec_h1 ec_h3 P))) (@Pi.finite Unit (fun (a : Unit) ↦ Bool → @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) Unit (@OAI.NumberTheory.Beal.Width.Setup.packet K ec_h0 ec_h1 ec_h3 P Unit fun (x : Unit) ↦ @OAI.NumberTheory.Beal.Width.Shape.leaf K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Width.Setup.aux K ec_h0 ec_h1 ec_h3 P) ec_h3 (@OAI.NumberTheory.Beal.Width.Setup.S K ec_h0 ec_h1 ec_h3 P)) a)) (@Finite.of_fintype Unit PUnit.fintype) fun (a : Unit) ↦ @Pi.finite Bool (fun (a_1 : Bool) ↦ @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) Unit (@OAI.NumberTheory.Beal.Width.Setup.packet K ec_h0 ec_h1 ec_h3 P Unit fun (x : Unit) ↦ @OAI.NumberTheory.Beal.Width.Shape.leaf K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Width.Setup.aux K ec_h0 ec_h1 ec_h3 P) ec_h3 (@OAI.NumberTheory.Beal.Width.Setup.S K ec_h0 ec_h1 ec_h3 P)) a)) Bool.instFinite fun (a_1 : Bool) ↦ @Finite.of_fintype (@OAI.NumberTheory.Beal.Leaf.α K ec_h0
    (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) Unit (@OAI.NumberTheory.Beal.Width.Setup.packet K ec_h0 ec_h1 ec_h3 P Unit fun (x : Unit) ↦ @OAI.NumberTheory.Beal.Width.Shape.leaf K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Width.Setup.aux K ec_h0 ec_h1 ec_h3 P) ec_h3 (@OAI.NumberTheory.Beal.Width.Setup.S K ec_h0 ec_h1 ec_h3 P)) a)) (@OAI.NumberTheory.Beal.Leaf.fin K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) Unit (@OAI.NumberTheory.Beal.Width.Setup.packet K ec_h0 ec_h1 ec_h3 P Unit fun (x : Unit) ↦ @OAI.NumberTheory.Beal.Width.Shape.leaf K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Width.Setup.aux K ec_h0 ec_h1 ec_h3 P) ec_h3 (@OAI.NumberTheory.Beal.Width.Setup.S K ec_h0 ec_h1 ec_h3 P)) a))) (@Pi.instNonempty Unit (fun (a : Unit) ↦ Bool → @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) Unit (@OAI.NumberTheory.Beal.Width.Setup.packet K ec_h0 ec_h1 ec_h3 P Unit fun (x : Unit) ↦ @OAI.NumberTheory.Beal.Width.Shape.leaf K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P)
    (@OAI.NumberTheory.Beal.Width.Setup.aux K ec_h0 ec_h1 ec_h3 P) ec_h3 (@OAI.NumberTheory.Beal.Width.Setup.S K ec_h0 ec_h1 ec_h3 P)) a)) fun (a : Unit) ↦ @Pi.instNonempty Bool (fun (a_1 : Bool) ↦ @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) Unit (@OAI.NumberTheory.Beal.Width.Setup.packet K ec_h0 ec_h1 ec_h3 P Unit fun (x : Unit) ↦ @OAI.NumberTheory.Beal.Width.Shape.leaf K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Width.Setup.aux K ec_h0 ec_h1 ec_h3 P) ec_h3 (@OAI.NumberTheory.Beal.Width.Setup.S K ec_h0 ec_h1 ec_h3 P)) a)) fun (a_1 : Bool) ↦ @OAI.NumberTheory.Beal.Leaf.ne K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) Unit (@OAI.NumberTheory.Beal.Width.Setup.packet K ec_h0 ec_h1 ec_h3 P Unit fun (x : Unit) ↦ @OAI.NumberTheory.Beal.Width.Shape.leaf K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Width.Setup.aux K ec_h0 ec_h1 ec_h3 P) ec_h3 (@OAI.NumberTheory.Beal.Width.Setup.S K ec_h0 ec_h1 ec_h3 P)) a)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) Unit (@OAI.NumberTheory.Beal.Width.Setup.packet K ec_h0 ec_h1 ec_h3 P Unit fun (x : Unit) ↦ @OAI.NumberTheory.Beal.Width.Shape.leaf K ec_h0 ec_h1
    (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Width.Setup.aux K ec_h0 ec_h1 ec_h3 P) ec_h3 (@OAI.NumberTheory.Beal.Width.Setup.S K ec_h0 ec_h1 ec_h3 P)) (@Finite.of_fintype Unit PUnit.fintype)) (@OAI.NumberTheory.Beal.Packet.taps K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) Unit (@OAI.NumberTheory.Beal.Width.Setup.packet K ec_h0 ec_h1 ec_h3 P Unit fun (x : Unit) ↦ @OAI.NumberTheory.Beal.Width.Shape.leaf K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 P) (@OAI.NumberTheory.Beal.Width.Setup.aux K ec_h0 ec_h1 ec_h3 P) ec_h3 (@OAI.NumberTheory.Beal.Width.Setup.S K ec_h0 ec_h1 ec_h3 P)) PUnit.fintype (@OfNat.ofNat (Matrix Unit Unit (@NumberField.RingOfIntegers K ec_h0)) (nat_lit 1) (@One.toOfNat1 (Matrix Unit Unit (@NumberField.RingOfIntegers K ec_h0)) (@Matrix.one Unit (@NumberField.RingOfIntegers K ec_h0) instDecidableEqPUnit (@MulZeroClass.toZero (@NumberField.RingOfIntegers K ec_h0) (@instMulZeroClassOfSemiring (@NumberField.RingOfIntegers K ec_h0) (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K ec_h0) (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K ec_h0) (@NumberField.instCommRingRingOfIntegers K ec_h0))))) (@AddMonoidWithOne.toOne (@NumberField.RingOfIntegers K ec_h0) (@AddGroupWithOne.toAddMonoidWithOne (@NumberField.RingOfIntegers K ec_h0) (@Ring.toAddGroupWithOne (@NumberField.RingOfIntegers K ec_h0) (@CommRing.toRing (@NumberField.RingOfIntegers K ec_h0) (@NumberField.instCommRingRingOfIntegers K ec_h0))))))))
    (fun (x : Unit) ↦ t) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (@OAI.NumberTheory.Beal.Width.Setup.launch K ec_h0 ec_h1 ec_h3 P (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) L (sat L fun {X : Type} [inst : Finite X] [inst_1 : Nonempty X] {A : OAI.NumberTheory.Beal.Cone.Env X} {t : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A} ↦ @hL X inst inst_1 A t) t ht)))
  step r := by
    exact (by rename_i ec_h0 ec_h1 ec_h2 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7; exact (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.transferLE K ec_h0 (@OAI.NumberTheory.Beal.WindowPrice.System.C K ec_h0 ec_h1 C) (@Subtype (@OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) fun (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) ↦ @OAI.NumberTheory.Beal.WindowPrice.TestPrice.SameTaps K ec_h0 (@OAI.NumberTheory.Beal.ScaledModel.testPrice K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.WindowPrice.System.C K ec_h0 ec_h1 C)) (fun (L : @Subtype (@OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) fun (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) ↦ @OAI.NumberTheory.Beal.WindowPrice.TestPrice.SameTaps K ec_h0 (@OAI.NumberTheory.Beal.ScaledModel.testPrice K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real
    (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.WindowPrice.System.C K ec_h0 ec_h1 C)) ↦ @OAI.NumberTheory.Beal.ScaledModel.testPrice K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Subtype.val (@OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (fun (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) ↦ @OAI.NumberTheory.Beal.WindowPrice.TestPrice.SameTaps K ec_h0 (@OAI.NumberTheory.Beal.ScaledModel.testPrice K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.WindowPrice.System.C K ec_h0 ec_h1 C)) L)) (@OAI.NumberTheory.Beal.WindowPrice.System.C_transfer' K ec_h0 ec_h1 C) (fun (oracle : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 oracle (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r)) (@Pi.finite ec_h5
    (fun (a : ec_h5) ↦ Bool → @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) (@Finite.of_fintype ec_h5 ec_h6) fun (a : ec_h5) ↦ @Pi.finite Bool (fun (a_1 : Bool) ↦ @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) Bool.instFinite fun (a_1 : Bool) ↦ @Finite.of_fintype (@OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) (@OAI.NumberTheory.Beal.Leaf.fin K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a))) (@Pi.instNonempty ec_h5 (fun (a : ec_h5) ↦ Bool → @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4)
    (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) fun (a : ec_h5) ↦ @Pi.instNonempty Bool (fun (a_1 : Bool) ↦ @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) fun (a_1 : Bool) ↦ @OAI.NumberTheory.Beal.Leaf.ne K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) (@Finite.of_fintype ec_h5 ec_h6)) (@OAI.NumberTheory.Beal.Width.Run.base K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@Fintype.card ec_h5 ec_h6)) (@OAI.NumberTheory.Beal.Width.Setup.totalGain K ec_h0 ec_h1 ec_h3 ec_h4 (@OAI.NumberTheory.Beal.Width.Run.H K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r)))) (fun (oracle : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 oracle
    (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r)) (@Pi.finite ec_h5 (fun (a : ec_h5) ↦ Bool → @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) (@Finite.of_fintype ec_h5 ec_h6) fun (a : ec_h5) ↦ @Pi.finite Bool (fun (a_1 : Bool) ↦ @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) Bool.instFinite fun (a_1 : Bool) ↦ @Finite.of_fintype (@OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) (@OAI.NumberTheory.Beal.Leaf.fin K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5
    (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a))) (@Pi.instNonempty ec_h5 (fun (a : ec_h5) ↦ Bool → @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) fun (a : ec_h5) ↦ @Pi.instNonempty Bool (fun (a_1 : Bool) ↦ @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) fun (a_1 : Bool) ↦ @OAI.NumberTheory.Beal.Leaf.ne K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) (@Finite.of_fintype ec_h5 ec_h6)) (@HAdd.hAdd (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5
    (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) (@Finite.of_fintype ec_h5 ec_h6))) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) (@Finite.of_fintype ec_h5 ec_h6))) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) (@Finite.of_fintype ec_h5 ec_h6))) (@instHAdd (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r))
    (@OAI.NumberTheory.Beal.Packet.env K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) (@Finite.of_fintype ec_h5 ec_h6))) (@Multiset.instAdd (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) (@Finite.of_fintype ec_h5 ec_h6))) Real))) (@OAI.NumberTheory.Beal.Width.Run.core K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) (@OAI.NumberTheory.Beal.Width.Run.reserve K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r))) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff.add K ec_h0 (fun (b : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 b (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r)) (@Pi.finite ec_h5 (fun (a : ec_h5) ↦ Bool → @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0
    (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) (@Finite.of_fintype ec_h5 ec_h6) fun (a : ec_h5) ↦ @Pi.finite Bool (fun (a_1 : Bool) ↦ @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) Bool.instFinite fun (a_1 : Bool) ↦ @Finite.of_fintype (@OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) (@OAI.NumberTheory.Beal.Leaf.fin K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a))) (@Pi.instNonempty ec_h5 (fun (a : ec_h5) ↦ Bool → @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) fun
    (a : ec_h5) ↦ @Pi.instNonempty Bool (fun (a_1 : Bool) ↦ @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) fun (a_1 : Bool) ↦ @OAI.NumberTheory.Beal.Leaf.ne K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) (@Finite.of_fintype ec_h5 ec_h6)) (@OAI.NumberTheory.Beal.Width.Run.base K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r)) (fun (b : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@Fintype.card ec_h5 ec_h6)) (@OAI.NumberTheory.Beal.Width.Setup.totalGain K ec_h0 ec_h1 ec_h3 ec_h4 (@OAI.NumberTheory.Beal.Width.Run.H K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r))) (@id (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff K ec_h0 fun (b : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 b
    (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r)) (@Pi.finite ec_h5 (fun (a : ec_h5) ↦ Bool → @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) (@Finite.of_fintype ec_h5 ec_h6) fun (a : ec_h5) ↦ @Pi.finite Bool (fun (a_1 : Bool) ↦ @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) Bool.instFinite fun (a_1 : Bool) ↦ @Finite.of_fintype (@OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) (@OAI.NumberTheory.Beal.Leaf.fin K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5
    (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a))) (@Pi.instNonempty ec_h5 (fun (a : ec_h5) ↦ Bool → @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) fun (a : ec_h5) ↦ @Pi.instNonempty Bool (fun (a_1 : Bool) ↦ @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) fun (a_1 : Bool) ↦ @OAI.NumberTheory.Beal.Leaf.ne K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) (@Finite.of_fintype ec_h5 ec_h6)) (@OAI.NumberTheory.Beal.Width.Run.base K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r)) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff.cost K ec_h0
    (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r)) (@Pi.finite ec_h5 (fun (a : ec_h5) ↦ Bool → @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) (@Finite.of_fintype ec_h5 ec_h6) fun (a : ec_h5) ↦ @Pi.finite Bool (fun (a_1 : Bool) ↦ @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) Bool.instFinite fun (a_1 : Bool) ↦ @Finite.of_fintype (@OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) (@OAI.NumberTheory.Beal.Leaf.fin K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5
    (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a))) (@Pi.instNonempty ec_h5 (fun (a : ec_h5) ↦ Bool → @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) fun (a : ec_h5) ↦ @Pi.instNonempty Bool (fun (a_1 : Bool) ↦ @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) fun (a_1 : Bool) ↦ @OAI.NumberTheory.Beal.Leaf.ne K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) (@Finite.of_fintype ec_h5 ec_h6)) (@OAI.NumberTheory.Beal.Width.Run.base K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r))) (@id (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff K ec_h0 fun
    (b : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@Fintype.card ec_h5 ec_h6)) (@OAI.NumberTheory.Beal.Width.Setup.totalGain K ec_h0 ec_h1 ec_h3 ec_h4 (@OAI.NumberTheory.Beal.Width.Run.H K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r))) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff.const K ec_h0 (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@Fintype.card ec_h5 ec_h6)) (@OAI.NumberTheory.Beal.Width.Setup.totalGain K ec_h0 ec_h1 ec_h3 ec_h4 (@OAI.NumberTheory.Beal.Width.Run.H K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r)))))) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff.cost K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r)) (@Pi.finite ec_h5 (fun (a : ec_h5) ↦ Bool → @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) (@Finite.of_fintype ec_h5 ec_h6) fun (a : ec_h5) ↦ @Pi.finite Bool (fun (a_1 : Bool) ↦ @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0
    (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) Bool.instFinite fun (a_1 : Bool) ↦ @Finite.of_fintype (@OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) (@OAI.NumberTheory.Beal.Leaf.fin K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a))) (@Pi.instNonempty ec_h5 (fun (a : ec_h5) ↦ Bool → @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) fun (a : ec_h5) ↦ @Pi.instNonempty Bool (fun (a_1 : Bool) ↦ @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) fun
    (a_1 : Bool) ↦ @OAI.NumberTheory.Beal.Leaf.ne K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) (@Finite.of_fintype ec_h5 ec_h6)) (@HAdd.hAdd (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) (@Finite.of_fintype ec_h5 ec_h6))) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r)
    (@Finite.of_fintype ec_h5 ec_h6))) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) (@Finite.of_fintype ec_h5 ec_h6))) (@instHAdd (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) (@Finite.of_fintype ec_h5 ec_h6))) (@Multiset.instAdd (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r)
    (@Finite.of_fintype ec_h5 ec_h6))) Real))) (@OAI.NumberTheory.Beal.Width.Run.core K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) (@OAI.NumberTheory.Beal.Width.Run.reserve K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r))) fun (i : @Subtype (@OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) fun (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) ↦ @OAI.NumberTheory.Beal.WindowPrice.TestPrice.SameTaps K ec_h0 (@OAI.NumberTheory.Beal.ScaledModel.testPrice K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.WindowPrice.System.C K ec_h0 ec_h1 C)) ↦ @Subtype.casesOn (@OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (fun (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) ↦ @OAI.NumberTheory.Beal.WindowPrice.TestPrice.SameTaps K ec_h0 (@OAI.NumberTheory.Beal.ScaledModel.testPrice K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C)
    (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.WindowPrice.System.C K ec_h0 ec_h1 C)) (fun (x : @Subtype (@OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) fun (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) ↦ @OAI.NumberTheory.Beal.WindowPrice.TestPrice.SameTaps K ec_h0 (@OAI.NumberTheory.Beal.ScaledModel.testPrice K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.WindowPrice.System.C K ec_h0 ec_h1 C)) ↦ @LE.le Real Real.instLE (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 (@OAI.NumberTheory.Beal.ScaledModel.testPrice K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Subtype.val (@OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (fun (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real
    (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) ↦ @OAI.NumberTheory.Beal.WindowPrice.TestPrice.SameTaps K ec_h0 (@OAI.NumberTheory.Beal.ScaledModel.testPrice K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.WindowPrice.System.C K ec_h0 ec_h1 C)) x)) (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r)) (@Pi.finite ec_h5 (fun (a : ec_h5) ↦ Bool → @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) (@Finite.of_fintype ec_h5 ec_h6) fun (a : ec_h5) ↦ @Pi.finite Bool (fun (a_1 : Bool) ↦ @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) Bool.instFinite fun (a_1 : Bool) ↦ @Finite.of_fintype (@OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0
    (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) (@OAI.NumberTheory.Beal.Leaf.fin K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a))) (@Pi.instNonempty ec_h5 (fun (a : ec_h5) ↦ Bool → @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) fun (a : ec_h5) ↦ @Pi.instNonempty Bool (fun (a_1 : Bool) ↦ @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) fun (a_1 : Bool) ↦ @OAI.NumberTheory.Beal.Leaf.ne K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a))
    (@OAI.NumberTheory.Beal.Packet.env K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) (@Finite.of_fintype ec_h5 ec_h6)) (@OAI.NumberTheory.Beal.Width.Run.base K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@Fintype.card ec_h5 ec_h6)) (@OAI.NumberTheory.Beal.Width.Setup.totalGain K ec_h0 ec_h1 ec_h3 ec_h4 (@OAI.NumberTheory.Beal.Width.Run.H K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r)))) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 (@OAI.NumberTheory.Beal.ScaledModel.testPrice K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Subtype.val (@OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (fun (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) ↦ @OAI.NumberTheory.Beal.WindowPrice.TestPrice.SameTaps K ec_h0 (@OAI.NumberTheory.Beal.ScaledModel.testPrice K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.WindowPrice.System.C K ec_h0 ec_h1 C)) x))
    (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r)) (@Pi.finite ec_h5 (fun (a : ec_h5) ↦ Bool → @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) (@Finite.of_fintype ec_h5 ec_h6) fun (a : ec_h5) ↦ @Pi.finite Bool (fun (a_1 : Bool) ↦ @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) Bool.instFinite fun (a_1 : Bool) ↦ @Finite.of_fintype (@OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) (@OAI.NumberTheory.Beal.Leaf.fin K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5
    (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a))) (@Pi.instNonempty ec_h5 (fun (a : ec_h5) ↦ Bool → @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) fun (a : ec_h5) ↦ @Pi.instNonempty Bool (fun (a_1 : Bool) ↦ @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) fun (a_1 : Bool) ↦ @OAI.NumberTheory.Beal.Leaf.ne K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) (@Finite.of_fintype ec_h5 ec_h6)) (@HAdd.hAdd (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5
    (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) (@Finite.of_fintype ec_h5 ec_h6))) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) (@Finite.of_fintype ec_h5 ec_h6))) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) (@Finite.of_fintype ec_h5 ec_h6))) (@instHAdd (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r))
    (@OAI.NumberTheory.Beal.Packet.env K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) (@Finite.of_fintype ec_h5 ec_h6))) (@Multiset.instAdd (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) (@Finite.of_fintype ec_h5 ec_h6))) Real))) (@OAI.NumberTheory.Beal.Width.Run.core K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) (@OAI.NumberTheory.Beal.Width.Run.reserve K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r)))) i fun (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (hL : @OAI.NumberTheory.Beal.WindowPrice.TestPrice.SameTaps K ec_h0 (@OAI.NumberTheory.Beal.ScaledModel.testPrice K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.WindowPrice.System.C K ec_h0 ec_h1 C)) ↦ @OAI.NumberTheory.Beal.WindowPrice.Unbill.le (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1
    (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 (@OAI.NumberTheory.Beal.ScaledModel.testPrice K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r)) (@Pi.finite ec_h5 (fun (a : ec_h5) ↦ Bool → @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) (@Finite.of_fintype ec_h5 ec_h6) fun (a : ec_h5) ↦ @Pi.finite Bool (fun (a_1 : Bool) ↦ @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) Bool.instFinite fun
    (a_1 : Bool) ↦ @Finite.of_fintype (@OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) (@OAI.NumberTheory.Beal.Leaf.fin K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a))) (@Pi.instNonempty ec_h5 (fun (a : ec_h5) ↦ Bool → @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) fun (a : ec_h5) ↦ @Pi.instNonempty Bool (fun (a_1 : Bool) ↦ @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) fun (a_1 : Bool) ↦ @OAI.NumberTheory.Beal.Leaf.ne K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0
    (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) (@Finite.of_fintype ec_h5 ec_h6)) (@OAI.NumberTheory.Beal.Width.Run.base K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@Fintype.card ec_h5 ec_h6)) (@OAI.NumberTheory.Beal.Width.Setup.totalGain K ec_h0 ec_h1 ec_h3 ec_h4 (@OAI.NumberTheory.Beal.Width.Run.H K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r)))) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 (@OAI.NumberTheory.Beal.ScaledModel.testPrice K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r)) (@Pi.finite ec_h5 (fun (a : ec_h5) ↦ Bool → @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a))
    (@Finite.of_fintype ec_h5 ec_h6) fun (a : ec_h5) ↦ @Pi.finite Bool (fun (a_1 : Bool) ↦ @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) Bool.instFinite fun (a_1 : Bool) ↦ @Finite.of_fintype (@OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) (@OAI.NumberTheory.Beal.Leaf.fin K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a))) (@Pi.instNonempty ec_h5 (fun (a : ec_h5) ↦ Bool → @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) fun (a : ec_h5) ↦ @Pi.instNonempty Bool (fun (a_1 : Bool) ↦ @OAI.NumberTheory.Beal.Leaf.α K ec_h0
    (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) fun (a_1 : Bool) ↦ @OAI.NumberTheory.Beal.Leaf.ne K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) (@Finite.of_fintype ec_h5 ec_h6)) (@HAdd.hAdd (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) (@Finite.of_fintype ec_h5 ec_h6))) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5
    (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) (@Finite.of_fintype ec_h5 ec_h6))) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) (@Finite.of_fintype ec_h5 ec_h6))) (@instHAdd (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) (@Finite.of_fintype ec_h5 ec_h6))) (@Multiset.instAdd (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5
    (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) (@Finite.of_fintype ec_h5 ec_h6))) Real))) (@OAI.NumberTheory.Beal.Width.Run.core K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) (@OAI.NumberTheory.Beal.Width.Run.reserve K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r))) (@HAdd.hAdd (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real
    (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@instHAdd (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@AddCommMagma.toAdd (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@AddCommSemigroup.toAddCommMagma (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L))
    (@AddCommMonoid.toAddCommSemigroup (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@AddCommGroup.toAddCommMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L))))))) (@OAI.NumberTheory.Beal.ProbeCalculus.Read.cost (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0)
    (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ @OAI.NumberTheory.Beal.Packet.Assign K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r)) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ @OAI.NumberTheory.Beal.Packet.env K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) (@Finite.of_fintype ec_h5 ec_h6)) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ @Pi.finite ec_h5 (fun (a : ec_h5) ↦ Bool → @OAI.NumberTheory.Beal.Leaf.α K ec_h0
    (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) (@Finite.of_fintype ec_h5 ec_h6) fun (a : ec_h5) ↦ @Pi.finite Bool (fun (a_1 : Bool) ↦ @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) Bool.instFinite fun (a_1 : Bool) ↦ @Finite.of_fintype (@OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) (@OAI.NumberTheory.Beal.Leaf.fin K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a))) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ @Pi.instNonempty ec_h5
    (fun (a : ec_h5) ↦ Bool → @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) fun (a : ec_h5) ↦ @Pi.instNonempty Bool (fun (a_1 : Bool) ↦ @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) fun (a_1 : Bool) ↦ @OAI.NumberTheory.Beal.Leaf.ne K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) (@OAI.NumberTheory.Beal.WindowPrice.Test.read K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5
    (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) (@Finite.of_fintype ec_h5 ec_h6)) (@Pi.finite ec_h5 (fun (a : ec_h5) ↦ Bool → @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) (@Finite.of_fintype ec_h5 ec_h6) fun (a : ec_h5) ↦ @Pi.finite Bool (fun (a_1 : Bool) ↦ @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) Bool.instFinite fun (a_1 : Bool) ↦ @Finite.of_fintype (@OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) (@OAI.NumberTheory.Beal.Leaf.fin K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)))
    (@Pi.instNonempty ec_h5 (fun (a : ec_h5) ↦ Bool → @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) fun (a : ec_h5) ↦ @Pi.instNonempty Bool (fun (a_1 : Bool) ↦ @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) fun (a_1 : Bool) ↦ @OAI.NumberTheory.Beal.Leaf.ne K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) (@OAI.NumberTheory.Beal.Width.Run.base K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r))) (@DFunLike.coe (@LinearMap Real Real Real.semiring Real.semiring (@RingHom.id Real (@Semiring.toNonAssocSemiring Real Real.semiring)) Real (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1
    (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) Real.instAddCommMonoid (@AddCommGroup.toAddCommMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L))) (@Semiring.toModule Real Real.semiring) (@OAI.NumberTheory.Beal.Asymptotic.instModuleReal (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L))) Real (fun (x : Real) ↦ @OAI.NumberTheory.Beal.Asymptotic
    (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@LinearMap.instFunLike Real Real Real (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) Real.semiring Real.semiring Real.instAddCommMonoid (@AddCommGroup.toAddCommMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0)
    (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L))) (@Semiring.toModule Real Real.semiring) (@OAI.NumberTheory.Beal.Asymptotic.instModuleReal (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@RingHom.id Real (@Semiring.toNonAssocSemiring Real Real.semiring))) (@OAI.NumberTheory.Beal.Asymptotic.const (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@Fintype.card ec_h5 ec_h6)) (@OAI.NumberTheory.Beal.Width.Setup.totalGain K ec_h0 ec_h1 ec_h3 ec_h4 (@OAI.NumberTheory.Beal.Width.Run.H K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r))))) (@OAI.NumberTheory.Beal.ProbeCalculus.Read.cost
    (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ @OAI.NumberTheory.Beal.Packet.Assign K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r)) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ @OAI.NumberTheory.Beal.Packet.env K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) (@Finite.of_fintype ec_h5 ec_h6)) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C)
    (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ @Pi.finite ec_h5 (fun (a : ec_h5) ↦ Bool → @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) (@Finite.of_fintype ec_h5 ec_h6) fun (a : ec_h5) ↦ @Pi.finite Bool (fun (a_1 : Bool) ↦ @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) Bool.instFinite fun (a_1 : Bool) ↦ @Finite.of_fintype (@OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) (@OAI.NumberTheory.Beal.Leaf.fin K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a))) (fun
    (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ @Pi.instNonempty ec_h5 (fun (a : ec_h5) ↦ Bool → @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) fun (a : ec_h5) ↦ @Pi.instNonempty Bool (fun (a_1 : Bool) ↦ @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) fun (a_1 : Bool) ↦ @OAI.NumberTheory.Beal.Leaf.ne K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) (@OAI.NumberTheory.Beal.WindowPrice.Test.read K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5
    (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) (@Finite.of_fintype ec_h5 ec_h6)) (@Pi.finite ec_h5 (fun (a : ec_h5) ↦ Bool → @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) (@Finite.of_fintype ec_h5 ec_h6) fun (a : ec_h5) ↦ @Pi.finite Bool (fun (a_1 : Bool) ↦ @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) Bool.instFinite fun (a_1 : Bool) ↦ @Finite.of_fintype (@OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) (@OAI.NumberTheory.Beal.Leaf.fin K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4)
    (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a))) (@Pi.instNonempty ec_h5 (fun (a : ec_h5) ↦ Bool → @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) fun (a : ec_h5) ↦ @Pi.instNonempty Bool (fun (a_1 : Bool) ↦ @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) fun (a_1 : Bool) ↦ @OAI.NumberTheory.Beal.Leaf.ne K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) (@HAdd.hAdd (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r))
    (@OAI.NumberTheory.Beal.Packet.env K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) (@Finite.of_fintype ec_h5 ec_h6))) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) (@Finite.of_fintype ec_h5 ec_h6))) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) (@Finite.of_fintype ec_h5 ec_h6))) (@instHAdd (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0
    (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) (@Finite.of_fintype ec_h5 ec_h6))) (@Multiset.instAdd (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) (@Finite.of_fintype ec_h5 ec_h6))) Real))) (@OAI.NumberTheory.Beal.Width.Run.core K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) (@OAI.NumberTheory.Beal.Width.Run.reserve K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r)))) (@OAI.NumberTheory.Beal.WindowPrice.Unbill.add (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 (@OAI.NumberTheory.Beal.ScaledModel.testPrice K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real
    (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r)) (@Pi.finite ec_h5 (fun (a : ec_h5) ↦ Bool → @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) (@Finite.of_fintype ec_h5 ec_h6) fun (a : ec_h5) ↦ @Pi.finite Bool (fun (a_1 : Bool) ↦ @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) Bool.instFinite fun (a_1 : Bool) ↦ @Finite.of_fintype (@OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) (@OAI.NumberTheory.Beal.Leaf.fin K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0
    (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a))) (@Pi.instNonempty ec_h5 (fun (a : ec_h5) ↦ Bool → @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) fun (a : ec_h5) ↦ @Pi.instNonempty Bool (fun (a_1 : Bool) ↦ @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) fun (a_1 : Bool) ↦ @OAI.NumberTheory.Beal.Leaf.ne K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) (@Finite.of_fintype ec_h5 ec_h6)) (@OAI.NumberTheory.Beal.Width.Run.base K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r))
    (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@Fintype.card ec_h5 ec_h6)) (@OAI.NumberTheory.Beal.Width.Setup.totalGain K ec_h0 ec_h1 ec_h3 ec_h4 (@OAI.NumberTheory.Beal.Width.Run.H K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r))) (@OAI.NumberTheory.Beal.ProbeCalculus.Read.cost (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ @OAI.NumberTheory.Beal.Packet.Assign K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r)) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ @OAI.NumberTheory.Beal.Packet.env K ec_h0
    (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) (@Finite.of_fintype ec_h5 ec_h6)) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ @Pi.finite ec_h5 (fun (a : ec_h5) ↦ Bool → @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) (@Finite.of_fintype ec_h5 ec_h6) fun (a : ec_h5) ↦ @Pi.finite Bool (fun (a_1 : Bool) ↦ @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) Bool.instFinite fun (a_1 : Bool) ↦ @Finite.of_fintype (@OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) (@OAI.NumberTheory.Beal.Leaf.fin K ec_h0
    (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a))) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ @Pi.instNonempty ec_h5 (fun (a : ec_h5) ↦ Bool → @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) fun (a : ec_h5) ↦ @Pi.instNonempty Bool (fun (a_1 : Bool) ↦ @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) fun (a_1 : Bool) ↦ @OAI.NumberTheory.Beal.Leaf.ne K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a))
    (@OAI.NumberTheory.Beal.WindowPrice.Test.read K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) (@Finite.of_fintype ec_h5 ec_h6)) (@Pi.finite ec_h5 (fun (a : ec_h5) ↦ Bool → @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) (@Finite.of_fintype ec_h5 ec_h6) fun (a : ec_h5) ↦ @Pi.finite Bool (fun (a_1 : Bool) ↦ @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) Bool.instFinite fun (a_1 : Bool) ↦ @Finite.of_fintype (@OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4)
    (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) (@OAI.NumberTheory.Beal.Leaf.fin K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a))) (@Pi.instNonempty ec_h5 (fun (a : ec_h5) ↦ Bool → @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) fun (a : ec_h5) ↦ @Pi.instNonempty Bool (fun (a_1 : Bool) ↦ @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) fun (a_1 : Bool) ↦ @OAI.NumberTheory.Beal.Leaf.ne K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a))
    (@OAI.NumberTheory.Beal.Width.Run.base K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r))) (@DFunLike.coe (@LinearMap Real Real Real.semiring Real.semiring (@RingHom.id Real (@Semiring.toNonAssocSemiring Real Real.semiring)) Real (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) Real.instAddCommMonoid (@AddCommGroup.toAddCommMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)))
    (@Semiring.toModule Real Real.semiring) (@OAI.NumberTheory.Beal.Asymptotic.instModuleReal (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L))) Real (fun (x : Real) ↦ @OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@LinearMap.instFunLike Real Real Real (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) Real.semiring Real.semiring Real.instAddCommMonoid (@AddCommGroup.toAddCommMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1
    (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L))) (@Semiring.toModule Real Real.semiring) (@OAI.NumberTheory.Beal.Asymptotic.instModuleReal (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@RingHom.id Real (@Semiring.toNonAssocSemiring Real Real.semiring))) (@OAI.NumberTheory.Beal.Asymptotic.const (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)
    (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@Fintype.card ec_h5 ec_h6)) (@OAI.NumberTheory.Beal.Width.Setup.totalGain K ec_h0 ec_h1 ec_h3 ec_h4 (@OAI.NumberTheory.Beal.Width.Run.H K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r)))) (@OAI.NumberTheory.Beal.ScaledModel.const_testPrice K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L (@OAI.NumberTheory.Beal.Profiles.laws ec_h2 K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r)) (@Pi.finite ec_h5 (fun (a : ec_h5) ↦ Bool → @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) (@Finite.of_fintype ec_h5 ec_h6) fun (a : ec_h5) ↦ @Pi.finite Bool (fun (a_1 : Bool) ↦ @OAI.NumberTheory.Beal.Leaf.α K ec_h0
    (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) Bool.instFinite fun (a_1 : Bool) ↦ @Finite.of_fintype (@OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) (@OAI.NumberTheory.Beal.Leaf.fin K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a))) (@Pi.instNonempty ec_h5 (fun (a : ec_h5) ↦ Bool → @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) fun (a : ec_h5) ↦ @Pi.instNonempty Bool (fun (a_1 : Bool) ↦ @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0
    (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) fun (a_1 : Bool) ↦ @OAI.NumberTheory.Beal.Leaf.ne K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.old K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) (@Finite.of_fintype ec_h5 ec_h6)) (@OAI.NumberTheory.Beal.Width.Run.base K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r)) (@OAI.NumberTheory.Beal.WindowPrice.Unbill.refl (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@Fintype.card ec_h5 ec_h6)) (@OAI.NumberTheory.Beal.Width.Setup.totalGain K ec_h0 ec_h1 ec_h3 ec_h4 (@OAI.NumberTheory.Beal.Width.Run.H K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r)))))
    (@OAI.NumberTheory.Beal.ScaledModel.const_testPrice K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L (@OAI.NumberTheory.Beal.Profiles.laws ec_h2 K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r)) (@Pi.finite ec_h5 (fun (a : ec_h5) ↦ Bool → @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) (@Finite.of_fintype ec_h5 ec_h6) fun (a : ec_h5) ↦ @Pi.finite Bool (fun (a_1 : Bool) ↦ @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) Bool.instFinite fun (a_1 : Bool) ↦ @Finite.of_fintype (@OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4)
    (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) (@OAI.NumberTheory.Beal.Leaf.fin K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a))) (@Pi.instNonempty ec_h5 (fun (a : ec_h5) ↦ Bool → @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) fun (a : ec_h5) ↦ @Pi.instNonempty Bool (fun (a_1 : Bool) ↦ @OAI.NumberTheory.Beal.Leaf.α K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a)) fun (a_1 : Bool) ↦ @OAI.NumberTheory.Beal.Leaf.ne K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) a))
    (@OAI.NumberTheory.Beal.Packet.env K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) (@Finite.of_fintype ec_h5 ec_h6)) (@HAdd.hAdd (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) (@Finite.of_fintype ec_h5 ec_h6))) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) (@Finite.of_fintype ec_h5 ec_h6))) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0
    (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) (@Finite.of_fintype ec_h5 ec_h6))) (@instHAdd (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) (@Finite.of_fintype ec_h5 ec_h6))) (@Multiset.instAdd (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 (@OAI.NumberTheory.Beal.Width.Setup.q K ec_h0 ec_h1 ec_h3 ec_h4) ec_h5 (@OAI.NumberTheory.Beal.Width.Run.large K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) (@Finite.of_fintype ec_h5 ec_h6))) Real))) (@OAI.NumberTheory.Beal.Width.Run.core K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r) (@OAI.NumberTheory.Beal.Width.Run.reserve K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r))) (@OAI.NumberTheory.Beal.Width.Run.step K ec_h0 ec_h1 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 r (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) L
    (@OAI.NumberTheory.Beal.Profiles.laws ec_h2 K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (sat L fun {X : Type} [inst : Finite X] [inst_1 : Nonempty X] {A : OAI.NumberTheory.Beal.Cone.Env X} {t : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A} ↦ @hL X inst inst_1 A t))))
  reserve := reserve C

/-! ### Slices -/

namespace Slices
open scoped Kronecker

variable {J : Type} [Fintype J]
variable (P : Packet K q (A × J))

theorem markers (s : A → Multiset (Slot K)) (top : ℝ) :
    (P.markers (fun a => s a.1) top).pull (iso P).local =
      ∑ j, ((P.slice j).markers s top).pull (proj P j) := by
  simp only [Packet.markers, Fintype.sum_prod_type_right, Packet.marker,
    map_sum, map_multiset_sum, Multiset.map_map]
  simp only [Function.comp_def, map_sum, Test.win, Test.pull_run]
  rfl

omit [NumberField K] in
theorem taps [DecidableEq J] (B : Matrix A A (𝓞 K)) (h : A → ℝ) (m : ℕ) :
    (P.taps (B ⊗ₖ 1) (fun a => h a.1) m).pull (iso P).local =
      ∑ j, ((P.slice j).taps B h m).pull (proj P j) := by
  simp only [Packet.taps, Fintype.sum_prod_type_right, Packet.tap,
    map_sum, Test.tap, Test.pull_run, Cmd.pull]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun i _ => congrArg (fun t => Test.run (.tap t) (h a))
      (Tap.ext rfl (funext fun x => ?_) rfl)
  simp only [Tap.pull_x, Packet.rowTap, Function.comp_apply, Packet.row,
    Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rfl

end Slices

/-- Width API from Segre saturation in matching cold labs. -/
theorem of_saturated_q852_oai [Profiles] (C : WindowPrice.System K)
    (sat : ∀ L : ScaledModel C.v₀ 0, L.testPrice.SameTaps C.C → Segre.Saturated L.series) :
    API C.C.cost where
  slice P s top B h :=
    Slices.price_q852 P C (by simp only [map_add, Slices.markers, Slices.taps,
      Finset.sum_add_distrib])
  slice_reserve P s top B h H m := by
    apply Slices.price_q852 P C
    simp only [map_add, Slices.markers, Slices.taps, Finset.sum_add_distrib]
    rw [Slices.taps P B (fun _ => H)]
  reserve := reserve C
  eventual := (pricing C sat).eventual

end OAI.NumberTheory.Beal.Width
end
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Width.of_saturated_q852_oai := @OAI.NumberTheory.Beal.Width.of_saturated_q852_oai
