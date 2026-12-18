-- Prove2me | solution 1 for OAI.NumberTheory.Beal.SpectralBound.source_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:57:08.734194+00:00
-- url     : https://prove2.me/submissions/887fe4f3-af31-4045-ba8b-143cdc0da56d

import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.FiniteSupport.Basic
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
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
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
import Mathlib.Data.Multiset.Fintype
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
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.WithTop
import Definitions.hex_02.hex_b5.Def_OAIQ852BL010
import Theorems.hex_de.hex_b6.Thm_OAI_NumberTheory_Beal_Band_lid_zero_q852
import Theorems.hex_6d.hex_25.Thm_OAI_NumberTheory_Beal_Calibration_State_denom_pos_q852
import Theorems.hex_af.hex_38.Thm_OAI_NumberTheory_Beal_Calibration_State_marks_pure_q852
import Theorems.hex_0a.hex_b6.Thm_OAI_NumberTheory_Beal_Calibration_State_oldMarks_pure_q852
import Theorems.hex_aa.hex_bc.Thm_OAI_NumberTheory_Beal_Calibration_State_reserve_taps_q852
import Theorems.hex_e0.hex_c6.Thm_OAI_NumberTheory_Beal_Calibration_State_taps_taps_q852
import Theorems.hex_e5.hex_f2.Thm_OAI_NumberTheory_Beal_ProbeCalculus_Read_cost_decouple_q852
import Theorems.hex_08.hex_80.Thm_OAI_NumberTheory_Beal_ProbeCalculus_World_HasTapMod_sub_q852
import Theorems.hex_40.hex_77.Thm_OAI_NumberTheory_Beal_ProbeCalculus_World_sees_finset_sup_q852
import Theorems.hex_91.hex_7e.Thm_OAI_NumberTheory_Beal_ProbeCalculus_World_sees_left_q852
import Theorems.hex_fd.hex_a8.Thm_OAI_NumberTheory_Beal_ProbeCalculus_World_sees_right_q852
import Theorems.hex_ec.hex_bc.Thm_OAI_NumberTheory_Beal_WindowPrice_System_C_transfer_q852
import Theorems.hex_f9.hex_8f.Thm_OAI_NumberTheory_Beal_WindowPrice_Test_Taps_fee_q852
import Theorems.hex_35.hex_3a.Thm_OAI_NumberTheory_Beal_WindowPrice_Test_Taps_pure_q852

section
-- module Solutions.OAIQ852BL.Beal_Angle
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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

end Angle
end OAI.NumberTheory.Beal
end
end
end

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

theorem width_pos : 0 < I.width := sub_pos.mpr (one_div_lt_one_div_of_lt I.pos I.lt)

end Band
end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Arith_Place_Value
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Emb.place_abv _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_ringEquivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivComplex_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_equivComplex _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap_real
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

namespace Place

variable (v : Place K)

open Filter

lemma eventually_log (x : K) :
    ∀ᶠ v : Place K in cofinite, Real.log (v.abv x) = 0 := by
  by_cases hx : x = 0
  · simp [hx]
  filter_upwards [eventually_one hx] with v hv
  rw [hv, Real.log_one]

end Place

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_WindowPrice_Test
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ScaledModel.countablyIncomplete _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.leaf_hi _root_.OAI.NumberTheory.Beal.Angle.leaf_lo _root_.OAI.NumberTheory.Beal.Calibration.State.scale_ask _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.Chart.len _root_.OAI.NumberTheory.Beal.Jets.freq_zero _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.exact_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.unitDet_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.logBand_hi _root_.OAI.NumberTheory.Beal.NeutralSubstitution.logBand_lo _root_.OAI.NumberTheory.Beal.Packet.markers_zero _root_.OAI.NumberTheory.Beal.Packet.scale_marker _root_.OAI.NumberTheory.Beal.Packet.scale_markers _root_.OAI.NumberTheory.Beal.Packet.scale_tap _root_.OAI.NumberTheory.Beal.Packet.scale_taps _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.cost_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.mk_rep _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_mk _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.cost_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.sees_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.sees_sup _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.cp_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.cp_one _root_.OAI.NumberTheory.Beal.ScaledModel.cp_zero _root_.OAI.NumberTheory.Beal.ScaledModel.red_emb _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.Sensor.bandAt_scale _root_.OAI.NumberTheory.Beal.Sensor.bandAt_zero _root_.OAI.NumberTheory.Beal.Sensor.prob_scale _root_.OAI.NumberTheory.Beal.Sensor.ratio_bandAt _root_.OAI.NumberTheory.Beal.Sensor.ratio_scale _root_.OAI.NumberTheory.Beal.Weighted.mem_overPrimes _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.strip _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.off_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.page_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.start_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.tap_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.top_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.weight_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.win_scale _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pure_strip _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.strip_run _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.abv_comap _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.valToReal_exp _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.valToReal_one _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.valToReal_zero _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.abv_comap _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.abv_ofHom _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Beal.Jets.Fontaine.v_abv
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

variable {t}

theorem Pure.covered (ht : t.Pure) (s : Finset (FinPlace K)) : t.Covered s := by
  intro w D h hmem v _
  simp [(ht w D h hmem).1]

end Test

end OAI.NumberTheory.Beal.WindowPrice
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Calibration_StateIdentities
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Calibration.State.X_splice _root_.OAI.NumberTheory.Beal.Calibration.State.Z_splice _root_.OAI.NumberTheory.Beal.Calibration.State.scale_ask _root_.OAI.NumberTheory.Beal.Calibration.State.splice_splice _root_.OAI.NumberTheory.Beal.Calibration.Tree.Frame.slots_erase _root_.OAI.NumberTheory.Beal.Jets.Chart.len _root_.OAI.NumberTheory.Beal.NeutralSubstitution.logBand_hi _root_.OAI.NumberTheory.Beal.NeutralSubstitution.logBand_lo _root_.OAI.NumberTheory.Beal.Packet.markers_zero _root_.OAI.NumberTheory.Beal.Packet.scale_marker _root_.OAI.NumberTheory.Beal.Packet.scale_markers _root_.OAI.NumberTheory.Beal.Sensor.bandAt_scale _root_.OAI.NumberTheory.Beal.Sensor.bandAt_zero _root_.OAI.NumberTheory.Beal.Sensor.prob_scale _root_.OAI.NumberTheory.Beal.Sensor.ratio_bandAt _root_.OAI.NumberTheory.Beal.Sensor.ratio_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Calibration
open WindowPrice Spectral
open Real NumberField
open scoped Kronecker Classical BigOperators

variable {K : Type} [Field K] [NumberField K]

theorem sum_currentSlots (s : Input K) (D : Band)
    {M : Type*} [AddCommMonoid M] (f : Letter s.m → Slot K → M) :
    ∑ i, ((currentSlots s D i).map (f i)).sum =
      ∑ τ : Gal(K/ℚ), f (.inl (.inl (s.slot τ))) ⟨τ,D⟩ := by
  simp only [currentSlots, Multiset.map_map]
  change ∑ i, ∑ τ ∈ Finset.univ.filter (fun τ => i = Sum.inl (.inl (s.slot τ))),
    f i ⟨τ,D⟩ = _
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

namespace State

variable {s : Input K} {q : ℕ} {A : Type} [Fintype A] (S : State s q A)

theorem newMarks_eq_sum :
    S.newMarks = ∑ x : A, ∑ τ : Gal(K/ℚ),
      S.P.marker (x, .inl (.inl (s.slot τ))) ⟨τ,S.band⟩ S.top := by
  unfold newMarks Packet.markers
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun x _ =>
    sum_currentSlots s S.band (fun i z => S.P.marker (x,i) z S.top)

end State
end OAI.NumberTheory.Beal.Calibration
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_WindowPrice_TestPrice
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Price oracles

The price of a test is a single number. Note: although tests add, their price
is emphatically *not* additive. One pays a marginal cost.

`TestPrice.Transfer` packages transfer of affine inequalities: if they hold for
certain oracles (typically obtained by evaluating in individual laboratories),
they hold for this oracle too. It lets us hide averaging.
-/

section
noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice
open Cone

namespace TestPrice
variable {K : Type} [Field K] {b b' : TestPrice K}

variable {f g : TestPrice K → ℝ}

theorem Aff.neg (hf : Aff f) : Aff (fun b => -f b) := by
  simpa only [neg_one_mul] using hf.const_mul (-1)

theorem Aff.sub (hf : Aff f) (hg : Aff g) : Aff (fun b => f b - g b) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem Aff.mul_const (hf : Aff f) (c : ℝ) : Aff (fun b => f b * c) := by
  simpa only [mul_comm c] using hf.const_mul c

theorem Aff.div_const (hf : Aff f) (c : ℝ) : Aff (fun b => f b / c) := by
  simpa only [div_eq_mul_inv] using hf.mul_const c⁻¹

end TestPrice
end OAI.NumberTheory.Beal.WindowPrice
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Calibration_Calibrated
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Calibration
open WindowPrice Spectral
open NumberField OAI.NumberTheory.Transcendence.Arith Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {s : Input K}

namespace State

variable {q : ℕ} {A : Type} [Fintype A] (S : State s q A)

-- q852 port: named copy of Lean's auxiliary `cost._proof_3` (the carver cannot track `_proof_N` references)
theorem _root_.OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_3 :
    ∀ {K : Type} [inst : Field.{0} K] [inst_1 : @NumberField.{0} K inst]
      {s : @OAI.NumberTheory.Beal.Spectral.Input K inst inst_1} {q : Nat} {A : Type}
      (S : @OAI.NumberTheory.Beal.Calibration.State K inst inst_1 s q A),
      Nonempty.{1}
        ((a :
            Prod.{0, 0} A
              (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K inst inst_1 s))) →
          Bool →
            @OAI.NumberTheory.Beal.Leaf.α K inst q
              (@OAI.NumberTheory.Beal.Packet.leaf K inst q
                (Prod.{0, 0} A
                  (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K inst inst_1 s)))
                (@OAI.NumberTheory.Beal.Calibration.State.P K inst inst_1 s q A S) a)) := by
  intros; first | exact inferInstance | exact le_rfl

-- q852 port: named copy of Lean's auxiliary `cost._proof_2` (the carver cannot track `_proof_N` references)
theorem _root_.OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_2 :
    ∀ {K : Type} [inst : Field.{0} K] [inst_1 : @NumberField.{0} K inst]
      {s : @OAI.NumberTheory.Beal.Spectral.Input K inst inst_1} {q : Nat} {A : Type} [Fintype.{0} A]
      (S : @OAI.NumberTheory.Beal.Calibration.State K inst inst_1 s q A),
      Finite.{1}
        ((a :
            Prod.{0, 0} A
              (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K inst inst_1 s))) →
          Bool →
            @OAI.NumberTheory.Beal.Leaf.α K inst q
              (@OAI.NumberTheory.Beal.Packet.leaf K inst q
                (Prod.{0, 0} A
                  (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K inst inst_1 s)))
                (@OAI.NumberTheory.Beal.Calibration.State.P K inst inst_1 s q A S) a)) := by
  intros; first | exact inferInstance | exact le_rfl

-- q852 port: named copy of Lean's auxiliary `cost._proof_1` (the carver cannot track `_proof_N` references)
theorem _root_.OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_1 :
    ∀ {K : Type} [inst : Field.{0} K] [inst_1 : @NumberField.{0} K inst]
      {s : @OAI.NumberTheory.Beal.Spectral.Input K inst inst_1} {A : Type} [Fintype.{0} A],
      Finite.{1}
        (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K inst inst_1 s))) := by
  intros; first | exact inferInstance | exact le_rfl

end State

end OAI.NumberTheory.Beal.Calibration
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Calibration_MoveBounds
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Beal.ScaledModel.countablyIncomplete _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Calibration
open Matrix NumberField Real
open Spectral OAI.NumberTheory.Transcendence.Arith

variable {K : Type} [Field K] [NumberField K] {m : ℕ}

open Filter Module

variable (s : Input K) (U t : ℝ) (v : FinPlace K) (T : Trans s)

lemma cipherFlag_unit : IsUnit (cipherFlag s v) := by
  rw [isUnit_iff_isUnit_det, cipherFlag_det]
  exact isUnit_one

end OAI.NumberTheory.Beal.Calibration
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Packet_Laws
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
open NumberField
open scoped BigOperators

namespace OAI.NumberTheory.Beal
open Cone WindowPrice

namespace Angle
variable (g : Angle) (D : Band)

lemma leaf_len_le : (g.leaf D).len ≤ D.len + 3 * g.η := by
  have l : 0 < (1 - g.η) / 2 := by linarith [g.small]
  have h : 0 < (1 + g.η) / 2 := by linarith [g.pos]
  rw [Band.len, leaf_hi, leaf_lo, mul_div_mul_comm, Real.log_mul (div_pos h l).ne'
    (div_pos D.hi_pos D.pos).ne', Band.len, add_comm, add_le_add_iff_left]
  apply (Real.log_le_sub_one_of_pos (div_pos h l)).trans
  rw [sub_le_iff_le_add, div_le_iff₀ l]
  nlinarith [g.small, g.pos]

end Angle

end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Calibration_StateBounds
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Calibration.State
open WindowPrice Spectral
open Real NumberField
open scoped Kronecker Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {s : Input K} {q : ℕ} {A : Type}
variable [Fintype A] (S : State s q A)

theorem oldMarks_eq_sum :
    S.oldMarks =
      ∑ x : A, ∑ z : S.old x, ∑ i : Letter s.m, S.P.marker (x,i) z S.top := by
  unfold oldMarks Packet.markers
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => congrArg Multiset.sum
    (Multiset.map_univ (S.old x) (fun z => S.P.marker (x,i) z S.top)).symm

/-- Change normalization. -/
theorem sum_eq_denom (f : A → ℝ) :
    (∑ x, S.P.angle.ω * q * f x) = S.denom * 𝔼 x, f x := by
  rw [← Finset.mul_sum, ← Fintype.card_mul_expect, ← mul_assoc]
  rfl

end OAI.NumberTheory.Beal.Calibration.State
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Calibration_Primed
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Beal.ScaledModel.countablyIncomplete _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Calibration.State.X_splice _root_.OAI.NumberTheory.Beal.Calibration.State.Z_splice _root_.OAI.NumberTheory.Beal.Calibration.State.splice_splice _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.freq_zero _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.exact_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.unitDet_std _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.cp_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.cp_one _root_.OAI.NumberTheory.Beal.ScaledModel.cp_zero _root_.OAI.NumberTheory.Beal.ScaledModel.red_emb _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.Weighted.mem_overPrimes _root_.OAI.NumberTheory.Beal.Width.Family.packet_angle _root_.OAI.NumberTheory.Beal.Width.Family.packet_leaf _root_.OAI.NumberTheory.Beal.Width.Family.packet_stage _root_.OAI.NumberTheory.Beal.Width.widen_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Calibration

open WindowPrice Spectral Matrix NumberField OAI.NumberTheory.Transcendence.Arith
open scoped Kronecker Classical BigOperators

variable {K : Type} [Field K] [NumberField K]

section Forms

variable (s : Input K) {M : Type*} [AddCommGroup M]

theorem cipher_mulVec (x : Coord s.m → 𝓞 K) :
    cipher s *ᵥ x = Sum.elim (cipherVal s x) (fun i => x (.inr i)) := by
  rw [cipher, fromBlocks_mulVec, one_mulVec, one_mulVec, zero_mulVec, zero_add, neg_mulVec,
    ← sub_eq_add_neg]
  rfl

theorem cipherFlag_mulVec (v : FinPlace K) (x : Coord s.m → 𝓞 K) :
    cipherFlag s v *ᵥ x = Sum.elim (cipherVal s x) (flagVal s v x) := by
  rw [cipherFlag, fromBlocks_mulVec, one_mulVec, zero_mulVec, zero_add, neg_mulVec,
    ← sub_eq_add_neg]
  refine congrArg (Sum.elim (cipherVal s x)) (funext fun i => ?_)
  simp [mulVec, dotProduct, flagVal]

end Forms

namespace State

variable {s : Input K} {q : ℕ} {A : Type} [Fintype A] (S : State s q A)

theorem row_eq_resp (a : Act K s.m) (j : A × Fin q) (x : S.P.Assign) (i : Letter s.m) :
    S.P.row ((S.B ⊗ₖ a.mat) (j.1,i)) j.2 x = S.resp a j x i := by
  rw [Packet.row, Fintype.sum_prod_type_right]
  simp only [kroneckerMap_apply, resp, mulVec, dotProduct, primed, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun x' _ => by
    rw [mul_comm (S.B _ _), mul_assoc]

theorem packet_taps_eq (a : Act K s.m) (h : A × Letter s.m → ℝ) (m : ℕ) :
    S.P.taps (S.B ⊗ₖ a.mat) h m =
      ∑ j : A × Fin q, ∑ i, S.ask (fun x => S.resp a j x i) (h (j.1,i)) m := by
  rw [Packet.taps, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold Packet.tap
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  simp only [← S.row_eq_resp]
  rfl

theorem taps_eq (a : Act K s.m) :
    S.taps a = ∑ j : A × Fin q, ∑ i, S.ask (fun x => S.resp a j x i) (S.d j.1 + a.h i) :=
  S.packet_taps_eq ..

theorem reserve_eq (a : Act K s.m) (m : ℕ) (H : ℝ) :
    S.reserve a m H = ∑ j : A × Fin q, ∑ i, S.ask (fun x => S.resp a j x i) H m :=
  S.packet_taps_eq ..

section
variable (j : A × Fin q) (x : S.P.Assign)

theorem resp_idle : S.resp .idle j x = S.primed j x := one_mulVec _

theorem resp_xOnly (M : Matrix (Coord s.m) (Coord s.m) (𝓞 K))
    (h : Coord s.m → ℝ) :
    S.resp (.xOnly M h) j x = Sum.elim (M *ᵥ S.X j x) (S.Z j x) := by
  simp only [resp, Act.xOnly, fromBlocks_mulVec, zero_mulVec, one_mulVec, add_zero, zero_add]
  rfl

theorem resp_pure (U t : ℝ) :
    S.resp (.pure s U t) j x =
      Sum.elim
        (Sum.elim (cipherVal s (S.X j x)) (fun i => S.X j x (.inr i)))
        (S.Z j x) := by
  rw [Act.pure, resp_xOnly, cipher_mulVec]

theorem resp_mix (U t : ℝ) (v : FinPlace K) :
    S.resp (.mix s U t v) j x =
      Sum.elim
        (Sum.elim
          (cipherVal s (S.X j x + S.Z j x))
          (flagVal s v (S.X j x + S.Z j x)))
        (S.Z j x) := by
  simp only [resp, Act.mix, fromBlocks_mulVec, zero_mulVec, one_mulVec, zero_add]
  rw [← mulVec_add, cipherFlag_mulVec]
  rfl

end

/-- Convert from system-normalized price. -/
theorem sum_j_denom (f : A → ℝ) :
    (∑ j : A × Fin q, S.P.angle.ω * f j.1) = S.denom * 𝔼 x, f x := by
  rw [← S.sum_eq_denom, Fintype.sum_prod_type]
  simp [mul_assoc, mul_left_comm S.P.angle.ω]

theorem sum_j_const [Nonempty A] (c : ℝ) :
    (∑ _ : A × Fin q, S.P.angle.ω * c) = S.denom * c := by
  simpa only [Finset.expect_const Finset.univ_nonempty] using S.sum_j_denom (fun _ => c)

theorem denom_mul_resCost (a : Act K s.m) (m : ℕ) (H : ℝ) :
    S.denom * S.resCost a m H =
      ∑ j : A × Fin q, ∑ i,
        S.P.angle.ω * ((H - (S.d j.1 + a.h i)) * (Module.finrank ℚ K * Real.log m)) := by
  rw [resCost, ← sum_j_denom]
  simp only [Finset.mul_sum]

end State
end OAI.NumberTheory.Beal.Calibration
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
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ProbeMasks
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.instNonemptySamples _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
open _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe

theorem has_mask_pi {κ : Type} [Finite κ] {X : κ → ι → Type}
    [∀ j i, Finite (X j i)] [∀ j i, AddCommGroup (X j i)]
    (h : J ≤ I) (x : W.Val (fun i => ∀ j, X j i)) :
    W.Has (Probe.mask J a b : Probe L I _) x ↔
      ∀ j, W.Has (Probe.mask J a b : Probe L I (X j)) (fun i w => x i w j) := by
  constructor
  · exact fun hx j => hx.mask_map h (fun _ => Pi.evalAddMonoidHom _ j)
  · intro hx
    let := Fintype.ofFinite κ
    have e : x = ∑ j, (fun i w => Pi.single j (x i w j)) := by
      funext i w
      rw [Finset.sum_apply, Finset.sum_apply, Finset.univ_sum_single]
    rw [e]
    exact has_sum fun j _ => (hx j).mask_map h (fun i => AddMonoidHom.single (X · i) j)

end World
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

theorem At.cool_on (hx : W.At a x) (hi : W.Typed I x)
    (h : ∀ r ∈ I, temp r b ≤ temp r a) :
    W.At b x :=
  Internal.World.At.cool_on hx hi h

theorem typed_const (W : World L) (I : Sector) (f : ∀ i, X i) :
    W.Typed I (fun i _ => f i) :=
  Internal.World.typed_const W I f

@[simp] theorem typed_zero [∀ i, Zero (X i)] : W.Typed I (0 : W.Val X) :=
  W.typed_const _ (fun _ => 0)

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

namespace World

variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

theorem has_mask_pi {κ : Type} [Finite κ] {X : κ → ι → Type}
    [∀ j i, Finite (X j i)] [∀ j i, AddCommGroup (X j i)]
    (h : J ≤ I) (x : W.Val (fun i => ∀ j, X j i)) :
    W.Has (Probe.mask J a b : Probe L I _) x ↔
      ∀ j, W.Has (Probe.mask J a b : Probe L I (X j)) (fun i w => x i w j) :=
  Internal.World.has_mask_pi h x

end World

/-! ## Reading order and logic -/

/-! ## Read bounds -/

namespace Read

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {R S T R' S' : Read L A} {d e : Asymptotic u}

theorem UB.trans (h : R.UB S d) (k : S.UB T e) : R.UB T (d+e) :=
  Internal.Read.UB.trans h k

theorem UB.sup_right (h : R.UB S d) (T : Read L A) :
    (R ⊔ T).UB (S ⊔ T) d :=
  Internal.Read.UB.sup_right h T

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
-- module Solutions.OAIQ852BL.Beal_SectorTap_Basic
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero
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

omit [Fact (¬ CountableInterFilter u.toFilter)] in
theorem tapMod_nonpos (hf : A.Typed c.I f) (hd : d ≤ 0) :
    (tapMod c d m f : Read L (fun _ => A)) = ⊥ := by
  refine le_bot_iff.mp <| le_iff.mpr fun W x hx => ?_
  exact World.sees_tapMod_of hf hx.assigns (World.hasTapMod_of_nonpos
    (hx.assigns.typed (.of_forall fun _ => hf)) (hx.assigns.zero.map _) hd)

end Read
end OAI.NumberTheory.Beal.ProbeCalculus
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Calibration_PrimedEval
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Calibration.State

open WindowPrice ProbeCalculus Spectral Matrix NumberField OAI.NumberTheory.Transcendence.Arith
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
variable {s : Input K} {q : ℕ} {A : Type} [Fintype A] {S : State s q A}
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
variable {x : W.Val (fun _ => S.P.Assign)} {m : ℕ} {a : Act K s.m} {H : ℝ}

theorem sees_ask {f : S.P.Assign → 𝓞 K} :
    W.Sees ((S.ask f H m).read L) x ↔ W.Assigns (fun _ => S.P.env) x ∧
      W.HasTapMod S.P.angle.cut H m (fun i w => f (x i w)) := by
  rw [ask, Test.read_tap]
  exact World.sees_tapMod (S.P.typed f)

theorem sees_taps :
    W.Sees ((S.taps a).read L) x ↔ W.Assigns (fun _ => S.P.env) x ∧
      ∀ j i, W.HasTapMod S.P.angle.cut (S.d j.1 + a.h i) 0
        (fun n w => S.resp a j (x n w) i) := by
  rw [taps_eq, Test.read_sum, World.sees_finset_sup_q852, and_congr_right_iff]
  intro hx
  simp only [Finset.mem_univ, forall_true_left, Test.read_sum, World.sees_finset_sup_q852,
    sees_ask, hx, true_and]

theorem sees_reserve :
    W.Sees ((S.reserve a m H).read L) x ↔ W.Assigns (fun _ => S.P.env) x ∧
      ∀ j i, W.HasTapMod S.P.angle.cut H m (fun n w => S.resp a j (x n w) i) := by
  rw [reserve_eq, Test.read_sum, World.sees_finset_sup_q852, and_congr_right_iff]
  intro hx
  simp only [Finset.mem_univ, forall_true_left, Test.read_sum, World.sees_finset_sup_q852,
    sees_ask, hx, true_and]

end OAI.NumberTheory.Beal.Calibration.State
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_JetBounds_MarkerReadings
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Calibration.Tree.Frame.slots_erase _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.freq_zero _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.exact_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.unitDet_std _root_.OAI.NumberTheory.Beal.Packet.markers_zero _root_.OAI.NumberTheory.Beal.Packet.scale_marker _root_.OAI.NumberTheory.Beal.Packet.scale_markers _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.cp_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.cp_one _root_.OAI.NumberTheory.Beal.ScaledModel.cp_zero _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.Weighted.mem_overPrimes _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal
open NumberField OAI.NumberTheory.Transcendence.Arith ProbeCalculus Cone Profile Filter

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
variable {s : Slot K} {t : ℝ}

namespace ScaledModel.Feeds

variable {c : Cut} {x y : W.Val (fun _ => 𝓞 K)}

@[simp] theorem zero : L.Feeds W c s t 0 :=
  .exact World.hasTapMod_zero

theorem neg (hx : L.Feeds W c s t x) : L.Feeds W c s t (-x) := by
  simpa only [neg_one_smul] using hx.smul (-1)

theorem sub (hx : L.Feeds W c s t x) (hy : L.Feeds W c s t y) :
    L.Feeds W c s t (x-y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

variable {α : Type*} {z : α → W.Val (fun _ => 𝓞 K)} {d : Finset α}

theorem sum (h : ∀ i ∈ d, L.Feeds W c s t (z i)) :
    L.Feeds W c s t (∑ i ∈ d, z i) := by
  classical
  induction d using Finset.induction_on with
  | empty => simp
  | @insert i d hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem pointwise_sum (h : ∀ i ∈ d, L.Feeds W c s t (z i)) :
    L.Feeds W c s t (fun j w => ∑ i ∈ d, z i j w) := by
  simpa only [← Finset.sum_apply] using sum h

end ScaledModel.Feeds

namespace Packet
open scoped Matrix

/-- Packet output supplied from markers on both leaves. -/
theorem feeds_out {q : ℕ} {A : Type} (P : Packet K q A)
    (x : W.Val (fun _ => P.Assign)) (a : A) {h : ℝ} (le : 4*t ≤ h)
    (hx : ∀ b (k : Fin q), L.RealizesProfile W (.full (P.angle.side b))
        ((P.angle.leaf s.band).up 0 h)
        (fun i w => s.σ⁻¹ • P.sig a b k (x i w)))
    (k : Fin q) :
    L.Feeds W P.angle.cut s t (fun i w => P.out a k (x i w)) := by
  let y (b i w) := (P.leaf a).sig (x i w a b)
  let z (b i w) := P.stage.M *ᵥ y b i w
  have hy (j l) : L.Feeds W P.angle.cut s t
      ((fun i w => y false i w j) * (fun i w => y true i w l)) :=
    .mul le (hx false j) (hx true l)
  have hz (j l) : L.Feeds W P.angle.cut s t
      (fun i w => z false i w j * z true i w l) := by
    simp only [z, Matrix.mulVec, dotProduct, Finset.sum_mul]
    simp only [Finset.mul_sum]
    apply ScaledModel.Feeds.pointwise_sum
    intro j' _
    apply ScaledModel.Feeds.pointwise_sum
    intro l' _
    simp_rw [mul_mul_mul_comm (P.stage.M j j') _ (P.stage.M l l') _]
    exact (hy j' l').smul (P.stage.M j j' * P.stage.M l l')
  unfold out Stage.gate Stage.mul
  apply ScaledModel.Feeds.pointwise_sum
  intro j _
  apply ScaledModel.Feeds.pointwise_sum
  intro l _
  split_ifs
  · exact hz j l
  · exact (hz j l).smul P.stage.δ
  · exact ScaledModel.Feeds.zero

end Packet
end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Profile_Laws
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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

/-! ## Capacity and defect -/

lemma view_cap (hf : Window a f) :
    (Z.view c S a f).cap (up a) =
      Asymptotic.const Z.U (Nat.card S.D * c.J.mass * ∫ r, f r - a ∂logHaar) := by
  rw [view, Probe.cap_focus _ _ c.le, win_cap hf]

lemma view_cap_zero (hf : Window 0 f) :
    (Z.view c S 0 f).cap 0 =
      Asymptotic.const Z.U (Nat.card S.D * c.J.mass * ∫ r, f r ∂logHaar) := by
  simpa only [up_zero, sub_zero] using Z.view_cap (c := c) (S := S) hf

lemma win_cap_up (D : Band) :
    (Z.win I .id a (D.up a t)).cap (up a) =
      Asymptotic.const Z.U (I.mass * D.len * (max a t - a)) := by
  rw [win_cap (D.window_up ..), D.integral_up, Shape.card_id, Nat.cast_one, one_mul, mul_assoc]

lemma view_cap_up (D : Band) :
    (Z.view c .id a (D.up a t)).cap (up a) =
      Asymptotic.const Z.U (c.J.mass * D.len * (max a t - a)) := by
  rw [view, Probe.cap_focus _ _ c.le, win_cap_up]

end OAI.NumberTheory.Beal.ScaledModel
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_SectorTap_Interpolation
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.LocalModel.μShape_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.ScaledModel.Feeds.zero _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.discount _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.fee _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.pull _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.strip _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.off_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.page_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.start_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.tap_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.top_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.weight_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.win_scale _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_discount _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_tap _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_win _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.discount_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pull_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pure_strip _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_one _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.strip_run _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero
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
-- module Solutions.OAIQ852BL.Beal_Packet_Sees
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Calibration.State.X_splice _root_.OAI.NumberTheory.Beal.Calibration.State.Z_splice _root_.OAI.NumberTheory.Beal.Calibration.State.scale_ask _root_.OAI.NumberTheory.Beal.Calibration.State.splice_splice _root_.OAI.NumberTheory.Beal.Calibration.Tree.Frame.slots_erase _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.Jets.freq_zero _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.exact_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.unitDet_std _root_.OAI.NumberTheory.Beal.Packet.markers_zero _root_.OAI.NumberTheory.Beal.Packet.scale_marker _root_.OAI.NumberTheory.Beal.Packet.scale_markers _root_.OAI.NumberTheory.Beal.Packet.scale_tap _root_.OAI.NumberTheory.Beal.Packet.scale_taps _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.ScaledModel.Feeds.zero _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.cp_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.cp_one _root_.OAI.NumberTheory.Beal.ScaledModel.cp_zero _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.Weighted.mem_overPrimes _root_.OAI.NumberTheory.Beal.Width.Family.packet_angle _root_.OAI.NumberTheory.Beal.Width.Family.packet_leaf _root_.OAI.NumberTheory.Beal.Width.Family.packet_stage _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.strip _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.off_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.page_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.start_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.tap_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.top_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.weight_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.win_scale _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pure_strip _root_.OAI.NumberTheory.Beal.WindowPrice.Test.strip_run _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.abv_ofHom _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces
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

end OAI.NumberTheory.Beal.ProbeCalculus
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_WindowPrice_Local
attribute [-instance] _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.leaf_hi _root_.OAI.NumberTheory.Beal.Angle.leaf_lo _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.Chart.len _root_.OAI.NumberTheory.Beal.Jets.freq_zero _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.exact_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.unitDet_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.logBand_hi _root_.OAI.NumberTheory.Beal.NeutralSubstitution.logBand_lo _root_.OAI.NumberTheory.Beal.ScaledModel.Feeds.zero _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.cp_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.cp_one _root_.OAI.NumberTheory.Beal.ScaledModel.cp_zero _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.Sensor.bandAt_scale _root_.OAI.NumberTheory.Beal.Sensor.bandAt_zero _root_.OAI.NumberTheory.Beal.Sensor.prob_scale _root_.OAI.NumberTheory.Beal.Sensor.ratio_bandAt _root_.OAI.NumberTheory.Beal.Sensor.ratio_scale _root_.OAI.NumberTheory.Beal.Weighted.mem_overPrimes _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.strip _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.off_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.page_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.start_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.tap_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.top_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.weight_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.win_scale _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pure_strip _root_.OAI.NumberTheory.Beal.WindowPrice.Test.strip_run _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.abv_ofHom _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces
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

theorem Tap.read_bot (t : Tap K A) {h : ℝ} (hh : h ≤ 0) :
    t.read L h = ⊥ :=
  Read.tapMod_nonpos t.typed hh

@[simp] theorem Tap.read_zero (t : Tap K A) : t.read L 0 = ⊥ :=
  t.read_bot L le_rfl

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
-- module Solutions.OAIQ852BL.Beal_WindowPrice_Standard
attribute [-instance] _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal
open NumberField OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)

namespace ScaledModel
open WindowPrice

variable [L.WindowLaws] {X : Type} [Finite X] [Nonempty X] {A : Env X}

omit [L.WindowLaws] in
theorem testPrice_congr {t t' : Test K A} (h : t.read L = t'.read L) :
    L.testPrice.cost t = L.testPrice.cost t' :=
  congrArg (fun r => Asymptotic.st (Read.cost r)) h

end ScaledModel
end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_SpectralBound_CostBounds
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.strip _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.off_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.page_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.start_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.tap_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.top_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.weight_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.win_scale _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pure_strip _root_.OAI.NumberTheory.Beal.WindowPrice.Test.strip_run
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
Real-valued cost increments, for ease of adding up deterministic bounds.
See `OAI.NumberTheory.Beal.WindowPrice.Standard`.
-/

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.SpectralBound

open ProbeCalculus WindowPrice Cone Filter Profile

section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {X : ι → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] {A : ∀ i, Env (X i)}

namespace Afford

variable {R R' B B' : Read L A} {d d' : ℝ}

theorem mono (h : Afford R B d) (hr : R' ≤ R) (hb : B ≤ B') :
    Afford R' B' d :=
  Read.UB.mono h hr hb

theorem weaken (h : Afford R B d) (hle : d ≤ d') :
    Afford R B d' :=
  Read.UB.weaken h (Asymptotic.const_le.mpr hle)

theorem trans (h : Afford R B d) (h' : Afford B B' d') : Afford R B' (d+d') := by
  unfold Afford
  rw [map_add]
  exact Read.UB.trans h h'

theorem attach (h : Afford R B d) : Afford (R ⊔ B) B d :=
  (Read.UB.sup_right h B).mono le_rfl (sup_le le_rfl le_rfl)

variable {J : Type*} [Fintype J] {f : J → Read L A}

theorem sum {c : J → ℝ} (h : ∀ j, Afford (f j) B (c j)) :
    Afford (Finset.univ.sup f) B (∑ j, c j) := by
  unfold Afford
  rw [map_sum]
  exact (Read.ub_finset_sup (fun j _ => h j)).mono le_rfl (Finset.sup_le (fun _ _ => le_rfl))

theorem many (h : ∀ j, Afford (f j) B d) :
    Afford (Finset.univ.sup f) B (Fintype.card J * d) := by
  simpa using sum h

/-- A saving on one read among many. -/
theorem one {a : ℝ} (h : ∀ j, Afford (f j) B d)
    (h' : ∃ j, Afford (f j) B (d - a)) :
    Afford (Finset.univ.sup f) B (Fintype.card J * d - a) := by
  classical
  obtain ⟨j,hj⟩ := h'
  have hs := sum (B := B) (f := f) (c := fun i => d - if i = j then a else 0) (by
    intro i
    split
    · exact ‹i = j› ▸ hj
    · simpa using h i)
  simpa [Finset.sum_sub_distrib] using hs

variable {Y : ι → Type} [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
    {I : Sector} {g : ∀ i, X i → Y i}

/-- Paying probe defect over an already supplied probe. -/
theorem read (hg : ∀ᶠ i in u, (A i).Typed I (g i))
    (P Q : Probe L I Y) (hle : P.defect Q ≤ Asymptotic.const u d)
    (hq : ∀ (W : World L) (x : W.Val X), W.Sees B x → W.Has Q (fun i w => g i (x i w))) :
    Afford (P.read g) B d :=
  ((Probe.read_ub hg P Q).mono le_rfl <| Read.le_iff.mpr fun W x hx =>
    (World.sees_read hg).mpr ⟨hx.assigns,hq W x hx⟩).weaken hle

theorem base (hg : ∀ᶠ i in u, (A i).Typed I (g i))
    (P : Probe L I Y) (hp : Probe.tap 0 ≤ P) (hc : P.cap 0 = Asymptotic.const u d) :
    Afford (A := A) (P.read g) ⊥ d := by
  unfold Afford
  rw [← hc, ← Probe.defect_tap_right hp]
  exact Probe.read_ub_bot hg P

end Afford

end

open NumberField OAI.NumberTheory.Transcendence.Arith MeasureTheory

/-- Saving a profile's integral on a window. -/
theorem Afford.win {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    {L : ScaledModel v κ} [L.WindowLaws] {X : Type} [Finite X] [Nonempty X] {A : Env X}
    (w : Win K A) (D : Band) {h : ℝ} (hh : 0 ≤ h)
    {B : Read L.series (fun _ => A)}
    {g : ℝ → ℝ} (hg : Window 0 g) (hle : ∀ r, 0 < r → g r ≤ D.up 0 h r)
    (hs : ∀ (W : World L.series) x, W.Sees B x →
      L.RealizesProfile W w.cut g (fun i ω => w.x (x i ω))) :
    Afford (w.read L D h 0) B (w.cut.J.mass * (D.len * h - ∫ r, g r ∂logHaar)) := by
  rw [Win.read, Band.lid_zero_q852]
  refine read w.glob_typed _ (L.view w.cut Shape.id 0 g) ?_ (fun W x hx => (hs W x hx).has)
  have hc := L.view_cap_up (c := w.cut) (a := 0) (t := h) D
  rw [up_zero, max_eq_right hh, sub_zero, Probe.cap_zero] at hc
  rw [Probe.defect_of_ge (L.view_mono hg.toRadial (D.window_up ..).toRadial hle),
    hc, ← Probe.cap_zero, L.view_cap_zero hg, Shape.card_id, Nat.cast_one, one_mul,
    ← map_sub, mul_assoc, ← mul_sub]

end OAI.NumberTheory.Beal.SpectralBound
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_SpectralBound_MarkerError
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Jets.Chart.len _root_.OAI.NumberTheory.Beal.NeutralSubstitution.logBand_hi _root_.OAI.NumberTheory.Beal.NeutralSubstitution.logBand_lo _root_.OAI.NumberTheory.Beal.Sensor.bandAt_scale _root_.OAI.NumberTheory.Beal.Sensor.bandAt_zero _root_.OAI.NumberTheory.Beal.Sensor.prob_scale _root_.OAI.NumberTheory.Beal.Sensor.ratio_bandAt _root_.OAI.NumberTheory.Beal.Sensor.ratio_scale _root_.OAI.NumberTheory.Beal.Width.Family.packet_angle _root_.OAI.NumberTheory.Beal.Width.widen_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal

open Real MeasureTheory Profile
open scoped Classical

theorem Angle.mem_leaf_of_double (a : Angle) {D : Band} {r : ℝ} (h : 2*r ∈ D) :
    r ∈ a.leaf D := by
  rw [Band.mem_iff, leaf_lo, leaf_hi]
  constructor
  · linarith [h.1, mul_pos a.pos D.pos]
  · linarith [h.2, mul_pos a.pos D.hi_pos]

namespace Echo

theorem p_pos (p : Nat.Primes) : 0 < (p.val : ℝ) := by exact_mod_cast p.property.pos
theorem logp_pos (p : Nat.Primes) : 0 < log p.val :=
  log_pos (by exact_mod_cast p.property.one_lt)

variable (D : Band) {κ : ℝ} (hk : 0 < κ) (E : Band) (p : Nat.Primes)

theorem depth_pos : 0 < depth D p :=
  mul_pos (div_pos zero_lt_two D.pos) (div_pos (logp_pos p) (p_pos p))

include hk

theorem profile_nonneg (r : ℝ) : 0 ≤ profile D κ E p r := by
  unfold profile
  split
  · rename_i h
    have : 0 < r := pos_of_mul_pos_right (E.mem_pos h.1) (by norm_num)
    exact (div_pos (mul_pos hk (logp_pos p)) this).le
  · exact le_refl 0

theorem le_depth (r : ℝ) : profile D κ E p r ≤ depth D p := by
  unfold profile
  split
  · rename_i h
    have hp := p_pos p
    have hr : 0 < r := pos_of_mul_pos_right (E.mem_pos h.1) (by norm_num)
    have x := (le_div_iff₀ (mul_pos hk hp)).mp h.2.1
    rw [depth, div_mul_div_comm, div_le_div_iff₀ hr (mul_pos D.pos hp)]
    have := logp_pos p
    linear_combination log p.val * x
  · exact (depth_pos D p).le

theorem le_old (a : Angle) (r : ℝ) :
    profile D κ E p r ≤ (a.leaf E).up 0 (depth D p) r := by
  by_cases h : r ∈ a.leaf E
  · rw [Band.up_of_mem _ _ _ h]
    exact le_max_of_le_right (le_depth D hk E p r)
  · rw [Band.up_of_notMem _ _ _ h, profile, ite_eq_right (fun he => h (a.mem_leaf_of_double he.1))]

theorem le_new (a : Angle) (r : ℝ) :
    profile D κ E p (p.val * r) ≤ (a.leaf (D.scale κ hk)).up 0 (depth D p) r := by
  by_cases h : r ∈ a.leaf (D.scale κ hk)
  · rw [Band.up_of_mem _ _ _ h]
    exact le_max_of_le_right (le_depth D hk E p _)
  · rw [Band.up_of_notMem _ _ _ h, profile, ite_eq_right]
    intro he
    apply h
    apply a.mem_leaf_of_double
    have := p_pos p
    rw [Band.mem_scale,
      show 2*r/κ = 2*(p.val*r)/(κ*p.val) by field_simp]
    exact he.2

theorem low {r : ℝ} (hr : 0 < r) :
    r * profile D κ E p r ≤ κ * log p.val := by
  unfold profile
  split
  · rw [mul_div_cancel₀ _ hr.ne']
  · rw [mul_zero]
    exact (mul_pos hk (logp_pos p)).le

theorem window : Window 0 (profile D κ E p) := by
  have he : IsBand {r : ℝ | 2*r ∈ E} := E.isBand.dilate zero_lt_two
  refine he.window ?_ ?_ (fun r _ => profile_nonneg D hk E p r)
    _ (fun r _ => le_depth D hk E p r)
  · have hd : MeasurableSet {r : ℝ | 2*r/(κ*p.val) ∈ D} :=
      D.measurableSet.preimage (show Measurable (fun r => 2*r/(κ*p.val)) by fun_prop)
    exact Measurable.ite (he.measurable.inter hd)
      (measurable_const.div measurable_id') measurable_const
  · exact fun _ _ h => ite_eq_right fun h' => h h'.1

end Echo
end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_SpectralBound_Test
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ScaledModel.countablyIncomplete _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.freq_zero _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.exact_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.unitDet_std _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.cost_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.mk_rep _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_mk _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.cost_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.sees_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.sees_sup _root_.OAI.NumberTheory.Beal.ScaledModel.Feeds.zero _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.cp_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.cp_one _root_.OAI.NumberTheory.Beal.ScaledModel.cp_zero _root_.OAI.NumberTheory.Beal.ScaledModel.red_emb _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.Weighted.mem_overPrimes _root_.OAI.NumberTheory.Beal.Width.Family.packet_angle _root_.OAI.NumberTheory.Beal.Width.Family.packet_leaf _root_.OAI.NumberTheory.Beal.Width.Family.packet_stage _root_.OAI.NumberTheory.Beal.Width.widen_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.strip _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.off_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.page_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.start_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.tap_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.top_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.weight_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.win_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Tap.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pure_strip _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.strip_run _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Calibration.State

open WindowPrice Spectral NumberField OAI.NumberTheory.Transcendence.Arith
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {s : Input K} {q : ℕ} {A : Type}
  [Fintype A] (S : State s q A)

theorem neutralTest_add (U t c : ℝ) :
    S.neutralTest U + (S.signals t).taps c = S.pureTest U (t-c) := by
  rw [neutralTest, pureTest, add_assoc]
  congr 1
  rw [lockTest, add_right_comm, taps_eq]
  rw [NeutralSubstitution.Signals.taps, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_rhs =>
    rw [Fintype.sum_sum_type]
    lhs; rw [Fintype.sum_sum_type]
  simp only [resp_pure]
  simp only [Act.pure, Act.xOnly, pureH, Sum.elim_inl, Sum.elim_inr, add_zero,
    ← add_sub_assoc]
  rfl

theorem flagTaps_eq (U t : ℝ) (v : FinPlace K) :
    (S.signals t).flagTaps (s.flag v) =
      ∑ j : A × Fin q, ∑ i, S.ask (fun x => flagVal s v (S.X j x) i)
        (S.d j.1 + flagH s U t v (.inr i)) := by
  unfold NeutralSubstitution.Signals.flagTaps
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  simp only [flagVal, zsmul_eq_mul]
  refine congrArg (Test.tap _) ?_
  fin_cases i <;> simp [signals, flagH] <;> ring

theorem lockTest_taps (U : ℝ) : (S.lockTest U).Taps := by
  simp [lockTest, ask, Test.Taps]

theorem neutralTest_pure (U : ℝ) : (S.neutralTest U).Pure :=
  (Test.all_add ..).mpr ⟨S.marks_pure_q852, (S.lockTest_taps U).pure_q852⟩

theorem fee_neutralTest (U : ℝ) : (S.neutralTest U).fee = S.marks.fee := by
  rw [neutralTest, map_add, (S.lockTest_taps U).fee_q852, add_zero]

theorem archive_pure : S.archive.Pure :=
  (Test.all_add ..).mpr ⟨S.oldMarks_pure_q852, (S.taps_taps_q852 _).pure_q852⟩

theorem archivePlus_pure (m : ℕ) (H : ℝ) : (S.archivePlus m H).Pure :=
  (Test.all_add ..).mpr ⟨S.archive_pure, (S.reserve_taps_q852 _ _ _).pure_q852⟩

theorem fee_archivePlus (m : ℕ) (H : ℝ) : (S.archivePlus m H).fee = S.oldMarks.fee := by
  rw [archivePlus, archive, map_add, map_add, (S.taps_taps_q852 _).fee_q852,
    (S.reserve_taps_q852 _ _ _).fee_q852, add_zero, add_zero]

section Splice

open Cone

theorem splice_rel {I : Sector} {x x' y y' : S.P.Assign}
    (hx : S.P.env.rel I x x') (hy : S.P.env.rel I y y') :
    S.P.env.rel I (S.splice x y) (S.splice x' y') := by
  rintro ⟨a, i|i⟩
  · exact hx (a,.inl i)
  · exact hy (a,.inr i)

theorem swapZ_isIso :
    (S.P.env.prod S.P.env).IsIso (S.P.env.prod S.P.env) S.swapZ := by
  rw [Env.isIso_iff]
  constructor <;> exact fun _ _ _ h => ⟨S.splice_rel h.1 h.2, S.splice_rel h.2 h.1⟩

end Splice

end OAI.NumberTheory.Beal.Calibration.State
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Spectral_Basic
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ScaledModel.countablyIncomplete _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
Basic lemmas on spectral input data (`OAI.NumberTheory.Beal.Spectral`).
-/

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Spectral

open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter Function
open scoped Matrix

variable {K : Type} [Field K] [NumberField K]

theorem eventually_delta (z : Fin 2 → K) : ∀ᶠ v in cofinite, delta v z = 0 := by
  filter_upwards [Place.eventually_iff_fin.mp (Place.eventually_log (z 0)),
    Place.eventually_iff_fin.mp (Place.eventually_log (z 1))] with v h₀ h₁
  rw [delta, neg_eq_zero]
  rcases max_choice (v.abv (z 0)) (v.abv (z 1)) with h | h
  · rw [h]; exact h₀
  · rw [h]; exact h₁

theorem finite_delta (z : Fin 2 → K) : HasFiniteSupport (fun v ↦ delta v z) :=
  eventually_cofinite.mp (eventually_delta z)

namespace Input

variable (s : Input K)

theorem finite_δ : HasFiniteSupport s.δ := finite_delta _

theorem exists_bound_w : ∃ t, ∀ v, (s.flag v).w ≤ t := by
  obtain ⟨t, ht⟩ := ((s.finite.image (fun v ↦ (s.flag v).w)).insert 0).bddAbove
  refine ⟨t, fun v ↦ ht ?_⟩
  by_cases hv : (s.flag v).Null
  · exact Or.inl hv.1
  · exact Or.inr ⟨v, hv, rfl⟩

end Input
end OAI.NumberTheory.Beal.Spectral
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_SpectralBound_Discriminant
attribute [-instance] _root_.OAI.NumberTheory.Beal.ScaledModel.countablyIncomplete _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.freq_zero _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.exact_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.unitDet_std _root_.OAI.NumberTheory.Beal.ScaledModel.Feeds.zero _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.cp_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.cp_one _root_.OAI.NumberTheory.Beal.ScaledModel.cp_zero _root_.OAI.NumberTheory.Beal.ScaledModel.red_emb _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Tap.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_ringEquivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivComplex_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_equivComplex _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Beal.Jets.Fontaine.v_abv
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.SpectralBound

open WindowPrice Spectral Calibration Weighted
open NumberField Real OAI.NumberTheory.Transcendence.Arith Filter

variable {K : Type} [Field K] [NumberField K] {s : Input K}

theorem exists_covers (s : Input K) : ∃ small, Covers s small := by
  let P (v : FinPlace K) := (s.flag v).Null ∧ s.δ v = 0 ∧ v.abv (discr K) = 1
  have hd : (discr K : K) ≠ 0 := by exact_mod_cast discr_ne_zero K
  have he : ∀ᶠ v in cofinite, P v :=
    (eventually_cofinite.mpr s.finite).and
      ((eventually_cofinite.mpr s.finite_δ).and
      (Place.eventually_iff_fin.mp (Place.eventually_one hd)))
  let small := (eventually_cofinite.mp he).toFinset
  have h (v : FinPlace K) : v ∉ small → P v := by simp [small]
  exact ⟨small, fun v hv => (h v hv).1, fun v hv => (h v hv).2.1, fun v hv => (h v hv).2.2⟩

theorem Scene.t_pos (z : Scene s) : 0 < z.t := s.band.width_pos.trans z.width_lt

theorem Scene.U_pos (z : Scene s) : 0 < z.U := z.t_pos.trans z.t_lt

variable {z : Scene s} {q : ℕ} {A : Type} {S : State s q A} {m : ℕ} {H : ℝ}

theorem Ready.top_pos (h : Ready z S m H) : 0 < S.top := z.low_pos.trans_le h.low_le

theorem Ready.denom_pos [Fintype A] [Nonempty A] (h : Ready z S m H) : 0 < S.denom :=
  S.denom_pos_q852 h.q_pos

end OAI.NumberTheory.Beal.SpectralBound
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_SpectralBound_Setup
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.SpectralBound
open Calibration Spectral Cone ProbeCalculus
open NumberField OAI.NumberTheory.Transcendence.Arith Filter

variable {K : Type} [Field K] [NumberField K] (s : Input K)

theorem exists_prepared [IsGalois ℚ K] [JetAPI K] : ∃ z : Scene s, Prepared z := by
  classical
  obtain ⟨S, hS⟩ := exists_covers s
  obtain ⟨b,hb⟩ := s.exists_bound_w
  obtain ⟨t,hwt,hbt⟩ := ((eventually_gt_atTop s.band.width).and
    (eventually_gt_atTop (b/2))).exists
  have ht (v) : (s.flag v).w / 2 < t := by linarith [hb v]
  choose loss _ leaf flagOverlap using fun v => JetAPI.flagOverlap s v t (ht v).le
  have hl : ∀ᶠ l in atTop, ∀ v ∈ S, LeafReady s v l (loss v) :=
    S.eventually_all.mpr fun v _ => leaf v
  obtain ⟨l,hlpos,hleaf⟩ := ((eventually_gt_atTop 0).and hl).exists
  have hU : ∀ᶠ U in atTop, ∀ v ∈ S, ∃ q > 0, HasOverlap s v t U (loss v) q :=
    S.eventually_all.mpr fun v _ => flagOverlap v
  obtain ⟨U,hU',htu,hu⟩ := (hU.and ((eventually_gt_atTop t).and
    (eventually_gt_atTop (t + b/2)))).exists
  choose! q hq hp using hU'
  refine ⟨⟨S,hS,t,U,hwt,htu,ht,fun v => by linarith [hb v],l,hlpos,loss,
    ∏ v ∈ S, q v, Finset.prod_pos hq⟩, hleaf, ?_⟩
  intro v hv κ L hk m _ dvd
  exact hp v hv L hk m ((Finset.dvd_prod_of_mem q hv).trans dvd)

end OAI.NumberTheory.Beal.SpectralBound
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_SpectralBound_Local
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.Jets.freq_zero _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.exact_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.unitDet_std _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.cp_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.cp_one _root_.OAI.NumberTheory.Beal.ScaledModel.cp_zero _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Tap.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.SpectralBound

open Calibration Spectral ProbeCalculus WindowPrice Cone Profile
open NumberField OAI.NumberTheory.Transcendence.Arith
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {s : Input K} {q : ℕ} {A : Type} [Fintype A]
variable {S : State s q A} {v : FinPlace K}

theorem Scene.flagH_mem (z : Scene s) (i : Coord s.m) :
    flagH s z.U z.t v i ∈ Set.Icc 0 z.U :=
  Act.mix_h_mem s v (sub_nonneg.mpr (z.flag_lt v).le) (z.flag_add_lt v).le (.inl i)

open Matrix

variable {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}

variable {z : Scene s} {c : Cut} {d : ℝ} {m : ℕ}

section

variable {x y : W.Val (fun _ => Coord s.m → 𝓞 K)}

theorem Tapped.left (h : Tapped W c d m (x+y)) (hy : Tapped W c d m y) :
    Tapped W c d m x := by
  rw [← add_sub_cancel_right x y]
  exact fun i => (h i).sub_q852 (hy i)

theorem Flagged.left (h : Flagged W z c d (x+y)) (hy : Flagged W z c d y) :
    Flagged W z c d x := by
  rw [← add_sub_cancel_right x y]
  intro i
  simp only [Pi.sub_apply, mulVec_sub]
  exact (h i).sub_q852 (hy i)

theorem Flagged.basal (h : Flagged W z c d x) : Tapped W c d 0 x :=
  (World.hasTapMod_mulVec_iff (cipherFlag_unit s v)).mp
    (fun i => (h i).mono (le_add_of_nonneg_right (z.flagH_mem i).1))

theorem flagged_iff :
    Flagged W z c d x ↔
      (∀ i, W.HasTapMod c (d + z.U) 0 (fun n w => cipherVal s (x n w) i)) ∧
        (∀ i, W.HasTapMod c (d + flagH s z.U z.t v (.inr i)) 0
          (fun n w => flagVal s v (x n w) i)) := by
  simp only [Flagged, cipherFlag_mulVec, Sum.forall]
  rfl

theorem flagged_of_at (ht : W.Typed c.I x) (hf : W.At 0 x)
    {H : ℝ} (ha : W.At (up H) x) (hle : d + z.U ≤ H) :
    Flagged W z c d x := by
  intro i
  let f := fun p => (cipherFlag s v *ᵥ p) i
  exact World.hasTapMod_of_at (ht.map (fun _ => f)) (hf.map (fun _ => f))
    (ha.map (fun _ => f)) (fun _ _ => by
      simpa using (add_le_add_right (z.flagH_mem (v := v) i).2 d).trans hle)

end

variable {J : Type}

theorem Tapped.dvd {x : W.Val (fun _ => J → 𝓞 K)} (h : Tapped W c d 0 x) :
    Tapped W c d m x := fun i => (h i).dvd (dvd_zero _)

variable [NeZero m]

theorem tapped_iff [Finite J] {x : W.Val (fun _ => J → 𝓞 K)}
    (ht : W.Typed c.I x) (hf : W.At 0 x) :
    Tapped W c d m x ↔ W.Has (Probe.mask (I := c.I) c.J 0 (up d))
      (fun n w => residue m (x n w)) := by
  rw [World.has_mask_pi c.le]
  exact forall_congr' fun i => World.hasTapMod_iff_mod
    (ht.map (fun _ a => a i)) (hf.map (fun _ a => a i))

section

variable {x y : W.Val (fun _ => Coord s.m → 𝓞 K)} {hk : 0 < κ}

/-- Portal probe on y, from flagging x+y, feeding x, tapping y basally. -/
theorem Flagged.flagOverlap
    (P : L.FlagOverlap hk s c d z.t z.U (z.loss v) m)
    (h : Flagged W z c d (x + y)) (hy : Tapped W c d 0 y)
    (feed : ∀ τ, L.Feeds W c ⟨τ, s.band.scale κ hk⟩ (d+z.U)
      (fun n w => x n w (.inl (s.slot τ)))) :
    W.Has (P.probe.focus c.I 0) (fun n w => residue m (y n w)) := by
  have hx := P.by_marker (fun i n w => x n w i) (h.basal.left hy) feed
  suffices hp : W.Has (P.probe.focus c.I 0) (fun n w => residue m ((x + y) n w)) by
    rw [← add_sub_cancel_left x y]
    simp only [Pi.sub_apply, map_sub]
    exact hp.sub hx
  obtain ⟨hc,hf⟩ := flagged_iff.mp h
  refine P.by_taps (fun i n w => (x+y) n w i) h.basal ?_ ?_ ?_
  · intro i
    apply (hc i).congr
    refine .of_forall fun n => funext fun w => ?_
    simp only [cipherVal, Finset.sum_apply, Pi.sub_apply, Pi.smul_apply]
  · apply (hf 0).congr
    refine .of_forall fun n => funext fun w => ?_
    simp only [flagVal, Finset.sum_apply, Pi.smul_apply]
  · apply (hf 1).congr
    refine .of_forall fun n => funext fun w => ?_
    simp only [flagVal, Finset.sum_apply, Pi.smul_apply]

end

end OAI.NumberTheory.Beal.SpectralBound
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_SpectralBound_Evaluation
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.SpectralBound

open Calibration Spectral ProbeCalculus WindowPrice Cone Profile
open NumberField OAI.NumberTheory.Transcendence.Arith
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {s : Input K} {q : ℕ} {A : Type} [Fintype A]
variable {S : State s q A} {v : FinPlace K}

namespace Eval

variable {L : ScaledModel v S.κ} {W : World L.series}
  {x y : W.Val (fun _ => S.P.Assign)}
  {z : Scene s} {m : ℕ} {H : ℝ}

open Calibration.State (archive flagTest mixTest)

theorem sees_archive :
    W.Sees (S.archive.read L) x ↔
      W.Sees (S.oldMarks.read L) x ∧
      (∀ j, Tapped W S.P.angle.cut (S.d j.1) 0 (X W j x)) ∧
      (∀ j, Tapped W S.P.angle.cut (S.d j.1) 0 (Z W j x)) := by
  rw [archive, Test.read_add, World.sees_sup, State.sees_taps]
  apply and_congr_right
  intro hx
  rw [and_iff_right hx.assigns, ← forall_and]
  refine forall_congr' fun j => ?_
  rw [Sum.forall]
  simp only [State.resp_idle]
  simp only [Act.idle, add_zero]
  rfl

theorem sees_idle_reserve (hx : W.Assigns (fun _ => S.P.env) x) :
    W.Sees ((S.reserve .idle m H).read L) x ↔
      ∀ j, Tapped W S.P.angle.cut H m (X W j x) ∧ Tapped W S.P.angle.cut H m (Z W j x) := by
  rw [State.sees_reserve, and_iff_right hx]
  refine forall_congr' fun j => ?_
  rw [Sum.forall]
  simp only [State.resp_idle]
  rfl

theorem sees_mix :
    W.Sees ((S.mixTest z.U z.t v).read L) x ↔
      W.Sees (S.oldMarks.read L) x ∧ W.Sees (S.newMarks.read L) x ∧
      (∀ j, Flagged W z S.P.angle.cut (S.d j.1) (X W j x + Z W j x)) ∧
      (∀ j, Tapped W S.P.angle.cut (S.d j.1) 0 (Z W j x)) := by
  rw [mixTest, State.marks, add_assoc, Test.read_add, World.sees_sup]
  refine and_congr_right fun hx => ?_
  rw [Test.read_add, World.sees_sup, State.sees_taps, and_iff_right hx.assigns]
  refine and_congr_right fun _ => ?_
  rw [← forall_and]
  refine forall_congr' fun j => ?_
  rw [Sum.forall]
  simp only [State.resp_mix, ← cipherFlag_mulVec]
  simp only [Act.mix, Sum.elim_inl, Sum.elim_inr, add_zero]
  rfl

theorem sees_flag :
    W.Sees ((S.flagTest z.U z.t v).read L) x ↔
      W.Sees (S.oldMarks.read L) x ∧ W.Sees (S.newMarks.read L) x ∧
      (∀ j, Flagged W z S.P.angle.cut (S.d j.1) (X W j x)) ∧
      (∀ j, Tapped W S.P.angle.cut (S.d j.1) 0 (Z W j x)) := by
  rw [flagTest, State.neutralTest, add_assoc, State.lockTest, add_right_comm _ (∑ _, _) _,
    S.flagTaps_eq z.U, State.marks, add_assoc, Test.read_add, World.sees_sup]
  refine and_congr_right fun hx => ?_
  simp only [Test.read_add, World.sees_sup, Test.read_sum, World.sees_finset_sup_q852,
    State.sees_ask, hx.assigns, true_and, Finset.mem_univ, forall_true_left,
    flagged_iff, forall_and]
  rfl

/-- Splicing recovers archive. -/
theorem archive_unswap
    (hx : W.Assigns (fun _ => S.P.env) x)
    (h₁ : W.Sees (S.archive.read L) (fun n w => S.splice (x n w) (y n w)))
    (h₂ : W.Sees (S.archive.read L) (fun n w => S.splice (y n w) (x n w))) :
    W.Sees (S.archive.read L) x := by
  rw [sees_archive, State.oldMarks, Packet.sees_markers] at h₁ h₂ ⊢
  refine ⟨⟨hx,?_⟩, h₁.2.1, h₂.2.2⟩
  rintro ⟨a,i|i⟩
  · exact h₁.1.2 (a,.inl i)
  · exact h₂.1.2 (a,.inr i)

theorem new_unswap
    (hx : W.Assigns (fun _ => S.P.env) x)
    (h : W.Sees (S.newMarks.read L) (fun n w => S.splice (x n w) (y n w))) :
    W.Sees (S.newMarks.read L) x := by
  simp only [State.newMarks_eq_sum, Test.read_sum, World.sees_finset_sup_q852,
    Packet.sees_marker] at h ⊢
  exact ⟨hx, fun a ha => ⟨hx, fun τ ht => ⟨hx, ((h.2 a ha).2 τ ht).2⟩⟩⟩

/-- Current markers give feeds on primed X packets. Works also at any
changed depth (used in neutral substitution). -/
theorem feeds_scaled {r t : ℝ}
    (h : W.Sees ((S.newMarks.scale r).read L) x)
    (j : A × Fin q) (le : 4*t ≤ r*S.top) (τ : Gal(K/ℚ)) :
    L.Feeds W S.P.angle.cut ⟨τ,S.band⟩ t
      (fun n w => S.X j (x n w) (.inl (s.slot τ))) := by
  simp only [State.newMarks_eq_sum, map_sum, Packet.scale_marker, Test.read_sum,
    World.sees_finset_sup_q852, Packet.sees_marker] at h
  unfold State.X State.primed
  refine ScaledModel.Feeds.pointwise_sum fun a _ => ?_
  exact (S.P.feeds_out x (a,.inl (.inl (s.slot τ))) le
    (((h.2 a (Finset.mem_univ _)).2 τ (Finset.mem_univ _)).2) _).smul _

theorem archive_of_mix (h : W.Sees ((S.mixTest z.U z.t v).read L) x) :
    W.Sees (S.archive.read L) x := by
  obtain ⟨ho, -, hf,hz⟩ := sees_mix.mp h
  exact sees_archive.mpr ⟨ho, fun j => (hf j).basal.left (hz j), hz⟩

-- q852 port: OpenAI's ProbeCalculus.Definitions hides these bodies from importers (module system); this proof relies on that
seal OAI.NumberTheory.Beal.ProbeCalculus.Probe OAI.NumberTheory.Beal.ProbeCalculus.Probe.focus OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice OAI.NumberTheory.Beal.ProbeCalculus.Probe.len OAI.NumberTheory.Beal.ProbeCalculus.Probe.pi OAI.NumberTheory.Beal.ProbeCalculus.Probe.prod OAI.NumberTheory.Beal.ProbeCalculus.Probe.pull OAI.NumberTheory.Beal.ProbeCalculus.Probe.read OAI.NumberTheory.Beal.ProbeCalculus.Probe.res OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq OAI.NumberTheory.Beal.ProbeCalculus.Probe.tapSeq OAI.NumberTheory.Beal.ProbeCalculus.Probe.transfer OAI.NumberTheory.Beal.ProbeCalculus.Read OAI.NumberTheory.Beal.ProbeCalculus.Read.comap OAI.NumberTheory.Beal.ProbeCalculus.Read.cost OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup OAI.NumberTheory.Beal.ProbeCalculus.Read.Interp OAI.NumberTheory.Beal.ProbeCalculus.Read.raise OAI.NumberTheory.Beal.ProbeCalculus.Read.tapSeq OAI.NumberTheory.Beal.ProbeCalculus.Read.UB OAI.NumberTheory.Beal.ProbeCalculus.Samples OAI.NumberTheory.Beal.ProbeCalculus.World OAI.NumberTheory.Beal.ProbeCalculus.World.Assigns OAI.NumberTheory.Beal.ProbeCalculus.World.AtSeq OAI.NumberTheory.Beal.ProbeCalculus.World.Has OAI.NumberTheory.Beal.ProbeCalculus.World.Sees OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq OAI.NumberTheory.Beal.ProbeCalculus.World.Typed in
theorem flag_unswap
    (hr : Ready z S m H)
    (hx : W.Assigns (fun _ => S.P.env) x)
    (hy : W.Assigns (fun _ => S.P.env) y)
    (h₁ : W.Sees ((S.mixTest z.U z.t v).read L) (fun n w => S.splice (x n w) (y n w)))
    (h₂ : W.Sees (S.archive.read L) (fun n w => S.splice (y n w) (x n w)))
    (ha : W.At (up H) y) :
    W.Sees ((S.flagTest z.U z.t v).read L) x := by
  obtain ⟨ho, -, hz⟩ := sees_archive.mp (archive_unswap hx (archive_of_mix h₁) h₂)
  obtain ⟨-, hn,hf,-⟩ := sees_mix.mp h₁
  exact sees_flag.mpr ⟨ho, new_unswap hx hn, fun j => (hf j).left (flagged_of_at
    (hy.typed (.of_forall fun _ => S.P.typed (S.Z j))) (hy.zero.map (fun _ => S.Z j))
    (ha.map (fun _ => S.Z j)) (hr.ceil _)), hz⟩

end Eval
end OAI.NumberTheory.Beal.SpectralBound
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_SpectralBound_Reserve
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.Chart.len _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.Jets.down_modO _root_.OAI.NumberTheory.Beal.Jets.freq_zero _root_.OAI.NumberTheory.Beal.Jets.reduce_modO _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.exact_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.unitDet_std _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.cp_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.cp_one _root_.OAI.NumberTheory.Beal.ScaledModel.cp_zero _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.Width.Family.packet_angle _root_.OAI.NumberTheory.Beal.Width.Family.packet_leaf _root_.OAI.NumberTheory.Beal.Width.Family.packet_stage _root_.OAI.NumberTheory.Beal.Width.widen_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.strip _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pure_strip _root_.OAI.NumberTheory.Beal.WindowPrice.Test.strip_run _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Beal.Jets.Fontaine.v_abv
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.SpectralBound

open Calibration Spectral ProbeCalculus WindowPrice Cone Profile
open NumberField OAI.NumberTheory.Transcendence.Arith
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {s : Input K} {q : ℕ} {A : Type} [Fintype A]
variable {S : State s q A} {v : FinPlace K}

namespace Eval
open Real

variable {L : ScaledModel v S.κ} {W : World L.series}
  {x y : W.Val (fun _ => S.P.Assign)}
  {z : Scene s} {m : ℕ} [NeZero m] {H : ℝ}

theorem sees_peek (Q : Middle L m) (f : S.P.Assign → Coord s.m → 𝓞 K) :
    W.Sees (peek Q f) x ↔
      W.Assigns (fun _ => S.P.env) x ∧
      W.Has (Q.focus S.P.angle.all 0) (fun n w => residue m (f (x n w))) :=
  World.sees_read (.of_forall fun _ => S.P.typed _)

theorem sees_peek_tap (hx : W.Assigns (fun _ => S.P.env) x)
    (f : S.P.Assign → Coord s.m → 𝓞 K) :
    W.Sees (peek (Probe.tap (up H) : Middle L m) f) x ↔
      Tapped W S.P.angle.cut H m (fun n w => f (x n w)) := by
  rw [sees_peek, and_iff_right hx]
  exact (tapped_iff (c := S.P.angle.cut) (hx.typed (.of_forall fun _ => S.P.typed f))
    (hx.zero.map (fun _ => f))).symm

omit [Fintype A] in
/-- Coordinate-tuple version of the reserve cost computation
(cf. `OAI.NumberTheory.Beal.ProbeCalculus.ResidueBound`). -/
private theorem cap_allowance (d H : ℝ) :
    (Probe.tap (up H) : Middle L m).cap (up d) = Asymptotic.const L.U (allowance S m d H) := by
  rw [Probe.cap, Probe.len_tap, Probe.len_tap, Asymptotic.mk_const, Asymptotic.mk_const,
    ← map_sub, Nat.card_fun, ModO.card, Nat.cast_pow, Nat.cast_pow, log_pow, log_pow,
    Sector.dot_up, Sector.dot_up, Angle.mass_mid, Nat.card_eq_fintype_card,
    allowance, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  congr 1
  ring

private theorem peek_upgrade (Q : Middle L m)
    (hle : Q ≤ Probe.tap (up H)) {d gain : ℝ}
    (hc : Asymptotic.const L.U gain ≤ Q.cap (up d))
    (f : S.P.Assign → Coord s.m → 𝓞 K) :
    Afford (peek (Probe.tap (up H) : Middle L m) f) (peek Q f) (allowance S m d H - gain) := by
  unfold Afford peek
  refine (Probe.read_ub (.of_forall fun _ => S.P.typed _) _ _).weaken ?_
  rw [Probe.defect_focus _ _ _ S.P.angle.mid_le, Probe.defect_of_ge hle,
    map_sub, ← cap_allowance]
  unfold Probe.cap at *
  exact le_sub_comm.mp (by rwa [sub_sub_sub_cancel_left])

variable (P : Doors z L m)

private theorem archive_le_reserveReading : S.archive.read L ≤ reserveReading P := le_sup_left

private theorem up_X (hr : Ready z S m H) (j : A × Fin q) :
    Afford (peek (Probe.tap (up H) : Middle L m) (S.X j)) (reserveReading P)
      (allowance S m (S.d j.1) H) := by
  let d := S.d j.1
  have hle : d ≤ H := (le_add_of_nonneg_right z.U_pos.le).trans (hr.ceil _)
  rw [← sub_zero (allowance ..)]
  refine (peek_upgrade (Probe.tap (up d))
    (Probe.tap_mono (by simp [hle])) (by simp [Probe.cap, d]) _).mono le_rfl ?_
  refine le_trans ?_ (archive_le_reserveReading P)
  exact Read.le_iff.mpr fun W x hx => (sees_peek_tap hx.assigns (S.X j)).mpr
    ((sees_archive.mp hx).2.1 j).dvd

private theorem up_Z (hr : Ready z S m H) (j : A × Fin q) :
    Afford (peek (Probe.tap (up H) : Middle L m) (S.Z j)) (reserveReading P)
      (allowance S m (S.d j.1) H - S.P.angle.ω * z.gain v) := by
  have hle := (P j).ceil.trans (Probe.tap_mono (b := up H)
    (fun _ _ => by simpa using hr.ceil j.1))
  refine (peek_upgrade (P j).probe hle ?_ (S.Z j)).mono le_rfl
    (le_sup_of_le_right (Finset.le_sup_of_le (Finset.mem_univ j) le_rfl))
  simpa only [Angle.cut_J, Angle.mass_mid] using! (P j).le_cap

private theorem afford_sup {R T B : Read L.series (fun _ => S.P.env)} {c d : ℝ}
    (h : Afford R B c) (k : Afford T B d) : Afford (R ⊔ T) B (c+d) := by
  unfold Afford at *
  simpa using h.sup k

theorem upgrade [Nonempty A] (hr : Ready z S m H) :
    Afford ((S.archivePlus m H).read L) (reserveReading P)
      (S.denom * (S.resCost .idle m H - z.gain v)) := by
  rw [mul_sub, ← S.sum_j_const (z.gain v), S.denom_mul_resCost, ← Finset.sum_sub_distrib]
  let both (j : A × Fin q) :=
    peek (Probe.tap (up H) : Middle L m) (S.X j) ⊔
    peek (Probe.tap (up H) : Middle L m) (S.Z j)
  have hrsv : (S.reserve .idle m H).read L ≤ Finset.univ.sup both := by
    refine Read.le_iff.mpr fun W x hx => (sees_idle_reserve hx.assigns).mpr fun j => ?_
    obtain ⟨a,b⟩ := World.sees_sup.mp ((World.sees_finset_sup_q852.mp hx).2 j (Finset.mem_univ j))
    exact ⟨(sees_peek_tap hx.assigns _).mp a, (sees_peek_tap hx.assigns _).mp b⟩
  rw [State.archivePlus, add_comm, Test.read_add]
  refine (Afford.sum ?_).attach.mono (sup_le_sup hrsv (archive_le_reserveReading P)) le_rfl
  intro j
  rw [Fintype.sum_sum_type, add_sub_assoc]
  simp only [Act.idle, add_zero]
  exact afford_sup (up_X P hr j) (up_Z P hr j)

theorem reserveReading_unswap
    (hr : Ready z S m H)
    (hy : W.Assigns (fun _ => S.P.env) y)
    (h₁ : W.Sees ((S.mixTest z.U z.t v).read L) (fun n w => S.splice (x n w) (y n w)))
    (h₂ : W.Sees (S.archive.read L) (fun n w => S.splice (y n w) (x n w))) :
    W.Sees (reserveReading P) y := by
  refine World.sees_sup.mpr ⟨archive_unswap hy h₂ (archive_of_mix h₁),
    World.sees_finset_sup_q852.mpr ⟨hy, fun j _ => (sees_peek _ _).mpr ⟨hy,?_⟩⟩⟩
  obtain ⟨-,hn,hf,hz⟩ := sees_mix.mp h₁
  refine (hf j).flagOverlap (P j) (hz j) ?_
  exact feeds_scaled (r := 1) (by simpa using hn) j (by rw [one_mul]; exact hr.top _)

end Eval
end OAI.NumberTheory.Beal.SpectralBound
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_SpectralBound_Exchange
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.SpectralBound

open Calibration Spectral ProbeCalculus WindowPrice Cone Profile
open NumberField OAI.NumberTheory.Transcendence.Arith
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {s : Input K} {q : ℕ} {A : Type} [Fintype A]
variable {S : State s q A} {v : FinPlace K}

open Eval

variable (L : ScaledModel v S.κ) {z : Scene s} {m : ℕ} {H : ℝ}

private theorem decouple [NeZero m] (P : Doors z L m) (hr : Ready z S m H) :
    ((S.flagTest z.U z.t v).read L).cost + (reserveReading P).cost ≤
      ((S.mixTest z.U z.t v).read L).cost + (S.archive.read L).cost := by
  conv_rhs => rw [← Read.prod_cost, ← Read.cost_comap (.of_forall fun _ => S.swapZ_isIso)]
  refine Read.cost_decouple_q852 ?_ (Read.tap (up H) (fun _ => id)) ?_
  · refine Read.le_iff.mpr fun W x => ?_
    rw [World.sees_comap (.of_forall fun _ => S.swapZ_isIso.local), World.sees_prod,
      World.sees_right_q852]
    rintro ⟨ha,h,k⟩
    exact ⟨ha,reserveReading_unswap P (x := fun n w => (x n w).1)
      hr (World.assigns_prod.mp ha).2 h k⟩
  · refine Read.le_iff.mpr fun W x => ?_
    rw [World.sees_sup, World.sees_comap (.of_forall fun _ => S.swapZ_isIso.local),
      World.sees_prod, World.sees_left_q852, World.sees_right_q852, World.sees_tap]
    rintro ⟨⟨ha,h,k⟩,-,-,ht⟩
    obtain ⟨hx,hy⟩ := World.assigns_prod.mp ha
    exact ⟨ha,flag_unswap hr hx hy h k ht⟩

theorem exchange_lab [Nonempty A] [L.WindowLaws]
    (hz : Prepared z) (hv : v ∈ z.small) (hr : Ready z S m H) :
    S.cost L.testPrice (S.flagTest z.U z.t v) +
      S.cost L.testPrice (S.archivePlus m H) - S.resCost .idle m H + z.gain v ≤
    S.cost L.testPrice (S.mixTest z.U z.t v) + S.cost L.testPrice S.archive := by
  have : NeZero m := ⟨hr.m_pos.ne'⟩
  let P : Doors z L m := fun j =>
    (hz.flagOverlap v hv L S.κ_pos m hr.dvd S.P.angle.cut _ (hr.basal j.1)).some
  rw [show ∀ a b c : ℝ, a-b+c = a-(b-c) by intros; ring, sub_le_iff_le_add]
  unfold State.cost
  rw [← add_div, ← add_div, div_le_iff₀' hr.denom_pos, mul_add, mul_div_cancel₀ _ hr.denom_pos.ne',
    ← Asymptotic.const_le (u := L.U)]
  simp only [map_add, L.const_testPrice]
  calc
    _ ≤ _ := add_le_add le_rfl (Read.UB.cost (upgrade P hr))
    _ ≤ _ := by rw [← add_assoc]; exact add_le_add (decouple L P hr) le_rfl

end OAI.NumberTheory.Beal.SpectralBound
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_SpectralBound_ShallowMarkers
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.SpectralBound

open Calibration Spectral ProbeCalculus WindowPrice Cone Profile
open NumberField OAI.NumberTheory.Transcendence.Arith
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {s : Input K} {q : ℕ} {A : Type} [Fintype A]
variable {S : State s q A} {v : FinPlace K}

namespace Cell

variable (L : ScaledModel v S.κ) (l : ℝ) (j : A × Fin q) (b : Bool)

theorem shallow_le (ht : 0 < S.top) :
    (shallow S l).read L ≤ Finset.univ.sup fun j => Finset.univ.sup fun b => full L l j b := by
  rw [shallow, State.marks, S.oldMarks_eq_sum, S.newMarks_eq_sum]
  simp only [map_add, map_sum, Packet.scale_marker, div_mul_cancel₀ _ ht.ne',
    Test.read_add, Test.read_sum, Packet.read_marker, sup_le_iff, Finset.sup_le_iff,
    Finset.mem_univ, forall_true_left]
  constructor
  · intro x o i b k
    refine Finset.le_sup_of_le (Finset.mem_univ (x,k)) (Finset.le_sup_of_le
      (Finset.mem_univ b) (le_sup_of_le_left (Finset.le_sup_of_le
        (Finset.mem_univ o) (Finset.le_sup_of_le (Finset.mem_univ i) le_rfl))))
  · intro x τ b k
    refine Finset.le_sup_of_le (Finset.mem_univ (x,k)) (Finset.le_sup_of_le
      (Finset.mem_univ b) (le_sup_of_le_right (Finset.le_sup_of_le
        (Finset.mem_univ τ) le_rfl)))

omit [Fintype A] in
private theorem length_limit (hl : 0 ≤ l) (o : Slot K)
    (hlen : o.band.len = s.band.len) :
    (S.P.angle.leaf o.band).len * l ≤ limit S l := by
  apply mul_le_mul_of_nonneg_right _ hl
  rw [← hlen]
  exact S.P.angle.leaf_len_le _

theorem win_save [L.WindowLaws] (hl : 0 ≤ l) (i : Letter s.m) (o : Slot K)
    (hlen : o.band.len = s.band.len)
    {B : Read L.series (fun _ => S.P.env)}
    {g : ℝ → ℝ} (hg : Window 0 g)
    (hle : ∀ r, 0 < r → g r ≤ (S.P.angle.leaf o.band).up 0 l r)
    (hs : ∀ (W : World L.series) x, W.Sees B x →
      L.RealizesProfile W (.full (S.P.angle.side b)) g
        (o.σ⁻¹ • fun n w => S.P.sig (j.1,i) b j.2 (x n w))) :
    Afford (win L l j b i o) B (S.P.angle.ω * (limit S l - ∫ r, g r ∂logHaar)) := by
  refine (Afford.win _ _ hl hg hle hs).weaken ?_
  simp only [Packet.markerWin, Win.marker, Cut.full, Angle.mass_side]
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub_right (length_limit l hl o hlen) _) S.P.angle.omega_pos.le

variable [L.WindowLaws]

theorem win_full (hl : 0 ≤ l) (i : Letter s.m) (o : Slot K)
    (hlen : o.band.len = s.band.len) :
    Afford (win L l j b i o) ⊥ (S.P.angle.ω * limit S l) := by
  refine Afford.weaken (Win.read_ub_bot L _ hl le_rfl) ?_
  simp only [Packet.markerWin, Win.marker, Cut.full, Angle.mass_side, zero_mul, add_zero]
  exact mul_le_mul_of_nonneg_left (length_limit l hl o hlen) S.P.angle.omega_pos.le

namespace Plan

variable {L l} {z : Scene s} {m : ℕ} {H : ℝ} {d : ℝ} {coupon : Slot K → ℝ}
variable (h : Plan L l d coupon) (hl : 0 ≤ l) (hr : Ready z S m H)
include h hl hr

private theorem old_cost (o : S.old j.1) :
    Afford (Finset.univ.sup fun i => win L l j b i o) (live L l j b)
      (S.P.angle.ω * (Fintype.card (Letter s.m) * limit S l - coupon o)) := by
  have hlen := hr.len _ _ (show o.1 ∈ _ from Multiset.coe_mem)
  rw [mul_sub, mul_left_comm]
  refine Afford.one (fun i => (win_full L l j b hl i o hlen).mono le_rfl bot_le) ?_
  rw [← mul_sub]
  exact h.use_coupon j b o hlen

private theorem full_cost :
    Afford (full L l j b) ⊥
      (S.P.angle.ω * ((Multiset.card (S.old j.1) * (Fintype.card (Letter s.m) * limit S l)
        - ∑ o : S.old j.1, coupon o) + (Module.finrank ℚ K * limit S l - d))) := by
  rw [mul_add]
  refine Afford.trans (Afford.attach ?_) (h.live_cost j b)
  rw [← Multiset.card_coe, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Afford.sum (h.old_cost j b hl hr)

theorem bound [Nonempty A] :
    S.cost L.testPrice (shallow S l) ≤
      capAt S l - 2*d - 2 * 𝔼 x, ∑ o : S.old x, coupon o := by
  rw [State.cost, div_le_iff₀' hr.denom_pos, ← Asymptotic.const_le (u := L.U), L.const_testPrice]
  have ub := Afford.sum fun j => Afford.many fun b => h.full_cost j b hl hr
  have ua := ub.mono (shallow_le L l hr.top_pos) le_rfl
  have uc := Read.UB.cost ua
  rw [Read.cost_bot, zero_add] at uc
  refine uc.trans (Asymptotic.const_le.mpr (le_of_eq ?_))
  rw [Fintype.card_bool, Nat.cast_ofNat, ← Finset.mul_sum]
  let old := (Fintype.card (Letter s.m) : ℝ) * limit S l
  let net := (Module.finrank ℚ K : ℝ) * limit S l - d
  let rebate (x : A) := ∑ o : S.old x, coupon o
  rw [S.sum_j_denom (fun x => Multiset.card (S.old x) * old - rebate x + net)]
  dsimp only [old, net, rebate]
  rw [Finset.expect_add_distrib, Finset.expect_sub_distrib,
    Finset.expect_const Finset.univ_nonempty, ← Finset.expect_mul, ← State.h]
  unfold capAt limit
  ring

end Plan
end Cell
end OAI.NumberTheory.Beal.SpectralBound
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_SpectralBound_Markers
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Calibration.Tree.Frame.slots_erase _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.Chart.len _root_.OAI.NumberTheory.Beal.Jets.down_modO _root_.OAI.NumberTheory.Beal.Jets.freq_zero _root_.OAI.NumberTheory.Beal.Jets.reduce_modO _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.exact_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.unitDet_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.logBand_hi _root_.OAI.NumberTheory.Beal.NeutralSubstitution.logBand_lo _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.ScaledModel.Feeds.zero _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.cp_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.cp_one _root_.OAI.NumberTheory.Beal.ScaledModel.cp_zero _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.Sensor.bandAt_scale _root_.OAI.NumberTheory.Beal.Sensor.bandAt_zero _root_.OAI.NumberTheory.Beal.Sensor.prob_scale _root_.OAI.NumberTheory.Beal.Sensor.ratio_bandAt _root_.OAI.NumberTheory.Beal.Sensor.ratio_scale _root_.OAI.NumberTheory.Beal.Width.Family.packet_angle _root_.OAI.NumberTheory.Beal.Width.Family.packet_leaf _root_.OAI.NumberTheory.Beal.Width.Family.packet_stage _root_.OAI.NumberTheory.Beal.Width.widen_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.strip _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.off_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.page_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.start_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.tap_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.top_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.weight_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.win_scale _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pure_strip _root_.OAI.NumberTheory.Beal.WindowPrice.Test.strip_run _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Beal.Jets.Fontaine.v_abv
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.SpectralBound

open Calibration Spectral ProbeCalculus WindowPrice Cone Profile
open NumberField OAI.NumberTheory.Transcendence.Arith
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {s : Input K} {q : ℕ} {A : Type} [Fintype A]
variable {S : State s q A} {v : FinPlace K}

open Cell

variable {z : Scene s} {m : ℕ} {H : ℝ}

section Far

variable [IsGalois ℚ K] [JetAPI K]
    (L : ScaledModel v S.κ) [L.WindowLaws]

private theorem far_plan (hu : v.abv (discr K) = 1) :
    Plan L (Echo.depth s.band v.resPrime) 0
      (fun o => Echo.amount s.band S.κ o.band v.resPrime) := by
  have hl := (Echo.depth_pos s.band v.resPrime).le
  constructor
  · intro j b
    rw [sub_zero, mul_left_comm, ← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card]
    exact Afford.many fun _ => win_full L _ j b hl _ _ (s.band.len_scale _ S.κ_pos)
  · intro j b o hlen
    let τ := o.σ * frob v
    refine ⟨.inl (.inl (s.slot τ)), win_save L _ j b hl _ o hlen
      (Echo.window _ S.κ_pos _ _) (fun r _ => Echo.le_old _ S.κ_pos _ _ _ r) ?_⟩
    intro W x hx
    have h := (World.sees_finset_sup_q852.mp hx).2 τ (Finset.mem_univ _)
    rw [win, Win.sees_read, Band.lid_zero_q852] at h
    rw [show o.σ⁻¹ = frob v * τ⁻¹ by simp [τ], mul_smul]
    have hw := Echo.window s.band S.κ_pos o.band v.resPrime
    refine JetAPI.realizesProfile_frob S.κ_pos hu hw (fun _ => Echo.low _ S.κ_pos _ _) ?_
    exact h.2.mono (Band.window_up ..).toRadial
      (hw.dilate (Echo.p_pos _)).toRadial (fun r _ => Echo.le_new _ S.κ_pos _ _ _ r)

theorem far_lab [Nonempty A] (hv : v ∉ z.small) (hr : Ready z S m H) :
    S.cost L.testPrice (shallow S (Echo.depth s.band v.resPrime)) ≤
      capAt S (Echo.depth s.band v.resPrime) - S.rebate v.resPrime := by
  simpa only [State.rebate, mul_zero, sub_zero] using
    (far_plan L (z.covers.disc v hv)).bound (Echo.depth_pos ..).le hr

end Far

section Near

open MeasureTheory

variable [IsGalois ℚ K] (L : ScaledModel v S.κ) [L.WindowLaws]

private theorem live_near (hz : Prepared z) (hv : v ∈ z.small)
    (j : A × Fin q) (b : Bool) :
    Afford (live L z.low j b) ⊥
      (S.P.angle.ω * (Module.finrank ℚ K * limit S z.low - 2*z.loss v)) := by
  have hk := S.κ_pos
  obtain ⟨p⟩ := hz.leaf _ hv L hk (S.P.angle.side b)
  let f (i : s.Rows) := S.P.sig (j.1, .inl (.inl i)) b j.2
  let y (_ : L.ι) (x : S.P.Assign) (i : s.Rows) := modO p.N (f i x)
  have ty : ∀ᶠ n in L.U, S.P.env.Typed (S.P.angle.side b) (y n) :=
    .of_forall fun _ _ _ h => funext fun _ => congrArg _ (S.P.typed_sig _ _ _ h)
  let R : Read L.series (fun _ => S.P.env) := p.probe.read y
  have base : Afford R ⊥
      (S.P.angle.ω * (Module.finrank ℚ K * s.band.len * z.low - 2*z.loss v)) :=
    Afford.base ty p.probe p.floor (by rw [p.cap, Angle.mass_side])
  let D := s.band.scale (S.κ/2) (by positivity)
  have hi : ∫ r, D.up 0 z.low r ∂logHaar = s.band.len * z.low := by
    simpa only [max_eq_right z.low_pos.le, sub_zero, D, Band.len_scale] using D.integral_up 0 z.low
  have hle (r) (hr : 0 < r) :
      D.up 0 z.low r ≤ (S.P.angle.leaf S.band).up 0 z.low r := by
    by_cases hd : r ∈ D
    · rw [D.up_of_mem _ _ hd, Band.up_of_mem]
      apply S.P.angle.mem_leaf_of_double
      rw [State.band, Band.mem_scale, show 2*r/S.κ = r/(S.κ/2) by field_simp]
      exact (Band.mem_scale ..).mp hd
    · rw [D.up_of_notMem _ _ hd]; exact (Band.window_up ..).le hr
  have hover : Afford (live L z.low j b) R
      (Module.finrank ℚ K * (S.P.angle.ω * (limit S z.low - s.band.len * z.low))) := by
    rw [← hi, ← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card]
    refine Afford.many fun τ => win_save L _ _ _ z.low_pos.le _ _ (s.band.len_scale _ hk)
      (D.window_up _ _) hle ?_
    intro W x hx
    obtain ⟨ha,hp⟩ := (World.sees_read ty).mp hx
    exact p.supply (fun i n w => f i (x n w))
      (fun _ => ha.typed (.of_forall fun _ => S.P.typed_sig ..))
      (fun i => ha.zero.map (fun _ => f i)) hp τ
  exact (hover.trans base).weaken (le_of_eq (by ring))

theorem near_lab [Nonempty A] (hz : Prepared z) (hv : v ∈ z.small) (hr : Ready z S m H) :
    S.cost L.testPrice (shallow S z.low) ≤ capAt S z.low - 4*z.loss v := by
  have plan : Plan L z.low (2*z.loss v) (fun _ => 0) := by
    refine ⟨live_near L hz hv, ?_⟩
    intro j b o hlen
    simp only [sub_zero]
    exact ⟨.inl (.inr 0), (win_full L _ _ _ z.low_pos.le _ _ hlen).mono le_rfl bot_le⟩
  rw [show 4*z.loss v = 2*(2*z.loss v) by ring]
  simpa using plan.bound z.low_pos.le hr

end Near

end OAI.NumberTheory.Beal.SpectralBound
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_WindowPrice_System
attribute [-instance] _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Calibration.State.scale_ask _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.freq_zero _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.exact_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.unitDet_std _root_.OAI.NumberTheory.Beal.Packet.markers_zero _root_.OAI.NumberTheory.Beal.Packet.scale_marker _root_.OAI.NumberTheory.Beal.Packet.scale_markers _root_.OAI.NumberTheory.Beal.Packet.scale_tap _root_.OAI.NumberTheory.Beal.Packet.scale_taps _root_.OAI.NumberTheory.Beal.ScaledModel.Feeds.zero _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.cp_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.cp_one _root_.OAI.NumberTheory.Beal.ScaledModel.cp_zero _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.Weighted.mem_overPrimes _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.strip _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.off_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.page_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.start_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.tap_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.top_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.weight_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.win_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Tap.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pure_strip _root_.OAI.NumberTheory.Beal.WindowPrice.Test.strip_run _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.abv_ofHom _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_ringEquivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivComplex_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_equivComplex _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.WindowPrice
open Cone OAI.NumberTheory.Transcendence.Arith

variable {K : Type} [Field K] [NumberField K] {κ : ℝ}

namespace System
variable (P : System K) {X : Type} [Finite X] [Nonempty X] {A : Env X} {t : Test K A}

theorem pf_pure (h : 0 < κ) (s : Finset (FinPlace K)) (ht : t.Pure) :
    ∑ v ∈ s, v.place.weight * (P.C.cost t - (P.W v κ).cost t) ≤ κ * t.fee := by
  simpa [ht.discount] using P.pf h (ht.covered s)

end System
end OAI.NumberTheory.Beal.WindowPrice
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

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem cost_congr {t t' : Test K A}
    (h : ∀ L : ScaledModel v κ, t.read L = t'.read L) :
    b.cost t = b.cost t' := by
  exact (by rename_i ec_h0 ec_h1 ec_h2 ec_h3; exact (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.transferEq K ec_h0 b (@OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v κ) (fun (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v κ) ↦ @OAI.NumberTheory.Beal.ScaledModel.testPrice K ec_h0 ec_h1 v κ L) hb (fun (oracle : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 oracle X ec_h2 ec_h3 A t) (fun (oracle : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 oracle X ec_h2 ec_h3 A t') (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff.cost K ec_h0 X ec_h2 ec_h3 A t) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff.cost K ec_h0 X ec_h2 ec_h3 A t') fun (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v κ) ↦ @OAI.NumberTheory.Beal.ScaledModel.testPrice_congr K ec_h0 ec_h1 v κ L X ec_h2 ec_h3 A t t' (h L)))

variable [pr : Profiles]
include pr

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
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.leaf_hi _root_.OAI.NumberTheory.Beal.Angle.leaf_lo _root_.OAI.NumberTheory.Beal.Calibration.State.scale_ask _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.Chart.len _root_.OAI.NumberTheory.Beal.Jets.freq_zero _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.exact_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.unitDet_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.logBand_hi _root_.OAI.NumberTheory.Beal.NeutralSubstitution.logBand_lo _root_.OAI.NumberTheory.Beal.Packet.markers_zero _root_.OAI.NumberTheory.Beal.Packet.scale_marker _root_.OAI.NumberTheory.Beal.Packet.scale_markers _root_.OAI.NumberTheory.Beal.Packet.scale_tap _root_.OAI.NumberTheory.Beal.Packet.scale_taps _root_.OAI.NumberTheory.Beal.ScaledModel.Feeds.zero _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.cp_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.cp_one _root_.OAI.NumberTheory.Beal.ScaledModel.cp_zero _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.Sensor.bandAt_scale _root_.OAI.NumberTheory.Beal.Sensor.bandAt_zero _root_.OAI.NumberTheory.Beal.Sensor.prob_scale _root_.OAI.NumberTheory.Beal.Sensor.ratio_bandAt _root_.OAI.NumberTheory.Beal.Sensor.ratio_scale _root_.OAI.NumberTheory.Beal.Weighted.mem_overPrimes _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.strip _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.off_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.page_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.start_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.tap_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.top_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.weight_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.win_scale _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pure_strip _root_.OAI.NumberTheory.Beal.WindowPrice.Test.strip_run _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.abv_ofHom _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces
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

theorem pad_left (x : Test K A) : Mix 1 1 (x.scale 0) x x := by
  simpa using scale (a := 1) (b := 1) (r := 0) (s := 1) (t := 1) x (by ring)

variable {x y z : Test K A}

theorem rescale (h : Mix a b x y z) {a' b' i j : ℝ} (hi : a = a'*i) (hj : b = b'*j) :
    Mix a' b' (x.scale i) (y.scale j) z := by
  induction h with
  | zero => simp only [map_zero]; exact .zero
  | run h => simp only [scale_run]; exact .run (by rw [← mul_assoc, ← hi, ← mul_assoc, ← hj]; exact h)
  | add _ _ hx hy => simp only [map_add]; exact hx.add hy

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

end TestPrice.At

theorem Test.read_scale_zero_of [L.WindowLaws]
    (hx : x.All (fun w => w.slope v κ = 0)) :
    (x.scale 0).read L = ⊥ := by
  induction x using Test.induct2 <;> simp_all

theorem Test.Pure.read_scale_zero [L.WindowLaws] (hx : x.Pure) :
    (x.scale 0).read L = ⊥ :=
  Test.read_scale_zero_of L fun _ _ _ h => Win.slope_one (hx _ _ _ h).1

theorem Test.read_scale_zero (L : ScaledModel v 0) [L.WindowLaws] (x : Test K A) :
    (x.scale 0).read L = ⊥ :=
  Test.read_scale_zero_of L fun _ _ _ _ => Win.slope_zero _

namespace System

variable [Profiles] (P : System K)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem C_scale_nonneg (ha : 0 ≤ a) (x : Test K A) :
    P.C.cost (x.scale a) = a * P.C.cost x := by
  exact (by rename_i ec_h0 ec_h1 ec_h2 ec_h3 ec_h4; exact (@Or.casesOn (@Eq Real (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) a) (@LT.lt Real (@Preorder.toLT Real (@PartialOrder.toPreorder Real Real.partialOrder)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) a) (fun (x_1 : Or (@Eq Real (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) a) (@LT.lt Real (@Preorder.toLT Real (@PartialOrder.toPreorder Real Real.partialOrder)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) a)) ↦ @Eq Real (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 (@OAI.NumberTheory.Beal.WindowPrice.System.C K ec_h0 ec_h1 P) X ec_h2 ec_h3 A (@DFunLike.coe (@AddMonoidHom (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real)))))) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A)
    (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real))))))) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (fun (x : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) ↦ @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoidHom.instFunLike (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real)))))) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real))))))) (@OAI.NumberTheory.Beal.WindowPrice.Test.scale K ec_h0 X A a) x)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a
    (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 (@OAI.NumberTheory.Beal.WindowPrice.System.C K ec_h0 ec_h1 P) X ec_h2 ec_h3 A x))) (@LE.le.eq_or_lt Real Real.partialOrder (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) a ha) (fun (h : @Eq Real (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) a) ↦ @Eq.ndrec Real (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (fun {a : Real} ↦ @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) a → @Eq Real (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 (@OAI.NumberTheory.Beal.WindowPrice.System.C K ec_h0 ec_h1 P) X ec_h2 ec_h3 A (@DFunLike.coe (@AddMonoidHom (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real)))))) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A)
    (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real))))))) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (fun (x : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) ↦ @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoidHom.instFunLike (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real)))))) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real))))))) (@OAI.NumberTheory.Beal.WindowPrice.Test.scale K ec_h0 X A a) x)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a
    (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 (@OAI.NumberTheory.Beal.WindowPrice.System.C K ec_h0 ec_h1 P) X ec_h2 ec_h3 A x))) (fun (ha : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) ↦ @OAI.NumberTheory.Beal.WindowPrice.TestPrice.transferEq K ec_h0 (@OAI.NumberTheory.Beal.WindowPrice.System.C K ec_h0 ec_h1 P) (@OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (fun (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) ↦ @OAI.NumberTheory.Beal.ScaledModel.testPrice K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.WindowPrice.System.C_transfer_q852 K ec_h0 ec_h1 P) (fun (oracle : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 oracle X ec_h2 ec_h3 A (@DFunLike.coe (@AddMonoidHom (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A)
    (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real)))))) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real))))))) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (fun (x : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) ↦ @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoidHom.instFunLike (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real)))))) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A)
    (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real))))))) (@OAI.NumberTheory.Beal.WindowPrice.Test.scale K ec_h0 X A (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) x)) (fun (oracle : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 oracle X ec_h2 ec_h3 A x)) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff.cost K ec_h0 X ec_h2 ec_h3 A (@DFunLike.coe (@AddMonoidHom (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real)))))) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A)
    (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real))))))) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (fun (x : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) ↦ @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoidHom.instFunLike (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real)))))) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real)))))))
    (@OAI.NumberTheory.Beal.WindowPrice.Test.scale K ec_h0 X A (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) x)) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff.const_mul K ec_h0 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (fun (b : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 b X ec_h2 ec_h3 A x) (@id (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff K ec_h0 fun (b : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 b X ec_h2 ec_h3 A x) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff.cost K ec_h0 X ec_h2 ec_h3 A x))) fun (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) ↦ @Eq.mpr (@Eq Real (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 (@OAI.NumberTheory.Beal.ScaledModel.testPrice K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) X ec_h2 ec_h3 A (@DFunLike.coe (@AddMonoidHom (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid
    (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real)))))) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real))))))) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (fun (x : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) ↦ @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoidHom.instFunLike (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real)))))) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A)
    (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real))))))) (@OAI.NumberTheory.Beal.WindowPrice.Test.scale K ec_h0 X A (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) x)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 (@OAI.NumberTheory.Beal.ScaledModel.testPrice K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) X ec_h2 ec_h3 A x))) (@Eq Real (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 (@OAI.NumberTheory.Beal.ScaledModel.testPrice K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) X ec_h2 ec_h3 A (@DFunLike.coe (@AddMonoidHom (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A)
    (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real)))))) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real))))))) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (fun (x : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) ↦ @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoidHom.instFunLike (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real)))))) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A)
    (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real))))))) (@OAI.NumberTheory.Beal.WindowPrice.Test.scale K ec_h0 X A (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) x)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real (@MulZeroClass.toZero Real (@instMulZeroClassOfSemiring Real Real.semiring))))) (@id (@Eq Prop (@Eq Real (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 (@OAI.NumberTheory.Beal.ScaledModel.testPrice K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) X ec_h2 ec_h3 A (@DFunLike.coe (@AddMonoidHom (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real)))))) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass
    (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real))))))) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (fun (x : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) ↦ @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoidHom.instFunLike (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real)))))) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real)))))))
    (@OAI.NumberTheory.Beal.WindowPrice.Test.scale K ec_h0 X A (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) x)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 (@OAI.NumberTheory.Beal.ScaledModel.testPrice K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) X ec_h2 ec_h3 A x))) (@Eq Real (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 (@OAI.NumberTheory.Beal.ScaledModel.testPrice K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) X ec_h2 ec_h3 A (@DFunLike.coe (@AddMonoidHom (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real)))))) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A)
    (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real))))))) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (fun (x : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) ↦ @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoidHom.instFunLike (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real)))))) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real))))))) (@OAI.NumberTheory.Beal.WindowPrice.Test.scale K ec_h0 X A
    (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) x)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real (@MulZeroClass.toZero Real (@instMulZeroClassOfSemiring Real Real.semiring)))))) (@congrArg Real Prop (@HMul.hMul Real Real Real (@instHMul Real (@MulZeroClass.toMul Real (@instMulZeroClassOfSemiring Real Real.semiring))) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real (@MulZeroClass.toZero Real (@instMulZeroClassOfSemiring Real Real.semiring)))) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 (@OAI.NumberTheory.Beal.ScaledModel.testPrice K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) X ec_h2 ec_h3 A x)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real (@MulZeroClass.toZero Real (@instMulZeroClassOfSemiring Real Real.semiring)))) (fun (_a : Real) ↦ @Eq Real (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 (@OAI.NumberTheory.Beal.ScaledModel.testPrice K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) X ec_h2 ec_h3 A (@DFunLike.coe (@AddMonoidHom (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid
    (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real)))))) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real))))))) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (fun (x : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) ↦ @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoidHom.instFunLike (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real)))))) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A)
    (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real))))))) (@OAI.NumberTheory.Beal.WindowPrice.Test.scale K ec_h0 X A (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) x)) _a) (@MulZeroClass.zero_mul Real (@instMulZeroClassOfSemiring Real Real.semiring) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 (@OAI.NumberTheory.Beal.ScaledModel.testPrice K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) X ec_h2 ec_h3 A x)))) (@OAI.NumberTheory.Beal.WindowPrice.Unbill.eq (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 (@OAI.NumberTheory.Beal.ScaledModel.testPrice K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) X ec_h2 ec_h3 A
    (@DFunLike.coe (@AddMonoidHom (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real)))))) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real))))))) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (fun (x : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) ↦ @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoidHom.instFunLike (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid
    (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real)))))) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real))))))) (@OAI.NumberTheory.Beal.WindowPrice.Test.scale K ec_h0 X A (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) x)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@OAI.NumberTheory.Beal.ProbeCalculus.Read.cost (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)
    (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3) (@OAI.NumberTheory.Beal.WindowPrice.Test.read K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L X A ec_h2 ec_h3 (@DFunLike.coe (@AddMonoidHom (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid
    (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real)))))) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real))))))) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (fun (x : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) ↦ @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoidHom.instFunLike (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real)))))) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid
    (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real))))))) (@OAI.NumberTheory.Beal.WindowPrice.Test.scale K ec_h0 X A (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) x))) (@OfNat.ofNat (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@NegZeroClass.toZero (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P)
    (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@SubNegZeroMonoid.toNegZeroClass (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@SubtractionMonoid.toSubNegZeroMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@SubtractionCommMonoid.toSubtractionMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@AddCommGroup.toDivisionAddCommMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1
    (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L))))))))) (@OAI.NumberTheory.Beal.ScaledModel.const_testPrice K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L (@OAI.NumberTheory.Beal.Profiles.laws ec_h4 K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) X ec_h2 ec_h3 A (@DFunLike.coe (@AddMonoidHom (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A)
    (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real)))))) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real))))))) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (fun (x : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) ↦ @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoidHom.instFunLike (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real)))))) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A)
    (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real))))))) (@OAI.NumberTheory.Beal.WindowPrice.Test.scale K ec_h0 X A (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) x)) (@OAI.NumberTheory.Beal.WindowPrice.Unbill.zero (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@Eq.mpr (@Eq (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@OAI.NumberTheory.Beal.ProbeCalculus.Read.cost (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1
    (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3) (@OAI.NumberTheory.Beal.WindowPrice.Test.read K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L X A ec_h2 ec_h3 (@DFunLike.coe (@AddMonoidHom (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddZeroClass.toAddZero
    (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real)))))) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real))))))) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (fun (x : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) ↦ @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoidHom.instFunLike (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid
    (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real)))))) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real))))))) (@OAI.NumberTheory.Beal.WindowPrice.Test.scale K ec_h0 X A (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) x))) (@OfNat.ofNat (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L))
    (@NegZeroClass.toZero (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@SubNegZeroMonoid.toNegZeroClass (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@SubtractionMonoid.toSubNegZeroMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@SubtractionCommMonoid.toSubtractionMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P)
    (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@AddCommGroup.toDivisionAddCommMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)))))))))) (@Eq (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0)
    (@Zero.toOfNat0 Real Real.instZero)) L)) (@OAI.NumberTheory.Beal.ProbeCalculus.Read.cost (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3) (@Bot.bot (@OAI.NumberTheory.Beal.ProbeCalculus.Read
    (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3) (@OrderBot.toBot (@OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P)
    (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3) (@Preorder.toLE (@OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1
    (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3) (@PartialOrder.toPreorder (@OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P)
    (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3) (@SemilatticeSup.toPartialOrder (@OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)
    (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3) (@OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P)
    (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3)))) (@OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun
    (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3)))) (@OfNat.ofNat (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1
    (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@NegZeroClass.toZero (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@SubNegZeroMonoid.toNegZeroClass (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@SubtractionMonoid.toSubNegZeroMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@SubtractionCommMonoid.toSubtractionMonoid (@OAI.NumberTheory.Beal.Asymptotic
    (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@AddCommGroup.toDivisionAddCommMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)))))))))) (@id (@Eq Prop (@Eq (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1
    (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@OAI.NumberTheory.Beal.ProbeCalculus.Read.cost (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0)
    (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3) (@OAI.NumberTheory.Beal.WindowPrice.Test.read K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L X A ec_h2 ec_h3 (@DFunLike.coe (@AddMonoidHom (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real)))))) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real))))))) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (fun (x : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) ↦ @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoidHom.instFunLike (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A)
    (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real)))))) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real))))))) (@OAI.NumberTheory.Beal.WindowPrice.Test.scale K ec_h0 X A (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) x))) (@OfNat.ofNat (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (nat_lit 0) (@Zero.toOfNat0
    (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@NegZeroClass.toZero (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@SubNegZeroMonoid.toNegZeroClass (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@SubtractionMonoid.toSubNegZeroMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)
    (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@SubtractionCommMonoid.toSubtractionMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@AddCommGroup.toDivisionAddCommMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L))))))))))
    (@Eq (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@OAI.NumberTheory.Beal.ProbeCalculus.Read.cost (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P)
    (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3) (@Bot.bot (@OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) fun
    (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3) (@OrderBot.toBot (@OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P)
    (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3) (@Preorder.toLE (@OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3)
    (@PartialOrder.toPreorder (@OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3) (@SemilatticeSup.toPartialOrder (@OAI.NumberTheory.Beal.ProbeCalculus.Read
    (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3) (@OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P)
    (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3)))) (@OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1
    (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3)))) (@OfNat.ofNat (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real
    (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@NegZeroClass.toZero (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@SubNegZeroMonoid.toNegZeroClass (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@SubtractionMonoid.toSubNegZeroMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P)
    (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@SubtractionCommMonoid.toSubtractionMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@AddCommGroup.toDivisionAddCommMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P)
    (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L))))))))))) (@congrArg (@OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3) Prop
    (@OAI.NumberTheory.Beal.WindowPrice.Test.read K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L X A ec_h2 ec_h3 (@DFunLike.coe (@AddMonoidHom (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real)))))) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real))))))) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (fun (x : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) ↦ @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoidHom.instFunLike (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A)
    (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real)))))) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real))))))) (@OAI.NumberTheory.Beal.WindowPrice.Test.scale K ec_h0 X A (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) x)) (@Bot.bot (@OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P)
    (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3) (@OrderBot.toBot (@OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)
    (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3) (@Preorder.toLE (@OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P)
    (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3) (@PartialOrder.toPreorder (@OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X)
    (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3) (@SemilatticeSup.toPartialOrder (@OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1
    (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3) (@OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real
    (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3)))) (@OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1
    (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3))) (fun (_a : @OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real
    (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3) ↦ @Eq (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@OAI.NumberTheory.Beal.ProbeCalculus.Read.cost (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1
    (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3) _a) (@OfNat.ofNat (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@NegZeroClass.toZero (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1
    (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@SubNegZeroMonoid.toNegZeroClass (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@SubtractionMonoid.toSubNegZeroMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@SubtractionCommMonoid.toSubtractionMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1
    (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@AddCommGroup.toDivisionAddCommMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)))))))))) (@OAI.NumberTheory.Beal.WindowPrice.Test.read_scale_zero K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) X A ec_h2 ec_h3 L (@OAI.NumberTheory.Beal.Profiles.laws ec_h4 K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) x))) (@Eq.mpr (@Eq (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P)
    (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@OAI.NumberTheory.Beal.ProbeCalculus.Read.cost (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1
    (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3) (@Bot.bot (@OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real
    (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3) (@OrderBot.toBot (@OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3) (@Preorder.toLE
    (@OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3) (@PartialOrder.toPreorder (@OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1
    (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3) (@SemilatticeSup.toPartialOrder (@OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P)
    (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3) (@OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)
    (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3)))) (@OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P)
    (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3)))) (@OfNat.ofNat (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (nat_lit 0)
    (@Zero.toOfNat0 (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@NegZeroClass.toZero (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@SubNegZeroMonoid.toNegZeroClass (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@SubtractionMonoid.toSubNegZeroMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real
    (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@SubtractionCommMonoid.toSubtractionMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@AddCommGroup.toDivisionAddCommMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real
    (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)))))))))) (@Eq (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@OfNat.ofNat (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@NegZeroClass.toZero (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P)
    (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@SubNegZeroMonoid.toNegZeroClass (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@SubtractionMonoid.toSubNegZeroMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@SubtractionCommMonoid.toSubtractionMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P)
    (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@AddCommGroup.toDivisionAddCommMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L))))))))) (@OfNat.ofNat (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P)
    (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@NegZeroClass.toZero (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@SubNegZeroMonoid.toNegZeroClass (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@SubtractionMonoid.toSubNegZeroMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P)
    (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@SubtractionCommMonoid.toSubtractionMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@AddCommGroup.toDivisionAddCommMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)))))))))) (@id (@Eq Prop (@Eq (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1
    (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@OAI.NumberTheory.Beal.ProbeCalculus.Read.cost (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2)
    (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3) (@Bot.bot (@OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P)
    (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3) (@OrderBot.toBot (@OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3)
    (@Preorder.toLE (@OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3) (@PartialOrder.toPreorder (@OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1
    (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3) (@SemilatticeSup.toPartialOrder (@OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P)
    (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3) (@OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)
    (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3)))) (@OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P)
    (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3)))) (@OfNat.ofNat (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (nat_lit 0)
    (@Zero.toOfNat0 (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@NegZeroClass.toZero (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@SubNegZeroMonoid.toNegZeroClass (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@SubtractionMonoid.toSubNegZeroMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real
    (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@SubtractionCommMonoid.toSubtractionMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@AddCommGroup.toDivisionAddCommMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real
    (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)))))))))) (@Eq (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@OfNat.ofNat (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@NegZeroClass.toZero (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P)
    (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@SubNegZeroMonoid.toNegZeroClass (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@SubtractionMonoid.toSubNegZeroMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@SubtractionCommMonoid.toSubtractionMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P)
    (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@AddCommGroup.toDivisionAddCommMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L))))))))) (@OfNat.ofNat (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P)
    (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@NegZeroClass.toZero (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@SubNegZeroMonoid.toNegZeroClass (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@SubtractionMonoid.toSubNegZeroMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P)
    (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@SubtractionCommMonoid.toSubtractionMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@AddCommGroup.toDivisionAddCommMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L))))))))))) (@congrArg (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1
    (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) Prop (@OAI.NumberTheory.Beal.ProbeCalculus.Read.cost (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2)
    (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3) (@Bot.bot (@OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P)
    (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3) (@OrderBot.toBot (@OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3)
    (@Preorder.toLE (@OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3) (@PartialOrder.toPreorder (@OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1
    (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3) (@SemilatticeSup.toPartialOrder (@OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P)
    (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3) (@OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)
    (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3)))) (@OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P)
    (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3)))) (@OfNat.ofNat (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (nat_lit 0)
    (@Zero.toOfNat0 (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@NegZeroClass.toZero (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@SubNegZeroMonoid.toNegZeroClass (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@SubtractionMonoid.toSubNegZeroMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real
    (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@SubtractionCommMonoid.toSubtractionMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@AddCommGroup.toDivisionAddCommMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real
    (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L))))))))) (fun (_a : @OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) ↦ @Eq (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) _a (@OfNat.ofNat (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real
    (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@NegZeroClass.toZero (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@SubNegZeroMonoid.toNegZeroClass (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@SubtractionMonoid.toSubNegZeroMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real
    (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@SubtractionCommMonoid.toSubtractionMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@AddCommGroup.toDivisionAddCommMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)))))))))) (@OAI.NumberTheory.Beal.ProbeCalculus.Read.cost_bot (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P)
    (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3))) (@Eq.refl (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1
    (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@OfNat.ofNat (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@NegZeroClass.toZero (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@SubNegZeroMonoid.toNegZeroClass (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1
    (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@SubtractionMonoid.toSubNegZeroMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@SubtractionCommMonoid.toSubtractionMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@AddCommGroup.toDivisionAddCommMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1
    (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)))))))))))))) a h ha) fun (h : @LT.lt Real (@Preorder.toLT Real (@PartialOrder.toPreorder Real Real.partialOrder)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) a) ↦ @OAI.NumberTheory.Beal.WindowPrice.System.C_scale K ec_h0 ec_h1 P X ec_h2 ec_h3 A a h x))

/-- Positive sublinearity on tops. -/
theorem C_mix (ha : 0 ≤ a) (hs : 0 ≤ s) (h : Test.Mix a s x y z) :
    P.C.cost z ≤ a*P.C.cost x + s*P.C.cost y := by
  have h' := P.C_transfer_q852.mix (s := 1/2) (by constructor <;> norm_num)
    (h.rescale (i := 2*a) (j := 2*s) (by ring) (by ring))
  rw [P.C_scale_nonneg (by positivity), P.C_scale_nonneg (by positivity)] at h'
  exact h'.trans_eq (by ring)

theorem C_add_scale_zero (x y : Test K A) :
    P.C.cost (x + y.scale 0) = P.C.cost x :=
  P.C_transfer_q852.cost_congr (by intro L; rw [Test.read_add, y.read_scale_zero, sup_bot_eq])

end System
end WindowPrice
end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_WindowPrice_Recession
attribute [-instance] _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.leaf_hi _root_.OAI.NumberTheory.Beal.Angle.leaf_lo _root_.OAI.NumberTheory.Beal.Angle.mass_side _root_.OAI.NumberTheory.Beal.Calibration.State.scale_ask _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.Chart.len _root_.OAI.NumberTheory.Beal.Jets.freq_zero _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.exact_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.unitDet_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.logBand_hi _root_.OAI.NumberTheory.Beal.NeutralSubstitution.logBand_lo _root_.OAI.NumberTheory.Beal.Packet.markers_zero _root_.OAI.NumberTheory.Beal.Packet.scale_marker _root_.OAI.NumberTheory.Beal.Packet.scale_markers _root_.OAI.NumberTheory.Beal.Packet.scale_tap _root_.OAI.NumberTheory.Beal.Packet.scale_taps _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ScaledModel.Feeds.zero _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.cp_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.cp_one _root_.OAI.NumberTheory.Beal.ScaledModel.cp_zero _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.Sensor.bandAt_scale _root_.OAI.NumberTheory.Beal.Sensor.bandAt_zero _root_.OAI.NumberTheory.Beal.Sensor.prob_scale _root_.OAI.NumberTheory.Beal.Sensor.ratio_bandAt _root_.OAI.NumberTheory.Beal.Sensor.ratio_scale _root_.OAI.NumberTheory.Beal.Weighted.mem_overPrimes _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.off_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.page_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.start_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.tap_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.top_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.weight_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.win_scale _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.abv_ofHom _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Beal.Jets.Fontaine.v_abv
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

/-! ## Dropping denominators -/

namespace Test

theorem Mix.premium {a b : ℝ} {x y z : Test K A} (h : Mix a b x y z)
    (v : FinPlace K) (κ : ℝ) :
    z.premium v κ = x.premium v κ := by
  induction h <;> simp_all

variable [Finite X] [Nonempty X]

theorem read_strip (L : ScaledModel v 0) (x : Test K A) :
    read L x.strip = read L x := by
  induction x using Test.induct2 <;> simp_all
  rfl

theorem read_ub_strip [L.WindowLaws] (x : Test K A) :
    (x.read L).UB (read L x.strip) (Asymptotic.const L.U (x.premium v κ)) := by
  induction x using Test.induct2 with
  | zero =>
    simp only [map_zero]; exact Read.ub_refl _
  | tap =>
    simp; exact Read.ub_refl _
  | win w D h =>
    have hn : 0 ≤ w.slope v κ := (L.val_glob w.ne).nonneg
    have h' := w.read_ub_excess L (h := h) (h' := h) (s := w.slope v κ) (s' := 0)
      (a := 0) (b := w.slope v κ) (D := D)
      (fun _ hr => add_nonneg le_rfl (div_nonneg hn (D.mem_pos hr).le)) (by simp)
    simpa using! h'
  | add _ _ hx hy => simpa using hx.sup hy

end Test

/-! ## Recession -/

omit [NumberField K] in
private theorem extrapolate {x y z : Test K A} (h : Test.Mix 1 1 x y z)
    {t : ℝ} (ht : 0 < t) :
    ∃ r, Test.Mix (1-t) t x r z ∧ Test.Mix 1 t⁻¹ x y r := by
  induction h with
  | zero => exact ⟨0, .zero, .zero⟩
  | run h =>
    refine ⟨_, .run (h.trans ?_), .run le_rfl⟩
    rw [mul_add, mul_inv_cancel_left₀ ht.ne']
    exact le_of_eq (by ring)
  | add _ _ hr hr' =>
    obtain ⟨r, h, hh⟩ := hr
    obtain ⟨r', h', hh'⟩ := hr'
    exact ⟨r+r', h.add h', hh.add hh'⟩

namespace System

variable [Finite X] [Nonempty X]

theorem C_strip (P : System K) (x : Test K A) :
    P.C.cost x.strip = P.C.cost x :=
  P.C_transfer_q852.cost_congr (fun _ => x.read_strip _)

variable [Profiles] (P : System K) (v : FinPlace K) (hκ : 0 < κ)
include hκ

theorem dom_premium (x : Test K A) :
    (P.W v κ).cost x ≤ P.C.cost x + x.premium v κ :=
  ((P.W_transfer v hκ).cost_le_of_ub (fun _ => x.read_ub_strip _)).trans
    (add_le_add_left ((P.dom v hκ x.pure_strip).trans_eq (P.C_strip x)) _)

open scoped Topology in
theorem recession {x y z : Test K A} (h : Test.Mix 1 1 x y z) :
    (P.W v κ).cost z ≤ (P.W v κ).cost x + P.C.cost y := by
  let f (t : ℝ) := (1-t)*(P.W v κ).cost x + P.C.cost y +
    t*(P.C.cost x + x.premium v κ)
  have hf : Continuous f := by unfold f; fun_prop
  have e : f 0 = (P.W v κ).cost x + P.C.cost y := by simp [f]
  rw [← e]
  apply ge_of_tendsto (hf.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi 0)))
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 from zero_lt_one)] with t ht
  obtain ⟨r, hz, hr⟩ := extrapolate h ht.1
  have er : (P.W v κ).cost r ≤ 1 * P.C.cost x + t⁻¹ * P.C.cost y + x.premium v κ :=
    (P.dom_premium v hκ r).trans (add_le_add
      (P.C_mix zero_le_one (inv_nonneg.mpr ht.1.le) hr) (hr.premium v κ).le)
  refine ((P.W_transfer v hκ).mix ⟨ht.1.le, ht.2⟩ hz).trans ?_
  refine (add_le_add_right (mul_le_mul_of_nonneg_left er ht.1.le) _).trans_eq ?_
  unfold f
  rw [mul_add t, mul_add t, mul_inv_cancel_left₀ ht.1.ne']
  ring

/-- Retain smaller tops on one part of the test (e.g. markers).
Only need purity on the other part. -/
theorem recession_add {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) {t : Test K A} (ht : t.Pure)
    (m : Test K A) :
    (P.W v κ).cost (t+m) ≤
      (P.W v κ).cost (m.scale s) + (1-s)*P.C.cost (t+m) + s*P.C.cost t := by
  have h : Test.Mix 1 1 (m.scale s) (m.scale (1-s)) m := by
    simpa using (Test.Mix.scale (r := s) (s := 1-s) (t := 1) (a := 1) (b := 1) m (by ring))
  refine (P.recession v hκ ((Test.Mix.pad_left t).add h)).trans ?_
  have e : (P.W v κ).cost (t.scale 0 + m.scale s) = (P.W v κ).cost (m.scale s) :=
    (P.W_transfer v hκ).cost_congr (fun L => by
      rw [Test.read_add, ht.read_scale_zero, bot_sup_eq])
  rw [e, add_assoc]
  refine add_le_add_right ?_ _
  rw [← P.C_add_scale_zero t m]
  apply P.C_transfer_q852.mix hs
  refine (Test.Mix.refl t s).add ?_
  simpa using (Test.Mix.scale (r := 1) (s := 0) (t := 1-s) (a := 1-s) (b := s) m (by ring))

end System
end WindowPrice
end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_SpectralBound_WarmComparisons
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.SpectralBound

open Calibration Spectral ProbeCalculus WindowPrice Cone Profile
open NumberField OAI.NumberTheory.Transcendence.Arith
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {s : Input K} {q : ℕ} {A : Type} [Fintype A]
variable {S : State s q A} {v : FinPlace K}
variable {z : Scene s} {m : ℕ} {H : ℝ}

private theorem slot_request (hr : Ready z S m H)
    {L : ScaledModel v S.κ} {W : World L.series}
    {x : W.Val (fun _ => S.P.Assign)}
    {r : ℝ} (hr0 : 0 < r)
    (hx : W.Sees (((S.neutralTest z.U).scale r).read L) x)
    (j : A × Fin q) (τ : Gal(K/ℚ)) :
    ∃ slot : W.Val (fun _ => 𝓞 K),
      L.Feeds W S.P.angle.cut ⟨τ,S.band⟩ (r*(S.d j.1 + z.U)) slot ∧
      W.HasTapMod S.P.angle.cut (r*(S.d j.1 + z.U)) 0
        (fun n w => slot n w - ∑ i, s.L (s.slot τ) i * (S.signals z.t).y j (x n w) i) := by
  simp only [State.neutralTest, State.marks, State.lockTest, map_add, Test.read_add,
    World.sees_sup] at hx
  obtain ⟨⟨-,hn⟩,hc,-⟩ := hx
  refine ⟨_, Eval.feeds_scaled hn j ?_ τ, ?_⟩
  · rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hr.top _) hr0.le
  simp only [map_sum, State.scale_ask, Test.read_sum, World.sees_finset_sup_q852,
    State.sees_ask, Finset.mem_univ, forall_true_left] at hc
  exact ((hc.2 j).2 (s.slot τ)).2

private theorem supply (hr : Ready z S m H) (v : FinPlace K) :
    NeutralSubstitution.Supply s (S.signals z.t) (S.neutralTest z.U) S.κ_pos (z.U - z.t) v := by
  intro a ha _ L W x hx j τ
  rw [show (S.signals z.t).t j + (z.U - z.t) = S.d j.1 + z.U by
    simp only [State.signals]; ring]
  rw [map_add, Test.read_add, World.sees_sup] at hx
  obtain ⟨slot, hs, ht⟩ := slot_request hr ha hx.1 j τ
  rw [← sub_sub_cancel slot (fun i w => ∑ k,
    s.L (s.slot τ) k * (S.signals z.t).y j (x i w) k)]
  exact hs.sub (.exact ht)

variable [IsGalois ℚ K] [JetAPI K] [Profiles]

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
private theorem record [Nonempty A] (P : System K)
    (hz : Prepared z) (hr : Ready z S m H)
    (rule : NeutralSubstitution.Rule P s) :
    Record z S m H P.C (fun v => P.W v S.κ) where
  neutral F hd := by
    simp only [State.cost, ← sub_div, ← mul_div_assoc, ← Finset.sum_div, ← add_div]
    apply div_le_div_of_nonneg_right _ hr.denom_pos.le
    have hl : (S.signals z.t).Large s :=
      ⟨fun j => z.width_lt.le.trans (le_add_of_nonneg_left (hr.basal j.1)),
       fun j v => (z.flag_lt v).le.trans (le_add_of_nonneg_left (hr.basal j.1))⟩
    simpa only [State.neutralTest_add, sub_zero, State.fee_neutralTest, State.flagTest]
      using rule _ _ hl (S.neutralTest_pure z.U) S.κ_pos (sub_pos.mpr z.t_lt)
        (.of_forall (supply hr)) z.small F
        (fun v hv => by_contra fun h => hv (z.covers.flag v h).1) hd
  archive v := div_le_div_of_nonneg_right (P.dom v S.κ_pos S.archive_pure) hr.denom_pos.le
  archivePlus v := by
    rw [State.cost, State.cost, ← sub_div, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hr.denom_pos.le
    simpa only [Finset.sum_singleton, State.fee_archivePlus] using
      P.pf_pure S.κ_pos {v} (S.archivePlus_pure m H)
  recession v T ht l h0 hl := by
    have htop := hr.top_pos
    have hs : l / S.top ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg h0 htop.le, (div_le_one htop).mpr hl⟩
    simp only [State.cost, ← mul_div_assoc, ← add_div, add_comm S.marks]
    exact div_le_div_of_nonneg_right
      (P.recession_add v S.κ_pos hs ht.pure_q852 S.marks) hr.denom_pos.le
  near v hv := by
    exact (by rename_i ec_h0 ec_h1 ec_h2 ec_h3 ec_h4 ec_h5 ec_h6; exact ((by (try delta OAI.NumberTheory.Beal.Calibration.State.cost); exact (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.transferLE K ec_h0 (@OAI.NumberTheory.Beal.WindowPrice.System.W K ec_h0 ec_h1 P v (@OAI.NumberTheory.Beal.Calibration.State.κ K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v (@OAI.NumberTheory.Beal.Calibration.State.κ K ec_h0 ec_h1 s q A S)) (fun (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v (@OAI.NumberTheory.Beal.Calibration.State.κ K ec_h0 ec_h1 s q A S)) ↦ @OAI.NumberTheory.Beal.ScaledModel.testPrice K ec_h0 ec_h1 v (@OAI.NumberTheory.Beal.Calibration.State.κ K ec_h0 ec_h1 s q A S) L) (@OAI.NumberTheory.Beal.WindowPrice.System.W_transfer K ec_h0 ec_h1 P v (@OAI.NumberTheory.Beal.Calibration.State.κ K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.κ_pos K ec_h0 ec_h1 s q A S)) (fun (oracle : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 oracle (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_2 K ec_h0 ec_h1 s q A ec_h2 S) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_3 K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_1 K ec_h0 ec_h1 s A ec_h2)) (@OAI.NumberTheory.Beal.SpectralBound.shallow K ec_h0 ec_h1 s q A ec_h2 S (@OAI.NumberTheory.Beal.SpectralBound.Scene.low K ec_h0 ec_h1 s z))) (@OAI.NumberTheory.Beal.Calibration.State.denom K ec_h0 ec_h1 s q A S ec_h2)) (fun (oracle : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OAI.NumberTheory.Beal.SpectralBound.capAt K ec_h0 ec_h1 s q A ec_h2 S (@OAI.NumberTheory.Beal.SpectralBound.Scene.low K ec_h0 ec_h1 s z)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@OAI.NumberTheory.Beal.SpectralBound.Scene.loss K ec_h0 ec_h1 s z v))) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff.div_const K ec_h0 (fun (b : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 b (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_2 K ec_h0 ec_h1 s q A ec_h2 S) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_3 K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_1 K ec_h0 ec_h1 s A ec_h2)) (@OAI.NumberTheory.Beal.SpectralBound.shallow K ec_h0 ec_h1 s q A ec_h2 S (@OAI.NumberTheory.Beal.SpectralBound.Scene.low K ec_h0 ec_h1 s z))) (@id (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff K ec_h0 fun (b : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 b (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_2 K ec_h0 ec_h1 s q A ec_h2 S) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_3 K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_1 K ec_h0 ec_h1 s A ec_h2)) (@OAI.NumberTheory.Beal.SpectralBound.shallow K ec_h0 ec_h1 s q A ec_h2 S (@OAI.NumberTheory.Beal.SpectralBound.Scene.low K ec_h0 ec_h1 s z))) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff.cost K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_2 K ec_h0 ec_h1 s q A ec_h2 S) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_3 K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_1 K ec_h0 ec_h1 s A ec_h2)) (@OAI.NumberTheory.Beal.SpectralBound.shallow K ec_h0 ec_h1 s q A ec_h2 S (@OAI.NumberTheory.Beal.SpectralBound.Scene.low K ec_h0 ec_h1 s z)))) (@OAI.NumberTheory.Beal.Calibration.State.denom K ec_h0 ec_h1 s q A S ec_h2)) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff.const K ec_h0 (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OAI.NumberTheory.Beal.SpectralBound.capAt K ec_h0 ec_h1 s q A ec_h2 S (@OAI.NumberTheory.Beal.SpectralBound.Scene.low K ec_h0 ec_h1 s z)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@OAI.NumberTheory.Beal.SpectralBound.Scene.loss K ec_h0 ec_h1 s z v)))) fun (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v (@OAI.NumberTheory.Beal.Calibration.State.κ K ec_h0 ec_h1 s q A S)) ↦ @OAI.NumberTheory.Beal.SpectralBound.near_lab K ec_h0 ec_h1 s q A ec_h2 S v z m H ec_h3 L (@OAI.NumberTheory.Beal.Profiles.laws ec_h5 K ec_h0 ec_h1 v (@OAI.NumberTheory.Beal.Calibration.State.κ K ec_h0 ec_h1 s q A S) L) ec_h6 hz hv hr))))
  far v hv := by
    exact (by rename_i ec_h0 ec_h1 ec_h2 ec_h3 ec_h4 ec_h5 ec_h6; exact ((by (try delta OAI.NumberTheory.Beal.Calibration.State.cost); exact (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.transferLE K ec_h0 (@OAI.NumberTheory.Beal.WindowPrice.System.W K ec_h0 ec_h1 P v (@OAI.NumberTheory.Beal.Calibration.State.κ K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v (@OAI.NumberTheory.Beal.Calibration.State.κ K ec_h0 ec_h1 s q A S)) (fun (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v (@OAI.NumberTheory.Beal.Calibration.State.κ K ec_h0 ec_h1 s q A S)) ↦ @OAI.NumberTheory.Beal.ScaledModel.testPrice K ec_h0 ec_h1 v (@OAI.NumberTheory.Beal.Calibration.State.κ K ec_h0 ec_h1 s q A S) L) (@OAI.NumberTheory.Beal.WindowPrice.System.W_transfer K ec_h0 ec_h1 P v (@OAI.NumberTheory.Beal.Calibration.State.κ K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.κ_pos K ec_h0 ec_h1 s q A S)) (fun (oracle : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 oracle (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_2 K ec_h0 ec_h1 s q A ec_h2 S) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_3 K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_1 K ec_h0 ec_h1 s A ec_h2)) (@OAI.NumberTheory.Beal.SpectralBound.shallow K ec_h0 ec_h1 s q A ec_h2 S (OAI.NumberTheory.Beal.Echo.depth (@OAI.NumberTheory.Beal.Spectral.Input.band K ec_h0 ec_h1 s) (@OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime K ec_h0 ec_h1 v)))) (@OAI.NumberTheory.Beal.Calibration.State.denom K ec_h0 ec_h1 s q A S ec_h2)) (fun (oracle : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OAI.NumberTheory.Beal.SpectralBound.capAt K ec_h0 ec_h1 s q A ec_h2 S (OAI.NumberTheory.Beal.Echo.depth (@OAI.NumberTheory.Beal.Spectral.Input.band K ec_h0 ec_h1 s) (@OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime K ec_h0 ec_h1 v))) (@OAI.NumberTheory.Beal.Calibration.State.rebate K ec_h0 ec_h1 s q A ec_h2 S (@OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime K ec_h0 ec_h1 v))) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff.div_const K ec_h0 (fun (b : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 b (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_2 K ec_h0 ec_h1 s q A ec_h2 S) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_3 K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_1 K ec_h0 ec_h1 s A ec_h2)) (@OAI.NumberTheory.Beal.SpectralBound.shallow K ec_h0 ec_h1 s q A ec_h2 S (OAI.NumberTheory.Beal.Echo.depth (@OAI.NumberTheory.Beal.Spectral.Input.band K ec_h0 ec_h1 s) (@OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime K ec_h0 ec_h1 v)))) (@id (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff K ec_h0 fun (b : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 b (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_2 K ec_h0 ec_h1 s q A ec_h2 S) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_3 K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_1 K ec_h0 ec_h1 s A ec_h2)) (@OAI.NumberTheory.Beal.SpectralBound.shallow K ec_h0 ec_h1 s q A ec_h2 S (OAI.NumberTheory.Beal.Echo.depth (@OAI.NumberTheory.Beal.Spectral.Input.band K ec_h0 ec_h1 s) (@OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime K ec_h0 ec_h1 v)))) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff.cost K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_2 K ec_h0 ec_h1 s q A ec_h2 S) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_3 K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_1 K ec_h0 ec_h1 s A ec_h2)) (@OAI.NumberTheory.Beal.SpectralBound.shallow K ec_h0 ec_h1 s q A ec_h2 S (OAI.NumberTheory.Beal.Echo.depth (@OAI.NumberTheory.Beal.Spectral.Input.band K ec_h0 ec_h1 s) (@OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime K ec_h0 ec_h1 v))))) (@OAI.NumberTheory.Beal.Calibration.State.denom K ec_h0 ec_h1 s q A S ec_h2)) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff.const K ec_h0 (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OAI.NumberTheory.Beal.SpectralBound.capAt K ec_h0 ec_h1 s q A ec_h2 S (OAI.NumberTheory.Beal.Echo.depth (@OAI.NumberTheory.Beal.Spectral.Input.band K ec_h0 ec_h1 s) (@OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime K ec_h0 ec_h1 v))) (@OAI.NumberTheory.Beal.Calibration.State.rebate K ec_h0 ec_h1 s q A ec_h2 S (@OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime K ec_h0 ec_h1 v)))) fun (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v (@OAI.NumberTheory.Beal.Calibration.State.κ K ec_h0 ec_h1 s q A S)) ↦ @OAI.NumberTheory.Beal.SpectralBound.far_lab K ec_h0 ec_h1 s q A ec_h2 S v z m H ec_h3 ec_h4 L (@OAI.NumberTheory.Beal.Profiles.laws ec_h5 K ec_h0 ec_h1 v (@OAI.NumberTheory.Beal.Calibration.State.κ K ec_h0 ec_h1 s q A S) L) ec_h6 hv hr))))
  exchange v hv := by
    exact (by rename_i ec_h0 ec_h1 ec_h2 ec_h3 ec_h4 ec_h5 ec_h6; exact ((by (try delta OAI.NumberTheory.Beal.Calibration.State.cost); exact (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.transferLE K ec_h0 (@OAI.NumberTheory.Beal.WindowPrice.System.W K ec_h0 ec_h1 P v (@OAI.NumberTheory.Beal.Calibration.State.κ K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v (@OAI.NumberTheory.Beal.Calibration.State.κ K ec_h0 ec_h1 s q A S)) (fun (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v (@OAI.NumberTheory.Beal.Calibration.State.κ K ec_h0 ec_h1 s q A S)) ↦ @OAI.NumberTheory.Beal.ScaledModel.testPrice K ec_h0 ec_h1 v (@OAI.NumberTheory.Beal.Calibration.State.κ K ec_h0 ec_h1 s q A S) L) (@OAI.NumberTheory.Beal.WindowPrice.System.W_transfer K ec_h0 ec_h1 P v (@OAI.NumberTheory.Beal.Calibration.State.κ K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.κ_pos K ec_h0 ec_h1 s q A S)) (fun (oracle : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 oracle (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S))
    (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_2 K ec_h0 ec_h1 s q A ec_h2 S) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_3 K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_1 K ec_h0 ec_h1 s A ec_h2)) (@OAI.NumberTheory.Beal.Calibration.State.flagTest K ec_h0 ec_h1 s q A ec_h2 S (@OAI.NumberTheory.Beal.SpectralBound.Scene.U K ec_h0 ec_h1 s z) (@OAI.NumberTheory.Beal.SpectralBound.Scene.t K ec_h0 ec_h1 s z) v)) (@OAI.NumberTheory.Beal.Calibration.State.denom K ec_h0 ec_h1 s q A S ec_h2)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 oracle (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_2 K ec_h0 ec_h1 s q A ec_h2 S) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_3 K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)
    (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_1 K ec_h0 ec_h1 s A ec_h2)) (@OAI.NumberTheory.Beal.Calibration.State.archivePlus K ec_h0 ec_h1 s q A ec_h2 S m H)) (@OAI.NumberTheory.Beal.Calibration.State.denom K ec_h0 ec_h1 s q A S ec_h2))) (@OAI.NumberTheory.Beal.Calibration.State.resCost K ec_h0 ec_h1 s q A S ec_h2 (@OAI.NumberTheory.Beal.Calibration.Act.idle K ec_h0 (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) m H)) (@OAI.NumberTheory.Beal.SpectralBound.Scene.gain K ec_h0 ec_h1 s z v)) (fun (oracle : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 oracle (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_2 K ec_h0 ec_h1 s q A ec_h2 S) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_3 K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_1 K ec_h0 ec_h1 s A ec_h2)) (@OAI.NumberTheory.Beal.Calibration.State.mixTest K ec_h0 ec_h1 s q A ec_h2 S
    (@OAI.NumberTheory.Beal.SpectralBound.Scene.U K ec_h0 ec_h1 s z) (@OAI.NumberTheory.Beal.SpectralBound.Scene.t K ec_h0 ec_h1 s z) v)) (@OAI.NumberTheory.Beal.Calibration.State.denom K ec_h0 ec_h1 s q A S ec_h2)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 oracle (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_2 K ec_h0 ec_h1 s q A ec_h2 S) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_3 K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_1 K ec_h0 ec_h1 s A ec_h2)) (@OAI.NumberTheory.Beal.Calibration.State.archive K ec_h0 ec_h1 s q A ec_h2 S)) (@OAI.NumberTheory.Beal.Calibration.State.denom K ec_h0 ec_h1 s q A S ec_h2))) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff.add K ec_h0 (fun (b : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HDiv.hDiv Real Real Real (@instHDiv Real
    (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 b (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_2 K ec_h0 ec_h1 s q A ec_h2 S) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_3 K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_1 K ec_h0 ec_h1 s A ec_h2)) (@OAI.NumberTheory.Beal.Calibration.State.flagTest K ec_h0 ec_h1 s q A ec_h2 S (@OAI.NumberTheory.Beal.SpectralBound.Scene.U K ec_h0 ec_h1 s z) (@OAI.NumberTheory.Beal.SpectralBound.Scene.t K ec_h0 ec_h1 s z) v)) (@OAI.NumberTheory.Beal.Calibration.State.denom K ec_h0 ec_h1 s q A S ec_h2)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 b (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_2 K ec_h0 ec_h1 s q A ec_h2 S)
    (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_3 K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_1 K ec_h0 ec_h1 s A ec_h2)) (@OAI.NumberTheory.Beal.Calibration.State.archivePlus K ec_h0 ec_h1 s q A ec_h2 S m H)) (@OAI.NumberTheory.Beal.Calibration.State.denom K ec_h0 ec_h1 s q A S ec_h2))) (@OAI.NumberTheory.Beal.Calibration.State.resCost K ec_h0 ec_h1 s q A S ec_h2 (@OAI.NumberTheory.Beal.Calibration.Act.idle K ec_h0 (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) m H)) (fun (b : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @OAI.NumberTheory.Beal.SpectralBound.Scene.gain K ec_h0 ec_h1 s z v) (@id (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff K ec_h0 fun (b : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 b (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S))
    (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_2 K ec_h0 ec_h1 s q A ec_h2 S) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_3 K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_1 K ec_h0 ec_h1 s A ec_h2)) (@OAI.NumberTheory.Beal.Calibration.State.flagTest K ec_h0 ec_h1 s q A ec_h2 S (@OAI.NumberTheory.Beal.SpectralBound.Scene.U K ec_h0 ec_h1 s z) (@OAI.NumberTheory.Beal.SpectralBound.Scene.t K ec_h0 ec_h1 s z) v)) (@OAI.NumberTheory.Beal.Calibration.State.denom K ec_h0 ec_h1 s q A S ec_h2)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 b (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_2 K ec_h0 ec_h1 s q A ec_h2 S) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_3 K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)
    (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_1 K ec_h0 ec_h1 s A ec_h2)) (@OAI.NumberTheory.Beal.Calibration.State.archivePlus K ec_h0 ec_h1 s q A ec_h2 S m H)) (@OAI.NumberTheory.Beal.Calibration.State.denom K ec_h0 ec_h1 s q A S ec_h2))) (@OAI.NumberTheory.Beal.Calibration.State.resCost K ec_h0 ec_h1 s q A S ec_h2 (@OAI.NumberTheory.Beal.Calibration.Act.idle K ec_h0 (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) m H)) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff.sub K ec_h0 (fun (b : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 b (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_2 K ec_h0 ec_h1 s q A ec_h2 S) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_3 K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_1 K ec_h0 ec_h1 s A ec_h2)) (@OAI.NumberTheory.Beal.Calibration.State.flagTest K ec_h0 ec_h1 s q A ec_h2 S
    (@OAI.NumberTheory.Beal.SpectralBound.Scene.U K ec_h0 ec_h1 s z) (@OAI.NumberTheory.Beal.SpectralBound.Scene.t K ec_h0 ec_h1 s z) v)) (@OAI.NumberTheory.Beal.Calibration.State.denom K ec_h0 ec_h1 s q A S ec_h2)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 b (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_2 K ec_h0 ec_h1 s q A ec_h2 S) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_3 K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_1 K ec_h0 ec_h1 s A ec_h2)) (@OAI.NumberTheory.Beal.Calibration.State.archivePlus K ec_h0 ec_h1 s q A ec_h2 S m H)) (@OAI.NumberTheory.Beal.Calibration.State.denom K ec_h0 ec_h1 s q A S ec_h2))) (fun (b : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @OAI.NumberTheory.Beal.Calibration.State.resCost K ec_h0 ec_h1 s q A S ec_h2 (@OAI.NumberTheory.Beal.Calibration.Act.idle K ec_h0 (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) m H) (@id (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff K ec_h0 fun
    (b : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 b (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_2 K ec_h0 ec_h1 s q A ec_h2 S) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_3 K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_1 K ec_h0 ec_h1 s A ec_h2)) (@OAI.NumberTheory.Beal.Calibration.State.flagTest K ec_h0 ec_h1 s q A ec_h2 S (@OAI.NumberTheory.Beal.SpectralBound.Scene.U K ec_h0 ec_h1 s z) (@OAI.NumberTheory.Beal.SpectralBound.Scene.t K ec_h0 ec_h1 s z) v)) (@OAI.NumberTheory.Beal.Calibration.State.denom K ec_h0 ec_h1 s q A S ec_h2)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 b (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter
    (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_2 K ec_h0 ec_h1 s q A ec_h2 S) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_3 K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_1 K ec_h0 ec_h1 s A ec_h2)) (@OAI.NumberTheory.Beal.Calibration.State.archivePlus K ec_h0 ec_h1 s q A ec_h2 S m H)) (@OAI.NumberTheory.Beal.Calibration.State.denom K ec_h0 ec_h1 s q A S ec_h2))) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff.add K ec_h0 (fun (b : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 b (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_2 K ec_h0 ec_h1 s q A ec_h2 S) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_3 K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter
    (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_1 K ec_h0 ec_h1 s A ec_h2)) (@OAI.NumberTheory.Beal.Calibration.State.flagTest K ec_h0 ec_h1 s q A ec_h2 S (@OAI.NumberTheory.Beal.SpectralBound.Scene.U K ec_h0 ec_h1 s z) (@OAI.NumberTheory.Beal.SpectralBound.Scene.t K ec_h0 ec_h1 s z) v)) (@OAI.NumberTheory.Beal.Calibration.State.denom K ec_h0 ec_h1 s q A S ec_h2)) (fun (b : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 b (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_2 K ec_h0 ec_h1 s q A ec_h2 S) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_3 K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_1 K ec_h0 ec_h1 s A ec_h2)) (@OAI.NumberTheory.Beal.Calibration.State.archivePlus K ec_h0 ec_h1 s q A ec_h2 S m H))
    (@OAI.NumberTheory.Beal.Calibration.State.denom K ec_h0 ec_h1 s q A S ec_h2)) (@id (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff K ec_h0 fun (b : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 b (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_2 K ec_h0 ec_h1 s q A ec_h2 S) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_3 K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_1 K ec_h0 ec_h1 s A ec_h2)) (@OAI.NumberTheory.Beal.Calibration.State.flagTest K ec_h0 ec_h1 s q A ec_h2 S (@OAI.NumberTheory.Beal.SpectralBound.Scene.U K ec_h0 ec_h1 s z) (@OAI.NumberTheory.Beal.SpectralBound.Scene.t K ec_h0 ec_h1 s z) v)) (@OAI.NumberTheory.Beal.Calibration.State.denom K ec_h0 ec_h1 s q A S ec_h2)) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff.div_const K ec_h0 (fun (b : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 b
    (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_2 K ec_h0 ec_h1 s q A ec_h2 S) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_3 K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_1 K ec_h0 ec_h1 s A ec_h2)) (@OAI.NumberTheory.Beal.Calibration.State.flagTest K ec_h0 ec_h1 s q A ec_h2 S (@OAI.NumberTheory.Beal.SpectralBound.Scene.U K ec_h0 ec_h1 s z) (@OAI.NumberTheory.Beal.SpectralBound.Scene.t K ec_h0 ec_h1 s z) v)) (@id (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff K ec_h0 fun (b : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 b (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_2 K ec_h0 ec_h1 s q A ec_h2 S) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_3 K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q
    (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_1 K ec_h0 ec_h1 s A ec_h2)) (@OAI.NumberTheory.Beal.Calibration.State.flagTest K ec_h0 ec_h1 s q A ec_h2 S (@OAI.NumberTheory.Beal.SpectralBound.Scene.U K ec_h0 ec_h1 s z) (@OAI.NumberTheory.Beal.SpectralBound.Scene.t K ec_h0 ec_h1 s z) v)) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff.cost K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_2 K ec_h0 ec_h1 s q A ec_h2 S) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_3 K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_1 K ec_h0 ec_h1 s A ec_h2)) (@OAI.NumberTheory.Beal.Calibration.State.flagTest K ec_h0 ec_h1 s q A ec_h2 S (@OAI.NumberTheory.Beal.SpectralBound.Scene.U K ec_h0 ec_h1 s z) (@OAI.NumberTheory.Beal.SpectralBound.Scene.t K ec_h0 ec_h1 s z) v))) (@OAI.NumberTheory.Beal.Calibration.State.denom K ec_h0 ec_h1 s q A S ec_h2)))
    (@id (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff K ec_h0 fun (b : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 b (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_2 K ec_h0 ec_h1 s q A ec_h2 S) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_3 K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_1 K ec_h0 ec_h1 s A ec_h2)) (@OAI.NumberTheory.Beal.Calibration.State.archivePlus K ec_h0 ec_h1 s q A ec_h2 S m H)) (@OAI.NumberTheory.Beal.Calibration.State.denom K ec_h0 ec_h1 s q A S ec_h2)) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff.div_const K ec_h0 (fun (b : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 b (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S))
    (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_2 K ec_h0 ec_h1 s q A ec_h2 S) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_3 K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_1 K ec_h0 ec_h1 s A ec_h2)) (@OAI.NumberTheory.Beal.Calibration.State.archivePlus K ec_h0 ec_h1 s q A ec_h2 S m H)) (@id (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff K ec_h0 fun (b : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 b (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_2 K ec_h0 ec_h1 s q A ec_h2 S) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_3 K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_1 K ec_h0 ec_h1 s A ec_h2)) (@OAI.NumberTheory.Beal.Calibration.State.archivePlus K ec_h0 ec_h1 s q A ec_h2 S m H))
    (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff.cost K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_2 K ec_h0 ec_h1 s q A ec_h2 S) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_3 K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_1 K ec_h0 ec_h1 s A ec_h2)) (@OAI.NumberTheory.Beal.Calibration.State.archivePlus K ec_h0 ec_h1 s q A ec_h2 S m H))) (@OAI.NumberTheory.Beal.Calibration.State.denom K ec_h0 ec_h1 s q A S ec_h2))))) (@id (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff K ec_h0 fun (b : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @OAI.NumberTheory.Beal.Calibration.State.resCost K ec_h0 ec_h1 s q A S ec_h2 (@OAI.NumberTheory.Beal.Calibration.Act.idle K ec_h0 (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) m H) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff.const K ec_h0 (@OAI.NumberTheory.Beal.Calibration.State.resCost K ec_h0 ec_h1 s q A S ec_h2 (@OAI.NumberTheory.Beal.Calibration.Act.idle K ec_h0 (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) m H)))))
    (@id (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff K ec_h0 fun (b : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @OAI.NumberTheory.Beal.SpectralBound.Scene.gain K ec_h0 ec_h1 s z v) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff.const K ec_h0 (@OAI.NumberTheory.Beal.SpectralBound.Scene.gain K ec_h0 ec_h1 s z v)))) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff.add K ec_h0 (fun (b : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 b (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_2 K ec_h0 ec_h1 s q A ec_h2 S) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_3 K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_1 K ec_h0 ec_h1 s A ec_h2)) (@OAI.NumberTheory.Beal.Calibration.State.mixTest K ec_h0 ec_h1 s q A ec_h2 S (@OAI.NumberTheory.Beal.SpectralBound.Scene.U K ec_h0 ec_h1 s z) (@OAI.NumberTheory.Beal.SpectralBound.Scene.t K ec_h0 ec_h1 s z) v))
    (@OAI.NumberTheory.Beal.Calibration.State.denom K ec_h0 ec_h1 s q A S ec_h2)) (fun (b : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 b (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_2 K ec_h0 ec_h1 s q A ec_h2 S) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_3 K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_1 K ec_h0 ec_h1 s A ec_h2)) (@OAI.NumberTheory.Beal.Calibration.State.archive K ec_h0 ec_h1 s q A ec_h2 S)) (@OAI.NumberTheory.Beal.Calibration.State.denom K ec_h0 ec_h1 s q A S ec_h2)) (@id (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff K ec_h0 fun (b : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 b (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter
    (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_2 K ec_h0 ec_h1 s q A ec_h2 S) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_3 K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_1 K ec_h0 ec_h1 s A ec_h2)) (@OAI.NumberTheory.Beal.Calibration.State.mixTest K ec_h0 ec_h1 s q A ec_h2 S (@OAI.NumberTheory.Beal.SpectralBound.Scene.U K ec_h0 ec_h1 s z) (@OAI.NumberTheory.Beal.SpectralBound.Scene.t K ec_h0 ec_h1 s z) v)) (@OAI.NumberTheory.Beal.Calibration.State.denom K ec_h0 ec_h1 s q A S ec_h2)) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff.div_const K ec_h0 (fun (b : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 b (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_2 K ec_h0 ec_h1 s q A ec_h2 S) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_3 K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q
    (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_1 K ec_h0 ec_h1 s A ec_h2)) (@OAI.NumberTheory.Beal.Calibration.State.mixTest K ec_h0 ec_h1 s q A ec_h2 S (@OAI.NumberTheory.Beal.SpectralBound.Scene.U K ec_h0 ec_h1 s z) (@OAI.NumberTheory.Beal.SpectralBound.Scene.t K ec_h0 ec_h1 s z) v)) (@id (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff K ec_h0 fun (b : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 b (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_2 K ec_h0 ec_h1 s q A ec_h2 S) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_3 K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_1 K ec_h0 ec_h1 s A ec_h2)) (@OAI.NumberTheory.Beal.Calibration.State.mixTest K ec_h0 ec_h1 s q A ec_h2 S (@OAI.NumberTheory.Beal.SpectralBound.Scene.U K ec_h0 ec_h1 s z) (@OAI.NumberTheory.Beal.SpectralBound.Scene.t K ec_h0 ec_h1 s z) v))
    (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff.cost K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_2 K ec_h0 ec_h1 s q A ec_h2 S) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_3 K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_1 K ec_h0 ec_h1 s A ec_h2)) (@OAI.NumberTheory.Beal.Calibration.State.mixTest K ec_h0 ec_h1 s q A ec_h2 S (@OAI.NumberTheory.Beal.SpectralBound.Scene.U K ec_h0 ec_h1 s z) (@OAI.NumberTheory.Beal.SpectralBound.Scene.t K ec_h0 ec_h1 s z) v))) (@OAI.NumberTheory.Beal.Calibration.State.denom K ec_h0 ec_h1 s q A S ec_h2))) (@id (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff K ec_h0 fun (b : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 b (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S))
    (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_2 K ec_h0 ec_h1 s q A ec_h2 S) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_3 K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_1 K ec_h0 ec_h1 s A ec_h2)) (@OAI.NumberTheory.Beal.Calibration.State.archive K ec_h0 ec_h1 s q A ec_h2 S)) (@OAI.NumberTheory.Beal.Calibration.State.denom K ec_h0 ec_h1 s q A S ec_h2)) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff.div_const K ec_h0 (fun (b : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 b (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_2 K ec_h0 ec_h1 s q A ec_h2 S) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_3 K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_1 K ec_h0 ec_h1 s A ec_h2))
    (@OAI.NumberTheory.Beal.Calibration.State.archive K ec_h0 ec_h1 s q A ec_h2 S)) (@id (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff K ec_h0 fun (b : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 b (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_2 K ec_h0 ec_h1 s q A ec_h2 S) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_3 K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_1 K ec_h0 ec_h1 s A ec_h2)) (@OAI.NumberTheory.Beal.Calibration.State.archive K ec_h0 ec_h1 s q A ec_h2 S)) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff.cost K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_2 K ec_h0 ec_h1 s q A ec_h2 S) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_3 K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q
    (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_1 K ec_h0 ec_h1 s A ec_h2)) (@OAI.NumberTheory.Beal.Calibration.State.archive K ec_h0 ec_h1 s q A ec_h2 S))) (@OAI.NumberTheory.Beal.Calibration.State.denom K ec_h0 ec_h1 s q A S ec_h2)))) fun (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v (@OAI.NumberTheory.Beal.Calibration.State.κ K ec_h0 ec_h1 s q A S)) ↦ @OAI.NumberTheory.Beal.SpectralBound.exchange_lab K ec_h0 ec_h1 s q A ec_h2 S v L z m H ec_h6 (@OAI.NumberTheory.Beal.Profiles.laws ec_h5 K ec_h0 ec_h1 v (@OAI.NumberTheory.Beal.Calibration.State.κ K ec_h0 ec_h1 s q A S) L) hz hv hr))))

theorem source_q852_oai (P : System K) (s : Input K) (rule : NeutralSubstitution.Rule P s) :
    Source s P.C := by
  obtain ⟨z,hz⟩ := exists_prepared s
  exact ⟨z, fun S m H hr => ⟨_, record P hz hr rule⟩⟩

end OAI.NumberTheory.Beal.SpectralBound
end
end

theorem solution : type_of% @OAI.NumberTheory.Beal.SpectralBound.source_q852_oai := @OAI.NumberTheory.Beal.SpectralBound.source_q852_oai
