-- Prove2me | solution 1 for OAI.NumberTheory.Beal.SpectralBound.bound_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:57:07.013923+00:00
-- url     : https://prove2.me/submissions/a289abe6-8eeb-40cf-8c76-85957e328388

import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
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
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Nat.Squarefree
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.Tactic.DeriveFintype
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_6b.hex_8b.Def_OAIQ852BL009
import Definitions.hex_02.hex_b5.Def_OAIQ852BL010
import Theorems.hex_78.hex_09.Thm_OAI_NumberTheory_Beal_Calibration_State_Regular_q_pos_q852
import Theorems.hex_6d.hex_25.Thm_OAI_NumberTheory_Beal_Calibration_State_denom_pos_q852
import Theorems.hex_e0.hex_c6.Thm_OAI_NumberTheory_Beal_Calibration_State_taps_taps_q852
import Theorems.hex_80.hex_99.Thm_OAI_NumberTheory_Beal_Rate_Ladder_Fits_above_q852
import Theorems.hex_ca.hex_f7.Thm_OAI_NumberTheory_Beal_Rate_Ladder_Fits_add_q852
import Theorems.hex_84.hex_2f.Thm_OAI_NumberTheory_Beal_Rate_Ladder_Fits_below_q852
import Theorems.hex_f9.hex_6d.Thm_OAI_NumberTheory_Beal_Rate_Ladder_Fits_div_q852
import Theorems.hex_f5.hex_0e.Thm_OAI_NumberTheory_Beal_Rate_Ladder_Fits_home_q852
import Theorems.hex_90.hex_2d.Thm_OAI_NumberTheory_Beal_Rate_Ladder_Fits_inter_q852
import Theorems.hex_23.hex_f0.Thm_OAI_NumberTheory_Beal_Rate_Ladder_Fits_le_q852
import Theorems.hex_d3.hex_07.Thm_OAI_NumberTheory_Beal_Rate_Ladder_Fits_lit_q852
import Theorems.hex_ca.hex_cb.Thm_OAI_NumberTheory_Beal_Rate_Ladder_Fits_mul_q852
import Theorems.hex_44.hex_25.Thm_OAI_NumberTheory_Beal_Rate_Ladder_Fits_natNN_q852
import Theorems.hex_da.hex_fc.Thm_OAI_NumberTheory_Beal_Rate_Ladder_Fits_viaN_q852
import Theorems.hex_34.hex_40.Thm_OAI_NumberTheory_Beal_Rate_Ladder_Fits_zero_q852
import Theorems.hex_6c.hex_bf.Thm_OAI_NumberTheory_Beal_Rate_Ladder_Helper_eqToGe_q852
import Theorems.hex_63.hex_af.Thm_OAI_NumberTheory_Beal_Rate_Ladder_Helper_eqToLe_q852
import Theorems.hex_e4.hex_06.Thm_OAI_NumberTheory_Beal_Rate_Ladder_Helper_nToLe_q852

section
-- module Solutions.OAIQ852BL.Transcendence_Arith_Adelic_Defs
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Adelic averaging by embeddings

For algebraic K/ℚ, `Emb K` indexes places with multiplicities: all embeddings at
infinity and at each rational prime. We use embeddings rather than places so one
may work in a fixed normed, algebraically closed field (`closureAt`; also its completion
`completedAt`) for each rational place. In particular finite restriction only
needs counting embeddings.

`Emb.mean K` integrates real place costs with the usual height normalization,
without having to keep track of number field of definition. It is positive on data
dominated by a summable function downstairs on places of ℚ (`Emb.light`).
We only need finite additivity and agreement on number fields.
We use no σ-additivity, to allow arbitrary bounded functions on embeddings over
a rational place without measurability hypotheses. Nor do we assume any Galois
invariance on such arbitrary functions.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

namespace Emb

/-! ## A linear summation functional -/

open Filter Topology

/-! ## Restricting embeddings -/

open scoped BigOperators

section

variable {E F A : Type*} [Field E] [Field F] [Field A]

lemma card_fiber_comp [CharZero E] [Algebra E F] [FiniteDimensional E F] [IsAlgClosed A]
    (σ : E →+* A) :
    Nat.card {τ : F →+* A // τ.comp (algebraMap E F) = σ} = Module.finrank E F := by
  let := σ.toAlgebra
  let e : {τ : F →+* A // τ.comp (algebraMap E F) = σ} ≃ (F →ₐ[E] A) :=
    { toFun := fun τ ↦ { τ.val with commutes' := RingHom.congr_fun τ.property }
      invFun := fun τ ↦ ⟨τ.toRingHom, τ.comp_algebraMap⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, AlgHom.card]

variable [NumberField E] [NumberField F] [CharZero A] [IsAlgClosed A]

lemma expect_comp (i : E →+* F) (f : (E →+* A) → ℝ) :
    𝔼 τ : F →+* A, f (τ.comp i) = 𝔼 σ, f σ := by
  classical
  let := i.toAlgebra
  have fibers (σ : E →+* A) :
      Fintype.card {τ : F →+* A // τ.comp i = σ} = Module.finrank E F := by
    rw [Fintype.card_eq_nat_card]
    exact card_fiber_comp σ
  apply mul_left_cancel₀ (show (Fintype.card (F →+* A) : ℝ) ≠ 0 from by positivity)
  rw [Fintype.card_mul_expect, ← Fintype.sum_fiberwise' (fun τ : F →+* A ↦ τ.comp i) f]
  simp only [Finset.sum_const, Finset.card_univ, fibers, nsmul_eq_mul]
  rw [← Finset.mul_sum, ← Fintype.card_mul_expect]
  rw [NumberField.Embeddings.card, NumberField.Embeddings.card,
    ← Module.finrank_mul_finrank ℚ E F, Nat.cast_mul,
    ← mul_assoc, mul_comm (Module.finrank E F : ℝ)]

end

/-! ## Local mean via finite subextensions -/

/-! ## Global mean -/

end Emb
end OAI.NumberTheory.Transcendence.Arith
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

lemma hasFiniteMulSupport {x : K} (hx : x ≠ 0) :
    Function.HasFiniteMulSupport (fun v : Place K => v.abv x) :=
  eventually_cofinite.mp (eventually_one hx)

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
-- module Solutions.OAIQ852BL.Beal_Rate
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
theorem r_neg (i) : s.r (-i) = (s.r i)⁻¹ := by simp only [r_eq, zpow_neg]
theorem log_big' : 10^30 ≤ Real.log (s.r 1) := s.r_one ▸ s.log_big

theorem n_strictMono : StrictMono s.n := by
  intro i j h
  rw [n_eq, n_eq]
  exact Nat.pow_lt_pow_right s.one_lt_base h

theorem n_one : s.n 1 = s.base := by rw [n_eq, pow_one]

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

theorem both {x : ℝ} (h : 0 < x) :
    ∀ᶠ s : Rate in atTop, s.r (-1) ≤ x ∧ x ≤ s.r 1 :=
  (small h).and (big_r x)

end Rate

end

end OAI.NumberTheory.Beal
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
-- module Solutions.OAIQ852BL.Beal_Packet_Laws
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Calibration.State.X_splice _root_.OAI.NumberTheory.Beal.Calibration.State.Z_splice _root_.OAI.NumberTheory.Beal.Calibration.State.scale_ask _root_.OAI.NumberTheory.Beal.Calibration.State.splice_splice _root_.OAI.NumberTheory.Beal.Calibration.Tree.Frame.slots_erase _root_.OAI.NumberTheory.Beal.Cone.Sector.dot_up _root_.OAI.NumberTheory.Beal.Cone.Sector.dot_zero _root_.OAI.NumberTheory.Beal.Cone.Sector.w_empty _root_.OAI.NumberTheory.Beal.Cone.Sector.w_singleton _root_.OAI.NumberTheory.Beal.Cone.Sector.width_const _root_.OAI.NumberTheory.Beal.Jets.Chart.len _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.LocalModel.μShape_id _root_.OAI.NumberTheory.Beal.NeutralSubstitution.logBand_hi _root_.OAI.NumberTheory.Beal.NeutralSubstitution.logBand_lo _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mk_rep _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.res_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.typed_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.res_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.has_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.Sensor.bandAt_scale _root_.OAI.NumberTheory.Beal.Sensor.bandAt_zero _root_.OAI.NumberTheory.Beal.Sensor.prob_scale _root_.OAI.NumberTheory.Beal.Sensor.ratio_bandAt _root_.OAI.NumberTheory.Beal.Sensor.ratio_scale _root_.OAI.NumberTheory.Beal.Width.Family.packet_angle _root_.OAI.NumberTheory.Beal.Width.Family.packet_leaf _root_.OAI.NumberTheory.Beal.Width.Family.packet_stage _root_.OAI.NumberTheory.Beal.Width.widen_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.strip _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.win_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pure_strip _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.strip_run _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero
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

lemma expect_pi_eval {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] [Fintype (∀ i, X i)]
    (i : ι) (f : X i → ℝ) :
    𝔼 x : (∀ i, X i), f (x i) = 𝔼 y, f y := by
  classical
  calc
    _ = 𝔼 p : X i × ((j : {j // j ≠ i}) → X j), f p.1 :=
      Fintype.expect_equiv (Equiv.piSplitAt i X) _ _ (fun _ => rfl)
    _ = _ := by rw [← Finset.univ_product_univ, Finset.expect_product]; simp

lemma expect_log_le {ι : Type*} [Fintype ι] [Nonempty ι] {f : ι → ℝ}
    (hf : ∀ i, 0 < f i) :
    (𝔼 i, Real.log (f i)) ≤ Real.log (𝔼 i, f i) := by
  have h := strictConcaveOn_log_Ioi.concaveOn.le_map_sum
    (t := Finset.univ) (p := f) (w := fun _ => (Fintype.card ι : ℝ)⁻¹)
    (by intros; positivity) (by simp) (fun i _ => hf i)
  simpa only [Finset.expect_eq_sum_div_card, Finset.card_univ, smul_eq_mul, ← Finset.mul_sum,
    div_eq_inv_mul] using h

namespace Angle
variable (g : Angle) (D : Band)

lemma leaf_scale (c : ℝ) (hc : 0 < c) :
    g.leaf (D.scale c hc) = (g.leaf D).scale c hc := by
  ext <;> simp <;> ring

lemma leaf_len_ge : D.len ≤ (g.leaf D).len := by
  apply Real.log_le_log (div_pos D.hi_pos D.pos)
  rw [div_le_div_iff₀ D.pos (g.leaf D).pos, leaf_lo, leaf_hi]
  nlinarith [mul_pos (mul_pos g.pos D.pos) D.hi_pos]

end Angle

variable {K : Type} [Field K] [NumberField K] {q : ℕ} {A : Type}

namespace Packet
variable (P : Packet K q A) [Fintype A]

omit [NumberField K] in
lemma expect_sig [Fintype P.Assign] (a : A) (b : Bool) (i : Fin q) (f : 𝓞 K → ℝ) :
    (𝔼 x, f (P.sig a b i x)) = 𝔼 y, f ((P.leaf a).sig y i) := by
  let f' (y : (P.leaf a).α) := f ((P.leaf a).sig y i)
  exact (expect_pi_eval (X := fun a => Bool → (P.leaf a).α) a (fun x => f' (x b))).trans
    (expect_pi_eval (X := fun _ => (P.leaf a).α) b f')

lemma markerWin_rms (a : A) (s : Slot K) (b : Bool) (i : Fin q) :
    (P.markerWin a s b i).rms =
      Real.log (1 + 𝔼 σ : K →+* ℂ, 𝔼 x, ‖σ ((P.leaf a).sig x i)‖ ^ 2) / 2 := by
  simp [markerWin, Win.marker, Win.rms]
  congr 2
  refine Eq.trans ?_ (OAI.NumberTheory.Transcendence.Arith.Emb.expect_comp (s.σ⁻¹).toRingHom _)
  refine Finset.expect_congr rfl fun σ _ => ?_
  let := Fintype.ofFinite P.Assign
  exact P.expect_sig a b i (fun y => ‖σ (s.σ⁻¹ • y)‖ ^ 2)

lemma fee_marker_le (a : A) (s : Slot K) (h : ℝ) {ε : ℝ} (sh : (P.leaf a).Shaped ε) :
    let D := P.angle.leaf s.band
    (P.marker a s h).fee ≤
      2 * P.angle.ω * q * D.width *
        (psi (D.lo / D.hi) +
          ((P.leaf a).width + OAI.NumberTheory.ABC.logRootDiscriminant K / 2 - Real.log (2 * Real.pi * Real.exp 1) / 2 + ε)) := by
  intro D
  let W (i : Fin q) := 1 + 𝔼 σ : K →+* ℂ, 𝔼 x, ‖σ ((P.leaf a).sig x i)‖ ^ 2
  have price : (P.marker a s h).fee =
      2 * ∑ i, (P.angle.ω * D.width * (psi (D.lo / D.hi) + Real.log (W i) / 2)) := by
    have cm (b : Bool) (i : Fin q) : (P.markerWin a s b i).cut.I.mass = P.angle.ω :=
      P.angle.mass_side b
    simp [marker, Test.win, markerWin_rms, cm, W, D, two_mul]
  rw [price]
  obtain rfl | hq := eq_or_ne q 0
  · simp
  have : NeZero q := ⟨hq⟩
  rw [← Finset.mul_sum, ← Fintype.card_mul_expect, Fintype.card_fin,
    Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty, ← Finset.expect_div]
  simp only [← mul_assoc]
  rw [mul_right_comm (2 * P.angle.ω) D.width (q:ℝ)]
  have hω := P.angle.omega_pos
  have hD := D.width_pos
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add le_rfl
  have hW (i) : 0 < W i := by unfold W; positivity
  refine (div_le_div_of_nonneg_right (expect_log_le hW) (by norm_num)).trans ?_
  unfold W
  rw [Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty]
  exact sh

end Packet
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

theorem h_nonneg : 0 ≤ S.h :=
  Finset.expect_nonneg fun _ _ => Nat.cast_nonneg _

namespace Regular

variable {S} {g : Rate} {ε : ℝ} (hr : S.Regular g ε)
include hr

theorem denom_pos [Nonempty A] : 0 < S.denom := S.denom_pos_q852 hr.q_pos_q852

theorem h_le [Nonempty A] : S.h ≤ g.r 12000 := by
  apply Finset.expect_le Finset.univ_nonempty
  intro x _
  exact (Nat.cast_le.mpr (hr.count x)).trans_eq (g.cast_n _)

theorem avg_width_le [Nonempty A] : S.width ≤ g.r 510000 :=
  Finset.expect_le Finset.univ_nonempty fun _ _ => hr.width_le _

end Regular

end OAI.NumberTheory.Beal.Calibration.State
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Calibration_MarkerBounds
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Calibration.State.X_splice _root_.OAI.NumberTheory.Beal.Calibration.State.Z_splice _root_.OAI.NumberTheory.Beal.Calibration.State.scale_ask _root_.OAI.NumberTheory.Beal.Calibration.State.splice_splice _root_.OAI.NumberTheory.Beal.Calibration.Tree.Frame.slots_erase _root_.OAI.NumberTheory.Beal.Jets.Chart.len _root_.OAI.NumberTheory.Beal.NeutralSubstitution.logBand_hi _root_.OAI.NumberTheory.Beal.NeutralSubstitution.logBand_lo _root_.OAI.NumberTheory.Beal.Sensor.bandAt_scale _root_.OAI.NumberTheory.Beal.Sensor.bandAt_zero _root_.OAI.NumberTheory.Beal.Sensor.prob_scale _root_.OAI.NumberTheory.Beal.Sensor.ratio_bandAt _root_.OAI.NumberTheory.Beal.Sensor.ratio_scale _root_.OAI.NumberTheory.Beal.Width.Family.packet_angle _root_.OAI.NumberTheory.Beal.Width.Family.packet_leaf _root_.OAI.NumberTheory.Beal.Width.Family.packet_stage _root_.OAI.NumberTheory.Beal.Width.widen_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.strip _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pure_strip _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.strip_run _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal
open WindowPrice Spectral
open Real NumberField
open scoped Classical BigOperators

theorem WindowPrice.psi_mono_Ioo : MonotoneOn psi (Set.Ioo 0 1) := by
  have h (x : ℝ) (hx : x ∈ Set.Ioo (0:ℝ) 1) :
      HasDerivAt psi (-log x / (1-x)^2 / 2) x := by
    have hx0 := hx.1
    have h1 : 0 < 1 - x := sub_pos.mpr hx.2
    have X := hasDerivAt_id' x
    have Y := X.const_sub 1
    convert! (((Y.log h1.ne').const_sub (1 - eulerMascheroniConstant)).sub
      ((X.mul (X.log hx0.ne')).div Y h1.ne')).div_const 2 using 1
    all_goals try with_reducible_and_instances rfl
    simp only [Pi.mul_apply]
    field_simp
    ring
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo _ _)
    (f' := fun x => -log x / (1-x)^2 / 2)
  · exact fun x hx => (h x hx).continuousAt.continuousWithinAt
  · exact fun x hx => (h x (interior_subset hx)).hasDerivWithinAt
  · intro x hx
    obtain ⟨a,b⟩ := interior_subset hx
    exact div_nonneg (div_nonneg (neg_nonneg.mpr (log_nonpos a.le b.le))
      (sq_nonneg _)) (by norm_num)

theorem Spectral.theta_eq_psi (D : Band) :
    theta D = psi (D.lo / D.hi) - log (2 * π * exp 1) / 2 := by
  unfold theta psi
  dsimp only
  set q := D.hi / D.lo
  have h : 1 < q := (one_lt_div D.pos).mpr D.lt
  have p : 0 < q := zero_lt_one.trans h
  have p' := sub_pos.mpr h
  rw [← show q⁻¹ = D.lo / D.hi from inv_div ..]
  rw [show 1-q⁻¹ = (q-1)/q by field_simp, log_div p'.ne' p.ne', log_inv]
  field_simp
  ring

theorem WindowPrice.psi_le_of_len {D E : Band} (h : D.len ≤ E.len) :
    psi (E.lo / E.hi) ≤ psi (D.lo / D.hi) := by
  have m (I : Band) : I.lo / I.hi ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨div_pos I.pos I.hi_pos, (div_lt_one I.hi_pos).mpr I.lt⟩
  apply psi_mono_Ioo (m E) (m D)
  simpa only [Band.exp_len, one_div, inv_div] using
    one_div_le_one_div_of_le (exp_pos _) (exp_le_exp.mpr h)

namespace Angle
variable (a : Angle) (D : Band)

theorem leaf_width_crude : (a.leaf D).width ≤ 3 / D.lo := by
  calc
    _ ≤ 1 / (a.leaf D).lo := sub_le_self _ (one_div_nonneg.mpr (a.leaf D).hi_pos.le)
    _ ≤ _ := by
      rw [div_le_div_iff₀ (a.leaf D).pos D.pos, leaf_lo, ← mul_assoc]
      gcongr
      · exact D.pos.le
      · linarith [a.small]

theorem leaf_width_sub :
    (a.leaf D).width - 2 * D.width ∈ Set.Icc 0 (6 * a.η / D.lo) := by
  have d := D.pos
  have e := D.hi_pos
  have ha := a.pos
  have hm : 0 < 1-a.η := by linarith [a.small]
  rw [show (a.leaf D).width - 2 * D.width =
      2/(1-a.η) * a.η / D.lo + 2/(1+a.η) * a.η / D.hi by
        rw [Band.width, Band.width, leaf_lo, leaf_hi]; field_simp; ring]
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ 3 * a.η / D.lo + 3 * a.η / D.lo := by
      gcongr
      · rw [div_le_iff₀ hm]; linarith [a.small]
      · rw [div_le_iff₀ (by positivity)]; linarith
      · exact D.lt.le
    _ = _ := by ring

end Angle

namespace Calibration.State.Regular

variable {K : Type} [Field K] [NumberField K] {s : Input K} {q : ℕ} {A : Type}
  [Fintype A] {S : State s q A} {g : Rate} {ε : ℝ}
  (hr : S.Regular g ε)
include hr

private theorem fee_marker (i : A × Letter s.m) (z : Slot K) (hlen : z.band.len = s.band.len) :
    S.κ * (S.P.marker i z S.top).fee ≤
      S.P.angle.ω * q *
        (2 * (S.κ * (S.P.angle.leaf z.band).width) *
          ((S.P.leaf i).width + (OAI.NumberTheory.ABC.logRootDiscriminant K / 2 + theta s.band + ε))) := by
  let D := S.P.angle.leaf z.band
  have hpsi : psi (D.lo / D.hi) ≤ psi (s.band.lo / s.band.hi) :=
    psi_le_of_len (hlen.ge.trans (S.P.angle.leaf_len_ge z.band))
  rw [theta_eq_psi]
  have hk := S.κ_pos
  have hw := S.P.angle.omega_pos
  have hd := D.width_pos
  refine (mul_le_mul_of_nonneg_left (S.P.fee_marker_le i z S.top (hr.shaped i)) hk.le).trans ?_
  linear_combination (S.κ * 2 * S.P.angle.ω * q * D.width) * hpsi

variable [Nonempty A]

theorem fee_old_le :
    S.κ * S.oldMarks.fee / S.denom ≤
      S.h * (Fintype.card (Letter s.m) *
        (2 * (3 / exp (g.r 49000)) *
          max 0 (g.r 510000 + (OAI.NumberTheory.ABC.logRootDiscriminant K / 2 + theta s.band + ε)))) := by
  rw [div_le_iff₀' hr.denom_pos, h, Finset.expect_mul, ← S.sum_eq_denom, S.oldMarks_eq_sum]
  let M := max 0 (g.r 510000 + (OAI.NumberTheory.ABC.logRootDiscriminant K / 2 + theta s.band + ε))
  let c := 2 * (3 / exp (g.r 49000)) * M
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  calc
    _ ≤ ∑ _ : S.old x, ∑ _ : Letter s.m, S.P.angle.ω * q * c := by
      refine Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun i _ =>
        (hr.fee_marker (x,i) z (hr.len x z Multiset.coe_mem)).trans ?_
      have hw := S.P.angle.omega_pos
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hk := S.κ_pos
      have hd := (S.P.angle.leaf z.1.band).width_pos
      apply mul_le_mul_of_nonneg _ _ (by positivity) (le_max_left ..)
      · apply mul_le_mul_of_nonneg_left _ (by norm_num)
        refine (mul_le_mul_of_nonneg_left (S.P.angle.leaf_width_crude _) hk.le).trans ?_
        rw [← mul_div_assoc, mul_comm S.κ, ← div_div_eq_mul_div]
        exact div_le_div_of_nonneg_left (by norm_num) (exp_pos _)
          (hr.freq x z Multiset.coe_mem).1
      · exact le_max_of_le_right (add_le_add (hr.width_le _) le_rfl)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Multiset.card_coe, nsmul_eq_mul]
      rw [mul_left_comm _ (S.P.angle.ω * _), mul_left_comm _ (S.P.angle.ω * _)]

theorem fee_new_le [IsGalois ℚ K] :
    S.κ * S.newMarks.fee / S.denom ≤
      Module.finrank ℚ K *
        (2 * (S.P.angle.leaf s.band).width *
          (S.width + (OAI.NumberTheory.ABC.logRootDiscriminant K / 2 + theta s.band + ε))) := by
  set C := OAI.NumberTheory.ABC.logRootDiscriminant K / 2 + theta s.band + ε
  rw [div_le_iff₀' hr.denom_pos, width,
    ← Finset.expect_const (s := (Finset.univ : Finset A)) Finset.univ_nonempty C,
    ← Finset.expect_add_distrib, Finset.mul_expect, Finset.mul_expect,
    ← S.sum_eq_denom, S.newMarks_eq_sum]
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [mul_left_comm (S.P.angle.ω * _), ← IsGalois.card_aut_eq_finrank,
    Nat.card_eq_fintype_card, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun τ _ => (hr.fee_marker _ _ (s.band.len_scale _ S.κ_pos)).trans ?_
  rw [hr.width_flat x _ (.inr 0)]
  dsimp only
  rw [band, S.P.angle.leaf_scale, Band.width_scale, mul_div_cancel₀ _ S.κ_pos.ne']

end Calibration.State.Regular
end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Rate_Ladder
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.NumberTheory.Beal.Rate.Ladder

open Real

section

noncomputable section

variable (s : Rate)

theorem step_big : 10^24 ≤ step s := by
  have hr : (res : ℝ) = 10^6 := by norm_num [res]
  rw [step, hr, le_div_iff₀ (by positivity : (0 : ℝ) < 10^6)]
  simpa only [← pow_add] using s.log_big'

theorem one_le_step : 1 ≤ step s := (by norm_num : (1 : ℝ) ≤ 10^24).trans (step_big s)

theorem seam : 2 * ((cap:ℝ) * step s) ≤ exp (step s) := by
  have h0 : 0 ≤ step s := zero_le_one.trans (one_le_step s)
  have hB : 4 * (cap:ℝ) ≤ step s :=
    (show 4 * (cap:ℝ) ≤ 10^24 by norm_num [cap]).trans (step_big s)
  linarith [mul_le_mul_of_nonneg_right hB h0,
    Real.quadratic_le_exp_of_nonneg h0]

theorem f_core {i} (hl : -cap ≤ i) (hh : i ≤ cap) :
    f s i = i * step s := by
  rw [f, dite_eq_right hh.not_gt, dite_eq_right hl.not_gt]

theorem f_tail {i} (hi : cap < i) :
    f s i = exp (f s (i-cap)) := by rw [f, dite_eq_left hi]

theorem f_low {i} (hi : i < -cap) :
    f s i = -exp (f s (-i-cap)) := by
  have hh : ¬ cap < i := by have := cap_pos; omega
  rw [f, dite_eq_right hh, dite_eq_left hi]

@[simp] theorem f_zero : f s 0 = 0 := by
  rw [f_core s (by decide) (by decide), Int.cast_zero, zero_mul]

theorem f_one : f s 1 = step s := by
  rw [f_core s (by decide) (by decide), Int.cast_one, one_mul]

@[simp] theorem f_neg (i) : f s (-i) = -f s i := by
  rcases lt_or_ge cap i with h|h
  · rw [f_tail s h, f_low s (neg_lt_neg h), neg_neg]
  rcases lt_or_ge i (-cap) with h'|h'
  · rw [f_low s h', f_tail s (by omega : cap < -i), neg_neg]
  rw [f_core s h' h, f_core s (neg_le_neg h) (by omega), Int.cast_neg, neg_mul]

theorem f_add_cap {i} (hi : 0 < i) :
    f s (i+cap) = exp (f s i) := by
  rw [f_tail s (by omega : cap < i+cap), add_sub_cancel_right]

theorem f_nonneg {i} (hi : 0 ≤ i) : 0 ≤ f s i := by
  rcases lt_or_ge cap i with h|h
  · rw [f_tail s h]
    positivity
  rw [f_core s ((by decide : -cap ≤ 0).trans hi) h]
  exact mul_nonneg (by exact_mod_cast hi) (zero_le_one.trans (one_le_step s))

theorem one_le_f {i} (hi : 0 < i) : 1 ≤ f s i := by
  rcases lt_or_ge cap i with h|h
  · rw [f_tail s h]
    exact one_le_exp (f_nonneg s (sub_nonneg.mpr h.le))
  rw [f_core s ((by decide : -cap ≤ 0).trans hi.le) h]
  have hi' : (1:ℝ) ≤ i := by exact_mod_cast (show 1 ≤ i by omega)
  exact one_le_mul_of_one_le_of_one_le hi' (one_le_step s)

theorem gap_aux (i : ℤ) (hi : 0 ≤ i) :
    1 + f s i ≤ f s (i+1) ∧ (cap ≤ i → 2 * f s i ≤ f s (i+1)) := by
  have hc := cap_pos
  rcases lt_or_ge i cap with h|h
  · refine ⟨?_, fun hn => (h.not_ge hn).elim⟩
    rw [f_core s (i := i) (by omega) h.le,
      f_core s (i := i+1) (by omega) (by omega), Int.cast_add, Int.cast_one,
      add_mul, one_mul]
    rw [add_comm]
    gcongr
    exact one_le_step s
  suffices hh : 2 * f s i ≤ f s (i+1) from
    ⟨(by rw [two_mul] at hh
         exact (add_le_add (one_le_f s (hc.trans_le h)) le_rfl).trans hh), fun _ => hh⟩
  rcases h.eq_or_lt with rfl|h
  · rw [add_comm, f_add_cap s zero_lt_one, f_one, f_core s (by decide) le_rfl]
    exact seam s
  have ih := (gap_aux (i-cap) (by omega)).1
  rw [f_tail s h, f_tail s (by omega : cap < i+1), show i+1-cap=i-cap+1 by omega]
  calc
    _ ≤ exp 1 * _ := mul_le_mul_of_nonneg_right
      (by simpa only [one_add_one_eq_two] using add_one_le_exp 1) (exp_pos _).le
    _ ≤ _ := by rw [← exp_add]; exact exp_le_exp.mpr ih
termination_by i.toNat
decreasing_by have := cap_pos; omega

theorem gap (i) : 1 + f s i ≤ f s (i+1) := by
  rcases lt_or_ge i 0 with h|h
  · have t := (gap_aux s (-(i+1)) (by omega)).1
    rw [f_neg, show -(i+1)+1 = -i by omega, f_neg] at t
    linarith
  exact (gap_aux s i h).1

theorem f_strictMono : StrictMono (f s) := by
  apply strictMono_int_of_lt_succ
  intro i
  exact (lt_add_of_pos_left _ zero_lt_one).trans_le (gap s i)

end

end

noncomputable section

variable (s : Rate)

theorem half_bound (i : ℤ) :
    f s i ≤ 2 * f s (half i) := by
  have hc := cap_pos
  unfold half
  split
  · rw [two_mul]
    exact le_add_of_nonneg_right (f_nonneg s (by omega))
  split
  · have h := (gap_aux s (-(i+1)) (by omega)).2 (by omega)
    rw [show -(i+1)+1 = -i by omega, f_neg, f_neg, mul_neg] at h
    exact neg_le_neg_iff.mp h
  rw [f_core s (i := i) (by omega) (by omega),
      f_core s (i := (i+1)/2) (by omega) (by omega), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans (one_le_step s))
  exact_mod_cast (show i ≤ 2 * ((i+1)/2) by omega)

end

section
noncomputable section

variable (s : Rate)

theorem L_pos (i) : 0 < L s i := exp_pos _

theorem L_strictMono : StrictMono (L s) := exp_strictMono.comp (f_strictMono s)

theorem L_zero : L s 0 = 1 := by rw [L, f_zero, exp_zero]

theorem L_neg (i) : L s (-i) = (L s i)⁻¹ := by rw [L, f_neg, exp_neg]; rfl

theorem L_gap {i j} (h : i < j) : 2 * L s i ≤ L s j := by
  have e : 2 ≤ exp 1 := by simpa only [one_add_one_eq_two] using add_one_le_exp 1
  refine (mul_le_mul_of_nonneg_right e (L_pos ..).le).trans ?_
  rw [L, L, ← exp_add]
  exact exp_le_exp.mpr ((gap s i).trans ((f_strictMono s).monotone (by omega)))

theorem L_sqrt (i) : √(L s i) ≤ L s (half i) := by
  refine (sqrt_le_iff).mpr ⟨(L_pos ..).le, ?_⟩
  unfold L
  rw [sq, ← exp_add, ← two_mul]
  exact exp_le_exp.mpr (half_bound ..)

theorem L_sqrt_lower (i) : L s (-half (-i)) ≤ √(L s i) := by
  refine le_sqrt_of_sq_le ?_
  have h := half_bound s (-i)
  unfold L
  rw [sq, ← exp_add, ← two_mul, f_neg, mul_neg]
  rw [f_neg] at h
  exact exp_le_exp.mpr (by simpa only [neg_neg] using neg_le_neg h)

theorem L_exp {i} (hi : 0 < i) : exp (L s i) = L s (i+cap) := by
  unfold L
  rw [f_add_cap s hi]

theorem L_log {i} (hi : cap < i) : log (L s i) = L s (i-cap) := by
  unfold L
  rw [log_exp, f_tail s hi]

theorem L_log_neg (i) : log (L s (-i)) = - log (L s i) := by rw [L_neg, log_inv]

theorem L_log_big {i} (hi : 0 < i) : 1 ≤ log (L s i) := by
  rw [L, log_exp]
  exact one_le_f s hi

theorem L_log_core {i} (hi : i ≤ cap) : log (L s i) ≤ L s 1 := by
  rw [L, log_exp, L, f_one]
  refine ((f_strictMono s).monotone hi).trans ?_
  rw [f_core s (by decide) le_rfl]
  refine le_trans ?_ (seam s)
  rw [two_mul]
  have hs := one_le_step s
  have hc := cap_pos
  exact le_add_of_nonneg_right (by positivity)

end
end

end OAI.NumberTheory.Beal.Rate.Ladder
end

section
-- module Solutions.OAIQ852BL.Beal_Rate_Upper
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Internal ladder rounding lemmas for the rates tactic: signed upper bounds. -/

namespace OAI.NumberTheory.Beal.Rate.Ladder

open Real

section

namespace U

variable {s : Rate} {x y : ℝ}

theorem B.mono {u : U} (hy : u.B s y) (h : x ≤ y) : u.B s x := by
  cases u
  · exact h.trans hy
  · exact h.trans hy
  · exact h.trans hy
  · trivial

theorem B.weaken {u v : U} (h : u.B s x) (hl : u.le v = true) : v.B s x := by
  cases u <;> cases v <;> simp [le, B] at *
  · exact h.trans ((L_strictMono s).monotone hl)
  · exact h.trans (L_pos ..).le
  · exact h
  · exact h.trans ((neg_nonpos.mpr (L_pos ..).le).trans (L_pos ..).le)
  · exact h.trans (neg_nonpos.mpr (L_pos ..).le)
  · exact h.trans (neg_le_neg ((L_strictMono s).monotone hl))

variable {u v : U}

theorem B.min_same (hu : u.B s x) (hv : v.B s x) : (u.min v).B s x := by
  unfold min; split <;> assumption

theorem B.max_left (hu : u.B s x) : (u.max v).B s x := by
  unfold max
  split
  · exact hu.weaken ‹_›
  · exact hu

theorem B.max_right (hv : v.B s x) : (u.max v).B s x := by
  unfold max
  split
  · exact hv
  next h =>
    apply hv.weaken
    cases u <;> cases v <;> simp [le] at h ⊢ <;> exact h.le

theorem addMixed_B (s : Rate) (i j : ℤ) : B s (L s i + -L s j) (addMixed i j) := by
  unfold addMixed
  split
  · next h =>
      have h₁ := (L_strictMono s).monotone (show i ≤ j-1 by omega)
      have h₂ := L_gap s (show j-1 < j by omega)
      simp only [B]
      linarith
  split
  · exact add_le_of_nonpos_right (neg_nonpos.mpr (L_pos ..).le)
  · rw [show i = j by omega, add_neg_cancel]
    exact le_refl _

theorem B.add (hx : u.B s x) (hy : v.B s y) : (u.add v).B s (x+y) := by
  cases u
  case any => simp [U.add, B]
  case zero =>
    simpa only [U.add] using (hy.mono (show x+y ≤ y from add_le_of_nonpos_left hx))
  case pos i =>
    cases v
    case any => trivial
    case zero => exact (add_le_of_nonpos_right hy).trans hx
    case pos j =>
      simp only [U.add, B] at *
      have h := L_gap s (show Max.max i j < Max.max i j + 1 by omega)
      rw [two_mul] at h
      exact (add_le_add (hx.trans ((L_strictMono s).monotone (le_max_left ..)))
        (hy.trans ((L_strictMono s).monotone (le_max_right ..)))).trans h
    case neg j => exact (addMixed_B s i j).mono (add_le_add hx hy)
  case neg i =>
    cases v
    case any => trivial
    case zero => exact (add_le_of_nonpos_right hy).trans hx
    case pos j =>
      rw [add_comm]
      exact (addMixed_B s j i).mono (add_le_add hy hx)
    case neg j =>
      simp only [U.add, B] at *
      rcases le_total i j with h|h
      · rw [max_eq_right h]
        exact (add_le_of_nonpos_left (hx.trans (neg_nonpos.mpr (L_pos ..).le))).trans hy
      · rw [max_eq_left h]
        exact (add_le_of_nonpos_right (hy.trans (neg_nonpos.mpr (L_pos ..).le))).trans hx

theorem B.negative (hx : u.B s x) (h : u.negative) : x < 0 := by
  cases u <;> simp [U.negative] at h
  exact lt_of_le_of_lt hx (neg_neg_of_pos (L_pos ..))

theorem B.sqrtU (hx : u.B s x) : u.sqrtU.B s (√x) := by
  cases u
  case any => trivial
  case pos i => exact (sqrt_le_sqrt hx).trans (L_sqrt ..)
  case zero => exact (sqrt_eq_zero_of_nonpos hx).le
  case neg i =>
    simp only [B] at hx
    exact (sqrt_eq_zero_of_nonpos (hx.trans (neg_nonpos.mpr (L_pos ..).le))).le

theorem B.sqrtL (hx : u.B s (-x)) : u.sqrtL.B s (-√x) := by
  cases u
  case neg i =>
    exact neg_le_neg ((L_sqrt_lower ..).trans (sqrt_le_sqrt (neg_le_neg_iff.mp hx)))
  all_goals exact neg_nonpos.mpr (sqrt_nonneg _)

theorem B.expU (hx : u.B s x) : u.expU.B s (exp x) := by
  cases u
  case any => trivial
  case pos i =>
    simp only [U.expU, B]
    split
    · next h => rw [← L_exp s h]; exact exp_le_exp.mpr hx
    next h =>
      have hi : L s i ≤ 1 := (L_zero s) ▸ (L_strictMono s).monotone (le_of_not_gt h)
      -- Prefer inequality via log instead of numerical exp(1).
      rw [← le_log_iff_exp_le (L_pos ..)]
      exact le_trans hx (hi.trans (L_log_big s zero_lt_one))
  case zero =>
    simp only [U.expU, B, L_zero]
    exact exp_le_one_iff.mpr hx
  case neg i =>
    simp only [U.expU, B] at *
    split
    · next h =>
        rw [L_neg, ← L_exp s h, ← exp_neg]
        exact exp_le_exp.mpr hx
    rw [L_zero]
    exact exp_le_one_iff.mpr (hx.trans (neg_nonpos.mpr (L_pos ..).le))

theorem B.expL (hx : u.B s (-x)) : u.expL.B s (-exp x) := by
  have h := hx.expU
  unfold U.expL
  generalize u.expU = v at *
  cases v
  case pos i =>
    have he := inv_anti₀ (exp_pos _) (show exp (-x) ≤ L s i from h)
    rw [exp_neg, inv_inv] at he
    simpa only [B, L_neg] using neg_le_neg he
  all_goals exact neg_nonpos.mpr (exp_pos _).le

theorem logPos_B (s : Rate) (i : ℤ) : (logPos i).B s (log (L s i)) := by
  unfold logPos
  split
  · next h => exact (L_log s h).le
  split
  · next h =>
      simp only [B, ← L_log s h, L_log_neg, neg_neg, le_refl]
  split
  · next h =>
      have ht := L_log_big s (neg_pos.mpr h)
      rw [L_log_neg] at ht
      simpa only [B, L_zero, neg_neg] using neg_le_neg ht
  split
  · exact L_log_core s (by omega)
  rw [show i = 0 by omega, L_zero, log_one]
  exact le_refl _

theorem logU_B {l u : U} (h0 : 0 ≤ x) (hl : l.B s (-x)) (hu : u.B s x) :
    (logU l u).B s (log x) := by
  cases u
  case any => trivial
  case zero => rw [le_antisymm hu h0, log_zero]; exact le_refl _
  case neg i => exact (not_le.mpr (hu.negative rfl) h0).elim
  case pos i =>
    simp only [logU]
    split
    · next h =>
        have hx : 0 < x := neg_neg_iff_pos.mp (hl.negative h)
        exact (logPos_B s i).mono (log_le_log hx hu)
    rcases h0.eq_or_lt with h0|h0
    · apply B.max_right
      rw [← h0, log_zero]
      exact le_refl _
    exact ((logPos_B s i).mono (log_le_log h0 hu)).max_left

theorem logL_B {l u : U} (h0 : 0 ≤ x) (hl : l.B s (-x)) (hu : u.B s x) :
    (logL l u).B s (-log x) := by
  unfold logL
  cases l
  case neg i =>
    have h := neg_le_neg (log_le_log (L_pos ..) (neg_le_neg_iff.mp hl))
    rw [← L_log_neg] at h
    exact (logPos_B s (-i)).mono h
  all_goals
    dsimp only
    split
    · next h =>
        rw [le_antisymm (hu.weaken h) h0, log_zero, neg_zero]
        exact le_refl _
    trivial

end U
end

end OAI.NumberTheory.Beal.Rate.Ladder
end

section
-- module Solutions.OAIQ852BL.Beal_Rate_Pair
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Internal interval arithmetic lemmas for the rates tactic. -/

section

namespace OAI.NumberTheory.Beal.Rate.Ladder

open Real

-- Parameter order here fixed for direct proof term construction.
namespace Fits

variable (s : Rate)

theorem any (x) : Fits s x .any := ⟨trivial, trivial⟩

theorem rung (i) : Fits s (L s i) (.rung i) := ⟨le_rfl, le_rfl⟩
theorem one : Fits s 1 .one := by rw [← L_zero s]; exact rung ..

theorem nn (x) (h : 0 ≤ x) : Fits s x .nn := ⟨neg_nonpos.mpr h, trivial⟩

variable {s}

theorem lt {x y a b} (hx : Fits s x a) (hy : Fits s y b)
    (h : a.lt b) : x < y :=
  sub_neg.mp ((hx.2.add hy.1).negative h)

theorem neg {x a} (hx : Fits s x a) :
    Fits s (-x) a.neg :=
  ⟨by rw [neg_neg]; exact hx.2, hx.1⟩

theorem sub {x y a b} (hx : Fits s x a) (hy : Fits s y b) :
    Fits s (x-y) (a.sub b) := by
  rw [sub_eq_add_neg]
  exact hx.add_q852 hy.neg

theorem max {x y a b} (hx : Fits s x a) (hy : Fits s y b) :
    Fits s (max x y) (a.max b) := by
  refine ⟨(hx.1.mono (neg_le_neg (le_max_left x y))).min_same
    (hy.1.mono (neg_le_neg (le_max_right ..))), ?_⟩
  rcases le_total x y with h|h
  · rw [max_eq_right h]
    exact hy.2.max_right
  · rw [max_eq_left h]
    exact hx.2.max_left

theorem abs {x a} (hx : Fits s x a) :
    Fits s |x| a.abs :=
  (hx.max hx.neg).inter_q852 (nn _ _ (abs_nonneg x))

theorem exp {x a} (hx : Fits s x a) :
    Fits s (exp x) a.exp :=
  ⟨hx.1.expL, hx.2.expU⟩

theorem logNN {x a} (hx : Fits s x a) (h : 0 ≤ x) :
    Fits s (_root_.Real.log x) a.logNN :=
  ⟨U.logL_B h hx.1 hx.2, U.logU_B h hx.1 hx.2⟩

theorem log {x a} (hx : Fits s x a) :
    Fits s (log x) a.log := by
  rw [← log_abs]
  exact hx.abs.logNN (abs_nonneg _)

theorem sqrt {x a} (hx : Fits s x a) :
    Fits s (√x) a.sqrt :=
  ⟨hx.1.sqrtL, hx.2.sqrtU⟩

theorem abs_back {x a} (hx : Fits s |x| a) :
    Fits s x ⟨a.u, a.u⟩ :=
  ⟨hx.2.mono (neg_le_abs _), hx.2.mono (le_abs_self _)⟩

end Fits

namespace Helper

theorem nOfLt (x y : ℕ) (h : (x:ℝ) < y) : x < y := Nat.cast_lt.mp h

end Helper
end OAI.NumberTheory.Beal.Rate.Ladder
end
end

section
-- module Solutions.OAIQ852BL.Beal_Calibration_Fee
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
open Real NumberField Filter

variable {K : Type} [Field K] [NumberField K] (s : Input K)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem eventually_old_fee :
    ∀ᶠ g : Rate in atTop, ∀ {q : ℕ} {A : Type} [Fintype A] [Nonempty A]
      (S : State s q A) {ε : ℝ}, S.Regular g ε → ε ≤ 1 →
        S.κ * S.oldMarks.fee / S.denom ≤ g.r (-10000000) := by
  filter_upwards [Rate.big_n (Fintype.card (Letter s.m)),
    Rate.big_r (OAI.NumberTheory.ABC.logRootDiscriminant K), Rate.big_r (theta s.band)] with
    g hcard hdisc htheta q A _ _ S ε hr hε
  refine hr.fee_old_le.trans ?_
  exact (by rename_i ec_h0 ec_h1 ec_h2 ec_h3; exact (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.le_q852 g (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OAI.NumberTheory.Beal.Calibration.State.h K ec_h0 ec_h1 s q A S ec_h2) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@Fintype.card (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (@instFintypeSum (OAI.NumberTheory.Beal.Calibration.Coord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (OAI.NumberTheory.Beal.Calibration.Coord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (@instFintypeSum (OAI.NumberTheory.Beal.Calibration.XCoord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@instFintypeSum (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@instFintypeSum (OAI.NumberTheory.Beal.Calibration.XCoord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@instFintypeSum (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat
    (nat_lit 2)))) (Fin.fintype (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (Real.exp (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 49000) (@instOfNat (nat_lit 49000))))))) (@Max.max Real Real.instMax (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 510000) (@instOfNat (nat_lit 510000)))) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid))
    (@OAI.NumberTheory.ABC.logRootDiscriminant K ec_h0 ec_h1) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (OAI.NumberTheory.Beal.Spectral.theta (@OAI.NumberTheory.Beal.Spectral.Input.band K ec_h0 ec_h1 s))) ε)))))) (OAI.NumberTheory.Beal.Rate.r g (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 10000000) (@instOfNat (nat_lit 10000000))))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.zero (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.negSucc (nat_lit 100000000048999999994)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.negSucc (nat_lit 9999999999999))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.negSucc (nat_lit 9999999999999)))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.mul_q852 g (@OAI.NumberTheory.Beal.Calibration.State.h K ec_h0 ec_h1 s q A S ec_h2) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@Fintype.card (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (@instFintypeSum (OAI.NumberTheory.Beal.Calibration.Coord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (OAI.NumberTheory.Beal.Calibration.Coord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (@instFintypeSum (OAI.NumberTheory.Beal.Calibration.XCoord
    (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@instFintypeSum (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@instFintypeSum (OAI.NumberTheory.Beal.Calibration.XCoord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@instFintypeSum (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real
    (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (Real.exp (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 49000) (@instOfNat (nat_lit 49000))))))) (@Max.max Real Real.instMax (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 510000) (@instOfNat (nat_lit 510000)))) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OAI.NumberTheory.ABC.logRootDiscriminant K ec_h0 ec_h1) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (OAI.NumberTheory.Beal.Spectral.theta (@OAI.NumberTheory.Beal.Spectral.Input.band K ec_h0 ec_h1 s))) ε))))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.zero (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 12000000000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.zero (OAI.NumberTheory.Beal.Rate.Ladder.U.pos
    (Int.negSucc (nat_lit 100000000048999999995)))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.inter_q852 g (@OAI.NumberTheory.Beal.Calibration.State.h K ec_h0 ec_h1 s q A S ec_h2) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.zero OAI.NumberTheory.Beal.Rate.Ladder.U.any) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.any (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 12000000000)))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.above_q852 g (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@OAI.NumberTheory.Beal.Calibration.State.h K ec_h0 ec_h1 s q A S ec_h2) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.zero OAI.NumberTheory.Beal.Rate.Ladder.U.zero) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.zero_q852 g) (@OAI.NumberTheory.Beal.Calibration.State.h_nonneg K ec_h0 ec_h1 s q A ec_h2 S)) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.below_q852 g (@OAI.NumberTheory.Beal.Calibration.State.h K ec_h0 ec_h1 s q A S ec_h2) (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 12000) (@instOfNat (nat_lit 12000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 12000000000))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 12000000000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.home_q852 g (Int.ofNat (nat_lit 12000)) (@Eq.refl Bool Bool.true)) (@OAI.NumberTheory.Beal.Calibration.State.Regular.h_le K ec_h0 ec_h1 s q A ec_h2 S g ε hr ec_h3)))
    (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.mul_q852 g (@Nat.cast Real Real.instNatCast (@Fintype.card (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (@instFintypeSum (OAI.NumberTheory.Beal.Calibration.Coord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (OAI.NumberTheory.Beal.Calibration.Coord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (@instFintypeSum (OAI.NumberTheory.Beal.Calibration.XCoord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@instFintypeSum (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@instFintypeSum (OAI.NumberTheory.Beal.Calibration.XCoord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@instFintypeSum (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))))
    (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (Real.exp (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 49000) (@instOfNat (nat_lit 49000))))))) (@Max.max Real Real.instMax (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 510000) (@instOfNat (nat_lit 510000)))) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OAI.NumberTheory.ABC.logRootDiscriminant K ec_h0 ec_h1) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat
    (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (OAI.NumberTheory.Beal.Spectral.theta (@OAI.NumberTheory.Beal.Spectral.Input.band K ec_h0 ec_h1 s))) ε)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.zero (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1000000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.zero (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.negSucc (nat_lit 100000000048999999996)))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.inter_q852 g (OAI.NumberTheory.Beal.Rate.Ladder.Fits.cast (@Fintype.card (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (@instFintypeSum (OAI.NumberTheory.Beal.Calibration.Coord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (OAI.NumberTheory.Beal.Calibration.Coord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (@instFintypeSum (OAI.NumberTheory.Beal.Calibration.XCoord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@instFintypeSum (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))
    (@instFintypeSum (OAI.NumberTheory.Beal.Calibration.XCoord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@instFintypeSum (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.zero OAI.NumberTheory.Beal.Rate.Ladder.U.any) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.any (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1000000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.natNN_q852 g (@Fintype.card (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (@instFintypeSum (OAI.NumberTheory.Beal.Calibration.Coord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (OAI.NumberTheory.Beal.Calibration.Coord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (@instFintypeSum (OAI.NumberTheory.Beal.Calibration.XCoord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@instFintypeSum (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat Nat (nat_lit 2)
    (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@instFintypeSum (OAI.NumberTheory.Beal.Calibration.XCoord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@instFintypeSum (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.below_q852 g (OAI.NumberTheory.Beal.Rate.Ladder.Fits.cast (@Fintype.card (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (@instFintypeSum (OAI.NumberTheory.Beal.Calibration.Coord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (OAI.NumberTheory.Beal.Calibration.Coord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (@instFintypeSum (OAI.NumberTheory.Beal.Calibration.XCoord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@instFintypeSum (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat Nat
    (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@instFintypeSum (OAI.NumberTheory.Beal.Calibration.XCoord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@instFintypeSum (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.cast (OAI.NumberTheory.Beal.Rate.n g (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 1000000))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1000000)))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.viaN_q852 g g (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 1000000))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1000000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.home_q852 g (Int.ofNat (nat_lit 1))
    (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Beal.Rate.Ladder.Helper.nToLe_q852 (@Fintype.card (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (@instFintypeSum (OAI.NumberTheory.Beal.Calibration.Coord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (OAI.NumberTheory.Beal.Calibration.Coord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (@instFintypeSum (OAI.NumberTheory.Beal.Calibration.XCoord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@instFintypeSum (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@instFintypeSum (OAI.NumberTheory.Beal.Calibration.XCoord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@instFintypeSum (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))
    (OAI.NumberTheory.Beal.Rate.n g (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) hcard))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.mul_q852 g (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (Real.exp (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 49000) (@instOfNat (nat_lit 49000))))))) (@Max.max Real Real.instMax (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 510000) (@instOfNat (nat_lit 510000)))) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OAI.NumberTheory.ABC.logRootDiscriminant K ec_h0 ec_h1) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real
    (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (OAI.NumberTheory.Beal.Spectral.theta (@OAI.NumberTheory.Beal.Spectral.Input.band K ec_h0 ec_h1 s))) ε))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.negSucc (nat_lit 100000000048999999999))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.negSucc (nat_lit 100000000048999999997)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.zero (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 510000000001)))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.mul_q852 g (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (Real.exp (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 49000) (@instOfNat (nat_lit 49000)))))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg
    (Int.ofNat (nat_lit 0))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.negSucc (nat_lit 100000000048999999999))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.negSucc (nat_lit 100000000048999999998)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.lit_q852 g (nat_lit 2)) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.div_q852 g (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (Real.exp (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 49000) (@instOfNat (nat_lit 49000))))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 0))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 100000000049000000000))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 100000000049000000000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.lit_q852 g (nat_lit 3)) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.exp g (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 49000) (@instOfNat (nat_lit 49000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 49000000000)))
    (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 49000000000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.home_q852 g (Int.ofNat (nat_lit 49000)) (@Eq.refl Bool Bool.true))))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.max g (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 510000) (@instOfNat (nat_lit 510000)))) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OAI.NumberTheory.ABC.logRootDiscriminant K ec_h0 ec_h1) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (OAI.NumberTheory.Beal.Spectral.theta (@OAI.NumberTheory.Beal.Spectral.Input.band K ec_h0 ec_h1 s))) ε)) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.zero OAI.NumberTheory.Beal.Rate.Ladder.U.zero) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.any (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 510000000001)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.zero_q852 g) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.add_q852 g (OAI.NumberTheory.Beal.Rate.r g
    (@OfNat.ofNat Int (nat_lit 510000) (@instOfNat (nat_lit 510000)))) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OAI.NumberTheory.ABC.logRootDiscriminant K ec_h0 ec_h1) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (OAI.NumberTheory.Beal.Spectral.theta (@OAI.NumberTheory.Beal.Spectral.Input.band K ec_h0 ec_h1 s))) ε) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 510000000000))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 510000000000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.any (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1000002)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.home_q852 g (Int.ofNat (nat_lit 510000)) (@Eq.refl Bool Bool.true)) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.add_q852 g (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OAI.NumberTheory.ABC.logRootDiscriminant K ec_h0 ec_h1) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast
    (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (OAI.NumberTheory.Beal.Spectral.theta (@OAI.NumberTheory.Beal.Spectral.Input.band K ec_h0 ec_h1 s))) ε (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.any (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1000001)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.any (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 0)))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.add_q852 g (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OAI.NumberTheory.ABC.logRootDiscriminant K ec_h0 ec_h1) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (OAI.NumberTheory.Beal.Spectral.theta (@OAI.NumberTheory.Beal.Spectral.Input.band K ec_h0 ec_h1 s)) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.any (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1000000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.any (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1000000)))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.div_q852 g
    (@OAI.NumberTheory.ABC.logRootDiscriminant K ec_h0 ec_h1) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.any (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1000000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 0))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1)))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.below_q852 g (@OAI.NumberTheory.ABC.logRootDiscriminant K ec_h0 ec_h1) (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 1000000))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1000000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.home_q852 g (Int.ofNat (nat_lit 1)) (@Eq.refl Bool Bool.true)) hdisc) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.lit_q852 g (nat_lit 2))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.below_q852 g (OAI.NumberTheory.Beal.Spectral.theta (@OAI.NumberTheory.Beal.Spectral.Input.band K ec_h0 ec_h1 s)) (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg
    (Int.ofNat (nat_lit 1000000))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1000000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.home_q852 g (Int.ofNat (nat_lit 1)) (@Eq.refl Bool Bool.true)) htheta)) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.below_q852 g ε (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 0))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 0)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.one g) hε))))))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.home_q852 g (Int.negSucc (nat_lit 9999999)) (@Eq.refl Bool Bool.true)) (@Eq.refl Bool Bool.true)))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem eventually_fee [IsGalois ℚ K] :
    ∀ᶠ g : Rate in atTop, ∀ {q : ℕ} {A : Type} [Fintype A] [Nonempty A]
      (S : State s q A) {ε : ℝ}, S.Regular g ε → ε ≤ 1 →
        S.κ * S.marks.fee / S.denom ≤
          4 * Module.finrank ℚ K * s.band.width *
            (S.width + (OAI.NumberTheory.ABC.logRootDiscriminant K / 2 + theta s.band + ε)) +
            g.r (-9000000) := by
  filter_upwards [eventually_old_fee s, Rate.big_n (Module.finrank ℚ K),
    Rate.small s.band.pos, Rate.big_r (OAI.NumberTheory.ABC.logRootDiscriminant K), Rate.big_r (theta s.band)] with
    g hold hrank hlo hdisc htheta q A _ _ S ε hr hε
  rw [marks, map_add, mul_add, add_div]
  refine (add_le_add (hold S hr hε) hr.fee_new_le).trans ?_
  have err : g.r (-10000000) +
      Module.finrank ℚ K *
        (2 * ((S.P.angle.leaf s.band).width - 2 * s.band.width) *
          (S.width + (OAI.NumberTheory.ABC.logRootDiscriminant K / 2 + theta s.band + ε))) ≤
      g.r (-9000000) := by
    exact (by rename_i ec_h0 ec_h1 ec_h2 ec_h3 ec_h4; exact (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.le_q852 g (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (OAI.NumberTheory.Beal.Rate.r g (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 10000000) (@instOfNat (nat_lit 10000000))))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@Module.finrank Rat K Rat.semiring (@Semiring.toAddCommMonoid K (@CommSemiring.toSemiring K (@Semifield.toCommSemiring K (@Field.toSemifield K ec_h0)))) (@Algebra.toModule Rat K Rat.commSemiring (@CommSemiring.toSemiring K (@Semifield.toCommSemiring K (@Field.toSemifield K ec_h0))) (@DivisionRing.toRatAlgebra K (@Field.toDivisionRing K ec_h0) (@NumberField.to_charZero K ec_h0 ec_h1))))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (OAI.NumberTheory.Beal.Band.width (OAI.NumberTheory.Beal.Angle.leaf (@OAI.NumberTheory.Beal.Packet.angle K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S))
    (@OAI.NumberTheory.Beal.Spectral.Input.band K ec_h0 ec_h1 s))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (OAI.NumberTheory.Beal.Band.width (@OAI.NumberTheory.Beal.Spectral.Input.band K ec_h0 ec_h1 s))))) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@OAI.NumberTheory.Beal.Calibration.State.width K ec_h0 ec_h1 s q A S ec_h3) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OAI.NumberTheory.ABC.logRootDiscriminant K ec_h0 ec_h1) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (OAI.NumberTheory.Beal.Spectral.theta (@OAI.NumberTheory.Beal.Spectral.Input.band K ec_h0 ec_h1 s))) ε))))) (OAI.NumberTheory.Beal.Rate.r g (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 9000000) (@instOfNat (nat_lit 9000000))))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.any (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.negSucc
    (nat_lit 9999999999998)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.negSucc (nat_lit 8999999999999))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.negSucc (nat_lit 8999999999999)))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.add_q852 g (OAI.NumberTheory.Beal.Rate.r g (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 10000000) (@instOfNat (nat_lit 10000000))))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@Module.finrank Rat K Rat.semiring (@Semiring.toAddCommMonoid K (@CommSemiring.toSemiring K (@Semifield.toCommSemiring K (@Field.toSemifield K ec_h0)))) (@Algebra.toModule Rat K Rat.commSemiring (@CommSemiring.toSemiring K (@Semifield.toCommSemiring K (@Field.toSemifield K ec_h0))) (@DivisionRing.toRatAlgebra K (@Field.toDivisionRing K ec_h0) (@NumberField.to_charZero K ec_h0 ec_h1))))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (OAI.NumberTheory.Beal.Band.width (OAI.NumberTheory.Beal.Angle.leaf (@OAI.NumberTheory.Beal.Packet.angle K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)))
    (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Spectral.Input.band K ec_h0 ec_h1 s))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (OAI.NumberTheory.Beal.Band.width (@OAI.NumberTheory.Beal.Spectral.Input.band K ec_h0 ec_h1 s))))) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@OAI.NumberTheory.Beal.Calibration.State.width K ec_h0 ec_h1 s q A S ec_h3) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OAI.NumberTheory.ABC.logRootDiscriminant K ec_h0 ec_h1) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (OAI.NumberTheory.Beal.Spectral.theta (@OAI.NumberTheory.Beal.Spectral.Input.band K ec_h0 ec_h1 s))) ε)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.negSucc (nat_lit 9999999999999))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.negSucc (nat_lit 9999999999999))))
    (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.any (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.negSucc (nat_lit 999489997999996)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.home_q852 g (Int.negSucc (nat_lit 9999999)) (@Eq.refl Bool Bool.true)) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.mul_q852 g (@Nat.cast Real Real.instNatCast (@Module.finrank Rat K Rat.semiring (@Semiring.toAddCommMonoid K (@CommSemiring.toSemiring K (@Semifield.toCommSemiring K (@Field.toSemifield K ec_h0)))) (@Algebra.toModule Rat K Rat.commSemiring (@CommSemiring.toSemiring K (@Semifield.toCommSemiring K (@Field.toSemifield K ec_h0))) (@DivisionRing.toRatAlgebra K (@Field.toDivisionRing K ec_h0) (@NumberField.to_charZero K ec_h0 ec_h1))))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (OAI.NumberTheory.Beal.Band.width (OAI.NumberTheory.Beal.Angle.leaf (@OAI.NumberTheory.Beal.Packet.angle K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Spectral.Input.band K ec_h0 ec_h1 s)))
    (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (OAI.NumberTheory.Beal.Band.width (@OAI.NumberTheory.Beal.Spectral.Input.band K ec_h0 ec_h1 s))))) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@OAI.NumberTheory.Beal.Calibration.State.width K ec_h0 ec_h1 s q A S ec_h3) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OAI.NumberTheory.ABC.logRootDiscriminant K ec_h0 ec_h1) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (OAI.NumberTheory.Beal.Spectral.theta (@OAI.NumberTheory.Beal.Spectral.Input.band K ec_h0 ec_h1 s))) ε))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.zero (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1000000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.any (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.negSucc (nat_lit 999489998999996)))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.inter_q852 g
    (OAI.NumberTheory.Beal.Rate.Ladder.Fits.cast (@Module.finrank Rat K Rat.semiring (@Semiring.toAddCommMonoid K (@CommSemiring.toSemiring K (@Semifield.toCommSemiring K (@Field.toSemifield K ec_h0)))) (@Algebra.toModule Rat K Rat.commSemiring (@CommSemiring.toSemiring K (@Semifield.toCommSemiring K (@Field.toSemifield K ec_h0))) (@DivisionRing.toRatAlgebra K (@Field.toDivisionRing K ec_h0) (@NumberField.to_charZero K ec_h0 ec_h1))))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.zero OAI.NumberTheory.Beal.Rate.Ladder.U.any) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.any (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1000000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.natNN_q852 g (@Module.finrank Rat K Rat.semiring (@Semiring.toAddCommMonoid K (@CommSemiring.toSemiring K (@Semifield.toCommSemiring K (@Field.toSemifield K ec_h0)))) (@Algebra.toModule Rat K Rat.commSemiring (@CommSemiring.toSemiring K (@Semifield.toCommSemiring K (@Field.toSemifield K ec_h0))) (@DivisionRing.toRatAlgebra K (@Field.toDivisionRing K ec_h0) (@NumberField.to_charZero K ec_h0 ec_h1))))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.below_q852 g (OAI.NumberTheory.Beal.Rate.Ladder.Fits.cast (@Module.finrank Rat K Rat.semiring (@Semiring.toAddCommMonoid K (@CommSemiring.toSemiring K (@Semifield.toCommSemiring K (@Field.toSemifield K ec_h0)))) (@Algebra.toModule Rat K Rat.commSemiring (@CommSemiring.toSemiring K (@Semifield.toCommSemiring K
    (@Field.toSemifield K ec_h0))) (@DivisionRing.toRatAlgebra K (@Field.toDivisionRing K ec_h0) (@NumberField.to_charZero K ec_h0 ec_h1))))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.cast (OAI.NumberTheory.Beal.Rate.n g (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 1000000))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1000000)))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.viaN_q852 g g (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 1000000))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1000000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.home_q852 g (Int.ofNat (nat_lit 1)) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Beal.Rate.Ladder.Helper.nToLe_q852 (@Module.finrank Rat K Rat.semiring (@Semiring.toAddCommMonoid K (@CommSemiring.toSemiring K (@Semifield.toCommSemiring K (@Field.toSemifield K ec_h0)))) (@Algebra.toModule Rat K Rat.commSemiring (@CommSemiring.toSemiring K (@Semifield.toCommSemiring K (@Field.toSemifield K ec_h0))) (@DivisionRing.toRatAlgebra K (@Field.toDivisionRing K ec_h0) (@NumberField.to_charZero K ec_h0 ec_h1)))) (OAI.NumberTheory.Beal.Rate.n g (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) hrank))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.mul_q852 g (@HMul.hMul Real Real Real (@instHMul Real Real.instMul)
    (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (OAI.NumberTheory.Beal.Band.width (OAI.NumberTheory.Beal.Angle.leaf (@OAI.NumberTheory.Beal.Packet.angle K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Spectral.Input.band K ec_h0 ec_h1 s))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (OAI.NumberTheory.Beal.Band.width (@OAI.NumberTheory.Beal.Spectral.Input.band K ec_h0 ec_h1 s))))) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@OAI.NumberTheory.Beal.Calibration.State.width K ec_h0 ec_h1 s q A S ec_h3) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OAI.NumberTheory.ABC.logRootDiscriminant K ec_h0 ec_h1) (@OfNat.ofNat Real
    (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (OAI.NumberTheory.Beal.Spectral.theta (@OAI.NumberTheory.Beal.Spectral.Input.band K ec_h0 ec_h1 s))) ε)) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.zero (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.negSucc (nat_lit 999999998999997)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.any (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 510000000001)))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.mul_q852 g (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (OAI.NumberTheory.Beal.Band.width (OAI.NumberTheory.Beal.Angle.leaf (@OAI.NumberTheory.Beal.Packet.angle K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Spectral.Input.band K ec_h0 ec_h1 s))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real
    (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (OAI.NumberTheory.Beal.Band.width (@OAI.NumberTheory.Beal.Spectral.Input.band K ec_h0 ec_h1 s)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 0))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.zero (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.negSucc (nat_lit 999999998999998)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.lit_q852 g (nat_lit 2)) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.inter_q852 g (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (OAI.NumberTheory.Beal.Band.width (OAI.NumberTheory.Beal.Angle.leaf (@OAI.NumberTheory.Beal.Packet.angle K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Spectral.Input.band K ec_h0 ec_h1 s))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (OAI.NumberTheory.Beal.Band.width
    (@OAI.NumberTheory.Beal.Spectral.Input.band K ec_h0 ec_h1 s)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.zero OAI.NumberTheory.Beal.Rate.Ladder.U.any) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.any (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.negSucc (nat_lit 999999998999998)))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.above_q852 g (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (OAI.NumberTheory.Beal.Band.width (OAI.NumberTheory.Beal.Angle.leaf (@OAI.NumberTheory.Beal.Packet.angle K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Spectral.Input.band K ec_h0 ec_h1 s))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (OAI.NumberTheory.Beal.Band.width (@OAI.NumberTheory.Beal.Spectral.Input.band K ec_h0 ec_h1 s)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.zero OAI.NumberTheory.Beal.Rate.Ladder.U.zero) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.zero_q852 g) (OAI.NumberTheory.Beal.Angle.leaf_width_sub
    (@OAI.NumberTheory.Beal.Packet.angle K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Spectral.Input.band K ec_h0 ec_h1 s)).1) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.below_q852 g (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (OAI.NumberTheory.Beal.Band.width (OAI.NumberTheory.Beal.Angle.leaf (@OAI.NumberTheory.Beal.Packet.angle K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Spectral.Input.band K ec_h0 ec_h1 s))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (OAI.NumberTheory.Beal.Band.width (@OAI.NumberTheory.Beal.Spectral.Input.band K ec_h0 ec_h1 s)))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 6) (@instOfNatAtLeastTwo Real (nat_lit 6) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (@Nat.instNeZeroSucc
    (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))))) (OAI.NumberTheory.Beal.Angle.η (@OAI.NumberTheory.Beal.Packet.angle K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)))) (OAI.NumberTheory.Beal.Band.lo (@OAI.NumberTheory.Beal.Spectral.Input.band K ec_h0 ec_h1 s))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.zero (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.negSucc (nat_lit 999999998999998)))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.div_q852 g (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 6) (@instOfNatAtLeastTwo Real (nat_lit 6) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))))) (OAI.NumberTheory.Beal.Angle.η (@OAI.NumberTheory.Beal.Packet.angle K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)))) (OAI.NumberTheory.Beal.Band.lo (@OAI.NumberTheory.Beal.Spectral.Input.band K ec_h0 ec_h1 s)) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.negSucc (nat_lit 999999999999999))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.negSucc (nat_lit 999999999999998))))
    (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.negSucc (nat_lit 999999))) OAI.NumberTheory.Beal.Rate.Ladder.U.any) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.mul_q852 g (@OfNat.ofNat Real (nat_lit 6) (@instOfNatAtLeastTwo Real (nat_lit 6) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))))) (OAI.NumberTheory.Beal.Angle.η (@OAI.NumberTheory.Beal.Packet.angle K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 0))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.negSucc (nat_lit 999999999999999))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.negSucc (nat_lit 999999999999999)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.lit_q852 g (nat_lit 6)) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.inter_q852 g (OAI.NumberTheory.Beal.Angle.η (@OAI.NumberTheory.Beal.Packet.angle K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.any
    (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.negSucc (nat_lit 999999999999999)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.negSucc (nat_lit 999999999999999))) OAI.NumberTheory.Beal.Rate.Ladder.U.any) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.below_q852 g (OAI.NumberTheory.Beal.Angle.η (@OAI.NumberTheory.Beal.Packet.angle K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S))) (OAI.NumberTheory.Beal.Rate.r g (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1000000000) (@instOfNat (nat_lit 1000000000))))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.negSucc (nat_lit 999999999999999))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.negSucc (nat_lit 999999999999999)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.home_q852 g (Int.negSucc (nat_lit 999999999)) (@Eq.refl Bool Bool.true)) (OAI.NumberTheory.Beal.Rate.Ladder.Helper.eqToLe_q852 (OAI.NumberTheory.Beal.Angle.η (@OAI.NumberTheory.Beal.Packet.angle K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S))) (OAI.NumberTheory.Beal.Rate.r g (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1000000000) (@instOfNat (nat_lit 1000000000))))) (@OAI.NumberTheory.Beal.Calibration.State.Regular.eta K ec_h0 ec_h1 s q A S g ε hr)))
    (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.above_q852 g (OAI.NumberTheory.Beal.Rate.r g (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1000000000) (@instOfNat (nat_lit 1000000000))))) (OAI.NumberTheory.Beal.Angle.η (@OAI.NumberTheory.Beal.Packet.angle K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.negSucc (nat_lit 999999999999999))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.negSucc (nat_lit 999999999999999)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.home_q852 g (Int.negSucc (nat_lit 999999999)) (@Eq.refl Bool Bool.true)) (OAI.NumberTheory.Beal.Rate.Ladder.Helper.eqToGe_q852 (OAI.NumberTheory.Beal.Angle.η (@OAI.NumberTheory.Beal.Packet.angle K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S))) (OAI.NumberTheory.Beal.Rate.r g (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1000000000) (@instOfNat (nat_lit 1000000000))))) (@OAI.NumberTheory.Beal.Calibration.State.Regular.eta K ec_h0 ec_h1 s q A S g ε hr))))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.above_q852 g (OAI.NumberTheory.Beal.Rate.r g (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))) (OAI.NumberTheory.Beal.Band.lo
    (@OAI.NumberTheory.Beal.Spectral.Input.band K ec_h0 ec_h1 s)) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.negSucc (nat_lit 999999))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.negSucc (nat_lit 999999)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.home_q852 g (Int.negSucc (nat_lit 0)) (@Eq.refl Bool Bool.true)) hlo)) (OAI.NumberTheory.Beal.Angle.leaf_width_sub (@OAI.NumberTheory.Beal.Packet.angle K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Spectral.Input.band K ec_h0 ec_h1 s)).2))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.add_q852 g (@OAI.NumberTheory.Beal.Calibration.State.width K ec_h0 ec_h1 s q A S ec_h3) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OAI.NumberTheory.ABC.logRootDiscriminant K ec_h0 ec_h1) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (OAI.NumberTheory.Beal.Spectral.theta (@OAI.NumberTheory.Beal.Spectral.Input.band K ec_h0 ec_h1 s))) ε) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.any
    (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 510000000000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.any (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1000002)))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.below_q852 g (@OAI.NumberTheory.Beal.Calibration.State.width K ec_h0 ec_h1 s q A S ec_h3) (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 510000) (@instOfNat (nat_lit 510000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 510000000000))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 510000000000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.home_q852 g (Int.ofNat (nat_lit 510000)) (@Eq.refl Bool Bool.true)) (@OAI.NumberTheory.Beal.Calibration.State.Regular.avg_width_le K ec_h0 ec_h1 s q A ec_h3 S g ε hr ec_h4)) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.add_q852 g (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OAI.NumberTheory.ABC.logRootDiscriminant K ec_h0 ec_h1) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (OAI.NumberTheory.Beal.Spectral.theta (@OAI.NumberTheory.Beal.Spectral.Input.band K ec_h0 ec_h1 s))) ε (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.any
    (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1000001)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.any (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 0)))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.add_q852 g (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OAI.NumberTheory.ABC.logRootDiscriminant K ec_h0 ec_h1) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (OAI.NumberTheory.Beal.Spectral.theta (@OAI.NumberTheory.Beal.Spectral.Input.band K ec_h0 ec_h1 s)) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.any (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1000000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.any (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1000000)))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.div_q852 g (@OAI.NumberTheory.ABC.logRootDiscriminant K ec_h0 ec_h1) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.any
    (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1000000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 0))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1)))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.below_q852 g (@OAI.NumberTheory.ABC.logRootDiscriminant K ec_h0 ec_h1) (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 1000000))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1000000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.home_q852 g (Int.ofNat (nat_lit 1)) (@Eq.refl Bool Bool.true)) hdisc) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.lit_q852 g (nat_lit 2))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.below_q852 g (OAI.NumberTheory.Beal.Spectral.theta (@OAI.NumberTheory.Beal.Spectral.Input.band K ec_h0 ec_h1 s)) (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 1000000))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1000000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.home_q852 g (Int.ofNat (nat_lit 1)) (@Eq.refl Bool Bool.true)) htheta)) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.below_q852 g ε (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk
    (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 0))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 0)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.one g) hε)))))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.home_q852 g (Int.negSucc (nat_lit 8999999)) (@Eq.refl Bool Bool.true)) (@Eq.refl Bool Bool.true)))
  linear_combination err

end OAI.NumberTheory.Beal.Calibration.State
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
-- module Solutions.OAIQ852BL.Beal_SpectralBound_MarkerError
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Jets.Chart.len _root_.OAI.NumberTheory.Beal.NeutralSubstitution.logBand_hi _root_.OAI.NumberTheory.Beal.NeutralSubstitution.logBand_lo _root_.OAI.NumberTheory.Beal.Sensor.bandAt_scale _root_.OAI.NumberTheory.Beal.Sensor.bandAt_zero _root_.OAI.NumberTheory.Beal.Sensor.prob_scale _root_.OAI.NumberTheory.Beal.Sensor.ratio_bandAt _root_.OAI.NumberTheory.Beal.Sensor.ratio_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero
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

namespace Echo

theorem p_pos (p : Nat.Primes) : 0 < (p.val : ℝ) := by exact_mod_cast p.property.pos
theorem logp_pos (p : Nat.Primes) : 0 < log p.val :=
  log_pos (by exact_mod_cast p.property.one_lt)

variable (D : Band) {κ : ℝ} (hk : 0 < κ) (E : Band) (p : Nat.Primes)

theorem depth_pos : 0 < depth D p :=
  mul_pos (div_pos zero_lt_two D.pos) (div_pos (logp_pos p) (p_pos p))

theorem depth_le : depth D p ≤ 2 / D.lo :=
  mul_le_of_le_one_right (div_pos zero_lt_two D.pos).le ((div_le_one (p_pos p)).mpr
    ((log_le_sub_one_of_pos (p_pos p)).trans (sub_le_self _ zero_le_one)))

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

theorem window : Window 0 (profile D κ E p) := by
  have he : IsBand {r : ℝ | 2*r ∈ E} := E.isBand.dilate zero_lt_two
  refine he.window ?_ ?_ (fun r _ => profile_nonneg D hk E p r)
    _ (fun r _ => le_depth D hk E p r)
  · have hd : MeasurableSet {r : ℝ | 2*r/(κ*p.val) ∈ D} :=
      D.measurableSet.preimage (show Measurable (fun r => 2*r/(κ*p.val)) by fun_prop)
    exact Measurable.ite (he.measurable.inter hd)
      (measurable_const.div measurable_id') measurable_const
  · exact fun _ _ h => ite_eq_right fun h' => h h'.1

private theorem rescale (u : ℝ) :
    profile D κ E p (κ*p.val/2*u) =
      if p.val*(κ*u) ∈ E ∧ u ∈ D then log p.val / p.val * (2 * u⁻¹) else 0 := by
  have := p_pos p
  rw [profile, show 2*(κ*p.val/2*u)/(κ*p.val) = u by field_simp,
    show 2*(κ*p.val/2*u) = p.val*(κ*u) by ring]
  split
  · rename_i h
    have := D.mem_pos h.2
    field_simp
  · rfl

/-- Collect echoes over rational primes by testing each frequency. -/
theorem sum_amount (s : Finset Nat.Primes) (B : ℝ)
    (hs : ∀ u ∈ D, B ≤ ∑ p ∈ s.filter (fun p => p.val*(κ*u) ∈ E), log p.val / p.val) :
    B * (2 * D.width) ≤ ∑ p ∈ s, amount D κ E p := by
  let f (p : Nat.Primes) (u : ℝ) := profile D κ E p (κ*p.val/2*u)
  have hc (p : Nat.Primes) : 0 < κ*p.val/2 := div_pos (mul_pos hk (p_pos p)) zero_lt_two
  have hi (p : Nat.Primes) (_ : p ∈ s) : Integrable (f p) logHaar :=
    (logHaar_integrable_mul (hc p) _).mpr
      (by simpa only [sub_zero] using (window D hk E p).logIntegrable)
  calc
    _ = ∫ u, (D : Set ℝ).indicator (fun u => B * (2*u⁻¹)) u ∂logHaar := by
      rw [integral_indicator D.measurableSet, integral_const_mul, integral_const_mul,
        D.integral_inv]
    _ ≤ ∫ u, ∑ p ∈ s, f p u ∂logHaar := by
      refine integral_mono ((integrable_indicator_iff D.measurableSet).mpr
        ((D.integrable_inv.const_mul _).const_mul _)) (integrable_finsetSum s hi) ?_
      intro u
      by_cases hu : u ∈ (D : Set ℝ)
      · rw [Set.indicator_of_mem hu]
        have := D.mem_pos hu
        refine (mul_le_mul_of_nonneg_right (hs u hu) (by positivity)).trans_eq ?_
        rw [Finset.sum_mul, Finset.sum_filter]
        refine Finset.sum_congr rfl fun p _ => ?_
        simp only [f, rescale D hk, show u ∈ D from hu, and_true]
      · rw [Set.indicator_of_notMem hu]
        exact Finset.sum_nonneg fun p _ => profile_nonneg D hk E p _
    _ = _ := by
      rw [integral_finsetSum s hi]
      exact Finset.sum_congr rfl fun p _ => logHaar_integral_mul (hc p) (profile D κ E p)

end Echo
end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_SpectralBound_PrimeErrors
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Calibration.State.X_splice _root_.OAI.NumberTheory.Beal.Calibration.State.Z_splice _root_.OAI.NumberTheory.Beal.Calibration.State.scale_ask _root_.OAI.NumberTheory.Beal.Calibration.State.splice_splice _root_.OAI.NumberTheory.Beal.Calibration.Tree.Frame.slots_erase _root_.OAI.NumberTheory.Beal.Jets.Chart.len _root_.OAI.NumberTheory.Beal.NeutralSubstitution.logBand_hi _root_.OAI.NumberTheory.Beal.NeutralSubstitution.logBand_lo _root_.OAI.NumberTheory.Beal.Rate.Ladder.f_neg _root_.OAI.NumberTheory.Beal.Rate.Ladder.f_zero _root_.OAI.NumberTheory.Beal.Sensor.bandAt_scale _root_.OAI.NumberTheory.Beal.Sensor.bandAt_zero _root_.OAI.NumberTheory.Beal.Sensor.prob_scale _root_.OAI.NumberTheory.Beal.Sensor.ratio_bandAt _root_.OAI.NumberTheory.Beal.Sensor.ratio_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal

open Real OAI.NumberTheory.Transcendence.Arith Filter
open scoped Classical

namespace Echo

theorem mem_primes {u w : ℝ} {p : Nat.Primes} :
    p ∈ primes u w ↔ u ≤ log p.val ∧ log p.val < w := by
  rw [primes, Finset.mem_filter, PrimeEstimate.mem_primes]
  exact ⟨And.right, fun h => ⟨h.2.le,h⟩⟩

theorem eventually_clear (hp : PrimeEstimate.Result) :
    ∃ c > 0, ∀ᶠ u : ℝ in atTop, ∀ ε ≥ exp (-c * √u), Clear u ε := by
  obtain ⟨c,hc,h⟩ := hp.mertens
  refine ⟨c,hc, ?_⟩
  filter_upwards [eventually_forall_ge_atTop.mpr h] with u hu ε he x y hx hxy
  refine (hu x hx y hxy _
    (fun _ a b => mem_primes.mpr ⟨a.le,b⟩)
    (fun _ h => ⟨(mem_primes.mp h).1, (mem_primes.mp h).2.le⟩)).trans ?_
  exact (exp_le_exp.mpr (mul_le_mul_of_nonpos_left (sqrt_le_sqrt hx)
    (neg_nonpos.mpr hc.le))).trans he

variable {u w ε : ℝ} (D : Band)

theorem Clear.sum_depth (h : Clear u ε) (hle : u ≤ w) :
    ∑ p ∈ primes u w, depth D p ≤ (2 / D.lo) * (w-u+ε) := by
  simp only [depth, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (div_pos zero_lt_two D.pos).le
  exact sub_le_iff_le_add'.mp (le_of_abs_le (h u w le_rfl hle))

private theorem mem_log {E : Band} (p : Nat.Primes) {κ t : ℝ} (hk : 0 < κ) (ht : 0 < t) :
    p.val * (κ*t) ∈ E ↔
      log E.lo - (log κ + log t) ≤ log p.val ∧ log p.val < log E.hi - (log κ + log t) := by
  have hx := mul_pos (p_pos p) (mul_pos hk ht)
  rw [Band.mem_iff, ← log_le_log_iff E.pos hx, ← log_lt_log_iff hx E.hi_pos,
    log_mul (p_pos p).ne' (mul_pos hk ht).ne', log_mul hk.ne' ht.ne',
    sub_le_iff_le_add, lt_sub_iff_add_lt]

theorem Clear.sum_amount (h : Clear u ε) {κ : ℝ} (hk : 0 < κ) (E : Band)
    (hlo : u ≤ log (E.lo/κ) - log D.hi)
    (hhi : log (E.lo/κ) - log D.lo + E.len ≤ w) :
    (E.len - ε) * (2 * D.width) ≤ ∑ p ∈ primes u w, amount D κ E p := by
  apply Echo.sum_amount D hk
  intro t ht
  let x := log E.lo - (log κ + log t)
  let y := log E.hi - (log κ + log t)
  have he : y-x = E.len := by rw [E.len_eq]; dsimp [x,y] <;> ring
  have ht0 := D.mem_pos ht
  rw [log_div E.pos.ne' hk.ne'] at hlo hhi
  rw [E.len_eq] at hhi
  have hx : u ≤ x := by dsimp [x] <;> linarith [log_le_log ht0 ht.2.le]
  have hy : y ≤ w := by dsimp [y] <;> linarith [log_le_log D.pos ht.1]
  rw [show ((primes u w).filter (fun p => p.val * (κ*t) ∈ E)) = primes x y by
    ext p
    rw [Finset.mem_filter, mem_log p hk ht0, mem_primes, mem_primes]
    exact ⟨And.right, fun H => ⟨⟨hx.trans H.1, H.2.trans_le hy⟩,H⟩⟩, ← he]
  have hxy : x ≤ y := sub_nonneg.mp (he.ge.trans' E.len_pos.le)
  apply sub_le_comm.mp
  exact le_of_abs_le (by rw [abs_sub_comm]; exact h x y hx hxy)

end Echo

namespace Calibration.State

open Spectral
open scoped BigOperators

variable {K : Type} [Field K] [NumberField K] {s : Input K}
  {q : ℕ} {A : Type} [Fintype A] (S : State s q A)

theorem Regular.sum_rebate {S : State s q A} {g : Rate} {δ : ℝ}
    (hr : S.Regular g δ) {u w ε : ℝ} (hc : Echo.Clear u ε)
    (hlo : u ≤ g.r 49000 - log s.band.hi)
    (hhi : g.r 70000 - log s.band.lo + s.band.len ≤ w) :
    4 * s.band.width * (s.band.len - ε) * S.h ≤
      ∑ p ∈ Echo.primes u w, S.rebate p := by
  let m := (s.band.len - ε) * (2 * s.band.width)
  rw [show 4 * s.band.width * (s.band.len - ε) * S.h = 2 * (S.h * m) by dsimp [m]; ring]
  simp only [rebate, ← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [h, Finset.expect_mul, ← Finset.expect_sum_comm]
  refine Finset.expect_le_expect fun x _ => ?_
  rw [Finset.sum_comm, ← Multiset.card_coe, ← nsmul_eq_mul,
    ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun z _ => ?_
  have hl := hr.len x z Multiset.coe_mem
  obtain ⟨ha,hb⟩ := hr.freq x z Multiset.coe_mem
  have hp := div_pos z.1.band.pos S.κ_pos
  rw [← le_log_iff_exp_le hp] at ha
  rw [← log_le_iff_le_exp hp] at hb
  dsimp only [m]
  rw [← hl]
  apply hc.sum_amount _ S.κ_pos
  · exact hlo.trans (sub_le_sub_right ha _)
  · rw [hl]
    exact (add_le_add (sub_le_sub_right hb _) le_rfl).trans hhi

end Calibration.State
end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Spectral_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.leaf_hi _root_.OAI.NumberTheory.Beal.Angle.leaf_lo _root_.OAI.NumberTheory.Beal.Jets.Chart.len _root_.OAI.NumberTheory.Beal.NeutralSubstitution.logBand_hi _root_.OAI.NumberTheory.Beal.NeutralSubstitution.logBand_lo _root_.OAI.NumberTheory.Beal.Sensor.bandAt_scale _root_.OAI.NumberTheory.Beal.Sensor.bandAt_zero _root_.OAI.NumberTheory.Beal.Sensor.prob_scale _root_.OAI.NumberTheory.Beal.Sensor.ratio_bandAt _root_.OAI.NumberTheory.Beal.Sensor.ratio_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_win _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero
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

namespace Flag

variable (F : Flag)

theorem Null.psi_eq_zero {F : Flag} (h : F.Null) (band : Band) :
    F.psi band = 0 := by simp [psi, h.1, h.2.1, h.2.2]

end Flag

end OAI.NumberTheory.Beal.Spectral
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
-- module Solutions.OAIQ852BL.Beal_Weighted
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Beal.ScaledModel.countablyIncomplete _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.freq_zero _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.exact_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.unitDet_std _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.cp_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.cp_one _root_.OAI.NumberTheory.Beal.ScaledModel.cp_zero _root_.OAI.NumberTheory.Beal.ScaledModel.red_emb _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.Weighted.mem_overPrimes _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_ringEquivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivComplex_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_equivComplex _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Beal.Jets.Fontaine.v_abv
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
A small API for bookkeeping sums over finite places; product formula in
this notation. Wraps `OAI.NumberTheory.Transcendence.Arith.Place.Product`.
-/

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Weighted

open Function Filter Topology Real OAI.NumberTheory.Transcendence.Arith
open scoped BigOperators

variable {K : Type*} [Field K] [NumberField K]

variable {f g : FinPlace K → ℝ} {a b : ℝ}

lemma total_wsum (h : f.HasFiniteSupport) : Total f (wsum f) := ⟨h, rfl⟩

lemma total_wsum' (h : ∀ᶠ v in cofinite, f v = 0) : Total f (wsum f) :=
  total_wsum (eventually_cofinite.mp h)

namespace Total

lemma finite' (h : Total f a) :
    HasFiniteSupport (fun v ↦ v.place.weight * f v) :=
  h.finite.mul_right (fun v ↦ v.place.weight)

lemma add (hf : Total f a) (hg : Total g b) : Total (fun v ↦ f v + g v) (a + b) := by
  refine ⟨hf.finite.add hg.finite, ?_⟩
  rw [← hf.eq, ← hg.eq]
  simp only [wsum, mul_add]
  exact finsum_add_distrib hf.finite' hg.finite'

lemma mul (c : ℝ) (hf : Total f a) : Total (fun v ↦ c * f v) (c * a) := by
  refine ⟨hf.finite.mul_right (fun _ ↦ c), ?_⟩
  rw [← hf.eq, wsum, wsum, mul_finsum]
  exact finsum_congr fun v ↦ mul_left_comm ..

lemma neg (hf : Total f a) : Total (fun v ↦ -f v) (-a) := by simpa using hf.mul (-1)

lemma sub (hf : Total f a) (hg : Total g b) : Total (fun v ↦ f v - g v) (a - b) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

end Total

lemma total_resPrime (K : Type*) [Field K] [NumberField K]
    {f : Nat.Primes → ℝ} (hf : f.HasFiniteSupport) :
    Total (fun v : FinPlace K ↦ f v.resPrime) (∑ᶠ p, f p) := by
  let g (o : Option Nat.Primes) := o.elim 0 f
  have hg : g.HasFiniteSupport := by
    refine (hf.image some).subset ?_
    rintro (_ | p) hp
    · exact (hp rfl).elim
    · exact ⟨p, hp, rfl⟩
  have h := Place.hasFiniteSupport_base (K := K) hg
  refine ⟨h.preimage Place.fin_injective.injOn, ?_⟩
  have h' := Place.weighted_base K hg
  rw [finsum_option (f := g) hf, Place.finsum_split] at h'
  · simpa [g, wsum] using h'
  · exact h.mul_right Place.weight

/-- Product formula in terms of finite places and complex embeddings. -/
lemma total_log (x : K) :
    Total (fun v ↦ log (v.abv x)) (-(𝔼 σ : K →+* ℂ, log ‖σ x‖)) := by
  have h := Place.hasFiniteSupport_log x
  refine ⟨h.preimage Place.fin_injective.injOn, ?_⟩
  apply eq_neg_of_add_eq_zero_right
  have he : (𝔼 σ : K →+* ℂ, log ‖σ x‖) =
      ∑ᶠ v : Place K, (if v.base = none then v.weight * log (v.abv x) else 0) :=
    Emb.expect_place none (fun v ↦ log (v.abv x))
  rw [he, Place.finsum_split]
  · have hp := Place.product_formula x
    rw [Place.finsum_split] at hp
    · simpa [wsum] using hp
    · exact h.mul_right Place.weight
  · exact (Place.finite_base K none).subset (fun v hv ↦ Classical.byContradiction fun hn ↦ hv (ite_eq_right hn))

end OAI.NumberTheory.Beal.Weighted
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_WeightedSum
attribute [-instance] _root_.OAI.NumberTheory.Beal.ScaledModel.countablyIncomplete _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.freq_zero _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.exact_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.unitDet_std _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.cp_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.cp_one _root_.OAI.NumberTheory.Beal.ScaledModel.cp_zero _root_.OAI.NumberTheory.Beal.ScaledModel.red_emb _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_ringEquivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivComplex_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_equivComplex _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
Finset version of product formula helper `total_resPrime`.
Cf. also `OAI.NumberTheory.Beal.NeutralSubstitution.LocalBoxes` for analogous gauge lemmas.
-/

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Weighted
open Function OAI.NumberTheory.Transcendence.Arith
open scoped Classical

variable {K : Type*} [Field K] [NumberField K]

theorem Total.eq_sum {f : FinPlace K → ℝ} {c : ℝ} (hf : Total f c)
    (s : Finset (FinPlace K)) (hs : ∀ v ∉ s, f v = 0) :
    c = ∑ v ∈ s, v.place.weight * f v := by
  rw [← hf.eq]
  exact finsum_eq_sum_of_support_subset _ (fun v hv =>
    by_contra fun h => hv (by simp [hs v h]))

variable (K) in
theorem sum_overPrimes (s : Finset Nat.Primes) (f : Nat.Primes → ℝ) :
    ∑ v ∈ overPrimes K s, v.place.weight * f v.resPrime = ∑ p ∈ s, f p := by
  let g := (s : Set Nat.Primes).indicator f
  have hg : support g ⊆ s := Set.support_indicator_subset ..
  have he := (total_resPrime K (s.finite_toSet.subset hg)).eq_sum (overPrimes K s)
    (fun v hv => Set.indicator_of_notMem (mt mem_overPrimes.mpr hv) _)
  rw [finsum_eq_sum_of_support_subset _ hg] at he
  refine Eq.trans ?_ (he.symm.trans ?_)
  · exact Finset.sum_congr rfl fun v hv =>
      congrArg _ (Set.indicator_of_mem (mem_overPrimes.mp hv) _).symm
  · exact Finset.sum_congr rfl fun p hp => Set.indicator_of_mem hp _

end OAI.NumberTheory.Beal.Weighted
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_SpectralBound_Discriminant
attribute [-instance] _root_.OAI.NumberTheory.Beal.ScaledModel.countablyIncomplete _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.Chart.len _root_.OAI.NumberTheory.Beal.Jets.freq_zero _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.exact_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.unitDet_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.logBand_hi _root_.OAI.NumberTheory.Beal.NeutralSubstitution.logBand_lo _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.cp_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.cp_one _root_.OAI.NumberTheory.Beal.ScaledModel.cp_zero _root_.OAI.NumberTheory.Beal.ScaledModel.red_emb _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.Sensor.bandAt_scale _root_.OAI.NumberTheory.Beal.Sensor.bandAt_zero _root_.OAI.NumberTheory.Beal.Sensor.prob_scale _root_.OAI.NumberTheory.Beal.Sensor.ratio_bandAt _root_.OAI.NumberTheory.Beal.Sensor.ratio_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Beal.Jets.Fontaine.v_abv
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

variable {z : Scene s} {q : ℕ} {A : Type} {S : State s q A} {m : ℕ} {H : ℝ}

theorem Ready.top_pos (h : Ready z S m H) : 0 < S.top := z.low_pos.trans_le h.low_le

variable (s)

theorem bound_iff : s.Bound ↔ targetL s ≤ targetR s := by
  rw [targetL, targetR, add_le_add_iff_right,
    mul_le_mul_iff_right₀ (Nat.cast_pos.mpr Module.finrank_pos)]
  rfl

variable {s}

private theorem total_disc (K : Type) [Field K] [NumberField K] :
    Total (fun v : FinPlace K => log (v.abv (discr K)))
      (-(Module.finrank ℚ K * OAI.NumberTheory.ABC.logRootDiscriminant K)) := by
  rw [OAI.NumberTheory.ABC.logRootDiscriminant, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Module.finrank_pos.ne')]
  simpa using total_log (discr K : K)

theorem Scene.sum_charge (z : Scene s) :
    ∑ v ∈ z.small, v.place.weight * charge s v = targetL s := by
  have hs (v) (hv : v ∉ z.small) : summand s v = 0 := by
    have hf := z.covers.flag v hv
    simp [summand, hf.psi_eq_zero, hf.1, z.covers.delta v hv]
  have ht : Total (summand s) (wsum (summand s)) :=
    total_wsum' (z.small.finite_toSet.eventually_cofinite_notMem.mono fun v hv => hs v hv)
  have hc : Total (charge s) (targetL s) := by
    simpa only [targetL, mul_neg, sub_neg_eq_add] using!
      (ht.mul (Module.finrank ℚ K)).sub ((total_disc K).mul (2 * s.band.width))
  exact (hc.eq_sum z.small (fun v hv => by simp [charge, hs v hv, z.covers.disc v hv])).symm

end OAI.NumberTheory.Beal.SpectralBound
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_SpectralBound_TotalCost
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Beal.ScaledModel.countablyIncomplete _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Jets.Chart.len _root_.OAI.NumberTheory.Beal.Rate.Ladder.f_neg _root_.OAI.NumberTheory.Beal.Rate.Ladder.f_zero _root_.OAI.NumberTheory.Beal.Width.Family.packet_angle _root_.OAI.NumberTheory.Beal.Width.Family.packet_leaf _root_.OAI.NumberTheory.Beal.Width.Family.packet_stage _root_.OAI.NumberTheory.Beal.Width.widen_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.SpectralBound

open WindowPrice Calibration Spectral Weighted
open NumberField Real OAI.NumberTheory.Transcendence.Arith
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {s : Input K}
  {q : ℕ} {A : Type} [Fintype A]
  (z : Scene s) (S : State s q A)

theorem Scene.charge_eq (v : FinPlace K) :
    charge s v = z.gain v + 4 * z.loss v - z.change v := by
  unfold charge summand gain change
  ring

-- q852 port: named copy of Lean's auxiliary `margin._proof_1` (the carver cannot track `_proof_N` references)
theorem _root_.OAI.NumberTheory.Beal.SpectralBound.margin.q852aux_1 :
    Nat.AtLeastTwo
      (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat)
        (@OfNat.ofNat.{0} Nat (nat_lit 5) (instOfNatNat (nat_lit 5)))
        (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) := by
  intros; first | exact inferInstance | exact le_rfl

private theorem margin_identity (g : Rate) (l : ℝ) (h : 0 < S.top) :
    margin S g * l = capAt S l + l / S.top * (g.r 40000 - S.budget) := by
  unfold margin capAt State.budget
  field_simp
  ring

namespace Settled

variable {z S} {g : Rate} {ε : ℝ} {m : ℕ} {C : TestPrice K} {W : FinPlace K → TestPrice K}
  (h : Settled z S g ε m C W)
include h

/-- Recede from shallow marker depth to full depth with move taps. -/
private theorem recede (v : FinPlace K)
    (T : Test K S.P.env) (ht : T.Taps)
    {anchor change : ℝ}
    (moved : S.cost C (S.marks + T) ≤ anchor + change)
    (bare : S.cost C T ≤ anchor - S.budget + g.r 40000)
    {l saving : ℝ} (hn : 0 ≤ l) (hl : l ≤ S.top)
    (shallow_bound : S.cost (W v) (shallow S l) ≤ capAt S l - saving) :
    saving - change - (margin S g * l - l / S.top * change) ≤
      anchor - S.cost (W v) (S.marks + T) := by
  rw [margin_identity _ _ _ h.ready.top_pos]
  have r := h.record.recession v T ht l hn hl
  have hr0 := div_nonneg hn h.ready.top_pos.le
  have hr1 := sub_nonneg.mpr ((div_le_one h.ready.top_pos).mpr hl)
  linear_combination r + shallow_bound + (1-l/S.top)*moved + (l/S.top)*bare

theorem far_lower (v : FinPlace K) (hv : v ∉ z.small) :
    S.rebate v.resPrime - margin S g * Echo.depth s.band v.resPrime ≤
      S.cost C (S.pureTest z.U z.t) - S.cost (W v) (S.pureTest z.U z.t) := by
  simpa only [sub_zero, mul_zero] using!
    h.recede v _ (S.taps_taps_q852 _) (change := 0) (by rw [add_zero]; exact le_rfl) h.good.pureBare
      (Echo.depth_pos _ _).le ((Echo.depth_le ..).trans h.ready.far_le) (h.record.far v hv)

private theorem mixed_lower (v : FinPlace K) (hv : v ∈ z.small) :
    4 * z.loss v - z.change v - 2*ε ≤
      S.cost C (S.pureTest z.U z.t) - S.cost (W v) (S.mixTest z.U z.t v) := by
  have hm : S.cost C (S.mixTest z.U z.t v) ≤
      S.cost C (S.pureTest z.U z.t) + (z.change v + ε) := by
    rw [← add_assoc]
    exact h.good.mixed v hv
  refine le_trans ?_
    (h.recede v _ (S.taps_taps_q852 _) hm (h.good.mixedBare v hv)
      z.low_pos.le h.ready.low_le (h.record.near v hv))
  linear_combination h.balanced.low v hv

theorem near_lower (v : FinPlace K) (hv : v ∈ z.small) :
    v.place.weight * charge s v - (3 * v.place.weight + 1) * ε ≤
      v.place.weight *
        (S.cost C (S.pureTest z.U z.t) - S.cost (W v) (S.flagTest z.U z.t v)) := by
  have reserve : S.cost C S.archive + S.resCost .idle m (g.r 500000) ≤
      S.cost C (S.archivePlus m (g.r 500000)) + ε :=
    h.good.sharp
  have plus := (h.record.archivePlus v).trans h.balanced.oldFee
  have hw := v.place.weight_pos
  rw [z.charge_eq]
  linear_combination plus + v.place.weight *
    (reserve + h.record.archive v + h.record.exchange v hv + h.mixed_lower v hv)

private theorem neutral_rhs :
    S.cost C (S.pureTest z.U (z.t - s.band.width)) -
      S.cost C (S.pureTest z.U z.t) + S.κ * S.marks.fee / S.denom ≤
    targetR s + backlog S + (2 + 4 * Module.finrank ℚ K * s.band.width) * ε := by
  have hc := h.good.pure
  unfold State.b at hc
  unfold targetR backlog
  linear_combination hc + h.balanced.fee

theorem bound : targetL s ≤ targetR s + z.penalty * ε := by
  obtain ⟨P,hd,hb⟩ := h.balanced.solvency
  have small :
      targetL s - (∑ v ∈ z.small, (3 * v.place.weight + 1)) * ε ≤
      ∑ v ∈ z.small, v.place.weight *
        (S.cost C (S.pureTest z.U z.t) - S.cost (W v) (S.flagTest z.U z.t v)) := by
    rw [← z.sum_charge, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum h.near_lower
  have large :
      backlog S - ε ≤
      ∑ v ∈ overPrimes K P, v.place.weight *
        (S.cost C (S.pureTest z.U z.t) - S.cost (W v) (S.pureTest z.U z.t)) := by
    refine hb.trans ?_
    rw [← sum_overPrimes K]
    refine Finset.sum_le_sum fun v hv =>
      mul_le_mul_of_nonneg_left (h.far_lower v ?_) v.place.weight_pos.le
    exact fun hv' => Finset.disjoint_left.mp hd hv' hv
  have joint := (add_le_add small large).trans ((h.record.neutral _ hd).trans h.neutral_rhs)
  unfold Scene.penalty
  linear_combination joint

end Settled
end OAI.NumberTheory.Beal.SpectralBound
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_SpectralBound_GlobalEstimate
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ScaledModel.countablyIncomplete _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.freq_zero _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.exact_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.unitDet_std _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.cp_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.cp_one _root_.OAI.NumberTheory.Beal.ScaledModel.cp_zero _root_.OAI.NumberTheory.Beal.ScaledModel.red_emb _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.SpectralBound

open WindowPrice Spectral Calibration Weighted
open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {s : Input K} (z : Scene s)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
private theorem eventually_ready :
    ∀ᶠ g : Rate in atTop, ∀ {q : ℕ} {A : Type} [Fintype A]
      (S : State s q A) {ε : ℝ}, S.Regular g ε →
        ∀ {m : ℕ}, 0 < m → z.M ∣ m → Ready z S m (g.r 500000) := by
  filter_upwards [Rate.big_r z.U, Rate.big_r z.low, Rate.big_r (2 / s.band.lo)] with
    g hU hlow hfar q A _ S ε hr m hm hM
  exact {
    q_pos := by exact (by rename_i ec_h0 ec_h1 ec_h2; exact (OAI.NumberTheory.Beal.Rate.Ladder.Helper.nOfLt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) q (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.lt g (OAI.NumberTheory.Beal.Rate.Ladder.Fits.cast (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.cast q) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.zero OAI.NumberTheory.Beal.Rate.Ladder.U.zero) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 10000000000000))) OAI.NumberTheory.Beal.Rate.Ladder.U.any) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.lit_q852 g (nat_lit 0)) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.above_q852 g (OAI.NumberTheory.Beal.Rate.Ladder.Fits.cast (OAI.NumberTheory.Beal.Rate.n g (@OfNat.ofNat Nat (nat_lit 10000000) (instOfNatNat (nat_lit 10000000))))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.cast q) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 10000000000000))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 10000000000000)))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.viaN_q852 g g (@OfNat.ofNat Nat (nat_lit 10000000) (instOfNatNat (nat_lit 10000000))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 10000000000000))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 10000000000000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.home_q852 g (Int.ofNat (nat_lit 10000000)) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Beal.Rate.Ladder.Helper.nToLe_q852 (OAI.NumberTheory.Beal.Rate.n g (@OfNat.ofNat Nat (nat_lit 10000000) (instOfNatNat (nat_lit 10000000)))) q (@OAI.NumberTheory.Beal.Calibration.State.Regular.q_lo K ec_h0 ec_h1 s q A S g ε hr))) (@Eq.refl Bool Bool.true))))
    m_pos := hm
    dvd := hM
    basal x := (hr.d_bounds x).1
    top x := by exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.le_q852 g (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@OAI.NumberTheory.Beal.Calibration.State.d K ec_h0 ec_h1 s q A S x) (@OAI.NumberTheory.Beal.SpectralBound.Scene.U K ec_h0 ec_h1 s z))) (@OAI.NumberTheory.Beal.Calibration.State.top K ec_h0 ec_h1 s q A S) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.any (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 12000000002)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 200000000000))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 200000000000)))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.mul_q852 g (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@OAI.NumberTheory.Beal.Calibration.State.d K ec_h0 ec_h1 s q A S x) (@OAI.NumberTheory.Beal.SpectralBound.Scene.U K ec_h0 ec_h1 s z)) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 0))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.any (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 12000000001)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.lit_q852 g (nat_lit 4)) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.add_q852 g (@OAI.NumberTheory.Beal.Calibration.State.d K ec_h0 ec_h1 s q A S x) (@OAI.NumberTheory.Beal.SpectralBound.Scene.U K ec_h0 ec_h1 s z) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.zero (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 12000000000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.any (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1000000)))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.inter_q852 g (@OAI.NumberTheory.Beal.Calibration.State.d K ec_h0 ec_h1 s q A S x) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.zero OAI.NumberTheory.Beal.Rate.Ladder.U.any) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.any (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 12000000000)))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.above_q852 g (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@OAI.NumberTheory.Beal.Calibration.State.d K ec_h0 ec_h1 s q A S x) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.zero OAI.NumberTheory.Beal.Rate.Ladder.U.zero) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.zero_q852 g) (@OAI.NumberTheory.Beal.Calibration.State.Regular.d_bounds K ec_h0 ec_h1 s q A S g ε hr x).1) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.below_q852 g (@OAI.NumberTheory.Beal.Calibration.State.d K ec_h0 ec_h1 s q A S x) (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 12000) (@instOfNat (nat_lit 12000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 12000000000))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 12000000000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.home_q852 g (Int.ofNat (nat_lit 12000)) (@Eq.refl Bool Bool.true)) (@OAI.NumberTheory.Beal.Calibration.State.Regular.d_bounds K ec_h0 ec_h1 s q A S g ε hr x).2)) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.below_q852 g (@OAI.NumberTheory.Beal.SpectralBound.Scene.U K ec_h0 ec_h1 s z) (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 1000000))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1000000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.home_q852 g (Int.ofNat (nat_lit 1)) (@Eq.refl Bool Bool.true)) hU))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.inter_q852 g (@OAI.NumberTheory.Beal.Calibration.State.top K ec_h0 ec_h1 s q A S) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.any (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 200000000000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 200000000000))) OAI.NumberTheory.Beal.Rate.Ladder.U.any) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.below_q852 g (@OAI.NumberTheory.Beal.Calibration.State.top K ec_h0 ec_h1 s q A S) (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 200000) (@instOfNat (nat_lit 200000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 200000000000))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 200000000000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.home_q852 g (Int.ofNat (nat_lit 200000)) (@Eq.refl Bool Bool.true)) (OAI.NumberTheory.Beal.Rate.Ladder.Helper.eqToLe_q852 (@OAI.NumberTheory.Beal.Calibration.State.top K ec_h0 ec_h1 s q A S) (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 200000) (@instOfNat (nat_lit 200000)))) (@OAI.NumberTheory.Beal.Calibration.State.Regular.top K ec_h0 ec_h1 s q A S g ε hr))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.above_q852 g (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 200000) (@instOfNat (nat_lit 200000)))) (@OAI.NumberTheory.Beal.Calibration.State.top K ec_h0 ec_h1 s q A S) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 200000000000))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 200000000000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.home_q852 g (Int.ofNat (nat_lit 200000)) (@Eq.refl Bool Bool.true)) (OAI.NumberTheory.Beal.Rate.Ladder.Helper.eqToGe_q852 (@OAI.NumberTheory.Beal.Calibration.State.top K ec_h0 ec_h1 s q A S) (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 200000) (@instOfNat (nat_lit 200000)))) (@OAI.NumberTheory.Beal.Calibration.State.Regular.top K ec_h0 ec_h1 s q A S g ε hr)))) (@Eq.refl Bool Bool.true)))
    ceil x := by exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.le_q852 g (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@OAI.NumberTheory.Beal.Calibration.State.d K ec_h0 ec_h1 s q A S x) (@OAI.NumberTheory.Beal.SpectralBound.Scene.U K ec_h0 ec_h1 s z)) (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 500000) (@instOfNat (nat_lit 500000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.any (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 12000000001)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 500000000000))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 500000000000)))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.add_q852 g (@OAI.NumberTheory.Beal.Calibration.State.d K ec_h0 ec_h1 s q A S x) (@OAI.NumberTheory.Beal.SpectralBound.Scene.U K ec_h0 ec_h1 s z) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.zero (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 12000000000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.any (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1000000)))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.inter_q852 g (@OAI.NumberTheory.Beal.Calibration.State.d K ec_h0 ec_h1 s q A S x) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.zero OAI.NumberTheory.Beal.Rate.Ladder.U.any) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.any (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 12000000000)))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.above_q852 g (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@OAI.NumberTheory.Beal.Calibration.State.d K ec_h0 ec_h1 s q A S x) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.zero OAI.NumberTheory.Beal.Rate.Ladder.U.zero) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.zero_q852 g) (@OAI.NumberTheory.Beal.Calibration.State.Regular.d_bounds K ec_h0 ec_h1 s q A S g ε hr x).1) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.below_q852 g (@OAI.NumberTheory.Beal.Calibration.State.d K ec_h0 ec_h1 s q A S x) (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 12000) (@instOfNat (nat_lit 12000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 12000000000))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 12000000000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.home_q852 g (Int.ofNat (nat_lit 12000)) (@Eq.refl Bool Bool.true)) (@OAI.NumberTheory.Beal.Calibration.State.Regular.d_bounds K ec_h0 ec_h1 s q A S g ε hr x).2)) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.below_q852 g (@OAI.NumberTheory.Beal.SpectralBound.Scene.U K ec_h0 ec_h1 s z) (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 1000000))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1000000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.home_q852 g (Int.ofNat (nat_lit 1)) (@Eq.refl Bool Bool.true)) hU)) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.home_q852 g (Int.ofNat (nat_lit 500000)) (@Eq.refl Bool Bool.true)) (@Eq.refl Bool Bool.true)))
    len := hr.len
    low_le := by exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.le_q852 g (@OAI.NumberTheory.Beal.SpectralBound.Scene.low K ec_h0 ec_h1 s z) (@OAI.NumberTheory.Beal.Calibration.State.top K ec_h0 ec_h1 s q A S) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.any (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1000000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 200000000000))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 200000000000)))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.below_q852 g (@OAI.NumberTheory.Beal.SpectralBound.Scene.low K ec_h0 ec_h1 s z) (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 1000000))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1000000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.home_q852 g (Int.ofNat (nat_lit 1)) (@Eq.refl Bool Bool.true)) hlow) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.inter_q852 g (@OAI.NumberTheory.Beal.Calibration.State.top K ec_h0 ec_h1 s q A S) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.any (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 200000000000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 200000000000))) OAI.NumberTheory.Beal.Rate.Ladder.U.any) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.below_q852 g (@OAI.NumberTheory.Beal.Calibration.State.top K ec_h0 ec_h1 s q A S) (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 200000) (@instOfNat (nat_lit 200000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 200000000000))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 200000000000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.home_q852 g (Int.ofNat (nat_lit 200000)) (@Eq.refl Bool Bool.true)) (OAI.NumberTheory.Beal.Rate.Ladder.Helper.eqToLe_q852 (@OAI.NumberTheory.Beal.Calibration.State.top K ec_h0 ec_h1 s q A S) (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 200000) (@instOfNat (nat_lit 200000)))) (@OAI.NumberTheory.Beal.Calibration.State.Regular.top K ec_h0 ec_h1 s q A S g ε hr))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.above_q852 g (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 200000) (@instOfNat (nat_lit 200000)))) (@OAI.NumberTheory.Beal.Calibration.State.top K ec_h0 ec_h1 s q A S) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 200000000000))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 200000000000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.home_q852 g (Int.ofNat (nat_lit 200000)) (@Eq.refl Bool Bool.true)) (OAI.NumberTheory.Beal.Rate.Ladder.Helper.eqToGe_q852 (@OAI.NumberTheory.Beal.Calibration.State.top K ec_h0 ec_h1 s q A S) (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 200000) (@instOfNat (nat_lit 200000)))) (@OAI.NumberTheory.Beal.Calibration.State.Regular.top K ec_h0 ec_h1 s q A S g ε hr)))) (@Eq.refl Bool Bool.true)))
    far_le := by exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.le_q852 g (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (OAI.NumberTheory.Beal.Band.lo (@OAI.NumberTheory.Beal.Spectral.Input.band K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.top K ec_h0 ec_h1 s q A S) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.any (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1000000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 200000000000))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 200000000000)))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.below_q852 g (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (OAI.NumberTheory.Beal.Band.lo (@OAI.NumberTheory.Beal.Spectral.Input.band K ec_h0 ec_h1 s))) (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 1000000))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1000000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.home_q852 g (Int.ofNat (nat_lit 1)) (@Eq.refl Bool Bool.true)) hfar) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.inter_q852 g (@OAI.NumberTheory.Beal.Calibration.State.top K ec_h0 ec_h1 s q A S) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.any (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 200000000000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 200000000000))) OAI.NumberTheory.Beal.Rate.Ladder.U.any) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.below_q852 g (@OAI.NumberTheory.Beal.Calibration.State.top K ec_h0 ec_h1 s q A S) (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 200000) (@instOfNat (nat_lit 200000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 200000000000))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 200000000000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.home_q852 g (Int.ofNat (nat_lit 200000)) (@Eq.refl Bool Bool.true)) (OAI.NumberTheory.Beal.Rate.Ladder.Helper.eqToLe_q852 (@OAI.NumberTheory.Beal.Calibration.State.top K ec_h0 ec_h1 s q A S) (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 200000) (@instOfNat (nat_lit 200000)))) (@OAI.NumberTheory.Beal.Calibration.State.Regular.top K ec_h0 ec_h1 s q A S g ε hr))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.above_q852 g (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 200000) (@instOfNat (nat_lit 200000)))) (@OAI.NumberTheory.Beal.Calibration.State.top K ec_h0 ec_h1 s q A S) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 200000000000))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 200000000000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.home_q852 g (Int.ofNat (nat_lit 200000)) (@Eq.refl Bool Bool.true)) (OAI.NumberTheory.Beal.Rate.Ladder.Helper.eqToGe_q852 (@OAI.NumberTheory.Beal.Calibration.State.top K ec_h0 ec_h1 s q A S) (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 200000) (@instOfNat (nat_lit 200000)))) (@OAI.NumberTheory.Beal.Calibration.State.Regular.top K ec_h0 ec_h1 s q A S g ε hr)))) (@Eq.refl Bool Bool.true))) }

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
private theorem eventually_margin (s : Input K) :
    ∀ᶠ g : Rate in atTop, ∀ {q : ℕ} {A : Type} [Fintype A] [Nonempty A]
      (S : State s q A) {ε : ℝ}, S.Regular g ε →
        margin S g ∈ Set.Icc 0 (g.r (-150000)) := by
  filter_upwards [Rate.big_n (Fintype.card (Letter s.m)),
    Rate.big_n (Module.finrank ℚ K)] with g hcard hrank q A _ _ S ε hr
  unfold margin
  constructor <;> first
                    | exact
                        (by rename_i ec_h0 ec_h1 ec_h2 ec_h3; exact (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.le_q852 g (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 6) (@instOfNatAtLeastTwo Real (nat_lit 6) Real.instNatCast OAI.NumberTheory.Beal.SpectralBound.margin.q852aux_1)) (OAI.NumberTheory.Beal.Angle.η (@OAI.NumberTheory.Beal.Packet.angle K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)))) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@Fintype.card (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (@instFintypeSum (OAI.NumberTheory.Beal.Calibration.Coord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (OAI.NumberTheory.Beal.Calibration.Coord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (@instFintypeSum (OAI.NumberTheory.Beal.Calibration.XCoord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@instFintypeSum (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))
    (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@instFintypeSum (OAI.NumberTheory.Beal.Calibration.XCoord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@instFintypeSum (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) (@OAI.NumberTheory.Beal.Calibration.State.h K ec_h0 ec_h1 s q A S ec_h2)) (@Nat.cast Real Real.instNatCast (@Module.finrank Rat K Rat.semiring (@Semiring.toAddCommMonoid K (@CommSemiring.toSemiring K (@Semifield.toCommSemiring K (@Field.toSemifield K ec_h0)))) (@Algebra.toModule Rat K Rat.commSemiring (@CommSemiring.toSemiring K (@Semifield.toCommSemiring K (@Field.toSemifield K ec_h0))) (@DivisionRing.toRatAlgebra K (@Field.toDivisionRing K ec_h0) (@NumberField.to_charZero K ec_h0 ec_h1))))))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 40000) (@instOfNat
    (nat_lit 40000)))) (@OAI.NumberTheory.Beal.Calibration.State.top K ec_h0 ec_h1 s q A S))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.zero OAI.NumberTheory.Beal.Rate.Ladder.U.zero) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.negSucc (nat_lit 159999999999))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.negSucc (nat_lit 159999999998)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.zero_q852 g) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.add_q852 g (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 6) (@instOfNatAtLeastTwo Real (nat_lit 6) Real.instNatCast OAI.NumberTheory.Beal.SpectralBound.margin.q852aux_1)) (OAI.NumberTheory.Beal.Angle.η (@OAI.NumberTheory.Beal.Packet.angle K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)))) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@Fintype.card (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (@instFintypeSum (OAI.NumberTheory.Beal.Calibration.Coord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (OAI.NumberTheory.Beal.Calibration.Coord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))
    (@instFintypeSum (OAI.NumberTheory.Beal.Calibration.XCoord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@instFintypeSum (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@instFintypeSum (OAI.NumberTheory.Beal.Calibration.XCoord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@instFintypeSum (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) (@OAI.NumberTheory.Beal.Calibration.State.h K ec_h0 ec_h1 s q A S ec_h2)) (@Nat.cast Real Real.instNatCast (@Module.finrank Rat K Rat.semiring (@Semiring.toAddCommMonoid K (@CommSemiring.toSemiring K (@Semifield.toCommSemiring K (@Field.toSemifield K ec_h0)))) (@Algebra.toModule Rat K Rat.commSemiring (@CommSemiring.toSemiring K (@Semifield.toCommSemiring K (@Field.toSemifield K ec_h0))) (@DivisionRing.toRatAlgebra K
    (@Field.toDivisionRing K ec_h0) (@NumberField.to_charZero K ec_h0 ec_h1))))))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 40000) (@instOfNat (nat_lit 40000)))) (@OAI.NumberTheory.Beal.Calibration.State.top K ec_h0 ec_h1 s q A S)) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.zero (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.negSucc (nat_lit 999987998999997)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.negSucc (nat_lit 159999999999))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.negSucc (nat_lit 159999999999)))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.mul_q852 g (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 6) (@instOfNatAtLeastTwo Real (nat_lit 6) Real.instNatCast OAI.NumberTheory.Beal.SpectralBound.margin.q852aux_1)) (OAI.NumberTheory.Beal.Angle.η (@OAI.NumberTheory.Beal.Packet.angle K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)))) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@Fintype.card (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (@instFintypeSum (OAI.NumberTheory.Beal.Calibration.Coord
    (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (OAI.NumberTheory.Beal.Calibration.Coord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (@instFintypeSum (OAI.NumberTheory.Beal.Calibration.XCoord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@instFintypeSum (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@instFintypeSum (OAI.NumberTheory.Beal.Calibration.XCoord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@instFintypeSum (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) (@OAI.NumberTheory.Beal.Calibration.State.h K ec_h0 ec_h1 s q A S ec_h2)) (@Nat.cast Real Real.instNatCast (@Module.finrank Rat K Rat.semiring (@Semiring.toAddCommMonoid K (@CommSemiring.toSemiring K (@Semifield.toCommSemiring K (@Field.toSemifield K ec_h0))))
    (@Algebra.toModule Rat K Rat.commSemiring (@CommSemiring.toSemiring K (@Semifield.toCommSemiring K (@Field.toSemifield K ec_h0))) (@DivisionRing.toRatAlgebra K (@Field.toDivisionRing K ec_h0) (@NumberField.to_charZero K ec_h0 ec_h1)))))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.negSucc (nat_lit 999999999999999))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.negSucc (nat_lit 999999999999998)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.zero (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 12001000001)))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.mul_q852 g (@OfNat.ofNat Real (nat_lit 6) (@instOfNatAtLeastTwo Real (nat_lit 6) Real.instNatCast OAI.NumberTheory.Beal.SpectralBound.margin.q852aux_1)) (OAI.NumberTheory.Beal.Angle.η (@OAI.NumberTheory.Beal.Packet.angle K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 0))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.negSucc (nat_lit 999999999999999))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.negSucc (nat_lit 999999999999999)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.lit_q852 g (nat_lit 6))
    (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.inter_q852 g (OAI.NumberTheory.Beal.Angle.η (@OAI.NumberTheory.Beal.Packet.angle K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.any (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.negSucc (nat_lit 999999999999999)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.negSucc (nat_lit 999999999999999))) OAI.NumberTheory.Beal.Rate.Ladder.U.any) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.below_q852 g (OAI.NumberTheory.Beal.Angle.η (@OAI.NumberTheory.Beal.Packet.angle K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S))) (OAI.NumberTheory.Beal.Rate.r g (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1000000000) (@instOfNat (nat_lit 1000000000))))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.negSucc (nat_lit 999999999999999))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.negSucc (nat_lit 999999999999999)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.home_q852 g (Int.negSucc (nat_lit 999999999)) (@Eq.refl Bool Bool.true)) (OAI.NumberTheory.Beal.Rate.Ladder.Helper.eqToLe_q852 (OAI.NumberTheory.Beal.Angle.η (@OAI.NumberTheory.Beal.Packet.angle K ec_h0 q
    (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S))) (OAI.NumberTheory.Beal.Rate.r g (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1000000000) (@instOfNat (nat_lit 1000000000))))) (@OAI.NumberTheory.Beal.Calibration.State.Regular.eta K ec_h0 ec_h1 s q A S g ε hr))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.above_q852 g (OAI.NumberTheory.Beal.Rate.r g (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1000000000) (@instOfNat (nat_lit 1000000000))))) (OAI.NumberTheory.Beal.Angle.η (@OAI.NumberTheory.Beal.Packet.angle K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.negSucc (nat_lit 999999999999999))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.negSucc (nat_lit 999999999999999)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.home_q852 g (Int.negSucc (nat_lit 999999999)) (@Eq.refl Bool Bool.true)) (OAI.NumberTheory.Beal.Rate.Ladder.Helper.eqToGe_q852 (OAI.NumberTheory.Beal.Angle.η (@OAI.NumberTheory.Beal.Packet.angle K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S))) (OAI.NumberTheory.Beal.Rate.r g
    (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1000000000) (@instOfNat (nat_lit 1000000000))))) (@OAI.NumberTheory.Beal.Calibration.State.Regular.eta K ec_h0 ec_h1 s q A S g ε hr))))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.add_q852 g (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@Fintype.card (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (@instFintypeSum (OAI.NumberTheory.Beal.Calibration.Coord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (OAI.NumberTheory.Beal.Calibration.Coord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (@instFintypeSum (OAI.NumberTheory.Beal.Calibration.XCoord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@instFintypeSum (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@instFintypeSum (OAI.NumberTheory.Beal.Calibration.XCoord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@instFintypeSum (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat Nat (nat_lit 2)
    (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) (@OAI.NumberTheory.Beal.Calibration.State.h K ec_h0 ec_h1 s q A S ec_h2)) (@Nat.cast Real Real.instNatCast (@Module.finrank Rat K Rat.semiring (@Semiring.toAddCommMonoid K (@CommSemiring.toSemiring K (@Semifield.toCommSemiring K (@Field.toSemifield K ec_h0)))) (@Algebra.toModule Rat K Rat.commSemiring (@CommSemiring.toSemiring K (@Semifield.toCommSemiring K (@Field.toSemifield K ec_h0))) (@DivisionRing.toRatAlgebra K (@Field.toDivisionRing K ec_h0) (@NumberField.to_charZero K ec_h0 ec_h1))))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.zero (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 12001000000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.zero (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1000000)))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.mul_q852 g (@Nat.cast Real Real.instNatCast (@Fintype.card (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (@instFintypeSum (OAI.NumberTheory.Beal.Calibration.Coord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (OAI.NumberTheory.Beal.Calibration.Coord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (@instFintypeSum (OAI.NumberTheory.Beal.Calibration.XCoord
    (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@instFintypeSum (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@instFintypeSum (OAI.NumberTheory.Beal.Calibration.XCoord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@instFintypeSum (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) (@OAI.NumberTheory.Beal.Calibration.State.h K ec_h0 ec_h1 s q A S ec_h2) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.zero (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1000000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.zero (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 12000000000)))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.inter_q852 g (OAI.NumberTheory.Beal.Rate.Ladder.Fits.cast
    (@Fintype.card (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (@instFintypeSum (OAI.NumberTheory.Beal.Calibration.Coord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (OAI.NumberTheory.Beal.Calibration.Coord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (@instFintypeSum (OAI.NumberTheory.Beal.Calibration.XCoord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@instFintypeSum (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@instFintypeSum (OAI.NumberTheory.Beal.Calibration.XCoord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@instFintypeSum (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.zero OAI.NumberTheory.Beal.Rate.Ladder.U.any)
    (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.any (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1000000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.natNN_q852 g (@Fintype.card (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (@instFintypeSum (OAI.NumberTheory.Beal.Calibration.Coord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (OAI.NumberTheory.Beal.Calibration.Coord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (@instFintypeSum (OAI.NumberTheory.Beal.Calibration.XCoord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@instFintypeSum (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@instFintypeSum (OAI.NumberTheory.Beal.Calibration.XCoord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@instFintypeSum (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin.fintype (@OfNat.ofNat Nat
    (nat_lit 2) (instOfNatNat (nat_lit 2))))) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.below_q852 g (OAI.NumberTheory.Beal.Rate.Ladder.Fits.cast (@Fintype.card (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (@instFintypeSum (OAI.NumberTheory.Beal.Calibration.Coord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (OAI.NumberTheory.Beal.Calibration.Coord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (@instFintypeSum (OAI.NumberTheory.Beal.Calibration.XCoord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@instFintypeSum (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@instFintypeSum (OAI.NumberTheory.Beal.Calibration.XCoord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@instFintypeSum (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin.fintype
    (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.cast (OAI.NumberTheory.Beal.Rate.n g (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 1000000))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1000000)))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.viaN_q852 g g (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 1000000))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1000000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.home_q852 g (Int.ofNat (nat_lit 1)) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Beal.Rate.Ladder.Helper.nToLe_q852 (@Fintype.card (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (@instFintypeSum (OAI.NumberTheory.Beal.Calibration.Coord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (OAI.NumberTheory.Beal.Calibration.Coord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (@instFintypeSum (OAI.NumberTheory.Beal.Calibration.XCoord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@instFintypeSum (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))
    (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@instFintypeSum (OAI.NumberTheory.Beal.Calibration.XCoord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@instFintypeSum (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (OAI.NumberTheory.Beal.Rate.n g (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) hcard))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.inter_q852 g (@OAI.NumberTheory.Beal.Calibration.State.h K ec_h0 ec_h1 s q A S ec_h2) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.zero OAI.NumberTheory.Beal.Rate.Ladder.U.any) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.any (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 12000000000)))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.above_q852 g (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@OAI.NumberTheory.Beal.Calibration.State.h K ec_h0 ec_h1 s q A S ec_h2)
    (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.zero OAI.NumberTheory.Beal.Rate.Ladder.U.zero) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.zero_q852 g) (@OAI.NumberTheory.Beal.Calibration.State.h_nonneg K ec_h0 ec_h1 s q A ec_h2 S)) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.below_q852 g (@OAI.NumberTheory.Beal.Calibration.State.h K ec_h0 ec_h1 s q A S ec_h2) (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 12000) (@instOfNat (nat_lit 12000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 12000000000))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 12000000000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.home_q852 g (Int.ofNat (nat_lit 12000)) (@Eq.refl Bool Bool.true)) (@OAI.NumberTheory.Beal.Calibration.State.Regular.h_le K ec_h0 ec_h1 s q A ec_h2 S g ε hr ec_h3)))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.inter_q852 g (OAI.NumberTheory.Beal.Rate.Ladder.Fits.cast (@Module.finrank Rat K Rat.semiring (@Semiring.toAddCommMonoid K (@CommSemiring.toSemiring K (@Semifield.toCommSemiring K (@Field.toSemifield K ec_h0)))) (@Algebra.toModule Rat K Rat.commSemiring (@CommSemiring.toSemiring K (@Semifield.toCommSemiring K (@Field.toSemifield K ec_h0))) (@DivisionRing.toRatAlgebra K (@Field.toDivisionRing K ec_h0) (@NumberField.to_charZero K ec_h0 ec_h1))))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.zero OAI.NumberTheory.Beal.Rate.Ladder.U.any) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.any
    (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1000000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.natNN_q852 g (@Module.finrank Rat K Rat.semiring (@Semiring.toAddCommMonoid K (@CommSemiring.toSemiring K (@Semifield.toCommSemiring K (@Field.toSemifield K ec_h0)))) (@Algebra.toModule Rat K Rat.commSemiring (@CommSemiring.toSemiring K (@Semifield.toCommSemiring K (@Field.toSemifield K ec_h0))) (@DivisionRing.toRatAlgebra K (@Field.toDivisionRing K ec_h0) (@NumberField.to_charZero K ec_h0 ec_h1))))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.below_q852 g (OAI.NumberTheory.Beal.Rate.Ladder.Fits.cast (@Module.finrank Rat K Rat.semiring (@Semiring.toAddCommMonoid K (@CommSemiring.toSemiring K (@Semifield.toCommSemiring K (@Field.toSemifield K ec_h0)))) (@Algebra.toModule Rat K Rat.commSemiring (@CommSemiring.toSemiring K (@Semifield.toCommSemiring K (@Field.toSemifield K ec_h0))) (@DivisionRing.toRatAlgebra K (@Field.toDivisionRing K ec_h0) (@NumberField.to_charZero K ec_h0 ec_h1))))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.cast (OAI.NumberTheory.Beal.Rate.n g (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 1000000))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1000000)))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.viaN_q852 g g (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg
    (Int.ofNat (nat_lit 1000000))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1000000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.home_q852 g (Int.ofNat (nat_lit 1)) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Beal.Rate.Ladder.Helper.nToLe_q852 (@Module.finrank Rat K Rat.semiring (@Semiring.toAddCommMonoid K (@CommSemiring.toSemiring K (@Semifield.toCommSemiring K (@Field.toSemifield K ec_h0)))) (@Algebra.toModule Rat K Rat.commSemiring (@CommSemiring.toSemiring K (@Semifield.toCommSemiring K (@Field.toSemifield K ec_h0))) (@DivisionRing.toRatAlgebra K (@Field.toDivisionRing K ec_h0) (@NumberField.to_charZero K ec_h0 ec_h1)))) (OAI.NumberTheory.Beal.Rate.n g (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) hrank))))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.div_q852 g (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 40000) (@instOfNat (nat_lit 40000)))) (@OAI.NumberTheory.Beal.Calibration.State.top K ec_h0 ec_h1 s q A S) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 40000000000))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 40000000000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 200000000000))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 200000000000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.home_q852 g (Int.ofNat (nat_lit 40000)) (@Eq.refl Bool Bool.true)) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.inter_q852 g
    (@OAI.NumberTheory.Beal.Calibration.State.top K ec_h0 ec_h1 s q A S) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.any (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 200000000000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 200000000000))) OAI.NumberTheory.Beal.Rate.Ladder.U.any) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.below_q852 g (@OAI.NumberTheory.Beal.Calibration.State.top K ec_h0 ec_h1 s q A S) (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 200000) (@instOfNat (nat_lit 200000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 200000000000))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 200000000000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.home_q852 g (Int.ofNat (nat_lit 200000)) (@Eq.refl Bool Bool.true)) (OAI.NumberTheory.Beal.Rate.Ladder.Helper.eqToLe_q852 (@OAI.NumberTheory.Beal.Calibration.State.top K ec_h0 ec_h1 s q A S) (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 200000) (@instOfNat (nat_lit 200000)))) (@OAI.NumberTheory.Beal.Calibration.State.Regular.top K ec_h0 ec_h1 s q A S g ε hr))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.above_q852 g (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 200000) (@instOfNat (nat_lit 200000)))) (@OAI.NumberTheory.Beal.Calibration.State.top K ec_h0 ec_h1 s q A S) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg
    (Int.ofNat (nat_lit 200000000000))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 200000000000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.home_q852 g (Int.ofNat (nat_lit 200000)) (@Eq.refl Bool Bool.true)) (OAI.NumberTheory.Beal.Rate.Ladder.Helper.eqToGe_q852 (@OAI.NumberTheory.Beal.Calibration.State.top K ec_h0 ec_h1 s q A S) (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 200000) (@instOfNat (nat_lit 200000)))) (@OAI.NumberTheory.Beal.Calibration.State.Regular.top K ec_h0 ec_h1 s q A S g ε hr)))))) (@Eq.refl Bool Bool.true)))
                    | exact
                        (by rename_i ec_h0 ec_h1 ec_h2 ec_h3; exact (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.le_q852 g (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 6) (@instOfNatAtLeastTwo Real (nat_lit 6) Real.instNatCast OAI.NumberTheory.Beal.SpectralBound.margin.q852aux_1)) (OAI.NumberTheory.Beal.Angle.η (@OAI.NumberTheory.Beal.Packet.angle K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)))) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@Fintype.card (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (@instFintypeSum (OAI.NumberTheory.Beal.Calibration.Coord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (OAI.NumberTheory.Beal.Calibration.Coord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (@instFintypeSum (OAI.NumberTheory.Beal.Calibration.XCoord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@instFintypeSum (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype
    (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@instFintypeSum (OAI.NumberTheory.Beal.Calibration.XCoord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@instFintypeSum (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) (@OAI.NumberTheory.Beal.Calibration.State.h K ec_h0 ec_h1 s q A S ec_h2)) (@Nat.cast Real Real.instNatCast (@Module.finrank Rat K Rat.semiring (@Semiring.toAddCommMonoid K (@CommSemiring.toSemiring K (@Semifield.toCommSemiring K (@Field.toSemifield K ec_h0)))) (@Algebra.toModule Rat K Rat.commSemiring (@CommSemiring.toSemiring K (@Semifield.toCommSemiring K (@Field.toSemifield K ec_h0))) (@DivisionRing.toRatAlgebra K (@Field.toDivisionRing K ec_h0) (@NumberField.to_charZero K ec_h0 ec_h1))))))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 40000) (@instOfNat (nat_lit 40000)))) (@OAI.NumberTheory.Beal.Calibration.State.top K ec_h0 ec_h1 s q A S)))
    (OAI.NumberTheory.Beal.Rate.r g (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 150000) (@instOfNat (nat_lit 150000))))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.negSucc (nat_lit 159999999999))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.negSucc (nat_lit 159999999998)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.negSucc (nat_lit 149999999999))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.negSucc (nat_lit 149999999999)))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.add_q852 g (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 6) (@instOfNatAtLeastTwo Real (nat_lit 6) Real.instNatCast OAI.NumberTheory.Beal.SpectralBound.margin.q852aux_1)) (OAI.NumberTheory.Beal.Angle.η (@OAI.NumberTheory.Beal.Packet.angle K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)))) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@Fintype.card (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (@instFintypeSum (OAI.NumberTheory.Beal.Calibration.Coord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (OAI.NumberTheory.Beal.Calibration.Coord
    (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (@instFintypeSum (OAI.NumberTheory.Beal.Calibration.XCoord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@instFintypeSum (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@instFintypeSum (OAI.NumberTheory.Beal.Calibration.XCoord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@instFintypeSum (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) (@OAI.NumberTheory.Beal.Calibration.State.h K ec_h0 ec_h1 s q A S ec_h2)) (@Nat.cast Real Real.instNatCast (@Module.finrank Rat K Rat.semiring (@Semiring.toAddCommMonoid K (@CommSemiring.toSemiring K (@Semifield.toCommSemiring K (@Field.toSemifield K ec_h0)))) (@Algebra.toModule Rat K Rat.commSemiring (@CommSemiring.toSemiring K (@Semifield.toCommSemiring K
    (@Field.toSemifield K ec_h0))) (@DivisionRing.toRatAlgebra K (@Field.toDivisionRing K ec_h0) (@NumberField.to_charZero K ec_h0 ec_h1))))))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 40000) (@instOfNat (nat_lit 40000)))) (@OAI.NumberTheory.Beal.Calibration.State.top K ec_h0 ec_h1 s q A S)) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.zero (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.negSucc (nat_lit 999987998999997)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.negSucc (nat_lit 159999999999))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.negSucc (nat_lit 159999999999)))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.mul_q852 g (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 6) (@instOfNatAtLeastTwo Real (nat_lit 6) Real.instNatCast OAI.NumberTheory.Beal.SpectralBound.margin.q852aux_1)) (OAI.NumberTheory.Beal.Angle.η (@OAI.NumberTheory.Beal.Packet.angle K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)))) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@Fintype.card (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))
    (@instFintypeSum (OAI.NumberTheory.Beal.Calibration.Coord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (OAI.NumberTheory.Beal.Calibration.Coord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (@instFintypeSum (OAI.NumberTheory.Beal.Calibration.XCoord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@instFintypeSum (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@instFintypeSum (OAI.NumberTheory.Beal.Calibration.XCoord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@instFintypeSum (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) (@OAI.NumberTheory.Beal.Calibration.State.h K ec_h0 ec_h1 s q A S ec_h2)) (@Nat.cast Real Real.instNatCast (@Module.finrank Rat K Rat.semiring (@Semiring.toAddCommMonoid K (@CommSemiring.toSemiring K
    (@Semifield.toCommSemiring K (@Field.toSemifield K ec_h0)))) (@Algebra.toModule Rat K Rat.commSemiring (@CommSemiring.toSemiring K (@Semifield.toCommSemiring K (@Field.toSemifield K ec_h0))) (@DivisionRing.toRatAlgebra K (@Field.toDivisionRing K ec_h0) (@NumberField.to_charZero K ec_h0 ec_h1)))))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.negSucc (nat_lit 999999999999999))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.negSucc (nat_lit 999999999999998)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.zero (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 12001000001)))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.mul_q852 g (@OfNat.ofNat Real (nat_lit 6) (@instOfNatAtLeastTwo Real (nat_lit 6) Real.instNatCast OAI.NumberTheory.Beal.SpectralBound.margin.q852aux_1)) (OAI.NumberTheory.Beal.Angle.η (@OAI.NumberTheory.Beal.Packet.angle K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 0))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.negSucc (nat_lit 999999999999999))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.negSucc (nat_lit 999999999999999)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.lit_q852 g
    (nat_lit 6)) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.inter_q852 g (OAI.NumberTheory.Beal.Angle.η (@OAI.NumberTheory.Beal.Packet.angle K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.any (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.negSucc (nat_lit 999999999999999)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.negSucc (nat_lit 999999999999999))) OAI.NumberTheory.Beal.Rate.Ladder.U.any) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.below_q852 g (OAI.NumberTheory.Beal.Angle.η (@OAI.NumberTheory.Beal.Packet.angle K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S))) (OAI.NumberTheory.Beal.Rate.r g (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1000000000) (@instOfNat (nat_lit 1000000000))))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.negSucc (nat_lit 999999999999999))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.negSucc (nat_lit 999999999999999)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.home_q852 g (Int.negSucc (nat_lit 999999999)) (@Eq.refl Bool Bool.true)) (OAI.NumberTheory.Beal.Rate.Ladder.Helper.eqToLe_q852 (OAI.NumberTheory.Beal.Angle.η
    (@OAI.NumberTheory.Beal.Packet.angle K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S))) (OAI.NumberTheory.Beal.Rate.r g (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1000000000) (@instOfNat (nat_lit 1000000000))))) (@OAI.NumberTheory.Beal.Calibration.State.Regular.eta K ec_h0 ec_h1 s q A S g ε hr))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.above_q852 g (OAI.NumberTheory.Beal.Rate.r g (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1000000000) (@instOfNat (nat_lit 1000000000))))) (OAI.NumberTheory.Beal.Angle.η (@OAI.NumberTheory.Beal.Packet.angle K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.negSucc (nat_lit 999999999999999))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.negSucc (nat_lit 999999999999999)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.home_q852 g (Int.negSucc (nat_lit 999999999)) (@Eq.refl Bool Bool.true)) (OAI.NumberTheory.Beal.Rate.Ladder.Helper.eqToGe_q852 (OAI.NumberTheory.Beal.Angle.η (@OAI.NumberTheory.Beal.Packet.angle K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)))
    (OAI.NumberTheory.Beal.Rate.r g (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1000000000) (@instOfNat (nat_lit 1000000000))))) (@OAI.NumberTheory.Beal.Calibration.State.Regular.eta K ec_h0 ec_h1 s q A S g ε hr))))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.add_q852 g (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@Fintype.card (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (@instFintypeSum (OAI.NumberTheory.Beal.Calibration.Coord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (OAI.NumberTheory.Beal.Calibration.Coord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (@instFintypeSum (OAI.NumberTheory.Beal.Calibration.XCoord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@instFintypeSum (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@instFintypeSum (OAI.NumberTheory.Beal.Calibration.XCoord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@instFintypeSum (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))
    (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) (@OAI.NumberTheory.Beal.Calibration.State.h K ec_h0 ec_h1 s q A S ec_h2)) (@Nat.cast Real Real.instNatCast (@Module.finrank Rat K Rat.semiring (@Semiring.toAddCommMonoid K (@CommSemiring.toSemiring K (@Semifield.toCommSemiring K (@Field.toSemifield K ec_h0)))) (@Algebra.toModule Rat K Rat.commSemiring (@CommSemiring.toSemiring K (@Semifield.toCommSemiring K (@Field.toSemifield K ec_h0))) (@DivisionRing.toRatAlgebra K (@Field.toDivisionRing K ec_h0) (@NumberField.to_charZero K ec_h0 ec_h1))))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.zero (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 12001000000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.zero (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1000000)))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.mul_q852 g (@Nat.cast Real Real.instNatCast (@Fintype.card (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (@instFintypeSum (OAI.NumberTheory.Beal.Calibration.Coord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (OAI.NumberTheory.Beal.Calibration.Coord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))
    (@instFintypeSum (OAI.NumberTheory.Beal.Calibration.XCoord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@instFintypeSum (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@instFintypeSum (OAI.NumberTheory.Beal.Calibration.XCoord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@instFintypeSum (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) (@OAI.NumberTheory.Beal.Calibration.State.h K ec_h0 ec_h1 s q A S ec_h2) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.zero (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1000000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.zero (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 12000000000)))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.inter_q852 g
    (OAI.NumberTheory.Beal.Rate.Ladder.Fits.cast (@Fintype.card (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (@instFintypeSum (OAI.NumberTheory.Beal.Calibration.Coord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (OAI.NumberTheory.Beal.Calibration.Coord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (@instFintypeSum (OAI.NumberTheory.Beal.Calibration.XCoord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@instFintypeSum (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@instFintypeSum (OAI.NumberTheory.Beal.Calibration.XCoord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@instFintypeSum (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.zero OAI.NumberTheory.Beal.Rate.Ladder.U.any)
    (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.any (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1000000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.natNN_q852 g (@Fintype.card (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (@instFintypeSum (OAI.NumberTheory.Beal.Calibration.Coord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (OAI.NumberTheory.Beal.Calibration.Coord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (@instFintypeSum (OAI.NumberTheory.Beal.Calibration.XCoord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@instFintypeSum (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@instFintypeSum (OAI.NumberTheory.Beal.Calibration.XCoord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@instFintypeSum (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin.fintype (@OfNat.ofNat Nat
    (nat_lit 2) (instOfNatNat (nat_lit 2))))) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.below_q852 g (OAI.NumberTheory.Beal.Rate.Ladder.Fits.cast (@Fintype.card (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (@instFintypeSum (OAI.NumberTheory.Beal.Calibration.Coord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (OAI.NumberTheory.Beal.Calibration.Coord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (@instFintypeSum (OAI.NumberTheory.Beal.Calibration.XCoord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@instFintypeSum (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@instFintypeSum (OAI.NumberTheory.Beal.Calibration.XCoord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@instFintypeSum (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin.fintype
    (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.cast (OAI.NumberTheory.Beal.Rate.n g (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 1000000))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1000000)))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.viaN_q852 g g (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 1000000))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1000000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.home_q852 g (Int.ofNat (nat_lit 1)) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Beal.Rate.Ladder.Helper.nToLe_q852 (@Fintype.card (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (@instFintypeSum (OAI.NumberTheory.Beal.Calibration.Coord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (OAI.NumberTheory.Beal.Calibration.Coord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (@instFintypeSum (OAI.NumberTheory.Beal.Calibration.XCoord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@instFintypeSum (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))
    (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@instFintypeSum (OAI.NumberTheory.Beal.Calibration.XCoord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@instFintypeSum (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (OAI.NumberTheory.Beal.Rate.n g (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) hcard))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.inter_q852 g (@OAI.NumberTheory.Beal.Calibration.State.h K ec_h0 ec_h1 s q A S ec_h2) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.zero OAI.NumberTheory.Beal.Rate.Ladder.U.any) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.any (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 12000000000)))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.above_q852 g (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@OAI.NumberTheory.Beal.Calibration.State.h K ec_h0 ec_h1 s q A S ec_h2)
    (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.zero OAI.NumberTheory.Beal.Rate.Ladder.U.zero) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.zero_q852 g) (@OAI.NumberTheory.Beal.Calibration.State.h_nonneg K ec_h0 ec_h1 s q A ec_h2 S)) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.below_q852 g (@OAI.NumberTheory.Beal.Calibration.State.h K ec_h0 ec_h1 s q A S ec_h2) (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 12000) (@instOfNat (nat_lit 12000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 12000000000))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 12000000000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.home_q852 g (Int.ofNat (nat_lit 12000)) (@Eq.refl Bool Bool.true)) (@OAI.NumberTheory.Beal.Calibration.State.Regular.h_le K ec_h0 ec_h1 s q A ec_h2 S g ε hr ec_h3)))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.inter_q852 g (OAI.NumberTheory.Beal.Rate.Ladder.Fits.cast (@Module.finrank Rat K Rat.semiring (@Semiring.toAddCommMonoid K (@CommSemiring.toSemiring K (@Semifield.toCommSemiring K (@Field.toSemifield K ec_h0)))) (@Algebra.toModule Rat K Rat.commSemiring (@CommSemiring.toSemiring K (@Semifield.toCommSemiring K (@Field.toSemifield K ec_h0))) (@DivisionRing.toRatAlgebra K (@Field.toDivisionRing K ec_h0) (@NumberField.to_charZero K ec_h0 ec_h1))))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.zero OAI.NumberTheory.Beal.Rate.Ladder.U.any) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.any
    (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1000000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.natNN_q852 g (@Module.finrank Rat K Rat.semiring (@Semiring.toAddCommMonoid K (@CommSemiring.toSemiring K (@Semifield.toCommSemiring K (@Field.toSemifield K ec_h0)))) (@Algebra.toModule Rat K Rat.commSemiring (@CommSemiring.toSemiring K (@Semifield.toCommSemiring K (@Field.toSemifield K ec_h0))) (@DivisionRing.toRatAlgebra K (@Field.toDivisionRing K ec_h0) (@NumberField.to_charZero K ec_h0 ec_h1))))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.below_q852 g (OAI.NumberTheory.Beal.Rate.Ladder.Fits.cast (@Module.finrank Rat K Rat.semiring (@Semiring.toAddCommMonoid K (@CommSemiring.toSemiring K (@Semifield.toCommSemiring K (@Field.toSemifield K ec_h0)))) (@Algebra.toModule Rat K Rat.commSemiring (@CommSemiring.toSemiring K (@Semifield.toCommSemiring K (@Field.toSemifield K ec_h0))) (@DivisionRing.toRatAlgebra K (@Field.toDivisionRing K ec_h0) (@NumberField.to_charZero K ec_h0 ec_h1))))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.cast (OAI.NumberTheory.Beal.Rate.n g (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 1000000))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1000000)))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.viaN_q852 g g (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg
    (Int.ofNat (nat_lit 1000000))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1000000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.home_q852 g (Int.ofNat (nat_lit 1)) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Beal.Rate.Ladder.Helper.nToLe_q852 (@Module.finrank Rat K Rat.semiring (@Semiring.toAddCommMonoid K (@CommSemiring.toSemiring K (@Semifield.toCommSemiring K (@Field.toSemifield K ec_h0)))) (@Algebra.toModule Rat K Rat.commSemiring (@CommSemiring.toSemiring K (@Semifield.toCommSemiring K (@Field.toSemifield K ec_h0))) (@DivisionRing.toRatAlgebra K (@Field.toDivisionRing K ec_h0) (@NumberField.to_charZero K ec_h0 ec_h1)))) (OAI.NumberTheory.Beal.Rate.n g (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) hrank))))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.div_q852 g (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 40000) (@instOfNat (nat_lit 40000)))) (@OAI.NumberTheory.Beal.Calibration.State.top K ec_h0 ec_h1 s q A S) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 40000000000))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 40000000000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 200000000000))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 200000000000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.home_q852 g (Int.ofNat (nat_lit 40000)) (@Eq.refl Bool Bool.true)) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.inter_q852 g
    (@OAI.NumberTheory.Beal.Calibration.State.top K ec_h0 ec_h1 s q A S) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.any (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 200000000000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 200000000000))) OAI.NumberTheory.Beal.Rate.Ladder.U.any) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.below_q852 g (@OAI.NumberTheory.Beal.Calibration.State.top K ec_h0 ec_h1 s q A S) (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 200000) (@instOfNat (nat_lit 200000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 200000000000))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 200000000000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.home_q852 g (Int.ofNat (nat_lit 200000)) (@Eq.refl Bool Bool.true)) (OAI.NumberTheory.Beal.Rate.Ladder.Helper.eqToLe_q852 (@OAI.NumberTheory.Beal.Calibration.State.top K ec_h0 ec_h1 s q A S) (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 200000) (@instOfNat (nat_lit 200000)))) (@OAI.NumberTheory.Beal.Calibration.State.Regular.top K ec_h0 ec_h1 s q A S g ε hr))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.above_q852 g (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 200000) (@instOfNat (nat_lit 200000)))) (@OAI.NumberTheory.Beal.Calibration.State.top K ec_h0 ec_h1 s q A S) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg
    (Int.ofNat (nat_lit 200000000000))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 200000000000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.home_q852 g (Int.ofNat (nat_lit 200000)) (@Eq.refl Bool Bool.true)) (OAI.NumberTheory.Beal.Rate.Ladder.Helper.eqToGe_q852 (@OAI.NumberTheory.Beal.Calibration.State.top K ec_h0 ec_h1 s q A S) (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 200000) (@instOfNat (nat_lit 200000)))) (@OAI.NumberTheory.Beal.Calibration.State.Regular.top K ec_h0 ec_h1 s q A S g ε hr)))))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.home_q852 g (Int.negSucc (nat_lit 149999)) (@Eq.refl Bool Bool.true)) (@Eq.refl Bool Bool.true)))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
private theorem eventually_disjoint :
    ∀ᶠ g : Rate in atTop, Disjoint z.small (overPrimes K (rangeOf g)) := by
  simp only [Finset.disjoint_left, mem_overPrimes]
  refine z.small.eventually_all.mpr fun v _ => ?_
  filter_upwards [Rate.big_r (log v.resPrime.val)] with g h hv
  have hlo := (Echo.mem_primes.mp hv).1
  exact not_lt.mpr (hlo.trans h) (by 
                                       exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.lt g (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 48000) (@instOfNat (nat_lit 48000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 1000000))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1000000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 48000000000))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1000000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.home_q852 g (Int.ofNat (nat_lit 1)) (@Eq.refl Bool Bool.true)) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.inter_q852 g (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 48000) (@instOfNat (nat_lit 48000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 48000000000))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 48000000000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.any (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1000000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.home_q852 g (Int.ofNat (nat_lit 48000)) (@Eq.refl Bool Bool.true)) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.below_q852 g (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 48000) (@instOfNat (nat_lit 48000)))) (Real.log (@Nat.cast Real Real.instNatCast (@Subtype.val Nat (fun (p : Nat) ↦ Nat.Prime p) (@OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime K ec_h0 ec_h1 v)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.any (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1000000)))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.below_q852 g (Real.log (@Nat.cast Real Real.instNatCast (@Subtype.val Nat (fun (p : Nat) ↦ Nat.Prime p) (@OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime K ec_h0 ec_h1 v)))) (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 1000000))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1000000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.home_q852 g (Int.ofNat (nat_lit 1)) (@Eq.refl Bool Bool.true)) h) hlo)) (@Eq.refl Bool Bool.true))))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
private theorem eventually_clear (hp : PrimeEstimate.Result) :
    ∀ᶠ g : Rate in atTop, Echo.Clear (g.r 48000) (g.r (-1000000)) := by
  obtain ⟨c,hc,h⟩ := Echo.eventually_clear hp
  filter_upwards [(Rate.tendsto_atTop (k := 48000) (by decide)).eventually h,
    Rate.small hc] with g hg hc'
  exact hg _ (by 
                   exact (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.le_q852 g (Real.exp (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Neg.neg Real Real.instNeg c) (Real.sqrt (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 48000) (@instOfNat (nat_lit 48000))))))) (OAI.NumberTheory.Beal.Rate.r g (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1000000) (@instOfNat (nat_lit 1000000))))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.zero (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.negSucc (nat_lit 100000000023998999999)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.negSucc (nat_lit 999999999999))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.negSucc (nat_lit 999999999999)))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.exp g (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Neg.neg Real Real.instNeg c) (Real.sqrt (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 48000) (@instOfNat (nat_lit 48000)))))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.any (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 23999000000)))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.mul_q852 g (@Neg.neg Real Real.instNeg c) (Real.sqrt (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 48000) (@instOfNat (nat_lit 48000))))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.any (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.negSucc (nat_lit 999999)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 24000000000))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 24000000000)))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.neg g c (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.negSucc (nat_lit 999999))) OAI.NumberTheory.Beal.Rate.Ladder.U.any) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.above_q852 g (OAI.NumberTheory.Beal.Rate.r g (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))) c (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.negSucc (nat_lit 999999))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.negSucc (nat_lit 999999)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.home_q852 g (Int.negSucc (nat_lit 0)) (@Eq.refl Bool Bool.true)) hc')) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.sqrt g (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 48000) (@instOfNat (nat_lit 48000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 48000000000))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 48000000000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.home_q852 g (Int.ofNat (nat_lit 48000)) (@Eq.refl Bool Bool.true))))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.home_q852 g (Int.negSucc (nat_lit 999999)) (@Eq.refl Bool Bool.true)) (@Eq.refl Bool Bool.true)))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
private theorem eventually_solvent (hp : PrimeEstimate.Result) (s : Input K) :
    ∀ᶠ g : Rate in atTop, ∀ {q : ℕ} {A : Type} [Fintype A] [Nonempty A]
      (S : State s q A) {ε : ℝ}, g.r (-1) ≤ ε → S.Regular g ε →
        backlog S - ε ≤ ∑ p ∈ rangeOf g, (S.rebate p - margin S g * Echo.depth s.band p) := by
  filter_upwards [eventually_clear hp, eventually_margin s, Rate.both s.band.pos,
    Rate.both s.band.hi_pos, Rate.big_r s.band.len, Rate.both s.band.width_pos] with
    g hc hm hlo hhi hlen hw q A _ _ S ε hε hr
  have hm' := hm S hr
  have hd := hc.sum_depth s.band (w := g.r 71000) (by 
                                                        exact (by rename_i ec_h0 ec_h1 ec_h2 ec_h3; exact (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.le_q852 g (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 48000) (@instOfNat (nat_lit 48000)))) (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 71000) (@instOfNat (nat_lit 71000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 48000000000))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 48000000000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 71000000000))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 71000000000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.home_q852 g (Int.ofNat (nat_lit 48000)) (@Eq.refl Bool Bool.true)) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.home_q852 g (Int.ofNat (nat_lit 71000)) (@Eq.refl Bool Bool.true)) (@Eq.refl Bool Bool.true))))
  have herr :
      4 * s.band.width * g.r (-1000000) * S.h +
        margin S g * (∑ p ∈ Echo.primes (g.r 48000) (g.r 71000), Echo.depth s.band p) ≤ ε := by
    exact (by rename_i ec_h0 ec_h1 ec_h2 ec_h3; exact (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.le_q852 g (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (OAI.NumberTheory.Beal.Band.width (@OAI.NumberTheory.Beal.Spectral.Input.band K ec_h0 ec_h1 s))) (OAI.NumberTheory.Beal.Rate.r g (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1000000) (@instOfNat (nat_lit 1000000)))))) (@OAI.NumberTheory.Beal.Calibration.State.h K ec_h0 ec_h1 s q A S ec_h2)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OAI.NumberTheory.Beal.SpectralBound.margin K ec_h0 ec_h1 s q A ec_h2 S g) (@Finset.sum Nat.Primes Real Real.instAddCommMonoid (OAI.NumberTheory.Beal.Echo.primes (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 48000) (@instOfNat (nat_lit 48000)))) (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 71000) (@instOfNat (nat_lit 71000))))) fun (p : Nat.Primes) ↦ OAI.NumberTheory.Beal.Echo.depth (@OAI.NumberTheory.Beal.Spectral.Input.band K ec_h0 ec_h1 s) p))) ε (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.any (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.negSucc (nat_lit 78998999996)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.negSucc (nat_lit 999999))) OAI.NumberTheory.Beal.Rate.Ladder.U.any) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.add_q852 g (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (OAI.NumberTheory.Beal.Band.width (@OAI.NumberTheory.Beal.Spectral.Input.band K ec_h0 ec_h1 s))) (OAI.NumberTheory.Beal.Rate.r g (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1000000) (@instOfNat (nat_lit 1000000)))))) (@OAI.NumberTheory.Beal.Calibration.State.h K ec_h0 ec_h1 s q A S ec_h2)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OAI.NumberTheory.Beal.SpectralBound.margin K ec_h0 ec_h1 s q A ec_h2 S g) (@Finset.sum Nat.Primes Real Real.instAddCommMonoid (OAI.NumberTheory.Beal.Echo.primes (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 48000) (@instOfNat (nat_lit 48000)))) (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 71000) (@instOfNat (nat_lit 71000))))) fun (p : Nat.Primes) ↦ OAI.NumberTheory.Beal.Echo.depth (@OAI.NumberTheory.Beal.Spectral.Input.band K ec_h0 ec_h1 s) p)) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.any (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.negSucc (nat_lit 987998999998)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.any (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.negSucc (nat_lit 78998999997)))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.mul_q852 g (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (OAI.NumberTheory.Beal.Band.width (@OAI.NumberTheory.Beal.Spectral.Input.band K ec_h0 ec_h1 s))) (OAI.NumberTheory.Beal.Rate.r g (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1000000) (@instOfNat (nat_lit 1000000)))))) (@OAI.NumberTheory.Beal.Calibration.State.h K ec_h0 ec_h1 s q A S ec_h2) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.negSucc (nat_lit 1000000999999))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.negSucc (nat_lit 999998999998)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.any (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 12000000000)))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.mul_q852 g (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (OAI.NumberTheory.Beal.Band.width (@OAI.NumberTheory.Beal.Spectral.Input.band K ec_h0 ec_h1 s))) (OAI.NumberTheory.Beal.Rate.r g (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1000000) (@instOfNat (nat_lit 1000000))))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.negSucc (nat_lit 999999))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1000001)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.negSucc (nat_lit 999999999999))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.negSucc (nat_lit 999999999999)))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.mul_q852 g (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (OAI.NumberTheory.Beal.Band.width (@OAI.NumberTheory.Beal.Spectral.Input.band K ec_h0 ec_h1 s)) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 0))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.negSucc (nat_lit 999999))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1000000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.lit_q852 g (nat_lit 4)) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.inter_q852 g (OAI.NumberTheory.Beal.Band.width (@OAI.NumberTheory.Beal.Spectral.Input.band K ec_h0 ec_h1 s)) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.negSucc (nat_lit 999999))) OAI.NumberTheory.Beal.Rate.Ladder.U.any) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.any (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1000000)))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.above_q852 g (OAI.NumberTheory.Beal.Rate.r g (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))) (OAI.NumberTheory.Beal.Band.width (@OAI.NumberTheory.Beal.Spectral.Input.band K ec_h0 ec_h1 s)) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.negSucc (nat_lit 999999))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.negSucc (nat_lit 999999)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.home_q852 g (Int.negSucc (nat_lit 0)) (@Eq.refl Bool Bool.true)) hw.1) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.below_q852 g (OAI.NumberTheory.Beal.Band.width (@OAI.NumberTheory.Beal.Spectral.Input.band K ec_h0 ec_h1 s)) (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 1000000))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1000000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.home_q852 g (Int.ofNat (nat_lit 1)) (@Eq.refl Bool Bool.true)) hw.2))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.home_q852 g (Int.negSucc (nat_lit 999999)) (@Eq.refl Bool Bool.true))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.below_q852 g (@OAI.NumberTheory.Beal.Calibration.State.h K ec_h0 ec_h1 s q A S ec_h2) (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 12000) (@instOfNat (nat_lit 12000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 12000000000))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 12000000000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.home_q852 g (Int.ofNat (nat_lit 12000)) (@Eq.refl Bool Bool.true)) (@OAI.NumberTheory.Beal.Calibration.State.Regular.h_le K ec_h0 ec_h1 s q A ec_h2 S g ε hr ec_h3))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.mul_q852 g (@OAI.NumberTheory.Beal.SpectralBound.margin K ec_h0 ec_h1 s q A ec_h2 S g) (@Finset.sum Nat.Primes Real Real.instAddCommMonoid (OAI.NumberTheory.Beal.Echo.primes (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 48000) (@instOfNat (nat_lit 48000)))) (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 71000) (@instOfNat (nat_lit 71000))))) fun (p : Nat.Primes) ↦ OAI.NumberTheory.Beal.Echo.depth (@OAI.NumberTheory.Beal.Spectral.Input.band K ec_h0 ec_h1 s) p) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.zero (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.negSucc (nat_lit 149999999999)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.any (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 71001000002)))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.inter_q852 g (@OAI.NumberTheory.Beal.SpectralBound.margin K ec_h0 ec_h1 s q A ec_h2 S g) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.zero OAI.NumberTheory.Beal.Rate.Ladder.U.any) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.any (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.negSucc (nat_lit 149999999999)))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.above_q852 g (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@OAI.NumberTheory.Beal.SpectralBound.margin K ec_h0 ec_h1 s q A ec_h2 S g) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.zero OAI.NumberTheory.Beal.Rate.Ladder.U.zero) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.zero_q852 g) hm'.1) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.below_q852 g (@OAI.NumberTheory.Beal.SpectralBound.margin K ec_h0 ec_h1 s q A ec_h2 S g) (OAI.NumberTheory.Beal.Rate.r g (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 150000) (@instOfNat (nat_lit 150000))))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.negSucc (nat_lit 149999999999))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.negSucc (nat_lit 149999999999)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.home_q852 g (Int.negSucc (nat_lit 149999)) (@Eq.refl Bool Bool.true)) hm'.2)) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.below_q852 g (@Finset.sum Nat.Primes Real Real.instAddCommMonoid (OAI.NumberTheory.Beal.Echo.primes (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 48000) (@instOfNat (nat_lit 48000)))) (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 71000) (@instOfNat (nat_lit 71000))))) fun (p : Nat.Primes) ↦ OAI.NumberTheory.Beal.Echo.depth (@OAI.NumberTheory.Beal.Spectral.Input.band K ec_h0 ec_h1 s) p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (OAI.NumberTheory.Beal.Band.lo (@OAI.NumberTheory.Beal.Spectral.Input.band K ec_h0 ec_h1 s))) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 71000) (@instOfNat (nat_lit 71000)))) (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 48000) (@instOfNat (nat_lit 48000))))) (OAI.NumberTheory.Beal.Rate.r g (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1000000) (@instOfNat (nat_lit 1000000))))))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 70998999999))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 71001000002)))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.mul_q852 g (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (OAI.NumberTheory.Beal.Band.lo (@OAI.NumberTheory.Beal.Spectral.Input.band K ec_h0 ec_h1 s))) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 71000) (@instOfNat (nat_lit 71000)))) (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 48000) (@instOfNat (nat_lit 48000))))) (OAI.NumberTheory.Beal.Rate.r g (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1000000) (@instOfNat (nat_lit 1000000)))))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.negSucc (nat_lit 999999))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1000001)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 70999999999))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 71000000001)))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.div_q852 g (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (OAI.NumberTheory.Beal.Band.lo (@OAI.NumberTheory.Beal.Spectral.Input.band K ec_h0 ec_h1 s)) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 0))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.negSucc (nat_lit 999999))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1000000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.lit_q852 g (nat_lit 2)) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.inter_q852 g (OAI.NumberTheory.Beal.Band.lo (@OAI.NumberTheory.Beal.Spectral.Input.band K ec_h0 ec_h1 s)) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.negSucc (nat_lit 999999))) OAI.NumberTheory.Beal.Rate.Ladder.U.any) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.any (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1000000)))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.above_q852 g (OAI.NumberTheory.Beal.Rate.r g (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))) (OAI.NumberTheory.Beal.Band.lo (@OAI.NumberTheory.Beal.Spectral.Input.band K ec_h0 ec_h1 s)) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.negSucc (nat_lit 999999))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.negSucc (nat_lit 999999)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.home_q852 g (Int.negSucc (nat_lit 0)) (@Eq.refl Bool Bool.true)) hlo.1) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.below_q852 g (OAI.NumberTheory.Beal.Band.lo (@OAI.NumberTheory.Beal.Spectral.Input.band K ec_h0 ec_h1 s)) (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 1000000))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1000000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.home_q852 g (Int.ofNat (nat_lit 1)) (@Eq.refl Bool Bool.true)) hlo.2))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.add_q852 g (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 71000) (@instOfNat (nat_lit 71000)))) (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 48000) (@instOfNat (nat_lit 48000))))) (OAI.NumberTheory.Beal.Rate.r g (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1000000) (@instOfNat (nat_lit 1000000))))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 70999999999))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 71000000000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.negSucc (nat_lit 999999999999))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.negSucc (nat_lit 999999999999)))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.sub g (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 71000) (@instOfNat (nat_lit 71000)))) (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 48000) (@instOfNat (nat_lit 48000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 71000000000))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 71000000000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 48000000000))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 48000000000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.home_q852 g (Int.ofNat (nat_lit 71000)) (@Eq.refl Bool Bool.true)) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.home_q852 g (Int.ofNat (nat_lit 48000)) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.home_q852 g (Int.negSucc (nat_lit 999999)) (@Eq.refl Bool Bool.true)))) hd))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.above_q852 g (OAI.NumberTheory.Beal.Rate.r g (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))) ε (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.negSucc (nat_lit 999999))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.negSucc (nat_lit 999999)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.home_q852 g (Int.negSucc (nat_lit 0)) (@Eq.refl Bool Bool.true)) hε) (@Eq.refl Bool Bool.true)))
  have hr' := hr.sum_rebate hc (w := g.r 71000) (by 
                                                      exact (by rename_i ec_h0 ec_h1 ec_h2 ec_h3; exact (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.le_q852 g (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 48000) (@instOfNat (nat_lit 48000)))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 49000) (@instOfNat (nat_lit 49000)))) (Real.log (OAI.NumberTheory.Beal.Band.hi (@OAI.NumberTheory.Beal.Spectral.Input.band K ec_h0 ec_h1 s)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 48000000000))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 48000000000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 48999999999))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 49000000001)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.home_q852 g (Int.ofNat (nat_lit 48000)) (@Eq.refl Bool Bool.true)) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.sub g (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 49000) (@instOfNat (nat_lit 49000)))) (Real.log (OAI.NumberTheory.Beal.Band.hi (@OAI.NumberTheory.Beal.Spectral.Input.band K ec_h0 ec_h1 s))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 49000000000))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 49000000000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.home_q852 g (Int.ofNat (nat_lit 49000)) (@Eq.refl Bool Bool.true)) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.log g (OAI.NumberTheory.Beal.Band.hi (@OAI.NumberTheory.Beal.Spectral.Input.band K ec_h0 ec_h1 s)) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.negSucc (nat_lit 999999))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1000000)))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.inter_q852 g (OAI.NumberTheory.Beal.Band.hi (@OAI.NumberTheory.Beal.Spectral.Input.band K ec_h0 ec_h1 s)) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.negSucc (nat_lit 999999))) OAI.NumberTheory.Beal.Rate.Ladder.U.any) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.any (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1000000)))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.above_q852 g (OAI.NumberTheory.Beal.Rate.r g (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))) (OAI.NumberTheory.Beal.Band.hi (@OAI.NumberTheory.Beal.Spectral.Input.band K ec_h0 ec_h1 s)) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.negSucc (nat_lit 999999))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.negSucc (nat_lit 999999)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.home_q852 g (Int.negSucc (nat_lit 0)) (@Eq.refl Bool Bool.true)) hhi.1) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.below_q852 g (OAI.NumberTheory.Beal.Band.hi (@OAI.NumberTheory.Beal.Spectral.Input.band K ec_h0 ec_h1 s)) (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 1000000))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1000000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.home_q852 g (Int.ofNat (nat_lit 1)) (@Eq.refl Bool Bool.true)) hhi.2)))) (@Eq.refl Bool Bool.true)))) (by 
                                                                 exact (by rename_i ec_h0 ec_h1 ec_h2 ec_h3; exact (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.le_q852 g (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 70000) (@instOfNat (nat_lit 70000)))) (Real.log (OAI.NumberTheory.Beal.Band.lo (@OAI.NumberTheory.Beal.Spectral.Input.band K ec_h0 ec_h1 s)))) (OAI.NumberTheory.Beal.Band.len (@OAI.NumberTheory.Beal.Spectral.Input.band K ec_h0 ec_h1 s))) (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 71000) (@instOfNat (nat_lit 71000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.any (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 70000000002)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 71000000000))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 71000000000)))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.add_q852 g (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 70000) (@instOfNat (nat_lit 70000)))) (Real.log (OAI.NumberTheory.Beal.Band.lo (@OAI.NumberTheory.Beal.Spectral.Input.band K ec_h0 ec_h1 s)))) (OAI.NumberTheory.Beal.Band.len (@OAI.NumberTheory.Beal.Spectral.Input.band K ec_h0 ec_h1 s)) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 69999999999))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 70000000001)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.any (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1000000)))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.sub g (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 70000) (@instOfNat (nat_lit 70000)))) (Real.log (OAI.NumberTheory.Beal.Band.lo (@OAI.NumberTheory.Beal.Spectral.Input.band K ec_h0 ec_h1 s))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 70000000000))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 70000000000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.home_q852 g (Int.ofNat (nat_lit 70000)) (@Eq.refl Bool Bool.true)) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.log g (OAI.NumberTheory.Beal.Band.lo (@OAI.NumberTheory.Beal.Spectral.Input.band K ec_h0 ec_h1 s)) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.negSucc (nat_lit 999999))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1000000)))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.inter_q852 g (OAI.NumberTheory.Beal.Band.lo (@OAI.NumberTheory.Beal.Spectral.Input.band K ec_h0 ec_h1 s)) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.negSucc (nat_lit 999999))) OAI.NumberTheory.Beal.Rate.Ladder.U.any) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.any (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1000000)))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.above_q852 g (OAI.NumberTheory.Beal.Rate.r g (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))) (OAI.NumberTheory.Beal.Band.lo (@OAI.NumberTheory.Beal.Spectral.Input.band K ec_h0 ec_h1 s)) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.negSucc (nat_lit 999999))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.negSucc (nat_lit 999999)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.home_q852 g (Int.negSucc (nat_lit 0)) (@Eq.refl Bool Bool.true)) hlo.1) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.below_q852 g (OAI.NumberTheory.Beal.Band.lo (@OAI.NumberTheory.Beal.Spectral.Input.band K ec_h0 ec_h1 s)) (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 1000000))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1000000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.home_q852 g (Int.ofNat (nat_lit 1)) (@Eq.refl Bool Bool.true)) hlo.2)))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.below_q852 g (OAI.NumberTheory.Beal.Band.len (@OAI.NumberTheory.Beal.Spectral.Input.band K ec_h0 ec_h1 s)) (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 1000000))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1000000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.home_q852 g (Int.ofNat (nat_lit 1)) (@Eq.refl Bool Bool.true)) hlen)) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.home_q852 g (Int.ofNat (nat_lit 71000)) (@Eq.refl Bool Bool.true)) (@Eq.refl Bool Bool.true))))
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, backlog, rangeOf]
  linear_combination hr' + herr

variable [IsGalois ℚ K]

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
private theorem eventually_balanced (hp : PrimeEstimate.Result) :
    ∀ᶠ g : Rate in atTop, ∀ {q : ℕ} {A : Type} [Fintype A] [Nonempty A]
      (S : State s q A) {ε : ℝ}, ε ∈ Set.Icc (g.r (-1)) 1 → S.Regular g ε →
        Balanced z S g ε := by
  have hchange : ∀ᶠ g : Rate in atTop, ∀ v ∈ z.small, |z.change v| ≤ g.r 1 :=
    z.small.eventually_all.mpr fun v _ => Rate.big_r _
  filter_upwards [State.eventually_old_fee s, State.eventually_fee s,
    eventually_margin s, Rate.both z.low_pos, hchange, eventually_disjoint z,
    eventually_solvent hp s] with g hold hfee hm hlow hc hd hs q A _ _ S ε hε hr
  exact {
    oldFee := (hold S hr hε.2).trans (by 
                                           exact (by rename_i ec_h0 ec_h1 ec_h2 ec_h3 ec_h4; exact (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.le_q852 g (OAI.NumberTheory.Beal.Rate.r g (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 10000000) (@instOfNat (nat_lit 10000000))))) ε (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.negSucc (nat_lit 9999999999999))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.negSucc (nat_lit 9999999999999)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.negSucc (nat_lit 999999))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 0)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.home_q852 g (Int.negSucc (nat_lit 9999999)) (@Eq.refl Bool Bool.true)) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.inter_q852 g ε (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.negSucc (nat_lit 999999))) OAI.NumberTheory.Beal.Rate.Ladder.U.any) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.any (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 0)))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.above_q852 g (OAI.NumberTheory.Beal.Rate.r g (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))) ε (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.negSucc (nat_lit 999999))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.negSucc (nat_lit 999999)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.home_q852 g (Int.negSucc (nat_lit 0)) (@Eq.refl Bool Bool.true)) hε.1) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.below_q852 g ε (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 0))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 0)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.one g) hε.2)) (@Eq.refl Bool Bool.true))))
    fee := (hfee S hr hε.2).trans (by gcongr; exact (by rename_i ec_h0 ec_h1 ec_h2 ec_h3 ec_h4; exact (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.le_q852 g (OAI.NumberTheory.Beal.Rate.r g (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 9000000) (@instOfNat (nat_lit 9000000))))) ε (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.negSucc (nat_lit 8999999999999))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.negSucc (nat_lit 8999999999999)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.negSucc (nat_lit 999999))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 0)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.home_q852 g (Int.negSucc (nat_lit 8999999)) (@Eq.refl Bool Bool.true)) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.inter_q852 g ε (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.negSucc (nat_lit 999999))) OAI.NumberTheory.Beal.Rate.Ladder.U.any) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.any (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 0)))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.above_q852 g (OAI.NumberTheory.Beal.Rate.r g (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))) ε (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.negSucc (nat_lit 999999))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.negSucc (nat_lit 999999)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.home_q852 g (Int.negSucc (nat_lit 0)) (@Eq.refl Bool Bool.true)) hε.1) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.below_q852 g ε (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 0))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 0)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.one g) hε.2)) (@Eq.refl Bool Bool.true))))
    low v hv := by exact (by rename_i ec_h0 ec_h1 ec_h2 ec_h3 ec_h4; exact (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.le_q852 g (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OAI.NumberTheory.Beal.SpectralBound.margin K ec_h0 ec_h1 s q A ec_h3 S g) (@OAI.NumberTheory.Beal.SpectralBound.Scene.low K ec_h0 ec_h1 s z)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OAI.NumberTheory.Beal.SpectralBound.Scene.low K ec_h0 ec_h1 s z) (@OAI.NumberTheory.Beal.Calibration.State.top K ec_h0 ec_h1 s q A S)) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@OAI.NumberTheory.Beal.SpectralBound.Scene.change K ec_h0 ec_h1 s z v) ε))) ε (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.negSucc (nat_lit 199997999998))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.negSucc (nat_lit 149998999998)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.negSucc (nat_lit 999999))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 0)))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.sub g (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OAI.NumberTheory.Beal.SpectralBound.margin K ec_h0 ec_h1 s q A ec_h3 S g) (@OAI.NumberTheory.Beal.SpectralBound.Scene.low K ec_h0 ec_h1 s z)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OAI.NumberTheory.Beal.SpectralBound.Scene.low K ec_h0 ec_h1 s z) (@OAI.NumberTheory.Beal.Calibration.State.top K ec_h0 ec_h1 s q A S)) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@OAI.NumberTheory.Beal.SpectralBound.Scene.change K ec_h0 ec_h1 s z v) ε)) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.zero (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.negSucc (nat_lit 149998999999)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.negSucc (nat_lit 199997999999))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.negSucc (nat_lit 199997999998)))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.mul_q852 g (@OAI.NumberTheory.Beal.SpectralBound.margin K ec_h0 ec_h1 s q A ec_h3 S g) (@OAI.NumberTheory.Beal.SpectralBound.Scene.low K ec_h0 ec_h1 s z) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.zero (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.negSucc (nat_lit 149999999999)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.negSucc (nat_lit 999999))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1000000)))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.inter_q852 g (@OAI.NumberTheory.Beal.SpectralBound.margin K ec_h0 ec_h1 s q A ec_h3 S g) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.zero OAI.NumberTheory.Beal.Rate.Ladder.U.any) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.any (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.negSucc (nat_lit 149999999999)))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.above_q852 g (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@OAI.NumberTheory.Beal.SpectralBound.margin K ec_h0 ec_h1 s q A ec_h3 S g) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.zero OAI.NumberTheory.Beal.Rate.Ladder.U.zero) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.zero_q852 g) (@hm q A ec_h3 ec_h4 S ε hr).1) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.below_q852 g (@OAI.NumberTheory.Beal.SpectralBound.margin K ec_h0 ec_h1 s q A ec_h3 S g) (OAI.NumberTheory.Beal.Rate.r g (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 150000) (@instOfNat (nat_lit 150000))))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.negSucc (nat_lit 149999999999))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.negSucc (nat_lit 149999999999)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.home_q852 g (Int.negSucc (nat_lit 149999)) (@Eq.refl Bool Bool.true)) (@hm q A ec_h3 ec_h4 S ε hr).2)) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.inter_q852 g (@OAI.NumberTheory.Beal.SpectralBound.Scene.low K ec_h0 ec_h1 s z) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.negSucc (nat_lit 999999))) OAI.NumberTheory.Beal.Rate.Ladder.U.any) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.any (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1000000)))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.above_q852 g (OAI.NumberTheory.Beal.Rate.r g (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))) (@OAI.NumberTheory.Beal.SpectralBound.Scene.low K ec_h0 ec_h1 s z) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.negSucc (nat_lit 999999))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.negSucc (nat_lit 999999)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.home_q852 g (Int.negSucc (nat_lit 0)) (@Eq.refl Bool Bool.true)) hlow.1) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.below_q852 g (@OAI.NumberTheory.Beal.SpectralBound.Scene.low K ec_h0 ec_h1 s z) (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 1000000))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1000000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.home_q852 g (Int.ofNat (nat_lit 1)) (@Eq.refl Bool Bool.true)) hlow.2))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.mul_q852 g (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OAI.NumberTheory.Beal.SpectralBound.Scene.low K ec_h0 ec_h1 s z) (@OAI.NumberTheory.Beal.Calibration.State.top K ec_h0 ec_h1 s q A S)) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@OAI.NumberTheory.Beal.SpectralBound.Scene.change K ec_h0 ec_h1 s z v) ε) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.negSucc (nat_lit 200000999999))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.negSucc (nat_lit 199998999999)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1000000))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1000001)))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.div_q852 g (@OAI.NumberTheory.Beal.SpectralBound.Scene.low K ec_h0 ec_h1 s z) (@OAI.NumberTheory.Beal.Calibration.State.top K ec_h0 ec_h1 s q A S) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.negSucc (nat_lit 999999))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1000000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 200000000000))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 200000000000)))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.inter_q852 g (@OAI.NumberTheory.Beal.SpectralBound.Scene.low K ec_h0 ec_h1 s z) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.negSucc (nat_lit 999999))) OAI.NumberTheory.Beal.Rate.Ladder.U.any) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.any (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1000000)))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.above_q852 g (OAI.NumberTheory.Beal.Rate.r g (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))) (@OAI.NumberTheory.Beal.SpectralBound.Scene.low K ec_h0 ec_h1 s z) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.negSucc (nat_lit 999999))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.negSucc (nat_lit 999999)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.home_q852 g (Int.negSucc (nat_lit 0)) (@Eq.refl Bool Bool.true)) hlow.1) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.below_q852 g (@OAI.NumberTheory.Beal.SpectralBound.Scene.low K ec_h0 ec_h1 s z) (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 1000000))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1000000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.home_q852 g (Int.ofNat (nat_lit 1)) (@Eq.refl Bool Bool.true)) hlow.2)) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.inter_q852 g (@OAI.NumberTheory.Beal.Calibration.State.top K ec_h0 ec_h1 s q A S) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.any (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 200000000000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 200000000000))) OAI.NumberTheory.Beal.Rate.Ladder.U.any) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.below_q852 g (@OAI.NumberTheory.Beal.Calibration.State.top K ec_h0 ec_h1 s q A S) (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 200000) (@instOfNat (nat_lit 200000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 200000000000))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 200000000000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.home_q852 g (Int.ofNat (nat_lit 200000)) (@Eq.refl Bool Bool.true)) (OAI.NumberTheory.Beal.Rate.Ladder.Helper.eqToLe_q852 (@OAI.NumberTheory.Beal.Calibration.State.top K ec_h0 ec_h1 s q A S) (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 200000) (@instOfNat (nat_lit 200000)))) (@OAI.NumberTheory.Beal.Calibration.State.Regular.top K ec_h0 ec_h1 s q A S g ε hr))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.above_q852 g (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 200000) (@instOfNat (nat_lit 200000)))) (@OAI.NumberTheory.Beal.Calibration.State.top K ec_h0 ec_h1 s q A S) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 200000000000))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 200000000000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.home_q852 g (Int.ofNat (nat_lit 200000)) (@Eq.refl Bool Bool.true)) (OAI.NumberTheory.Beal.Rate.Ladder.Helper.eqToGe_q852 (@OAI.NumberTheory.Beal.Calibration.State.top K ec_h0 ec_h1 s q A S) (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 200000) (@instOfNat (nat_lit 200000)))) (@OAI.NumberTheory.Beal.Calibration.State.Regular.top K ec_h0 ec_h1 s q A S g ε hr))))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.add_q852 g (@OAI.NumberTheory.Beal.SpectralBound.Scene.change K ec_h0 ec_h1 s z v) ε (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1000000))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1000000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.negSucc (nat_lit 999999))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 0)))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.abs_back g (@OAI.NumberTheory.Beal.SpectralBound.Scene.change K ec_h0 ec_h1 s z v) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.zero (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1000000)))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.inter_q852 g (@abs Real Real.lattice Real.instAddGroup (@OAI.NumberTheory.Beal.SpectralBound.Scene.change K ec_h0 ec_h1 s z v)) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.zero OAI.NumberTheory.Beal.Rate.Ladder.U.any) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.any (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1000000)))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.abs g (@OAI.NumberTheory.Beal.SpectralBound.Scene.change K ec_h0 ec_h1 s z v) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.any OAI.NumberTheory.Beal.Rate.Ladder.U.any) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.any g (@OAI.NumberTheory.Beal.SpectralBound.Scene.change K ec_h0 ec_h1 s z v))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.below_q852 g (@abs Real Real.lattice Real.instAddGroup (@OAI.NumberTheory.Beal.SpectralBound.Scene.change K ec_h0 ec_h1 s z v)) (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 1000000))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1000000)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.home_q852 g (Int.ofNat (nat_lit 1)) (@Eq.refl Bool Bool.true)) (hc v hv)))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.inter_q852 g ε (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.negSucc (nat_lit 999999))) OAI.NumberTheory.Beal.Rate.Ladder.U.any) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.any (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 0)))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.above_q852 g (OAI.NumberTheory.Beal.Rate.r g (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))) ε (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.negSucc (nat_lit 999999))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.negSucc (nat_lit 999999)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.home_q852 g (Int.negSucc (nat_lit 0)) (@Eq.refl Bool Bool.true)) hε.1) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.below_q852 g ε (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 0))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 0)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.one g) hε.2))))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.inter_q852 g ε (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.negSucc (nat_lit 999999))) OAI.NumberTheory.Beal.Rate.Ladder.U.any) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.any (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 0)))) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.above_q852 g (OAI.NumberTheory.Beal.Rate.r g (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))) ε (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.negSucc (nat_lit 999999))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.negSucc (nat_lit 999999)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.home_q852 g (Int.negSucc (nat_lit 0)) (@Eq.refl Bool Bool.true)) hε.1) (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.below_q852 g ε (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 0))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 0)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.one g) hε.2)) (@Eq.refl Bool Bool.true)))
    solvency := ⟨rangeOf g, hd, hs S hε.1 hr⟩ }

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem bound_q852_oai (hp : PrimeEstimate.Result) {C : TestPrice K}
    (hwarm : Source s C) (hcold : Calibrated s C) : s.Bound := by
  obtain ⟨z,hz⟩ := hwarm
  rw [bound_iff]
  have hlim : Tendsto (fun r : Rate => targetR s + z.penalty * r.r (-500))
      atTop (nhds (targetR s)) := by
    simpa using tendsto_const_nhds (x := targetR s) |>.add
      ((Rate.tendsto_zero (k := -500) (by decide)).const_mul z.penalty)
  apply ge_of_tendsto hlim
  filter_upwards [hcold z.U z.t z.width_lt z.t_lt z.flag_lt z.flag_add_lt
    z.small z.M z.M_pos] with r hr
  obtain ⟨g, ⟨q,A,_,_,S,m,hm,hM,hgood⟩, hε,hrdy,hbal⟩ :=
    (hr.and ((Rate.small (r.r_pos (-500))).and
      ((eventually_ready z).and (eventually_balanced z hp)))).exists
  have hready := hrdy S hgood.toRegular hm hM
  obtain ⟨W,hrecord⟩ := hz S m _ hready
  have h : Settled z S g (r.r (-500)) m C W :=
    ⟨hready, hrecord, hgood, hbal S ⟨hε, by exact (by rename_i ec_h0 ec_h1 ec_h2 ec_h3 ec_h4; exact (@OAI.NumberTheory.Beal.Rate.Ladder.Fits.le_q852 r (OAI.NumberTheory.Beal.Rate.r r (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 500) (@instOfNat (nat_lit 500))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.negSucc (nat_lit 499999999))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.negSucc (nat_lit 499999999)))) (OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 0))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 0)))) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.home_q852 r (Int.negSucc (nat_lit 499)) (@Eq.refl Bool Bool.true)) (OAI.NumberTheory.Beal.Rate.Ladder.Fits.one r) (@Eq.refl Bool Bool.true)))⟩ hgood.toRegular⟩
  exact h.bound

end OAI.NumberTheory.Beal.SpectralBound
end
end
end

theorem solution : type_of% @OAI.NumberTheory.Beal.SpectralBound.bound_q852_oai := @OAI.NumberTheory.Beal.SpectralBound.bound_q852_oai
