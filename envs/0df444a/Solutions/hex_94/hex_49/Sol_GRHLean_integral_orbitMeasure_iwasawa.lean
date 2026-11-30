-- Prove2me | solution 1 for GRHLean.integral_orbitMeasure_iwasawa
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-28T22:52:05.179129+00:00
-- url     : https://prove2.me/submissions/27220607-66ef-4b8e-9e22-d4cd39b1b660

import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.DirectSum.Internal
import Mathlib.Algebra.GradedMonoid
import Mathlib.Algebra.Lie.Basic
import Mathlib.Algebra.LieRinehartAlgebra.Defs
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.NonAssoc.LieAdmissible.Defs
import Mathlib.Algebra.NonAssoc.PreLie.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Group.Cone
import Mathlib.Algebra.Order.Quantale
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Algebra.Ring.CentroidHom
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Reproducing
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Normed.Module.Ray
import Mathlib.Analysis.Normed.Operator.Perturbation.StrictByFinite
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.CategoryTheory.Action.Concrete
import Mathlib.CategoryTheory.Countable
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Basic
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Grp
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Data.FinEnum
import Mathlib.Data.FunLike.Fintype
import Mathlib.Dynamics.Ergodic.Action.Regular
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.GroupTheory.SpecificGroups.KleinFour
import Mathlib.LinearAlgebra.BilinearForm.DualLattice
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.RootSystem.Defs
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
import Mathlib.MeasureTheory.Group.Defs
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Group.ModularCharacter
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.Order.CompletePartialOrder
import Mathlib.Probability.HasLaw
import Mathlib.Probability.IdentDistrib
import Mathlib.RepresentationTheory.Basic
import Mathlib.RepresentationTheory.Rep.Basic
import Mathlib.RingTheory.AdjoinRoot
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
import Mathlib.RingTheory.IdealFilter.Basic
import Mathlib.RingTheory.LittleWedderburn
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.Valuation.Discrete.Basic
import Mathlib.RingTheory.Valuation.Extension
import Mathlib.Tactic.Cases
import Mathlib.Tactic.Have
import Mathlib.Tactic.Monotonicity.Basic
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.Algebra.Nonarchimedean.Basic
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.Topology.Algebra.ProperAction.Torsor
import Mathlib.Topology.Algebra.ValuativeRel.ValuativeTopology
import Mathlib.Topology.Algebra.Valued.ValuationTopology
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.Separation.Connected
import Definitions.hex_6d.hex_08.Def_GRHLeanT026

section
-- module Solutions.GRHLean.Lib.Adelic.QuotientMeasure.IwasawaIntegration
attribute [-instance] _root_.GRHLean.Parameters.instSMulΦFinPlaceE _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.U.borelSpace _root_.GRHLean.fintypeLinearHom _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instBorelSpaceLocField _root_.GRHLean.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHLean.instBorelSpaceUnits_solutions _root_.GRHLean.instBorelSpace𝔸f _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instCountableFinPlace _root_.GRHLean.instCountableMatrixOfFinite_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instDiscreteTopologyDiscreteUnits _root_.GRHLean.instDistribMulActionGForall𝔸 _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instLocallyCompactSpaceMatrixOfFinite_solutions _root_.GRHLean.instLocallyCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHLean.instLocallyCompactSpaceSubtypeGeneralLinearGroupMemSubgroupUOfT2Space _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instMeasurableSpaceLocField _root_.GRHLean.instMeasurableSpaceMatrix_solutions _root_.GRHLean.instMeasurableSpace𝔸f _root_.GRHLean.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNormedSpaceComplexSubmoduleElem _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMatrixOfCountable_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instPolishSpaceUnits_solutions _root_.GRHLean.instPolishSpace𝔸f _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instStarRingRingOfIntegers_solutions _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instTopologicalSpaceDiscreteUnits _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isAddHaarMeasure_pi _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProper_pi _root_.GRHLean.wittAction
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.IsClassFunction _root_.GRHLean.Kf.map_apply _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.adicFiltration _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.circleChar_inv_apply _root_.GRHLean.coe_fourierChar_eq_exp _root_.GRHLean.coeff_one_subst _root_.GRHLean.conjugate_ne_self _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.entryMask _root_.GRHLean.intDiagonal _root_.GRHLean.intGL.map_apply _root_.GRHLean.inverse_star_unit _root_.GRHLean.lowerMask _root_.GRHLean.map_star_complex _root_.GRHLean.mem_OC _root_.GRHLean.mem_span_singleton_iff_exists_mul _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.norm_fromBlocks _root_.GRHLean.pderiv_subst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.relEval _root_.GRHLean.rescale_smul _root_.GRHLean.smul_algebraMap_eq_algebraMap_smul _root_.GRHLean.smul_natCast' _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.trivialHecke _root_.GRHLean.twoPowDiagConj
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Invariant integration on a quotient (Weil's formula), unfolding, unimodularity (known
result; see Lib.Adelic.QuotientMeasure.Unimodular).

This file: Iwasawa integration formula; quotient integral of N-invariant functions in coordinates n
m k. -/

open _root_.GRHLean.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.ENNReal _root_.NeZero _root_.ProbabilityTheory _root_.Function
variable {G M} [Group G] [Group M] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G] (w)
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] [TopologicalSpace M] [PolishSpace M]
  [IsTopologicalGroup M] [LocallyCompactSpace M] [MeasurableSpace M] [BorelSpace M] (μ : Measure G)
  [IsHaarMeasure μ] [IsMulRightInvariant μ] (ν : Measure M) [IsHaarMeasure ν] {N K Γ : Subgroup G}
  [IsMulRightInvariant ν] [CompactSpace K] (κ : Measure K) [IsHaarMeasure κ] {lam : Measure N}
  [IsHaarMeasure lam] (i : M →* G) (hN : @IsClosed G _ N) (hw : Continuous w) (h₀ : ∀ m, 0 < w m)
  (hi : Continuous i) (H : ∀ g, ∃ᵉ (n : N) (m) (k : K), g = n * i m * k)
  (L : ∀ m f, Measurable f → ∫⁻ n, f (i m * n * (i m)⁻¹) ∂lam = .ofReal (w m) * ∫⁻ n, f n ∂lam)
include hN hw h₀ hi H L

omit hw in
/-- Iwasawa integration formula. Let G = N·i(M)·K with G, M, N unimodular, N closed, K compact,
conjugation by i(m) scaling integrals over N by w(m) > 0. Then ∫∫∫ f(i(m)nk) dn dm dk = d∫f
for some d in [0, ∞] and all measurable f ≥ 0. -/
lemma lintegral_iwasawa [IsMulRightInvariant lam] : ∃ d, ∀ f, Measurable f →
    ∫⁻ k, ∫⁻ m, ∫⁻ n, f (i m * n * k) ∂lam ∂ν ∂κ = d * ∫⁻ g, f g ∂μ := by
  have ⟨_, β, _, b⟩ : SFinite ν ∧ HasCutoff μ G := ⟨inferInstance, inferInstance⟩
  choose n m k t using H
  let J (f : G → _) y := ∫⁻ h, f (i h.2.1 * h.2.2 * y * h.1⁻¹) ∂κ.prod (ν.prod lam)
  have e y f (_ : Measurable f) : .ofReal (w (m y)) * J f y = J f 1 := by
    nth_rw 2 [t y]; unfold J; rw [← lintegral_mul_right_eq_self _ (k y, (m y, n y)⁻¹)]
    simp (disch := fun_prop) [lintegral_prod, ← mul_assoc, ← lintegral_const_mul' _ _ ofReal_ne_top,
      ↓← fun a b c ↦ L (m y) (f <| a * · * b * c)]
  have ⟨g, _, r⟩ : ∃ g, Measurable g ∧ ∀ y f, Measurable f → g y * J f y = β y * J f 1 := by_contra
    fun h ↦ h ⟨β, ‹_›, fun y f u ↦ congrArg _ (by_contra fun n ↦ h ⟨β * (J f 1 / J f ·), by
    fun_prop, fun x φ v ↦ by rw [Pi.mul_apply, ← e x f u, ENNReal.mul_div_cancel_right, mul_assoc,
      e x φ v] <;> exact n ∘ (by simpa [← e x f u, ·, (h₀ _).not_ge, mul_eq_top] using e y f u)⟩)⟩
  use ∫⁻ h, g ((i h.2.1 * h.2.2)⁻¹ * h.1) ∂κ.prod (ν.prod lam), fun f u ↦ ?_
  rw [← lintegral_inv_eq_self]
  trans ∫⁻ y, g y * J f y ∂μ
  simp (disch := fun_prop) [↓r, lintegral_mul_const, J, lintegral_prod, by simpa using b 1]
  simp (disch := fun_prop) [J, ← lintegral_const_mul]
  rw [lintegral_lintegral_swap, ← funext fun h ↦ (lintegral_mul_right_eq_self _
    h.1).trans (lintegral_mul_left_eq_self _ (i h.2.1 * h.2.2)⁻¹), lintegral_lintegral_swap]
  congr with x; any_goals fun_prop
  rw [t x, eq_comm, ← lintegral_mul_left_eq_self _ (k x, (m x)⁻¹, 1)]
  simp (disch := fun_prop) [mul_assoc, lintegral_prod, lintegral_mul_const, fun a b ↦ by
    simpa [mul_assoc] using L a (g <| (i a)⁻¹ * ·⁻¹ * b), ← fun a b ↦
    lintegral_mul_left_eq_self (μ := lam) (fun y ↦ g (a * (y.1⁻¹ * (n x * b)))) (n x)]

/-- In Iwasawa coordinates G = N i(M) K, let Γ be discrete, contain all i(δ_d), lie in ⋃N·i(δ_d)⁻¹,
with Γ∩N cocompact in N. For F invariant under N, Γ: ∫F over the quotient is c∫w(m)F(i(m)k), if
convergent, m over a measure unfolding ν along δ; c ≠ 0. -/
lemma integral_orbitMeasure_iwasawa_oai (j : ∀ a, i a ∈ N → a = 1) {D} [Countable D] {δ : D → M} (hd :
  Injective δ) α [SFinite α] (hα : ∀ f, Measurable f → ∫⁻ m, f m ∂ν = ∫⁻ m, ∑' d, f (δ d * m) ∂α)
  (hΔ : ∀ d, i (δ d) ∈ Γ) (hΓ : ∀ g ∈ Γ, ∃ d, g * i (δ d) ∈ N) [DiscreteTopology Γ]
  (hv : (Γ.subgroupOf N).Cocpt) : ∃ c ≠ (0 : ℝ), ∀ F : G → ℂ, Measurable F → N.FixesLeft F →
  Γ.FixesLeft F → let Θ (p : M × K) := w p.1 * F (i p.1 * p.2)
  Integrable Θ (α.prod κ) → Integrable F (Γ.qms μ) ∧ (Γ.qms μ)[F] = c * integral (α.prod κ) Θ := by
  set S := Γ.subgroupOf N
  obtain ⟨v, m⟩ := isFiniteMeasure_quotMeasure_of_cocompact lam hv,
    hw.fst' (Y := K).measurable.ennreal_ofReal
  have ⟨c, I⟩ := have :=
      isMulRightInvariant_of_finite_covolume v; lintegral_iwasawa w μ ν κ i hN h₀ hi H L
  use update id 0 1 (c⁻¹ * S.qms lam ⊤).toReal, by grind, fun F hF F1 _ _ ↦
    have h := (identDistrib_orbitMeasure_of_unfold (μ := c • μ) (.id (@count Γ _)) ⟨by fun_prop,
      ext_of_lintegral _ fun f _ ↦ ?_⟩ ?_ ?_ (by bound)).trans (.trans (.of_ae_eq ?_ (.of_forall
      (F1 _ ·.2.2 _))) (.comp (u := fun p ↦ F (i p.1 * p.2)) (HasLaw.identDistrib ⟨?_, map_fst_prod⟩
      .id) ?_)); fun a e t ↦ by by_cases c = ∞ <;> simp_all [Integrable, -withDensity_apply,
      HasFiniteIntegral, lt_top_iff_ne_top, mul_eq_top, le_of_lt, mul_assoc, ne, toReal_eq_zero_iff,
      hF.aestronglyMeasurable, integral_withDensity_eq_integral_toReal_smul, left_ne_zero_of_mul (mt
      (I 1 measurable_one).trans (by simp [ne]))] (h.integrable_iff.2 (.smul_measure
    ((integrable_withDensity_iff_integrable_smul' m (by simp)).2 (by simpa [*, le_of_lt])) v.1.ne))
    h.symm.integral_eq (enorm_integral_le_lintegral_enorm (μ := Γ.qms μ) F)
  simp (disch := fun_prop) [lintegral_prod, lintegral_map, ← I]
  rw [lintegral_withDensity_eq_lintegral_mul, lintegral_prod_symm, funext fun _ ↦ hα ..]
  congr! with k m; any_goals fun_prop
  simp (disch := fun_prop) [fun a ↦ by simpa [mul_assoc] using L m (f <| a * · * i m * k),
    Subgroup.smul_def, mul_assoc,
    ← (Equiv.ofBijective (fun p : D × S ↦ (⟨_, hΔ p.1⟩ * ⟨_, p.2.2⟩ : Γ)) ⟨fun (_, _) (_, _) h ↦ by
    simpa [hd (inv_mul_eq_one.1 (j _ (by simpa [QuotientGroup.eq] using congr(($h : G ⧸ N)))))]
      using h, fun g ↦ (hΓ _ g⁻¹.2).elim fun d h ↦ ⟨(d, ⟨⟨_, h⟩, mul_mem g⁻¹.2 (hΔ d)⟩⁻¹),
    by simp⟩⟩).tsum_eq, lintegral_tsum, ← lintegral_orbitMeasure_lintegral (ν := @count S _)]

end GRHLean
end

theorem solution.{u_1, u_2, u_3} : type_of% @GRHLean.integral_orbitMeasure_iwasawa_oai.{u_1, u_2, u_3} := @GRHLean.integral_orbitMeasure_iwasawa_oai.{u_1, u_2, u_3}
