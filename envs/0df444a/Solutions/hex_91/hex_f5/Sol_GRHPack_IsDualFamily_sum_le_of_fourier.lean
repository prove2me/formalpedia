-- Prove2me | solution 1 for GRHPack.IsDualFamily.sum_le_of_fourier
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-10T20:26:38.894939+00:00
-- url     : https://prove2.me/submissions/eed99cbb-9c47-4e17-a570-70e506fca336

import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.DirectSum.Internal
import Mathlib.Algebra.GradedMonoid
import Mathlib.Algebra.Group.Pi.Units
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
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Algebra.Ring.CentroidHom
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Reproducing
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Module.Ray
import Mathlib.Analysis.Normed.Operator.Perturbation.StrictByFinite
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.CategoryTheory.Action.Concrete
import Mathlib.CategoryTheory.Category.Basic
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
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Rat.Star
import Mathlib.Dynamics.Ergodic.Action.Regular
import Mathlib.Dynamics.FixedPoints.Topology
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.GroupTheory.IsPerfect
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.GroupTheory.SpecificGroups.KleinFour
import Mathlib.LinearAlgebra.BilinearForm.DualLattice
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.RootSystem.Defs
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Group.ModularCharacter
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.NumberField.CMField
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.RamificationInertia.Valuation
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
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.IdealFilter.Basic
import Mathlib.RingTheory.LittleWedderburn
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.Valuation.Discrete.Basic
import Mathlib.RingTheory.Valuation.Extension
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Tactic.Cases
import Mathlib.Tactic.Have
import Mathlib.Tactic.Monotonicity.Basic
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.Algebra.Nonarchimedean.Basic
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.Topology.Algebra.ProperAction.Torsor
import Mathlib.Topology.Algebra.ValuativeRel.ValuativeTopology
import Mathlib.Topology.Algebra.Valued.LocallyCompact
import Mathlib.Topology.Algebra.Valued.ValuationTopology
import Mathlib.Topology.Algebra.Valued.ValuedField
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.Separation.Connected
import Mathlib.Topology.UniformSpace.Uniformizable
import Definitions.hex_0d.hex_4e.Def_GRHPackT041
import Definitions.hex_14.hex_98.Def_GRHPackT050

set_option maxHeartbeats 4000000

namespace GRHPack
-- module Solutions.GRHPack.Lib.Adelic.Adeles.OneSidedPoisson
attribute [-instance] _root_.GRHPack.Parameters.instCommGroupΦ _root_.GRHPack.QZChar.instNonarchimedeanGroup _root_.GRHPack.QuadField.instNeZeroNat _root_.GRHPack.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHPack.adeleAlgebra _root_.GRHPack.fintypeLinearHom _root_.GRHPack.fintypeStableSubspace _root_.GRHPack.instAlgebraPointFn _root_.GRHPack.instAlgebraSubtypeMemSubring_solutions _root_.GRHPack.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHPack.instCoeFunFunctorForall_solutions _root_.GRHPack.instCoeFunHomFunctorForallObj_solutions _root_.GRHPack.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHPack.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHPack.instCoeTypeForall_solutions _root_.GRHPack.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instCompactSpaceQuotientAddSubgroupToAddSubgroupInt_solutions _root_.GRHPack.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHPack.instContinuousAddComplex_solutions _root_.GRHPack.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHPack.instContinuousConstSMul_solutions _root_.GRHPack.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHPack.instDiscreteTopologyDiscreteUnits _root_.GRHPack.instDistribMulActionGForall𝔸 _root_.GRHPack.instFactIsOpenCoeSubgroup_solutions _root_.GRHPack.instFactPrimeRingChar_solutions _root_.GRHPack.instFactPrimeValNat_solutions _root_.GRHPack.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHPack.instFiniteSemidirectProduct_solutions _root_.GRHPack.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHPack.instFlatFromSpecStalk_solutions _root_.GRHPack.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHPack.instIsAlgebraicRingOfIntegers_solutions _root_.GRHPack.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHPack.instIsDomainPreTilt_solutions _root_.GRHPack.instIsIsoSchemeLeftOfOver_solutions _root_.GRHPack.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHPack.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instIsPrecompleteOfFinite_solutions _root_.GRHPack.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHPack.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHPack.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHPack.instIsStarStable𝔸fÔ _root_.GRHPack.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instModuleHOfCoeffAction _root_.GRHPack.instNeZeroNatFactorial_solutions _root_.GRHPack.instNeZeroStar_solutions _root_.GRHPack.instNumberFieldAdjoinRoot_solutions _root_.GRHPack.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHPack.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instSMulCommClassComplexReal_solutions _root_.GRHPack.instSMulDistribClass_solutions _root_.GRHPack.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHPack.instStarRingSubtype𝔸fMemSubringÔ _root_.GRHPack.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHPack.instTopologicalSpaceDiscreteUnits _root_.GRHPack.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHPack.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHPack.isClosed_decompGroup _root_.GRHPack.isClosed_inertiaGroup _root_.GRHPack.isClosed_skewAdjoint _root_.GRHPack.isProper_pi _root_.GRHPack.wittAction
attribute [-simp] _root_.GRHPack.CMLattice.monomialDeg _root_.GRHPack.G.mat_neg _root_.GRHPack.G.mat_ofMat _root_.GRHPack.G.mat_reindex _root_.GRHPack.G.mat_sum _root_.GRHPack.IsClassFunction _root_.GRHPack.IsScalarFrame _root_.GRHPack.Kf.map_apply _root_.GRHPack.Parameters.phi_algebraMap _root_.GRHPack.PeriodPair.IsIsogeny _root_.GRHPack.QuadField.four_dvd_d_add_one _root_.GRHPack.TwistingData.one_add_val_sub_one_sub _root_.GRHPack.adeleMap_adeleMap _root_.GRHPack.adeleMap_id _root_.GRHPack.adeleMap_mem_Ohat _root_.GRHPack.adelicTent _root_.GRHPack.adicFiltration _root_.GRHPack.algebraMap_pow_card_pred_eq_one _root_.GRHPack.boxIndicator_apply _root_.GRHPack.circleChar_inv_apply _root_.GRHPack.coe_fourierChar_eq_exp _root_.GRHPack.coe_star_Ô _root_.GRHPack.coeff_one_subst _root_.GRHPack.conjTranspose_map_toAdele _root_.GRHPack.constantCoeff_rescale _root_.GRHPack.constantCoeff_subst_eq _root_.GRHPack.constantCoeff_subst_mv _root_.GRHPack.det_star _root_.GRHPack.entryMask _root_.GRHPack.finAdele_add_apply _root_.GRHPack.finAdele_natCast_apply _root_.GRHPack.finAdele_neg_apply _root_.GRHPack.finAdele_one_apply _root_.GRHPack.finAdele_pow_apply _root_.GRHPack.finAdele_sub_apply _root_.GRHPack.finAdele_zero_apply _root_.GRHPack.finIdeleAbs_locIdele _root_.GRHPack.finIdeleAbs_principalIdele _root_.GRHPack.ideleAbs_det_map_toAdele _root_.GRHPack.ideleAbs_nonneg_and_ne_zero _root_.GRHPack.ideleAbs_pos _root_.GRHPack.ideleAbs_star _root_.GRHPack.ideleAt_locIdele _root_.GRHPack.ideleAt_locIdele_of_ne _root_.GRHPack.ideleModule_pos _root_.GRHPack.ideleModule_principal_eq_one _root_.GRHPack.idem_mem_Ô _root_.GRHPack.idem_of_mem _root_.GRHPack.idem_of_notMem _root_.GRHPack.intDiagonal _root_.GRHPack.inverse_star_unit _root_.GRHPack.isUnit_stdForm _root_.GRHPack.isUnit_Ô _root_.GRHPack.locIdele_of_ne _root_.GRHPack.locIdele_same _root_.GRHPack.lowerMask _root_.GRHPack.mem_OC _root_.GRHPack.mem_idelesUnitOff _root_.GRHPack.mv_constantCoeff_eq _root_.GRHPack.norm_fromBlocks _root_.GRHPack.pderiv_subst _root_.GRHPack.piTensor_apply _root_.GRHPack.piUnits_val_apply_ne_zero _root_.GRHPack.polyVector_apply _root_.GRHPack.polyVector_injective _root_.GRHPack.polyVector_one _root_.GRHPack.pow_pred_eq_one_iff _root_.GRHPack.reduceAt_algebraMap _root_.GRHPack.reduceAt_eq_zero _root_.GRHPack.reduceAt_idem _root_.GRHPack.relEval _root_.GRHPack.rescale_smul _root_.GRHPack.smul_algebraMap_eq_algebraMap_smul _root_.GRHPack.smul_natCast' _root_.GRHPack.sphereDensity _root_.GRHPack.star_idem_conjClosure _root_.GRHPack.star_normNegOne_mul_self _root_.GRHPack.stdForm_conjTranspose _root_.GRHPack.stdForm_mul_self _root_.GRHPack.stdForm_one _root_.GRHPack.subst_rescale_eq_subst_smul _root_.GRHPack.torsionClass_eq_zero _root_.GRHPack.trivialHecke _root_.GRHPack.twoPowDiagConj _root_.GRHPack.v_star_apply
set_option maxSynthPendingDepth 3

open GRHPack

/-! Known result: self-duality of a number field in its adeles, strong approximation, and the
Poisson inequality. The file treats totally complex fields, for which the field is its own
annihilator and the pairing is non-degenerate. Strong approximation omitting a nonempty set of
finite places is deduced from duality, and Poisson summation is an inequality for nonnegative lower
semicontinuous functions. Source: J. Tate, Fourier analysis in number fields and Hecke's
zeta-functions, thesis 1950, in Cassels-Fröhlich ch. XV, Theorem 4.1.4; for strong approximation,
Cassels, ch. II §15. -/

open _root_.GRHPack.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.Complex _root_.QuotientAddGroup _root_.NumberField _root_.GRHPack.Finset _root_.Finset _root_.Circle

/-- One-sided Poisson summation on the adeles of E: let F ≥ 0 be integrable and lower
semicontinuous at the points of a finite set T ⊂ E. If S bounds all finite sums of |∫
ψ(−ξx)F(x) dx| over ξ in E, then ∑_{t∈T} F(t) ≤ S. -/
lemma IsDualFamily.sum_le_of_fourier_oai {E} [Field E] [NumberField E] [IsTotallyComplex E]
  [PlaceEmbedding E] {S} {F : 𝔸 E → ℝ} (hF : Integrable F) (h₀ : 0 ≤ F) (T : Finset (ratAdeles E))
  (hT : ∀ t ∈ T, LowerSemicontinuousAt F t) (hS : ∀ Y, ∑ i ∈ Y, ‖∫ x, stdAddChar E (toAdele
  i * -x) * ofReal (F x)‖ ≤ S) : ∑ t ∈ T, F t ≤ S := le_of_forall_lt_imp_le_of_dense fun m _ ↦ by
  choose f _ fc f₀ hf _ using exists_continuousMap_one_of_isCompact_subset_isOpen
    isCompact_singleton (isOpenMap_coe _ isOpen_setOfPred_eventually_nhds) (forall_eq.2 ⟨0,
    lowerSemicontinuousAt_sum (a := T) (add_zero ·.1 ▸ hT _ · |>.comp (by fun_prop)) m (by simpa),
    mk_zero (ratAdeles E)⟩)
  refine have p : IsContPeriodic (ratAdeles E) (f ·) := ⟨by fun_prop, ?_⟩
    have J := f.2.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := addHaarMeasure ⊤) (x := 0)
      fc hf ?_
    have := (average_quotMeasure_eq_quotMean _ volume p).symm
    have c Y := by
      grw [← hS, mul_sum]; gcongr; simp [quotMean, ← integral_const_mul, ← mul_assoc]
      rw [integral_integral_swap ((hF.comp_snd _).ofReal.bdd_mul (c := 1) ((isDualFamily_ratAdeles.1
        x).integrable_out.1.comp_fst.mul (by fun_prop)) ?_)]
      simp [↓integral_mul_const, AddChar.map_neg_eq_inv, mul_right_comm, by
        simpa [quotMean, ← eq_inv_mul_iff_mul_eq₀] using mul_quotMean_translate p x]
      grw [mul_comm, norm_integral_le_integral_norm]; simp_all [norm_coe, abs_of_nonneg]
    le_of_mul_le_mul_left (.trans ?_ (le_of_tendsto' (hasSum_re
      (isDualFamily_ratAdeles.fourier_inversion (F := fun z ↦ ∫ x, f (.mk'' (z + x)) * F x)
      ⟨continuous_of_dominated (by fun_prop) ?_ hF (.of_forall (by fun_prop)), ?_⟩
      (summable_of_sum_le ?_ c).of_norm (fun _ ↦ rfl) 0)) ((sum_le_sum ?_).trans ∘' c))) J <;>
    simp_all [quotMean, Pi.le_def, norm_coe, mul_le_of_le_one_left, abs_of_nonneg, ← eq_zero_iff,
    re_le_norm, ← ofReal_mul, integral_complex_ofReal, ← integral_mul_const, average_eq_integral]
  refine (measurePreserving_addOrbitMeasure.fubini (hF.bdd_mul (by fun_prop) (.of_forall
    (f.norm_coe_le_norm ·)))).elim fun I ↦ (integral_mono_ae (.mul_const (.of_integral_ne_zero
    J.ne') _) I.integral_prod_left (I.prod_right_ae.mono fun x h ↦ ?_)).trans_eq
  cases (hf x).eq_or_lt' <;> simp_all [-integral_const_mul, AddSubgroup.vadd_def, (eq_zero_iff _).2]
  choose u hu e using f₀ (subset_closure (ne_of_gt ‹_›))
  grw [hu.self_of_nhds]; simpa [add_assoc, mul_sum] using! sum_le_hasSum (T.map (addRightEmbedding
    ⟨_, eq_iff_sub_mem.1 e⟩)) (by aesop) (hasSum_integral_measure h)

end GRHPack
theorem solution.{u_1} : type_of% @GRHPack.IsDualFamily.sum_le_of_fourier_oai.{u_1} := @GRHPack.IsDualFamily.sum_le_of_fourier_oai.{u_1}
