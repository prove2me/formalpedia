-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Trace.shriekPullDescentIso_beta
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-07T15:35:20.972641+00:00
-- url     : https://prove2.me/submissions/835269fa-4ec0-46fd-b352-5ce78cf11dcb

import Mathlib
import Mathlib.Algebra.Algebra.RestrictScalars
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.CommAlgCat.FiniteType
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
import Mathlib.Algebra.Category.Grp.Kernels
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Category.ModuleCat.Kernels
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Ring.FinitePresentation
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.Algebra.Homology.DerivedCategory.Fractions
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Homology.DerivedCategory.Plus
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
import Mathlib.Algebra.Homology.Factorizations.CM5a
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.HomotopyCategory
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexShift
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCocone
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
import Mathlib.Algebra.Homology.HomotopyCategory.Plus
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Algebra.Homology.HomotopyCategory.Shift
import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact
import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors
import Mathlib.Algebra.Homology.LeftResolution.Basic
import Mathlib.Algebra.Homology.Linear
import Mathlib.Algebra.Homology.Opposite
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Homology.TotalComplex
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Algebra.Module.Injective
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Module.Shrink
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Birational.RationalMap
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Group.Abelian
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.SurjectiveOnStalks
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Sites.AffineEtale
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.Injective.Ext
import Mathlib.CategoryTheory.Abelian.Injective.Resolution
import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Abelian.Transfer
import Mathlib.CategoryTheory.Action.Limits
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Mathlib.CategoryTheory.Conj
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Filtered.Small
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Functor.TypeValuedFlat
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.CategoryTheory.Limits.Elements
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.MorphismProperty
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Mathlib.CategoryTheory.Limits.Shapes.ConcreteCategory
import Mathlib.CategoryTheory.Limits.Shapes.Kernels
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Localization.Equivalence
import Mathlib.CategoryTheory.MorphismProperty.Ind
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
import Mathlib.CategoryTheory.Shift.ShiftedHom
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.EpiMono
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Sites.Limits
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.CategoryTheory.Sites.LocallySurjective
import Mathlib.CategoryTheory.Sites.Point.Comap
import Mathlib.CategoryTheory.Sites.Point.Conservative
import Mathlib.CategoryTheory.Sites.Point.Skyscraper
import Mathlib.CategoryTheory.Sites.PreservesLimits
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.CategoryTheory.Sites.Whiskering
import Mathlib.CategoryTheory.Triangulated.Functor
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.GroupTheory.Torsion
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.DirectSum.Basis
import Mathlib.LinearAlgebra.DirectSum.Finite
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.Trace
import Mathlib.Logic.Function.Iterate
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Order.Minimal
import Mathlib.RepresentationTheory.Basic
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Etale.Pi
import Mathlib.RingTheory.Etale.QuasiFinite
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.CategoryTheory
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.HasGoingUp
import Mathlib.RingTheory.Ideal.Over
import Mathlib.RingTheory.IntegralClosure.Algebra.Ideal
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.Smooth.NoetherianDescent
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.Unramified.LocalRing
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.RingTheory.Unramified.Locus
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.JacobsonSpace
import Mathlib.Topology.KrullDimension
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Sober
import Definitions.hex_10.hex_00.Def_AlgebraicCurve_DivisorClassGroup
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_b3.hex_cf.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexCoefficientExact
import Definitions.hex_a0.hex_e4.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexCoefficients
import Definitions.hex_18.hex_04.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexNativeShriek
import Definitions.hex_13.hex_e8.Def_WeilConjectures_CurveTrace_PerfectGeometricCoefficientDescent
import Definitions.hex_42.hex_b4.Def_WeilConjectures_CurveTrace_ShriekCartesianUnit
import Definitions.hex_06.hex_7c.Def_WeilConjectures_CurveTrace_TraceCoefficientDescent
import Definitions.hex_cb.hex_f2.Def_WeilConjectures_CurveTrace_TraceCoefficientPullback
import Definitions.hex_a7.hex_e0.Def_WeilConjectures_CurveTrace_TraceConjugate
import Definitions.hex_ca.hex_6f.Def_WeilConjectures_CurveTrace_TraceConjugateHeavy
import Definitions.hex_23.hex_46.Def_WeilConjectures_CurveTrace_TraceCurveBaseChangeDescent
import Definitions.hex_e6.hex_d0.Def_WeilConjectures_CurveTrace_TraceFrobeniusGeometricOpen
import Definitions.hex_76.hex_8a.Def_WeilConjectures_CurveTrace_TraceGodement
import Definitions.hex_f0.hex_7d.Def_WeilConjectures_CurveTrace_TraceGodementTotalBase
import Definitions.hex_55.hex_c2.Def_WeilConjectures_CurveTrace_TracePoint
import Definitions.hex_64.hex_e5.Def_WeilConjectures_CurveTrace_TracePointRat
import Definitions.hex_92.hex_c9.Def_WeilConjectures_CurveTrace_TracePullbackCoh
import Definitions.hex_9c.hex_5f.Def_WeilConjectures_CurveTrace_TraceShriekBaseChange
import Definitions.hex_be.hex_49.Def_WeilConjectures_Etale_BaseChange
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances
import Definitions.hex_13.hex_e3.Def_WeilConjectures_Etale_GeometricFrobeniusFactorization
import Definitions.hex_e1.hex_24.Def_WeilConjectures_Etale_HigherDirectImageLocal
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek
import Definitions.hex_03.hex_79.Def_WeilConjectures_TraceFormula_NoetherCountField
import Definitions.hex_4a.hex_c9.Def_WeilConjectures_TraceFormula_NoetherCountFrob
import Definitions.hex_34.hex_9c.Def_WeilConjectures_TraceFormula_NoetherFixedDescent
import Definitions.hex_00.hex_e6.Def_WeilConjectures_TraceFormula_NoetherFixedFrob
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction
import Theorems.hex_29.hex_26.Thm_Algebra_Etale_isDomain_and_isIntegrallyClosed_of_isLocalization_atPrime
import Theorems.hex_17.hex_54.Thm_Algebra_IsStandardEtale_exists_isStandardEtale_tensorProduct_algEquiv_of_surjective
import Theorems.hex_6d.hex_62.Thm_Algebra_Smooth_isDomain_and_isIntegrallyClosed_of_isIntegrallyClosed_of_isLocalization_atPrime
import Theorems.hex_24.hex_4a.Thm_Algebra_Smooth_isIntegrallyClosed_of_isDomain
import Theorems.hex_9c.hex_48.Thm_Algebra_Smooth_of_isIntegrallyClosed_of_krullDimLE_one_of_perfectField
import Theorems.hex_eb.hex_74.Thm_Algebra_isReduced_tensorProduct_of_perfectField
import Theorems.hex_9d.hex_b0.Thm_AlgebraicCurve_CurveModel_eq_genusFF_of_forall_ell_sub_ell_eq
import Theorems.hex_c1.hex_2a.Thm_AlgebraicCurve_CurveModel_nonempty_of_perfectField
import Theorems.hex_94.hex_1a.Thm_AlgebraicCurve_Pic0_exists_jacobianPack_of_isAlgClosed
import Theorems.hex_f5.hex_76.Thm_AlgebraicCurve_Pic0_exists_nsmul_eq_of_charP
import Theorems.hex_6f.hex_ce.Thm_AlgebraicCurve_Pic0_exists_nsmul_eq_of_jacobianPack_of_natCast_ne_zero
import Theorems.hex_f1.hex_1c.Thm_AlgebraicCurve_Pic0_finite_and_card_torsion_le_of_natCast_ne_zero
import Theorems.hex_27.hex_22.Thm_AlgebraicCurve_Pic0_natCard_torsion_pow_eq_pow_two_mul_genusFF_mul_of_forall_pow_eq_self
import Theorems.hex_b8.hex_20.Thm_AlgebraicCurve_Pic0_natCard_torsion_prime_eq_pow_two_mul_genusFF_of_natCast_ne_zero
import Theorems.hex_af.hex_8b.Thm_AlgebraicCurve_eq_of_range_stalk_eq
import Theorems.hex_ce.hex_2e.Thm_AlgebraicCurve_essFiniteType_functionField
import Theorems.hex_6f.hex_b6.Thm_AlgebraicCurve_exists_closedPoint_range_stalk_eq
import Theorems.hex_6d.hex_ac.Thm_AlgebraicCurve_exists_place_range_stalk_eq
import Theorems.hex_0c.hex_be.Thm_AlgebraicCurve_finite_compl_of_isOpen
import Theorems.hex_99.hex_ca.Thm_AlgebraicCurve_genusFF_eq_of_algEquiv
import Theorems.hex_2a.hex_07.Thm_AlgebraicCurve_isCurveOver_of_ringEquiv_functionField_of_isIntegral_of_smoothOfRelativeDimension_one
import Theorems.hex_88.hex_38.Thm_AlgebraicGeometry_Etale_exists_opens_etale_isPullback_of_isClosedImmersion
import Theorems.hex_90.hex_96.Thm_AlgebraicGeometry_GeometricallyIrreducible_geometricallyConnected
import Theorems.hex_dd.hex_24.Thm_AlgebraicGeometry_IsProper_descendsAlong_surjective_inf_flat_inf_quasiCompact
import Theorems.hex_b0.hex_c3.Thm_AlgebraicGeometry_ProjSpace_isPullback_map
import Theorems.hex_16.hex_2e.Thm_AlgebraicGeometry_Scheme_Hom_exists_comp_eq_of_isIntegralHom_of_surjective
import Theorems.hex_e1.hex_f5.Thm_AlgebraicGeometry_Scheme_Modules_exists_projPresentation_of_iSup_eq_top
import Theorems.hex_d4.hex_8c.Thm_AlgebraicGeometry_Scheme_Pullback_isAffineOpen_and_exists_algEquiv_tensor_sections_fst_preimage_inf_snd_preimage
import Theorems.hex_df.hex_0f.Thm_AlgebraicGeometry_SmoothOfRelativeDimension_isDiscreteValuationRing_stalk_of_isClosed
import Theorems.hex_a3.hex_31.Thm_AlgebraicGeometry_SmoothOfRelativeDimension_topologicalKrullDim_preimage_singleton_eq
import Theorems.hex_09.hex_e5.Thm_AlgebraicGeometry_SmoothProperCurve_exists_curveModel_riemannRoch_of_isAlgClosed
import Theorems.hex_e9.hex_79.Thm_AlgebraicGeometry_SmoothProperCurve_exists_genus_forall_geometricFibre_riemannRoch_imp_eq_of_twoAffineOpenCover
import Theorems.hex_51.hex_8a.Thm_AlgebraicGeometry_Smooth_isDomain_and_isIntegrallyClosed_stalk
import Theorems.hex_bc.hex_c7.Thm_AlgebraicGeometry_UniversallyInjective_of_forall_isAlgClosed_points_eq
import Theorems.hex_f9.hex_0b.Thm_AlgebraicGeometry_exists_comp_eq_of_isOpenImmersion_of_isProper_of_isDiscreteValuationRing_stalk
import Theorems.hex_e8.hex_cc.Thm_AlgebraicGeometry_exists_etale_isPullback_forall_existsUnique_comp_eq_of_isNilpotent
import Theorems.hex_08.hex_e2.Thm_AlgebraicGeometry_exists_fg_subalgebra_forall_hom_pullback_of_hom_pullback_of_locallyOfFinitePresentation
import Theorems.hex_7f.hex_0a.Thm_AlgebraicGeometry_exists_fg_subalgebra_isAffine_pullback_of_isAffine_pullback
import Theorems.hex_f8.hex_f0.Thm_AlgebraicGeometry_exists_fg_subalgebra_isPullback_of_locallyOfFinitePresentation
import Theorems.hex_0d.hex_0e.Thm_AlgebraicGeometry_exists_frobenius_over_zmodp
import Theorems.hex_6f.hex_95.Thm_AlgebraicGeometry_exists_isClopen_preimage_eq_of_isProper_of_henselianLocalRing
import Theorems.hex_15.hex_fb.Thm_AlgebraicGeometry_exists_isClosedImmersion_projSpace_pullback_of_isClosedImmersion
import Theorems.hex_90.hex_09.Thm_AlgebraicGeometry_exists_isFinite_of_forall_isFinite_isPullback_of_isProper_of_isAdicComplete
import Theorems.hex_fd.hex_9e.Thm_AlgebraicGeometry_exists_ker_stalkMap_eq_span_and_maximalIdeal_eq_of_section_of_smoothOfRelativeDimension_one
import Theorems.hex_5e.hex_6b.Thm_AlgebraicGeometry_exists_section_comp_eq_of_smooth_of_henselianLocalRing
import Theorems.hex_8d.hex_c5.Thm_AlgebraicGeometry_exists_section_of_isFinite_of_etale_of_isProper_of_henselianLocalRing_of_isNoetherianRing
import Theorems.hex_0e.hex_c3.Thm_AlgebraicGeometry_finite_appTop_of_isProper_of_isNoetherianRing
import Theorems.hex_11.hex_18.Thm_AlgebraicGeometry_geometricallyConnected_of_isProper_of_flat_of_geometricallyReduced_of_geometricallyConnected_pullback_snd
import Theorems.hex_c1.hex_9d.Thm_AlgebraicGeometry_geometricallyIntegral_of_smooth_of_geometricallyConnected
import Theorems.hex_7c.hex_dc.Thm_AlgebraicGeometry_geometricallyIrreducible_iff_bijective_appTop_of_isProper_of_smooth
import Theorems.hex_38.hex_a3.Thm_AlgebraicGeometry_isAffine_of_isClosedImmersion_of_isNilpotent_ker
import Theorems.hex_ed.hex_3f.Thm_AlgebraicGeometry_isClosedImmersion_and_isProper_and_smooth_of_isPullback_specMap_of_surjective_of_isNilpotent_ker
import Theorems.hex_49.hex_44.Thm_AlgebraicGeometry_isIntegral_of_isLocallyNoetherian_of_connectedSpace_of_forall_isDomain_stalk
import Theorems.hex_9b.hex_20.Thm_AlgebraicGeometry_isIntegral_of_smoothOfRelativeDimension_one_of_geometricallyIntegral
import Theorems.hex_17.hex_c4.Thm_AlgebraicGeometry_isIso_of_isIso_pullback_closedFibre_of_isFinite_of_etale_of_isProper
import Theorems.hex_07.hex_d1.Thm_AlgebraicGeometry_isOpenImmersion_and_isClosedImmersion_of_comp_eq_id
import Theorems.hex_2d.hex_a5.Thm_AlgebraicGeometry_isOpenImmersion_of_etale_of_universallyInjective
import Theorems.hex_77.hex_46.Thm_AlgebraicGeometry_isPushout_appTop_pullback_fst_appTop_pullback_snd_of_flat
import Theorems.hex_a6.hex_0d.Thm_AlgebraicGeometry_isReduced_of_smooth_of_field
import Theorems.hex_62.hex_ae.Thm_FamousTheorems_four_lemma_7b
import Theorems.hex_de.hex_98.Thm_FiniteFields_zetaFunction_integral_presentation
import Theorems.hex_4d.hex_95.Thm_HenselianLocalRing_existsUnique_isRoot_map_residue_eq_of_isRoot_of_derivative_ne_zero
import Theorems.hex_b6.hex_2e.Thm_HenselianLocalRing_exists_algHom_lift_of_isSmoothAt
import Theorems.hex_9a.hex_74.Thm_IsIntegralClosure_finite_of_finiteType
import Theorems.hex_e2.hex_04.Thm_LinearIndependent_exists_det_submatrix_ne_zero
import Theorems.hex_1a.hex_3b.Thm_Module_Finite_of_isAdicComplete_of_isHausdorff_of_quotient
import Theorems.hex_3f.hex_d2.Thm_Module_Flat_exists_fg_subalgebra_flat_tensorProduct
import Theorems.hex_a5.hex_a9.Thm_Module_Flat_isOpen_setOf_flat_localization_atPrime
import Theorems.hex_7c.hex_2c.Thm_Module_Flat_of_forall_flat_quotient_pow_tensor_of_map_le_jacobson
import Theorems.hex_09.hex_9c.Thm_Module_exists_projective_complex_quasiIso_of_flat_complex
import Theorems.hex_52.hex_4d.Thm_Module_quasiIso_baseChange_of_quasiIso_of_flat
import Theorems.hex_60.hex_8a.Thm_MvPolynomial_exists_isStandardSmooth_algHom_isUnit_det_pderiv_basis_kaehlerDifferential
import Theorems.hex_57.hex_49.Thm_MvPolynomial_isStandardSmoothOfRelativeDimension_natCard
import Theorems.hex_d8.hex_2e.Thm_MvPowerSeries_isAdicComplete_maximalIdeal
import Theorems.hex_24.hex_f7.Thm_MvPowerSeries_mem_pow_span_X_of_coeff_eq_zero
import Theorems.hex_bb.hex_11.Thm_NeronModelInfra_finite_schemeHomOver_of_quasiCompact_of_locallyOfFiniteType_of_finite_field
import Theorems.hex_ca.hex_bd.Thm_WeilConjectures_CurveTrace_PullbackCoh_forget_coefficientDescentIso_app
import Theorems.hex_55.hex_68.Thm_WeilConjectures_TraceFormula_Noether_bijective_pointsToFixed
import Theorems.hex_bd.hex_f7.Thm_WeilConjectures_TraceFormula_Noether_finite_fixedField_sigmaPow
import Theorems.hex_7b.hex_ad.Thm_WeilConjectures_TraceFormula_Noether_natCard_fixedField_sigmaPow_le
import Theorems.hex_c6.hex_64.Thm_WeilConjectures_TraceFormula_Noether_spec_comp_injective
set_option autoImplicit false

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves
attribute [local instance] WeilConjectures.CurveTrace.Trace.tpDecEq
attribute [local instance] WeilConjectures.CurveTrace.Trace.tpFintype

section

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.CompactFrobenius

open CoefficientComplex CoefficientComplex.Coefficients FrameClass.DerivedLocal

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable (n : ℕ) {U X V Y : Scheme.{0}}
  (j : U ⟶ X) [IsOpenImmersion j] (f : Y ⟶ X)
  (p : V ⟶ U) (j' : V ⟶ Y) [IsOpenImmersion j'] (H : IsPullback p j' j f)

theorem _root_.WeilConjectures.CurveTrace.CompactFrobenius.nativeShriekPullbackIso_forget :
    ((Functor.whiskeringRight (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves U n) (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves Y n)
      (FiniteFields.Etale.SmallEtaleAbelianSheaf Y)).obj (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor Y n)).map
        (WeilConjectures.CurveTrace.CompactFrobenius.nativeShriekPullbackIso n j f p j' H).hom =
      (WeilConjectures.CurveTrace.CompactFrobenius.shriekPullbackForgetIso n j f p j' H).hom :=
  ((Functor.FullyFaithful.ofFullyFaithful (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor Y n)).whiskeringRight
    (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves U n)).map_preimage (WeilConjectures.CurveTrace.CompactFrobenius.shriekPullbackForgetIso n j f p j' H).hom

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

end WeilConjectures.CurveTrace.CompactFrobenius

end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.PullbackCoh

open ParallelComponents.Pasting

open WeilConjectures.TraceFormula.Glue (conj_leftAdjointUniq_ofNatIsoRight pullbackComp_conj_inv
  eqToHom_conj)

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

local notation "𝒜" => FiniteFields.Etale.smallEtalePullbackPushforwardAdjunction

section Conj

variable {C D : Type*} [Category C] [Category D]

variable {A B E F₀ : Type*} [Category A] [Category B] [Category E] [Category F₀]

end Conj

section Basic

end Basic

section Setting

variable {U U' Ub Ub' Xb : Scheme.{0}}
  (j' : U' ⟶ U) [IsOpenImmersion j'] (πU : Ub ⟶ U) (π' : Ub' ⟶ U')
  (ι : Ub' ⟶ Ub) [IsOpenImmersion ι] (H₁ : IsPullback π' ι j' πU)
  (iU : Ub ⟶ Xb) [IsOpenImmersion iU]
  (σ : Xb ⟶ Xb) (FU : Ub ⟶ Ub) (F' : Ub' ⟶ Ub')
  (HU : IsPullback FU iU iU σ) (H' : IsPullback F' (ι ≫ iU) (ι ≫ iU) σ)
  (hU : FU ≫ πU = πU) (h' : F' ≫ π' = π')

end Setting

section Setting2

variable {U U' Ub Ub' Xb : Scheme.{0}}
  (j' : U' ⟶ U) [IsOpenImmersion j'] (πU : Ub ⟶ U) (π' : Ub' ⟶ U')
  (ι : Ub' ⟶ Ub) [IsOpenImmersion ι] (H₁ : IsPullback π' ι j' πU)
  (iU : Ub ⟶ Xb) [IsOpenImmersion iU]
  (σ : Xb ⟶ Xb) (FU : Ub ⟶ Ub) (F' : Ub' ⟶ Ub')
  (HU : IsPullback FU iU iU σ) (H' : IsPullback F' (ι ≫ iU) (ι ≫ iU) σ)
  (hU : FU ≫ πU = πU) (h' : F' ≫ π' = π')

end Setting2

section Geom

open WeilConjectures.CurveTrace.Trace CompactFrobenius

variable {κ : Type} [Field κ] [Finite κ] (p : ℕ) [Fact p.Prime] [CharP κ p]
  {X U U' : Scheme.{0}} (c : X ⟶ Spec (.of κ)) (jX : U ⟶ X) [IsOpenImmersion jX]
  (j' : U' ⟶ U) [IsOpenImmersion j']

end Geom

section LambdaForget

open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius
  FrameClass.DerivedLocal

variable (n : ℕ)

theorem _root_.WeilConjectures.CurveTrace.PullbackCoh.forget_nativeShriekPullbackIso_app {U X V Y : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j]
    (f : Y ⟶ X) (q : V ⟶ U) (j' : V ⟶ Y) [IsOpenImmersion j'] (H : IsPullback q j' j f)
    (M : WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves U n) :
    (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor Y n).map ((WeilConjectures.CurveTrace.CompactFrobenius.nativeShriekPullbackIso n j f q j' H).hom.app M) =
      (WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullbackForgetIso n f).hom.app ((WeilConjectures.CurveTrace.CoefficientComplex.nativeShriek j n).obj M) ≫
        (WeilConjectures.CurveTrace.ParallelComponents.Pasting.shriekCartesianIso j f q j' H).hom.app ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor U n).obj M) ≫
        (WeilConjectures.Etale.shriek j').map ((WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullbackForgetIso n q).inv.app M) := by
  refine (NatTrans.congr_app (WeilConjectures.CurveTrace.CompactFrobenius.nativeShriekPullbackIso_forget n j f q j' H) M).trans ?_
  simp [WeilConjectures.CurveTrace.CompactFrobenius.shriekPullbackForgetIso, WeilConjectures.CurveTrace.CoefficientComplex.nativeShriekForgetIso]
  exact Category.comp_id _

section PhiLambda

end PhiLambda

section PhiLambdaCoh

end PhiLambdaCoh

end LambdaForget

section PhiLambdaGen

open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius
  FrameClass.DerivedLocal

end PhiLambdaGen

section OpenSide

open WeilConjectures.CurveTrace.Trace CoefficientComplex CoefficientComplex.Coefficients
  CompactFrobenius FrameClass.DerivedLocal

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat

end OpenSide

end WeilConjectures.CurveTrace.PullbackCoh

end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Trace

open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius
  FrameClass.DerivedLocal

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

section Generic

variable {K : Type} [Field K] [IsAlgClosed K] {Z : Scheme.{0}}
  (g : Z ⟶ Spec (.of K)) [IsFinite g] (f : Aut Z)
  (F : FiniteFields.Etale.SmallEtaleAbelianSheaf Z) (n : ℕ) [NeZero n] (hnF : n • 𝟙 F = 0)
  (a : (FiniteFields.Etale.smallEtalePullback f.hom).obj F ≅ F)
  (β : Aut (Spec (.of K))) (hf : f.hom ≫ g = g ≫ β.hom)

end Generic

variable (n : ℕ) [NeZero n] {κ : Type} [Field κ] [Finite κ] (p : ℕ) [Fact p.Prime] [CharP κ p]

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

variable {Z W : Scheme.{0}} (c : Z ⟶ Spec (.of κ)) [IsFinite c] (j : W ⟶ Z) [IsOpenImmersion j]

open WeilConjectures.TraceFormula.Noether (extEmb sigmaPow frobPerm_iterate_fst sigmaPow_extEmb
  extEmb_algebraMap spec_comp_injective pointsToFixed bijective_pointsToFixed fixedField
  finite_fixedField_sigmaPow natCard_fixedField_sigmaPow_le natCard_extension_eq)

section Bijection

variable (r : ℕ) [NeZero r] (e : ℕ) (he : Nat.card κ = p ^ e)

end Bijection

section PointModel

variable {Y Y' : Scheme.{0}}

end PointModel

section LocalTerm

variable (r : ℕ) [NeZero r]

end LocalTerm

open EtalePointExtension

open WeilConjectures.TraceFormula.Noether (sigmaPow_apply)

theorem _root_.solution {Z W : Scheme.{0}} (c : Z ⟶ Spec (.of κ)) [IsFinite c]
    (j : W ⟶ Z) [IsOpenImmersion j] (F : WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves W n) :
    (FiniteFields.Etale.smallEtalePullback (asIso (inv (WeilConjectures.Etale.tauSigma p c))).hom).map (WeilConjectures.CurveTrace.Trace.shriekPullDescentIso n c j F).inv ≫
        (WeilConjectures.CurveTrace.Trace.shriekPullBetaIso n p c j F).hom ≫ (WeilConjectures.CurveTrace.Trace.shriekPullDescentIso n c j F).hom =
      ((WeilConjectures.CurveTrace.PullbackCoh.descIso (pullback.fst c (WeilConjectures.Etale.toBase κ)) (asIso (inv (WeilConjectures.Etale.tauSigma p c))).hom
        (WeilConjectures.CurveTrace.inverseTau_comp_projection p c)).app ((WeilConjectures.Etale.shriek j).obj ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor W n).obj F))).hom := by
  have h1 : (WeilConjectures.CurveTrace.Trace.shriekPullBetaIso n p c j F).hom =
      (WeilConjectures.CurveTrace.ParallelComponents.Pasting.shriekCartesianIso (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricInclusion c j) (inv (WeilConjectures.Etale.tauSigma p c))
          (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricFrobenius p c j).hom (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricInclusion c j)
          (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricFrobenius_cartesian p c j)).hom.app
          ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor _ n).obj ((WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricProjection c j)).obj F)) ≫
        (WeilConjectures.Etale.shriek (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricInclusion c j)).map
          ((FiniteFields.Etale.smallEtalePullback (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricFrobenius p c j).hom).map
              ((WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullbackForgetIso n (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricProjection c j)).hom.app F) ≫
            (WeilConjectures.CurveTrace.PullbackCoh.descIso (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricProjection c j) (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricFrobenius p c j).hom
              (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricFrobenius_projection p c j)).hom.app ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor W n).obj F) ≫
            (WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullbackForgetIso n (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricProjection c j)).inv.app F) := by
    have hc : (WeilConjectures.Etale.shriek (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricInclusion c j)).map
          ((WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullbackForgetIso n (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricFrobenius p c j).hom).inv.app
            ((WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricProjection c j)).obj F)) ≫
        (WeilConjectures.Etale.shriek (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricInclusion c j)).map
          ((WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullbackForgetIso n (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricFrobenius p c j).hom).hom.app
            ((WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricProjection c j)).obj F)) = 𝟙 _ := by
      rw [← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id]
    change WeilConjectures.CurveTrace.Trace.betaAb n (inv (WeilConjectures.Etale.tauSigma p c)) ((WeilConjectures.CurveTrace.Trace.shriekPullBeta n p c j).app F) = _
    unfold WeilConjectures.CurveTrace.Trace.betaAb
    rw [WeilConjectures.CurveTrace.Trace.shriekPullBeta_app, Functor.map_comp, WeilConjectures.CurveTrace.PullbackCoh.forget_nativeShriekPullbackIso_app,
      WeilConjectures.CurveTrace.CoefficientComplex.nativeShriek_forget_map, WeilConjectures.CurveTrace.PullbackCoh.forget_coefficientDescentIso_app]
    simp only [Category.assoc, Functor.map_comp, reassoc_of% hc]
    erw [Iso.inv_hom_id_app_assoc]
  have h2 := (WeilConjectures.CurveTrace.ParallelComponents.Pasting.shriekCartesianIso (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricInclusion c j)
      (inv (WeilConjectures.Etale.tauSigma p c)) (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricFrobenius p c j).hom (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricInclusion c j)
      (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricFrobenius_cartesian p c j)).hom.naturality
    ((WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullbackForgetIso n (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricProjection c j)).hom.app F)
  simp only [Functor.comp_map] at h2
  have h3 := WeilConjectures.CurveTrace.Trace.Curve.shriekCartesianIso_descent j (pullback.fst c (WeilConjectures.Etale.toBase κ))
    (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricProjection c j) (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricInclusion c j) (IsPullback.of_hasPullback _ _)
    (inv (WeilConjectures.Etale.tauSigma p c)) (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricFrobenius p c j).hom
    (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricFrobenius_cartesian p c j) (WeilConjectures.CurveTrace.inverseTau_comp_projection p c)
    (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricFrobenius_projection p c j) ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor W n).obj F)
  have ha : (WeilConjectures.CurveTrace.Trace.shriekPullBetaIso n p c j F).hom =
      (FiniteFields.Etale.smallEtalePullback (inv (WeilConjectures.Etale.tauSigma p c))).map ((WeilConjectures.Etale.shriek (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricInclusion c j)).map
          ((WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullbackForgetIso n (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricProjection c j)).hom.app F)) ≫
        (WeilConjectures.CurveTrace.ParallelComponents.Pasting.shriekCartesianIso (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricInclusion c j) (inv (WeilConjectures.Etale.tauSigma p c))
          (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricFrobenius p c j).hom (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricInclusion c j)
          (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricFrobenius_cartesian p c j)).hom.app
          ((FiniteFields.Etale.smallEtalePullback (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricProjection c j)).obj ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor W n).obj F)) ≫
        (WeilConjectures.Etale.shriek (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricInclusion c j)).map
          ((WeilConjectures.CurveTrace.PullbackCoh.descIso (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricProjection c j) (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricFrobenius p c j).hom
            (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricFrobenius_projection p c j)).hom.app ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor W n).obj F)) ≫
        (WeilConjectures.Etale.shriek (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricInclusion c j)).map
          ((WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullbackForgetIso n (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricProjection c j)).inv.app F) := by
    rw [h1, reassoc_of% h2]
    simp only [Functor.map_comp, Category.assoc]
  rw [ha]
  simp only [WeilConjectures.CurveTrace.Trace.shriekPullDescentIso, Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Iso.symm_hom,
    Functor.mapIso_inv, Functor.mapIso_hom, Iso.app_hom, Iso.app_inv, Functor.map_comp,
    Category.assoc]
  have c1 : (FiniteFields.Etale.smallEtalePullback (inv (WeilConjectures.Etale.tauSigma p c))).map ((WeilConjectures.Etale.shriek (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricInclusion c j)).map
        ((WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullbackForgetIso n (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricProjection c j)).inv.app F)) ≫
      (FiniteFields.Etale.smallEtalePullback (inv (WeilConjectures.Etale.tauSigma p c))).map ((WeilConjectures.Etale.shriek (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricInclusion c j)).map
        ((WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullbackForgetIso n (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricProjection c j)).hom.app F)) = 𝟙 _ := by
    rw [← Functor.map_comp, ← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id]
  have c2 : (WeilConjectures.Etale.shriek (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricInclusion c j)).map
        ((WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullbackForgetIso n (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricProjection c j)).inv.app F) ≫
      (WeilConjectures.Etale.shriek (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricInclusion c j)).map
        ((WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullbackForgetIso n (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricProjection c j)).hom.app F) = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id]
  have c3 : (WeilConjectures.Etale.shriek (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricInclusion c j)).map
        ((WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullbackForgetIso n (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricProjection c j)).inv.app F) ≫
      (WeilConjectures.Etale.shriek (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricInclusion c j)).map
        ((WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullbackForgetIso n (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricProjection c j)).hom.app F) ≫
      (WeilConjectures.CurveTrace.ParallelComponents.Pasting.shriekCartesianIso j (pullback.fst c (WeilConjectures.Etale.toBase κ))
        (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricProjection c j) (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricInclusion c j)
        (IsPullback.of_hasPullback _ _)).inv.app ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor W n).obj F) =
      (WeilConjectures.CurveTrace.ParallelComponents.Pasting.shriekCartesianIso j (pullback.fst c (WeilConjectures.Etale.toBase κ))
        (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricProjection c j) (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricInclusion c j)
        (IsPullback.of_hasPullback _ _)).inv.app ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor W n).obj F) := by
    rw [reassoc_of% c2]
  erw [reassoc_of% c1]
  erw [c3, reassoc_of% h3]
  simp

end WeilConjectures.CurveTrace.Trace

end

end
