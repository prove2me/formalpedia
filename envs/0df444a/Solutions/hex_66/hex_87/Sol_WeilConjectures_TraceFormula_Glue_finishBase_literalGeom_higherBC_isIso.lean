-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Glue.finishBase_literalGeom_higherBC_isIso
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-07T17:25:01.338577+00:00
-- url     : https://prove2.me/submissions/79a98418-bc5e-46b8-915d-a0c3b32658b5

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
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Ring.FinitePresentation
import Mathlib.Algebra.CharP.Frobenius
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
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCocone
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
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
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.CategoryTheory.Conj
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Filtered.Small
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Functor.TypeValuedFlat
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
import Mathlib.CategoryTheory.Limits.Cones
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
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Localization.Equivalence
import Mathlib.CategoryTheory.MorphismProperty.Ind
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology
import Mathlib.CategoryTheory.Sites.EpiMono
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Sites.Limits
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.CategoryTheory.Sites.LocallySurjective
import Mathlib.CategoryTheory.Sites.Point.Comap
import Mathlib.CategoryTheory.Sites.Point.Conservative
import Mathlib.CategoryTheory.Sites.Point.Skyscraper
import Mathlib.CategoryTheory.Sites.PreservesLimits
import Mathlib.CategoryTheory.Sites.PreservesLocallyBijective
import Mathlib.CategoryTheory.Sites.PreservesSheafification
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.CategoryTheory.Sites.Whiskering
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
import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.GroupTheory.Torsion
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.DirectSum.Basis
import Mathlib.LinearAlgebra.DirectSum.Finite
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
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
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Pi
import Mathlib.RingTheory.Etale.QuasiFinite
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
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
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Sober
import Definitions.hex_10.hex_00.Def_AlgebraicCurve_DivisorClassGroup
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_be.hex_49.Def_WeilConjectures_Etale_BaseChange
import Definitions.hex_c0.hex_af.Def_WeilConjectures_Etale_EtaleQcqs
import Definitions.hex_37.hex_bc.Def_WeilConjectures_Etale_HigherDirectImage
import Definitions.hex_a2.hex_7d.Def_WeilConjectures_Etale_HigherDirectImageBaseChange
import Definitions.hex_e2.hex_4a.Def_WeilConjectures_Etale_ProEtaleLimitKanExtension
import Definitions.hex_02.hex_51.Def_WeilConjectures_Etale_ProLimitCartan
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_b0.hex_87.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseDescBasisDensity
import Definitions.hex_ec.hex_13.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseIndex
import Definitions.hex_6f.hex_2b.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBasePullCone
import Definitions.hex_0c.hex_6e.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseRawLanHigherBC
import Definitions.hex_10.hex_f7.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseRawLanIso
import Definitions.hex_2f.hex_8c.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseSquare
import Definitions.hex_43.hex_51.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseTotalCone
import Definitions.hex_ae.hex_e6.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseTotalGeom
import Definitions.hex_8d.hex_ac.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishPushData
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Theorems.hex_29.hex_26.Thm_Algebra_Etale_isDomain_and_isIntegrallyClosed_of_isLocalization_atPrime
import Theorems.hex_6d.hex_62.Thm_Algebra_Smooth_isDomain_and_isIntegrallyClosed_of_isIntegrallyClosed_of_isLocalization_atPrime
import Theorems.hex_24.hex_4a.Thm_Algebra_Smooth_isIntegrallyClosed_of_isDomain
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
import Theorems.hex_16.hex_2e.Thm_AlgebraicGeometry_Scheme_Hom_exists_comp_eq_of_isIntegralHom_of_surjective
import Theorems.hex_d4.hex_8c.Thm_AlgebraicGeometry_Scheme_Pullback_isAffineOpen_and_exists_algEquiv_tensor_sections_fst_preimage_inf_snd_preimage
import Theorems.hex_df.hex_0f.Thm_AlgebraicGeometry_SmoothOfRelativeDimension_isDiscreteValuationRing_stalk_of_isClosed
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
import Theorems.hex_4d.hex_95.Thm_HenselianLocalRing_existsUnique_isRoot_map_residue_eq_of_isRoot_of_derivative_ne_zero
import Theorems.hex_b6.hex_2e.Thm_HenselianLocalRing_exists_algHom_lift_of_isSmoothAt
import Theorems.hex_e2.hex_04.Thm_LinearIndependent_exists_det_submatrix_ne_zero
import Theorems.hex_3f.hex_d2.Thm_Module_Flat_exists_fg_subalgebra_flat_tensorProduct
import Theorems.hex_a5.hex_a9.Thm_Module_Flat_isOpen_setOf_flat_localization_atPrime
import Theorems.hex_7c.hex_2c.Thm_Module_Flat_of_forall_flat_quotient_pow_tensor_of_map_le_jacobson
import Theorems.hex_60.hex_8a.Thm_MvPolynomial_exists_isStandardSmooth_algHom_isUnit_det_pderiv_basis_kaehlerDifferential
import Theorems.hex_57.hex_49.Thm_MvPolynomial_isStandardSmoothOfRelativeDimension_natCard
import Theorems.hex_d8.hex_2e.Thm_MvPowerSeries_isAdicComplete_maximalIdeal
import Theorems.hex_24.hex_f7.Thm_MvPowerSeries_mem_pow_span_X_of_coeff_eq_zero
import Theorems.hex_44.hex_a0.Thm_WeilConjectures_TraceFormula_Glue_finishBase_descInclusion_isCoverDense
import Theorems.hex_85.hex_ec.Thm_WeilConjectures_TraceFormula_Glue_finishBase_isIso_higherDirectImageBaseChange_of_iso_paste
import Theorems.hex_eb.hex_2d.Thm_WeilConjectures_TraceFormula_Glue_finishBase_rawLanMate_basis_bijective
import Theorems.hex_34.hex_6c.Thm_WeilConjectures_TraceFormula_Glue_higherBC_eq_rawLanMate
set_option autoImplicit false

section

noncomputable section

set_option Elab.async false

open CategoryTheory Opposite

namespace WeilConjectures.TraceFormula.Glue

set_option maxHeartbeats 400000

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

universe u v


theorem _root_.WeilConjectures.TraceFormula.Glue.rawSheafify_isIso_of_dense_components
    {C : Type u} [Category.{v} C] {D : Type u} [Category.{v} D]
    (J : GrothendieckTopology C) (K : GrothendieckTopology D) (H : C ⥤ D)
    (hH : CoverPreserving J K H) [H.IsCoverDense K]
    [HasWeakSheafify K Ab.{max u v}] [K.WEqualsLocallyBijective Ab.{max u v}]
    {F G : Dᵒᵖ ⥤ Ab.{max u v}} (φ : F ⟶ G)
    (hφ : ∀ X : C, Function.Bijective (φ.app (op (H.obj X)))) :
    IsIso ((presheafToSheaf K Ab.{max u v}).map φ) := by
  haveI : IsIso (Functor.whiskerLeft H.op φ) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro X
    obtain ⟨X⟩ := X
    exact (ConcreteCategory.isIso_iff_bijective _).2 (hφ X)
  haveI : Presheaf.IsLocallyInjective K φ :=
    Presheaf.isLocallyInjective_of_whisker J K H φ hH
  haveI : Presheaf.IsLocallySurjective K φ :=
    Presheaf.isLocallySurjective_of_whisker J K H φ hH
  exact (K.W_iff φ).1 (K.W_of_isLocallyBijective φ)

end WeilConjectures.TraceFormula.Glue

end

end

section

noncomputable section

set_option Elab.async false

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale WeilConjectures.Etale.ProLim

namespace WeilConjectures.TraceFormula.Glue

set_option maxHeartbeats 400000

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Finite k] {Y : Scheme.{0}}
  (c : Y ⟶ Spec (.of k)) [IsAffine Y]


theorem _root_.WeilConjectures.TraceFormula.Glue.finishBase_sheafify_isIso_of_descB
    {F G : ((WeilConjectures.Etale.geom c).Etale)ᵒᵖ ⥤ Ab.{1}} (φ : F ⟶ G)
    (hφ : ∀ (U : (WeilConjectures.Etale.geom c).Etale), U ∈ WeilConjectures.Etale.ProLim.descB (WeilConjectures.TraceFormula.Glue.finishBase_geometricCone c) →
      Function.Bijective (φ.app (op U))) :
    IsIso ((presheafToSheaf (Scheme.smallEtaleTopology (WeilConjectures.Etale.geom c)) Ab.{1}).map φ) := by
  let H := WeilConjectures.TraceFormula.Glue.finishBase_descInclusion c
  let K := Scheme.smallEtaleTopology (WeilConjectures.Etale.geom c)
  letI : H.IsCoverDense K := WeilConjectures.TraceFormula.Glue.finishBase_descInclusion_isCoverDense c
  let J := H.inducedTopology K
  have hH : CoverPreserving J K H := Functor.IsDenseSubsite.coverPreserving J K H
  apply WeilConjectures.TraceFormula.Glue.rawSheafify_isIso_of_dense_components J K H hH φ
  intro Z
  exact hφ Z.obj Z.property

end WeilConjectures.TraceFormula.Glue

end

end

section

noncomputable section

set_option Elab.async false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.TraceFormula.Glue

set_option maxHeartbeats 400000

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false


theorem _root_.WeilConjectures.TraceFormula.Glue.finishBase_higherBC_isIso_of_edges
    {A B A' B' : Scheme.{0}} {f : A ⟶ B} {b : A' ⟶ B'}
    {p p' : A' ⟶ A} {q q' : B' ⟶ B}
    (H : IsPullback p b f q) (H' : IsPullback p' b f q')
    (hp : p = p') (hq : q = q')
    (n : ℕ) (G : FiniteFields.Etale.SmallEtaleAbelianSheaf A)
    (h : IsIso (WeilConjectures.Etale.higherDirectImageBaseChange H' n G)) :
    IsIso (WeilConjectures.Etale.higherDirectImageBaseChange H n G) := by
  subst p'
  subst q'
  exact h

end WeilConjectures.TraceFormula.Glue

end

end

section

noncomputable section

set_option Elab.async false

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale WeilConjectures.Etale.ProLim

namespace WeilConjectures.TraceFormula.Glue

set_option maxHeartbeats 400000

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Finite k] {X Y : Scheme.{0}}
  (c : Y ⟶ Spec (.of k)) [IsAffine Y] (g : X ⟶ Y) [IsProper g]


theorem _root_.WeilConjectures.TraceFormula.Glue.finishBase_sheafified_rawLanMate_isIso (q : ℕ) (G : FiniteFields.Etale.SmallEtaleAbelianSheaf X) :
    IsIso ((presheafToSheaf (Scheme.smallEtaleTopology (WeilConjectures.Etale.geom c)) Ab.{1}).map
      (WeilConjectures.TraceFormula.Glue.rawLan_relHMate (IsPullback.of_hasPullback g (pullback.fst c (WeilConjectures.Etale.toBase k))) q G)) := by
  apply WeilConjectures.TraceFormula.Glue.finishBase_sheafify_isIso_of_descB c
  intro U hU
  obtain ⟨i, V, ⟨hcompact, hqs⟩, rfl⟩ := hU
  letI : CompactSpace V.left := hcompact
  letI : QuasiSeparatedSpace V.left := hqs
  exact WeilConjectures.TraceFormula.Glue.finishBase_rawLanMate_basis_bijective c g i V q G


theorem _root_.WeilConjectures.TraceFormula.Glue.finishBase_totalSquare_higherBC_isIso (q : ℕ) (G : FiniteFields.Etale.SmallEtaleAbelianSheaf X) :
    IsIso (WeilConjectures.Etale.higherDirectImageBaseChange
      (IsPullback.of_hasPullback g (pullback.fst c (WeilConjectures.Etale.toBase k))) q G) := by
  letI := WeilConjectures.TraceFormula.Glue.finishBase_sheafified_rawLanMate_isIso c g q G
  rw [WeilConjectures.TraceFormula.Glue.higherBC_eq_rawLanMate]
  infer_instance

end WeilConjectures.TraceFormula.Glue

end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale WeilConjectures.Etale.ProLim

namespace WeilConjectures.TraceFormula.Glue

variable {k : Type} [Field k] [Finite k] {X Y : Scheme.{0}}
  (c : Y ⟶ Spec (.of k)) (g : X ⟶ Y)


theorem _root_.WeilConjectures.TraceFormula.Glue.finishBase_totalGeomIso_fst :
    (WeilConjectures.TraceFormula.Glue.finishBase_totalGeomIso c g).hom ≫ pullback.fst g (pullback.fst c (WeilConjectures.Etale.toBase k)) =
      pullback.fst (g ≫ c) (WeilConjectures.Etale.toBase k) :=
  (WeilConjectures.TraceFormula.Glue.finishBase_geom_isPullback c g).isoPullback_hom_fst


theorem _root_.WeilConjectures.TraceFormula.Glue.finishBase_totalGeomIso_snd :
    (WeilConjectures.TraceFormula.Glue.finishBase_totalGeomIso c g).hom ≫ pullback.snd g (pullback.fst c (WeilConjectures.Etale.toBase k)) =
      WeilConjectures.TraceFormula.Glue.pushGeomMap c g :=
  (WeilConjectures.TraceFormula.Glue.finishBase_geom_isPullback c g).isoPullback_hom_snd

end WeilConjectures.TraceFormula.Glue

end

end

section

noncomputable section

set_option Elab.async false

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.TraceFormula.Glue

set_option maxHeartbeats 400000

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Finite k] {X Y : Scheme.{0}}
  (c : Y ⟶ Spec (.of k)) [IsAffine Y] (g : X ⟶ Y) [IsProper g]

theorem _root_.solution (q : ℕ) (G : FiniteFields.Etale.SmallEtaleAbelianSheaf X) :
    IsIso (WeilConjectures.Etale.higherDirectImageBaseChange (WeilConjectures.TraceFormula.Glue.finishBase_geom_isPullback c g) q G) := by
  let e := WeilConjectures.TraceFormula.Glue.finishBase_totalGeomIso c g
  have hP : e.symm.hom ≫ pullback.fst (g ≫ c) (WeilConjectures.Etale.toBase k) =
      pullback.fst g (pullback.fst c (WeilConjectures.Etale.toBase k)) := by
    change e.inv ≫ pullback.fst (g ≫ c) (WeilConjectures.Etale.toBase k) = _
    rw [← WeilConjectures.TraceFormula.Glue.finishBase_totalGeomIso_fst c g, ← Category.assoc,
      Iso.inv_hom_id, Category.id_comp]
  have hb : e.symm.hom ≫ WeilConjectures.TraceFormula.Glue.pushGeomMap c g =
      pullback.snd g (pullback.fst c (WeilConjectures.Etale.toBase k)) := by
    change e.inv ≫ WeilConjectures.TraceFormula.Glue.pushGeomMap c g = _
    rw [← WeilConjectures.TraceFormula.Glue.finishBase_totalGeomIso_snd c g, ← Category.assoc,
      Iso.inv_hom_id, Category.id_comp]
  have hcomm : e.symm.hom ≫ WeilConjectures.TraceFormula.Glue.pushGeomMap c g =
      pullback.snd g (pullback.fst c (WeilConjectures.Etale.toBase k)) ≫ (Iso.refl (WeilConjectures.Etale.geom c)).hom := by
    change e.symm.hom ≫ WeilConjectures.TraceFormula.Glue.pushGeomMap c g = _ ≫ 𝟙 _
    rw [Category.comp_id]
    exact hb
  have hp : (Iso.refl (WeilConjectures.Etale.geom c)).hom ≫ pullback.fst c (WeilConjectures.Etale.toBase k) =
      pullback.fst c (WeilConjectures.Etale.toBase k) := Category.id_comp _
  have hpasted : IsIso (WeilConjectures.Etale.higherDirectImageBaseChange
      ((IsPullback.of_horiz_isIso ⟨hcomm⟩).paste_horiz
        (WeilConjectures.TraceFormula.Glue.finishBase_geom_isPullback c g)) q G) :=
    WeilConjectures.TraceFormula.Glue.finishBase_higherBC_isIso_of_edges
      ((IsPullback.of_horiz_isIso ⟨hcomm⟩).paste_horiz (WeilConjectures.TraceFormula.Glue.finishBase_geom_isPullback c g))
      (IsPullback.of_hasPullback g (pullback.fst c (WeilConjectures.Etale.toBase k))) hP hp q G
      (WeilConjectures.TraceFormula.Glue.finishBase_totalSquare_higherBC_isIso c g q G)
  exact WeilConjectures.TraceFormula.Glue.finishBase_isIso_higherDirectImageBaseChange_of_iso_paste
    (WeilConjectures.TraceFormula.Glue.finishBase_geom_isPullback c g) (Iso.refl (WeilConjectures.Etale.geom c)) e.symm hcomm q G hpasted

end WeilConjectures.TraceFormula.Glue

end

end
