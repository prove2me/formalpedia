-- Prove2me | solution 1 for AddCommGrpCat.surjective_limMap
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-26T19:37:13.655835+00:00
-- url     : https://prove2.me/submissions/39da2b0e-9027-4122-a2c2-ee1ad4fc075b

import Mathlib
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Category.AlgCat.Basic
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.CommAlgCat.FiniteType
import Mathlib.Algebra.Category.CommAlgCat.Monoidal
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Ring.FinitePresentation
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
import Mathlib.Algebra.GroupWithZero.Pi
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Ring.Fin
import Mathlib.Algebra.Ring.Pi
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.AffineTransitionLimit
import Mathlib.AlgebraicGeometry.Cover.MorphismProperty
import Mathlib.AlgebraicGeometry.Cover.QuasiCompact
import Mathlib.AlgebraicGeometry.Cover.Sigma
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Sites.AffineEtale
import Mathlib.AlgebraicGeometry.Sites.BigZariski
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.AlgebraicGeometry.Sites.MorphismProperty
import Mathlib.AlgebraicGeometry.Sites.Pretopology
import Mathlib.AlgebraicGeometry.Sites.Small
import Mathlib.AlgebraicGeometry.StructureSheaf
import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
import Mathlib.AlgebraicTopology.ExtraDegeneracy
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
import Mathlib.CategoryTheory.Adjunction.Opposites
import Mathlib.CategoryTheory.Adjunction.Whiskering
import Mathlib.CategoryTheory.Comma.Arrow
import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Mathlib.CategoryTheory.Extensive
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Filtered.Connected
import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.Comma
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Filtered
import Mathlib.CategoryTheory.Limits.Cones
import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import Mathlib.CategoryTheory.Limits.FilteredColimitCommutesProduct
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.Indization.Category
import Mathlib.CategoryTheory.Limits.Lattice
import Mathlib.CategoryTheory.Limits.MonoCoprod
import Mathlib.CategoryTheory.Limits.MorphismProperty
import Mathlib.CategoryTheory.Limits.Presentation
import Mathlib.CategoryTheory.Limits.Preserves.Filtered
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Limits.Preserves.Limits
import Mathlib.CategoryTheory.Limits.Preserves.Over
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Multiequalizer
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Over
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
import Mathlib.CategoryTheory.Limits.Preserves.Ulift
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Limits.Shapes.DisjointCoproduct
import Mathlib.CategoryTheory.Limits.Shapes.FiniteLimits
import Mathlib.CategoryTheory.Limits.Shapes.FiniteMultiequalizer
import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Products
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
import Mathlib.CategoryTheory.Limits.Types.ColimitTypeFiltered
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.CategoryTheory.Monoidal.Limits.Preserves
import Mathlib.CategoryTheory.MorphismProperty.Basic
import Mathlib.CategoryTheory.MorphismProperty.Comma
import Mathlib.CategoryTheory.MorphismProperty.Composition
import Mathlib.CategoryTheory.MorphismProperty.Ind
import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.CategoryTheory.MorphismProperty.OfObjectProperty
import Mathlib.CategoryTheory.NatIso
import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
import Mathlib.CategoryTheory.ObjectProperty.Ind
import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import Mathlib.CategoryTheory.Presentable.Basic
import Mathlib.CategoryTheory.Presentable.Finite
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.CategoryTheory.Sites.Continuous
import Mathlib.CategoryTheory.Sites.CoproductSheafCondition
import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic
import Mathlib.CategoryTheory.Sites.EffectiveEpimorphic
import Mathlib.CategoryTheory.Sites.EpiMono
import Mathlib.CategoryTheory.Sites.Finite
import Mathlib.CategoryTheory.Sites.Grothendieck
import Mathlib.CategoryTheory.Sites.Hypercover.Saturate
import Mathlib.CategoryTheory.Sites.Hypercover.SheafOfTypes
import Mathlib.CategoryTheory.Sites.Hypercover.Zero
import Mathlib.CategoryTheory.Sites.IsSheafFor
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.CategoryTheory.Sites.MorphismProperty
import Mathlib.CategoryTheory.Sites.Precoverage.Generates
import Mathlib.CategoryTheory.Sites.Precoverage.Subsheaf
import Mathlib.CategoryTheory.Sites.Preserves
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.CategoryTheory.Sites.SheafOfTypes
import Mathlib.CategoryTheory.Sites.Sheafification
import Mathlib.CategoryTheory.Sites.Sieves
import Mathlib.CategoryTheory.Sites.Subcanonical
import Mathlib.CategoryTheory.WithTerminal.Cone
import Mathlib.CategoryTheory.WithTerminal.Lemmas
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Set.Card
import Mathlib.FieldTheory.Extension
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.Logic.Function.Basic
import Mathlib.Order.BooleanAlgebra.Set
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Finite
import Mathlib.RingTheory.Etale.Pi
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Flat.CategoryTheory
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.GoingDown
import Mathlib.RingTheory.Ideal.Pure
import Mathlib.RingTheory.Idempotents
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.RingTheory.LocalIso
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Defs
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
import Mathlib.RingTheory.PolynomialAlgebra
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Mathlib.RingTheory.RingHom.FinitePresentation
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.RingHom.OpenImmersion
import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.RingHom.Surjective
import Mathlib.RingTheory.RingHomProperties
import Mathlib.RingTheory.Smooth.NoetherianDescent
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
import Mathlib.RingTheory.Spectrum.Maximal.Localization
import Mathlib.RingTheory.Spectrum.Prime.RingHom
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.Unramified.LocalRing
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.Tactic.Algebraize
import Mathlib.Tactic.DepRewrite
import Mathlib.Topology.Category.Profinite.Basic
import Mathlib.Topology.Category.Stonean.Basic
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.Category.TopCat.Limits.Basic
import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Constructions
import Mathlib.Topology.DiscreteQuotient
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Inseparable
import Mathlib.Topology.JacobsonSpace
import Mathlib.Topology.LocallyConstant.Algebra
import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.QuasiSeparated
import Mathlib.Topology.Separation.Basic
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Separation.Profinite
import Mathlib.Topology.Sets.CompactOpenCovered
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Sober
import Mathlib.Topology.Spectral.Basic
import Mathlib.Topology.Spectral.ConstructibleTopology
import Mathlib.Topology.Spectral.Hom
import Mathlib.Topology.Spectral.Prespectral
import Definitions.hex_85.hex_b2.Def_ProEtale_Comparator_Definitions
import Definitions.hex_11.hex_bd.Def_ProEtale_Comparator_Lib
import Definitions.hex_43.hex_d3.Def_ProEtale_Algebra_Bijective
import Definitions.hex_0d.hex_9c.Def_ProEtale_Algebra_Contraction_Covers
import Definitions.hex_d7.hex_04.Def_ProEtale_Algebra_Etale
import Definitions.hex_ad.hex_20.Def_ProEtale_Algebra_Etale_Lib
import Definitions.hex_20.hex_66.Def_ProEtale_Algebra_FaithfullyFlat
import Definitions.hex_9c.hex_89.Def_ProEtale_Algebra_FaithfullyFlat_Lib
import Definitions.hex_96.hex_6f.Def_ProEtale_Algebra_HenselianLocalRing
import Definitions.hex_da.hex_28.Def_ProEtale_Algebra_IdentifiesLocalRings
import Definitions.hex_21.hex_42.Def_ProEtale_Algebra_Ind
import Definitions.hex_cb.hex_bd.Def_ProEtale_Algebra_IndBijectiveOnStalks
import Definitions.hex_e1.hex_39.Def_ProEtale_Algebra_IndEtale
import Definitions.hex_7c.hex_86.Def_ProEtale_Algebra_IndEtale_Lib
import Definitions.hex_c9.hex_bc.Def_ProEtale_Algebra_IndWeaklyEtale
import Definitions.hex_09.hex_d5.Def_ProEtale_Algebra_IndWeaklyEtale_Lib
import Definitions.hex_0f.hex_c9.Def_ProEtale_Algebra_IndZariski
import Definitions.hex_2c.hex_68.Def_ProEtale_Algebra_IntegralLocal
import Definitions.hex_3d.hex_74.Def_ProEtale_Algebra_LocalIso
import Definitions.hex_2f.hex_a5.Def_ProEtale_Algebra_LocalizationColimit
import Definitions.hex_69.hex_b0.Def_ProEtale_Algebra_ProEtaleContraction
import Definitions.hex_3f.hex_e3.Def_ProEtale_Algebra_PullbackProfinite
import Definitions.hex_bf.hex_f6.Def_ProEtale_Algebra_RetractionsStrictlyHenselian
import Definitions.hex_6f.hex_92.Def_ProEtale_Algebra_StalkAlgebraic
import Definitions.hex_be.hex_f1.Def_ProEtale_Algebra_StalkIso
import Definitions.hex_03.hex_2f.Def_ProEtale_Algebra_WContractible
import Definitions.hex_6a.hex_e5.Def_ProEtale_Algebra_WContractible_Lib
import Definitions.hex_1e.hex_7e.Def_ProEtale_Algebra_WLocal
import Definitions.hex_82.hex_84.Def_ProEtale_Algebra_WLocal_Lib
import Definitions.hex_46.hex_93.Def_ProEtale_Algebra_WLocalization_Basic
import Definitions.hex_c8.hex_77.Def_ProEtale_Algebra_WLocalization_Ideal
import Definitions.hex_a3.hex_aa.Def_ProEtale_Algebra_WStrictLocalization
import Definitions.hex_ac.hex_ec.Def_ProEtale_Algebra_WeakDimension
import Definitions.hex_f0.hex_6b.Def_ProEtale_Algebra_WeaklyEtale
import Definitions.hex_29.hex_dd.Def_ProEtale_Algebra_WeaklyEtale_Lib
import Definitions.hex_66.hex_0a.Def_ProEtale_Algebra_WeaklyEtaleField
import Definitions.hex_76.hex_8a.Def_ProEtale_Algebra_WeaklyEtaleIndEtale
import Definitions.hex_ba.hex_ea.Def_ProEtale_FiniteFields_Etale_AlgebraicHenselization
import Definitions.hex_ca.hex_ae.Def_ProEtale_FiniteFields_Etale_IndEtale
import Definitions.hex_a2.hex_ae.Def_ProEtale_FiniteFields_Etale_IndEtaleStructural
import Definitions.hex_4d.hex_1b.Def_ProEtale_FromPi1_Etale
import Definitions.hex_37.hex_a0.Def_ProEtale_Mathlib_Algebra_Algebra_Pi
import Definitions.hex_2a.hex_20.Def_ProEtale_Mathlib_Algebra_Category_AlgCat_FilteredColimits
import Definitions.hex_73.hex_35.Def_ProEtale_Mathlib_Algebra_Category_CommAlgCat_Limits
import Definitions.hex_41.hex_4f.Def_ProEtale_Mathlib_Algebra_Category_CommAlgCat_Limits_Lib
import Definitions.hex_f0.hex_e6.Def_ProEtale_Mathlib_Algebra_GroupWithZero_NonZeroDivisors
import Definitions.hex_f5.hex_8b.Def_ProEtale_Mathlib_Algebra_Homology_ShortComplex_Exact
import Definitions.hex_ac.hex_3f.Def_ProEtale_Mathlib_AlgebraicGeometry_AffineTransitionLimit
import Definitions.hex_7f.hex_88.Def_ProEtale_Mathlib_AlgebraicGeometry_Cover_MorphismProperty
import Definitions.hex_b0.hex_4f.Def_ProEtale_Mathlib_AlgebraicGeometry_Extensive
import Definitions.hex_35.hex_6b.Def_ProEtale_Mathlib_AlgebraicGeometry_Morphisms_UnderlyingMap
import Definitions.hex_b5.hex_8e.Def_ProEtale_Mathlib_AlgebraicGeometry_Sites_AffineEtale
import Definitions.hex_6d.hex_18.Def_ProEtale_Mathlib_AlgebraicGeometry_Sites_AffineRefinement
import Definitions.hex_6e.hex_d2.Def_ProEtale_Mathlib_AlgebraicGeometry_Sites_Small
import Definitions.hex_04.hex_69.Def_ProEtale_Mathlib_CategoryTheory_Abelian_SequentialSystem
import Definitions.hex_46.hex_88.Def_ProEtale_Mathlib_CategoryTheory_Abelian_SequentialSystem_Lib
import Definitions.hex_0f.hex_35.Def_ProEtale_Mathlib_CategoryTheory_Comma_ArrowRefinement
import Definitions.hex_f3.hex_79.Def_ProEtale_Mathlib_CategoryTheory_Comma_StructuredArrow_Basic
import Definitions.hex_30.hex_dd.Def_ProEtale_Mathlib_CategoryTheory_Limits_Comma
import Definitions.hex_ba.hex_1a.Def_ProEtale_Mathlib_CategoryTheory_Limits_FilteredColimitCommutesProduct
import Definitions.hex_5b.hex_6c.Def_ProEtale_Mathlib_CategoryTheory_Limits_MorphismProperty
import Definitions.hex_cb.hex_5d.Def_ProEtale_Mathlib_CategoryTheory_Limits_Preserves_Shapes_Zero
import Definitions.hex_2e.hex_13.Def_ProEtale_Mathlib_CategoryTheory_Limits_Shapes_FiniteLimits
import Definitions.hex_39.hex_e4.Def_ProEtale_Mathlib_CategoryTheory_Limits_Shapes_WidePullbacks
import Definitions.hex_68.hex_68.Def_ProEtale_Mathlib_CategoryTheory_MorphismProperty_Basic
import Definitions.hex_3a.hex_85.Def_ProEtale_Mathlib_CategoryTheory_MorphismProperty_Comma
import Definitions.hex_b0.hex_ed.Def_ProEtale_Mathlib_CategoryTheory_MorphismProperty_Comma_Lib
import Definitions.hex_dc.hex_f5.Def_ProEtale_Mathlib_CategoryTheory_MorphismProperty_Composition
import Definitions.hex_16.hex_4b.Def_ProEtale_Mathlib_CategoryTheory_MorphismProperty_Ind
import Definitions.hex_89.hex_35.Def_ProEtale_Mathlib_CategoryTheory_MorphismProperty_Ind_Lib
import Definitions.hex_6d.hex_ce.Def_ProEtale_Mathlib_CategoryTheory_MorphismProperty_IndSpreads
import Definitions.hex_83.hex_79.Def_ProEtale_Mathlib_CategoryTheory_MorphismProperty_Limits
import Definitions.hex_ee.hex_9a.Def_ProEtale_Mathlib_CategoryTheory_MorphismProperty_OfObjectProperty
import Definitions.hex_8e.hex_08.Def_ProEtale_Mathlib_CategoryTheory_MorphismProperty_OfObjectProperty_Lib
import Definitions.hex_9f.hex_2b.Def_ProEtale_Mathlib_CategoryTheory_ObjectProperty_FiniteProducts
import Definitions.hex_cf.hex_fa.Def_ProEtale_Mathlib_CategoryTheory_Sites_DenseSubsite_Basic
import Definitions.hex_37.hex_8b.Def_ProEtale_Mathlib_CategoryTheory_Sites_Finite
import Definitions.hex_db.hex_a0.Def_ProEtale_Mathlib_CategoryTheory_Sites_Grothendieck
import Definitions.hex_ef.hex_cb.Def_ProEtale_Mathlib_CategoryTheory_Sites_MorphismProperty
import Definitions.hex_44.hex_aa.Def_ProEtale_Mathlib_CategoryTheory_Sites_Pullback
import Definitions.hex_39.hex_ae.Def_ProEtale_Mathlib_CategoryTheory_Sites_SheafCohomology_CechResolution
import Definitions.hex_a2.hex_d6.Def_ProEtale_Mathlib_CategoryTheory_Sites_SheafCohomology_FreeAbelianSheaf
import Definitions.hex_1a.hex_c4.Def_ProEtale_Mathlib_CategoryTheory_Sites_SheafCohomology_LocallyVanish
import Definitions.hex_6f.hex_fb.Def_ProEtale_Mathlib_CategoryTheory_Sites_Sheafification
import Definitions.hex_cf.hex_e3.Def_ProEtale_Mathlib_CategoryTheory_Sites_Sieves
import Definitions.hex_4c.hex_f8.Def_ProEtale_Mathlib_FieldTheory_IsSepClosed
import Definitions.hex_91.hex_c5.Def_ProEtale_Mathlib_Logic_Function_Basic
import Definitions.hex_58.hex_7f.Def_ProEtale_Mathlib_Order_BooleanAlgebra_Set
import Definitions.hex_c3.hex_5c.Def_ProEtale_Mathlib_RingTheory_Etale_Field
import Definitions.hex_ee.hex_9a.Def_ProEtale_Mathlib_RingTheory_Etale_Henselian
import Definitions.hex_b7.hex_54.Def_ProEtale_Mathlib_RingTheory_Etale_Prod
import Definitions.hex_12.hex_15.Def_ProEtale_Mathlib_RingTheory_Flat_FaithfullyFlat_Basic
import Definitions.hex_cb.hex_eb.Def_ProEtale_Mathlib_RingTheory_Henselian
import Definitions.hex_ed.hex_53.Def_ProEtale_Mathlib_RingTheory_Henselian_Lib
import Definitions.hex_79.hex_93.Def_ProEtale_Mathlib_RingTheory_Ideal_GoingDown
import Definitions.hex_c3.hex_f3.Def_ProEtale_Mathlib_RingTheory_Ideal_Pure
import Definitions.hex_15.hex_c6.Def_ProEtale_Mathlib_RingTheory_Idempotents
import Definitions.hex_38.hex_1c.Def_ProEtale_Mathlib_RingTheory_IntegralClosure_IntegrallyClosed
import Definitions.hex_8e.hex_18.Def_ProEtale_Mathlib_RingTheory_LocalRing_RingHom_Basic
import Definitions.hex_79.hex_94.Def_ProEtale_Mathlib_RingTheory_Localization_Pi
import Definitions.hex_38.hex_b1.Def_ProEtale_Mathlib_RingTheory_RingHom_Etale
import Definitions.hex_24.hex_bc.Def_ProEtale_Mathlib_RingTheory_Spectrum_Prime_Localization
import Definitions.hex_18.hex_6d.Def_ProEtale_Mathlib_RingTheory_Spectrum_Prime_RingHom
import Definitions.hex_06.hex_59.Def_ProEtale_Mathlib_RingTheory_Spectrum_Prime_Topology
import Definitions.hex_7b.hex_c4.Def_ProEtale_Mathlib_RingTheory_TensorProduct_Maps
import Definitions.hex_6a.hex_87.Def_ProEtale_Mathlib_RingTheory_WeaklyEtale_Localization
import Definitions.hex_84.hex_0f.Def_ProEtale_Mathlib_Topology_Category_TopCat_Limits_Pullbacks
import Definitions.hex_87.hex_41.Def_ProEtale_Mathlib_Topology_Connected_TotallyDisconnected
import Definitions.hex_90.hex_e5.Def_ProEtale_Mathlib_Topology_Constructions
import Definitions.hex_fd.hex_10.Def_ProEtale_Mathlib_Topology_Inseparable
import Definitions.hex_0f.hex_74.Def_ProEtale_Mathlib_Topology_JacobsonSpace
import Definitions.hex_59.hex_f3.Def_ProEtale_Mathlib_Topology_QuasiSeparated
import Definitions.hex_8b.hex_8d.Def_ProEtale_Mathlib_Topology_Separation_Basic
import Definitions.hex_e0.hex_8f.Def_ProEtale_Mathlib_Topology_Separation_Hausdorff
import Definitions.hex_d0.hex_68.Def_ProEtale_Mathlib_Topology_Sober
import Definitions.hex_f1.hex_d4.Def_ProEtale_Mathlib_Topology_Spectral_Basic
import Definitions.hex_ea.hex_25.Def_ProEtale_Mathlib_Topology_Spectral_ConstructibleTopology
import Definitions.hex_bb.hex_fc.Def_ProEtale_Mathlib_Topology_Spectral_Prespectral
import Definitions.hex_84.hex_41.Def_ProEtale_Morphisms_ProAffineEtale
import Definitions.hex_03.hex_ec.Def_ProEtale_Morphisms_ProAffineEtale_Lib
import Definitions.hex_d0.hex_64.Def_ProEtale_Morphisms_WeaklyEtale
import Definitions.hex_bb.hex_20.Def_ProEtale_Morphisms_WeaklyEtale_Lib
import Definitions.hex_dc.hex_31.Def_ProEtale_Pro_Basic
import Definitions.hex_5e.hex_c5.Def_ProEtale_Pro_Basic_Lib
import Definitions.hex_a2.hex_c0.Def_ProEtale_Pro_Generating
import Definitions.hex_f0.hex_17.Def_ProEtale_Pro_PresheafColimit
import Definitions.hex_b0.hex_98.Def_ProEtale_Topology_Coherent_Affine
import Definitions.hex_17.hex_51.Def_ProEtale_Topology_Coherent_Etale
import Definitions.hex_7f.hex_c1.Def_ProEtale_Topology_Comparison_Acyclicity
import Definitions.hex_a3.hex_46.Def_ProEtale_Topology_Comparison_Affine
import Definitions.hex_e6.hex_b4.Def_ProEtale_Topology_Comparison_Affine_Lib
import Definitions.hex_a0.hex_ee.Def_ProEtale_Topology_Comparison_CechColimit
import Definitions.hex_5d.hex_35.Def_ProEtale_Topology_Comparison_FreeSheaf
import Definitions.hex_74.hex_da.Def_ProEtale_Topology_Comparison_RepleteExact
import Definitions.hex_aa.hex_62.Def_ProEtale_Topology_Comparison_SectionsColimit
import Definitions.hex_e2.hex_6f.Def_ProEtale_Topology_Comparison_WeaklyContractible
import Definitions.hex_56.hex_10.Def_ProEtale_Topology_Flat_QuasiCompactCover
import Definitions.hex_20.hex_a4.Def_ProEtale_Topology_LocalProperties
import Definitions.hex_e3.hex_1d.Def_ProEtale_Topology_Preliminaries_Profinite
import Definitions.hex_3c.hex_57.Def_ProEtale_Topology_Preliminaries_Pullback
import Definitions.hex_e9.hex_55.Def_ProEtale_Topology_Proetale_Basic
import Definitions.hex_cf.hex_f4.Def_ProEtale_Topology_Proetale_Sheafification
import Definitions.hex_ba.hex_fd.Def_ProEtale_Topology_Proetale_Sheafification_Lib
import Definitions.hex_10.hex_0b.Def_ProEtale_Topology_SpectralSpace_ConnectedComponent
import Definitions.hex_bb.hex_2f.Def_ProEtale_Topology_SpectralSpace_Constructible
import Definitions.hex_ea.hex_5d.Def_ProEtale_Topology_SpectralSpace_WLocal_Basic
import Definitions.hex_05.hex_dd.Def_ProEtale_Topology_SpectralSpace_WLocal_Basic_Lib
import Definitions.hex_5c.hex_a4.Def_ProEtale_Topology_SpectralSpace_WLocal_ClosedPoints
import Definitions.hex_92.hex_93.Def_ProEtale_Topology_SpectralSpace_WLocal_ConnectedComponents
import Definitions.hex_0c.hex_59.Def_ProEtale_Topology_SpectralSpace_WLocal_Pullback
import Definitions.hex_40.hex_3c.Def_ProEtale_Topology_Comparison_RepleteExact_Lib

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option relaxedAutoImplicit false

/-!
# Exactness of sequential limits of pro-étale abelian sheaves

The topos of pro-étale sheaves on a scheme is replete: it has enough weakly contractible
objects (`Proetale.Topology.Comparison.WeaklyContractible`). We deduce the two exactness
statements needed for the comparison of continuous étale cohomology with pro-étale
cohomology (BS, Propositions 3.1.9 and 3.1.10; blueprint `prop:replete-products-exact`
and `prop:lim-exact-replete`):

- `AlgebraicGeometry.Scheme.ProEt.epi_piMap`: products of epimorphisms of abelian
  pro-étale sheaves are epimorphisms.
- `AlgebraicGeometry.Scheme.ProEt.shortExact_limMap`: the limit of a levelwise short
  exact sequence of inverse systems of abelian pro-étale sheaves is short exact, provided
  the first system has epimorphic transition maps (Mittag-Leffler).
- `AlgebraicGeometry.Scheme.ProEt.shortExact_telescope`: for an inverse system `G` with
  epimorphic transition maps, the Milnor sequence
  `0 → lim G → ∏ Gₙ → ∏ Gₙ → 0` (with second map `1 - shift`) is short exact.

All proofs proceed by evaluating on weakly contractible objects of the affine pro-étale
site, where the corresponding statements for abelian groups are elementary.
-/

universe w w' u

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry
namespace Scheme
namespace ProEt

variable {S : Scheme.{u}}


section Ab

/-! ### Elementary statements for abelian groups -/


/-- Mittag-Leffler for `ℕᵒᵖ`-indexed systems of abelian groups, kernel-free formulation:
if `τ : F ⟶ G` is levelwise surjective and the transition maps of `F` are surjective on
the kernels of `τ`, then `limMap τ` is surjective. -/
lemma _root_.AddCommGrpCat.surjective_limMap
    {F G : ℕᵒᵖ ⥤ AddCommGrpCat.{w}} (τ : F ⟶ G)
    (hsurj : ∀ k, Function.Surjective (ConcreteCategory.hom (τ.app k)))
    (hker : ∀ (n : ℕ) (x : F.obj (op n)), ConcreteCategory.hom (τ.app (op n)) x = 0 →
      ∃ y : F.obj (op (n + 1)), ConcreteCategory.hom (τ.app (op (n + 1))) y = 0 ∧
        ConcreteCategory.hom (SequentialSystem.transition F n) y = x) :
    Function.Surjective (ConcreteCategory.hom (limMap τ)) := by
  -- Identify elements of `limit F` and `limit G` with compatible sequences via
  -- `Types.limitEquivSections` and `isLimitOfPreserves (CategoryTheory.forget AddCommGrpCat)`.
  -- Given a compatible sequence `(yₙ)` in `G`, construct `(xₙ)` in `F` by recursion:
  -- `x₀` is any `τ`-preimage of `y₀`; given `xₙ` with `τ xₙ = yₙ`, choose any preimage
  -- `z` of `yₙ₊₁`, observe `τ (xₙ - transition z) = 0` (compatibility of `(yₙ)` and
  -- naturality of `τ`), apply `hker` to obtain `w` with `τ w = 0` and
  -- `transition w = xₙ - transition z`, and set `xₙ₊₁ := z + w`.
  intro t
  let y : ∀ n : ℕ, ToType (G.obj (op n)) :=
    fun n ↦ ConcreteCategory.hom (limit.π G (op n)) t
  have hyc : ∀ n, ConcreteCategory.hom (SequentialSystem.transition G n) (y (n + 1)) =
      y n := by
    intro n
    have h1 := ConcreteCategory.congr_hom (limit.w G (homOfLE (Nat.le_succ n)).op) t
    exact (ConcreteCategory.comp_apply _ _ _).symm.trans h1
  -- The successor step of the recursion.
  have step : ∀ (n : ℕ) (xn : ToType (F.obj (op n))),
      ConcreteCategory.hom (τ.app (op n)) xn = y n →
      ∃ xs : ToType (F.obj (op (n + 1))),
        ConcreteCategory.hom (τ.app (op (n + 1))) xs = y (n + 1) ∧
        ConcreteCategory.hom (SequentialSystem.transition F n) xs = xn := by
    intro n xn hxn
    obtain ⟨z, hz⟩ := hsurj (op (n + 1)) (y (n + 1))
    have hnatz : ConcreteCategory.hom (τ.app (op n))
        (ConcreteCategory.hom (SequentialSystem.transition F n) z) = y n :=
      calc ConcreteCategory.hom (τ.app (op n))
            (ConcreteCategory.hom (SequentialSystem.transition F n) z)
          = ConcreteCategory.hom (SequentialSystem.transition F n ≫ τ.app (op n)) z :=
            (ConcreteCategory.comp_apply _ _ _).symm
        _ = ConcreteCategory.hom (τ.app (op (n + 1)) ≫ SequentialSystem.transition G n)
              z :=
            ConcreteCategory.congr_hom (τ.naturality (homOfLE (Nat.le_succ n)).op) z
        _ = ConcreteCategory.hom (SequentialSystem.transition G n)
              (ConcreteCategory.hom (τ.app (op (n + 1))) z) :=
            ConcreteCategory.comp_apply _ _ _
        _ = ConcreteCategory.hom (SequentialSystem.transition G n) (y (n + 1)) := by
            rw [hz]
        _ = y n := hyc n
    have hker0 : ConcreteCategory.hom (τ.app (op n))
        (xn - ConcreteCategory.hom (SequentialSystem.transition F n) z) = 0 := by
      rw [map_sub, hxn, hnatz, sub_self]
    obtain ⟨w', hw0, hwt⟩ := hker n _ hker0
    refine ⟨z + w', ?_, ?_⟩
    · rw [map_add, hz, hw0, add_zero]
    · rw [map_add, hwt]
      abel
  -- Construct the compatible lifting family by recursion with choice.
  obtain ⟨x0, hx0⟩ := hsurj (op 0) (y 0)
  let x : ∀ n, {v : ToType (F.obj (op n)) // ConcreteCategory.hom (τ.app (op n)) v = y n} :=
    fun n ↦ Nat.rec ⟨x0, hx0⟩
      (fun m ih ↦ ⟨(step m ih.1 ih.2).choose, (step m ih.1 ih.2).choose_spec.1⟩) n
  have hxc : ∀ n, ConcreteCategory.hom (SequentialSystem.transition F n) (x (n + 1)).1 =
      (x n).1 :=
    fun n ↦ (step n (x n).1 (x n).2).choose_spec.2
  -- Compatibility for all `m ≤ n` follows from successive compatibility by induction.
  have hxall : ∀ (m n : ℕ) (h : m ≤ n),
      ConcreteCategory.hom (F.map (homOfLE h).op) (x n).1 = (x m).1 := by
    intro m n h
    induction n, h using Nat.le_induction with
    | base =>
      have h1 : (homOfLE (le_refl m)).op = 𝟙 (op m) := rfl
      calc ConcreteCategory.hom (F.map (homOfLE (le_refl m)).op) (x m).1
          = ConcreteCategory.hom (F.map (𝟙 (op m))) (x m).1 := by rw [h1]
        _ = ConcreteCategory.hom (𝟙 (F.obj (op m))) (x m).1 := by rw [F.map_id]
        _ = (x m).1 := ConcreteCategory.id_apply _
    | succ n hmn ih =>
      have hsplit : (homOfLE (le_trans hmn (Nat.le_succ n))).op =
          (homOfLE (Nat.le_succ n)).op ≫ (homOfLE hmn).op := rfl
      calc ConcreteCategory.hom (F.map (homOfLE (le_trans hmn (Nat.le_succ n))).op)
            (x (n + 1)).1
          = ConcreteCategory.hom
              (F.map ((homOfLE (Nat.le_succ n)).op ≫ (homOfLE hmn).op)) (x (n + 1)).1 := by
            rw [hsplit]
        _ = ConcreteCategory.hom
              (F.map (homOfLE (Nat.le_succ n)).op ≫ F.map (homOfLE hmn).op)
              (x (n + 1)).1 := by
            rw [Functor.map_comp]
        _ = ConcreteCategory.hom (F.map (homOfLE hmn).op)
              (ConcreteCategory.hom (SequentialSystem.transition F n) (x (n + 1)).1) :=
            ConcreteCategory.comp_apply _ _ _
        _ = ConcreteCategory.hom (F.map (homOfLE hmn).op) (x n).1 := by rw [hxc n]
        _ = (x m).1 := ih
  -- Assemble the family into an element of the limit.
  have hLF : IsLimit ((CategoryTheory.forget AddCommGrpCat.{w}).mapCone (limit.cone F)) :=
    isLimitOfPreserves (CategoryTheory.forget AddCommGrpCat.{w}) (limit.isLimit F)
  have hmemsec : (fun k : ℕᵒᵖ ↦ (x k.unop).1) ∈
      (F ⋙ CategoryTheory.forget AddCommGrpCat.{w}).sections := by
    intro k k' f
    exact hxall k'.unop k.unop (leOfHom f.unop)
  refine ⟨(Types.isLimitEquivSections hLF).symm ⟨fun k ↦ (x k.unop).1, hmemsec⟩, ?_⟩
  have hπ : ∀ k : ℕᵒᵖ, ConcreteCategory.hom (limit.π F k)
      ((Types.isLimitEquivSections hLF).symm ⟨fun k ↦ (x k.unop).1, hmemsec⟩) =
      (x k.unop).1 :=
    fun k ↦ Types.isLimitEquivSections_symm_apply hLF _ k
  refine Concrete.limit_ext _ _ _ fun k ↦ ?_
  calc ConcreteCategory.hom (limit.π G k) (ConcreteCategory.hom (limMap τ)
        ((Types.isLimitEquivSections hLF).symm ⟨fun k ↦ (x k.unop).1, hmemsec⟩))
      = ConcreteCategory.hom (limMap τ ≫ limit.π G k)
          ((Types.isLimitEquivSections hLF).symm ⟨fun k ↦ (x k.unop).1, hmemsec⟩) :=
        (ConcreteCategory.comp_apply _ _ _).symm
    _ = ConcreteCategory.hom (limit.π F k ≫ τ.app k)
          ((Types.isLimitEquivSections hLF).symm ⟨fun k ↦ (x k.unop).1, hmemsec⟩) :=
        ConcreteCategory.congr_hom (limMap_π τ k) _
    _ = ConcreteCategory.hom (τ.app k) (ConcreteCategory.hom (limit.π F k)
          ((Types.isLimitEquivSections hLF).symm ⟨fun k ↦ (x k.unop).1, hmemsec⟩)) :=
        ConcreteCategory.comp_apply _ _ _
    _ = ConcreteCategory.hom (τ.app k) (x k.unop).1 := by rw [hπ k]
    _ = y k.unop := (x k.unop).2


end Ab


end ProEt
end Scheme
end AlgebraicGeometry


theorem solution.{sol_u1} : type_of% @AddCommGrpCat.surjective_limMap.{sol_u1} := @AddCommGrpCat.surjective_limMap.{sol_u1}
