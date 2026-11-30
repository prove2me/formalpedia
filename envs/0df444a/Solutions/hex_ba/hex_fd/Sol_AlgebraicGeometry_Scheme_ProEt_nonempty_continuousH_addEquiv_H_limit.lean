-- Prove2me | solution 1 for AlgebraicGeometry.Scheme.ProEt.nonempty_continuousH_addEquiv_H_limit
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-26T19:40:51.078265+00:00
-- url     : https://prove2.me/submissions/a0f1ef15-c13a-4ce4-a1dc-fb98afd91da4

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
import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapBijective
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
import Mathlib.AlgebraicGeometry.Sites.ElladicCohomology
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
import Definitions.hex_1b.hex_14.Def_ProEtale_Mathlib_Algebra_Homology_DerivedCategory_Ext_Product
import Definitions.hex_f5.hex_8b.Def_ProEtale_Mathlib_Algebra_Homology_ShortComplex_Exact
import Definitions.hex_ac.hex_3f.Def_ProEtale_Mathlib_AlgebraicGeometry_AffineTransitionLimit
import Definitions.hex_7f.hex_88.Def_ProEtale_Mathlib_AlgebraicGeometry_Cover_MorphismProperty
import Definitions.hex_b0.hex_4f.Def_ProEtale_Mathlib_AlgebraicGeometry_Extensive
import Definitions.hex_35.hex_6b.Def_ProEtale_Mathlib_AlgebraicGeometry_Morphisms_UnderlyingMap
import Definitions.hex_b5.hex_8e.Def_ProEtale_Mathlib_AlgebraicGeometry_Sites_AffineEtale
import Definitions.hex_6d.hex_18.Def_ProEtale_Mathlib_AlgebraicGeometry_Sites_AffineRefinement
import Definitions.hex_63.hex_59.Def_ProEtale_Mathlib_AlgebraicGeometry_Sites_EtaleCohomology
import Definitions.hex_74.hex_d4.Def_ProEtale_Mathlib_AlgebraicGeometry_Sites_EtaleCohomology_Lib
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
import Definitions.hex_63.hex_5c.Def_ProEtale_Topology_Comparison_CohomologyComparison
import Definitions.hex_1f.hex_4d.Def_ProEtale_Topology_Comparison_CohomologyComparison_Lib
import Definitions.hex_44.hex_d9.Def_ProEtale_Topology_Comparison_ContinuousComparison
import Definitions.hex_5d.hex_35.Def_ProEtale_Topology_Comparison_FreeSheaf
import Definitions.hex_74.hex_da.Def_ProEtale_Topology_Comparison_RepleteExact
import Definitions.hex_40.hex_3c.Def_ProEtale_Topology_Comparison_RepleteExact_Lib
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
import Definitions.hex_d5.hex_d8.Def_ProEtale_Topology_Comparison_ContinuousComparison_Lib
import Theorems.hex_04.hex_c9.Thm_AlgebraicGeometry_Scheme_ProEt_shortExact_limMap
import Theorems.hex_95.hex_e7.Thm_AlgebraicGeometry_Scheme_ProEt_subsingleton_H_limit_of_isSplitEpi
import Theorems.hex_16.hex_05.Thm_AlgebraicGeometry_Scheme_ProEt_subsingleton_H_sheafPullback_injective
import Theorems.hex_a7.hex_4e.Thm_CategoryTheory_SequentialSystem_epi_transition_of_epi_app
import Theorems.hex_35.hex_c1.Thm_CategoryTheory_SequentialSystem_epi_transition_whisker
import Theorems.hex_12.hex_25.Thm_CategoryTheory_SequentialSystem_injective_obj_of_injective
import Theorems.hex_a9.hex_91.Thm_CategoryTheory_SequentialSystem_isSplitEpi_transition_of_injective

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option relaxedAutoImplicit false

/-!
# Comparison of continuous étale cohomology with pro-étale cohomology

Let `S` be a scheme and let `(Fₙ)ₙ` be an inverse system of abelian sheaves on the small
étale site of `S` with epimorphic transition maps. We compare the *continuous étale
cohomology* of `(Fₙ)ₙ` in the sense of Jannsen with the pro-étale cohomology of the
sheaf `lim ν^* Fₙ` on the pro-étale site (BS, Proposition 5.6.2; blueprint
`thm:comparison-continuous`).

## Definitions

- `AlgebraicGeometry.Scheme.continuousH F n`: continuous étale cohomology of the inverse
  system `F : ℕᵒᵖ ⥤ Sheaf S.smallEtaleTopology Ab`, defined as the `Ext`-group
  `Ext (Δℤ) F n` in the abelian category of inverse systems, from the constant system on
  the constant sheaf `ℤ` (blueprint `def:continuous-etale-cohomology`). Since
  `Hom(Δℤ, F) ≅ Γ(X, lim Fₙ)` (see `continuousHZeroAddEquiv`), this `Ext`-group is the
  `n`-th right derived functor of `(Fₙ)ₙ ↦ Γ(X, lim Fₙ)` in the sense of Jannsen.

## Main result

- `AlgebraicGeometry.Scheme.nonempty_continuousH_addEquiv_H_limit`:
  `H^i_cont(X, (Fₙ)) ≅ H^i(X_proét, lim ν^* Fₙ)` for systems with epimorphic transition
  maps.

The proof is by dimension shifting. Embed `F` into an injective system `I` with quotient
`Q`. Injective systems have split epimorphic transitions and injective levels
(`Proetale.Mathlib.CategoryTheory.Abelian.SequentialSystem`), so `lim ν^* Iₙ` is acyclic:
by the Milnor sequence (`ProEt.shortExact_telescope`) this reduces to acyclicity of
countable products of the sheaves `ν^* Iₙ` (`Ext.subsingleton_pi`,
`ProEt.epi_piMap`), which in turn follows from the levelwise comparison with étale
cohomology (`ProEt.mapExt_bijective_sheafPullback`). The functor `lim ν^* (-)` sends the
short exact sequence `0 → F → I → Q → 0` to a short exact sequence
(`ProEt.shortExact_limMap`, using repleteness of the pro-étale topos via weakly
contractible objects). In degree `0` the comparison map is induced by the adjunction
`const ⊣ lim` and full faithfulness of `ν^*`; in degree `1` it is constructed from the
five-term exact sequences (`Ext.oneEquivOfHomEquiv`), and in higher degrees by the
connecting isomorphisms (`Ext.connectingEquiv`) and induction applied to `Q`.
-/

universe u

open CategoryTheory Limits Opposite Abelian

namespace AlgebraicGeometry
namespace Scheme

variable (S : Scheme.{u})


namespace ProEt

variable {S}

/-! ### Degree zero -/


/-! ### Acyclicity inputs -/


/-! ### The degree-zero comparison equivalence -/

universe v₁ u₁

/-- Precomposition with an isomorphism, as an additive equivalence on hom-groups. -/
private def precompAddEquivOfIso {C : Type u₁} [Category.{v₁} C] [Preadditive C]
    {X X' W : C} (e : X ≅ X') : (X ⟶ W) ≃+ (X' ⟶ W) where
  toFun f := e.inv ≫ f
  invFun g := e.hom ≫ g
  left_inv f := Iso.hom_inv_id_assoc e f
  right_inv g := Iso.inv_hom_id_assoc e g
  map_add' _ _ := Preadditive.comp_add _ _ _ _ _ _

private lemma precompAddEquivOfIso_comp {C : Type u₁} [Category.{v₁} C] [Preadditive C]
    {X X' W W' : C} (e : X ≅ X') (f : X ⟶ W) (w : W ⟶ W') :
    precompAddEquivOfIso e (f ≫ w) = precompAddEquivOfIso e f ≫ w :=
  (Category.assoc _ _ _).symm

/-- Whiskering with the fully faithful pullback `ν^*`, as an additive equivalence on
hom-groups of inverse systems. -/
private noncomputable def whiskerAddEquiv
    (F G : ℕᵒᵖ ⥤ Sheaf S.smallEtaleTopology Ab.{u + 1}) :
    (F ⟶ G) ≃+ (F ⋙ ProEt.sheafPullback S Ab.{u + 1} ⟶
      G ⋙ ProEt.sheafPullback S Ab.{u + 1}) :=
  AddEquiv.mk'
    ((((ProEt.sheafAdjunction S Ab.{u + 1}).fullyFaithfulLOfIsIsoUnit).whiskeringRight
      ℕᵒᵖ).homEquiv)
    fun _ _ ↦ ((Functor.whiskeringRight ℕᵒᵖ (Sheaf S.smallEtaleTopology Ab.{u + 1})
      (Sheaf (ProEt.topology S) Ab.{u + 1})).obj (ProEt.sheafPullback S Ab.{u + 1})).map_add

/-- The whiskering by `ν^*` of the constant system on `ℤ_ét` is the constant system on
`ℤ_proét`. -/
private noncomputable def constUnitIso :
    (Functor.const ℕᵒᵖ).obj (etaleConstantUnit S) ⋙ ProEt.sheafPullback S Ab.{u + 1} ≅
      (Functor.const ℕᵒᵖ).obj (proetaleConstantUnit S) :=
  Functor.constComp ℕᵒᵖ (etaleConstantUnit S) (ProEt.sheafPullback S Ab.{u + 1}) ≪≫
    (Functor.const ℕᵒᵖ).mapIso
      (sheafPullbackConstantIso S (AddCommGrpCat.of (ULift.{u + 1} ℤ)))


/-- Naturality of `homEquivZero`. -/
lemma homEquivZero_naturality {F G : ℕᵒᵖ ⥤ Sheaf S.smallEtaleTopology Ab.{u + 1}}
    (τ : F ⟶ G) (φ : (Functor.const ℕᵒᵖ).obj (etaleConstantUnit S) ⟶ F) :
    homEquivZero G (φ ≫ τ) = homEquivZero F φ ≫
      limMap (Functor.whiskerRight τ (ProEt.sheafPullback S Ab.{u + 1})) := by
  -- Each of the three constituents of `homEquivZero` is natural in `F`:
  -- whiskering is functorial, precomposition commutes with postcomposition, and the
  -- adjunction hom-equivalence is natural (`Adjunction.homEquiv_naturality_right`).
  have h1 : whiskerAddEquiv ((Functor.const ℕᵒᵖ).obj (etaleConstantUnit S)) G (φ ≫ τ) =
      whiskerAddEquiv ((Functor.const ℕᵒᵖ).obj (etaleConstantUnit S)) F φ ≫
        Functor.whiskerRight τ (ProEt.sheafPullback S Ab.{u + 1}) :=
    ((Functor.whiskeringRight ℕᵒᵖ (Sheaf S.smallEtaleTopology Ab.{u + 1})
      (Sheaf (ProEt.topology S) Ab.{u + 1})).obj
        (ProEt.sheafPullback S Ab.{u + 1})).map_comp φ τ
  calc homEquivZero G (φ ≫ τ)
      = constLimAdj.homAddEquiv (proetaleConstantUnit S)
          (G ⋙ ProEt.sheafPullback S Ab.{u + 1})
          (precompAddEquivOfIso (constUnitIso (S := S))
            (whiskerAddEquiv ((Functor.const ℕᵒᵖ).obj (etaleConstantUnit S)) G
              (φ ≫ τ))) := rfl
    _ = constLimAdj.homAddEquiv (proetaleConstantUnit S)
          (G ⋙ ProEt.sheafPullback S Ab.{u + 1})
          (precompAddEquivOfIso (constUnitIso (S := S))
            (whiskerAddEquiv ((Functor.const ℕᵒᵖ).obj (etaleConstantUnit S)) F φ) ≫
              Functor.whiskerRight τ (ProEt.sheafPullback S Ab.{u + 1})) := by
        rw [h1, precompAddEquivOfIso_comp]
    _ = constLimAdj.homAddEquiv (proetaleConstantUnit S)
          (F ⋙ ProEt.sheafPullback S Ab.{u + 1})
          (precompAddEquivOfIso (constUnitIso (S := S))
            (whiskerAddEquiv ((Functor.const ℕᵒᵖ).obj (etaleConstantUnit S)) F φ)) ≫
          lim.map (Functor.whiskerRight τ (ProEt.sheafPullback S Ab.{u + 1})) :=
        constLimAdj.homEquiv_naturality_right _ _
    _ = homEquivZero F φ ≫
          limMap (Functor.whiskerRight τ (ProEt.sheafPullback S Ab.{u + 1})) := rfl

/-! ### Main theorem -/

/-- **Comparison of continuous étale and pro-étale cohomology** (BS, Proposition 5.6.2;
blueprint `thm:comparison-continuous`): for an inverse system `(Fₙ)ₙ` of abelian sheaves
on the small étale site of `S` with epimorphic transition maps, continuous étale
cohomology agrees with the pro-étale cohomology of `lim ν^* Fₙ`:
`H^i_cont(X, (Fₙ)) ≅ H^i(X_proét, lim ν^* Fₙ)`. -/
theorem nonempty_continuousH_addEquiv_H_limit
    (F : ℕᵒᵖ ⥤ Sheaf S.smallEtaleTopology Ab.{u + 1})
    (hF : ∀ n, Epi (SequentialSystem.transition F n)) (i : ℕ) :
    Nonempty (continuousH S F i ≃+
      Sheaf.H (limit (F ⋙ ProEt.sheafPullback S Ab.{u + 1})) i) := by
  -- Strong induction on `i` (over all `F` with epimorphic transitions simultaneously,
  -- as in `Sheaf.ext_free_eq_zero_of_cech` in
  -- `Proetale/Mathlib/CategoryTheory/Sites/SheafCohomology/Cartan.lean`). The proof
  -- below follows the sketch in the remaining comments.
  --
  -- **Degree 0.** `Ext.addEquiv₀.trans ((homEquivZero F).trans Ext.addEquiv₀.symm)`.
  --
  -- **Setup for positive degrees.** Let `I := Injective.under F`,
  -- `SC := ShortComplex.mk (Injective.ι F) (cokernel.π (Injective.ι F))
  -- (cokernel.condition _)` with `hSC : SC.ShortExact` (mono by `Injective.ι` instance,
  -- exact by `ShortComplex.exact_cokernel`). Write `Q := SC.X₃`.
  -- * `I` has split epimorphic transitions
  --   (`SequentialSystem.isSplitEpi_transition_of_injective`), so in particular `Q` has
  --   epimorphic transitions: `cokernel.π _` is an epimorphism in the functor category,
  --   hence levelwise (`NatTrans.epi_iff_app_epi`-style, see
  --   `Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono`), and
  --   `SequentialSystem.epi_transition_of_epi_app` applies.
  -- * `T := SC.map ((Functor.whiskeringRight ℕᵒᵖ _ _).obj (ProEt.sheafPullback S Ab.{u+1}))`
  --   is levelwise short exact: for `k : ℕᵒᵖ`,
  --   `T.map ((evaluation _ _).obj k) = SC.map ((evaluation _ _).obj k ⋙ ν^*)` up to
  --   `rfl`/`ShortComplex.map_comp`-style identifications, and short exactness is
  --   preserved by the exact functor `(evaluation _ _).obj k ⋙ ν^*`
  --   (`ShortComplex.ShortExact.map_of_exact`; both factors are additive and preserve
  --   finite limits and colimits — for `ν^*` these instances are in
  --   `Proetale/Topology/Comparison/CohomologyComparison.lean`).
  -- * `hTL : (T.map lim).ShortExact` by `ProEt.shortExact_limMap` (the system
  --   `T.X₁ = F ⋙ ν^*` has epimorphic transitions by
  --   `SequentialSystem.epi_transition_whisker`, since `ν^*` preserves epimorphisms,
  --   having a right adjoint).
  -- * The objects of `T.map lim` are `lim.obj (F ⋙ ν^*) = limit (F ⋙ ν^*)` etc.
  -- * Acyclicity of the middle objects:
  --   - `∀ q, 0 < q → Subsingleton (continuousH S I q)`: `Ext.eq_zero_of_injective`.
  --   - `∀ q, 0 < q → Subsingleton (Sheaf.H (limit (I ⋙ ν^*)) q)`: by
  --     `subsingleton_H_limit_of_isSplitEpi`; the transitions of `I ⋙ ν^*` are split
  --     epimorphisms (functors preserve split epimorphisms, `IsSplitEpi.map`), and the
  --     levels `ν^* (I.obj k)` are acyclic by
  --     `subsingleton_H_sheafPullback_injective` since `I.obj k` is injective
  --     (`SequentialSystem.injective_obj_of_injective`).
  --
  -- **Degree 1.** Apply `Ext.oneEquivOfHomEquiv hSC _ hTL _` with
  -- `e₂ := homEquivZero I`, `e₃ := homEquivZero Q`, `hcomm` from
  -- `homEquivZero_naturality` applied to `τ := SC.g` (identify `(T.map lim).g` with
  -- `limMap (Functor.whiskerRight SC.g ν^*)` — this is `rfl` or a `ShortComplex.map`
  -- unfolding), and the degree-1 acyclicity of the middle objects.
  --
  -- **Degree `j + 2`.** `Q` is again a system with epimorphic transition maps, so the
  -- induction hypothesis at degree `j + 1` provides
  -- `e : continuousH S Q (j+1) ≃+ Sheaf.H (limit (Q ⋙ ν^*)) (j+1)`. Conclude with
  -- `((Ext.connectingEquiv hSC _ j _ _).symm.trans e).trans
  --   (Ext.connectingEquiv hTL _ j _ _)`
  -- where the two `connectingEquiv`s are the connecting isomorphisms of the covariant
  -- long exact sequences for `SC` and `T.map lim` (vanishing hypotheses from the
  -- acyclicity of the middle objects above).
  induction i using Nat.strong_induction_on generalizing F with
  | _ i IH =>
    obtain _ | i := i
    · -- Degree 0.
      exact ⟨Ext.addEquiv₀.trans ((homEquivZero F).trans Ext.addEquiv₀.symm)⟩
    · -- Setup for positive degrees.
      let SC : ShortComplex (ℕᵒᵖ ⥤ Sheaf S.smallEtaleTopology Ab.{u + 1}) :=
        ShortComplex.mk (Injective.ι F) (cokernel.π (Injective.ι F)) (cokernel.condition _)
      have hSC : SC.ShortExact := { exact := ShortComplex.exact_cokernel _ }
      haveI hinj : Injective SC.X₂ := inferInstanceAs (Injective (Injective.under F))
      let T : ShortComplex (ℕᵒᵖ ⥤ Sheaf (ProEt.topology S) Ab.{u + 1}) :=
        SC.map ((Functor.whiskeringRight ℕᵒᵖ (Sheaf S.smallEtaleTopology Ab.{u + 1})
          (Sheaf (ProEt.topology S) Ab.{u + 1})).obj (ProEt.sheafPullback S Ab.{u + 1}))
      have hT : ∀ k : ℕᵒᵖ, (T.map ((CategoryTheory.evaluation ℕᵒᵖ
          (Sheaf (ProEt.topology S) Ab.{u + 1})).obj k)).ShortExact := by
        intro k
        haveI : PreservesFiniteLimits ((CategoryTheory.evaluation ℕᵒᵖ
            (Sheaf S.smallEtaleTopology Ab.{u + 1})).obj k) :=
          ⟨fun _ _ _ ↦ inferInstance⟩
        haveI : PreservesFiniteColimits ((CategoryTheory.evaluation ℕᵒᵖ
            (Sheaf S.smallEtaleTopology Ab.{u + 1})).obj k) :=
          ⟨fun _ _ _ ↦ inferInstance⟩
        haveI := comp_preservesFiniteLimits ((CategoryTheory.evaluation ℕᵒᵖ
          (Sheaf S.smallEtaleTopology Ab.{u + 1})).obj k) (ProEt.sheafPullback S Ab.{u + 1})
        haveI := comp_preservesFiniteColimits ((CategoryTheory.evaluation ℕᵒᵖ
          (Sheaf S.smallEtaleTopology Ab.{u + 1})).obj k) (ProEt.sheafPullback S Ab.{u + 1})
        exact hSC.map_of_exact ((CategoryTheory.evaluation ℕᵒᵖ
          (Sheaf S.smallEtaleTopology Ab.{u + 1})).obj k ⋙ ProEt.sheafPullback S Ab.{u + 1})
      have hX₁ : ∀ n, Epi (SequentialSystem.transition T.X₁ n) := by
        intro n
        haveI : (ProEt.sheafPullback S Ab.{u + 1}).PreservesEpimorphisms :=
          Functor.preservesEpimorphisms_of_adjunction (ProEt.sheafAdjunction S Ab.{u + 1})
        exact SequentialSystem.epi_transition_whisker (ProEt.sheafPullback S Ab.{u + 1}) hF n
      have hTL : (T.map lim).ShortExact := shortExact_limMap hT hX₁
      -- Acyclicity of the middle objects.
      have h₂cont : ∀ q : ℕ, Subsingleton
          (Ext ((Functor.const ℕᵒᵖ).obj (etaleConstantUnit S)) SC.X₂ (q + 1)) :=
        fun q ↦ Ext.subsingleton_of_injective _ _ q
      have h₂proet : ∀ q, 0 < q → Subsingleton (Sheaf.H
          (limit (Injective.under F ⋙ ProEt.sheafPullback S Ab.{u + 1})) q) := by
        refine subsingleton_H_limit_of_isSplitEpi
          (Injective.under F ⋙ ProEt.sheafPullback S Ab.{u + 1})
          (fun n ↦ ?_) (fun k q hq ↦ ?_)
        · haveI := SequentialSystem.isSplitEpi_transition_of_injective (Injective.under F) n
          exact inferInstanceAs (IsSplitEpi ((ProEt.sheafPullback S Ab.{u + 1}).map
            (SequentialSystem.transition (Injective.under F) n)))
        · haveI : Injective ((Injective.under F).obj k) :=
            SequentialSystem.injective_obj_of_injective (Injective.under F) k.unop
          exact subsingleton_H_sheafPullback_injective ((Injective.under F).obj k) q hq
      obtain _ | i := i
      · -- Degree 1.
        exact ⟨Ext.oneEquivOfHomEquiv hSC ((Functor.const ℕᵒᵖ).obj (etaleConstantUnit S))
          hTL (proetaleConstantUnit S) (homEquivZero SC.X₂) (homEquivZero SC.X₃)
          (fun t ↦ homEquivZero_naturality SC.g t) (h₂cont 0) (h₂proet 1 one_pos)⟩
      · -- Degree `i + 2`.
        have hQepi : ∀ n, Epi (SequentialSystem.transition SC.X₃ n) := by
          have hIepi : ∀ n, Epi (SequentialSystem.transition SC.X₂ n) := fun n ↦
            haveI := SequentialSystem.isSplitEpi_transition_of_injective
              (Injective.under F) n
            inferInstanceAs (Epi (SequentialSystem.transition (Injective.under F) n))
          haveI : Epi SC.g := inferInstanceAs (Epi (cokernel.π (Injective.ι F)))
          exact SequentialSystem.epi_transition_of_epi_app SC.g
            (fun k ↦ inferInstance) hIepi
        obtain ⟨e⟩ := IH (i + 1) (by omega) SC.X₃ hQepi
        exact ⟨((Ext.connectingEquiv hSC ((Functor.const ℕᵒᵖ).obj (etaleConstantUnit S)) i
            (h₂cont i) (h₂cont (i + 1))).symm.trans e).trans
          (Ext.connectingEquiv hTL (proetaleConstantUnit S) i
            (h₂proet (i + 1) i.succ_pos) (h₂proet (i + 2) (by omega)))⟩

end ProEt

end Scheme
end AlgebraicGeometry


theorem solution.{sol_u1} : type_of% @AlgebraicGeometry.Scheme.ProEt.nonempty_continuousH_addEquiv_H_limit.{sol_u1} := @AlgebraicGeometry.Scheme.ProEt.nonempty_continuousH_addEquiv_H_limit.{sol_u1}
