-- Prove2me | solution 1 for AlgebraicGeometry.Scheme.AffineProEt.isWeaklyContractible_of_isWContractibleRing
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-26T19:38:18.698677+00:00
-- url     : https://prove2.me/submissions/5527aff3-ed8c-4d20-bb7c-e1028d6962d4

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
import Theorems.hex_8b.hex_a8.Thm_IsWContractibleRing_exists_retraction

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option relaxedAutoImplicit false

/-!
# Weakly contractible objects of the pro-étale site

An object `W` of the affine pro-étale site of a scheme `S` is *weakly contractible* if
every surjection onto `W` in the affine pro-étale site splits. We show:

- `AlgebraicGeometry.Scheme.AffineProEt.isWeaklyContractible_of_isWContractibleRing`:
  if the ring of global sections of `W` is w-contractible, then `W` is weakly
  contractible (every faithfully flat ind-étale algebra over a w-contractible ring has a
  retraction, `IsWContractibleRing.exists_retraction`).
- `AlgebraicGeometry.Scheme.AffineProEt.exists_isWeaklyContractible_cover`:
  every object of the affine pro-étale site admits a surjection from a weakly
  contractible object (BS, Proposition 4.2.8; blueprint `prop:proet-wc`). This follows
  from `exists_isWContractibleRing`.
- `AlgebraicGeometry.Scheme.AffineProEt.surjective_app_of_epi`: an epimorphism of abelian
  sheaves on the pro-étale site is surjective on sections over weakly contractible
  objects.
- `AlgebraicGeometry.Scheme.AffineProEt.epi_of_forall_surjective_app`: conversely, a
  morphism of abelian sheaves which is surjective on sections over all weakly
  contractible objects is an epimorphism.

In particular the topos of pro-étale sheaves on `S` has enough weakly contractible
objects, hence is replete.
-/

universe u

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry
namespace Scheme
namespace AffineProEt

variable {S : Scheme.{u}}


/-- If the ring of global sections of `W` is w-contractible, then `W` is a weakly
contractible object of the affine pro-étale site. We allow an abstract w-contractible
ring `A` together with a ring isomorphism `Γ(W.left, ⊤) ≃+* A` to avoid transporting
`IsWContractibleRing` along ring isomorphisms. -/
theorem isWeaklyContractible_of_isWContractibleRing {W : S.AffineProEt}
    (A : Type u) [CommRing A] [IsWContractibleRing A] (e : Γ(W.left, ⊤) ≃+* A) :
    W.IsWeaklyContractible := by
  -- Let `q : V ⟶ W` with `q.left` surjective. The ring map
  -- `ρ := q.left.appTop : Γ(W.left, ⊤) ⟶ Γ(V.left, ⊤)` is ind-étale by
  -- `indEtale_appTop_of_proAffineEtale (proAffineEtale_hom q)`, flat (ind-étale maps are
  -- weakly étale, hence flat) and surjective on prime spectra (conjugate `q.left.base`
  -- by `isoSpec`), hence faithfully flat.
  -- Transfer along `e`: make `Γ(V.left, ⊤)` an `A`-algebra via `ρ.hom.comp e.symm`,
  -- which is again ind-étale and faithfully flat (composition with a ring isomorphism).
  -- `IsWContractibleRing.exists_retraction` provides `f : Γ(V.left, ⊤) →+* A` with
  -- `f.comp (ρ.hom.comp e.symm) = id`. Then `g := e.symm.toRingHom.comp f` satisfies
  -- `g.comp ρ.hom = RingHom.id`.
  -- The section of `q` is `s₀ := W.left.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom g) ≫
  -- V.left.isoSpec.inv` (use `Scheme.isoSpec_hom_naturality` as in
  -- `exists_surjective_factorization_disjoint` in `Proetale/Topology/Comparison/`
  -- `Acyclicity.lean`), promoted to `s : W ⟶ V` by `MorphismProperty.Over.homMk` with
  -- the over-`S` compatibility from `MorphismProperty.Over.w q`, and `s ≫ q = 𝟙 W` is
  -- checked on `left` components via `MorphismProperty.Over.Hom.ext`.
  intro V q hq
  have hρInd : (q.left.appTop).hom.IndEtale :=
    indEtale_appTop_of_proAffineEtale (proAffineEtale_hom q)
  -- `q.left.appTop` is flat, being ind-étale.
  have hρFlat : (q.left.appTop).hom.Flat := by
    letI := (q.left.appTop).hom.toAlgebra
    haveI : Algebra.WeaklyEtale (Γ(W.left, ⊤)) (Γ(V.left, ⊤)) := hρInd.weaklyEtale
    exact inferInstanceAs (Module.Flat (Γ(W.left, ⊤)) (Γ(V.left, ⊤)))
  -- `q.left.appTop` is surjective on prime spectra: `Spec.map q.left.appTop` is conjugate
  -- to the surjective `q.left` via `isoSpec`.
  have hcomap : Function.Surjective (PrimeSpectrum.comap (q.left.appTop).hom) := by
    intro x
    obtain ⟨v, hv⟩ := hq.surj (W.left.isoSpec.inv.base x)
    have hv' : q.left.base v = W.left.isoSpec.inv.base x := hv
    refine ⟨V.left.isoSpec.hom.base v, ?_⟩
    have h1 : PrimeSpectrum.comap (q.left.appTop).hom (V.left.isoSpec.hom.base v) =
        (V.left.isoSpec.hom ≫ Spec.map q.left.appTop).base v := rfl
    have h2 : (V.left.isoSpec.hom ≫ Spec.map q.left.appTop).base v =
        (q.left ≫ W.left.isoSpec.hom).base v := by
      rw [Scheme.isoSpec_hom_naturality]
    have h3 : (q.left ≫ W.left.isoSpec.hom).base v =
        W.left.isoSpec.hom.base (q.left.base v) := rfl
    have h4 : W.left.isoSpec.hom.base (W.left.isoSpec.inv.base x) =
        (W.left.isoSpec.inv ≫ W.left.isoSpec.hom).base x := rfl
    have h5 : (W.left.isoSpec.inv ≫ W.left.isoSpec.hom).base x = x := by
      rw [Iso.inv_hom_id]
      simp
    rw [h1, h2, h3, hv', h4, h5]
  have hρFF : (q.left.appTop).hom.FaithfullyFlat :=
    RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mpr ⟨hρFlat, hcomap⟩
  -- Transfer along `e` to the w-contractible ring `A`.
  have hbij : Function.Bijective e.symm.toRingHom := e.symm.bijective
  have heInd : e.symm.toRingHom.IndEtale := by
    letI := e.symm.toRingHom.toAlgebra
    haveI : Algebra.IsLocalIso A (Γ(W.left, ⊤)) := RingHom.IsLocalIso.of_bijective hbij
    exact inferInstanceAs (Algebra.IndEtale A (Γ(W.left, ⊤)))
  have heFF : e.symm.toRingHom.FaithfullyFlat := RingHom.FaithfullyFlat.of_bijective hbij
  have hσInd : ((q.left.appTop).hom.comp e.symm.toRingHom).IndEtale :=
    RingHom.IndEtale.comp hρInd heInd
  have hσFF : ((q.left.appTop).hom.comp e.symm.toRingHom).FaithfullyFlat :=
    RingHom.FaithfullyFlat.stableUnderComposition _ _ heFF hρFF
  letI : Algebra A (Γ(V.left, ⊤)) := ((q.left.appTop).hom.comp e.symm.toRingHom).toAlgebra
  haveI : Algebra.IndEtale A (Γ(V.left, ⊤)) := hσInd
  haveI : Module.FaithfullyFlat A (Γ(V.left, ⊤)) := hσFF
  obtain ⟨f, hf⟩ := IsWContractibleRing.exists_retraction A (Γ(V.left, ⊤) : Type u)
  have hf' : f.comp ((q.left.appTop).hom.comp e.symm.toRingHom) = RingHom.id A := hf
  -- The retraction on global sections of `W`.
  have hretr : (e.symm.toRingHom.comp f).comp (q.left.appTop).hom =
      RingHom.id (Γ(W.left, ⊤)) := by
    ext x
    have h2 : ((q.left.appTop).hom.comp e.symm.toRingHom) (e x) = (q.left.appTop).hom x := by
      have h2a : e.symm.toRingHom (e x) = x := e.symm_apply_apply x
      calc ((q.left.appTop).hom.comp e.symm.toRingHom) (e x)
          = (q.left.appTop).hom (e.symm.toRingHom (e x)) := rfl
        _ = (q.left.appTop).hom x := by rw [h2a]
    have h1 : f (((q.left.appTop).hom.comp e.symm.toRingHom) (e x)) = e x :=
      RingHom.congr_fun hf' (e x)
    calc ((e.symm.toRingHom.comp f).comp (q.left.appTop).hom) x
        = e.symm.toRingHom (f ((q.left.appTop).hom x)) := rfl
      _ = e.symm.toRingHom (f (((q.left.appTop).hom.comp e.symm.toRingHom) (e x))) := by
          rw [h2]
      _ = e.symm.toRingHom (e x) := by rw [h1]
      _ = x := e.symm_apply_apply x
  have hgρ : q.left.appTop ≫ CommRingCat.ofHom (e.symm.toRingHom.comp f) =
      𝟙 (Γ(W.left, ⊤)) := by
    ext x
    exact RingHom.congr_fun hretr x
  -- The geometric section of `q.left`.
  have hqleft : q.left =
      V.left.isoSpec.hom ≫ Spec.map q.left.appTop ≫ W.left.isoSpec.inv := by
    rw [← Category.assoc, Scheme.isoSpec_hom_naturality, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  have hs₀ : (W.left.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (e.symm.toRingHom.comp f)) ≫
      V.left.isoSpec.inv) ≫ q.left = 𝟙 W.left := by
    rw [hqleft]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Spec.map_comp_assoc, hgρ, Spec.map_id, Category.id_comp, Iso.hom_inv_id]
  have hw : (W.left.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (e.symm.toRingHom.comp f)) ≫
      V.left.isoSpec.inv) ≫ V.hom = W.hom := by
    rw [← MorphismProperty.Over.w q, ← Category.assoc, hs₀, Category.id_comp]
  refine ⟨MorphismProperty.Over.homMk
    (W.left.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (e.symm.toRingHom.comp f)) ≫
      V.left.isoSpec.inv) hw trivial, ?_⟩
  apply MorphismProperty.Over.Hom.ext
  rw [MorphismProperty.Comma.comp_left]
  exact hs₀


variable (F : Sheaf (ProEt.topology S) Ab.{u + 1})


variable {F} {G : Sheaf (ProEt.topology S) Ab.{u + 1}}


end AffineProEt
end Scheme
end AlgebraicGeometry


theorem solution.{sol_u1} : type_of% @AlgebraicGeometry.Scheme.AffineProEt.isWeaklyContractible_of_isWContractibleRing.{sol_u1} := @AlgebraicGeometry.Scheme.AffineProEt.isWeaklyContractible_of_isWContractibleRing.{sol_u1}
