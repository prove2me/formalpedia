-- Prove2me | solution 1 for OAI.NumberTheory.Vojta.Geometry.exists_resolves_s845
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T06:51:56.34721+00:00
-- url     : https://prove2.me/submissions/a6b0ad19-aac3-40e1-a08a-77fed8cb5e7e

import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.QuasiAffine
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Dual.BaseChange
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.LocalRing.Length
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.OrderOfVanishing.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.RingTheory.RingHom.EssFiniteType
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.RingHom.Unramified
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Smooth.IntegralClosure
import Mathlib.RingTheory.Spectrum.Prime.Jacobson
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.QuasiSeparated
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Spectral.Basic
import Mathlib.Topology.Spectral.ConstructibleTopology
import Definitions.hex_bc.hex_3a.Def_OAIQ845VU017
import Definitions.hex_b3.hex_2f.Def_OAIQ845VU018

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Proj_Defs
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.PSpace.compactSpace_absolute _root_.AlgebraicGeometry.PSpace.instIsOpenImmersionOfAffine _root_.AlgebraicGeometry.PSpace.isSeparated_absolute _root_.AlgebraicGeometry.ProjectiveLine.instIsProjectiveπ _root_.AlgebraicGeometry.ProjectiveLine.instIsProperπ _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.instIsProjectiveFstSchemeOfFinite _root_.AlgebraicGeometry.instIsQuasiProjectiveOverSchemeAffineSpaceInferInstanceOverClassOfFinite _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Projective space as a scheme: definitions

Foundations used e.g. in reductions to smooth projective varieties for paper 1.

* `PSpace`: projective space over ℤ, with structural map proper
* `IsProjective`, `IsQuasiProjective`: strong versions, with global embedding

Consequences such as `IsProjective.isProper` are explicit theorems, not global
instances, to limit typeclass search impact. The scheme definitions are in
universe 0 like the geometric statements elsewhere in this project.
-/

section

open CategoryTheory Limits
noncomputable section

namespace AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

variable {X S : Scheme.{0}}

variable (f : X ⟶ S)

theorem IsProjective.isQuasiProjective [IsProjective f] : IsQuasiProjective f := by
  have := IsProjective.isProper f
  obtain ⟨ι, _, g, hg⟩ := IsProjective.embedding (f := f)
  exact ⟨⟨ι, ‹_›, g, inferInstance⟩, inferInstance⟩

theorem IsQuasiProjective.isSeparated [IsQuasiProjective f] : IsSeparated f := by
  obtain ⟨ι, _, g, hg⟩ := IsQuasiProjective.embedding (f := f)
  rw [← prod.lift_fst f g]
  infer_instance

theorem IsQuasiProjective.locallyOfFiniteType [IsQuasiProjective f] : LocallyOfFiniteType f := by
  obtain ⟨ι, _, g, hg⟩ := IsQuasiProjective.embedding (f := f)
  rw [← prod.lift_fst f g]
  infer_instance

theorem isProjective_iff :
    IsProjective f ↔ IsQuasiProjective f ∧ IsProper f := by
  constructor
  · intro h
    exact ⟨IsProjective.isQuasiProjective f, IsProjective.isProper f⟩
  · rintro ⟨h, _⟩
    obtain ⟨ι, _, g, hg⟩ := IsQuasiProjective.embedding (f := f)
    have : IsProper (prod.lift f g) :=
      (IsProper.comp_iff (g := prod.fst)).mp (by rw [prod.lift_fst]; infer_instance)
    exact ⟨ι, ‹_›, g, ⟨⟨(prod.lift f g).isEmbedding, (prod.lift f g).isClosedMap.isClosed_range⟩⟩⟩

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Proj_Chart
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.PSpace.compactSpace_absolute _root_.AlgebraicGeometry.PSpace.isSeparated_absolute _root_.AlgebraicGeometry.SFT.instIsIsoPost _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.instIsProjectiveFstSchemeOfFinite _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Canonical affine charts on projective space

* `PSpace.chart`: standard affine open
* `PSpace.ratio i j`: the section `xⱼ/xᵢ` on the i-th standard open
* the sections generate freely as a ℤ-algebra (omitting j = i)
* cocycle identities
* `PSpace.exists_hom_chart`, `PSpace.hom_ext_chart`: universal property of the chart
* `PSpace.relChart`, `PSpace.relRatio`: charts and ratios on the relative
  projective space `S × PSpace ι`.
* `PSpace.relChartIso`: identification with affine space
-/

section

open CategoryTheory
noncomputable section

namespace AlgebraicGeometry.PSpace

open MvPolynomial Limits

variable {T S : Scheme.{0}} {ι : Type} (i : ι)
local notation "Idx" => { j : ι // j ≠ i }

section Relative
variable (S)

theorem exists_mem_relChart (x : ↥(S ⨯ PSpace ι)) : ∃ i, x ∈ relChart S i :=
  exists_mem_chart ((prod.snd : S ⨯ PSpace ι ⟶ _) x)

variable {S}

variable (S)

local notation "U" => relChart S i

theorem relChartIso_hom_coord (j : Idx) :
    (relChartIso S i).hom.appTop (AffineSpace.coord S j) =
      (U).topIso.inv (relRatio S i j) :=
  relChartMap_coord S i j

theorem ofAffine_ratio (j : Idx) :
    (ofAffine S i).appLE _ ⊤ (preimage_ofAffine S i).ge (relRatio S i j) =
      AffineSpace.coord S j := by
  unfold ofAffine
  rw [← Scheme.Hom.appLE_appTop _ _ _ (U).ι_preimage_self.ge, CommRingCat.comp_apply,
      ← (U).topIso_inv_eq_appLE, ← relChartIso_hom_coord, ← CommRingCat.comp_apply,
      ← Scheme.Hom.comp_appTop, Iso.inv_hom_id, Scheme.Hom.id_appTop]
  rfl

theorem isAffineOpen_relChart [IsAffine S] : IsAffineOpen U :=
  IsAffine.of_isIso (relChartIso S i).hom

end Relative

end AlgebraicGeometry.PSpace
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Deep_ProjectiveLine_Line
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.PSpace.compactSpace_absolute _root_.AlgebraicGeometry.PSpace.isSeparated_absolute _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.Hom.t2Space_an _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.pt.complexPlots _root_.AlgebraicGeometry.Scheme.pt.complexTopology _root_.AlgebraicGeometry.Scheme.pt.t2Space _root_.AlgebraicGeometry.instIsProjectiveFstSchemeOfFinite _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture
attribute [-simp] _root_.AlgebraicGeometry.A1.lift_coord _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.ptCoord_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_reindex _root_.AlgebraicGeometry.AffineSpace.pt_over _root_.AlgebraicGeometry.AffineSpace.pt_ptCoord _root_.AlgebraicGeometry.Gm.lift_coord _root_.AlgebraicGeometry.Gm.lift_coord_val _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.Gm.toA1_coord _root_.AlgebraicGeometry.SFT.Hom.pt_map _root_.AlgebraicGeometry.SFT.Hom.pt_over _root_.AlgebraicGeometry.SFT.anConj_symm_val _root_.AlgebraicGeometry.SFT.anConj_val _root_.AlgebraicGeometry.SFT.hom_inv_pt _root_.AlgebraicGeometry.SFT.inv_hom_pt _root_.AlgebraicGeometry.SFT.pt.cast_val _root_.AlgebraicGeometry.SFT.pt.map_val _root_.AlgebraicGeometry.SFT.pt_comp _root_.AlgebraicGeometry.SFT.pt_id _root_.AlgebraicGeometry.SFT.sectionEquiv_hom _root_.AlgebraicGeometry.SFT.sectionEquiv_pt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.add_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.map_red_dualPt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.neg_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_add _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_base _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_one _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sub _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_zero _root_.AlgebraicGeometry.Scheme.Hom.Tangent.smul_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.sub_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.support_dualPt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.zero_raw _root_.AlgebraicGeometry.Scheme.Hom.anConj_symm_val _root_.AlgebraicGeometry.Scheme.Hom.anConj_val _root_.AlgebraicGeometry.Scheme.Hom.anOf_val _root_.AlgebraicGeometry.Scheme.Hom.anOpenChart_source _root_.AlgebraicGeometry.Scheme.Hom.anOpenChart_target _root_.AlgebraicGeometry.Scheme.Hom.anSq_val _root_.AlgebraicGeometry.Scheme.Hom.an_val _root_.AlgebraicGeometry.Scheme.Hom.coe_anOpenChart _root_.AlgebraicGeometry.Scheme.Hom.coe_ptOpenChart _root_.AlgebraicGeometry.Scheme.Hom.dPt_raw _root_.AlgebraicGeometry.Scheme.Hom.ptOpenChart_source _root_.AlgebraicGeometry.Scheme.Hom.ptOpenChart_target _root_.AlgebraicGeometry.Scheme.Hom.relD_raw _root_.AlgebraicGeometry.Scheme.Hom.vertIncl_raw _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.pt.conj_conj _root_.AlgebraicGeometry.Scheme.pt.eval_conj _root_.AlgebraicGeometry.Scheme.pt.ptRes_map_evalRes _root_.AlgebraicGeometry.Scheme.pt.ptRes_map_evalRes' _root_.AlgebraicGeometry.Scheme.pt.pt_conj _root_.AlgebraicGeometry.Scheme.pt.support_conj _root_.AlgebraicGeometry.Sp.pt_conj _root_.AlgebraicGeometry.Sp.unitMap_map_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit_symm _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_sp _root_.OAI.NumberTheory.Transcendence.LogSch.affineChart_geom _root_.OAI.NumberTheory.Transcendence.LogSch.affineMap_hom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_geom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.unitsChart_geom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.liftLog_hom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.pull_liftLog _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pre _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pull
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Projective line and coordinates

`ProjectiveLine S` is the relative projective line, an abbreviation for
`S ⨯ PSpace (Fin 2)`. This file provides an API including
* `π`, projection, and `map`, base change
* `chart S i`, the open of nonvanishing i-th coordinate (i = 0, 1)
* `ofAffine S i`, open immersion of affine line onto the i-th chart
* `ofPoly R i`, similarly with Spec polynomial ring as source
* `mk`, `Lands.coord`: morphisms landing in a chart ↔ global sections
* `zero`, `infty`, closed immersions complementary to chart one, zero resp.

Signs/order: chart 0 contains zero, coordinate x₁/x₀.
-/

section
noncomputable section

open CategoryTheory Limits

namespace AlgebraicGeometry

namespace ProjectiveLine

variable {S T X Y : Scheme.{0}}

lemma hom_ext {f g : X ⟶ ProjectiveLine S}
    (h : f ≫ π S = g ≫ π S)
    (h' : f ≫ prod.snd = g ≫ prod.snd) : f = g :=
  prod.hom_ext h h'

/-! ## Charts -/

variable {i j : Fin 2}

/-! ## Coordinates -/

lemma rev_ne (i : Fin 2) : i.rev ≠ i := by revert i; decide

lemma eq_rev_of_ne (h : i ≠ j) : j = i.rev := by revert i j; decide

lemma coord_congr {f g : X ⟶ ProjectiveLine S} (e : f = g)
    (hf : Lands f i) (hg : Lands g i) : hf.coord = hg.coord := by
  subst e
  rfl

lemma coord_comp {f : X ⟶ ProjectiveLine S} (h : Lands f i) (g : Y ⟶ X) :
    (h.comp g).coord = g.appTop h.coord :=
  (Scheme.Hom.appLE_appTop_apply ..).symm

lemma Lands.ext {f g : X ⟶ ProjectiveLine S} (hf : Lands f i) (hg : Lands g i)
    (h : f ≫ π S = g ≫ π S)
    (c : hf.coord = hg.coord) : f = g := by
  refine PSpace.hom_ext_relChart i hf hg h fun j hj => ?_
  rw [eq_rev_of_ne (Ne.symm hj)]
  exact c

/-! ## The affine line as a chart -/

lemma coord_ofAffine (S : Scheme.{0}) (i : Fin 2) :
    (lands_ofAffine S i).coord = AffineSpace.coord S () := by
  have h : (lands_PSpace S i).coord =
      AffineSpace.coord S (⟨i.rev, rev_ne i⟩ : {j // j ≠ i}) :=
    PSpace.ofAffine_ratio S i ⟨i.rev, rev_ne i⟩
  unfold ofAffine
  rw [coord_comp (lands_PSpace S i), h, AffineSpace.reindex_appTop_coord]

/-! ## Constructor -/

lemma coord_mk (i : Fin 2) (f : X ⟶ S) (x : Γ(X, ⊤)) :
    (lands_mk i f x).coord = x := by
  unfold mk
  rw [coord_comp (lands_ofAffine ..), coord_ofAffine, AffineSpace.homOfVector_appTop_coord]

lemma Lands.mk_coord {f : X ⟶ ProjectiveLine S} (h : Lands f i) :
    mk i (f ≫ π S) h.coord = f :=
  (lands_mk ..).ext h (mk_π ..) (coord_mk ..)

@[reassoc] lemma comp_mk (i : Fin 2) (g : Y ⟶ X) (f : X ⟶ S) (x : Γ(X, ⊤)) :
    g ≫ mk i f x = mk i (g ≫ f) (g.appTop x) := by
  refine ((lands_mk ..).comp g).ext (lands_mk ..) ?_ ?_
  · rw [Category.assoc, mk_π, mk_π]
  · rw [coord_comp (lands_mk ..), coord_mk, coord_mk]

lemma mk_inj (i : Fin 2) (f g : X ⟶ S) (x y : Γ(X, ⊤)) :
    mk i f x = mk i g y ↔ f = g ∧ x = y := by
  constructor
  · intro h
    refine ⟨(mk_π i f x).symm.trans ?_, ?_⟩
    · rw [h, mk_π]
    · simpa only [coord_mk] using coord_congr h (lands_mk ..) (lands_mk ..)
  · rintro ⟨rfl, rfl⟩
    rfl

/-! ## Points -/

variable {A B : Type} [CommRing A] [CommRing B]

@[simp] lemma mkPt_map (i : Fin 2) (s : S.pt A) (x : A) (f : A →+* B) :
    (mkPt i s x).map f = mkPt i (s.map f) (f x) := by
  apply Scheme.pt.ext
  rw [Scheme.pt.hom_map, hom_mkPt, comp_mk, Sp.appTop_map_global, hom_mkPt, Scheme.pt.hom_map]

@[simp] lemma mkPt_inj (i : Fin 2) (s t : S.pt A) (x y : A) :
    mkPt i s x = mkPt i t y ↔ s = t ∧ x = y := by
  rw [Scheme.pt.ext_iff, hom_mkPt, hom_mkPt, mk_inj, ← Scheme.pt.ext_iff,
    Sp.global.injective.eq_iff]

/-! ## Zero and infinity -/

end ProjectiveLine

/-! ## Spec of a polynomial ring -/

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Proj_BaseChange
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.PSpace.compactSpace_absolute _root_.AlgebraicGeometry.PSpace.instIsOpenImmersionOfAffine _root_.AlgebraicGeometry.PSpace.isSeparated_absolute _root_.AlgebraicGeometry.ProjectiveLine.instIsProjectiveπ _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.instIsProjectiveFstSchemeOfFinite _root_.AlgebraicGeometry.instIsQuasiProjectiveOverSchemeAffineSpaceInferInstanceOverClassOfFinite _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture
attribute [-simp] _root_.AlgebraicGeometry.PSpace.chartEquiv_X _root_.AlgebraicGeometry.PSpace.generates_pull_X_hom _root_.AlgebraicGeometry.PSpace.opensRange_ofAffine _root_.AlgebraicGeometry.PSpace.ratio_self _root_.AlgebraicGeometry.PSpace.relRatio_self _root_.AlgebraicGeometry.PSpace.unitOpen_X _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.pull_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.scale_hom
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Base-changing projective and quasi-projective morphisms -/

section
noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

variable {X Y S X' S' : Scheme.{0}}

section BaseChange

variable {f : X ⟶ S} {f' : X' ⟶ S'} {a : X' ⟶ X} {b : S' ⟶ S}

lemma isPullback_prodLift_of_isPullback (sq : IsPullback a f' f b) (g : X ⟶ Y) :
    IsPullback a (prod.lift f' (a ≫ g)) (prod.lift f g) (prod.map b (𝟙 Y)) := by
  refine IsPullback.of_bot (v₂₁ := prod.fst) (v₂₂ := prod.fst) (h₃₁ := b) ?_ ?_ ?_
  · rw [prod.lift_fst, prod.lift_fst]; exact sq
  · ext <;> simp [sq.w]
  · refine IsPullback.of_right ?_ (prod.map_fst ..) (IsPullback.of_hasBinaryProduct' S Y).flip
    rw [prod.map_snd, Category.comp_id, terminal.comp_from]
    exact (IsPullback.of_hasBinaryProduct' S' Y).flip

lemma IsProjective.of_isPullback (sq : IsPullback a f' f b)
    (h : IsProjective f) : IsProjective f' where
  embedding := by
    obtain ⟨ι, _, g, hg⟩ := h.embedding
    exact ⟨ι, ‹_›, a ≫ g, MorphismProperty.of_isPullback
      (isPullback_prodLift_of_isPullback sq g) hg⟩

instance instIsStableUnderBaseChangeSchemeIsProjective : MorphismProperty.IsStableUnderBaseChange @IsProjective :=
  ⟨IsProjective.of_isPullback⟩

instance instIsProjectiveSndScheme [IsProjective f] : IsProjective (pullback.snd f b) :=
  IsProjective.of_isPullback (IsPullback.of_hasPullback f b) ‹IsProjective f›

instance instIsProjectiveFstScheme [IsProjective f] : IsProjective (pullback.fst b f) :=
  IsProjective.of_isPullback (IsPullback.of_hasPullback b f).flip ‹IsProjective f›

end BaseChange

variable (f : X ⟶ Y) (g : Y ⟶ S)

lemma IsQuasiProjective.of_comp [QuasiSeparated g] [h : IsQuasiProjective (f ≫ g)] :
    IsQuasiProjective f where
  embedding := by
    obtain ⟨ι, _, u, hu⟩ := h.embedding
    have : IsImmersion (prod.lift f u ≫ prod.map g (𝟙 _)) := by
      convert hu using 1
      all_goals try with_reducible_and_instances rfl
      ext <;> simp
    exact ⟨ι, ‹_›, u, IsImmersion.of_comp _ (prod.map g (𝟙 _))⟩
  quasiCompact :=
    letI := h.quasiCompact
    QuasiCompact.of_comp f g

lemma IsProjective.of_comp [IsSeparated g] [IsProjective (f ≫ g)] :
    IsProjective f := by
  obtain ⟨hq, hp⟩ := (isProjective_iff (f ≫ g)).mp inferInstance
  exact (isProjective_iff f).mpr
    ⟨IsQuasiProjective.of_comp f g, IsProper.of_comp f g⟩

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_TopSite_Reg
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarConstOfModule _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarPullAb _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarPullCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarTermOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.Geom.pull_additive _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSub _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Sheets.const_additive _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instHasSMulOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarConst _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarPtPullSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDistribMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instModule _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunPairingForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulConst _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local API for sheaves on a space

For sheaves with nonempty stalks (e.g. sheaves of groups), it's convenient
to work with total dependent functions `s` and a predicate `RegAt x s`
saying it is regular at a point, i.e., restricts to a section near `x`.

* `TopSheets A`: short for `Sheets (S := TopSite X) A`
* `Sheets.RegAt`, `Sheets.RegOn`
* `SheetGerms`: data of sheets specified via regularity predicate
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory TopologicalSpace Filter Topology

variable {X : Type} [TopologicalSpace X]
variable {A : X → Type*} {B : X → Type*} {D : X → Type*}

namespace Sheets

variable {a : TopSheets A} {b : TopSheets B} {d : TopSheets D}
variable {x : X} {U V : Opens X} {W W' : Set X}
variable {s t : ∀ y, A y}

theorem RegOn.mono (h : a.RegOn W s) (hsub : W' ⊆ W) : a.RegOn W' s :=
  fun _ hx => h (hsub hx)

section

variable {f : ∀ x, A x → B x} {g : ∀ x, A x → B x → D x} {r : ∀ x, B x}

theorem Map.regOn (hf : a.Map b f) (hs : a.RegOn W s) :
    b.RegOn W (fun y => f y (s y)) :=
  fun _ hx => hf.regAt (hs hx)

theorem Map₂.regOn (hg : a.Map₂ b d g) (hs : a.RegOn W s) (hr : b.RegOn W r) :
    d.RegOn W (fun y => g y (s y) (r y)) :=
  fun _ hx => hg.regAt (hs hx) (hr hx)

end

section Additive

variable [∀ x, AddCommGroup (A x)] [a.Additive]

theorem regOn_zero (a : TopSheets A) [a.Additive] (W : Set X) : a.RegOn W 0 :=
  (Additive.zero (a := a) inferInstance).regOn W

theorem RegOn.add (hs : a.RegOn W s) (ht : a.RegOn W t) : a.RegOn W (s + t) :=
  (Additive.add (a := a) inferInstance).regOn hs ht

theorem RegOn.neg (hs : a.RegOn W s) : a.RegOn W (-s) :=
  (Additive.neg (a := a) inferInstance).regOn hs

theorem RegOn.sub (hs : a.RegOn W s) (ht : a.RegOn W t) : a.RegOn W (s - t) := by
  rw [sub_eq_add_neg]
  exact hs.add ht.neg

end Additive

end Sheets

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_ModSh_Top
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarConstOfModule _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarPullAb _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarPullCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarTermOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarConst _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarPtPullSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDistribMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instModule _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Modules on ordinary ringed spaces

Here `M : ModSh R`, `R : RingSh (TopSite X)` where `X` is a space.
For `s : M.Raw` (an arbitrary assignment of a stalk element to each point),
we have

* `M.RegAt x s`, regularity at a point
* `M.RegOn W s`, regularity on **a neighborhood** of a set
* `M.HomRegOn N W f`, a stalkwise linear map sends regular germs to
  regular germs at each point of `W`. Beware: this is a pointwise condition;
  e.g. even for a singleton it does *not* transport to a neighborhood
  in general. Typically take `W` open.
* `ModSh.GermData` for constructing sheaves from a regularity predicate.
-/

section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology

variable {X : Type} [TopologicalSpace X]
variable {x : X} {U V : Opens X} {W : Set X}

namespace Sheets

variable {A : X → Type*} {B : X → Type*}
variable {a : TopSheets A} {b : TopSheets B} {s t : ∀ x, A x}

section

variable [∀ x, CommRing (A x)]

variable [a.Additive] [a.HasMul]

lemma RegAt.pow (h : a.RegAt x s) (n : ℕ) : a.RegAt x (s ^ n) :=
  (a.regAtSubring x).pow_mem h n

end

end Sheets

variable {R : RingSh (TopSite X)}

namespace ModSh

variable (M : ModSh R)

lemma regOn_zero (W : Set X) : M.RegOn W 0 := M.sheets.regOn_zero W

end ModSh

namespace ModSh

variable {M : ModSh R} {N : ModSh R} {P : ModSh R}
  {f g : ∀ x, M x →ₗ[R x] N x} {s : M.Raw}

lemma homRegOn_zero (M : ModSh R) (N : ModSh R) (W : Set X) :
    M.HomRegOn N W 0 :=
  (0 : M.Hom N).homRegOn W

end ModSh

end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Proj_Line
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarConstOfModule _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarPullAb _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarPullCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarTermOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarConst _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarPtPullSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDistribMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instModule _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Line bundles on a ringed space

Concrete model: identify each stalk with the ring (discontinuous framing).
We then have a sheaf structure with the property that locally it is just a
(possibly discontinuous) unit times the ring sheaf. Raw sections of every
line bundle all have the same type. The line bundles form an actual commutative
group, while isomorphisms correspond to nowhere-vanishing sections of quotients.

For ergonomic calculations we recommend working directly with regularity
predicates `L.RegAt`, `L.RegOn`, `L.Reg` on raw sections. To construct a line bundle
from local data, use `LineBundle.Atlas`. For extensionality it suffices to exhibit a
common local frame around each point (see `LineBundle.ext_frame`).

Also defines `ModSh.twist` on modules (same stalks, twisted regularity).
-/

section

namespace OAI.NumberTheory.Transcendence
noncomputable section
open Filter Topology

variable {X : Type} [TopologicalSpace X] {R : RingSh (TopSite X)}

namespace LineBundle

variable {L M : LineBundle R} {s t : R.Raw} {u v : R.Rawˣ} {x : X} {U : Set X}

theorem RegAt.pow (hs : L.RegAt x s) (n : ℕ) :
    (L ^ n).RegAt x (s ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact regAt_one R x
  | succ _ ih => rw [pow_succ, pow_succ]; exact ih.mul hs

theorem RegAt.unitize (hs : L.RegAt x s) (h : IsUnit (s x)) :
    L.RegAt x ↑(unitize s) :=
  hs.congr ((hs.eventually_isUnit h).mono fun _ hy => (unitize_apply hy).symm)

theorem ext_unit (h : ∀ x, ∃ s, L.RegAt x s ∧ M.RegAt x s ∧ IsUnit (s x)) : L = M :=
  ext_frame fun x =>
    let ⟨_, h₁, h₂, h₃⟩ := h x
    ⟨_, h₁.unitize h₃, h₂.unitize h₃⟩

theorem RegOn.pow (hs : L.RegOn U s) (n : ℕ) :
    (L ^ n).RegOn U (s ^ n) :=
  fun _ hx => (hs hx).pow n

theorem Reg.pow (hs : L.Reg s) (n : ℕ) :
    (L ^ n).Reg (s ^ n) :=
  fun x => (hs x).pow n

theorem RegOn.mono (hs : L.RegOn U s) {V} (i : V ⊆ U) : L.RegOn V s :=
  fun _ hx => hs (i hx)

namespace Isomorphic

theorem trans {N} (h : L.Isomorphic M) (h' : M.Isomorphic N) :
    L.Isomorphic N := by
  obtain ⟨u, rfl⟩ := h
  obtain ⟨v, rfl⟩ := h'
  exact ⟨v * u, by rw [map_mul, mul_assoc]⟩

instance instTrans : Trans Isomorphic Isomorphic (@Isomorphic X _ R) := ⟨trans⟩

theorem pow (h : L.Isomorphic M) (n : ℕ) : (L ^ n).Isomorphic (M ^ n) := by
  obtain ⟨u, rfl⟩ := h
  exact ⟨u ^ n, by rw [map_pow, mul_pow]⟩

end Isomorphic

end LineBundle

end
end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Proj_UnitOpen
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfRaw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfVector _root_.AlgebraicGeometry.AffineSpace.rawMap_map _root_.AlgebraicGeometry.AffineSpace.rawMap_reindex _root_.AlgebraicGeometry.PSpace.generates_pull_X_hom _root_.AlgebraicGeometry.PSpace.unitOpen_X _root_.AlgebraicGeometry.Scheme.Hom.Tangent.add_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.neg_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_add _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_base _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_one _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sub _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_zero _root_.AlgebraicGeometry.Scheme.Hom.Tangent.smul_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.sub_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.zero_raw _root_.AlgebraicGeometry.Scheme.Hom.dPt_raw _root_.AlgebraicGeometry.Scheme.Hom.eval_spCoord _root_.AlgebraicGeometry.Scheme.Hom.relD_raw _root_.AlgebraicGeometry.Scheme.Hom.spCoord_ofSpCoord _root_.AlgebraicGeometry.Scheme.Hom.vertIncl_raw _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.IdealSheafData.map_germOs_ideal _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_bot _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_comap _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_iSup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_inf _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_ofStalk _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_radical _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_sup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_top _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptOs _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptOs_map _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptRes _root_.AlgebraicGeometry.Scheme.pt.eval_conj _root_.AlgebraicGeometry.Scheme.pt.eval_ptOs _root_.AlgebraicGeometry.Scheme.pt.eval_ptRes _root_.AlgebraicGeometry.Scheme.pt.ptOs_map_evalOs _root_.AlgebraicGeometry.Scheme.pt.ptOs_map_evalOs' _root_.AlgebraicGeometry.Scheme.pt.support_ptOs _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.AlgebraicGeometry.Sp.eval_raw _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.pull_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.scale_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principalLine_mul _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.chart_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_hom_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_inv_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.lift_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_hom_raw _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_inv_coord
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Nonvanishing open for raw sections

`Scheme.unitOpen` is the interior of the set where the value is a unit.
This is useful also when the raw function is not regular but is, for
instance, a regular section of a line bundle.
-/

section

namespace AlgebraicGeometry.Scheme

noncomputable section
open CategoryTheory TopologicalSpace Filter Topology

universe u
variable (X : Scheme.{u}) {Y : Scheme.{u}}

variable {X} {x : X} {s : X.Raw} {U : X.Opens}

lemma unitOpen_congr {t : X.Raw} (e : ∀ x ∈ U, s x = t x) :
    U ⊓ X.unitOpen s = U ⊓ X.unitOpen t := by
  apply le_antisymm
  · exact le_inf inf_le_left (le_unitOpen.mpr fun x hx => by
      rw [← e x hx.1]
      exact isUnit_of_mem_unitOpen hx.2)
  · exact le_inf inf_le_left (le_unitOpen.mpr fun x hx => by
      rw [e x hx.1]
      exact isUnit_of_mem_unitOpen hx.2)

variable (X)

lemma unitOpen_pow (s : X.Raw) {n : ℕ} (hn : n ≠ 0) :
    X.unitOpen (s ^ n) = X.unitOpen s := by
  ext x
  simp [mem_unitOpen, isUnit_pow_iff hn]

variable {X}

lemma RegOn.unitOpen_eq (hs : X.RegOn U s) :
    U ⊓ X.unitOpen s = X.basicOpen hs.sectionOf := by
  rw [unitOpen_congr (t := X.rawOf U hs.sectionOf)
    (fun x hx => by rw [X.rawOf_apply _ hx, hs.germOs_sectionOf]),
    unitOpen_rawOf, inf_eq_right.mpr (X.basicOpen_le _)]

namespace Hom

variable (f : X ⟶ Y)

lemma preimage_unitOpen_le (s : Y.Raw) :
    f ⁻¹ᵁ Y.unitOpen s ≤ X.unitOpen (f.rawMap s) :=
  le_unitOpen.mpr fun x hx => (f.isUnit_rawMap s x).mpr
    (isUnit_of_mem_unitOpen (f.mem_preimage.mp hx))

lemma preimage_unitOpen_of_open (s : Y.Raw) (ho : IsOpenMap f) :
    f ⁻¹ᵁ Y.unitOpen s = X.unitOpen (f.rawMap s) := by
  refine le_antisymm (f.preimage_unitOpen_le s) (fun x hx => ?_)
  rw [f.mem_preimage, mem_unitOpen]
  refine Eventually.filter_mono (ho.nhds_le x) (eventually_map.mpr ?_)
  exact (mem_unitOpen.mp hx).mono fun y => (f.isUnit_rawMap s y).mp

/-! Additional API for restriction along open immersions. -/

end Hom

end

end AlgebraicGeometry.Scheme
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Proj_LineScheme
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Line bundles on schemes

Use `L : X.Line`. All the `OAI.NumberTheory.Transcendence.LineBundle` API applies.
In particular, `L.RegAt x s`, `L.RegOn U s`, `L.Reg s` predicate
regularity of `s : X.Raw` as a section of `L`.

* `f.lineMap` is pullback, affine or otherwise; `h.pull` on proofs of regularity.
* `L.Isomorphic M` means `∃ u : X.Rawˣ, X.principalLine u * L = M`;
  multiplication by such a `u` is the isomorphism from `L` to `M`.
-/

section
noncomputable section

open OAI.NumberTheory.Transcendence CategoryTheory AlgebraicGeometry

variable {X Y Z : Scheme.{0}}

namespace AlgebraicGeometry.Scheme

theorem RegOn.line {U} {s : X.Raw} (h : X.RegOn U s) : (1 : X.Line).RegOn U s :=
  h.to𝒪

end AlgebraicGeometry.Scheme

namespace OAI.NumberTheory.Transcendence.LineBundle

section

variable {L M : X.Line} {s t : X.Raw} {u : X.Rawˣ} {x : X} {U : Set X}

theorem isomorphic_iff :
    L.Isomorphic M ↔ ∃ u, X.principalLine u * L = M :=
  Iff.rfl

end

end OAI.NumberTheory.Transcendence.LineBundle
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Proj_Tautological
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.PSpace.compactSpace_absolute _root_.AlgebraicGeometry.PSpace.isSeparated_absolute _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.AlgebraicGeometry.instIsProjectiveFstSchemeOfFinite _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarConstOfModule _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarPullAb _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarPullCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarTermOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarConst _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarPtPullSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDistribMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instModule _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# O(1) on projective space, and the universal property

* `PSpace.O1`, `PSpace.X`: the tautological quotient and its sections.
* `PSpace.HasCoords f s`: a morphism `f : T ⟶ PSpace ι` has homogeneous coordinates
  `s : ι → T.Raw`, meaning these agree with the pullbacks of `PSpace.X` up to scalar.
  This predicate does *not* mention the line bundle. It implies existence of a unique
  `L : T.Line` such that all the `s` are regular as sections of `L`; then `L` is
  isomorphic to the pullback of O(1).
* For `h : L.Generates s` we have `h.hom` with `h.hasCoords`; this is the unique
  morphism with these coordinates.
-/

section
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

variable {T T' : Scheme.{0}} {ι κ : Type} {L M : T.Line} {s t : ι → T.Raw}

namespace OAI.NumberTheory.Transcendence.LineBundle

section

variable {σ τ : Type*}

namespace Generates

variable {v : σ → T.Raw}

theorem unique (h : L.Generates v) (hr : ∀ i, M.Reg (v i)) : L = M :=
  ext_unit fun x =>
    let ⟨i, hi⟩ := h.exists_isUnit x
    ⟨v i, h.reg i x, hr i x, hi⟩

theorem cancel {a b : T.Raw} (h : L.Generates v) (e : ∀ i, a * v i = b * v i) :
    a = b := by
  funext x
  obtain ⟨i, hi⟩ := h.exists_isUnit x
  exact hi.mul_left_inj.mp (congrFun (e i) x)

end Generates
end
end OAI.NumberTheory.Transcendence.LineBundle

namespace AlgebraicGeometry.PSpace

open LineBundle

variable {f g : T ⟶ PSpace ι}

namespace HasCoords

theorem line_eq (h : HasCoords f s) (hr : ∀ i, L.Reg (s i)) :
    h.line = L :=
  h.generates.unique hr

theorem lineMap_isomorphic (h : HasCoords f s) (hr : ∀ i, L.Reg (s i)) :
    (f.lineMap (O1 ι)).Isomorphic L :=
  ⟨h.unit, h.line_eq hr⟩

theorem mem_chart (h : HasCoords f s) (i : ι) (x : T) :
    f x ∈ chart i ↔ IsUnit (s i x) := by
  rw [← f.mem_preimage, h.preimage_chart, (h.generates.reg i).mem_unitOpen]

theorem eq_iff (hf : HasCoords f s) (hg : HasCoords g t) :
    f = g ↔ ∃ u : T.Rawˣ, ∀ i, u.val * s i = t i := by
  constructor
  · rintro rfl
    exact hf.exists_scale hg
  · rintro ⟨u, hu⟩
    exact (hf.scale_of u hu).unique hg

theorem eq_iff_cross (hf : HasCoords f s) (hg : HasCoords g t) :
    f = g ↔ ∀ i j, s i * t j = s j * t i := by
  constructor
  · rintro rfl
    exact hf.cross hg
  · intro h
    exact (hf.of_cross hg.exists_isUnit h).unique hg

end HasCoords

end AlgebraicGeometry.PSpace

namespace OAI.NumberTheory.Transcendence.LineBundle.Generates

variable (h : L.Generates s)
include h

theorem hom_lineMap : (h.hom.lineMap (PSpace.O1 ι)).Isomorphic L :=
  h.hasCoords.lineMap_isomorphic h.reg

theorem preimage_chart (i : ι) :
    h.hom ⁻¹ᵁ PSpace.chart i = T.unitOpen (s i) :=
  h.hasCoords.preimage_chart i

end OAI.NumberTheory.Transcendence.LineBundle.Generates

namespace AlgebraicGeometry.PSpace

/-! ### Relative projective space -/

open Limits
variable (S : Scheme.{0})

theorem reg_relX (i : ι) : (relO1 S ι).Reg (relX S i) :=
  (reg_X i).pull _

theorem hasCoords_relX : HasCoords prod.snd (relX S (ι := ι)) :=
  hasCoords_pull_X _

@[simp] theorem unitOpen_relX (i : ι) :
    (S ⨯ PSpace ι).unitOpen (relX S i) = relChart S i :=
  ((hasCoords_relX S).preimage_chart i).symm

theorem isUnit_relX (i : ι) (x : ↥(S ⨯ PSpace ι)) :
    IsUnit (relX S i x) ↔ x ∈ relChart S i :=
  ((hasCoords_relX S).mem_chart i x).symm

end AlgebraicGeometry.PSpace
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Proj_Segre
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.PSpace.compactSpace_absolute _root_.AlgebraicGeometry.PSpace.isSeparated_absolute _root_.AlgebraicGeometry.ProjectiveLine.instIsProperπ _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.AlgebraicGeometry.instIsProjectiveFstSchemeOfFinite _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture
attribute [-simp] _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfRaw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfVector _root_.AlgebraicGeometry.AffineSpace.rawMap_map _root_.AlgebraicGeometry.AffineSpace.rawMap_reindex _root_.AlgebraicGeometry.Scheme.Hom.Tangent.add_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.neg_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_add _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_base _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_one _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sub _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_zero _root_.AlgebraicGeometry.Scheme.Hom.Tangent.smul_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.sub_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.zero_raw _root_.AlgebraicGeometry.Scheme.Hom.dPt_raw _root_.AlgebraicGeometry.Scheme.Hom.eval_spCoord _root_.AlgebraicGeometry.Scheme.Hom.relD_raw _root_.AlgebraicGeometry.Scheme.Hom.spCoord_ofSpCoord _root_.AlgebraicGeometry.Scheme.Hom.vertIncl_raw _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.IdealSheafData.map_germOs_ideal _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_bot _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_comap _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_iSup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_inf _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_ofStalk _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_radical _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_sup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_top _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptOs _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptOs_map _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptRes _root_.AlgebraicGeometry.Scheme.pt.eval_conj _root_.AlgebraicGeometry.Scheme.pt.eval_ptOs _root_.AlgebraicGeometry.Scheme.pt.eval_ptRes _root_.AlgebraicGeometry.Scheme.pt.ptOs_map_evalOs _root_.AlgebraicGeometry.Scheme.pt.ptOs_map_evalOs' _root_.AlgebraicGeometry.Scheme.pt.support_ptOs _root_.AlgebraicGeometry.Sp.eval_raw _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.chart_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_hom_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_inv_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.lift_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_hom_raw _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_inv_coord
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Segre embedding

Prove it is mono from homogeneous coordinates. For finite index types
we conclude it is a closed immersion by properness.
-/

section
noncomputable section

open CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace AlgebraicGeometry.PSpace

variable {ι κ : Type} {T : Scheme.{0}}

local notation "p" => (prod.fst : PSpace ι ⨯ PSpace κ ⟶ _)
local notation "q" => (prod.snd : PSpace ι ⨯ PSpace κ ⟶ _)

variable (ι κ)

theorem hasCoords_segre :
    HasCoords (segre ι κ)
      (fun ij => (p).rawMap (X ij.1) * (q).rawMap (X ij.2)) :=
  LineBundle.Generates.hasCoords _

variable {ι κ}

@[simp] theorem segre_preimage_chart (ij : ι × κ) :
    segre ι κ ⁻¹ᵁ chart ij = (p ⁻¹ᵁ chart ij.1) ⊓ (q ⁻¹ᵁ chart ij.2) := by
  rw [(hasCoords_segre ι κ).preimage_chart, Scheme.unitOpen_mul,
    (hasCoords_pull_X p).preimage_chart, (hasCoords_pull_X q).preimage_chart]

theorem hasCoords_comp_segre (f : T ⟶ PSpace ι ⨯ PSpace κ) :
    HasCoords (f ≫ segre ι κ)
      (fun ij => (f ≫ p).rawMap (X ij.1) * (f ≫ q).rawMap (X ij.2)) := by
  simpa only [map_mul, Scheme.Hom.comp_rawMap, RingHom.comp_apply]
    using (hasCoords_segre ι κ).comp f

private lemma factor_eq {f g : T ⟶ PSpace ι} {b b' : κ → T.Raw}
    {L : T.Line} (hb : L.Generates b) (c : T.Raw)
    (e : ∀ i j, c * (g.rawMap (X i) * b' j) = f.rawMap (X i) * b j) :
    f = g := by
  apply ((hasCoords_pull_X f).eq_iff_cross (hasCoords_pull_X g)).mpr
  intro i i'
  apply hb.cancel
  intro j
  rw [mul_right_comm _ _ (b j), ← e, mul_right_comm (f.rawMap _) _ (b j), ← e]
  ac_rfl

theorem segre_mono (ι κ : Type) : Mono (segre ι κ) := by
  constructor
  intro T f g e
  obtain ⟨u, hu⟩ := ((hasCoords_comp_segre g).eq_iff (hasCoords_comp_segre f)).mp e.symm
  exact prod.hom_ext
    (factor_eq (b' := fun j => (g ≫ prod.snd).rawMap (X j))
      (generates_pull_X (f ≫ prod.snd)) u.val (fun i j => hu (i,j)))
    (factor_eq (b' := fun i => (g ≫ prod.fst).rawMap (X i))
      (generates_pull_X (f ≫ prod.fst)) u.val (fun j i => by
        rw [mul_comm ((g ≫ prod.snd).rawMap _), mul_comm ((f ≫ prod.snd).rawMap _)]
        exact hu (i,j)))

instance instIsClosedImmersionSegreOfFinite [Finite ι] [Finite κ] : IsClosedImmersion (segre ι κ) := by
  rw [IsClosedImmersion.iff_isProper_and_mono]
  refine ⟨?_, segre_mono ι κ⟩
  rw [← IsProper.comp_iff (g := terminal.from _),
    Subsingleton.elim (segre ι κ ≫ _) (p ≫ terminal.from _)]
  infer_instance

end AlgebraicGeometry.PSpace
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Proj_Projective
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.PSpace.compactSpace_absolute _root_.AlgebraicGeometry.PSpace.isSeparated_absolute _root_.AlgebraicGeometry.ProjectiveLine.instIsClosedImmersionMk _root_.AlgebraicGeometry.ProjectiveLine.instIsProjectiveπ _root_.AlgebraicGeometry.ProjectiveLine.instIsProperπ _root_.AlgebraicGeometry.SFT.instIsIsoPost _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Properties of projective and quasi-projective morphisms

Composition via Segre; finite-type morphisms of affines are quasi-projective.
-/

section
noncomputable section

open CategoryTheory Limits

namespace CategoryTheory

variable {C : Type*} [Category* C] [HasFiniteLimits C] {X Y Z W : C}

lemma IsPullback.of_prod_snd_with_id (f : X ⟶ Y) (Z : C) :
    IsPullback prod.snd (prod.map (𝟙 Z) f) f prod.snd := by
  refine IsPullback.of_bot ?_ (prod.map_snd ..).symm (IsPullback.of_hasBinaryProduct' Z Y).flip
  rw [prod.map_fst, Category.comp_id, terminal.comp_from]
  exact (IsPullback.of_hasBinaryProduct' Z X).flip

lemma MorphismProperty.prod_map_mem (P : MorphismProperty C) [P.IsStableUnderBaseChange]
    [P.IsStableUnderComposition] {f : X ⟶ Y} {g : Z ⟶ W} (hf : P f) (hg : P g) :
    P (prod.map f g) := by
  have : prod.map f g = prod.map f (𝟙 Z) ≫ prod.map (𝟙 Y) g := by ext <;> simp
  rw [this]
  exact P.comp_mem _ _
    (of_isPullback (IsPullback.of_prod_fst_with_id f Z) hf)
    (of_isPullback (IsPullback.of_prod_snd_with_id g Y) hg)

end CategoryTheory

namespace AlgebraicGeometry

variable {X Y S : Scheme.{0}} {ι : Type} (f : X ⟶ Y) (g : Y ⟶ S)

theorem IsQuasiProjective.of_isImmersion [IsImmersion f] [QuasiCompact f] :
    IsQuasiProjective f where
  embedding := by
    obtain ⟨h, _⟩ := PSpace.exists_hom_chart (T := X) () (fun _ => 0)
    refine ⟨_, inferInstance, h, ?_⟩
    exact @IsImmersion.of_comp _ _ _ (prod.lift f h) prod.fst (by rw [prod.lift_fst]; infer_instance)
  quasiCompact := inferInstance

theorem IsProjective.of_isClosedImmersion [IsClosedImmersion f] : IsProjective f :=
  (isProjective_iff f).mpr ⟨IsQuasiProjective.of_isImmersion f, inferInstance⟩

instance instContainsIdentitiesSchemeIsQuasiProjective : MorphismProperty.ContainsIdentities @IsQuasiProjective :=
  ⟨fun _ => .of_isImmersion _⟩

instance instContainsIdentitiesSchemeIsProjective : MorphismProperty.ContainsIdentities @IsProjective :=
  ⟨fun _ => .of_isClosedImmersion _⟩

instance instIsQuasiProjectiveFstSchemeOfFinite [Finite ι] : IsQuasiProjective (prod.fst : S ⨯ PSpace ι ⟶ _) :=
  IsProjective.isQuasiProjective _

set_option backward.isDefEq.respectTransparency.types false in
instance IsQuasiProjective.comp [hf : IsQuasiProjective f] [hg : IsQuasiProjective g] :
    IsQuasiProjective (f ≫ g) where
  quasiCompact :=
    have := hf.quasiCompact
    have := hg.quasiCompact
    inferInstance
  embedding := by
    obtain ⟨ι, _, a, ha⟩ := hf.embedding
    obtain ⟨κ, _, b, hb⟩ := hg.embedding
    let e := prod.lift f a ≫ prod.map (prod.lift g b) (𝟙 _) ≫
      (Limits.prod.associator S (PSpace κ) (PSpace ι)).hom ≫ prod.map (𝟙 S) (PSpace.segre κ ι)
    have : IsImmersion (prod.map (prod.lift g b) (𝟙 (PSpace ι))) :=
      MorphismProperty.prod_map_mem @IsImmersion hb inferInstance
    have : IsImmersion (prod.map (𝟙 S) (PSpace.segre κ ι)) :=
      MorphismProperty.prod_map_mem @IsImmersion inferInstance inferInstance
    have he : e ≫ prod.fst = f ≫ g := by
      unfold e
      rw [Category.assoc, Category.assoc, Category.assoc, prod.map_fst, Category.comp_id,
        Limits.prod.associator_hom, prod.lift_fst, prod.map_fst_assoc, prod.lift_fst,
        prod.lift_fst_assoc]
    refine ⟨_, inferInstance, e ≫ prod.snd, ?_⟩
    rw [← he, ← prod.comp_lift, prod.lift_fst_snd, Category.comp_id]
    unfold e
    infer_instance

instance IsProjective.comp [hf : IsProjective f] [hg : IsProjective g] :
    IsProjective (f ≫ g) := by
  obtain ⟨_, _⟩ := (isProjective_iff f).mp hf
  obtain ⟨_, _⟩ := (isProjective_iff g).mp hg
  exact (isProjective_iff _).mpr ⟨inferInstance, inferInstance⟩

instance instIsMultiplicativeSchemeIsProjective : MorphismProperty.IsMultiplicative @IsProjective where
  comp_mem _ _ _ _ := .comp _ _

instance instIsMultiplicativeSchemeIsQuasiProjective : MorphismProperty.IsMultiplicative @IsQuasiProjective where
  comp_mem _ _ _ _ := .comp _ _

instance (priority := low) instIsProjectiveOfIsIsoScheme [IsIso f] : IsProjective f := .of_isClosedImmersion f
instance (priority := low) instIsQuasiProjectiveOfIsIsoScheme [IsIso f] : IsQuasiProjective f := .of_isImmersion f

theorem IsQuasiProjective.comp_iff [IsQuasiProjective g] :
    IsQuasiProjective (f ≫ g) ↔ IsQuasiProjective f :=
  have := IsQuasiProjective.isSeparated g
  ⟨fun _ => .of_comp f g, fun _ => .comp f g⟩

theorem IsProjective.comp_iff [IsProjective g] :
    IsProjective (f ≫ g) ↔ IsProjective f :=
  have := IsProjective.isProper g
  ⟨fun _ => .of_comp f g, fun _ => .comp f g⟩

/-! ## Affine morphisms and affine space -/

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Deep_PBC_Chow
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.PSpace.compactSpace_absolute _root_.AlgebraicGeometry.PSpace.isSeparated_absolute _root_.AlgebraicGeometry.SFT.instCompactSpaceCarrierCarrierCommRingCatX _root_.AlgebraicGeometry.SFT.instIsIsoPost _root_.AlgebraicGeometry.SFT.instMonoClosedImm _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A Chow lemma

An elementary Chow lemma for proper schemes (irreducible, or lifting one point)
with projectivity using only products of projective lines. Used for reductions to
two types of maps in comparison questions.
-/

noncomputable section

namespace AlgebraicGeometry

open CategoryTheory Limits

variable {S X Y D T : Scheme.{0}}

namespace BoxProjective

theorem isProjective {f : X ⟶ Y} (h : BoxProjective f) : IsProjective f := by
  induction h with
  | closed => exact .of_isClosedImmersion _
  | line => infer_instance
  | comp => infer_instance

theorem isProper {f : X ⟶ Y} (h : BoxProjective f) : IsProper f :=
  h.isProjective.isProper _

local notation "L" => PSpace (Fin 2)

/-- Combine any finite tuple of maps to P¹ into one box. -/
lemma box {J : Type} [Finite J] (v : J → (D ⟶ L)) :
    ∃ (B : Scheme.{0}) (m : D ⟶ B) (p : J → (B ⟶ L)), (∀ i, m ≫ p i = v i) ∧
      ∀ X : Scheme.{0}, BoxProjective (prod.fst : X ⨯ B ⟶ _) := by
  induction J using Finite.induction_empty_option with
  | of_equiv e ih =>
    obtain ⟨B, m, p, hp, h⟩ := ih fun i => v (e i)
    exact ⟨B, m, fun i => p (e.symm i), fun i => (hp _).trans (congrArg v (e.apply_symm_apply i)), h⟩
  | h_empty =>
    refine ⟨_, terminal.from _, PEmpty.elim, fun i => i.elim, fun X => .closed (Limits.prod.rightUnitor X).hom⟩
  | h_option ih =>
    obtain ⟨B, m, p, hp, h⟩ := ih fun i => v (.some i)
    refine ⟨_, prod.lift m (v none), fun i => i.elim prod.snd (fun j => prod.fst ≫ p j), ?_, ?_⟩
    · rintro (_|j)
      · exact prod.lift_snd ..
      · exact (prod.lift_fst_assoc ..).trans (hp j)
    · intro X
      simpa only [ProjectiveLine.π, prod.associator_inv, prod.lift_fst_assoc,
        prod.lift_fst] using
        (closed (Limits.prod.associator X B L).inv).comp ((line _).comp (h X))

section Chart

variable {J : Type}

open ProjectiveLine

lemma mark_lands (S : Scheme.{0}) (j : J) : Lands (mark S j) 0 :=
  lands_mk ..

lemma mark_ext {f g : X ⟶ 𝔸(J; S)}
    (hb : f ≫ 𝔸(J; S) ↘ S = g ≫ 𝔸(J; S) ↘ S)
    (h : ∀ j, f ≫ mark S j = g ≫ mark S j) : f = g := by
  refine AffineSpace.hom_ext hb fun j => ?_
  specialize h j
  rw [mark, comp_mk, comp_mk, mk_inj] at h
  exact h.2

lemma mark_lift (s : X ⟶ S) (p : J → (X ⟶ ProjectiveLine S))
    (hb : ∀ j, p j ≫ π S = s)
    (h : ∀ j, Lands (p j) 0) :
    ∃ m : X ⟶ 𝔸(J; S), m ≫ 𝔸(J; S) ↘ S = s ∧ ∀ j, m ≫ mark S j = p j := by
  refine ⟨AffineSpace.homOfVector s (fun j => (h j).coord), AffineSpace.homOfVector_over .., fun j => ?_⟩
  rw [mark, comp_mk, AffineSpace.homOfVector_over, AffineSpace.homOfVector_appTop_coord, ← hb j]
  exact (h j).mk_coord

lemma denseFactor (d : D ⟶ Y) [IsSchemeTheoreticallyDominant d] [QuasiCompact d]
    (g : X ⟶ Y) [Flat g] [Mono g] (l : D ⟶ X) (h : l ≫ g = d) :
    IsSchemeTheoreticallyDominant l :=
  .of_isPullback (pX := 𝟙 D) (f := d) (g := g)
    (.of_horiz_isIso_mono ⟨by rw [h, Category.id_comp]⟩)

/--
Suppose given a chart U in X/S with a closed embedding in affine space.
On Y over X, projective coordinates record this chart along the dense D.
Then Y→X is determined by these coordinates and base S whenever the
chart applies.
-/
lemma chart_ext [Finite J] (f : X ⟶ S) [IsSeparated f]
    {U : Scheme.{0}} (u : U ⟶ X) [IsOpenImmersion u]
    (e : U ⟶ 𝔸(J; S)) [IsClosedImmersion e] (ef : e ≫ 𝔸(J; S) ↘ S = u ≫ f)
    (d : D ⟶ Y) [IsSchemeTheoreticallyDominant d] [QuasiCompact d]
    (z : Y ⟶ X) (l : D ⟶ U) (hl : d ≫ z = l ≫ u)
    (p : J → (Y ⟶ ProjectiveLine S))
    (pb : ∀ j, p j ≫ π S = z ≫ f)
    (pl : ∀ j, d ≫ p j = l ≫ e ≫ mark S j)
    (a b : T ⟶ Y)
    (base : a ≫ z ≫ f = b ≫ z ≫ f)
    (eq : ∀ j, a ≫ p j = b ≫ p j)
    (c : T ⟶ U) (hc : a ≫ z = c ≫ u) :
    a ≫ z = b ≫ z := by
  -- Over U, coordinates agree
  have claim (j : J) : b ≫ p j = c ≫ e ≫ mark S j := by
    have := denseFactor d (pullback.fst z u) (pullback.lift _ _ hl) (pullback.lift_fst ..)
    have h : pullback.fst z u ≫ p j = pullback.snd z u ≫ e ≫ mark S j := by
      refine IsSchemeTheoreticallyDominant.ext (π S) ?_ (pullback.lift _ _ hl) ?_
      · rw [Category.assoc, pb, pullback.condition_assoc, Category.assoc, Category.assoc,
          mark, mk_π, ef]
      · rw [pullback.lift_fst_assoc, pullback.lift_snd_assoc, pl]
    rw [← eq]
    simpa only [pullback.lift_fst_assoc, pullback.lift_snd_assoc] using pullback.lift _ _ hc ≫= h

  -- Finite-coordinate locus, through which b factors
  let W : Y.Opens := ⨅ j, p j ⁻¹ᵁ chart S 0
  have lands (j : J) : Lands (W.ι ≫ p j) 0 := by
    intro x _
    have : W ≤ p j ⁻¹ᵁ chart S 0 := iInf_le _ j
    exact this x.2
  obtain ⟨m, mb, mp⟩ := mark_lift (W.ι ≫ z ≫ f) _ (fun j => by rw [Category.assoc, pb]) lands
  have factor {R : Scheme.{0}} (r : R ⟶ Y) (k : R ⟶ U)
      (h : ∀ j, r ≫ p j = k ≫ e ≫ mark S j)
      (hb : r ≫ z ≫ f = k ≫ u ≫ f) :
      ∃ r' : R ⟶ W, r' ≫ W.ι = r ∧ r' ≫ m = k ≫ e := by
    have hr : Set.range r ⊆ Set.range W.ι := by
      rw [W.range_ι, TopologicalSpace.Opens.coe_iInf]
      rintro _ ⟨x, rfl⟩
      apply Set.mem_iInter.mpr
      intro j
      change (r ≫ p j) x ∈ chart S 0
      rw [h]
      exact (mark_lands ..).mem _
    refine ⟨_, IsOpenImmersion.lift_fac _ _ hr, mark_ext ?_ fun j => ?_⟩
    · rw [Category.assoc, mb, IsOpenImmersion.lift_fac_assoc, hb, Category.assoc, ef]
    · rw [Category.assoc, mp, IsOpenImmersion.lift_fac_assoc, h, Category.assoc]
  obtain ⟨d', hd', hd⟩ := factor d l pl (by rw [← Category.assoc, hl, Category.assoc])
  obtain ⟨b', hb', hb⟩ := factor b c claim (by rw [← base, ← Category.assoc, hc, Category.assoc])

  -- W maps to U
  have := denseFactor d W.ι d' hd'
  obtain ⟨w, hw⟩ := IsSchemeTheoreticallyDominant.exists_lift d' m l e hd
  have hwz : W.ι ≫ z = w ≫ u := by
    refine IsSchemeTheoreticallyDominant.ext f ?_ d' ?_
    · rw [Category.assoc, ← mb, ← hw, Category.assoc, ef, Category.assoc]
    · have : l = d' ≫ w := by rw [← cancel_mono e, Category.assoc, hw, hd]
      rw [← Category.assoc, hd', hl, this, Category.assoc]
  have : c = b' ≫ w := by rw [← cancel_mono e, Category.assoc, hw, hb]
  rw [hc, this, Category.assoc, ← hwz, ← Category.assoc, hb']

end Chart

open ProjectiveLine

/-- Construction when d lands in all the members of a finite chart cover. -/
lemma build (f : X ⟶ S) [IsProper f] [IsAffine S]
    {ι : Type} [Finite ι] (U : ι → X.Opens) (aff : ∀ i, IsAffineOpen (U i))
    (cov : ∀ x : X, ∃ i, x ∈ U i)
    (d : D ⟶ X) [QuasiCompact d] (land : ∀ i, Set.range d ⊆ ↑(U i)) :
    ∃ (Y : Scheme.{0}) (z : Y ⟶ X) (g : D ⟶ Y), g ≫ z = d ∧ QuasiCompact g ∧
      IsSchemeTheoreticallyDominant g ∧ BoxProjective z ∧ BoxProjective (z ≫ f) := by
  have (i : ι) : IsAffine (U i) := aff i
  choose J fin e ef closedEmb using fun i => exists_isClosedImmersion_affineSpace ((U i).ι ≫ f)
  choose l hl using fun i => show ∃ l, l ≫ (U i).ι = d from
    ⟨_, IsOpenImmersion.lift_fac _ _ (by rw [Scheme.Opens.range_ι]; exact land i)⟩
  obtain ⟨B, m, p, hp, hB⟩ := box (fun ij : Σ i, J i =>
    l ij.1 ≫ e ij.1 ≫ mark S ij.2 ≫ prod.snd)
  have := (hB X).isProper
  have := (hB S).isProper
  let h := prod.lift d m
  have : QuasiCompact (h ≫ prod.fst) := by rw [prod.lift_fst]; infer_instance
  have := QuasiCompact.of_comp h prod.fst
  let z := h.imageι ≫ prod.fst
  have hz : h.toImage ≫ z = d := by rw [Scheme.Hom.toImage_imageι_assoc, prod.lift_fst]
  have bz : BoxProjective z := (.comp (.closed _) (hB X))
  refine ⟨_, z, h.toImage, hz, inferInstance, inferInstance, bz, ?_⟩
  have := bz.isProper
  let k := prod.lift (z ≫ f) (h.imageι ≫ prod.snd)
  have kf : k ≫ prod.fst = z ≫ f := prod.lift_fst ..
  have ks : k ≫ prod.snd = h.imageι ≫ prod.snd := prod.lift_snd ..
  have : IsProper (k ≫ prod.fst) := by rw [kf]; infer_instance
  suffices Mono k by
    have : IsClosedImmersion k := (IsClosedImmersion.iff_isProper_and_mono k).mpr
      ⟨IsProper.of_comp k prod.fst, this⟩
    rw [← kf]
    exact (.comp (.closed _) (hB S))
  constructor
  intro T a b eq
  rw [← cancel_mono h.imageι]
  refine prod.hom_ext ?_ ?_
  swap
  · rw [Category.assoc, Category.assoc, ← ks, ← Category.assoc, eq, Category.assoc]
  rw [Category.assoc, Category.assoc]
  change a ≫ z = b ≫ z
  refine Scheme.hom_ext_of_forall _ _ fun t => ?_
  obtain ⟨i, hi⟩ := cov ((a ≫ z) t)
  refine ⟨(a ≫ z) ⁻¹ᵁ U i, hi, ?_⟩
  let marks (j : J i) : h.image ⟶ ProjectiveLine S :=
    k ≫ prod.map (𝟙 _) (p ⟨i, j⟩)
  have mb (j : J i) : marks j ≫ π S = z ≫ f := by
    rw [π, Category.assoc, prod.map_fst, Category.comp_id, kf]
  rw [← Category.assoc _ a z, ← Category.assoc _ b]
  refine chart_ext f (U i).ι (e i) (ef i) h.toImage z (l i)
    (hz.trans (hl i).symm) marks mb ?_ _ _ ?_ ?_ ((a ≫ z) ∣_ U i) ?_
  · intro j
    refine ProjectiveLine.hom_ext ?_ ?_
    · rw [Category.assoc, mb, ← Category.assoc, hz, Category.assoc, Category.assoc,
        mark, mk_π, ef, ← Category.assoc, hl]
    · rw [Category.assoc, Category.assoc, prod.map_snd, ← Category.assoc k, ks,
        Category.assoc, Scheme.Hom.toImage_imageι_assoc, prod.lift_snd_assoc,
        Category.assoc, Category.assoc]
      exact hp ⟨i, j⟩
  · rw [← kf, Category.assoc, ← Category.assoc a k, eq, Category.assoc, Category.assoc]
  · intro j
    dsimp only [marks]
    rw [Category.assoc, ← Category.assoc a k, eq, Category.assoc, Category.assoc]
  · rw [morphismRestrict_ι, Category.assoc]

/--
A Chow lemma. Over an affine base, an irreducible proper scheme has a projective
modification, projective in the special way here, both absolutely (over the base)
and relatively. The isomorphism is over a dense open and the resulting open in Y
is schematically dense as well.
-/
theorem chow (f : X ⟶ S) [IsProper f] [IsAffine S] [IrreducibleSpace X] :
    ∃ (Y : Scheme.{0}) (z : Y ⟶ X) (V : X.Opens) (g : (V : Scheme) ⟶ Y),
      IsAffineOpen V ∧ Dense (V : Set X) ∧ IsPullback g (𝟙 _) z V.ι ∧
      QuasiCompact g ∧ IsSchemeTheoreticallyDominant g ∧
      Surjective z ∧ BoxProjective z ∧ BoxProjective (z ≫ f) := by
  have : CompactSpace X := (quasiCompact_iff_compactSpace f).mp inferInstance
  have := quasiSeparatedSpace_of_quasiSeparated f
  choose W aff mem _ using fun x : X =>
    exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top x)
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun x => (W x : Set X)) (fun x => (W x).isOpen)
    (fun x _ => Set.mem_iUnion.mpr ⟨x, mem x⟩)
  let U (i : s) := W i
  have cov (x : X) : ∃ i, x ∈ U i := by
    obtain ⟨i, hi, hx⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
    exact ⟨⟨i, hi⟩, hx⟩
  have h : genericPoint X ∈ ((⨅ i, U i : X.Opens) : Set X) := by
    rw [TopologicalSpace.Opens.coe_iInf]
    exact Set.mem_iInter.mpr fun i =>
      (genericPoint_specializes i.val).mem_open (U i).isOpen (mem _)
  obtain ⟨V, hV, hv, hVU⟩ := exists_isAffineOpen_mem_and_subset h
  have : IsAffine V := hV
  obtain ⟨Y, z, g, hg, qc, sch, bz, bz'⟩ := build f U (fun i => aff _) cov V.ι (fun i => by
    rw [V.range_ι]
    exact hVU.trans (show (⨅ i, U i) ≤ U i from iInf_le _ i))
  have := bz.isProper
  have dense := V.isOpen.dense ⟨_, hv⟩
  have : IsDominant (g ≫ z) := by
    rw [hg, isDominant_iff, DenseRange, V.range_ι]
    exact dense
  have := IsDominant.of_comp g z
  refine ⟨Y, z, V, g, hV, dense, ?_, qc, sch, ?_, bz, bz'⟩
  · refine IsSchemeTheoreticallyDominant.isPullback_of_lift_closed _ _ _ _ (by simpa) ?_
    refine @IsClosedImmersion.of_comp _ _ _ _ (pullback.snd _ _) ?_ inferInstance
    rw [pullback.lift_snd]
    infer_instance
  · exact surjective_of_isDominant_of_isClosed_range z z.isClosedMap.isClosed_range

end BoxProjective

end AlgebraicGeometry
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Ideal_FG
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfRaw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfVector _root_.AlgebraicGeometry.AffineSpace.rawMap_map _root_.AlgebraicGeometry.AffineSpace.rawMap_reindex _root_.AlgebraicGeometry.PSpace.generates_pull_X_hom _root_.AlgebraicGeometry.Scheme.Hom.Tangent.add_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.neg_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_add _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_base _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_one _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sub _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_zero _root_.AlgebraicGeometry.Scheme.Hom.Tangent.smul_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.sub_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.zero_raw _root_.AlgebraicGeometry.Scheme.Hom.dPt_raw _root_.AlgebraicGeometry.Scheme.Hom.eval_spCoord _root_.AlgebraicGeometry.Scheme.Hom.isUnit_rawMap _root_.AlgebraicGeometry.Scheme.Hom.relD_raw _root_.AlgebraicGeometry.Scheme.Hom.spCoord_ofSpCoord _root_.AlgebraicGeometry.Scheme.Hom.vertIncl_raw _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptOs _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptOs_map _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptRes _root_.AlgebraicGeometry.Scheme.pt.eval_conj _root_.AlgebraicGeometry.Scheme.pt.eval_ptOs _root_.AlgebraicGeometry.Scheme.pt.eval_ptRes _root_.AlgebraicGeometry.Scheme.pt.ptOs_map_evalOs _root_.AlgebraicGeometry.Scheme.pt.ptOs_map_evalOs' _root_.AlgebraicGeometry.Scheme.pt.support_ptOs _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.AlgebraicGeometry.Scheme.unitOpen_coe_unit _root_.AlgebraicGeometry.Scheme.unitOpen_mul _root_.AlgebraicGeometry.Scheme.unitOpen_one _root_.AlgebraicGeometry.Scheme.unitOpen_zero _root_.AlgebraicGeometry.Sp.eval_raw _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.pull_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.scale_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principalLine_mul _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.chart_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_hom_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_inv_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.lift_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_hom_raw _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_inv_coord
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Ideals of finite type and effective Cartier divisors
* `IdealSheafData.fg_iff`: finite generation over affines is local.
* `IdealSheafData.FGAt`: local predicate on families of ideals,
  with methods such as `FGAt.eventually_eq` for spreading out equality.
* `IdealSheafData.isCartier_iff`: criterion by local equations.
-/

section
noncomputable section

open CategoryTheory Filter Topology

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u
variable {X Y : Scheme.{u}} {x : X} {U : X.Opens}

section FGAt

variable {I J : IdealFamily X}

lemma FGAt.mul (h : FGAt x I) (h' : FGAt x J) : FGAt x (fun y ↦ I y * J y) := by
  obtain ⟨W,hx,K,L,hK,h,hL,h'⟩ := h.exists₂ h'
  refine ⟨W,hx,K * L,hK.mul hL, fun y hy ↦ ?_⟩
  rw [Ideal.map_mul, h y hy, h' y hy]

lemma FGAt.pow (h : FGAt x I) (n : ℕ) : FGAt x (fun y ↦ I y ^ n) := by
  induction n with
  | zero => simpa using fgAt_top x
  | succ n ih =>
    simp only [pow_succ]
    exact ih.mul h

end FGAt

section FG

variable {I J : X.IdealSheafData}

lemma FG.fg_stalk (h : I.FG) (x : X) : (I.stalk x).FG :=
  (h.fgAt x).fg

end FG

open scoped nonZeroDivisors

end AlgebraicGeometry.Scheme.IdealSheafData
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Smooth_Basic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Smoothness and coordinates on schemes: basics

Local algebra of `FPAt`, `SmoothAt`, `Coord`, `EtaleAt`, `Chart`.
Global smoothness (resp. étaleness) iff smoothness
(resp. étaleness) at all points. See also the `eventually` and
`nhds` lemmas for `SmoothAt` and `EtaleAt`; these identify the
former with the usual Zariski-locally-defined smooth/étale loci.

For composition, the scheme morphisms are taken in diagrammatic
order; the sum-type coordinates are listed as in the ring case,
i.e. coordinates pulled back from the base come first.
-/

section
noncomputable section

open CategoryTheory Filter Topology

namespace AlgebraicGeometry

universe u

variable {X Y Z : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}

namespace Scheme.Hom

variable {x : X}

variable {X' Y' : Scheme.{u}} {f' : X' ⟶ Y'} {i : X' ⟶ X} {j : Y' ⟶ Y} {x' : X'}

variable {ι κ : Type*} {z : ι → X.Os x} {t : κ → Y.Os (f x)}

lemma Coord.comp (hf : f.Coord x z) (hg : g.Coord (f x) t) :
    (f ≫ g).Coord x (Sum.elim (f.mapOs x ∘ t) z) :=
  ⟨hf.fpAt.comp hg.fpAt, by rw [comp_mapOs]; exact hg.formal.comp hf.formal⟩

end Scheme.Hom

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Smooth_Lift
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.Hom.t2Space_an _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.Scheme.pt.complexPlots _root_.AlgebraicGeometry.Scheme.pt.complexTopology _root_.AlgebraicGeometry.Scheme.pt.t2Space _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Smooth coordinates as a lifting property of local points

`Coord.lift` lifts points along nilpotent thickenings of local rings,
with prescribed values for coordinates. `Chart.ext` gives uniqueness.
The converses use the same universe of test local rings as the schemes.

As an application, stability of both `Coord` and `Chart` under base change.
-/

section
noncomputable section

open CategoryTheory Function

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} {f : X ⟶ S} {x : X} {ι : Type*} {z : ι → X.Raw}

open Scheme.pt
variable {A B : Type u} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]

lemma Coord.lift (z : ι → X.Raw) (hf : f.Coord x (fun i ↦ z i x))
    {p : B →+* A} (surj : Function.Surjective p) (nilp : IsNilpotent (RingHom.ker p))
    {r : S.pt B} {a : X.pt A} (hx : a.support = x) (hr : r.map p = f.pt a)
    (v : ι → B) (hv : ∀ i, p (v i) = a.eval (z i)) :
    ∃ b : X.pt B, b.map p = a ∧ f.pt b = r ∧ ∀ i, b.eval (z i) = v i := by
  have := IsLocalHom.of_surjective p surj
  have hs : r.support = f x := by rw [← support_map r p, hr, support_pt, hx]
  have hc : p.comp (r.evalOs' _ hs) = (a.evalOs' x hx).comp (f.mapOs x) := by
    apply ptOs_map_injective
    rw [← ptOs_pt_map, ← map_map, ptOs_map_evalOs', ptOs_map_evalOs', hr]
  obtain ⟨b, hp, hb, hz⟩ := hf.formal.lift surj nilp hc v
    (fun i ↦ (hv i).trans (eval_def' a x hx (z i)))
  have hm : ((X.ptOs x).map b).map p = a := by rw [map_map, hp, ptOs_map_evalOs']
  have hs' : ((X.ptOs x).map b).support = x := by rw [← support_map _ p, hm, hx]
  exact ⟨_, hm, by rw [ptOs_pt_map, hb, ptOs_map_evalOs'],
    fun i ↦ (eval_ptOs_map b hs' (z i)).trans (hz i)⟩

lemma SmoothAt.lift (hf : f.SmoothAt x)
    {p : B →+* A} (surj : Function.Surjective p) (nilp : IsNilpotent (RingHom.ker p))
    {r : S.pt B} {a : X.pt A} (hx : a.support = x) (hr : r.map p = f.pt a) :
    ∃ b : X.pt B, b.map p = a ∧ f.pt b = r := by
  obtain ⟨b, hb, hb', -⟩ := Coord.lift Empty.elim (coord_empty.mpr hf)
    surj nilp hx hr Empty.elim isEmptyElim
  exact ⟨b, hb, hb'⟩

end AlgebraicGeometry.Scheme.Hom
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Smooth_Affine
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.Hom.t2Space_an _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.Scheme.pt.complexPlots _root_.AlgebraicGeometry.Scheme.pt.complexTopology _root_.AlgebraicGeometry.Scheme.pt.t2Space _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Affine-space coordinates

* `AffineSpace.raw`, `homOfRaw`: universal property in terms of
  globally regular raw functions; `AffineSpace.pt` for points.
* `AffineSpace.chart`: the raw functions on (finite-dimensional)
  affine space are coordinates.
* `coord_iff`, `chart_iff` in `AffineSpace`: relative coordinates
  correspond to a smooth (resp. étale) map to affine space near
  the point.
* `Scheme.Hom.Coord.eventually`, `Chart.eventually`: the condition
  that given regular functions form coordinates is open.
* Affine compatibility: `Sp.forall_coord_map_iff`,
  `Scheme.Hom.forall_coord_iff_affine`, `Coord.exists_affine`.
-/

section
noncomputable section
open CategoryTheory Filter Topology

namespace AlgebraicGeometry

universe u v

variable {n : Type u} {S T X Y : Scheme.{u}}

namespace AffineSpace

section pt

variable {A B : Type u} [CommRing A] [CommRing B]

variable [IsLocalRing A]

lemma exists_pt_raw (a : S.pt A) (v : n → A) :
    ∃ b : 𝔸(n; S).pt A, (𝔸(n; S) ↘ S).pt b = a ∧ ∀ i, b.eval (raw S i) = v i :=
  ⟨pt a v, pt_over .., eval_pt_raw _ _⟩

end pt

end AffineSpace

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Blowup_Smooth
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instNonemptyAmbient
attribute [-simp] _root_.AlgebraicGeometry.PSpace.generates_pull_X_hom _root_.AlgebraicGeometry.Scheme.Hom.Tangent.add_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.neg_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_add _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_base _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_one _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sub _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_zero _root_.AlgebraicGeometry.Scheme.Hom.Tangent.smul_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.sub_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.zero_raw _root_.AlgebraicGeometry.Scheme.Hom.dPt_raw _root_.AlgebraicGeometry.Scheme.Hom.isUnit_rawMap _root_.AlgebraicGeometry.Scheme.Hom.relD_raw _root_.AlgebraicGeometry.Scheme.Hom.vertIncl_raw _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptRes _root_.AlgebraicGeometry.Scheme.pt.eval_conj _root_.AlgebraicGeometry.Scheme.pt.eval_ptRes _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.AlgebraicGeometry.Scheme.unitOpen_coe_unit _root_.AlgebraicGeometry.Scheme.unitOpen_mul _root_.AlgebraicGeometry.Scheme.unitOpen_one _root_.AlgebraicGeometry.Scheme.unitOpen_zero _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.pull_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.scale_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principalLine_mul _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.chart_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_hom_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_inv_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.lift_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_hom_raw _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_inv_coord
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Blowing up smooth centers

Local chart formula and compatibility with changing the parameter base.
The chart proof reduces by smooth pullback to affine space.
-/

section
noncomputable section

open CategoryTheory Limits Filter Topology

namespace AlgebraicGeometry.Scheme.IdealSheafData.IsBlowup

open AffineSpace

universe u

variable {S X Y : Scheme.{u}} {I : X.IdealSheafData} {p : Y ⟶ X}
  {f : X ⟶ S}

variable {X' Y' : Scheme.{u}} {p' : Y' ⟶ X'}

variable {ι : Type*} [Finite ι] {C : Set ι}

theorem exists_chart (h : I.IsBlowup p) (y : Y)
    (hf : FGAt (p y) I.stalk) {z : ι → X.Os (p y)} (hc : f.Chart (p y) z)
    (hI : I.stalk (p y) = Ideal.span (Set.range fun j : C ↦ z j.val)) :
    ∃ i ∈ C, ∃ w, blowCoords C i w = p.mapOs y ∘ z ∧ (p ≫ f).Chart y w ∧
      (I.comap p).stalk y = Ideal.span {w i} := by
  obtain ⟨i,hi,w,e,-,hw⟩ := bc h y hf hc.coord hI
  exact ⟨i,hi,w,e,hw hc,exceptional_of_blowCoords y hI hi e⟩

lemma exceptional_coord (h : I.IsBlowup p) (hc : f.SmoothIdeal I) (y : Y)
    (hy : y ∈ (I.comap p).support) :
    ∃ a, (p ≫ f).Coord y (fun _ : Unit ↦ a) ∧ (I.comap p).stalk y = Ideal.span {a} := by
  rw [support_comap] at hy
  obtain ⟨n,_,z,hz,e⟩ := hc.coord (p y) hy
  replace e : I.stalk (p y) =
      Ideal.span (Set.range (z ∘ (Subtype.val : ↑(Set.univ : Set n) → n))) := by
    simpa [Set.range_comp] using e
  obtain ⟨i,-,w,-,hw,ew⟩ := h.exists_coord y (hc.fg.fgAt _) hz e
  exact ⟨w i, hw.restrict (Function.injective_of_subsingleton (fun _ ↦ i)), ew⟩

lemma smoothIdeal (h : I.IsBlowup p) (hc : f.SmoothIdeal I) :
    (p ≫ f).SmoothIdeal (I.comap p) where
  fg := h.isCartier.fg
  coord y hy := by
    obtain ⟨a,ha,e⟩ := h.exceptional_coord hc y hy
    exact ha.smoothIdeal_coord (by rw [Set.range_const, e])

lemma smoothAt (h : I.IsBlowup p) (hc : f.SmoothIdeal I)
    {y : Y} (hy : f.SmoothAt (p y)) : (p ≫ f).SmoothAt y := by
  by_cases he : y ∈ (I.comap p).support
  · exact (h.smoothIdeal hc).smoothAt he
  · rw [support_comap] at he
    exact (h.etaleAt he).smoothAt.comp hy

lemma smooth (h : I.IsBlowup p) (hc : f.SmoothIdeal I) [Smooth f] : Smooth (p ≫ f) :=
  Hom.smooth_iff_forall_smoothAt.mpr fun _ ↦ h.smoothAt hc (f.smoothAt _)

end AlgebraicGeometry.Scheme.IdealSheafData.IsBlowup
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Smooth_TangentDefs
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.Hom.t2Space_an _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.Scheme.pt.complexPlots _root_.AlgebraicGeometry.Scheme.pt.complexTopology _root_.AlgebraicGeometry.Scheme.pt.t2Space _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Relative tangent vectors at points of a scheme

See `RingHom.Tangent` for the underlying derivations. Since we model
at a stalk, application to raw functions (`v.raw`) makes sense on the
nose. This is handy for functoriality and changing the point.
-/

section
noncomputable section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X Y S T : Scheme.{u}} {k : Type u} [CommRing k] [IsLocalRing k]

variable {f : X ⟶ S} {g : Y ⟶ T} {x : X.pt k} {y : Y.pt k}

namespace Tangent

lemma ext_regAt {v w : f.Tangent x}
    (h : ∀ s, X.RegAt x.support s → v.raw s = w.raw s) : v = w := by
  apply RingHom.Tangent.ext
  intro a
  obtain ⟨s, hs, rfl⟩ := X.exists_regAt a
  exact h s hs

lemma ext_raw {v w : f.Tangent x} (h : ∀ s, v.raw s = w.raw s) : v = w :=
  ext_regAt fun s _ ↦ h s

variable (v w : f.Tangent x)

lemma raw_mul (s t : X.Raw) :
    v.raw (s * t) = x.eval s * v.raw t + x.eval t * v.raw s :=
  RingHom.Tangent.leibniz v (s _) (t _)

end Tangent

end AlgebraicGeometry.Scheme.Hom
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Smooth_Tangent
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.Hom.t2Space_an _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.Scheme.pt.complexPlots _root_.AlgebraicGeometry.Scheme.pt.complexTopology _root_.AlgebraicGeometry.Scheme.pt.t2Space _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField
attribute [-simp] _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.ptCoord_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_reindex _root_.AlgebraicGeometry.AffineSpace.pt_over _root_.AlgebraicGeometry.AffineSpace.pt_ptCoord _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfRaw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfVector _root_.AlgebraicGeometry.AffineSpace.rawMap_map _root_.AlgebraicGeometry.AffineSpace.rawMap_reindex _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.PSpace.generates_pull_X_hom _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.ProjectiveLine.mkPt_inj _root_.AlgebraicGeometry.ProjectiveLine.mkPt_map _root_.AlgebraicGeometry.ProjectiveLine.π_pt_mkPt _root_.AlgebraicGeometry.SFT.Hom.pt_map _root_.AlgebraicGeometry.SFT.Hom.pt_over _root_.AlgebraicGeometry.SFT.anConj_symm_val _root_.AlgebraicGeometry.SFT.anConj_val _root_.AlgebraicGeometry.SFT.hom_inv_pt _root_.AlgebraicGeometry.SFT.inv_hom_pt _root_.AlgebraicGeometry.SFT.pt.cast_val _root_.AlgebraicGeometry.SFT.pt.map_val _root_.AlgebraicGeometry.SFT.pt_comp _root_.AlgebraicGeometry.SFT.pt_id _root_.AlgebraicGeometry.SFT.sectionEquiv_hom _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Scheme.Hom.anConj_symm_val _root_.AlgebraicGeometry.Scheme.Hom.anConj_val _root_.AlgebraicGeometry.Scheme.Hom.anOf_val _root_.AlgebraicGeometry.Scheme.Hom.anOpenChart_source _root_.AlgebraicGeometry.Scheme.Hom.anOpenChart_target _root_.AlgebraicGeometry.Scheme.Hom.anSq_val _root_.AlgebraicGeometry.Scheme.Hom.an_val _root_.AlgebraicGeometry.Scheme.Hom.coe_anOpenChart _root_.AlgebraicGeometry.Scheme.Hom.coe_ptOpenChart _root_.AlgebraicGeometry.Scheme.Hom.isUnit_rawMap _root_.AlgebraicGeometry.Scheme.Hom.ptOpenChart_source _root_.AlgebraicGeometry.Scheme.Hom.ptOpenChart_target _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.IdealSheafData.map_germOs_ideal _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_bot _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_comap _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_iSup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_inf _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_ofStalk _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_radical _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_sup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_top _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.pt.conj_conj _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptRes _root_.AlgebraicGeometry.Scheme.pt.evalUnit_map _root_.AlgebraicGeometry.Scheme.pt.eval_conj _root_.AlgebraicGeometry.Scheme.pt.eval_ptRes _root_.AlgebraicGeometry.Scheme.pt.evalΓ_map _root_.AlgebraicGeometry.Scheme.pt.ptRes_map_evalRes _root_.AlgebraicGeometry.Scheme.pt.ptRes_map_evalRes' _root_.AlgebraicGeometry.Scheme.pt.pt_conj _root_.AlgebraicGeometry.Scheme.pt.support_conj _root_.AlgebraicGeometry.Scheme.pt.support_ptRes _root_.AlgebraicGeometry.Scheme.pt.val_evalUnit _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.AlgebraicGeometry.Scheme.unitOpen_coe_unit _root_.AlgebraicGeometry.Scheme.unitOpen_mul _root_.AlgebraicGeometry.Scheme.unitOpen_one _root_.AlgebraicGeometry.Scheme.unitOpen_zero _root_.AlgebraicGeometry.Sp.pt_conj _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.pull_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.scale_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principalLine_mul _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.chart_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_hom_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_inv_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.lift_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_hom_raw _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_inv_coord
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Tangent vectors and dual-number points of schemes

Also change of coefficients, compatibility with fiber products,
and finite-dimensionality.
-/

section
noncomputable section

open scoped DualNumber

namespace AlgebraicGeometry.Scheme.Hom

open CategoryTheory Scheme.pt DualNumber

universe u

variable {X S : Scheme.{u}} {k ℓ : Type u} [CommRing k] [CommRing ℓ]
    [IsLocalRing k] [IsLocalRing ℓ]
    {f : X ⟶ S} {x : X.pt k} {y : X.pt ℓ}

namespace Tangent

variable (v : f.Tangent x)

lemma pt_dualPt : f.pt v.dualPt = (f.pt x).map (algebraMap k _) := by
  rw [dualPt, pt_map, pt_ptOs, map_map, RingHom.Tangent.dualHom_comp,
    ← map_map, ← map_map, ← pt_ptOs, ← pt_map _ (X.ptOs _), ptOs_map_evalOs]

lemma eval_dualPt (s : X.Raw) :
    v.dualPt.eval s = (⟨x.eval s, v.raw s⟩ : k[ε]) := by
  rw [eval_def' _ _ v.support_dualPt]
  unfold dualPt
  erw [evalOs'_ptOs_map]
  rfl

lemma dualPt_injective : Function.Injective (dualPt : f.Tangent x → _) :=
  fun _ _ h ↦ RingHom.Tangent.dualHom_injective (ptOs_map_injective x.support h)

lemma exists_dualPt (d : X.pt k[ε]) (hd : d.map (red k) = x)
    (hf : f.pt d = (f.pt x).map (algebraMap k _)) :
    ∃ v : f.Tangent x, v.dualPt = d := by
  have hs : d.support = x.support := by rw [← support_map d (red k), hd]
  have h1 : (red k).comp (d.evalOs' _ hs) = x.evalOs := by
    apply ptOs_map_injective
    rw [← map_map, ptOs_map_evalOs', hd, ptOs_map_evalOs]
  have h2 : (d.evalOs' _ hs).comp (f.mapOs x.support) =
      (algebraMap k _).comp (x.evalOs.comp (f.mapOs x.support)) := by
    apply ptOs_map_injective
    rw [← map_map, ← pt_ptOs, ← pt_map, ptOs_map_evalOs', hf,
      ← map_map, ← map_map, ← pt_ptOs, ← pt_map _ (X.ptOs _), ptOs_map_evalOs]
  obtain ⟨v, hv⟩ := RingHom.Tangent.exists_dualHom _ h1 h2
  exact ⟨v, by rw [dualPt, hv, ptOs_map_evalOs']⟩

lemma zero_dualPt : (0 : f.Tangent x).dualPt = x.map (algebraMap k _) := by
  have hd : (0 : f.Tangent x).dualHom = (algebraMap k _).comp x.evalOs := by
    ext <;> simp
  rw [dualPt, hd, ← map_map, ptOs_map_evalOs]

end Tangent

open scoped TensorProduct

section square

variable {Y T : Scheme.{u}} {g : Y ⟶ T} {w : Y.pt k}

lemma dPt_dualPt (a : X ⟶ Y) (b : S ⟶ T) (h : a ≫ g = f ≫ b)
    (e : a.pt x = w) (v : f.Tangent x) :
    (a.dPt b h e v).dualPt = a.pt v.dualPt := by
  subst w
  apply eq_of_eval _ _ (by rw [Tangent.support_dualPt, support_pt, support_pt,
    Tangent.support_dualPt])
  intro s
  rw [Tangent.eval_dualPt, eval_pt, dPt_raw, eval_pt, Tangent.eval_dualPt]


omit [IsLocalRing k] in
private lemma pb_ext {a : X ⟶ Y} {b : S ⟶ T} (sq : IsPullback a f g b)
    {p q : X.pt k} (h : a.pt p = a.pt q) (h' : f.pt p = f.pt q) : p = q :=
  Scheme.pt.ext (sq.hom_ext (congrArg Scheme.pt.hom h) (congrArg Scheme.pt.hom h'))

omit [IsLocalRing k] in
private lemma pb_dual {a : X ⟶ Y} {b : S ⟶ T} (sq : IsPullback a f g b)
    {p : Y.pt k[ε]} {q : S.pt k[ε]} (hp : p.map (red k) = a.pt x)
    (hq : q.map (red k) = f.pt x) (he : g.pt p = b.pt q) :
    ∃ d : X.pt k[ε], d.map (red k) = x ∧ a.pt d = p ∧ f.pt d = q := by
  let d : X.pt k[ε] := ⟨sq.lift _ _ (congrArg Scheme.pt.hom he)⟩
  have ha : a.pt d = p := Scheme.pt.ext (sq.lift_fst ..)
  have hf : f.pt d = q := Scheme.pt.ext (sq.lift_snd ..)
  exact ⟨d, pb_ext sq (by rw [pt_map, ha, hp]) (by rw [pt_map, hf, hq]), ha, hf⟩

lemma relD_dualPt (a : X ⟶ Y) {g : Y ⟶ S} (h : a ≫ g = f)
    (hx : a.pt x = w) (v : f.Tangent x) :
    (a.relD h hx v).dualPt = a.pt v.dualPt :=
  dPt_dualPt ..

lemma bijective_prod_relD {a : X ⟶ Y} {b : X ⟶ T} {g : Y ⟶ S} {q : T ⟶ S}
    (sq : IsPullback a b g q)
    (ha : a ≫ g = f) (hb : b ≫ q = f) {z : T.pt k}
    (hw : a.pt x = w) (hz : b.pt x = z) :
    Function.Bijective ((a.relD ha hw).prod (b.relD hb hz)) := by
  subst w z
  constructor
  · intro u v e
    apply Tangent.dualPt_injective
    simp only [LinearMap.prod_apply, Function.prod, Prod.mk.injEq] at e
    exact pb_ext sq
      (by simpa only [relD_dualPt] using congrArg Tangent.dualPt e.1)
      (by simpa only [relD_dualPt] using congrArg Tangent.dualPt e.2)
  · rintro ⟨u, v⟩
    obtain ⟨d, hd, h1, h2⟩ := pb_dual sq u.map_red_dualPt v.map_red_dualPt
      (by rw [Tangent.pt_dualPt, Tangent.pt_dualPt, ← pt_comp, ← pt_comp, sq.w])
    have hf : f.pt d = (f.pt x).map (algebraMap k _) := by
      rw [← ha, pt_comp, h1, Tangent.pt_dualPt, pt_comp]
    obtain ⟨t, rfl⟩ := Tangent.exists_dualPt d hd hf
    refine ⟨t, ?_⟩
    rw [LinearMap.prod_apply, Function.prod, Prod.mk.injEq]
    exact ⟨Tangent.dualPt_injective (by rw [relD_dualPt, h1]),
      Tangent.dualPt_injective (by rw [relD_dualPt, h2])⟩

lemma SmoothAt.surjective_relD {a : X ⟶ Y} {g : Y ⟶ S} (h : a ≫ g = f)
    (hx : a.pt x = w) (ha : a.SmoothAt x.support) :
    Function.Surjective (a.relD h hx) := by
  subst w
  intro v
  obtain ⟨d, hd, he⟩ := ha.lift (p := red k) red_surjective red_nilpotent
    (a := x) rfl v.map_red_dualPt
  have hf : f.pt d = (f.pt x).map (algebraMap k _) := by
    rw [← h, pt_comp, he, Tangent.pt_dualPt, pt_comp]
  obtain ⟨u, rfl⟩ := Tangent.exists_dualPt d hd hf
  exact ⟨u, Tangent.dualPt_injective (by rw [relD_dualPt, he])⟩

lemma vertIncl_injective (a : X ⟶ Y) (g : Y ⟶ S) (h : a ≫ g = f)
    (x : X.pt k) : Function.Injective (a.vertIncl g h x) := fun _ _ e ↦
  Tangent.ext_raw fun s ↦ by
    rw [← vertIncl_raw a g h, e, vertIncl_raw]

lemma exact_vertIncl_relD (a : X ⟶ Y) (g : Y ⟶ S) (h : a ≫ g = f)
    (hx : a.pt x = w) :
    Function.Exact (a.vertIncl g h x) (a.relD h hx) := by
  subst w
  intro v
  constructor
  · intro e
    have hd : a.pt v.dualPt = (a.pt x).map (algebraMap k _) := by
      simpa only [relD_dualPt, Tangent.zero_dualPt] using congrArg Tangent.dualPt e
    obtain ⟨t, ht⟩ := Tangent.exists_dualPt v.dualPt v.map_red_dualPt hd
    exact ⟨t, Tangent.dualPt_injective (by rw [vertIncl, dPt_dualPt, pt_id, ht])⟩
  · rintro ⟨t, rfl⟩
    exact Tangent.ext_raw fun s ↦ by simp

end square

end AlgebraicGeometry.Scheme.Hom
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Smooth_Rdim
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.Hom.t2Space_an _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.Scheme.pt.complexPlots _root_.AlgebraicGeometry.Scheme.pt.complexTopology _root_.AlgebraicGeometry.Scheme.pt.t2Space _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture
attribute [-simp] _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfRaw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfVector _root_.AlgebraicGeometry.AffineSpace.rawMap_map _root_.AlgebraicGeometry.AffineSpace.rawMap_reindex _root_.AlgebraicGeometry.PSpace.generates_pull_X_hom _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Scheme.Hom.isUnit_rawMap _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.IdealSheafData.map_germOs_ideal _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_bot _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_comap _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_iSup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_inf _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_ofStalk _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_radical _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_sup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_top _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptRes _root_.AlgebraicGeometry.Scheme.pt.eval_conj _root_.AlgebraicGeometry.Scheme.pt.eval_ptRes _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.AlgebraicGeometry.Scheme.unitOpen_coe_unit _root_.AlgebraicGeometry.Scheme.unitOpen_mul _root_.AlgebraicGeometry.Scheme.unitOpen_one _root_.AlgebraicGeometry.Scheme.unitOpen_zero _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.pull_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.scale_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principalLine_mul _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.chart_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_hom_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_inv_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.lift_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_hom_raw _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_inv_coord
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Relative dimension at smooth points

Here we relate the (differential) definition of `rdim` to
tangent spaces, and use tangent spaces to compute it.
-/

section

open Module
open scoped TensorProduct KaehlerDifferential

namespace AlgebraicGeometry.Scheme.Hom

open CategoryTheory

universe u

variable {X S T : Scheme.{u}} {f : X ⟶ S} {g : S ⟶ T} {x : X}
variable {A : Type u} [CommRing A] [IsLocalRing A] {a : X.pt A}

lemma SmoothAt.basis_tangent (h : f.SmoothAt a.support) :
    Nonempty (Basis (Fin (f.rdim a.support)) A (f.Tangent a)) :=
  h.formal.basis_tangent h.fpAt.essFiniteType a.evalOs

lemma SmoothAt.finrank_tangent (h : f.SmoothAt a.support) :
    finrank A (f.Tangent a) = f.rdim a.support :=
  h.formal.finrank_tangent h.fpAt.essFiniteType a.evalOs

lemma EtaleAt.rdim (h : f.EtaleAt x) : f.rdim x = 0 := by
  simpa using ((chart_empty (z := Empty.elim)).mpr h).rdim

private lemma rdim_comp_support (hf : f.SmoothAt a.support) (hg : g.SmoothAt (f a.support)) :
    (f ≫ g).rdim a.support = f.rdim a.support + g.rdim (f a.support) := by
  have hg' : g.SmoothAt (f.pt a).support := by rwa [pt.support_pt]
  obtain ⟨b⟩ := hf.basis_tangent
  obtain ⟨c⟩ := hg'.basis_tangent
  have : Module.Free A (g.Tangent (f.pt a)) := Module.Free.of_basis c
  obtain ⟨l, hl⟩ := Module.projective_lifting_property _ LinearMap.id
    (hf.surjective_relD (g := g) rfl rfl)
  obtain ⟨e, _⟩ := (exact_vertIncl_relD f g rfl rfl).splitSurjectiveEquiv
    (vertIncl_injective f g _ _) ⟨l, hl⟩
  rw [← (hf.comp hg).finrank_tangent, e.finrank_eq, finrank_eq_card_basis (b.prod c)]
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, pt.support_pt]

lemma SmoothAt.rdim_comp (hf : f.SmoothAt x) (hg : g.SmoothAt (f x)) :
    (f ≫ g).rdim x = f.rdim x + g.rdim (f x) := by
  rw [← pt.support_ptOs x] at hf hg ⊢
  exact rdim_comp_support hf hg

end AlgebraicGeometry.Scheme.Hom
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Smooth_Criterion
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Smooth coordinates, charts and the tangent criterion

* Every partial coordinate system is finite and can be extended to a chart:
  `Coord.finite`, `Coord.exists_chart`. In particular a smooth morphism
  has étale coordinates locally: `SmoothAt.exists_chart`, `SmoothAt.exists_affineSpace`.
  Relative dimension is locally constant.
* At a smooth point, the coordinate property is equivalent to surjectivity
  on tangent spaces, the chart property to bijectivity. Similarly for
  smoothness and étaleness of any morphism between smooth schemes,
  `smoothAt_iff_surjective_relD`, `etaleAt_iff_bijective_relD`.
  These tests work even with points valued in a local ring.
-/

section
noncomputable section

open CategoryTheory Filter Topology

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X S Y : Scheme.{u}} {f : X ⟶ S} {x : X}
  {ι : Type*} {z : ι → X.Os x}

lemma Coord.card_le (h : f.Coord x z) : Nat.card ι ≤ f.rdim x :=
  h.formal.card_le h.fpAt.essFiniteType

lemma Chart.rdim_eq (h : f.Chart x z) : f.rdim x = Nat.card ι :=
  h.formal.rdim_eq

lemma SmoothAt.eventually_rdim (h : f.SmoothAt x) :
    ∀ᶠ y in 𝓝 x, f.rdim y = f.rdim x := by
  obtain ⟨z, hz, hc⟩ := h.exists_chart_raw
  exact (hc.eventually z hz).mono fun y hy => hy.rdim.trans (Nat.card_fin _)

lemma isLocallyConstant_rdim (f : X ⟶ S) [Smooth f] :
    IsLocallyConstant f.rdim :=
  (IsLocallyConstant.iff_eventually_eq _).mpr fun x => (f.smoothAt x).eventually_rdim

end AlgebraicGeometry.Scheme.Hom
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Smooth_SNCBasic
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Basic properties of relative strict normal crossings

Local predicate `f.SNCAt x D`, stability and locality of `f.SNC D`.
Includes an affine criterion, Cartier property and a basic spreading-out lemma.
-/

section
noncomputable section

open CategoryTheory Filter Topology
open scoped nonZeroDivisors

namespace AlgebraicGeometry.Scheme.Hom

open IdealSheafData

universe u

variable {X Y S T : Scheme.{u}} {ι κ : Type*}

variable {f : X ⟶ S} {x : X} {D : ι → X.IdealSheafData}

lemma sncAt_empty [IsEmpty ι] : f.SNCAt x D ↔ f.SmoothAt x :=
  ⟨SNCAt.smoothAt, fun h ↦
    ⟨inferInstance, isEmptyElim, isEmptyElim, coord_empty.mpr h, isEmptyElim⟩⟩

lemma snc_empty [IsEmpty ι] : f.SNC D ↔ Smooth f := by
  simp only [snc_iff, sncAt_empty, smooth_iff_forall_smoothAt]

variable {E : κ → X.IdealSheafData}

variable {g : S ⟶ T}

variable {i : Y ⟶ X} {p : Y ⟶ T} {y : Y}

variable {j : T ⟶ S}

variable {B : κ → S.IdealSheafData}

section spread

/-! Descent through morphisms inducing isomorphisms on stalks,
for spreading out the SNC property. -/

open Scheme.pt

variable {A : Type u} [CommRing A] [IsLocalRing A]

lemma bijective_mapOs_flat (f : X ⟶ S) [Flat f] [SurjectiveOnStalks f] (x : X) :
    Function.Bijective (f.mapOs x) :=
  ⟨(f.faithfullyFlat_mapOs x).injective, SurjectiveOnStalks.stalkMap_surjective f x⟩

end spread

end AlgebraicGeometry.Scheme.Hom
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Blowup_Dim
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Relative dimension of blowup in smooth setting -/

section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.IdealSheafData.IsBlowup

universe u

variable {X Y E S : Scheme.{u}} {f : X ⟶ S} {p : Y ⟶ X} {I : X.IdealSheafData}

private lemma range_sum {ι κ R : Type*} (a : ι → R) (b : κ → R) :
    Set.range (fun i : Set.range Sum.inl => Sum.elim a b i.val) = Set.range a := by
  ext x
  constructor
  · rintro ⟨⟨_,i,rfl⟩, rfl⟩; exact ⟨i,rfl⟩
  · rintro ⟨i,rfl⟩; exact ⟨⟨_,i,rfl⟩,rfl⟩

lemma rdim (b : I.IsBlowup p) (hs : f.SmoothIdeal I)
    (y : Y) (hf : f.SmoothAt (p y)) :
    (p ≫ f).rdim y = f.rdim (p y) := by
  by_cases h : p y ∈ I.support
  · obtain ⟨ι,_,z,hz,e⟩ := hs.coord (p y) h
    obtain ⟨t,hc⟩ := hz.exists_chart
    rw [← range_sum z t] at e
    obtain ⟨_,_,_,_,hc',_⟩ := b.exists_chart y (hs.fg.fgAt _) hc e
    exact hc'.rdim_eq.trans hc.rdim_eq.symm
  · have he := b.etaleAt h
    rw [he.smoothAt.rdim_comp hf, he.rdim, zero_add]

end AlgebraicGeometry.Scheme.IdealSheafData.IsBlowup
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Blowup_Projection
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.PSpace.compactSpace_absolute _root_.AlgebraicGeometry.PSpace.instIsClosedImmersionSegreOfFinite _root_.AlgebraicGeometry.PSpace.isSeparated_absolute _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.instIsProjectiveFstSchemeOfFinite _root_.AlgebraicGeometry.instIsQuasiProjectiveFstSchemeOfFinite _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Projection to projective space from a blowup

When a family of sections generates an ideal that becomes effective Cartier,
the corresponding map to projective space exists on the blowup.

* `PSpace.Incidence`: cross-relations for sections (not necessarily generating)
* `IsBlowup.exists_incidence`
* `IsBlowup.originProjection` blowing up the origin of affine space
-/

section
noncomputable section

open CategoryTheory OAI.NumberTheory.Transcendence
open scoped nonZeroDivisors

namespace AlgebraicGeometry

open Scheme IdealSheafData

variable {T T' : Scheme.{0}} {ι : Type}

namespace PSpace

variable {f g : T ⟶ PSpace ι} {s t : ι → T.Raw}

lemma Incidence.lineMap_isomorphic (h : Incidence f s)
    {L M : T.Line} {e : T.Raw} (he : L.Reg e)
    (hr : ∀ x, e x ∈ (T.Os x)⁰)
    (hs : ∀ i, (L * M).Reg (s i))
    (heq : ∀ x, Ideal.span (Set.range fun i ↦ s i x) = Ideal.span {e x}) :
    (f.lineMap (O1 ι)).Isomorphic M := by
  obtain ⟨t,ht,et⟩ := generates_of_span he hr hs heq
  exact ((h.of_scale hr et).hasCoords ht.exists_isUnit).lineMap_isomorphic ht.reg

end PSpace

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Ideal_Colon
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Ideal quotients -/

section
noncomputable section

open CategoryTheory
open scoped nonZeroDivisors

namespace Ideal

variable {R S : Type*} [CommRing R] [CommRing S]

variable {I J K : Ideal R}

lemma quotBy_mul_le : I.quotBy J * J ≤ I :=
  le_quotBy_iff.mp le_rfl

lemma quotBy_mono {I' J' : Ideal R} (h : I ≤ I') (h' : J' ≤ J) :
    I.quotBy J ≤ I'.quotBy J' :=
  le_quotBy_iff.mpr ((mul_mono le_rfl h').trans (quotBy_mul_le.trans h))

variable (I J K)

lemma quotBy_top : I.quotBy ⊤ = I :=
  le_antisymm (by simpa using (quotBy_mul_le (I := I) (J := ⊤))) le_quotBy

end Ideal

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u

variable {X : Scheme.{u}} {x : X}

lemma FGAt.quotBy {I J : IdealFamily X} [IsLocallyNoetherian X]
    (h : FGAt x I) (h' : FGAt x J) :
    FGAt x (fun y ↦ (I y).quotBy (J y)) :=
  (h.qcAt.quotBy h').fgAt

end AlgebraicGeometry.Scheme.IdealSheafData
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Proj_Ample
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.IsQuasiProjective.comp _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.PSpace.instIsClosedImmersionSegreOfFinite _root_.AlgebraicGeometry.ProjectiveLine.instIsProperπ _root_.AlgebraicGeometry.SFT.instCompactSpaceCarrierCarrierCommRingCatX _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.AlgebraicGeometry.instContainsIdentitiesSchemeIsQuasiProjective _root_.AlgebraicGeometry.instIsMultiplicativeSchemeIsQuasiProjective _root_.AlgebraicGeometry.instIsProjectiveFstSchemeOfFinite _root_.AlgebraicGeometry.instIsQuasiProjectiveFstSchemeOfFinite _root_.AlgebraicGeometry.instIsQuasiProjectiveOfIsIsoScheme _root_.AlgebraicGeometry.instIsQuasiProjectiveOverSchemeAffineSpaceInferInstanceOverClassOfFinite _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture
attribute [-simp] _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfRaw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfVector _root_.AlgebraicGeometry.AffineSpace.rawMap_map _root_.AlgebraicGeometry.AffineSpace.rawMap_reindex _root_.AlgebraicGeometry.Scheme.Hom.Tangent.add_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.neg_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_add _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_base _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_one _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sub _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_zero _root_.AlgebraicGeometry.Scheme.Hom.Tangent.smul_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.sub_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.zero_raw _root_.AlgebraicGeometry.Scheme.Hom.dPt_raw _root_.AlgebraicGeometry.Scheme.Hom.eval_spCoord _root_.AlgebraicGeometry.Scheme.Hom.relD_raw _root_.AlgebraicGeometry.Scheme.Hom.spCoord_ofSpCoord _root_.AlgebraicGeometry.Scheme.Hom.vertIncl_raw _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.IdealSheafData.map_germOs_ideal _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_bot _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_comap _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_iSup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_inf _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_ofStalk _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_radical _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_sup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_top _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptOs _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptOs_map _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptRes _root_.AlgebraicGeometry.Scheme.pt.eval_conj _root_.AlgebraicGeometry.Scheme.pt.eval_ptOs _root_.AlgebraicGeometry.Scheme.pt.eval_ptRes _root_.AlgebraicGeometry.Scheme.pt.ptOs_map_evalOs _root_.AlgebraicGeometry.Scheme.pt.ptOs_map_evalOs' _root_.AlgebraicGeometry.Scheme.pt.support_ptOs _root_.AlgebraicGeometry.Sp.eval_raw _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.frob_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.detPiLine_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.homOfLine_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.tensorTwist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.twRegAt_one _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.chart_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_hom_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_inv_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.lift_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_hom_raw _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_inv_coord _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLineOfEq_stalk_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Ample line bundles

Ample and globally generated are absolute notions; very ample is relative
to a base, and uses an immersion into a **finite trivial** projective space.

Basic properties, such as the characterization of ample: some power is the
pullback of O(1) by an **affine** morphism to projective space (in particular
X is separated). We also include the characterization of quasi-affineness by
ampleness of the trivial bundle.
-/

section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry OAI.NumberTheory.Transcendence TopologicalSpace

variable {X Y Z S : Scheme.{0}}

namespace OAI.NumberTheory.Transcendence.LineBundle

variable {L M : X.Line} {ι : Type}

theorem Reg.isAffineHom {s : X.Raw} (h : L.Reg s) :
    IsAffineHom (X.unitOpen s).ι := by
  apply isAffineHom_of_forall_exists_isAffineOpen
  intro x
  obtain ⟨u, hu⟩ := L.exists_frame' x
  obtain ⟨W, hw, hu⟩ := hu.exists_regOn
  obtain ⟨V, ha, hv, hw⟩ := exists_isAffineOpen_mem_and_subset (X := X) hw
  refine ⟨V, hv, ha, ?_⟩
  have hr := (hu.mono hw).frame_iff'.mp (h.regOn _)
  have he := hr.unitOpen_eq
  rw [Scheme.unitOpen_mul, Scheme.unitOpen_coe_unit, top_inf_eq] at he
  rw [← Scheme.Hom.isAffineOpen_iff_of_isOpenImmersion (X.unitOpen s).ι,
    Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_comm, he]
  exact ha.basicOpen _

theorem Reg.isAffineOpen_inf {s : X.Raw} (h : L.Reg s) {U : X.Opens}
    (ha : IsAffineOpen U) : IsAffineOpen (U ⊓ X.unitOpen s) := by
  have := h.isAffineHom
  have := ha.preimage (X.unitOpen s).ι
  rwa [← Scheme.Hom.isAffineOpen_iff_of_isOpenImmersion (X.unitOpen s).ι,
    Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_comm] at this

theorem IsAmple.of_isomorphic (h : L.IsAmple) (e : L.Isomorphic M) : M.IsAmple where
  compactSpace := h.compactSpace
  exists_affine x := by
    obtain ⟨n, hn, s, hs, hx, ha⟩ := h.exists_affine x
    obtain ⟨u, hu⟩ := isomorphic_iff.mp (e.pow n)
    refine ⟨n, hn, ?_⟩
    rw [← hu]
    exact ⟨u.val * s, reg_principalLine_mul.mpr hs,
      (Pi.isUnit_iff.mp u.isUnit x).mul hx, by simpa⟩

theorem IsVeryAmple.of_isomorphic {f : X ⟶ S} (h : L.IsVeryAmple f)
    (e : L.Isomorphic M) : M.IsVeryAmple f :=
  let ⟨_, _, _, i, j⟩ := h
  ⟨_, ‹_›, _, i, j.trans e⟩

theorem GloballyGenerated.pull (h : L.GloballyGenerated) (f : Y ⟶ X) :
    (f.lineMap L).GloballyGenerated :=
  fun y =>
    let ⟨_, hs, hu⟩ := h (f y)
    ⟨_, hs.pull f, hu.map (f.mapOs y)⟩

theorem IsAmple.pull_affine (h : L.IsAmple) (f : Y ⟶ X) [IsAffineHom f] :
    (f.lineMap L).IsAmple where
  compactSpace :=
    have := h.compactSpace
    QuasiCompact.compactSpace_of_compactSpace f
  exists_affine y := by
    obtain ⟨n, hn, s, hs, hu, ha⟩ := h.exists_affine (f y)
    refine ⟨n, hn, f.rawMap s, ?_, hu.map (f.mapOs y), ?_⟩
    · rw [← map_pow]
      exact hs.pull f
    · rw [← hs.preimage_unitOpen]
      exact ha.preimage f

theorem IsAmple.pow (h : L.IsAmple) {m : ℕ} (hm : 0 < m) :
    (L ^ m).IsAmple where
  compactSpace := h.compactSpace
  exists_affine x := by
    obtain ⟨n, hn, s, hs, hu, ha⟩ := h.exists_affine x
    refine ⟨n, hn, s ^ m, ?_, hu.pow _, ?_⟩
    · rw [pow_right_comm]
      exact hs.pow m
    · rwa [X.unitOpen_pow s hm.ne']

theorem isAmple_pow_iff {m : ℕ} (hm : 0 < m) :
    (L ^ m).IsAmple ↔ L.IsAmple := by
  refine ⟨fun h => ⟨h.compactSpace, fun x => ?_⟩, fun h => h.pow hm⟩
  obtain ⟨n, hn, s, hs, hu, ha⟩ := h.exists_affine x
  exact ⟨m*n, Nat.mul_pos hm hn, s, by rwa [pow_mul], hu, ha⟩

private theorem finite_cover [CompactSpace X] (U : X → X.Opens)
    (h : ∀ x, x ∈ U x) : ∃ t : Finset X, ∀ x : X, ∃ i : t, x ∈ U i := by
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun x => (U x : Set X)) (fun x => (U x).isOpen)
    (fun x _ => Set.mem_iUnion.mpr ⟨x, h x⟩)
  refine ⟨t, fun x => ?_⟩
  obtain ⟨y, hy, hx⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
  exact ⟨⟨y, hy⟩, hx⟩

theorem exists_generates_of_forall [CompactSpace X] (P : X.Raw → Prop)
    (h : ∀ x : X, ∃ s : X.Raw, L.Reg s ∧ IsUnit (s x) ∧ P s) :
    ∃ (σ : Type) (_ : Finite σ) (s : σ → X.Raw),
      L.Generates s ∧ ∀ i, P (s i) := by
  choose s hs hu hp using h
  obtain ⟨t, ht⟩ := finite_cover (fun x => X.unitOpen (s x))
    (fun x => (hs x).mem_unitOpen.mpr (hu x))
  refine ⟨t, inferInstance, fun i => s i, ⟨fun i => hs i, fun x => ?_⟩, fun i => hp i⟩
  obtain ⟨i, hi⟩ := ht x
  exact ⟨i, Scheme.isUnit_of_mem_unitOpen hi⟩

theorem exists_generates_pow_of_forall [CompactSpace X] (P : X.Opens → Prop)
    (h : ∀ x : X, ∃ n : ℕ, 0 < n ∧ ∃ s : X.Raw,
      (L ^ n).Reg s ∧ IsUnit (s x) ∧ P (X.unitOpen s)) :
    ∃ n : ℕ, 0 < n ∧ ∃ (σ : Type) (_ : Finite σ) (s : σ → X.Raw),
      (L ^ n).Generates s ∧ ∀ i, P (X.unitOpen (s i)) := by
  choose d hd s hs hu hp using h
  obtain ⟨t, ht⟩ := finite_cover (fun x => X.unitOpen (s x))
    (fun x => (hs x).mem_unitOpen.mpr (hu x))
  let n := ∏ i ∈ t, d i
  have hn : 0 < n := Finset.prod_pos fun i _ => hd i
  refine ⟨n, hn, exists_generates_of_forall (fun s => P (X.unitOpen s)) fun x => ?_⟩
  obtain ⟨i, hi⟩ := ht x
  obtain ⟨k, hk⟩ : d i ∣ n := Finset.dvd_prod_of_mem d i.property
  have : k ≠ 0 := fun e => hn.ne' (by rw [hk, e, mul_zero])
  exact ⟨s i ^ k, by rw [hk, pow_mul]; exact (hs i).pow k,
    (Scheme.isUnit_of_mem_unitOpen hi).pow k,
    by rw [X.unitOpen_pow _ this]; exact hp i⟩

theorem IsAmple.exists_generates (h : L.IsAmple) :
    ∃ n : ℕ, 0 < n ∧ ∃ (σ : Type) (_ : Finite σ) (s : σ → X.Raw),
      (L ^ n).Generates s ∧ ∀ i, IsAffineOpen (X.unitOpen (s i)) :=
  have := h.compactSpace
  exists_generates_pow_of_forall IsAffineOpen h.exists_affine

end OAI.NumberTheory.Transcendence.LineBundle

namespace AlgebraicGeometry.PSpace

variable (ι : Type) [Finite ι]

theorem isAmple_O1 : (O1 ι).IsAmple where
  compactSpace := inferInstance
  exists_affine x := by
    obtain ⟨i, hi⟩ := (generates_X ι).exists_isUnit x
    exact ⟨1, Nat.one_pos, X i, by rw [pow_one]; exact reg_X i, hi,
      by rw [unitOpen_X]; exact isAffineOpen_chart i⟩

end AlgebraicGeometry.PSpace

namespace OAI.NumberTheory.Transcendence.LineBundle

variable {L : X.Line} {ι : Type}

theorem Generates.isAffineHom_iff {s : ι → X.Raw} (h : L.Generates s) :
    IsAffineHom h.hom ↔ ∀ i, IsAffineOpen (X.unitOpen (s i)) := by
  simp_rw [← h.preimage_chart]
  constructor
  · exact fun _ i => (PSpace.isAffineOpen_chart i).preimage _
  · exact fun ha => isAffineHom_of_forall_exists_isAffineOpen _ fun x =>
      let ⟨i, hi⟩ := PSpace.exists_mem_chart x
      ⟨_, hi, PSpace.isAffineOpen_chart i, ha i⟩

theorem isAmple_iff_affine :
    L.IsAmple ↔ ∃ n : ℕ, 0 < n ∧ ∃ (σ : Type) (_ : Finite σ) (g : X ⟶ PSpace σ),
      IsAffineHom g ∧ (g.lineMap (PSpace.O1 σ)).Isomorphic (L ^ n) := by
  constructor
  · intro h
    obtain ⟨n, hn, σ, _, _, h, ha⟩ := h.exists_generates
    exact ⟨n, hn, σ, ‹_›, h.hom, h.isAffineHom_iff.mpr ha, h.hom_lineMap⟩
  · rintro ⟨_, hn, σ, _, g, _, e⟩
    exact (isAmple_pow_iff hn).mp (((PSpace.isAmple_O1 σ).pull_affine g).of_isomorphic e)

theorem IsAmple.isSeparated (h : L.IsAmple) : X.IsSeparated := by
  obtain ⟨_, _, _, _, g, _, _⟩ := isAmple_iff_affine.mp h
  constructor
  rw [← terminal.comp_from g]
  infer_instance

theorem isVeryAmple_iff {f : X ⟶ S} :
    L.IsVeryAmple f ↔ ∃ (σ : Type) (_ : Finite σ) (s : σ → X.Raw) (h : L.Generates s),
      IsImmersion (prod.lift f h.hom) := by
  constructor
  · rintro ⟨σ, hσ, g, hg, e⟩
    obtain ⟨u, rfl⟩ := isomorphic_iff.mp e
    exact ⟨σ, hσ, _, (PSpace.generates_pull_X g).scale u,
      by rwa [(PSpace.generates_pull_X g).scale_hom u, PSpace.generates_pull_X_hom g]⟩
  · rintro ⟨_, hσ, _, h, hg⟩
    exact ⟨_, hσ, _, hg, h.hom_lineMap⟩

variable {f : X ⟶ S}

theorem IsVeryAmple.isQuasiProjective [QuasiCompact f] (h : L.IsVeryAmple f) :
    IsQuasiProjective f :=
  let ⟨_, hσ, _, hi, _⟩ := h
  ⟨⟨_, hσ, _, hi⟩, inferInstance⟩

theorem IsVeryAmple.exists_closed [IsProper f] (h : L.IsVeryAmple f) :
    ∃ (σ : Type) (_ : Finite σ) (g : X ⟶ PSpace σ),
      IsClosedImmersion (prod.lift f g) ∧ (g.lineMap (PSpace.O1 σ)).Isomorphic L := by
  obtain ⟨_, hσ, g, _, e⟩ := h
  have : IsProper (prod.lift f g) :=
    (IsProper.comp_iff (g := prod.fst)).mp (by rw [prod.lift_fst]; infer_instance)
  exact ⟨_, hσ, g, ⟨⟨(prod.lift f g).isEmbedding,
    (prod.lift f g).isClosedMap.isClosed_range⟩⟩, e⟩

end OAI.NumberTheory.Transcendence.LineBundle

namespace AlgebraicGeometry

theorem IsQuasiProjective.exists_isVeryAmple (f : X ⟶ S) [h : IsQuasiProjective f] :
    ∃ L : X.Line, L.IsVeryAmple f :=
  let ⟨_, hσ, _, hi⟩ := h.embedding
  ⟨_, _, hσ, _, hi, .refl _⟩

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Blowup_RelAmple
attribute [-instance] _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.PSpace.instIsClosedImmersionSegreOfFinite _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.instIsProjectiveFstSchemeOfFinite _root_.AlgebraicGeometry.instIsQuasiProjectiveFstSchemeOfFinite _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture
attribute [-simp] _root_.AlgebraicGeometry.PSpace.segre_preimage_chart _root_.AlgebraicGeometry.Scheme.Hom.Tangent.add_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.neg_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_add _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_base _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_one _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sub _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_zero _root_.AlgebraicGeometry.Scheme.Hom.Tangent.smul_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.sub_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.zero_raw _root_.AlgebraicGeometry.Scheme.Hom.dPt_raw _root_.AlgebraicGeometry.Scheme.Hom.relD_raw _root_.AlgebraicGeometry.Scheme.Hom.vertIncl_raw _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptRes _root_.AlgebraicGeometry.Scheme.pt.eval_conj _root_.AlgebraicGeometry.Scheme.pt.eval_ptRes _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.deg0_rawMap_val _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.homMk_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.homMk_scal _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.frob_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.pull_affineMap _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.detPiLine_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.homOfLine_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.tensorTwist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.twRegAt_one _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.liftLog_hom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.lift_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.pull_liftLog _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.comm _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pre _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.chart_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_hom_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_inv_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.lift_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_hom_raw _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_inv_coord _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.descOf_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.castBase_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comm_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLineOfEq_stalk_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # On the blowup, minus exceptional is relatively ample -/

section
noncomputable section

open CategoryTheory Limits OAI.NumberTheory.Transcendence
open scoped nonZeroDivisors

namespace AlgebraicGeometry.Scheme.IdealSheafData.IsBlowup

variable {X Y : Scheme.{0}} {p : Y ⟶ X} {I : X.IdealSheafData}
  {M : Y.Line} {e : Y.Raw}

lemma isVeryAmple [IsAffine X] (h : I.IsBlowup p) (hf : I.FG)
    (hm : M.Reg e) (he : ∀ y, (I.comap p).stalk y = Ideal.span {e y}) :
    M⁻¹.IsVeryAmple p := by
  obtain ⟨n,s,hs,hI⟩ := hf.exists_span_raw
  obtain ⟨g,hg,-⟩ := h.exists_incidence hs hI
  have := h.isClosedImmersion_incidence hs hI hg
  exact ⟨Fin n,inferInstance,g,inferInstance,hg.lineMap_isomorphic hm
    (fun y ↦ (h.isCartier.principal y).of_le_span (he y).le)
    (fun i ↦ by simpa using (hs i).pull p)
    (fun y ↦ (stalk_comap_span hI p y).symm.trans (he y))⟩

lemma isAmple [IsAffine X] (h : I.IsBlowup p) (hf : I.FG)
    (hm : M.Reg e) (he : ∀ y, (I.comap p).stalk y = Ideal.span {e y}) :
    M⁻¹.IsAmple := by
  have := h.proper hf
  obtain ⟨ι,_,g,hg,hl⟩ := (h.isVeryAmple hf hm he).exists_closed
  have : IsAffineHom (prod.snd : X ⨯ PSpace ι ⟶ _) :=
    MorphismProperty.of_isPullback (P := @IsAffineHom)
      (IsPullback.of_hasBinaryProduct' _ _) inferInstance
  have : IsAffineHom g := by rw [← prod.lift_snd p g]; infer_instance
  exact ((PSpace.isAmple_O1 ι).pull_affine g).of_isomorphic hl

lemma isAmple_baseChange (h : I.IsBlowup p) (hf : I.FG)
    (hm : M.Reg e) (he : ∀ y, (I.comap p).stalk y = Ideal.span {e y})
    {A B : Scheme.{0}} [IsAffine A] {p' : B ⟶ A}
    {g : A ⟶ X} {i : B ⟶ Y} (sq : IsPullback i p' p g) [Flat g] :
    (i.lineMap M⁻¹).IsAmple := by
  rw [map_inv]
  refine (h.baseChangeFlat sq).isAmple (hf.comap _) (hm.pull i) (fun b ↦ ?_)
  rw [← comap_comp, ← sq.w, comap_comp, stalk_comap, he,
    Ideal.map_span, Set.image_singleton]
  rfl

lemma isAmple_restrict (h : I.IsBlowup p) (hf : I.FG)
    (hm : M.Reg e) (he : ∀ y, (I.comap p).stalk y = Ideal.span {e y})
    {U : X.Opens} (hu : IsAffineOpen U) :
    ((p ⁻¹ᵁ U).ι.lineMap M⁻¹).IsAmple := by
  have : IsAffine U.toScheme := hu
  exact h.isAmple_baseChange hf hm he (isPullback_morphismRestrict p U).flip

end AlgebraicGeometry.Scheme.IdealSheafData.IsBlowup
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Ideal_Power
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarConstOfModule _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarPullAb _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarPullCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarTermOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarConst _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarPtPullSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDistribMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instModule _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instNonemptyAmbient
attribute [-simp] _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfRaw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfVector _root_.AlgebraicGeometry.AffineSpace.rawMap_map _root_.AlgebraicGeometry.AffineSpace.rawMap_reindex _root_.AlgebraicGeometry.PSpace.generates_pull_X_hom _root_.AlgebraicGeometry.Scheme.Hom.Tangent.add_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.neg_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_add _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_base _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_one _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sub _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_zero _root_.AlgebraicGeometry.Scheme.Hom.Tangent.smul_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.sub_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.zero_raw _root_.AlgebraicGeometry.Scheme.Hom.dPt_raw _root_.AlgebraicGeometry.Scheme.Hom.eval_spCoord _root_.AlgebraicGeometry.Scheme.Hom.relD_raw _root_.AlgebraicGeometry.Scheme.Hom.spCoord_ofSpCoord _root_.AlgebraicGeometry.Scheme.Hom.vertIncl_raw _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptOs _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptOs_map _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptRes _root_.AlgebraicGeometry.Scheme.pt.eval_conj _root_.AlgebraicGeometry.Scheme.pt.eval_ptOs _root_.AlgebraicGeometry.Scheme.pt.eval_ptRes _root_.AlgebraicGeometry.Scheme.pt.ptOs_map_evalOs _root_.AlgebraicGeometry.Scheme.pt.ptOs_map_evalOs' _root_.AlgebraicGeometry.Scheme.pt.support_ptOs _root_.AlgebraicGeometry.Sp.eval_raw _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.pull_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.scale_hom _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.chart_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_hom_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_inv_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.lift_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_hom_raw _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_inv_coord
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Support yields power inclusions -/

section
noncomputable section

open Filter Topology

namespace AlgebraicGeometry.Scheme.IdealSheafData

section

variable {X : Scheme} {I J : X.IdealSheafData}

lemma FG.exists_pow_le_on (hf : I.FG) (h : J.support ≤ I.support)
    {s : Set X} (hc : IsCompact s) :
    ∃ n : ℕ, ∀ x ∈ s, (I.stalk x)^n ≤ J.stalk x := by
  refine compact_directed hc _ (Monotone.directed_le ?_) ?_
  · intro m n hmn y hy
    exact (Ideal.pow_le_pow_right hmn).trans hy
  · intro x _
    rw [le_support_iff_le_vanishingIdeal, vanishingIdeal_support] at h
    have hx := stalk_mono h x
    rw [stalk_radical] at hx
    obtain ⟨n,hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hx (hf.fg_stalk x)
    exact ⟨n, ((hf.fgAt x).pow n).eventually_le (J.qcAt_stalk x) hn⟩

lemma FG.exists_pow_le [CompactSpace X] (hf : I.FG) (h : J.support ≤ I.support) :
    ∃ n : ℕ, I^n ≤ J := by
  simpa [le_iff_stalk] using hf.exists_pow_le_on h isCompact_univ

end

open OAI.NumberTheory.Transcendence LineBundle

variable {X : Scheme.{0}} {I : X.IdealSheafData} {L M : X.Line} {s t : X.Raw}

lemma exists_pow_mem_line [CompactSpace X] (hs : L.Reg s)
    (hv : ∀ x ∈ I.support, ¬ IsUnit (s x)) :
    ∃ n : ℕ, ∀ x, s x ^ n ∈ I.stalk x := by
  obtain ⟨J,e⟩ := exists_ideal_line hs
  have h : I.support ≤ J.support := fun x hx ↦ by
    rw [mem_support_iff_stalk_ne_top, e, Ne, Ideal.span_singleton_eq_top]
    exact hv x hx
  obtain ⟨n,hn⟩ := (fg_line hs e).exists_pow_le h
  rw [le_iff_stalk] at hn
  simp only [stalk_pow, e, Ideal.span_singleton_pow] at hn
  exact ⟨n, fun x ↦ hn x (Ideal.subset_span (Set.mem_singleton _))⟩

open scoped nonZeroDivisors

/-- A unit locus remains such after subtracting a divisor avoiding it,
at least if one first passes to a high multiple. -/
lemma eventually_exists_subtract [CompactSpace X] (hs : L.Reg s)
    (ht : M.Reg t) (hr : ∀ x, t x ∈ (X.Os x)⁰)
    (hv : ∀ x, IsUnit (s x) → IsUnit (t x)) :
    ∀ᶠ n : ℕ in atTop, ∃ u : X.Raw, (M⁻¹ * L ^ n).Reg u ∧
      t * u = s ^ n ∧ ∀ x, IsUnit (u x) ↔ IsUnit (s x) := by
  obtain ⟨J,e⟩ := exists_ideal_line ht
  obtain ⟨m,hm⟩ := exists_pow_mem_line (I := J) hs (fun x hx ↦ by
    rw [mem_support_iff_stalk_ne_top, e, Ne, Ideal.span_singleton_eq_top] at hx
    exact mt (hv x) hx)

  simp only [e, Ideal.mem_span_singleton] at hm
  choose v ev using hm
  have eq : t * v = s ^ m := funext fun x ↦ (ev x).symm
  filter_upwards [eventually_gt_atTop m] with n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn.le
  have eu : t * (v * s ^ k) = s ^ (m+k) := by rw [← mul_assoc, eq, pow_add]
  refine ⟨_,ht.div hr ?_,eu,fun x ↦ ⟨fun h ↦ ?_,fun h ↦ ?_⟩⟩
  · rw [eu,mul_inv_cancel_left]
    exact hs.pow _
  · have : IsUnit (s x ^ k) := isUnit_of_mul_isUnit_right h
    obtain _|k := k
    · omega
    rw [pow_succ] at this
    exact isUnit_of_mul_isUnit_right this
  · apply isUnit_of_mul_isUnit_right (x := t x)
    rw [← Pi.mul_apply, eu, Pi.pow_apply]
    exact h.pow _

end AlgebraicGeometry.Scheme.IdealSheafData
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Proj_Extension
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A local-to-global extension lemma

On a qcqs open, suppose that on sufficiently small qc opens the restriction of
sections to the part lying in `D` is bijective after passing to the colimit over
"multiplication by f" (application of a fixed stalkwise family of transition
maps, possibly changing the sheaf between stages). Then the same holds globally.

Used with quasi-coherent modules and their twists by powers of a line bundle,
transition maps multiplication by a section of that line, and `D` its nonvanishing
set.
-/

section

namespace OAI.NumberTheory.Transcendence

variable {X : Type} [TopologicalSpace X] {A : X → Type*}

theorem compactOpenInduction {U : Set X} (hc : IsCompact U)
    (p : Set X → Prop) (he : p ∅)
    (hu : ∀ V W : Set X, IsOpen V → IsOpen W → IsCompact V → IsCompact W →
      V ⊆ U → W ⊆ U → p V → p W → p (V ∪ W))
    (hl : ∀ x ∈ U, ∃ V : Set X, IsOpen V ∧ IsCompact V ∧ V ⊆ U ∧ x ∈ V ∧ p V) : p U := by
  suffices ∃ V : Set X, IsOpen V ∧ IsCompact V ∧ V ⊆ U ∧ p V ∧ U ⊆ V by
    obtain ⟨V, -, -, h₁, hp, h₂⟩ := this
    rwa [Set.Subset.antisymm h₂ h₁]
  refine hc.induction_on
    (p := fun T => ∃ V : Set X, IsOpen V ∧ IsCompact V ∧ V ⊆ U ∧ p V ∧ T ⊆ V)
    ⟨∅, isOpen_empty, isCompact_empty, Set.empty_subset _, he, le_rfl⟩
    ?_ ?_ ?_
  · rintro _ _ sub ⟨_, ho, h, hi, hp, hi'⟩
    exact ⟨_, ho, h, hi, hp, sub.trans hi'⟩
  · rintro _ _ ⟨_, o, c, i, hp, j⟩ ⟨_, o', c', i', hp', j'⟩
    exact ⟨_, o.union o', c.union c', Set.union_subset i i',
      hu _ _ o o' c c' i i' hp hp', Set.union_subset_union j j'⟩
  · intro x hx
    obtain ⟨V, o, c, i, m, hp⟩ := hl x hx
    exact ⟨V, mem_nhdsWithin_of_mem_nhds <| o.mem_nhds m, _, o, c, i, hp, le_rfl⟩

namespace TwistExtension

variable {a : ℕ → TopSheets A} {f : ℕ → ∀ x, A x → A x} {U D : Set X}

theorem of_loc (ho : IsOpen U) (hc : IsCompact U) (hs : IsQuasiSeparated U)
    (comp : ∀ m n x z, f (m + n) x z = f m x (f n x z))
    (reg : ∀ n k, ∀ x ∈ U, ∀ s, (a k).RegAt x s →
      (a (n + k)).RegAt x (fun y => f n y (s y)))
    (loc : ∀ W : Set X, IsOpen W → W ⊆ U →
      ∀ x ∈ W, ∃ V : Set X, IsOpen V ∧ IsCompact V ∧
        V ⊆ W ∧ x ∈ V ∧ TwistExtension a f V D) :
    TwistExtension a f U D := by
  have inj {V : Set X} (o : IsOpen V) (c : IsCompact V) (i : V ⊆ U)
      {k : ℕ} {s t : ∀ x, A x} (h₁ : (a k).RegOn V s) (h₂ : (a k).RegOn V t)
      (e : ∀ x ∈ V ∩ D, s x = t x) :
      ∃ n, ∀ x ∈ V, f n x (s x) = f n x (t x) := by
    refine compactOpenInduction c (fun W => ∃ n, ∀ x ∈ W, f n x (s x) = f n x (t x))
      ⟨0, fun _ h => h.elim⟩ ?_ ?_
    · rintro _ _ _ _ _ _ _ _ ⟨m, hm⟩ ⟨n, hn⟩
      refine ⟨m + n, ?_⟩
      rintro x (h | h)
      · rw [add_comm, comp, comp, hm x h]
      · rw [comp, comp, hn x h]
    · intro x hx
      obtain ⟨W, o', c', i', m, h⟩ := loc _ o i x hx
      exact ⟨W, o', c', i', m, h.inj (h₁.mono i') (h₂.mono i')
        (fun y hy => e y ⟨i' hy.1, hy.2⟩)⟩
  refine ⟨fun hh => inj ho hc le_rfl hh, ?_⟩
  intro k s hs'
  let P := Ext a f k s D
  have shift {V} (i : V ⊆ U) {m} (h : P V m) (n) : P V (n + m) := by
    obtain ⟨t, ht, e⟩ := h
    refine ⟨fun x => f n x (t x), ?_, fun x hx => ?_⟩
    · rw [add_assoc]
      exact fun x hx => reg n _ x (i hx) _ (ht hx)
    · rw [comp, ← e x hx]
  refine compactOpenInduction hc (fun V => ∃ m, P V m)
    ⟨0, s, fun _ h => h.elim, fun _ h => h.1.elim⟩ ?_ ?_
  swap
  · intro x hx
    obtain ⟨V, o, c, i, m, h⟩ := loc _ ho le_rfl x hx
    exact ⟨V, o, c, i, m, h.surj (hs'.mono (Set.inter_subset_inter_left _ i))⟩
  rintro V W o o' c c' i i' ⟨m, hm⟩ ⟨n, hn⟩
  obtain ⟨t, ht, et⟩ := shift i hm n
  obtain ⟨u, hu, eu⟩ : P W (n + m) := add_comm m n ▸ shift i' hn m
  obtain ⟨j, hj⟩ := inj (o.inter o') (hs _ _ i o c i' o' c')
    (Set.inter_subset_left.trans i)
    (ht.mono Set.inter_subset_left) (hu.mono Set.inter_subset_right)
    (fun x h => (et x ⟨h.1.1, h.2⟩).trans (eu x ⟨h.1.2, h.2⟩).symm)
  classical
  let v x := if x ∈ V then f j x (t x) else f j x (u x)
  have vt x (h : x ∈ V) : f j x (t x) = v x := (ite_eq_left h).symm
  have vu x (h : x ∈ W) : f j x (u x) = v x := by
    by_cases hx : x ∈ V
    · rw [← vt x hx, hj x ⟨hx, h⟩]
    · exact (ite_eq_right hx).symm
  refine ⟨j + (n + m), v, ?_, ?_⟩
  · rw [add_assoc]
    rintro x (h | h)
    · exact (reg j _ x (i h) _ (ht h)).congr
        (Filter.mem_of_superset (o.mem_nhds h) fun y hy => vt y hy)
    · exact (reg j _ x (i' h) _ (hu h)).congr
        (Filter.mem_of_superset (o'.mem_nhds h) fun y hy => vu y hy)
  · rintro x ⟨h | h, hD⟩
    · rw [← vt x h, et x ⟨h,hD⟩, comp j (n + m)]
    · rw [← vu x h, eu x ⟨h,hD⟩, comp j (n + m)]

end TwistExtension

end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Proj_Twist
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarConstOfModule _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarPullAb _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarPullCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarTermOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarConst _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarPtPullSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDistribMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instModule _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.deg0_rawMap_val _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.homMk_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.homMk_scal _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.map_app _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.omegaMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.pieceMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.base_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.gen_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.lift_app _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.frob_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.pull_affineMap _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.lift_postcomp _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.lift_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.postcomp_lift _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.toMulti_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.piCongrRight_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.prodCongr_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.codRestrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.coprod_inl _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.coprod_inr _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.coprod_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.curry_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.exterior_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.lift_curry _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.piMap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.pi_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.prodMap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.prod_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.restrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.onSet_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.id_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.piMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.pi_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.prodMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.prod_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.MapRegOn.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.applySections_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.curry_lift _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.flip_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.lift_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.smul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.bot_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.comap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.core_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.iSup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inclusion_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inf_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.le_core_iff _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.map_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mkQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.range_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.span_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.subtype_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.sup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.top_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.detPiLine_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.exteriorOne_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.exteriorZero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.fst_prod _root_.OAI.NumberTheory.Transcendence.ModSh.fst_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.inl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.inr_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.piOver_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piOver_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSec_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSections_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.prodOver_fst _root_.OAI.NumberTheory.Transcendence.ModSh.prodOver_snd _root_.OAI.NumberTheory.Transcendence.ModSh.prodOver_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.prodSec_fst _root_.OAI.NumberTheory.Transcendence.ModSh.prodSec_snd _root_.OAI.NumberTheory.Transcendence.ModSh.prodSec_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.prodSections_fst _root_.OAI.NumberTheory.Transcendence.ModSh.prodSections_snd _root_.OAI.NumberTheory.Transcendence.ModSh.prodSections_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.proj_pi _root_.OAI.NumberTheory.Transcendence.ModSh.proj_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.single_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.snd_prod _root_.OAI.NumberTheory.Transcendence.ModSh.snd_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorAssoc_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorComm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorLid_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorRid_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorTwist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tmul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.wedgeMul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.wedgeSh_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.liftLog_hom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.lift_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.pull_liftLog _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.comm _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pre _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.descOf_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.desc_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.castBase_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comm_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_stalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.ofInj_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.over_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.post_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.pre_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.sections_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.eval_map _root_.OAI.NumberTheory.Transcendence.PrelogSh.over_α_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.pow_app _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.restrictStalk_restrictModHom _root_.OAI.NumberTheory.Transcendence.RingSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLineOfEq_stalk_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_stalk_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_lineMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_lineMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_symm_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Twisting sheaves of modules

Regularity in twists, iterated twists, twist functor on morphisms,
and maps out of a line bundle.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

variable {X : Type} [TopologicalSpace X] {R : RingSh (TopSite X)}
variable {x : X} {U : Set X} {L K : LineBundle R} {M : ModSh R} {N : ModSh R}

namespace LineBundle

variable {s : R.Raw} {u : R.Rawˣ} {m : M.Raw}

theorem RegOn.twist_iff (h : L.RegOn U u) :
    (M.twist L).RegOn U m ↔ M.RegOn U ((u⁻¹).val • m) :=
  ⟨fun hm _ hx => (h hx).twist_iff.mp (hm hx),
   fun hm _ hx => (h hx).twist_iff.mpr (hm hx)⟩

theorem RegOn.tw_iff (h : L.RegOn U u) :
    M.TwRegOn L U m ↔ M.RegOn U ((u⁻¹).val • m) := h.twist_iff

theorem RegOn.smul_twist (hs : L.RegOn U s) (hm : M.RegOn U m) :
    M.TwRegOn L U (s • m) :=
  fun _ hx => (hs hx).smul_twist (hm hx)

end LineBundle

namespace ModSh

variable {m : M.Raw}

theorem twist_one_regOn :
    (M.twist 1).RegOn U m ↔ M.RegOn U m :=
  ⟨fun h _ hx => twist_one_regAt.mp (h hx), fun h _ hx => twist_one_regAt.mpr (h hx)⟩

@[simp] theorem twRegOn_one : M.TwRegOn 1 U m ↔ M.RegOn U m := twist_one_regOn

theorem twist_twist_regOn :
    ((M.twist K).twist L).RegOn U m ↔ M.TwRegOn (L * K) U m :=
  ⟨fun h _ hx => twist_twist_regAt.mp (h hx), fun h _ hx => twist_twist_regAt.mpr (h hx)⟩

theorem TwRegOn.smul {s : R.Raw} (h : M.TwRegOn K U m) (hs : L.RegOn U s) :
    M.TwRegOn (L * K) U (s • m) :=
  twist_twist_regOn.mp (hs.smul_twist h)

/-! ## Morphisms of twists -/

end ModSh

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_QC_Defs
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarConstOfModule _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarPullAb _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarPullCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarTermOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.LineBundle.Isomorphic.instTrans _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarConst _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarPtPullSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDistribMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instModule _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Quasi-coherence on ringed spaces

Definitions for the coherent cohomology library. A module is quasi-coherent
if it can locally be presented by generators and relations (arbitrary index
sets). We also define local finite type, finite presentation and the vector
bundle condition (finite locally free, not necessarily constant rank).

`GenOn`, `PresOn` and `FreeOn` describe generators, presentations and frames
on a set. They record index types, not cardinalities. Use them primarily on
**open** sets, where the meaning is standard.
`GenAt`, etc., mean the condition holds on some neighborhood; `FreeAt`
must not be confused with freeness at a single stalk.

We implement generators/relations by morphisms from free sheaves. The free
sheaf morphism API and more results about these notions are in subsequent files.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology Function

universe u v

variable {X : Type} [TopologicalSpace X]

namespace ModSh

variable {R : RingSh.{0,u} (TopSite X)} (M : ModSh.{0,u,v} R)

/-! ## Local morphism API -/

variable {M} {x : X} {U V : Set X}

/-! ## Basic locality lemmas -/

variable {ι κ : Type*}

lemma PresOn.mono (h : M.PresOn U ι κ) (h' : V ⊆ U) : M.PresOn V ι κ := by
  obtain ⟨g, f, hg, hf, hs, he⟩ := h
  exact ⟨g, f, hg.mono h', hf.mono h', fun y hy ↦ hs y (h' hy), fun y hy ↦ he y (h' hy)⟩

lemma FreeOn.presOn (h : M.FreeOn U ι) (κ : Type*) : M.PresOn U ι κ := by
  obtain ⟨g, hg, hb⟩ := h
  exact ⟨g, 0, hg, homRegOn_zero .., fun y hy ↦ (hb y hy).2,
    fun y hy ↦ (LinearMap.exact_zero_iff_injective ..).mpr (hb y hy).1⟩

lemma FreeAt.presAt (h : M.FreeAt x ι) (κ : Type*) : M.PresAt x ι κ := by
  obtain ⟨U, hx, h⟩ := h
  exact ⟨U, hx, h.presOn κ⟩

lemma VBAt.fpAt (h : M.VBAt x) : M.FPAt x := by
  obtain ⟨ι, hι, h⟩ := h
  exact ⟨ι, ι, hι, hι, h.presAt ι⟩

lemma VB.fp (h : M.VB) : M.FP := fun x ↦ (h x).fpAt

end ModSh
end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Proj_TwistExtension
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarConstOfModule _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarPullAb _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarPullCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarTermOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarConst _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarPtPullSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDistribMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instModule _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Extension after twisting

A module satisfying the extension property (`ModSh.Extends`) on sufficiently
small compact opens has the same extension property for twists on qcqs opens.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.ModSh

variable {X : Type} [TopologicalSpace X] {R : RingSh (TopSite X)}
variable {L : LineBundle R} {M : ModSh R} {U : Set X} {s : R.Raw}

private theorem extends_twist_kill {a : R.Raw}
    (he : M.Extends U a) {u : R.Rawˣ} (hu : L.RegOn U u)
    {m : M.Raw} (hm : M.TwRegOn L U m)
    (hz : ∀ x ∈ U, IsUnit (a x) → m x = 0) :
    ∃ n : ℕ, ∀ x ∈ U, (a x) ^ n • m x = 0 := by
  obtain ⟨n, hn⟩ := he.kill (hu.tw_iff.mp hm)
    (fun x hx h => by rw [Pi.smul_apply', hz x hx h, smul_zero])
  refine ⟨n, fun x hx => ?_⟩
  apply (LineBundle.isUnit_apply (u⁻¹) x).smul_left_cancel.mp
  rw [smul_comm, smul_zero]
  exact hn x hx

theorem Extends.twist {a : R.Raw} (he : M.Extends U a)
    {u : R.Rawˣ} (hu : L.RegOn U u) : (M.twist L).Extends U a where
  kill := extends_twist_kill he hu
  extend := by
    intro m hm
    obtain ⟨n, w, hw, e⟩ := he.extend
      ((hu.mono (V := {x ∈ U | IsUnit (a x)}) (fun _ h => h.1)).tw_iff.mp hm)
    refine ⟨n, _, hu.smul_twist hw, fun x hx h => ?_⟩
    apply (LineBundle.isUnit_apply (u⁻¹) x).smul_left_cancel.mp
    have he : (u⁻¹).val • u.val • w = w := by rw [← mul_smul, Units.inv_mul, one_smul]
    rw [show (u⁻¹).val x • (u.val • w) x = w x from congrFun he x, smul_comm]
    exact e x hx h

private theorem twistExtends_aux {a : R.Raw} (he : M.Extends U a)
    {u : R.Rawˣ} (hu : L.RegOn U u) :
    M.TwistExtends L U (u.val * a) := by
  have hi (x : X) : IsUnit ((u.val * a) x) ↔ IsUnit (a x) := by
    rw [Pi.mul_apply, IsUnit.mul_iff]
    exact and_iff_right (LineBundle.isUnit_apply u x)
  have huk (k : ℕ) : (L ^ k).RegOn U ↑(u ^ k) := by
    rw [Units.val_pow_eq_pow_val]; exact hu.pow k
  constructor
  · intro k m m' hm hm' hz
    obtain ⟨n, hn⟩ := (he.twist (huk k)).kill (hm.sub hm')
      (fun x hx h => sub_eq_zero.mpr (hz x ⟨hx, (hi x).mpr h⟩))
    exact ⟨n, fun x hx => by
      rw [← sub_eq_zero, ← smul_sub, Pi.mul_apply, mul_pow, mul_smul]
      have e : (a x) ^ n • (m x - m' x) = 0 := hn x hx
      rw [e, smul_zero]⟩
  · intro k m hm
    obtain ⟨n, w, hw, e⟩ := (he.twist (huk k)).extend
      (hm.mono (fun x hx => ⟨hx.1, (hi x).mpr hx.2⟩))
    change M.TwRegOn (L ^ k) U w at hw
    refine ⟨n, u.val ^ n • w, ?_, fun x hx => ?_⟩
    · change M.TwRegOn _ _ _
      rw [pow_add]
      exact hw.smul (hu.pow n)
    · rw [Pi.smul_apply', e x hx.1 ((hi x).mp hx.2), Pi.pow_apply, Pi.mul_apply,
        mul_pow, mul_smul]

theorem twistExtends_of_loc (ho : IsOpen U) (hc : IsCompact U)
    (hq : IsQuasiSeparated U) (hs : L.RegOn U s)
    (hl : ∀ W : Set X, IsOpen W → W ⊆ U →
      ∀ x ∈ W, ∃ V : Set X, IsOpen V ∧ IsCompact V ∧ V ⊆ W ∧ x ∈ V ∧
        ∀ a : R.Raw, R.RegOn V a → M.Extends V a) :
    M.TwistExtends L U s := by
  apply TwistExtension.of_loc ho hc hq
  · intro _ _ _ _
    rw [pow_add, mul_smul]
  · intro n k x hx m hm
    change M.TwRegAt (L ^ k) x m at hm
    change M.TwRegAt (L ^ (n + k)) x (s ^ n • m)
    rw [pow_add]
    exact hm.smul ((hs hx).pow n)
  · intro W o i x hx
    obtain ⟨u, hu⟩ := L.exists_frame x
    obtain ⟨W', hx', hu⟩ := hu.exists_regOn
    obtain ⟨V, vo, vc, vi, vx, ve⟩ := hl (W ∩ W') (o.inter W'.isOpen)
      (Set.inter_subset_left.trans i) x ⟨hx, hx'⟩
    have vi' := vi.trans Set.inter_subset_left
    refine ⟨V, vo, vc, vi', vx, ?_⟩
    change M.TwistExtends L V s
    have hu' := hu.mono (vi.trans Set.inter_subset_right)
    rw [← u.mul_inv_cancel_left s]
    exact twistExtends_aux (ve _ (fun _ hy => (hu' hy).frame_iff.mp
      (hs (i (vi' hy))))) hu'

theorem TwistExtends.extend (h : M.TwistExtends L U s)
    {m : M.Raw} (hm : M.RegOn {x ∈ U | IsUnit (s x)} m) :
    ∃ (n : ℕ) (w : M.Raw), M.TwRegOn (L ^ n) U w ∧
      ∀ x ∈ U, IsUnit (s x) → w x = (s x) ^ n • m x := by
  have hm' : M.TwRegOn (L ^ 0) {x ∈ U | IsUnit (s x)} m := by
    rwa [pow_zero, twRegOn_one]
  obtain ⟨n, w, hw, e⟩ := h.surj hm'
  exact ⟨n, w, hw, fun x hx hu => e x ⟨hx, hu⟩⟩

end OAI.NumberTheory.Transcendence.ModSh
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_QC_Free
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarConstOfModule _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarPullAb _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarPullCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarTermOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.LineBundle.Isomorphic.instTrans _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarConst _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarPtPullSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDistribMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instModule _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.id_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.add_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.arrow_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.app'_rfl _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.deg0_rawMap_val _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.eval_scalar _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.homMk_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.homMk_scal _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.map_app _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.omegaMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.pieceMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.base_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.gen_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.lift_app _root_.OAI.NumberTheory.Transcendence.Geom.extract_gMap _root_.OAI.NumberTheory.Transcendence.Geom.extract_gOver _root_.OAI.NumberTheory.Transcendence.Geom.fromPushSec_pushSec _root_.OAI.NumberTheory.Transcendence.Geom.gMap_global _root_.OAI.NumberTheory.Transcendence.Geom.gMap_smul _root_.OAI.NumberTheory.Transcendence.Geom.gOver_global _root_.OAI.NumberTheory.Transcendence.Geom.pushSec_app _root_.OAI.NumberTheory.Transcendence.Geom.pushSec_fromPushSec _root_.OAI.NumberTheory.Transcendence.LineBundle.one_regAt _root_.OAI.NumberTheory.Transcendence.LineBundle.one_regOn _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_univ _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.sheets_regOn _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_one _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_regAt _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_regOn _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.frob_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.pull_affineMap _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.lift_postcomp _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.lift_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.postcomp_lift _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.toMulti_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.piCongrRight_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.prodCongr_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.codRestrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.coprod_inl _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.coprod_inr _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.coprod_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.curry_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.exterior_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.lift_curry _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.piMap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.pi_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.prodMap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.prod_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.restrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.onSet_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.id_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.piMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.pi_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.prodMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.prod_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.MapRegOn.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.applySections_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.curry_lift _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.flip_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.lift_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.smul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.bot_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.comap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.core_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.iSup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inclusion_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inf_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.le_core_iff _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.map_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mkQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.range_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.span_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.subtype_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.sup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.top_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.detPiLine_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.exteriorOne_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.exteriorZero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.fst_prod _root_.OAI.NumberTheory.Transcendence.ModSh.fst_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.homOfLine_apply _root_.OAI.NumberTheory.Transcendence.ModSh.inl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.inr_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piOver_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piOver_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSec_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSections_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.prodOver_fst _root_.OAI.NumberTheory.Transcendence.ModSh.prodOver_snd _root_.OAI.NumberTheory.Transcendence.ModSh.prodOver_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.prodSec_fst _root_.OAI.NumberTheory.Transcendence.ModSh.prodSec_snd _root_.OAI.NumberTheory.Transcendence.ModSh.prodSec_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.prodSections_fst _root_.OAI.NumberTheory.Transcendence.ModSh.prodSections_snd _root_.OAI.NumberTheory.Transcendence.ModSh.prodSections_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.proj_pi _root_.OAI.NumberTheory.Transcendence.ModSh.proj_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.single_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.smulEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.snd_prod _root_.OAI.NumberTheory.Transcendence.ModSh.snd_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorAssoc_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorComm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorLid_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorRid_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorTwist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tmul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.twRegAt_one _root_.OAI.NumberTheory.Transcendence.ModSh.twRegOn_one _root_.OAI.NumberTheory.Transcendence.ModSh.wedgeMul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.wedgeSh_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.liftLog_hom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.lift_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.pull_liftLog _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.comm _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pre _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.descOf_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.desc_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.castBase_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comm_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_stalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.ofInj_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.over_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.post_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.pre_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.sections_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.eval_map _root_.OAI.NumberTheory.Transcendence.PrelogSh.over_α_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.pow_app _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.restrictStalk_restrictModHom _root_.OAI.NumberTheory.Transcendence.RingSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLineOfEq_stalk_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_stalk_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_lineMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_lineMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.Sheets.coactAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.coact_add _root_.OAI.NumberTheory.Transcendence.Sheets.coact_const _root_.OAI.NumberTheory.Transcendence.Sheets.coact_neg _root_.OAI.NumberTheory.Transcendence.Sheets.coact_ofCoact _root_.OAI.NumberTheory.Transcendence.Sheets.coact_ofCoalgebra _root_.OAI.NumberTheory.Transcendence.Sheets.coact_sub _root_.OAI.NumberTheory.Transcendence.Sheets.coact_zero _root_.OAI.NumberTheory.Transcendence.Sheets.extract_coact _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_symm _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_germ _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_split _root_.OAI.NumberTheory.Transcendence.Site.G.coact_sheets _root_.OAI.NumberTheory.Transcendence.Site.G.dupRingHom_apply _root_.OAI.NumberTheory.Transcendence.Site.G.dup_germ _root_.OAI.NumberTheory.Transcendence.Site.G.dup_global _root_.OAI.NumberTheory.Transcendence.Site.G.dup_intCast _root_.OAI.NumberTheory.Transcendence.Site.G.dup_natCast _root_.OAI.NumberTheory.Transcendence.Site.G.dup_smul _root_.OAI.NumberTheory.Transcendence.Site.G.extractRingHom_apply _root_.OAI.NumberTheory.Transcendence.Site.G.extract_bundle _root_.OAI.NumberTheory.Transcendence.Site.G.extract_dup _root_.OAI.NumberTheory.Transcendence.Site.G.extract_germ _root_.OAI.NumberTheory.Transcendence.Site.G.extract_global _root_.OAI.NumberTheory.Transcendence.Site.G.extract_intCast _root_.OAI.NumberTheory.Transcendence.Site.G.extract_map _root_.OAI.NumberTheory.Transcendence.Site.G.extract_map₂ _root_.OAI.NumberTheory.Transcendence.Site.G.extract_natCast _root_.OAI.NumberTheory.Transcendence.Site.G.extract_smul _root_.OAI.NumberTheory.Transcendence.Site.G.lift_germ _root_.OAI.NumberTheory.Transcendence.Site.G.mapRingHom_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map_extract_dup _root_.OAI.NumberTheory.Transcendence.Site.G.map_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map_global _root_.OAI.NumberTheory.Transcendence.Site.G.map_id _root_.OAI.NumberTheory.Transcendence.Site.G.map₂_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map₂_global _root_.OAI.NumberTheory.Transcendence.Site.G.pair_germ _root_.OAI.NumberTheory.Transcendence.Site.G.skyEquiv_apply _root_.OAI.NumberTheory.Transcendence.Site.G.split_bundle _root_.OAI.NumberTheory.Transcendence.Site.coact_chart
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Free sheaf API

Maps from a free sheaf are regular iff their columns are regular.
We include a criterion for testing properties of germs on generators.
Then basic generator/presentation methods including changing universes.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology Function

universe u v

variable {X : Type} [TopologicalSpace X]
variable {R : RingSh.{0,u} (TopSite X)} {M : ModSh.{0,u,v} R} {N : ModSh R}
variable {x : X} {U : Set X} {ι κ ι' κ' : Type*}

namespace RingSh

lemma free_eventually_support {s : ∀ y, ι →₀ R y} (hs : (R.free ι).RegAt x s) :
    ∀ᶠ y in 𝓝 x, (s y).support ⊆ (s x).support :=
  Free.RegAt.eventually_support (free_regAt_iff.mp hs)

end RingSh

open QC

/-! ## Changing generator and relation sets -/

namespace QC

lemma exact_post_of_exact_pre {A B C D : Type*} [Zero D]
    {f : A → B} {p : B → C} {g : C → D}
    (hp : Surjective p) (h : Exact f (g ∘ p)) :
    Exact (p ∘ f) g := by
  rintro c
  constructor
  · obtain ⟨b, rfl⟩ := hp c
    intro e
    obtain ⟨a, rfl⟩ := (h b).mp e
    exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩
    exact h.apply_apply_eq_zero a

lemma surjective_lmapDomain (A : Type*) [Semiring A] {e : ι → κ} (h : Surjective e) :
    Surjective (Finsupp.lmapDomain A A e) :=
  Finsupp.mapDomain_surjective h

end QC

namespace ModSh

lemma homRegOn_lmapDomain (e : ι → κ) :
    (R.free ι).HomRegOn (R.free κ) U (fun y ↦ Finsupp.lmapDomain (R y) (R y) e) := by
  refine homRegOn_from_free_iff.mpr fun i ↦ ?_
  simpa using R.free_regOn_single_one U (e i)

/-- Remove duplicate columns of a presentation matrix. -/
lemma HomRegOn.dedup {f : ∀ y, (ι →₀ R y) →ₗ[R y] M y}
    (hf : (R.free ι).HomRegOn M U f) :
    ∃ (ι' : Type (max u v)) (e : ι → ι') (f' : ∀ y, (ι' →₀ R y) →ₗ[R y] M y),
      Surjective e ∧ (R.free ι').HomRegOn M U f' ∧
      ∀ y, f y = (f' y).comp (Finsupp.lmapDomain (R y) (R y) e) := by
  let s : ι → M.Raw := fun i y ↦ f y (Finsupp.single i 1)
  let ι' := ULift.{u} (Set.range s)
  let e : ι → ι' := fun i ↦ ⟨⟨s i, i, rfl⟩⟩
  refine ⟨ι', e, fun y ↦ Finsupp.linearCombination (R y) (fun i ↦ i.down.val y), ?_,
    homRegOn_linearCombination ?_, fun y ↦ free_ext fun i ↦ ?_⟩
  · rintro ⟨_, i, rfl⟩
    exact ⟨i, rfl⟩
  · rintro ⟨_, i, rfl⟩
    exact hf.column i
  · simp [e, s]

lemma PresOn.resize (h : M.PresOn U ι κ) :
    ∃ ι' κ' : Type (max u v), M.PresOn U ι' κ' := by
  obtain ⟨g, f, hg, hf, hs, he⟩ := h
  obtain ⟨ι', p, g', hp, hg', eg⟩ := hg.dedup
  obtain ⟨κ', q, f', hq, hf', ef⟩ := ((homRegOn_lmapDomain p).comp hf).dedup
  refine ⟨ι', κ', g', f', hg', hf', fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · have h := hs y hy
    rw [eg] at h
    exact Surjective.of_comp h
  · have h := he y hy
    rw [eg] at h
    apply (surjective_lmapDomain (R y) hq).comp_exact_iff_exact.mp
    rw [← ef]
    rw [LinearMap.coe_comp]
    exact exact_post_of_exact_pre (surjective_lmapDomain (R y) hp) h

lemma PresAt.qcAt (h : M.PresAt x ι κ) : M.QCAt x := by
  obtain ⟨U, hx, hU⟩ := h
  obtain ⟨ι', κ', h'⟩ := hU.resize
  exact ⟨ι', κ', U, hx, h'⟩

lemma FPAt.qcAt (h : M.FPAt x) : M.QCAt x := by
  obtain ⟨_, _, _, _, h⟩ := h
  exact h.qcAt

lemma FP.qc (h : M.FP) : M.QC := fun x ↦ (h x).qcAt
lemma VB.qc (h : M.VB) : M.QC := h.fp.qc

lemma FreeAt.vbAt [Finite ι] (h : M.FreeAt x ι) : M.VBAt x := by
  obtain ⟨U, hx, hU⟩ := h
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  exact ⟨Fin n, inferInstance, U, hx, hU.reindex e⟩

/-! ## Transport -/

/-! ## Examples -/

end ModSh

namespace RingSh

variable (R)

variable (ι)

lemma freeOn_free (U : Set X) : (R.free ι).FreeOn U ι :=
  ⟨_, ModSh.homRegOn_id .., fun _ _ ↦ bijective_id⟩

end RingSh
end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Proj_TwistQC
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Twists are locally trivial

`LineBundle` captures exactly the sheaves of modules locally free of rank one.
Twisting preserves important local properties of modules.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Filter Topology Function

variable {X : Type} [TopologicalSpace X] {R : RingSh (TopSite X)}
variable {x : X} {M : ModSh R} {ι κ : Type*}

namespace LineBundle

theorem vb (L : LineBundle R) : L.toMod.VB :=
  fun x => (L.freeAt x).vbAt

theorem qc (L : LineBundle R) : L.toMod.QC := L.vb.qc

end LineBundle

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_QC_BaseChange
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Semilinear scalar extension

`OAI.NumberTheory.Transcendence.IsBC σ f`: the module map `f` (even just given as a function)
exhibits base change along the ring hom `σ`.

This is a thin wrapper around the usual `IsBaseChange` condition, to ease
work with *varying* ring maps (e.g., to target stalks, different embeddings
of a number field, etc.). There is no need for an `Algebra` instance, nor
an action of the smaller ring on the target. Compositions, extensionality,
lifts, etc., work without mentioning tensor products or restricted scalars.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TensorProduct

universe u v w

variable {R S T : Type*} [CommSemiring R] [CommSemiring S] [CommSemiring T]
variable {M N : Type*} [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module S N]

namespace IsBC

variable {σ : R →+* S} {f : M → N}

section Algebra
variable [alg : Algebra R S]

variable [Module R N] [IsScalarTower R S N]

theorem iff_isBaseChange (f : M →ₗ[R] N) :
    IsBC (algebraMap R S) f ↔ IsBaseChange S f :=
  ⟨isBaseChange, IsBaseChange.isBC⟩

end Algebra

theorem congr {g : M → N} {τ : R →+* S} (h : IsBC σ f) (e : σ = τ)
    (he : ∀ x, f x = g x) : IsBC τ g := by
  rw [← e, ← funext he]
  exact h

end IsBC

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_QC_BaseChangeExact
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Exact sequences and scalar extension

Five lemma, cokernels and friends in terms of `IsBC`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.IsBC

open Function TensorProduct

variable {R S : Type*} [CommRing R] [CommRing S]
variable {M₁ M₂ M₃ M₄ M₅ : Type*} {N₁ N₂ N₃ N₄ N₅ : Type*}
variable [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup M₃] [AddCommGroup M₄] [AddCommGroup M₅]
variable [AddCommGroup N₁] [AddCommGroup N₂] [AddCommGroup N₃] [AddCommGroup N₄] [AddCommGroup N₅]
variable [Module R M₁] [Module R M₂] [Module R M₃] [Module R M₄] [Module R M₅]
variable [Module S N₁] [Module S N₂] [Module S N₃] [Module S N₄] [Module S N₅]

section Algebra
variable [Algebra R S]

private theorem iff_extend (f : M₁ →ₛₗ[algebraMap R S] N₁) :
    IsBC (algebraMap R S) f ↔ Bijective (extend f) :=
  (tensor R S M₁).iff_lift_bijective f

private theorem extend_square {i₁ : M₁ →ₛₗ[algebraMap R S] N₁}
    {i₂ : M₂ →ₛₗ[algebraMap R S] N₂}
    {f₁ : M₁ →ₗ[R] M₂} {g₁ : N₁ →ₗ[S] N₂} (comm : ∀ x, g₁ (i₁ x) = i₂ (f₁ x)) :
    g₁.comp (extend i₁) = (extend i₂).comp (f₁.baseChange S) := by
  apply (tensor R S M₁).ext
  intro x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, mk_apply, LinearMap.baseChange_tmul]
  simpa only [extend, ← mk_apply, lift_apply] using comm x

end Algebra

variable {σ : R →+* S}

section
variable (f₁ : M₁ →ₗ[R] M₂) (f₂ : M₂ →ₗ[R] M₃) (f₃ : M₃ →ₗ[R] M₄) (f₄ : M₄ →ₗ[R] M₅)
variable (g₁ : N₁ →ₗ[S] N₂) (g₂ : N₂ →ₗ[S] N₃) (g₃ : N₃ →ₗ[S] N₄) (g₄ : N₄ →ₗ[S] N₅)
variable (i₁ : M₁ →ₛₗ[σ] N₁) (i₂ : M₂ →ₛₗ[σ] N₂) (i₃ : M₃ →ₛₗ[σ] N₃)
variable (i₄ : M₄ →ₛₗ[σ] N₄) (i₅ : M₅ →ₛₗ[σ] N₅)

theorem of_right_exact
    (sq₁ : ∀ x, g₁ (i₁ x) = i₂ (f₁ x)) (sq₂ : ∀ x, g₂ (i₂ x) = i₃ (f₂ x))
    (u : Exact f₁ f₂) (su : Surjective f₂) (v : Exact g₁ g₂) (sv : Surjective g₂)
    (bc₁ : IsBC σ i₁) (bc₂ : IsBC σ i₂) :
    IsBC σ i₃ := by
  let := σ.toAlgebra
  apply (iff_extend i₃).mpr
  exact LinearMap.bijective_of_surjective_of_bijective_of_right_exact
    (f₁.baseChange S) (f₂.baseChange S) g₁ g₂
    (extend i₁) (extend i₂) (extend i₃)
    (extend_square sq₁) (extend_square sq₂) (lTensor_exact S u su) v
    ((iff_extend i₁).mp bc₁).2 ((iff_extend i₂).mp bc₂)
    (LinearMap.baseChange_surjective S su) sv

end

section Basis
variable {ι : Type*} {i : M₁ → N₁}

theorem of_basis (b : Module.Basis ι R M₁) (c : Module.Basis ι S N₁)
    (i : M₁ →ₛₗ[σ] N₁) (h : ∀ j, i (b j) = c j) : IsBC σ i := by
  let := σ.toAlgebra
  let e := (b.baseChange S).equiv c (Equiv.refl ι)
  have heq : extend i = e.toLinearMap := by
    apply (b.baseChange S).ext
    intro j
    have he : e.toLinearMap (b.baseChange S j) = c j := Module.Basis.equiv_apply _ _ _ _
    rw [he, Module.Basis.baseChange_apply, ← h]
    exact (tensor R S M₁).lift_apply i _
  apply (iff_extend i).mpr
  rw [heq]
  exact e.bijective

theorem finsupp (σ : R →+* S) (ι : Type*) :
    IsBC σ (Finsupp.mapRange (α := ι) σ (map_zero σ)) := by
  let f : R →ₛₗ[σ] S := (ringHom σ).linearMap
  apply of_basis Finsupp.basisSingleOne Finsupp.basisSingleOne (Finsupp.mapRange.linearMap f)
  intro j
  simp [f]

end Basis

end OAI.NumberTheory.Transcendence.IsBC
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_QC_Finite
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarConstOfModule _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarPullAb _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarPullCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarTermOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.LineBundle.Isomorphic.instTrans _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarConst _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarPtPullSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDistribMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instModule _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.id_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.add_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.arrow_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.app'_rfl _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.deg0_rawMap_val _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.eval_scalar _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.homMk_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.homMk_scal _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.map_app _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.omegaMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.pieceMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.base_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.gen_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.lift_app _root_.OAI.NumberTheory.Transcendence.Geom.extract_gMap _root_.OAI.NumberTheory.Transcendence.Geom.extract_gOver _root_.OAI.NumberTheory.Transcendence.Geom.fromPushSec_pushSec _root_.OAI.NumberTheory.Transcendence.Geom.gMap_global _root_.OAI.NumberTheory.Transcendence.Geom.gMap_smul _root_.OAI.NumberTheory.Transcendence.Geom.gOver_global _root_.OAI.NumberTheory.Transcendence.Geom.pushSec_app _root_.OAI.NumberTheory.Transcendence.Geom.pushSec_fromPushSec _root_.OAI.NumberTheory.Transcendence.LineBundle.one_regAt _root_.OAI.NumberTheory.Transcendence.LineBundle.one_regOn _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_univ _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.sheets_regOn _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_one _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_regAt _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_regOn _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.frob_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.pull_affineMap _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.lift_postcomp _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.lift_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.postcomp_lift _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.toMulti_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.piCongrRight_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.prodCongr_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.codRestrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.coprod_inl _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.coprod_inr _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.coprod_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.curry_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.exterior_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.lift_curry _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.piMap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.pi_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.prodMap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.prod_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.restrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.onSet_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.id_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.piMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.pi_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.prodMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.prod_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.MapRegOn.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.applySections_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.curry_lift _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.flip_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.lift_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.smul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.bot_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.comap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.core_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.iSup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inclusion_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inf_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.le_core_iff _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.map_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mkQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.range_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.span_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.subtype_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.sup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.top_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.detPiLine_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.exteriorOne_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.exteriorZero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.fst_prod _root_.OAI.NumberTheory.Transcendence.ModSh.fst_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.homOfLine_apply _root_.OAI.NumberTheory.Transcendence.ModSh.inl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.inr_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piOver_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piOver_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSec_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSections_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.prodOver_fst _root_.OAI.NumberTheory.Transcendence.ModSh.prodOver_snd _root_.OAI.NumberTheory.Transcendence.ModSh.prodOver_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.prodSec_fst _root_.OAI.NumberTheory.Transcendence.ModSh.prodSec_snd _root_.OAI.NumberTheory.Transcendence.ModSh.prodSec_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.prodSections_fst _root_.OAI.NumberTheory.Transcendence.ModSh.prodSections_snd _root_.OAI.NumberTheory.Transcendence.ModSh.prodSections_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.proj_pi _root_.OAI.NumberTheory.Transcendence.ModSh.proj_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.single_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.smulEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.snd_prod _root_.OAI.NumberTheory.Transcendence.ModSh.snd_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorAssoc_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorComm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorLid_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorRid_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorTwist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tmul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.twRegAt_one _root_.OAI.NumberTheory.Transcendence.ModSh.twRegOn_one _root_.OAI.NumberTheory.Transcendence.ModSh.wedgeMul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.wedgeSh_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.liftLog_hom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.lift_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.pull_liftLog _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.comm _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pre _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.descOf_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.desc_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.castBase_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comm_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_stalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.ofInj_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.over_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.post_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.pre_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.sections_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.eval_map _root_.OAI.NumberTheory.Transcendence.PrelogSh.over_α_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.pow_app _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.restrictStalk_restrictModHom _root_.OAI.NumberTheory.Transcendence.RingSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLineOfEq_stalk_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_stalk_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_lineMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_lineMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.Sheets.coactAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.coact_add _root_.OAI.NumberTheory.Transcendence.Sheets.coact_const _root_.OAI.NumberTheory.Transcendence.Sheets.coact_neg _root_.OAI.NumberTheory.Transcendence.Sheets.coact_ofCoact _root_.OAI.NumberTheory.Transcendence.Sheets.coact_ofCoalgebra _root_.OAI.NumberTheory.Transcendence.Sheets.coact_sub _root_.OAI.NumberTheory.Transcendence.Sheets.coact_zero _root_.OAI.NumberTheory.Transcendence.Sheets.extract_coact _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_symm _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_germ _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_split _root_.OAI.NumberTheory.Transcendence.Site.G.coact_sheets _root_.OAI.NumberTheory.Transcendence.Site.G.dupRingHom_apply _root_.OAI.NumberTheory.Transcendence.Site.G.dup_germ _root_.OAI.NumberTheory.Transcendence.Site.G.dup_global _root_.OAI.NumberTheory.Transcendence.Site.G.dup_intCast _root_.OAI.NumberTheory.Transcendence.Site.G.dup_natCast _root_.OAI.NumberTheory.Transcendence.Site.G.dup_smul _root_.OAI.NumberTheory.Transcendence.Site.G.extractRingHom_apply _root_.OAI.NumberTheory.Transcendence.Site.G.extract_bundle _root_.OAI.NumberTheory.Transcendence.Site.G.extract_dup _root_.OAI.NumberTheory.Transcendence.Site.G.extract_germ _root_.OAI.NumberTheory.Transcendence.Site.G.extract_global _root_.OAI.NumberTheory.Transcendence.Site.G.extract_intCast _root_.OAI.NumberTheory.Transcendence.Site.G.extract_map _root_.OAI.NumberTheory.Transcendence.Site.G.extract_map₂ _root_.OAI.NumberTheory.Transcendence.Site.G.extract_natCast _root_.OAI.NumberTheory.Transcendence.Site.G.extract_smul _root_.OAI.NumberTheory.Transcendence.Site.G.lift_germ _root_.OAI.NumberTheory.Transcendence.Site.G.mapRingHom_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map_extract_dup _root_.OAI.NumberTheory.Transcendence.Site.G.map_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map_global _root_.OAI.NumberTheory.Transcendence.Site.G.map_id _root_.OAI.NumberTheory.Transcendence.Site.G.map₂_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map₂_global _root_.OAI.NumberTheory.Transcendence.Site.G.pair_germ _root_.OAI.NumberTheory.Transcendence.Site.G.skyEquiv_apply _root_.OAI.NumberTheory.Transcendence.Site.G.split_bundle _root_.OAI.NumberTheory.Transcendence.Site.coact_chart
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finiteness properties on ringed spaces

This file records stalk consequences of finite type / finite presentation /
vector bundle hypotheses and criteria for propagating facts at one stalk to a
neighborhood. It also shows how to extract finitely many generators over a
compact set. Finally we show that pullback preserves presentations, hence
quasi-coherence and the finiteness properties.

Highlights:
* `FTAt.eventually_surjective`, `FPAt.eventually_bijective`
* `FPAt.exists_homRegAt`: spreading a map from the stalk
* `FPAt.vbAt_of_free`
* `RingSh.freeSec`, `FreeOn.isBC_germ`: sections on compact opens
* `IsPullOn`: local realization of a pullback; preservation properties
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology Function

variable {X : Type} [TopologicalSpace X]
variable {R : RingSh (TopSite X)} {M N P : ModSh R}
variable {x : X} {U : Set X} {ι κ : Type*}

/-! ## Descending and lifting maps -/

/-! ## Sections of a free sheaf -/

namespace RingSh

/-- A section on a compact set has uniformly finite support. -/
lemma free_support_finite (hU : IsCompact U) {s : (R.free ι).Raw}
    (hs : (R.free ι).RegOn U s) :
    ∃ I : Finset ι, ∀ x ∈ U, (s x).support ⊆ I := by
  classical
  obtain ⟨T, _, hT⟩ := hU.elim_nhds_subcover
    (fun x ↦ {y | (s y).support ⊆ (s x).support})
    (fun _ hx ↦ free_eventually_support (hs hx))
  refine ⟨T.biUnion fun x ↦ (s x).support, fun x hx ↦ ?_⟩
  obtain ⟨y, hy, e⟩ := Set.mem_iUnion₂.mp (hT hx)
  exact fun i hi ↦ Finset.mem_biUnion.mpr ⟨y, hy, e hi⟩

variable (R ι)

variable {R ι} {V : Opens X}

lemma freeSec_app (v : ι →₀ R.Sec V) (x : X) (hx) (i : ι) :
    R.freeSec ι V v x hx i = v i x hx := by
  induction v using Finsupp.induction with
  | zero => simp
  | single_add j a v _ _ ih =>
    have hj : R.freeSec ι V (Finsupp.single j a) x hx i = Finsupp.single j a i x hx := by
      by_cases h : j = i <;> simp [freeSec, h]
    simp [hj, ih]

variable (R ι)

lemma injective_freeSec (V : Opens X) : Injective (R.freeSec ι V) := by
  intro v w e
  ext i x hx
  rw [← freeSec_app v, ← freeSec_app w, e]

lemma bijective_freeSec (hV : IsCompact (V : Set X) ∨ Finite ι) :
    Bijective (R.freeSec ι V) := by
  refine ⟨R.injective_freeSec ι V, fun s ↦ ?_⟩
  obtain ⟨I, hI⟩ : ∃ I : Finset ι, ∀ x ∈ V, (s.extend x).support ⊆ I := by
    rcases hV with hV | hι
    · exact free_support_finite hV s.regOn_extend
    · let := Fintype.ofFinite ι
      exact ⟨Finset.univ, fun _ _ ↦ Finset.subset_univ _⟩
  let c (i : ι) : R.Sec V := (ModSh.homRegOn_lapply i).sec s
  have hc (i : ι) : c i ≠ 0 → i ∈ I := by
    contrapose!
    intro hi
    ext x hx
    have hx' := hI x hx.down
    rw [s.extend_of_mem hx.down] at hx'
    exact Finsupp.notMem_support_iff.mp (mt (@hx' i) hi)
  refine ⟨Finsupp.onFinset I c hc, ?_⟩
  ext x hx i
  rw [freeSec_app]
  rfl

variable {R ι}

lemma freeSec_apply (v : ι →₀ R.Sec V) (x : X) (hx) :
    R.freeSec ι V v x hx = Finsupp.mapRange (R.germ V x hx) (map_zero _) v :=
  Finsupp.ext (freeSec_app v x hx)

end RingSh

namespace ModSh

variable {V : Opens X}

lemma HomRegOn.injective_sec {f : ∀ x, M x →ₗ[R x] N x}
    (hf : M.HomRegOn N V f) (hi : ∀ x ∈ V, Injective (f x)) :
    Injective hf.sec := by
  intro s t e
  ext x hx
  exact hi x hx.down (congrArg (fun v : N.Sec V ↦ v x hx) e)

lemma HomRegOn.bijective_sec {f : ∀ x, M x →ₗ[R x] N x}
    (hf : M.HomRegOn N V f) (hb : ∀ x ∈ V, Bijective (f x)) :
    Bijective hf.sec := by
  obtain ⟨g, hg, he⟩ := hf.exists_inverse V.isOpen hb
  refine ⟨hf.injective_sec (fun x hx ↦ (hb x hx).1), fun t ↦ ⟨hg.sec t, ?_⟩⟩
  ext x hx
  exact (he x hx.down).2 _

lemma FreeOn.isBC_germ (h : M.FreeOn V ι) (hV : IsCompact (V : Set X) ∨ Finite ι)
    (hx : (TopSite X).ptOver V x) :
    IsBC (R.germ V x hx) (M.germ V x hx) := by
  obtain ⟨f, hf, hb⟩ := h
  have hl := IsBC.of_bijective (hf.sec.comp (R.freeSec ι V)) surjective_id
    ((hf.bijective_sec hb).comp (R.bijective_freeSec ι hV))
  have hr := IsBC.of_bijective (f x) surjective_id (hb x hx.down)
  apply hl.of_comp
  exact (hr.comp (IsBC.finsupp (R.germ V x hx) ι)).congr (by simp) fun v ↦
    congrArg (f x) (R.freeSec_apply v x hx).symm

end ModSh

/-! ## Pullback -/

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_QC_AffineModel
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarConstOfModule _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarPullAb _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarPullCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarTermOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.LineBundle.Isomorphic.instTrans _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarConst _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarPtPullSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDistribMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instModule _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.homMk_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.homMk_scal _root_.OAI.NumberTheory.Transcendence.LineBundle.one_regAt _root_.OAI.NumberTheory.Transcendence.LineBundle.one_regOn _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_univ _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.sheets_regOn _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_one _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_regAt _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_regOn _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.frob_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.pull_affineMap _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.onSet_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.MapRegOn.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.detPiLine_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.homOfLine_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.tensorTwist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.twRegAt_one _root_.OAI.NumberTheory.Transcendence.ModSh.twRegOn_one _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.liftLog_hom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.pull_liftLog _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pre _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLineOfEq_stalk_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_stalk_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_lineMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_lineMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.Sheets.coactAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.coact_add _root_.OAI.NumberTheory.Transcendence.Sheets.coact_neg _root_.OAI.NumberTheory.Transcendence.Sheets.coact_sub _root_.OAI.NumberTheory.Transcendence.Sheets.coact_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Explicit affine sheaf criterion

Suppose `X` has been identified homeomorphically with Spec A. Suppose a sheaf
of A-modules is given together with a map from an A-module D to its global
sections which identifies each stalk with the appropriate localization.
Then this map identifies D with global sections; moreover every section on
a basic open has the expected description with an allowed denominator.
We also record the two-set Mayer--Vietoris exactness calculation (on basic
opens), for use in affine cohomology vanishing.

The results of the first part are stated in terms of **raw** sections, to keep the
calculations elementary and readily applicable regardless of conventions
on representing actual sections. The argument does not require the action
by a ring *sheaf* to be given. See `QC.AffineModel`.

The second part treats modules `M` on a ringed space. Over an open, a module
over the ring of sections *models* `M` if `M` is obtained from it by extension
of scalars (`ModSh.Models`). This implies quasi-coherence. Conversely if
`M` admits a presentation on a compact open then we get such a model. On
an affine open the model is unique up to canonical isomorphism (by the
first part): the module of sections itself models `M` (`ModSh.SecModels`).
We also show equivalence there with the corollary on clearing denominators
(`ModSh.Extends`). This will be the key to local-to-global on affine schemes.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology Function

namespace QC

variable {X : Type} [TopologicalSpace X]
variable {A : Type*} [CommRing A]

section

variable (p : X ≃ₜ PrimeSpectrum A)

lemma mem_basic (x : X) (a : A) : x ∈ basic p a ↔ a ∉ (p x).asIdeal :=
  PrimeSpectrum.mem_basicOpen ..

lemma basic_mul (a b : A) : basic p (a * b) = basic p a ⊓ basic p b := by
  unfold basic
  rw [PrimeSpectrum.basicOpen_mul]; rfl

lemma mem_basic_mul (x : X) (a b : A) :
    x ∈ basic p (a * b) ↔ x ∈ basic p a ∧ x ∈ basic p b := by
  rw [basic_mul]; rfl

lemma basic_one : basic p 1 = ⊤ := by
  unfold basic
  rw [PrimeSpectrum.basicOpen_one]; rfl

lemma basic_zero : basic p 0 = ⊥ := by
  unfold basic
  rw [PrimeSpectrum.basicOpen_zero]; rfl

lemma basic_le_pow (a : A) (n : ℕ) : basic p a ≤ basic p (a ^ n) :=
  fun _ hx ↦ PrimeSpectrum.le_basicOpen_pow _ _ hx

lemma exists_basic {x : X} {W : Set X} (h : W ∈ 𝓝 x) :
    ∃ a, x ∈ basic p a ∧ ↑(basic p a) ⊆ W := by
  have h' : p.symm ⁻¹' W ∈ 𝓝 (p x) :=
    p.symm.continuous.continuousAt (by simpa)
  obtain ⟨_, ⟨a, rfl⟩, hx, ha⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.mem_nhds_iff.mp h'
  refine ⟨a, hx, fun y hy ↦ ?_⟩
  simpa using ha (a := p y) hy

lemma exists_pow_mem {I : Ideal A} {a : A}
    (h : ∀ x ∈ basic p a, ∃ b ∈ I, x ∈ basic p b) :
    ∃ n : ℕ, a ^ n ∈ I := by
  rw [← Ideal.mem_radical_iff, Ideal.radical_eq_sInf, Ideal.mem_sInf]
  rintro J ⟨hle, hj⟩
  by_contra hnot
  let q : PrimeSpectrum A := ⟨J, hj⟩
  simp only [mem_basic] at h
  specialize h (p.symm q)
  rw [p.apply_symm_apply] at h
  obtain ⟨_, hb, hq⟩ := h hnot
  exact hq (hle hb)

end

/-- Binary-cover local-to-global principle on basic opens. The
property should pass to smaller basic opens. It may implicitly include,
say, containment in a larger open where the relevant datum lives. -/
lemma basic_binary (p : X ≃ₜ PrimeSpectrum A) (P : Opens X → Prop)
    {a : A} (empty : P ⊥)
    (mono : ∀ b c, basic p c ≤ basic p b → P (basic p b) → P (basic p c))
    (union : ∀ b c d, basic p b = basic p c ⊔ basic p d →
      P (basic p c) → P (basic p d) → P (basic p b))
    (loc : ∀ x ∈ basic p a, ∃ b, x ∈ basic p b ∧ P (basic p b)) :
    P (basic p a) := by
  have mul (b c : A) : P (basic p c) → P (basic p (b * c)) :=
    mono _ _ (by rw [basic_mul]; exact inf_le_right)
  have add (b c : A) (hb : P (basic p b)) (hc : P (basic p c)) :
      P (basic p (b + c)) := by
    refine union _ _ _ ?_ (mul (b + c) _ hb) (mul (b + c) _ hc)
    rw [basic_mul, basic_mul, ← inf_sup_left, eq_comm, inf_eq_left]
    intro x hx
    change x ∈ basic p b ∨ x ∈ basic p c
    rw [mem_basic] at hx
    simp only [mem_basic]
    by_cases h : b ∈ (p x).asIdeal
    · exact .inr (fun h' ↦ hx (Ideal.add_mem _ h h'))
    · exact .inl h
  let I : Ideal A :=
    { carrier := {b | P (basic p b)}
      zero_mem' := show P (basic p 0) from by rwa [basic_zero]
      add_mem' := fun hb hc ↦ add _ _ hb hc
      smul_mem' := fun _ _ ↦ mul _ _ }
  obtain ⟨n, h⟩ := exists_pow_mem (I := I) (a := a) p (fun x hx ↦ by
    obtain ⟨b, hx, hb⟩ := loc x hx
    exact ⟨b, hb, hx⟩)
  exact mono (a ^ n) a (basic_le_pow p a n) h

variable {F : X → Type*} [∀ x, AddCommGroup (F x)] [∀ x, Module A (F x)]
variable {D : Type*} [AddCommGroup D] [Module A D]

namespace AffineModel

variable {p : X ≃ₜ PrimeSpectrum A} {t : TopSheets F} [t.Additive]
variable {i : ∀ x, D →ₗ[A] F x} (h : AffineModel p t i)
variable {x : X} {a b : A} {s : ∀ y, F y}

include h

lemma smul_bijective (hx : x ∈ basic p a) : Bijective (fun m : F x ↦ a • m) :=
  (Module.End.isUnit_iff _).mp
    ((h.loc x).map_units ⟨a, (mem_basic ..).mp hx⟩)

lemma kill (d : D) (hz : ∀ x ∈ basic p a, i x d = 0) :
    ∃ n : ℕ, a ^ n • d = 0 := by
  let I := (⊥ : Submodule A D).colon {d}
  have H (x : X) (hx : x ∈ basic p a) : ∃ b ∈ I, x ∈ basic p b := by
    obtain ⟨b, hb⟩ := (h.loc x).exists_of_eq ((hz x hx).trans (map_zero (i x)).symm)
    rw [smul_zero] at hb
    exact ⟨b, Submodule.mem_colon_singleton.mpr hb, (mem_basic ..).mpr b.property⟩
  obtain ⟨n, hn⟩ := exists_pow_mem p H
  exact ⟨n, Submodule.mem_colon_singleton.mp hn⟩

lemma local_fraction (hs : t.RegAt x s) :
    ∃ (c : A) (d : D), x ∈ basic p c ∧ ∀ y ∈ basic p c, c • s y = i y d := by
  obtain ⟨⟨d, b⟩, e⟩ := (h.loc x).surj (s x)
  obtain ⟨a, hx, ha⟩ := exists_basic p ((h.regAt_smul b hs).eventuallyEq (h.regAt d x) e)
  refine ⟨a * b, a • d, (mem_basic_mul ..).mpr ⟨hx, (mem_basic ..).mpr b.property⟩,
    fun y hy ↦ ?_⟩
  rw [mul_smul, map_smul]
  exact congrArg (a • ·) (ha ((mem_basic_mul ..).mp hy).1)

lemma kill_section (hs : t.RegOn (basic p a) s)
    (hz : ∀ x ∈ basic p a, x ∈ basic p b → s x = 0) :
    ∃ n : ℕ, ∀ x ∈ basic p a, b ^ n • s x = 0 := by
  let P (V : Opens X) := ∃ n : ℕ, ∀ x ∈ V, b ^ n • s x = 0
  refine basic_binary p P ⟨0, fun _ hx ↦ hx.elim⟩ ?_ ?_ ?_
  · rintro _ _ hle ⟨n, hn⟩
    exact ⟨n, fun _ hx ↦ hn _ (hle hx)⟩
  · rintro _ _ _ e ⟨n, hn⟩ ⟨m, hm⟩
    rw [e]
    refine ⟨n + m, ?_⟩
    rintro x (hx | hx)
    · rw [add_comm, pow_add, mul_smul, hn x hx, smul_zero]
    · rw [pow_add, mul_smul, hm x hx, smul_zero]
  · intro x hx
    obtain ⟨c, d, hxc, e⟩ := h.local_fraction (hs hx)
    obtain ⟨n, hn⟩ := h.kill (a := a * c * b) d (fun y hy ↦ by
      obtain ⟨hy, hyb⟩ := (mem_basic_mul ..).mp hy
      obtain ⟨hya, hyc⟩ := (mem_basic_mul ..).mp hy
      rw [← e y hyc, hz y hya hyb, smul_zero])
    refine ⟨a * c, (mem_basic_mul ..).mpr ⟨hx, hxc⟩, n, fun y hy ↦ ?_⟩
    have hyc := ((mem_basic_mul ..).mp hy).2
    apply (h.smul_bijective hyc).1
    dsimp only
    rw [smul_comm, e y hyc, smul_zero]
    apply (h.smul_bijective (basic_le_pow p _ n hy)).1
    dsimp only
    rw [← mul_smul, ← mul_pow, ← map_smul, hn, map_zero, smul_zero]

lemma denominator (hs : t.RegOn (basic p a) s) :
    ∃ (n : ℕ) (d : D), ∀ x ∈ basic p a, a ^ n • s x = i x d := by
  let I : Ideal A :=
    { carrier := {b | ∃ d, ∀ x ∈ basic p a, b • s x = i x d}
      zero_mem' := ⟨0, fun _ _ ↦ by rw [zero_smul, map_zero]⟩
      add_mem' := by
        rintro _ _ ⟨d, hd⟩ ⟨e, he⟩
        exact ⟨d + e, fun x hx ↦ by rw [add_smul, hd x hx, he x hx, map_add]⟩
      smul_mem' := by
        rintro b _ ⟨d, hd⟩
        exact ⟨b • d, fun x hx ↦ by rw [smul_eq_mul, mul_smul, hd x hx, map_smul]⟩ }
  refine exists_pow_mem (I := I) p (fun x hx ↦ ?_)
  obtain ⟨c, d, hxc, e⟩ := h.local_fraction (hs hx)
  obtain ⟨n, hn⟩ := h.kill_section (s := fun y ↦ c • s y - i y d)
    (fun y hy ↦ (h.regAt_smul c (hs hy)).sub (h.regAt d y))
    (fun y _ hy ↦ sub_eq_zero.mpr (e y hy))
  refine ⟨c ^ (n + 1), ⟨c ^ n • d, fun y hy ↦ ?_⟩, basic_le_pow p c _ hxc⟩
  rw [pow_succ, mul_smul, map_smul, ← sub_eq_zero, ← smul_sub]
  exact hn y hy

lemma global_injective {c d : D} (e : ∀ x, i x c = i x d) : c = d := by
  obtain ⟨_, hd⟩ := h.kill (a := 1) (c - d) (fun x _ ↦ by rw [map_sub, e, sub_self])
  simpa [sub_eq_zero] using hd

lemma global_surjective (hs : t.RegOn Set.univ s) : ∃ d, ∀ x, i x d = s x := by
  obtain ⟨_, d, hd⟩ := h.denominator (a := 1) (by rwa [basic_one] : t.RegOn _ s)
  rw [basic_one] at hd
  exact ⟨d, fun x ↦ by simpa using (hd x trivial).symm⟩

end AffineModel
end QC

/-! ## Models of sheaves on ringed spaces -/

universe u v w
variable {X : Type} [TopologicalSpace X]
variable {R : RingSh.{0,u} (TopSite X)}
variable {A D : Type*} [CommRing A] [AddCommGroup D] [Module A D]

namespace ModSh

variable {M N : ModSh R} {U : Opens X} {x : X} {ι κ : Type*}

lemma secModels_iff :
    M.SecModels U ↔ ∀ y hy, IsBC (R.germ U y hy) (M.germ U y hy) :=
  ⟨fun h ↦ h.bc, fun h ↦ ⟨h⟩⟩

lemma FreeOn.secModels (h : M.FreeOn U ι) (hU : IsCompact (U : Set X) ∨ Finite ι) :
    M.SecModels U :=
  secModels_iff.mpr fun _ hx ↦ h.isBC_germ hU hx

namespace Models

open OAI.NumberTheory.Transcendence.QC

variable {σ : A →+* R.Sec U} {f : D →ₛₗ[σ] M.Sec U}
variable (h : M.Models U σ f)
include h

lemma secModels (hbc : IsBC σ f) : M.SecModels U :=
  secModels_iff.mpr fun _ hx ↦ hbc.of_comp _ (h.bc _ hx)

end Models

/-- A cokernel of a morphism on section-modeled sheaves is modeled by the
cokernel on sections (even without acyclicity, though then the resulting
module might not be the module of all sections). -/
lemma models_coker {P : ModSh R} (hM : M.SecModels U) (hN : N.SecModels U)
    {f : ∀ x, M x →ₗ[R x] N x} {g : ∀ x, N x →ₗ[R x] P x}
    (hf : M.HomRegOn N U f) (hg : N.HomRegOn P U g)
    (he : ∀ x ∈ U, Exact (f x) (g x)) (hs : ∀ x ∈ U, Surjective (g x)) :
    ∃ q : (N.Sec U ⧸ LinearMap.range hf.sec) →ₗ[R.Sec U] P.Sec U,
      P.Models U (RingHom.id _) q ∧ ∀ s, q (Submodule.Quotient.mk s) = hg.sec s := by
  have hzero : LinearMap.range hf.sec ≤ LinearMap.ker hg.sec := by
    rintro _ ⟨t, rfl⟩
    rw [LinearMap.mem_ker]
    ext x hx
    exact (he x hx.down).apply_apply_eq_zero _
  let q := (LinearMap.range hf.sec).liftQ hg.sec hzero
  refine ⟨q, ⟨fun x hx ↦ ?_⟩, fun _ ↦ rfl⟩
  exact IsBC.of_right_exact hf.sec (LinearMap.range hf.sec).mkQ (f x) (g x)
    (M.germ U x hx) (N.germ U x hx) ((P.germ U x hx).comp q) (fun _ ↦ rfl) (fun _ ↦ rfl)
    hf.sec.exact_map_mkQ_range (Submodule.mkQ_surjective _) (he x hx.down) (hs x hx.down)
    (hM.bc x hx) (hN.bc x hx)

lemma PresOn.exists_models {I : Type v} (h : M.PresOn U I κ)
    (hU : IsCompact (U : Set X) ∨ Finite I ∧ Finite κ) :
    ∃ (E : Type (max u v)) (_ : AddCommGroup E) (_ : Module (R.Sec U) E)
      (q : E →ₗ[R.Sec U] M.Sec U),
      M.Models U (RingHom.id _) q := by
  obtain ⟨g, f, hg, hf, hs, he⟩ := h
  obtain ⟨q, hq, _⟩ := models_coker
    ((R.freeOn_free κ U).secModels (hU.imp_right And.right))
    ((R.freeOn_free I U).secModels (hU.imp_right And.left)) hf hg he hs
  exact ⟨_, _, _, q, hq⟩

end ModSh


/-! ## Affine opens of a ringed space -/

namespace RingSh

namespace AffineData

variable {U : Opens X} (w : R.AffineData U)
include w

lemma compact : IsCompact (U : Set X) :=
  isCompact_iff_compactSpace.mpr (Homeomorph.compactSpace w.toSpec.symm)

lemma mem_basic_iff (x : U) (a : R.Sec U) :
    x ∈ QC.basic w.toSpec a ↔ IsUnit (a x ⟨x.property⟩) := by
  let := (R.germ U x ⟨x.property⟩).toAlgebra
  have : IsLocalization.AtPrime (R x) (w.toSpec x).asIdeal := w.loc x
  exact (QC.mem_basic ..).trans
    (IsLocalization.AtPrime.isUnit_to_map_iff (R x) (w.toSpec x).asIdeal a).symm

end AffineData
end RingSh

namespace ModSh

variable {U : Opens X}

variable {E : Type*} [AddCommGroup E] [Module (R.Sec U) E]
variable {M : ModSh R}

lemma isBC_germ_iff (w : R.AffineData U) (x : U) :
    letI := M.germModule U x
    ∀ f : E →ₗ[R.Sec U] M x,
      IsBC (R.germ U x ⟨x.property⟩) f ↔
      IsLocalizedModule (w.toSpec x).asIdeal.primeCompl f := by
  let := M.germModule U x
  let := (R.germ U x ⟨x.property⟩).toAlgebra
  have : IsScalarTower (R.Sec U) (R x) (M x) := .of_algebraMap_smul fun _ _ ↦ rfl
  have : IsLocalization.AtPrime (R x) (w.toSpec x).asIdeal := w.loc x
  exact fun f ↦ (IsBC.iff_isBaseChange f).trans
    (isLocalizedModule_iff_isBaseChange _ (R x) f).symm

variable {f : E →ₗ[R.Sec U] M.Sec U}

lemma Models.affineModel (h : M.Models U (RingHom.id _) f) (w : R.AffineData U) :
    letI := M.germModule U
    OAI.NumberTheory.Transcendence.QC.AffineModel w.toSpec (M.sheets.onSet U)
      (fun x ↦ (M.germLinear U x).comp f) := by
  let := M.germModule U
  refine ⟨?_, fun d ↦ (Sheets.good_iff_global_onSet.mp (f d).good).regAt, fun x ↦
    (isBC_germ_iff w x _).mp (h.bc x ⟨x.property⟩)⟩
  intro x s a hs
  exact ((TopSite.subtype U).pull_map₂
    (Sheets.HasSMul.smul (a := R.sheets) (b := M.sheets))).regAt
    ((Sheets.good_iff_global_onSet.mp a.good).regAt x) hs

lemma Models.bijective (h : M.Models U (RingHom.id _) f) (w : R.AffineData U) :
    Bijective f := by
  let := M.germModule U
  constructor
  · intro c d e
    exact (h.affineModel w).global_injective fun x ↦
      congrArg (fun s : M.Sec U ↦ s x ⟨x.property⟩) e
  · intro s
    obtain ⟨d, hd⟩ := (h.affineModel w).global_surjective
      ((Sheets.good_iff_global_onSet.mp s.good).regOn Set.univ)
    refine ⟨d, ?_⟩
    ext x hx
    exact hd ⟨x, hx.down⟩

lemma PresOn.secModels {I J : Type*} (h : M.PresOn U I J) (w : R.AffineData U) :
    M.SecModels U := by
  obtain ⟨_, _, _, g, hg⟩ := h.exists_models (.inl w.compact)
  exact hg.secModels (IsBC.of_bijective g surjective_id (hg.bijective w))

lemma SecModels.extends_on (h : M.SecModels U) (w : R.AffineData U)
    {a : R.Raw} (ha : R.RegOn U a) :
    M.Extends U a := by
  let := M.germModule U
  have H := h.affineModel w
  constructor
  · intro s hs hz
    obtain ⟨n, hn⟩ := H.kill (a := ha.sec) hs.sec
      (fun x hx ↦ hz x x.property ((w.mem_basic_iff ..).mp hx))
    refine ⟨n, fun x hx ↦ ?_⟩
    have hp : (ha.sec ^ n) x ⟨hx⟩ = a x ^ n := map_pow (R.germ U x ⟨hx⟩) _ _
    rw [← hp]
    exact congrArg (fun t : M.Sec U ↦ t x ⟨hx⟩) hn
  · intro s hs
    have hs' : (M.sheets.onSet U).RegOn (OAI.NumberTheory.Transcendence.QC.basic w.toSpec ha.sec)
        (fun x ↦ s x) :=
      fun x hx ↦ (hs ⟨x.property, (w.mem_basic_iff ..).mp hx⟩).pull
        (x := x) (s := s) (TopSite.val (U : Set X))
    obtain ⟨n, r, hr⟩ := H.denominator hs'
    refine ⟨n, _, r.regOn_extend, fun x hx hx' ↦ ?_⟩
    have hp : (ha.sec ^ n) x ⟨hx⟩ = a x ^ n := map_pow (R.germ U x ⟨hx⟩) _ _
    rw [r.extend_of_mem hx, ← hp]
    exact (hr ⟨x, hx⟩ ((w.mem_basic_iff ..).mpr hx')).symm

end ModSh

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_QC_Scheme
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarConstOfModule _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarPullAb _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarPullCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarTermOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.LineBundle.Isomorphic.instTrans _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarConst _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarPtPullSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Quasi-coherence on affine opens

* `IsAffineOpen.affineData`: the homeomorphism to Spec of
  our concrete section ring and localization property.
* `ModSh.extends_of_qcAt`: clear denominators of sections over qcqs.
* `ModSh.secModels_iff_qcAt`: on an affine, quasi-coherence is
  equivalent to being modeled by the module of sections.
* As consequences: exactness of sections and detection of exactness;
  finite generation; pullback and scalar extension; stability under
  kernels and cokernels. On locally Noetherian schemes we characterize
  finite presentation too.

All uses of affineness of a scheme open, and of local Noetherianity,
use the Mathlib definitions. We start with a couple of lemmas for the
ringed space generality.
-/

section
noncomputable section

open TopologicalSpace Filter Topology Function OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Transcendence
namespace ModSh

section twist

variable {X : Type} [TopologicalSpace X] {R : RingSh (TopSite X)} {M : ModSh R}

lemma extends_iff_twistExtension {U : Set X} {a : R.Raw} :
    M.Extends U a ↔ TwistExtension (fun _ ↦ M.sheets)
      (fun n x s ↦ (a x) ^ n • s) U {x | IsUnit (a x)} := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro _ s t hs ht e
      obtain ⟨n, hn⟩ := h.kill (hs.sub ht)
        (fun x hx hx' ↦ sub_eq_zero.mpr (e x ⟨hx, hx'⟩))
      refine ⟨n, fun x hx ↦ ?_⟩
      rw [← sub_eq_zero, ← smul_sub]
      exact hn x hx
    · intro _ s hs
      obtain ⟨n, t, ht, e⟩ := h.extend hs
      exact ⟨n, t, ht, fun x hx ↦ e x hx.1 hx.2⟩
  · intro h
    refine ⟨?_, ?_⟩
    · intro s hs e
      obtain ⟨n, hn⟩ := h.inj (k := 0) hs (M.regOn_zero U) fun x hx ↦ e x hx.1 hx.2
      exact ⟨n, fun x hx ↦ (hn x hx).trans (smul_zero _)⟩
    · intro s hs
      obtain ⟨n, t, ht, e⟩ := h.surj (k := 0) hs
      exact ⟨n, t, ht, fun x hx hx' ↦ e x ⟨hx, hx'⟩⟩

lemma extends_of_local {U : Set X}
    (ho : IsOpen U) (hc : IsCompact U) (hs : IsQuasiSeparated U)
    {a : R.Raw} (ha : R.RegOn U a)
    (loc : ∀ x ∈ U, ∀ W ∈ 𝓝 x, ∃ V : Opens X, IsCompact (V : Set X) ∧
      x ∈ V ∧ ↑V ⊆ W ∧ M.Extends V a) :
    M.Extends U a := by
  refine extends_iff_twistExtension.mpr <| TwistExtension.of_loc ho hc hs ?_
    (fun n _ _ hx _ ht ↦ ((ha hx).pow n).smul ht) ?_
  · intros; rw [pow_add, mul_smul]
  · intro W hW hWU x hx
    obtain ⟨V, hV, hx', hVW, h⟩ := loc x (hWU hx) W (hW.mem_nhds hx)
    exact ⟨V, V.isOpen, hV, hVW, hx', extends_iff_twistExtension.mp h⟩

end twist

open AlgebraicGeometry
variable {X : Scheme.{0}} {M : ModSh X.𝒪} {x : X}

lemma exists_affine {W : Set X} (h : W ∈ 𝓝 x) :
    ∃ V : X.Opens, IsAffineOpen V ∧ x ∈ V ∧ ↑V ⊆ W := by
  obtain ⟨V, hV, hx, hVW⟩ := exists_isAffineOpen_mem_and_subset
    (U := ⟨_, isOpen_interior⟩) (mem_interior_iff_mem_nhds.mpr h)
  exact ⟨V, hV, hx, hVW.trans interior_subset⟩

/-- Clear denominators for a quasi-coherent sheaf over a qcqs open. -/
lemma extends_of_qcAt {U : Set X}
    (ho : IsOpen U) (hc : IsCompact U) (hs : IsQuasiSeparated U)
    (hq : ∀ x ∈ U, M.QCAt x)
    {a : X.𝒪.Raw} (ha : X.𝒪.RegOn U a) :
    M.Extends U a := by
  refine extends_of_local ho hc hs ha (fun x hx W hW ↦ ?_)
  obtain ⟨_, _, _, hN, hp⟩ := hq x hx
  obtain ⟨V, hV, hx', hle⟩ := exists_affine (inter_mem (inter_mem hW hN) (ho.mem_nhds hx))
  have hm := (hp.mono (fun _ hy ↦ (hle hy).1.2)).secModels hV.affineData
  exact ⟨V, hV.isCompact, hx', fun _ hy ↦ (hle hy).1.1,
    hm.extends_on hV.affineData (fun _ hy ↦ ha (hle hy).2)⟩

end ModSh

/-! ## Uniqueness and functoriality of models -/

open AlgebraicGeometry CategoryTheory
end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Proj_LineExtension
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarConstOfModule _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarPullAb _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarPullCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarTermOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarConst _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarPtPullSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instNonemptyAmbient
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Twisted extension for quasi-coherent modules

On a qcqs scheme, a section over D(s) extends after multiplying by a
sufficiently high power of s and twisting accordingly. Also: suitable
extensions of line-bundle sections preserve the unit open.
-/

section

open AlgebraicGeometry Filter

namespace OAI.NumberTheory.Transcendence

variable {X : Scheme.{0}} {L K : X.Line} {s : X.Raw} {M : ModSh X.𝒪}

namespace ModSh

theorem twistExtends_of_qcAt {U : Set X}
    (ho : IsOpen U) (hc : IsCompact U) (hq : IsQuasiSeparated U)
    (h : ∀ x ∈ U, M.QCAt x) (hs : L.RegOn U s) :
    M.TwistExtends L U s := by
  refine twistExtends_of_loc ho hc hq hs fun W o i x hx => ?_
  obtain ⟨V, ha, hv, j⟩ := exists_isAffineOpen_mem_and_subset
    (U := ⟨W, o⟩) hx
  exact ⟨V, V.isOpen, ha.isCompact, j, hv, fun _ =>
    extends_of_qcAt V.isOpen ha.isCompact ha.isQuasiSeparated
      (fun _ hy => h _ (i (j hy)))⟩

variable [CompactSpace X] [QuasiSeparatedSpace X]

theorem QC.twistExtends (h : M.QC) (hs : L.Reg s) :
    M.TwistExtends L Set.univ s :=
  twistExtends_of_qcAt isOpen_univ isCompact_univ isQuasiSeparated_univ
    (fun x _ => h x) (hs.regOn _)

theorem QC.eventually_extend (h : M.QC) (hs : L.Reg s)
    {m : M.Raw} (hm : M.RegOn (X.unitOpen s) m) :
    ∀ᶠ n : ℕ in atTop, ∃ w : M.Raw, M.TwRegOn (L ^ n) Set.univ w ∧
      ∀ x ∈ X.unitOpen s, w x = (s x)^n • m x := by
  obtain ⟨k, w, hw, e⟩ := (h.twistExtends hs).extend
    (hm.mono (fun _ hx => hs.mem_unitOpen.mpr hx.2))
  filter_upwards [eventually_ge_atTop k] with n hn
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hn
  refine ⟨s^j • w, ?_, fun x hx => ?_⟩
  · rw [pow_add]
    exact hw.smul ((hs.regOn _).pow j)
  · rw [Pi.smul_apply', e x trivial (hs.mem_unitOpen.mp hx), Pi.pow_apply, pow_add, mul_smul]

end ModSh

namespace LineBundle

variable [CompactSpace X] [QuasiSeparatedSpace X]

theorem Reg.extend_simple {t : X.Raw} (hs : L.Reg s)
    (ht : K.RegOn (X.unitOpen s) t) :
    ∀ᶠ n : ℕ in atTop, ∃ w : X.Raw, (L^n * K).Reg w ∧
      ∀ x ∈ X.unitOpen s, w x = (s x)^n * t x :=
  (K.qc.eventually_extend hs ht).mono fun _ ⟨_, h, e⟩ => ⟨_, fun _ => h trivial, e⟩

/-- Extend preserving unit open (multiply by s once more). -/
theorem Reg.eventually_extend {t : X.Raw} (hs : L.Reg s)
    (ht : K.RegOn (X.unitOpen s) t) :
    ∀ᶠ n : ℕ in atTop, ∃ w : X.Raw, (L^n * K).Reg w ∧
      (∀ x ∈ X.unitOpen s, w x = (s x)^n * t x) ∧
      X.unitOpen w = X.unitOpen s ⊓ X.unitOpen t := by
  obtain ⟨k, hk⟩ := eventually_atTop.mp (hs.extend_simple ht)
  filter_upwards [eventually_ge_atTop (k+1)] with n hn
  obtain _ | n := n
  · omega
  obtain ⟨w, hw, e⟩ := hk n (by omega)
  refine ⟨s * w, ?_, fun x hx => ?_, ?_⟩
  · rw [pow_succ', mul_assoc]
    exact hs.mul hw
  · rw [Pi.mul_apply, e x hx, pow_succ', mul_assoc]
  · rw [Scheme.unitOpen_mul]
    ext x
    refine and_congr_right fun hx => ?_
    change x ∈ X.unitOpen w ↔ x ∈ X.unitOpen t
    rw [hw.mem_unitOpen, (ht hx).mem_unitOpen, e x hx, IsUnit.mul_iff]
    exact and_iff_right ((hs.mem_unitOpen.mp hx).pow n)

theorem Reg.eventually_extend_func {t : X.Raw} (hs : L.Reg s)
    (ht : X.RegOn (X.unitOpen s) t) :
    ∀ᶠ n : ℕ in atTop, ∃ w : X.Raw, (L^n).Reg w ∧
      (∀ x ∈ X.unitOpen s, w x = (s x)^n * t x) ∧
      X.unitOpen w = X.unitOpen s ⊓ X.unitOpen t := by
  simpa only [mul_one] using hs.eventually_extend ht.line

end LineBundle

end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Proj_VeryAmple
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Very ampleness criterion using generators of affine section rings

Also: immersion if immersion locally around each point in the image.
Tensor products and powers of very ample line bundles.
-/

section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace AlgebraicGeometry

theorem IsImmersion.of_forall_exists_mem {X Y : Scheme} (f : X ⟶ Y)
    (h : ∀ x : X, ∃ V : Y.Opens, f x ∈ V ∧ IsImmersion (f ∣_ V)) :
    IsImmersion f := by
  choose V hv hi using h
  let W := ⨆ x, V x
  have hW : ⊤ ≤ f ⁻¹ᵁ W := fun x _ => (le_iSup V x) (hv x)
  let g := W.liftHom f hW
  have e : g ≫ W.ι = f := W.liftHom_ι f hW
  have : IsImmersion g := by
    apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict
    intro y
    obtain ⟨x, hx⟩ := TopologicalSpace.Opens.mem_iSup.mp y.property
    have h : IsImmersion (g ∣_ W.ι ⁻¹ᵁ V x ≫ W.ι ∣_ V x) := by
      rw [← morphismRestrict_comp]
      change IsImmersion ((g ≫ W.ι) ∣_ V x)
      rw [e]
      exact hi x
    exact ⟨_, hx, IsImmersion.of_comp _ (W.ι ∣_ V x)⟩
  rw [← e]
  infer_instance

theorem IsClosedImmersion.restrict_of_affine {X Y : Scheme} (f : X ⟶ Y)
    {U : X.Opens} {V : Y.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (e : U = f ⁻¹ᵁ V) (h : Function.Surjective (f.appLE V U e.le)) :
    IsClosedImmersion (f ∣_ V) := by
  subst U
  have : IsAffine V := hV
  have : IsAffine (f ⁻¹ᵁ V) := hU
  apply of_surjective_of_isAffine
  rw [morphismRestrict_appTop]
  rw [Scheme.Hom.appLE_eq_app] at h
  have h' : Function.Surjective (f.app (V.ι ''ᵁ ⊤)) := by rwa [Scheme.Opens.ι_image_top]
  suffices ∀ {A : CommRingCat} (g : _ ⟶ A), IsIso g →
      Function.Surjective (f.app (V.ι ''ᵁ ⊤) ≫ g) by
    exact this _ (inferInstanceAs (IsIso (X.presheaf.map (eqToHom _).op)))
  intro A g hg
  exact (ConcreteCategory.bijective_of_isIso g).2.comp h'

variable {X Y S : Scheme.{0}}

theorem Scheme.Hom.exists_sectionGenerators (f : X ⟶ S) [LocallyOfFiniteType f] [IsAffine S]
    {U : X.Opens} (hU : IsAffineOpen U) :
    ∃ B : Finset Γ(X, U), f.SectionGenerators U B := by
  let := (f.appLE ⊤ U le_top).hom.toAlgebra
  have : Algebra.FiniteType Γ(S, ⊤) Γ(X, U) := f.finiteType_appLE (isAffineOpen_top _) hU _
  obtain ⟨B, e⟩ := Algebra.FiniteType.out (R := Γ(S, ⊤)) (A := Γ(X, U))
  refine ⟨B, fun A hA hB b => ?_⟩
  let D : Subalgebra Γ(S, ⊤) Γ(X, U) := { A with algebraMap_mem' := hA }
  have : ⊤ ≤ D := by rw [← e]; exact Algebra.adjoin_le hB
  exact this Algebra.mem_top

theorem Scheme.Hom.mem_range_appLE_comp (p : X ⟶ Y) (q : Y ⟶ S) {f : X ⟶ S}
    {W : S.Opens} {V : Y.Opens} {U : X.Opens} (hv : V ≤ q ⁻¹ᵁ W) (hu : U ≤ p ⁻¹ᵁ V)
    (e : p ≫ q = f) (hw : U ≤ f ⁻¹ᵁ W) (a : Γ(S, W)) :
    f.appLE W U hw a ∈ (p.appLE V U hu).hom.range := by
  subst f
  exact ⟨q.appLE W V hv a, ConcreteCategory.congr_hom (p.appLE_comp_appLE q W V U hv hu) a⟩

theorem PSpace.HasCoords.isClosedImmersion_restrict {ι : Type} {g : X ⟶ PSpace ι}
    {s : ι → X.Raw} (h : HasCoords g s)
    {f : X ⟶ S} [IsAffine S] {U : X.Opens} (hU : IsAffineOpen U)
    {B : Set Γ(X, U)} (hb : f.SectionGenerators U B)
    (i : ι) (hi : X.unitOpen (s i) = U)
    (hs : ∀ b ∈ B, ∃ j, ∀ x, ∀ hx : x ∈ U, s i x * X.germOs U x hx b = s j x) :
    IsClosedImmersion (prod.lift f g ∣_ relChart S i) := by
  have hw : U ≤ g ⁻¹ᵁ chart i := (hi.symm.trans (h.preimage_chart i).symm).le
  have e : U = prod.lift f g ⁻¹ᵁ relChart S i := by
    rw [relChart, ← Scheme.Hom.comp_preimage, prod.lift_snd, h.preimage_chart, hi]
  apply IsClosedImmersion.restrict_of_affine _ hU (isAffineOpen_relChart S i) e
  refine hb ((prod.lift f g).appLE _ _ e.le).hom.range
    ((prod.lift f g).mem_range_appLE_comp prod.fst le_top e.le (prod.lift_fst _ _) _) ?_
  intro b hmem
  obtain ⟨j, hj⟩ := hs b hmem
  have : g.appLE _ _ hw (ratio i j) = b := by
    refine X.germOs_ext fun x hx => ?_
    exact ((h.mem_chart i x).mp (hw hx)).isRegular.left
      ((h.mul_appLE_ratio i j hw x hx).trans (hj x hx).symm)
  rw [← this]
  exact (prod.lift f g).mem_range_appLE_comp prod.snd le_rfl e.le (prod.lift_snd _ _) hw _

end AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.LineBundle

variable {X S : Scheme.{0}} {L : X.Line} {f : X ⟶ S}

/-- A criterion for very ampleness over an affine. -/
theorem isVeryAmple_of_embedsChart [IsAffine S] [CompactSpace X]
    (h : ∀ x : X, ∃ s : X.Raw, L.Reg s ∧ IsUnit (s x) ∧ L.EmbedsChart f s) :
    L.IsVeryAmple f := by
  obtain ⟨ι, _, s, hs, h⟩ := exists_generates_of_forall _ h
  choose U e aff B hb ht using h
  have ht' (i : ι) (b : B i) := ht i b b.property
  choose t hr eq using ht'
  let v : ι ⊕ (Σ i, B i) → X.Raw := Sum.elim s (fun p => t p.1 p.2)
  have hv : L.Generates v := by
    constructor
    · exact fun | .inl i => hs.reg i | .inr p => hr p.1 p.2
    · exact fun x => let ⟨i, hi⟩ := hs.exists_isUnit x; ⟨.inl i, hi⟩
  refine isVeryAmple_iff.mpr ⟨_, inferInstance, v, hv,
    IsImmersion.of_forall_exists_mem _ fun x => ?_⟩
  obtain ⟨i, hi⟩ := hs.exists_isUnit x
  have := hv.hasCoords.isClosedImmersion_restrict (aff i) (hb i) (.inl i) (e i)
    (fun b hmem => ⟨.inr ⟨i, ⟨b, hmem⟩⟩, eq i ⟨b, hmem⟩⟩)
  refine ⟨PSpace.relChart S (.inl i), ?_, inferInstance⟩
  change x ∈ prod.lift f hv.hom ⁻¹ᵁ PSpace.relChart S (.inl i)
  rw [PSpace.relChart, ← Scheme.Hom.comp_preimage, prod.lift_snd]
  exact (hv.hasCoords.mem_chart (.inl i) x).mpr hi

/-! ## Segre -/

end OAI.NumberTheory.Transcendence.LineBundle
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Proj_AmplePowers
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.ProjectiveLine.instIsClosedImmersionMk _root_.AlgebraicGeometry.SFT.instCompactSpaceCarrierCarrierCommRingCatX _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarConstOfModule _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarPullAb _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarPullCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarTermOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarConst _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarPtPullSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instNonemptyAmbient
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.frob_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.ModSh.detPiLine_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.chart_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_hom_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_inv_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.lift_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_hom_raw _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_inv_coord _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLineOfEq_stalk_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Powers of ample line bundles

Basis of opens, immersion pullback, very ample powers.
-/

section

open CategoryTheory Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.LineBundle

open Filter Topology

theorem compact_eventually {X ι : Type*} [TopologicalSpace X] [CompactSpace X]
    {l : Filter ι} {P : ι → X → Prop}
    (h : ∀ x, ∃ U ∈ 𝓝 x, ∀ᶠ i in l, ∀ y ∈ U, P i y) :
    ∀ᶠ i in l, ∀ y, P i y := by
  have : ∀ᶠ z in l ×ˢ 𝓝ˢ (Set.univ : Set X), P z.1 z.2 := by
    refine isCompact_univ.mem_prod_nhdsSet_of_forall fun x _ => ?_
    obtain ⟨U, hx, h⟩ := h x
    exact mem_prod_iff.mpr ⟨_, h, U, hx, fun _ hz => hz.1 _ hz.2⟩
  exact this.curry.mono fun _ hi y => hi.self_of_nhdsSet y (Set.mem_univ y)

theorem eventually_of_progressions {p : ℕ → Prop} {d : ℕ} (hd : 0 < d)
    (h : ∀ r : ℕ, ∀ᶠ n in atTop, p (d*n+r)) :
    ∀ᶠ n in atTop, p n := by
  obtain ⟨k, hk⟩ := eventually_atTop.mp (eventually_all.mpr fun r : Fin d => h r)
  filter_upwards [eventually_ge_atTop (k*d)] with n hn
  simpa [Nat.div_add_mod] using hk (n/d) ((Nat.le_div_iff_mul_le hd).mpr hn)
    ⟨n % d, Nat.mod_lt n hd⟩


variable {X Y S : Scheme.{0}} {L : X.Line}

theorem IsAmple.exists_unitOpen_le (h : L.IsAmple) {x : X} {U : X.Opens} (hx : x ∈ U) :
    ∃ n : ℕ, 0 < n ∧ ∃ s : X.Raw, (L^n).Reg s ∧ x ∈ X.unitOpen s ∧
      IsAffineOpen (X.unitOpen s) ∧ X.unitOpen s ≤ U := by
  have := h.compactSpace
  have := h.isSeparated
  obtain ⟨d, hd, t, ht, hu, ha⟩ := h.exists_affine x
  obtain ⟨b, hi, hb⟩ := ha.exists_basicOpen_le (⟨x, hx⟩ : U) (ht.mem_unitOpen.mpr hu)
  obtain ⟨n, hn, s, hs, -, e⟩ :=
    ((eventually_gt_atTop 0).and (ht.eventually_extend_func (X.regOn_rawOf _ b))).exists
  rw [Scheme.unitOpen_rawOf, inf_eq_right.mpr (X.basicOpen_le b)] at e
  refine ⟨d*n, Nat.mul_pos hd hn, s, by rwa [pow_mul], ?_⟩
  rw [e]
  exact ⟨hb, ha.basicOpen b, hi⟩

/-- Pullback to a compact scheme along an immersion is ample. -/
theorem IsAmple.pull_immersion (h : L.IsAmple) (f : Y ⟶ X) [IsImmersion f] [CompactSpace Y] :
    (f.lineMap L).IsAmple where
  compactSpace := inferInstance
  exists_affine y := by
    have hy : f y ∈ f.coborderRange := by
      have : f y = (f.liftCoborder ≫ f.coborderRange.ι) y := by rw [f.liftCoborder_ι]
      rw [this]
      exact (f.liftCoborder y).property
    obtain ⟨d, hd, s, hs, hx, ha, hi⟩ := h.exists_unitOpen_le hy
    refine ⟨d, hd, f.rawMap s, ?_, (hs.mem_unitOpen.mp hx).map (f.mapOs y), ?_⟩
    · rw [← map_pow]; exact hs.pull f
    rw [← hs.preimage_unitOpen, ← f.liftCoborder_ι, Scheme.Hom.comp_preimage]
    apply IsAffineOpen.preimage
    rw [← Scheme.Hom.isAffineOpen_iff_of_isOpenImmersion f.coborderRange.ι,
      Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_eq_right.mpr hi]
    exact ha

variable {f : X ⟶ S}

theorem IsVeryAmple.isAmple [CompactSpace X] [IsAffine S] (h : L.IsVeryAmple f) :
    L.IsAmple := by
  obtain ⟨ι, _, g, _, e⟩ := h
  have : IsAffineHom (prod.snd : S ⨯ PSpace ι ⟶ _) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasBinaryProduct' _ _) (by infer_instance)
  apply IsAmple.of_isomorphic _ e
  rw [← prod.lift_snd f g, Scheme.Hom.comp_lineMap]
  exact ((PSpace.isAmple_O1 ι).pull_affine prod.snd).pull_immersion (prod.lift f g)

/-- Around a given point, all sufficiently high twists have a section
cutting out the *same* affine neighborhood. -/
theorem IsAmple.exists_eventually_unitOpen (h : L.IsAmple) (M : X.Line)
    {x : X} {U : X.Opens} (hx : x ∈ U) :
    ∃ V : X.Opens, x ∈ V ∧ IsAffineOpen V ∧ V ≤ U ∧
      ∀ᶠ n : ℕ in atTop, ∃ s : X.Raw, (L^n * M).Reg s ∧ X.unitOpen s = V := by
  have := h.compactSpace
  have := h.isSeparated
  obtain ⟨u, hu⟩ := L.exists_frame' x
  obtain ⟨v, hv⟩ := M.exists_frame' x
  obtain ⟨W, hxW, hu⟩ := hu.exists_regOn
  obtain ⟨Z, hxZ, hv⟩ := hv.exists_regOn
  obtain ⟨d, hd, t, ht, hxt, ha, hi⟩ :=
    h.exists_unitOpen_le (show x ∈ U ⊓ W ⊓ Z from ⟨⟨hx,hxW⟩,hxZ⟩)
  refine ⟨_, hxt, ha, fun _ hy => (hi hy).1.1, eventually_of_progressions hd fun r => ?_⟩
  have hr : (L^r * M).RegOn (X.unitOpen t) (u ^ r * v : X.Rawˣ).val := by
    rw [Units.val_mul, Units.val_pow_eq_pow_val]
    exact fun _ hy => ((hu (hi hy).1.2).pow r).mul (hv (hi hy).2)
  filter_upwards [ht.eventually_extend hr] with n hn
  obtain ⟨s, hs, -, e⟩ := hn
  exact ⟨s, by rwa [pow_add, pow_mul, mul_assoc], by rw [e, Scheme.unitOpen_coe_unit, inf_top_eq]⟩

theorem IsAmple.eventually_exists_unitOpen (h : L.IsAmple) (M : X.Line) :
    ∀ᶠ n : ℕ in atTop, ∀ x : X, ∃ s : X.Raw,
      (L^n * M).Reg s ∧ IsUnit (s x) ∧ IsAffineOpen (X.unitOpen s) := by
  have := h.compactSpace
  refine compact_eventually fun x => ?_
  obtain ⟨V, hx, ha, -, hv⟩ := h.exists_eventually_unitOpen M (show x ∈ (⊤ : X.Opens) from trivial)
  refine ⟨V, V.isOpen.mem_nhds hx, hv.mono ?_⟩
  rintro _ ⟨s, hs, rfl⟩ y hy
  exact ⟨s, hs, hs.mem_unitOpen.mp hy, ha⟩

theorem IsAmple.eventually_globallyGenerated_mul (h : L.IsAmple) (M : X.Line) :
    ∀ᶠ n : ℕ in atTop, (L^n * M).GloballyGenerated :=
  (h.eventually_exists_unitOpen M).mono fun _ hn x =>
    let ⟨_, hs, hx, _⟩ := hn x
    ⟨_, hs, hx⟩

theorem IsAmple.eventually_globallyGenerated (h : L.IsAmple) :
    ∀ᶠ n : ℕ in atTop, (L^n).GloballyGenerated := by
  simpa using h.eventually_globallyGenerated_mul 1

/-! ## Very ample powers -/

section

variable [IsAffine S]

private theorem eventually_embedsChart (f : X ⟶ S) [LocallyOfFiniteType f]
    [CompactSpace X] [QuasiSeparatedSpace X]
    {s : X.Raw} (hs : L.Reg s) (ha : IsAffineOpen (X.unitOpen s)) :
    ∀ᶠ n : ℕ in atTop, (L^n).EmbedsChart f (s^n) := by
  obtain ⟨B, hb⟩ := f.exists_sectionGenerators ha
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    (eventually_all_finset B).mpr (fun b _ => hs.eventually_extend_func (X.regOn_rawOf _ b))]
    with n hn hi
  refine ⟨_, X.unitOpen_pow s hn.ne', ha, B, hb, fun b hmem => ?_⟩
  obtain ⟨w, hw, e, -⟩ := hi b hmem
  exact ⟨w, hw, fun x hx => by rw [e x hx, X.rawOf_apply b hx, Pi.pow_apply]⟩

theorem IsAmple.exists_isVeryAmple (h : L.IsAmple) (f : X ⟶ S) [LocallyOfFiniteType f] :
    ∃ d : ℕ, 0 < d ∧ (L^d).IsVeryAmple f := by
  have := h.compactSpace
  have := h.isSeparated
  obtain ⟨k, hk, ι, _, s, hg, ha⟩ := h.exists_generates
  obtain ⟨n, hn, hi⟩ := ((eventually_gt_atTop 0).and (eventually_all.mpr
    (fun i => eventually_embedsChart f (hg.reg i) (ha i)))).exists
  refine ⟨k*n, Nat.mul_pos hk hn, ?_⟩
  rw [pow_mul]
  refine isVeryAmple_of_embedsChart fun x => ?_
  obtain ⟨i, hx⟩ := hg.exists_isUnit x
  exact ⟨_, (hg.reg i).pow n, hx.pow _, hi i⟩

theorem IsAmple.isQuasiProjective (h : L.IsAmple) (f : X ⟶ S) [LocallyOfFiniteType f] :
    IsQuasiProjective f := by
  have := h.compactSpace
  obtain ⟨_, _, hd⟩ := h.exists_isVeryAmple f
  exact hd.isQuasiProjective

end

end OAI.NumberTheory.Transcendence.LineBundle

namespace AlgebraicGeometry

variable {X S : Scheme.{0}} (f : X ⟶ S) [IsAffine S]

theorem IsQuasiProjective.exists_isAmple [IsQuasiProjective f] :
    ∃ L : X.Line, L.IsAmple := by
  have : QuasiCompact f := IsQuasiProjective.quasiCompact
  have := QuasiCompact.compactSpace_of_compactSpace f
  obtain ⟨L, h⟩ := exists_isVeryAmple f
  exact ⟨L, h.isAmple⟩

theorem isQuasiProjective_iff_exists_isAmple :
    IsQuasiProjective f ↔ LocallyOfFiniteType f ∧ ∃ L : X.Line, L.IsAmple :=
  ⟨fun _ => ⟨IsQuasiProjective.locallyOfFiniteType f, IsQuasiProjective.exists_isAmple f⟩,
    fun ⟨_, _, h⟩ => h.isQuasiProjective f⟩

end AlgebraicGeometry
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Proj_AmpleRel
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarConstOfModule _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarPullAb _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarPullCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarTermOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarConst _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarPtPullSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instNonemptyAmbient
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Relative ampleness

If L is ample over Y and Y has ample M, then L ⊗ f* M^n
is ample for n sufficiently large.
-/

section

open CategoryTheory Limits AlgebraicGeometry Filter

namespace OAI.NumberTheory.Transcendence.LineBundle

variable {X Y : Scheme.{0}} {L K : X.Line} {U V : X.Opens} {x : X}

theorem isAffineOpen_inf_unitOpen_iff (t : X.Raw) :
    IsAffineOpen (U ⊓ X.unitOpen t) ↔
      IsAffineOpen (U.toScheme.unitOpen (U.ι.rawMap t)) := by
  rw [← U.ι.preimage_unitOpen_of_open t U.ι.isOpenEmbedding.isOpenMap,
    ← Scheme.Hom.isAffineOpen_iff_of_isOpenImmersion U.ι,
    Scheme.Hom.image_preimage_eq_opensRange_inf, U.opensRange_ι]

theorem isAmpleOn_iff :
    L.IsAmpleOn U ↔ IsCompact (U : Set X) ∧
      ∀ x ∈ U, ∃ n : ℕ, 0 < n ∧ ∃ t : X.Raw, (L^n).RegOn U t ∧ IsUnit (t x) ∧
        IsAffineOpen (U ⊓ X.unitOpen t) := by
  constructor
  · intro h
    refine ⟨isCompact_iff_compactSpace.mpr h.compactSpace, fun x hx => ?_⟩
    obtain ⟨n, hn, s, hs, hu, ha⟩ := h.exists_affine ⟨x,hx⟩
    obtain ⟨t, rfl⟩ := U.ι.rawMap_surjective s
    rw [← map_pow, reg_pull_ι] at hs
    exact ⟨n, hn, t, hs, (U.ι.isUnit_rawMap _ _).mp hu, (isAffineOpen_inf_unitOpen_iff t).mpr ha⟩
  · rintro ⟨hc, h⟩
    refine ⟨isCompact_iff_compactSpace.mp hc, fun x => ?_⟩
    obtain ⟨n, hn, t, ht, hu, ha⟩ := h x.val x.property
    exact ⟨n, hn, _, by rwa [← map_pow, reg_pull_ι], (U.ι.isUnit_rawMap t x).mpr hu,
      (isAffineOpen_inf_unitOpen_iff t).mp ha⟩

theorem IsAmple.on (h : L.IsAmple) (hc : IsCompact (U : Set X)) :
    L.IsAmpleOn U :=
  have : CompactSpace U.toScheme := isCompact_iff_compactSpace.mp hc
  h.pull_immersion U.ι

theorem IsAmpleOn.mono (h : L.IsAmpleOn V) (hi : U ≤ V) (hc : IsCompact (U : Set X)) :
    L.IsAmpleOn U := by
  have : CompactSpace U.toScheme := isCompact_iff_compactSpace.mp hc
  unfold IsAmpleOn
  rw [← X.homOfLE_ι hi, Scheme.Hom.comp_lineMap]
  exact h.pull_immersion _

theorem eventually_isAmple_of_mixed [CompactSpace X]
    (hg : ∀ᶠ n : ℕ in atTop, (K^n).GloballyGenerated)
    (h : ∀ x : X, ∃ d : ℕ, 0 < d ∧ ∃ (k : ℕ) (s : X.Raw),
      (L^d * K^k).Reg s ∧ IsUnit (s x) ∧ IsAffineOpen (X.unitOpen s)) :
    ∀ᶠ n : ℕ in atTop, (L * K^n).IsAmple := by
  suffices ∀ᶠ n : ℕ in atTop, ∀ x : X, Covered (L * K^n) x from
    this.mono fun _ hc => ⟨inferInstance, hc⟩
  refine compact_eventually fun x => ?_
  obtain ⟨d, hd, k, s, hs, hx, ha⟩ := h x
  refine ⟨X.unitOpen s, (X.unitOpen s).isOpen.mem_nhds (hs.mem_unitOpen.mpr hx), ?_⟩
  obtain ⟨m, hgen⟩ := eventually_atTop.mp hg
  filter_upwards [eventually_ge_atTop (k+m)] with n hn y hy
  have : k+m ≤ n*d := hn.trans (Nat.le_mul_of_pos_right n hd)
  obtain ⟨t, ht, hu⟩ := hgen (n*d-k) (by omega) y
  refine ⟨d, hd, s * t, ?_, (hs.mem_unitOpen.mp hy).mul hu, ?_⟩
  · simpa only [mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega : k ≤ n*d),
      mul_pow, ← pow_mul] using hs.mul ht
  · rw [Scheme.unitOpen_mul]
    exact ht.isAffineOpen_inf ha

theorem eventually_isAmple_of_cover [CompactSpace X] [QuasiSeparatedSpace X]
    (hg : ∀ᶠ n : ℕ in atTop, (K^n).GloballyGenerated)
    (h : ∀ x : X, ∃ (k : ℕ) (s : X.Raw),
      (K^k).Reg s ∧ x ∈ X.unitOpen s ∧ L.IsAmpleOn (X.unitOpen s)) :
    ∀ᶠ n : ℕ in atTop, (L * K^n).IsAmple := by
  refine eventually_isAmple_of_mixed hg fun x => ?_
  obtain ⟨k, s, hs, hx, h⟩ := h x
  obtain ⟨d, hd, t, ht, hu, ha⟩ := (isAmpleOn_iff.mp h).2 x hx
  obtain ⟨n, w, hw, e, ew⟩ := (hs.eventually_extend ht).exists
  exact ⟨d, hd, k*n, w, by rw [mul_comm, pow_mul]; exact hw,
    by rw [e x hx]; exact ((hs.mem_unitOpen.mp hx).pow n).mul hu, by rwa [ew]⟩

variable {f : X ⟶ Y}

namespace IsRelAmple

theorem quasiCompact (h : L.IsRelAmple f) : QuasiCompact f := by
  let : IsZariskiLocalAtTarget (@QuasiCompact.{0}) :=
    @HasAffineProperty.instIsZariskiLocalAtTarget _ _
      instHasAffinePropertyQuasiCompactCompactSpaceCarrierCarrierCommRingCat
  refine IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict fun y => ?_
  obtain ⟨W, hy, ha, hw⟩ := h y
  have := hw.compactSpace
  have : IsAffine W := ha
  exact ⟨W, hy, by infer_instance⟩

theorem isSeparated (h : L.IsRelAmple f) : IsSeparated f := by
  refine IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict fun y => ?_
  obtain ⟨W, hy, _, hw⟩ := h y
  have := hw.isSeparated
  exact ⟨W, hy, by infer_instance⟩

theorem eventually_isAmple (h : L.IsRelAmple f) {M : Y.Line} (hM : M.IsAmple) :
    ∀ᶠ n : ℕ in atTop, (L * f.lineMap M ^ n).IsAmple := by
  have := h.quasiCompact
  have := h.isSeparated
  have := hM.compactSpace
  have := hM.isSeparated
  have := QuasiCompact.compactSpace_of_compactSpace f
  have : X.IsSeparated := by
    constructor
    rw [← terminal.comp_from f]
    infer_instance
  refine eventually_isAmple_of_cover ?_ (fun x => ?_)
  · filter_upwards [hM.eventually_globallyGenerated] with n hn
    rw [← map_pow]
    exact hn.pull f
  · obtain ⟨W, hx, -, hw⟩ := h (f x)
    obtain ⟨k, -, s, hs, hu, ha, hi⟩ := hM.exists_unitOpen_le hx
    refine ⟨k, f.rawMap s, by rw [← map_pow]; exact hs.pull f, ?_⟩
    rw [← hs.preimage_unitOpen]
    exact ⟨hu, hw.mono (fun _ hy => hi hy)
      (QuasiCompact.isCompact_preimage (f := f) _ (Y.unitOpen s).isOpen ha.isCompact)⟩

end IsRelAmple

end OAI.NumberTheory.Transcendence.LineBundle
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Blowup_Projective
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.ProjectiveLine.instIsProjectiveπ _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instNonemptyAmbient
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Projectivity of blowups

In particular the blowup of a quasi-projective scheme
(over an affine base) in an ideal of finite type is projective
over the scheme.
-/

section
noncomputable section

open CategoryTheory Filter

namespace AlgebraicGeometry.Scheme.IdealSheafData.IsBlowup

variable {X Y : Scheme.{0}} {p : Y ⟶ X} {I : X.IdealSheafData}
  {M : Y.Line} {e : Y.Raw}


lemma isRelAmple (h : I.IsBlowup p) (hf : I.FG)
    (hm : M.Reg e) (he : ∀ y, (I.comap p).stalk y = Ideal.span {e y}) :
    M⁻¹.IsRelAmple p := by
  intro x
  obtain ⟨U, hu, hx, _⟩ := exists_isAffineOpen_mem_and_subset (show x ∈ (⊤ : X.Opens) from trivial)
  exact ⟨U, hx, hu, h.isAmple_restrict hf hm he hu⟩

lemma exists_isAmple (h : I.IsBlowup p) (hf : I.FG)
    {L : X.Line} (ha : L.IsAmple) :
    ∃ N : Y.Line, N.IsAmple := by
  obtain ⟨M,e,hm,he⟩ := h.isCartier.exists_line
  obtain ⟨n,hn⟩ := ((h.isRelAmple hf hm he).eventually_isAmple ha).exists
  exact ⟨_,hn⟩

variable {S : Scheme.{0}} [IsAffine S]

lemma isQuasiProjective_comp (h : I.IsBlowup p) (hf : I.FG)
    (f : X ⟶ S) [IsQuasiProjective f] :
    IsQuasiProjective (p ≫ f) := by
  obtain ⟨L,hL⟩ := IsQuasiProjective.exists_isAmple f
  have := h.proper hf
  have := IsQuasiProjective.locallyOfFiniteType f
  exact (isQuasiProjective_iff_exists_isAmple _).mpr ⟨inferInstance, h.exists_isAmple hf hL⟩

lemma isProjective (h : I.IsBlowup p) (hf : I.FG)
    (f : X ⟶ S) [IsQuasiProjective f] :
    IsProjective p :=
  (isProjective_iff p).mpr
    ⟨(IsQuasiProjective.comp_iff p f).mp (h.isQuasiProjective_comp hf f), h.proper hf⟩

end AlgebraicGeometry.Scheme.IdealSheafData.IsBlowup

namespace AlgebraicGeometry.Scheme

variable {X Y : Scheme.{0}}

variable {U : Set X}

lemma AmpleUnit.preimage (h : AmpleUnit U) (p : Y ⟶ X) [IsAffineHom p] :
    AmpleUnit (p ⁻¹' U) := by
  obtain ⟨L,s,hL,hs,hu⟩ := h
  exact ⟨_,_,hL.pull_affine p, hs.pull p,
    fun y ↦ (isUnit_map_iff (p.mapOs y) _).trans (hu (p y))⟩

open IdealSheafData

lemma AmpleUnit.blowup (h : AmpleUnit U) {p : Y ⟶ X} {I : X.IdealSheafData}
    (hp : I.IsBlowup p) (hf : I.FG) (avoid : ∀ x ∈ U, I.stalk x = ⊤) :
    AmpleUnit (p ⁻¹' U) := by
  obtain ⟨L,s,hL,hs,hu⟩ := h
  have hu' (y) : IsUnit (p.rawMap s y) ↔ p y ∈ U :=
    (isUnit_map_iff (p.mapOs y) _).trans (hu (p y))
  have := hp.proper hf
  have := hL.compactSpace
  have := QuasiCompact.compactSpace_of_compactSpace p
  obtain ⟨M,e,hm,he⟩ := hp.isCartier.exists_line
  have ha := (hp.isRelAmple hf hm he).eventually_isAmple hL
  have hb := eventually_exists_subtract (hs.pull p) hm
    (fun y ↦ (hp.isCartier.principal y).of_le_span (he y).le)
    (fun y h ↦ by
      rw [← Ideal.span_singleton_eq_top, ← he, stalk_comap, avoid _ ((hu' y).mp h), Ideal.map_top])
  obtain ⟨n,hn,s',hr,_,h'⟩ := (ha.and hb).exists
  exact ⟨_,_,hn,hr,fun y ↦ (h' y).trans (hu' y)⟩

end AlgebraicGeometry.Scheme
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Ideal_Multiplicity
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Multiplicities for ideal sheaves

Colength in a stalk; finite precisely at a point outside support or generic
in support (locally noetherian case). Generic points in support of an
effective Cartier divisor have codimension one.
-/

section

noncomputable section

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.Scheme

open IdealSheafData

universe u
variable {X Y : Scheme.{u}} {x : X}

namespace Hom

variable (i : Y ⟶ X) [IsClosedImmersion i]

lemma mem_support_ker (x : X) : x ∈ i.ker.support ↔ x ∈ Set.range i := by
  change x ∈ (i.ker.support : Set X) ↔ _
  rw [support_ker,i.isClosedEmbedding.isClosed_range.closure_eq]

end Hom

end AlgebraicGeometry.Scheme
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Proj_AmpleClopen
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.ProjectiveLine.instIsClosedImmersionMk _root_.AlgebraicGeometry.ProjectiveLine.instIsProperπ _root_.AlgebraicGeometry.SFT.instIsIsoPost _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarConstOfModule _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarPullAb _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarPullCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarTermOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarConst _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarPtPullSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
attribute [-simp] _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfRaw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfVector _root_.AlgebraicGeometry.AffineSpace.rawMap_map _root_.AlgebraicGeometry.AffineSpace.rawMap_reindex _root_.AlgebraicGeometry.Scheme.Hom.Tangent.add_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.neg_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_add _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_base _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_one _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sub _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_zero _root_.AlgebraicGeometry.Scheme.Hom.Tangent.smul_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.sub_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.zero_raw _root_.AlgebraicGeometry.Scheme.Hom.dPt_raw _root_.AlgebraicGeometry.Scheme.Hom.eval_spCoord _root_.AlgebraicGeometry.Scheme.Hom.relD_raw _root_.AlgebraicGeometry.Scheme.Hom.spCoord_ofSpCoord _root_.AlgebraicGeometry.Scheme.Hom.vertIncl_raw _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.IdealSheafData.map_germOs_ideal _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_bot _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_comap _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_iSup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_inf _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_ofStalk _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_radical _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_sup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_top _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptOs _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptOs_map _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptRes _root_.AlgebraicGeometry.Scheme.pt.eval_conj _root_.AlgebraicGeometry.Scheme.pt.eval_ptOs _root_.AlgebraicGeometry.Scheme.pt.eval_ptRes _root_.AlgebraicGeometry.Scheme.pt.ptOs_map_evalOs _root_.AlgebraicGeometry.Scheme.pt.ptOs_map_evalOs' _root_.AlgebraicGeometry.Scheme.pt.support_ptOs _root_.AlgebraicGeometry.Sp.eval_raw _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.id_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.add_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.arrow_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.app'_rfl _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.deg0_rawMap_val _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.eval_scalar _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.homMk_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.homMk_scal _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.map_app _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.omegaMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.pieceMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.base_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.gen_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.lift_app _root_.OAI.NumberTheory.Transcendence.Geom.fromPushSec_pushSec _root_.OAI.NumberTheory.Transcendence.Geom.pushSec_app _root_.OAI.NumberTheory.Transcendence.Geom.pushSec_fromPushSec _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.frob_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.pull_affineMap _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.lift_postcomp _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.lift_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.postcomp_lift _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.toMulti_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.piCongrRight_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.prodCongr_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.coprod_inl _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.coprod_inr _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.coprod_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.curry_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.exterior_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.lift_curry _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.piMap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.pi_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.prodMap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.prod_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.piMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.pi_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.prodMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.prod_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.applySections_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.curry_lift _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.flip_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.lift_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.smul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.detPiLine_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.exteriorOne_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.exteriorZero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.fst_prod _root_.OAI.NumberTheory.Transcendence.ModSh.fst_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.inl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.inr_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.piOver_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piOver_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSec_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSections_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.prodOver_fst _root_.OAI.NumberTheory.Transcendence.ModSh.prodOver_snd _root_.OAI.NumberTheory.Transcendence.ModSh.prodOver_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.prodSec_fst _root_.OAI.NumberTheory.Transcendence.ModSh.prodSec_snd _root_.OAI.NumberTheory.Transcendence.ModSh.prodSec_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.prodSections_fst _root_.OAI.NumberTheory.Transcendence.ModSh.prodSections_snd _root_.OAI.NumberTheory.Transcendence.ModSh.prodSections_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.proj_pi _root_.OAI.NumberTheory.Transcendence.ModSh.proj_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.single_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.snd_prod _root_.OAI.NumberTheory.Transcendence.ModSh.snd_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorAssoc_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorComm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorLid_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorRid_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorTwist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tmul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.wedgeMul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.wedgeSh_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.liftLog_hom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.lift_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.pull_liftLog _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.comm _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pre _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.chart_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_hom_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_inv_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.lift_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_hom_raw _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_inv_coord _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.descOf_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.desc_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.castBase_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comm_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_stalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.ofInj_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.over_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.post_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.pre_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.sections_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.eval_map _root_.OAI.NumberTheory.Transcendence.PrelogSh.over_α_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.pow_app _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.restrictStalk_restrictModHom _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLineOfEq_stalk_apply _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_symm
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Ampleness on clopen covers
-/

section
noncomputable section

open AlgebraicGeometry CategoryTheory Filter

namespace OAI.NumberTheory.Transcendence.LineBundle

variable {X : Scheme.{0}} {L : X.Line}

/-- Extend a line bundle section from a clopen set by zero. -/
theorem RegOn.extend_clopen {U : X.Opens} {s : X.Raw} (hs : L.RegOn U s)
    (hc : IsClosed (U : Set X)) :
    ∃ t : X.Raw, L.Reg t ∧ (∀ x ∈ U, t x = s x) ∧ X.unitOpen t = U ⊓ X.unitOpen s := by
  classical
  let t : X.Raw := fun x => if x ∈ U then s x else 0
  have ht : L.Reg t := by
    intro x
    by_cases hx : x ∈ U
    · exact (hs hx).congr (mem_of_superset (U.isOpen.mem_nhds hx)
        (fun _ hy => (ite_eq_left hy).symm))
    · exact (L.regAt_zero x).congr (mem_of_superset (hc.isOpen_compl.mem_nhds hx)
        (fun _ hy => (ite_eq_right hy).symm))
  refine ⟨t, ht, fun _ hx => ite_eq_left hx, ?_⟩
  ext x
  change x ∈ X.unitOpen t ↔ x ∈ U ∧ x ∈ X.unitOpen s
  by_cases hx : x ∈ U
  · rw [and_iff_right hx, ht.mem_unitOpen, (hs hx).mem_unitOpen]
    simp [t,hx]
  · simp [hx, ht.mem_unitOpen, t]

theorem isAmple_of_clopen [CompactSpace X]
    (h : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ IsClosed (U : Set X) ∧ L.IsAmpleOn U) :
    L.IsAmple := by
  refine ⟨inferInstance, fun x => ?_⟩
  obtain ⟨U, hx, hc, ha⟩ := h x
  obtain ⟨n, hn, s, hs, hu, ha⟩ := (isAmpleOn_iff.mp ha).2 x hx
  obtain ⟨t, ht, e, ew⟩ := hs.extend_clopen hc
  exact ⟨n, hn, t, ht, by rwa [e x hx], by rwa [ew]⟩

theorem isAmple_iff_clopen {ι : Type*} [Finite ι] (U : ι → X.Opens)
    (hc : ∀ i, IsClosed (U i : Set X)) (cov : ∀ x : X, ∃ i, x ∈ U i) :
    L.IsAmple ↔ ∀ i, L.IsAmpleOn (U i) := by
  constructor
  · intro h i
    have := h.compactSpace
    exact h.on (hc i).isCompact
  · intro h
    have : CompactSpace X := by
      constructor
      rw [← Set.iUnion_eq_univ_iff.mpr (show ∀ x, ∃ i, x ∈ (U i : Set X) from cov)]
      exact isCompact_iUnion fun i => (isAmpleOn_iff.mp (h i)).1
    exact isAmple_of_clopen fun x => let ⟨i,hx⟩ := cov x; ⟨_, hx, hc i, h i⟩

theorem IsAmple.opensRange {Y : Scheme.{0}} (p : Y ⟶ X) [IsOpenImmersion p]
    (h : (p.lineMap L).IsAmple) : L.IsAmpleOn p.opensRange := by
  unfold IsAmpleOn
  rw [← Scheme.Hom.isoOpensRange_inv_comp, Scheme.Hom.comp_lineMap]
  exact h.pull_affine _

theorem isAmple_iff_clopen_cover {ι : Type*} [Finite ι] {Y : ι → Scheme.{0}}
    (p : ∀ i, Y i ⟶ X) [∀ i, IsOpenImmersion (p i)] [∀ i, IsClosedImmersion (p i)]
    (cov : ∀ x : X, ∃ i, x ∈ Set.range (p i)) :
    L.IsAmple ↔ ∀ i, ((p i).lineMap L).IsAmple :=
  ⟨fun h _ => h.pull_affine _, fun h =>
    (isAmple_iff_clopen (fun i => (p i).opensRange)
      (fun i => (p i).isClosedMap.isClosed_range) cov).mpr fun i => (h i).opensRange _⟩

end OAI.NumberTheory.Transcendence.LineBundle
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Proj_ProjectiveClopen
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.ProjectiveLine.instIsClosedImmersionMk _root_.AlgebraicGeometry.ProjectiveLine.instIsProjectiveπ _root_.AlgebraicGeometry.ProjectiveLine.instIsProperπ _root_.AlgebraicGeometry.SFT.instIsIsoPost _root_.AlgebraicGeometry.SFT.instMonoClosedImm _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarConstOfModule _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarPullAb _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarPullCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarTermOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarConst _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarPtPullSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDistribMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instModule _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture
attribute [-simp] _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfRaw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfVector _root_.AlgebraicGeometry.AffineSpace.rawMap_map _root_.AlgebraicGeometry.AffineSpace.rawMap_reindex _root_.AlgebraicGeometry.Scheme.Hom.Tangent.add_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.neg_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_add _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_base _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_one _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sub _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_zero _root_.AlgebraicGeometry.Scheme.Hom.Tangent.smul_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.sub_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.zero_raw _root_.AlgebraicGeometry.Scheme.Hom.dPt_raw _root_.AlgebraicGeometry.Scheme.Hom.eval_spCoord _root_.AlgebraicGeometry.Scheme.Hom.relD_raw _root_.AlgebraicGeometry.Scheme.Hom.spCoord_ofSpCoord _root_.AlgebraicGeometry.Scheme.Hom.vertIncl_raw _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.IdealSheafData.map_germOs_ideal _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_bot _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_comap _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_iSup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_inf _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_ofStalk _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_radical _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_sup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_top _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptOs _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptOs_map _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptRes _root_.AlgebraicGeometry.Scheme.pt.eval_conj _root_.AlgebraicGeometry.Scheme.pt.eval_ptOs _root_.AlgebraicGeometry.Scheme.pt.eval_ptRes _root_.AlgebraicGeometry.Scheme.pt.ptOs_map_evalOs _root_.AlgebraicGeometry.Scheme.pt.ptOs_map_evalOs' _root_.AlgebraicGeometry.Scheme.pt.support_ptOs _root_.AlgebraicGeometry.Sp.eval_raw _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.id_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.add_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.arrow_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.app'_rfl _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.deg0_rawMap_val _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.eval_scalar _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.homMk_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.homMk_scal _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.map_app _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.omegaMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.pieceMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.base_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.gen_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.lift_app _root_.OAI.NumberTheory.Transcendence.Geom.extract_gMap _root_.OAI.NumberTheory.Transcendence.Geom.extract_gOver _root_.OAI.NumberTheory.Transcendence.Geom.fromPushSec_pushSec _root_.OAI.NumberTheory.Transcendence.Geom.gMap_global _root_.OAI.NumberTheory.Transcendence.Geom.gMap_smul _root_.OAI.NumberTheory.Transcendence.Geom.gOver_global _root_.OAI.NumberTheory.Transcendence.Geom.pushSec_app _root_.OAI.NumberTheory.Transcendence.Geom.pushSec_fromPushSec _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.frob_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.pull_affineMap _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.lift_postcomp _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.lift_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.postcomp_lift _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.toMulti_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.piCongrRight_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.prodCongr_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.codRestrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.coprod_inl _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.coprod_inr _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.coprod_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.curry_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.exterior_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.lift_curry _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.piMap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.pi_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.prodMap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.prod_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.restrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.piMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.pi_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.prodMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.prod_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.applySections_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.curry_lift _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.flip_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.lift_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.smul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.bot_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.comap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.core_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.iSup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inclusion_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inf_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.le_core_iff _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.map_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mkQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.range_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.span_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.subtype_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.sup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.top_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.detPiLine_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.exteriorOne_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.exteriorZero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.fst_prod _root_.OAI.NumberTheory.Transcendence.ModSh.fst_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.homOfLine_apply _root_.OAI.NumberTheory.Transcendence.ModSh.inl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.inr_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piOver_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piOver_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSec_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSections_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.prodOver_fst _root_.OAI.NumberTheory.Transcendence.ModSh.prodOver_snd _root_.OAI.NumberTheory.Transcendence.ModSh.prodOver_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.prodSec_fst _root_.OAI.NumberTheory.Transcendence.ModSh.prodSec_snd _root_.OAI.NumberTheory.Transcendence.ModSh.prodSec_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.prodSections_fst _root_.OAI.NumberTheory.Transcendence.ModSh.prodSections_snd _root_.OAI.NumberTheory.Transcendence.ModSh.prodSections_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.proj_pi _root_.OAI.NumberTheory.Transcendence.ModSh.proj_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.single_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.smulEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.snd_prod _root_.OAI.NumberTheory.Transcendence.ModSh.snd_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorAssoc_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorComm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorLid_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorRid_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorTwist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tmul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.twRegAt_one _root_.OAI.NumberTheory.Transcendence.ModSh.twRegOn_one _root_.OAI.NumberTheory.Transcendence.ModSh.wedgeMul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.wedgeSh_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.liftLog_hom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.lift_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.pull_liftLog _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.comm _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pre _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.chart_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_hom_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_inv_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.lift_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_hom_raw _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_inv_coord _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.descOf_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.desc_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.castBase_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comm_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_stalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.ofInj_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.over_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.post_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.pre_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.sections_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.eval_map _root_.OAI.NumberTheory.Transcendence.PrelogSh.over_α_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.pow_app _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.restrictStalk_restrictModHom _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLineOfEq_stalk_apply _root_.OAI.NumberTheory.Transcendence.Sheets.coactAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.coact_add _root_.OAI.NumberTheory.Transcendence.Sheets.coact_const _root_.OAI.NumberTheory.Transcendence.Sheets.coact_neg _root_.OAI.NumberTheory.Transcendence.Sheets.coact_ofCoact _root_.OAI.NumberTheory.Transcendence.Sheets.coact_ofCoalgebra _root_.OAI.NumberTheory.Transcendence.Sheets.coact_sub _root_.OAI.NumberTheory.Transcendence.Sheets.coact_zero _root_.OAI.NumberTheory.Transcendence.Sheets.extract_coact _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_symm _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_germ _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_split _root_.OAI.NumberTheory.Transcendence.Site.G.coact_sheets _root_.OAI.NumberTheory.Transcendence.Site.G.dupRingHom_apply _root_.OAI.NumberTheory.Transcendence.Site.G.dup_germ _root_.OAI.NumberTheory.Transcendence.Site.G.dup_global _root_.OAI.NumberTheory.Transcendence.Site.G.dup_intCast _root_.OAI.NumberTheory.Transcendence.Site.G.dup_natCast _root_.OAI.NumberTheory.Transcendence.Site.G.dup_smul _root_.OAI.NumberTheory.Transcendence.Site.G.extractRingHom_apply _root_.OAI.NumberTheory.Transcendence.Site.G.extract_bundle _root_.OAI.NumberTheory.Transcendence.Site.G.extract_dup _root_.OAI.NumberTheory.Transcendence.Site.G.extract_germ _root_.OAI.NumberTheory.Transcendence.Site.G.extract_global _root_.OAI.NumberTheory.Transcendence.Site.G.extract_intCast _root_.OAI.NumberTheory.Transcendence.Site.G.extract_map _root_.OAI.NumberTheory.Transcendence.Site.G.extract_map₂ _root_.OAI.NumberTheory.Transcendence.Site.G.extract_natCast _root_.OAI.NumberTheory.Transcendence.Site.G.extract_smul _root_.OAI.NumberTheory.Transcendence.Site.G.lift_germ _root_.OAI.NumberTheory.Transcendence.Site.G.mapRingHom_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map_extract_dup _root_.OAI.NumberTheory.Transcendence.Site.G.map_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map_global _root_.OAI.NumberTheory.Transcendence.Site.G.map_id _root_.OAI.NumberTheory.Transcendence.Site.G.map₂_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map₂_global _root_.OAI.NumberTheory.Transcendence.Site.G.pair_germ _root_.OAI.NumberTheory.Transcendence.Site.G.skyEquiv_apply _root_.OAI.NumberTheory.Transcendence.Site.G.split_bundle _root_.OAI.NumberTheory.Transcendence.Site.coact_chart
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Projectivity on clopen pieces

Both projectivity and quasi-projectivity can be glued in the source across
a finite clopen cover (over an arbitrary base).

Extend the projective embeddings on the pieces to global maps. Add markers
so that we remember the pieces. Taking the product of the resulting maps
gives an immersion into a scheme projective over the base. In the projective
case the image of each piece in the target is closed, hence so is the whole.
-/

section
noncomputable section

open CategoryTheory Limits

namespace AlgebraicGeometry

variable {X Y S : Scheme.{0}}

theorem Scheme.exists_glue_disjoint {ι : Type*} (U : ι → X.Opens)
    (cover : ∀ x : X, ∃ i, x ∈ U i) (disj : ∀ x i j, x ∈ U i → x ∈ U j → i = j)
    (a : ∀ i, (U i : Scheme) ⟶ Y) :
    ∃ g : X ⟶ Y, ∀ i, (U i).ι ≫ g = a i := by
  let 𝒰 := X.openCoverOfIsOpenCover U (top_unique fun x _ =>
    TopologicalSpace.Opens.mem_iSup.mpr (cover x))
  have e (i j) :
      pullback.fst (U i).ι (U j).ι ≫ a i = pullback.snd (U i).ι (U j).ι ≫ a j := by
    by_cases h : i = j
    · subst j
      rw [(cancel_mono (U i).ι).mp pullback.condition]
    have : IsEmpty ↥(pullback (U i).ι (U j).ι) := isEmpty_of_commSq ⟨pullback.condition⟩ (by
      rw [(U i).range_ι, (U j).range_ι]
      exact Set.disjoint_left.mpr fun _ hi hj => h (disj _ i j hi hj))
    exact isInitialOfIsEmpty.hom_ext _ _
  exact ⟨_, fun i => 𝒰.ι_glueMorphisms a e i⟩

/-- A map out of a clopen piece extends if we already have *some*
map on the whole source. -/
theorem Scheme.exists_extension_clopen {V : X.Opens} (hc : IsClosed (V : Set X))
    (a : (V : Scheme) ⟶ Y) (b : X ⟶ Y) : ∃ g, V.ι ≫ g = a := by
  classical
  let W : X.Opens := ⟨_, hc.isOpen_compl⟩
  let U : Bool → X.Opens := Bool.rec V W
  have cov (x : X) : ∃ i, x ∈ U i :=
    if h : x ∈ V then ⟨false,h⟩ else ⟨true,h⟩
  have disj (x : X) (i j) (hi : x ∈ U i) (hj : x ∈ U j) : i = j := by
    cases i <;> cases j
    · rfl
    · exact (hj hi).elim
    · exact (hi hj).elim
    · rfl
  obtain ⟨g, hg⟩ := exists_glue_disjoint U cov disj (Bool.rec a (W.ι ≫ b))
  exact ⟨g, hg false⟩

open OAI.NumberTheory.Transcendence

private theorem marker {V : X.Opens} (hc : IsClosed (V : Set X)) :
    ∃ b : X ⟶ PSpace Bool, b ⁻¹ᵁ PSpace.chart true = V := by
  classical
  let s : X.Raw := fun x => if x ∈ V then 1 else 0
  have hs : (1 : X.Line).Reg s := by
    intro x
    by_cases hx : x ∈ V
    · exact (LineBundle.regAt_one _ x).congr
        (Filter.mem_of_superset (V.isOpen.mem_nhds hx) fun _ hy => (OAI.ite_eq_left hy).symm)
    · exact (LineBundle.regAt_zero _ x).congr
        (Filter.mem_of_superset (hc.isOpen_compl.mem_nhds hx) fun _ hy => (OAI.ite_eq_right hy).symm)
  have hg : (1 : X.Line).Generates (Bool.rec (1 : X.Raw) s) :=
    ⟨Bool.rec (LineBundle.reg_one _) hs, fun _ => ⟨false, isUnit_one⟩⟩
  refine ⟨hg.hom, (hg.preimage_chart true).trans ?_⟩
  ext x
  change x ∈ X.unitOpen s ↔ _
  rw [hs.mem_unitOpen]
  by_cases hx : x ∈ V <;> simp [s, hx]

/-!
## Partial witnesses

A map over S into a projective S-scheme witnesses a set of pieces, if
each piece is the preimage of an open in the target and is immersed.
-/

private theorem Sees.factor {V : X.Opens} {g : X ⟶ Y} (h : Sees g V)
    {p : X ⟶ S} {q : S ⟶ Y} (e : p ≫ q = g) : Sees p V := by
  subst g
  obtain ⟨⟨W, hw⟩, hi⟩ := h
  rw [← Category.assoc] at hi
  exact ⟨⟨q ⁻¹ᵁ W, hw⟩, .of_comp _ q⟩

private theorem Sees.local_immersion {V : X.Opens} {g : X ⟶ Y} (h : Sees g V)
    {x : X} (hx : x ∈ V) : ∃ W : Y.Opens, g x ∈ W ∧ IsImmersion (g ∣_ W) := by
  obtain ⟨⟨W, rfl⟩, hi⟩ := h
  rw [← (isPullback_morphismRestrict g W).w] at hi
  exact ⟨W, hx, .of_comp _ W.ι⟩

private theorem Witness.union {f : X ⟶ S} {T T' : Set X.Opens}
    (h : Witness f T) (h' : Witness f T') : Witness f (T ∪ T') := by
  obtain ⟨_, p, q, hp, _, hs⟩ := h
  obtain ⟨_, p', q', hp', _, hs'⟩ := h'
  refine ⟨_, pullback.lift p p' (hp.trans hp'.symm), pullback.fst q q' ≫ q,
    by rw [pullback.lift_fst_assoc, hp], inferInstance, ?_⟩
  rintro V (h | h)
  · exact (hs V h).factor (pullback.lift_fst ..)
  · exact (hs' V h).factor (pullback.lift_snd ..)

private theorem witness_piece (f : X ⟶ S) {V : X.Opens} (hc : IsClosed (V : Set X))
    (h : IsQuasiProjective (V.ι ≫ f)) : Witness f {V} := by
  rcases isEmpty_or_nonempty V.toScheme with hV | ⟨⟨x⟩⟩
  · refine ⟨_, f, 𝟙 _, Category.comp_id _, inferInstance, ?_⟩
    rintro _ rfl
    exact ⟨⟨⊥, le_antisymm (fun _ hx => hx.elim)
      (fun x hx => (hV.false ⟨x,hx⟩).elim)⟩, inferInstance⟩
  obtain ⟨ι, _, g, hg⟩ := h.embedding
  obtain ⟨i, _⟩ := PSpace.exists_mem_chart (g x)
  obtain ⟨g₀, _⟩ := PSpace.exists_hom_chart (T := X) i (fun _ => 0)
  obtain ⟨a, ha⟩ := Scheme.exists_extension_clopen hc g g₀
  obtain ⟨b, hb⟩ := marker hc
  let p := prod.lift (prod.lift f a) b
  refine ⟨_, p, prod.fst ≫ prod.fst, by simp only [p]; erw [prod.lift_fst_assoc, prod.lift_fst],
    inferInstance, ?_⟩
  have hi : IsImmersion ((V.ι ≫ p) ≫ prod.fst) := by
    unfold p
    rwa [Category.assoc, prod.lift_fst, prod.comp_lift, ha]
  have hp : p ⁻¹ᵁ ((prod.snd : (S ⨯ PSpace ι) ⨯ PSpace Bool ⟶ _) ⁻¹ᵁ PSpace.chart true) = V := by
    unfold p
    rw [← Scheme.Hom.comp_preimage, prod.lift_snd, hb]
  exact fun _ hm => (Set.mem_singleton_iff.mp hm).symm ▸
    (show Sees p V from ⟨⟨_, hp⟩, .of_comp _ prod.fst⟩)

private theorem clopen_embedding (f : X ⟶ S) {T : Set X.Opens} (ht : T.Finite)
    (cov : ∀ x : X, ∃ V ∈ T, x ∈ V)
    (h : ∀ V ∈ T, IsClosed (V : Set X) ∧ IsQuasiProjective (V.ι ≫ f)) :
    ∃ (Z : Scheme) (p : X ⟶ Z) (q : Z ⟶ S),
      p ≫ q = f ∧ IsProjective q ∧ IsImmersion p := by
  have hw : Witness f T := by
    clear cov
    induction T, ht using Set.Finite.induction_on with
    | empty => exact ⟨_, f, 𝟙 _, Category.comp_id _, inferInstance, fun _ hx => hx.elim⟩
    | @insert V T _ _ ih =>
      obtain ⟨hc,hV⟩ := h V (.inl rfl)
      exact (witness_piece f hc hV).union (ih fun _ hx => h _ (.inr hx))
  obtain ⟨_, p, q, e, hq, hs⟩ := hw
  exact ⟨_, p, q, e, hq, IsImmersion.of_forall_exists_mem p fun x =>
    let ⟨V,hV,hx⟩ := cov x
    (hs V hV).local_immersion hx⟩

/-! ## Finite clopen gluing -/

variable {ι : Type*} [Finite ι] (f : X ⟶ S) (U : ι → X.Opens)

private theorem clopen_embedding_family (hc : ∀ i, IsClosed (U i : Set X))
    (cov : ∀ x : X, ∃ i, x ∈ U i)
    (h : ∀ i, IsQuasiProjective ((U i).ι ≫ f)) :
    ∃ (Z : Scheme) (p : X ⟶ Z) (q : Z ⟶ S),
      p ≫ q = f ∧ IsProjective q ∧ IsImmersion p := by
  refine clopen_embedding f (Set.finite_range U)
    (fun x => let ⟨i,hx⟩ := cov x; ⟨_, ⟨i,rfl⟩, hx⟩) ?_
  rintro _ ⟨i,rfl⟩
  exact ⟨hc i, h i⟩

theorem IsProjective.of_clopen (hc : ∀ i, IsClosed (U i : Set X))
    (cov : ∀ x : X, ∃ i, x ∈ U i)
    (h : ∀ i, IsProjective ((U i).ι ≫ f)) : IsProjective f := by
  obtain ⟨_, p, q, rfl, _, _⟩ := clopen_embedding_family f U hc cov
    (fun i => have := h i; isQuasiProjective _)
  have := isProper q
  have : IsClosed (Set.range p) := by
    have e : Set.range p = ⋃ i, Set.range ((U i).ι ≫ p) := by
      apply Set.Subset.antisymm
      · rintro _ ⟨x,rfl⟩
        obtain ⟨i,hx⟩ := cov x
        exact Set.mem_iUnion.mpr ⟨i,⟨x,hx⟩,rfl⟩
      · exact Set.iUnion_subset fun _ _ ⟨x,hx⟩ => ⟨x.val,hx⟩
    rw [e]
    refine isClosed_iUnion_of_finite fun i => ?_
    have := h i
    have : IsProper (((U i).ι ≫ p) ≫ q) := by rw [Category.assoc]; exact isProper _
    have := IsProper.of_comp ((U i).ι ≫ p) q
    exact ((U i).ι ≫ p).isClosedMap.isClosed_range
  have := IsClosedImmersion.of_isPreimmersion p this
  have := of_isClosedImmersion p
  infer_instance

variable {Z : ι → Scheme.{0}} (p : ∀ i, Z i ⟶ X)
  [∀ i, IsOpenImmersion (p i)] [∀ i, IsClosedImmersion (p i)]

theorem IsProjective.iff_clopen_cover
    (cov : ∀ x : X, ∃ i, x ∈ Set.range (p i)) :
    IsProjective f ↔ ∀ i, IsProjective (p i ≫ f) := by
  constructor
  · intro h i
    have := of_isClosedImmersion (p i)
    infer_instance
  · intro h
    refine of_clopen f (fun i => (p i).opensRange)
      (fun i => (p i).isClosedMap.isClosed_range) cov (fun i => ?_)
    have := h i
    rw [← Scheme.Hom.isoOpensRange_inv_comp, Category.assoc]
    infer_instance

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Resolution_Place
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.Hom.t2Space_an _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.Scheme.pt.complexPlots _root_.AlgebraicGeometry.Scheme.pt.complexTopology _root_.AlgebraicGeometry.Scheme.pt.t2Space _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Resolution.Step.instIsLocalHomAPlaceCoeContinuousMapCarrierCarrierCommRingCatXHomTopCatBaseFRingHomφMove _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Places and coordinates

Local model for resolution in characteristic zero: a smooth germ.
Every ring used in a test of equivalence will be geometric, i.e.,
the local ring at such a place. We give an elementary account of
order and marked ideals starting from any coordinate system;
here and in the next few files we concentrate on the local ring.

The `Place.A` synonym permits recovering the place automatically
in constructs like `Clean`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

open AlgebraicGeometry CategoryTheory

namespace Place

variable (P : Place k)

variable {ι : Type}


lemma isUnit_cast {n : ℕ} (hn : n ≠ 0) : IsUnit (n : P.A) := by
  simpa using (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn : (n : k) ≠ 0)).map P.scalar

omit [CharZero k] in
lemma base_bijective (x : Sp k) :
    Function.Bijective ((Sp k).ptOs x).toRingHom := by
  let e := ((Sp k).ptOs x).toRingHom
  refine ⟨e.injective, ?_⟩
  let p := Sp.pt (RingHom.id k)
  have h : p.support = x := Subsingleton.elim ..
  have h' : p.map e = (Sp k).ptOs x := by
    apply Sp.ptEquiv.injective
    change (p.map _).toRingHom = e
    rw [Sp.toRingHom_map, show p.toRingHom = _ from Sp.toRingHom_pt _, RingHom.comp_id]
  have : e.comp (p.evalOs' x h) = RingHom.id _ := by
    apply Scheme.ptOs_map_injective x
    rw [← Scheme.pt.map_map, Scheme.pt.ptOs_map_evalOs', h', Scheme.pt.map_id]
  exact fun b => ⟨_, RingHom.congr_fun this b⟩

omit [CharZero k] in
lemma base_etale (x : Sp k) :
    ((Sp k).ptOs x).toRingHom.FormallyEtale :=
  RingHom.FormallyEtale.of_bijective (base_bijective x)

lemma eft : P.scalar.EssFiniteType := by
  rw [scalar_eq]
  exact (RingHom.FiniteType.of_surjective _ (base_bijective _).2).essFiniteType.comp
    P.smooth.fpAt.essFiniteType

instance instIsNoetherianRingA : IsNoetherianRing P.A := by
  let := P.scalar.toAlgebra
  have : Algebra.EssFiniteType k P.A := P.eft
  exact Algebra.EssFiniteType.isNoetherianRing k _

lemma formallySmooth : P.scalar.FormallySmooth := by
  rw [scalar_eq]
  exact (base_etale _).formallySmooth.comp P.smooth.formal

variable {P} {z : ι → P.A} {κ : Type}

lemma coord_iff :
    P.Coord z ↔ P.scalar.FormalCoord z := by
  rw [scalar_eq]
  unfold Coord
  exact ⟨fun h => h.formal.precomp (base_etale _).formallySmooth,
    fun h => ⟨P.smooth.fpAt, h.of_precomp (base_etale _).formallyUnramified⟩⟩

lemma chart_iff :
    P.Chart z ↔ P.scalar.FormalChart z := by
  rw [scalar_eq]
  unfold Chart
  exact ⟨fun h => h.formal.precomp (base_etale _),
    fun h => ⟨P.smooth.fpAt, h.of_precomp (base_etale _).formallyUnramified⟩⟩

lemma Chart.coord (h : P.Chart z) : P.Coord z :=
  Scheme.Hom.Chart.coord h

lemma Coord.restrict (h : P.Coord z) {f : κ → ι} (hf : Function.Injective f) :
    P.Coord (z ∘ f) :=
  Scheme.Hom.Coord.restrict h hf

lemma Coord.left {w : κ → P.A} (h : P.Coord (Sum.elim z w)) : P.Coord z :=
  h.restrict Sum.inl_injective

lemma Coord.diff (h : P.Coord z) (d : ι → P.A) :
    ∃ δ : P.Diff, ∀ i, δ (z i) = d i := by
  obtain ⟨δ, e⟩ := (coord_iff.mp h).surjective_evalPi (RingHom.id _) d
  exact ⟨δ, congrFun e⟩

lemma Chart.unique {R : Type} [CommRing R] {f : P.A →+* R}
    (h : P.Chart z) {D D' : P.scalar.Tangent f} (eq : ∀ i, D (z i) = D' (z i)) :
    D = D' :=
  ((chart_iff.mp h).bijective_evalPi f).1 (funext eq)

lemma Diff.mul (δ : P.Diff) (a b : P.A) :
    δ (a * b) = a * δ b + b * δ a := δ.leibniz a b

lemma Diff.pow_step (δ : P.Diff) (a : P.A) (n : ℕ) :
    δ (a ^ (n+1)) = ((n+1 : ℕ) : P.A) * a ^ n * δ a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, δ.mul, ih, pow_succ]; push_cast <;> ring

end Place

section Ideal

variable {R S : Type} [CommRing R] [CommRing S] {ι κ : Type}
  {z : ι → R} {I : Ideal R} {a : R}

lemma mem_gen (z : ι → R) (i : ι) : z i ∈ gen z :=
  Ideal.subset_span (Set.mem_range_self i)

lemma gen_comp {f : κ → ι} (hf : Function.Surjective f) (z : ι → R) :
    gen (z ∘ f) = gen z := by rw [gen, hf.range_comp]; rfl

lemma gen_const [Nonempty ι] (a : R) : gen (fun _ : ι => a) = van a := by
  rw [gen, Set.range_const]; rfl

lemma van_le : van a ≤ I ↔ a ∈ I := Ideal.span_singleton_le_iff_mem _

lemma mem_van (a : R) : a ∈ van a := van_le.mp le_rfl

lemma mem_van_iff {b : R} : b ∈ van a ↔ a ∣ b := Ideal.mem_span_singleton

lemma van_mul (a b : R) : van (a*b) = van a * van b :=
  (Ideal.span_singleton_mul_span_singleton ..).symm

lemma van_eq_top : van a = ⊤ ↔ IsUnit a := Ideal.span_singleton_eq_top

lemma van_one : van (1 : R) = ⊤ := van_eq_top.mpr isUnit_one

lemma map_van (f : R →+* S) (a : R) : (van a).map f = van (f a) := by
  rw [van, Ideal.map_span, Set.image_singleton]; rfl

lemma proper_of_le {J : Ideal R}
    (h : I ≤ J) (hj : J ≠ ⊤) : I ≠ ⊤ := ne_top_of_le_ne_top hj h

end Ideal

variable {P : Place k} {H C : Ideal P.A} {c : ℕ} {ι : Type}

lemma Place.proper (P : Place k) : P.m ≠ ⊤ := (IsLocalRing.maximalIdeal.isMaximal _).ne_top

lemma le_m (h : H ≠ ⊤) : H ≤ P.m := IsLocalRing.le_maximalIdeal h

lemma le_m_iff : H ≤ P.m ↔ H ≠ ⊤ := ⟨fun h => proper_of_le h P.proper, le_m⟩

lemma Place.Coord.clean [Finite ι] {z : ι → P.A} (hz : P.Coord z) :
    Clean (gen z) (Nat.card ι) := by
  let e := (Finite.equivFin ι).symm
  exact fun _ => ⟨z ∘ e, hz.restrict e.injective, gen_comp e.surjective _⟩

lemma neat_top : Neat (P := P) ⊤ := ⟨0, clean_top⟩

lemma neat_bot : Neat (P := P) ⊥ := clean_bot.neat

lemma Clean.exists_generator (h : Clean H 1) : ∃ t, van t = H := by
  by_cases he : H = ⊤
  · exact ⟨1, van_one.trans he.symm⟩
  obtain ⟨z, _, rfl⟩ := h he
  refine ⟨z 0, le_antisymm (van_le.mpr (mem_gen _ _)) (gen_le.mpr fun i => ?_)⟩
  rw [Subsingleton.elim i 0]; exact mem_van _

lemma gen_induction {R : Type} [CommRing R] {z : ι → R} {p : R → Prop}
    (gen : ∀ i, p (z i))
    (zero : p 0)
    (add : ∀ x y, p x → p y → p (x+y))
    (mul : ∀ a x, x ∈ Resolution.gen z → p x → p (a*x))
    {x} (hx : x ∈ Resolution.gen z) : p x :=
  Submodule.span_induction (p := fun x _ => p x) (by rintro _ ⟨i, rfl⟩; exact gen i)
    zero (fun x y _ _ => add x y) mul hx

lemma diff_gen {z : ι → P.A} {δ : P.Diff}
    (h : gen z ≤ H) (d : ∀ i, δ (z i) ∈ H)
    {x} (hx : x ∈ gen z) : δ x ∈ H := by
  refine gen_induction (p := fun x => δ x ∈ H) d (by simp) ?_ ?_ hx
  · intro x y hx hy
    rw [map_add]; exact H.add_mem hx hy
  · intro a x hx ih
    rw [δ.mul]
    exact H.add_mem (H.mul_mem_left _ ih) (H.mul_mem_right _ (h hx))

lemma logs_gen {z : ι → P.A} {δ : P.Diff}
    (d : ∀ i, δ (z i) ∈ gen z) : Logs δ (gen z) :=
  fun _ hx => diff_gen le_rfl d hx

lemma card_ne_add_one [Finite ι] (i : ι) :
    Nat.card {j // j ≠ i} + 1 = Nat.card ι := by
  classical
  cases nonempty_fintype ι
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← Fintype.card_option]
  exact Fintype.card_congr (Equiv.optionSubtypeNe i)

/-! ## Exchange -/

variable [Finite ι]

private lemma exchange_one {a : P.A} (w : ι → P.A)
    (h : H ⊔ gen w ≤ P.m) (ha : a ∈ H ⊔ gen w)
    {δ : P.Diff} (dH : Logs δ H) (da : δ a ∉ P.m) :
    ∃ i : ι, gen w ≤ H ⊔ van a ⊔ gen (fun j : {j // j ≠ i} => w j) := by
  classical
  cases nonempty_fintype ι
  obtain ⟨x, hx, y, hy, e⟩ := Submodule.mem_sup.mp ha
  obtain ⟨b, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun P.A).mp hy
  simp only [smul_eq_mul] at e
  have : ∃ i, IsUnit (b i) := by
    by_contra! hb
    apply da
    rw [← e, map_add, map_sum]
    refine P.m.add_mem (h (Submodule.mem_sup_left (dH hx))) (P.m.sum_mem fun i _ => ?_)
    rw [δ.mul]
    exact P.m.add_mem (P.m.mul_mem_right _ (hb i))
      (P.m.mul_mem_right _ (h (Submodule.mem_sup_right (mem_gen w i))))
  obtain ⟨i, hi⟩ := this
  let v : {j // j ≠ i} → P.A := fun j => w j
  let J := H ⊔ van a ⊔ gen v
  refine ⟨i, gen_le.mpr fun j => ?_⟩
  have hh : ∀ j : {j // j ≠ i}, w j ∈ J :=
    fun j => Submodule.mem_sup_right (mem_gen v j)
  by_cases hji : j ≠ i
  · exact hh ⟨j, hji⟩
  rw [not_ne_iff.mp hji]
  rw [Fintype.sum_eq_add_sum_subtype_ne _ i] at e
  have ha' : a ∈ J := Submodule.mem_sup_left (Submodule.mem_sup_right (mem_van _))
  have hx' : x ∈ J := Submodule.mem_sup_left (Submodule.mem_sup_left hx)
  have hs : ∑ j : {j // j ≠ i}, b j * w j ∈ J :=
    J.sum_mem fun j _ => J.mul_mem_left _ (hh j)
  rwa [← e, J.add_mem_iff_right hx', J.add_mem_iff_left hs,
    J.unit_mul_mem_iff_mem hi] at ha'

private lemma exchange_fin (w : ι → P.A) (h : gen w ≤ P.m)
    {n : ℕ} {z : Fin n → P.A} (hz : P.Coord z) (le : gen z ≤ gen w) :
    ∃ (κ : Type) (_ : Finite κ) (v : κ → P.A),
      n + Nat.card κ = Nat.card ι ∧ gen z ⊔ gen v = gen w := by
  induction n with
  | zero => exact ⟨ι, inferInstance, w, zero_add _, sup_eq_right.mpr le⟩
  | succ n ih =>
    let z' := z ∘ Fin.succ
    have hzz : gen z' ≤ gen z := gen_le.mpr fun i => mem_gen z _
    obtain ⟨κ, _, v, card, eq⟩ := ih (hz.restrict (Fin.succ_injective n)) (hzz.trans le)
    change gen z' ⊔ gen v = _ at eq
    obtain ⟨δ, hδ⟩ := hz.diff (fun i => if i = 0 then 1 else 0)
    have hd : Logs δ (gen z') := logs_gen fun i => by simp [z', hδ]
    have hu : δ (z 0) ∉ P.m := by
      rw [hδ, ite_eq_left rfl]
      exact fun hh => hh isUnit_one
    rw [← eq] at h le ⊢
    obtain ⟨i, hi⟩ := exchange_one v h (le (mem_gen _ _)) hd hu
    refine ⟨{j // j ≠ i}, inferInstance, fun j => v j, ?_, ?_⟩
    · rw [← card, ← card_ne_add_one i]; omega
    refine le_antisymm (sup_le le (le_trans (gen_le.mpr fun j => mem_gen v j.val) (le_sup_right (b := gen v))))
      (sup_le (hzz.trans le_sup_left) (hi.trans (sup_le_sup ?_ le_rfl)))
    exact sup_le hzz (van_le.mpr (mem_gen z _))

lemma Clean.extend_gen (h : Clean C c) (ne : C ≠ ⊤)
    {z : ι → P.A} (hz : P.Coord z) (le : gen z ≤ C) :
    ∃ (κ : Type) (_ : Finite κ) (v : κ → P.A),
      Nat.card ι + Nat.card κ = c ∧ gen z ⊔ gen v = C := by
  obtain ⟨w, _, rfl⟩ := h ne
  let e := (Finite.equivFin ι).symm
  simpa only [Nat.card_fin, gen_comp e.surjective] using
    exchange_fin w (le_m ne) (hz.restrict e.injective) (by rw [gen_comp e.surjective]; exact le)

lemma Clean.codim_le {d : ℕ} (h : Clean H d) (hc : Clean C c)
    (le : H ≤ C) (ne : C ≠ ⊤) : d ≤ c := by
  obtain ⟨z, hz, rfl⟩ := h (proper_of_le le ne)
  obtain ⟨κ, _, v, card, _⟩ := hc.extend_gen ne hz le
  rw [← card, Nat.card_fin]; exact Nat.le_add_right _ _

lemma Clean.eq_of_le (h : Clean H c) (hc : Clean C c)
    (le : H ≤ C) (ne : C ≠ ⊤) : H = C := by
  obtain ⟨z, hz, rfl⟩ := h (proper_of_le le ne)
  obtain ⟨κ, _, v, card, eq⟩ := hc.extend_gen ne hz le
  have : IsEmpty κ := by
    by_contra! dn
    have : 0 < Nat.card κ := Nat.card_pos
    rw [Nat.card_fin] at card
    omega
  rwa [gen_empty v, sup_bot_eq] at eq

lemma Clean.codim_unique {d : ℕ} (h : Clean H c) (h' : Clean H d)
    (ne : H ≠ ⊤) : c = d :=
  (h.codim_le h' le_rfl ne).antisymm (h'.codim_le h le_rfl ne)

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Resolution_Clean
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Resolution.Step.instIsLocalHomAPlaceCoeContinuousMapCarrierCarrierCommRingCatXHomTopCatBaseFRingHomφMove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instNonemptyAmbient
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Clean coordinate flags

Apply the tangent criterion and coordinate exchange to build
coordinates compatible with any clean flag.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

variable {P : Place k} {H C : Ideal P.A} {c d : ℕ}
  {ι κ : Type} {z : ι → P.A}

namespace Place

open AlgebraicGeometry.Scheme

lemma Coord.card_le (h : P.Coord z) : Nat.card ι ≤ P.dim := Hom.Coord.card_le h

lemma Coord.exists_chart (h : P.Coord z) :
    ∃ t : Fin (P.dim - Nat.card ι) → P.A, P.Chart (Sum.elim z t) :=
  Hom.Coord.exists_chart h

open IsLocalRing in
lemma Coord.append_of_diff (h : P.Coord z) {t : P.A}
    (δ : P.Diff) (hδ : ∀ i, δ (z i) ∈ P.m) (u : IsUnit (δ t)) :
    P.Coord (Sum.elim z (fun _ : Unit => t)) := by
  rw [coord_iff, RingHom.formalCoord_iff_surjective_evalPi
    P.formallySmooth P.eft (residue P.A)]
  let d : P.scalar.Tangent (residue P.A) := RingHom.Tangent.map (residue P.A) δ
  have hz (i) : d (z i) = 0 := (residue_eq_zero_iff _).mpr (hδ i)
  have ht : d t ≠ 0 := (u.map (residue P.A)).ne_zero
  intro f
  obtain ⟨e, he⟩ := (coord_iff.mp h).surjective_evalPi (residue P.A) (f ∘ Sum.inl)
  refine ⟨e + ((f (.inr ()) - e t) / d t) • d, funext ?_⟩
  rintro (i|⟨⟩)
  · simp only [RingHom.Tangent.evalPi_apply, RingHom.Tangent.add_apply,
      RingHom.Tangent.smul_apply, Sum.elim_inl, hz, mul_zero, add_zero]
    exact congrFun he i
  · simp [div_mul_cancel₀ _ ht]

end Place

lemma Clean.le_dim (h : Clean H c) (ne : H ≠ ⊤) : c ≤ P.dim := by
  obtain ⟨z, hz, _⟩ := h ne
  simpa only [Nat.card_fin] using hz.card_le

lemma Clean.section_of_diff (h : Clean H c) {t : P.A}
    (δ : P.Diff) (hδ : Logs δ H) (u : IsUnit (δ t)) :
    Clean (H ⊔ van t) (c+1) := by
  by_cases he : H = ⊤
  · rw [he, top_sup_eq]; exact clean_top
  obtain ⟨z, hz, rfl⟩ := h he
  simpa only [gen_elim, gen_const, Nat.card_sum, Nat.card_fin, Nat.card_unique] using
    (hz.append_of_diff δ (fun i => le_m he (hδ (mem_gen _ _))) u).clean

lemma Clean.extend [Finite ι] (h : Clean C c) (ne : C ≠ ⊤)
    (hz : P.Coord z) (le : gen z ≤ C) :
    ∃ (κ : Type) (_ : Finite κ) (w : κ → P.A),
      Nat.card ι + Nat.card κ = c ∧ gen z ⊔ gen w = C ∧ P.Coord (Sum.elim z w) := by
  obtain ⟨κ, _, w, card, eq⟩ := h.extend_gen ne hz le
  exact ⟨κ, inferInstance, w, card, eq, h.coord ne ((gen_elim ..).trans eq) (by
    rw [Nat.card_sum, card])⟩

lemma Clean.diff_section (h : Clean H c) {t : P.A}
    (ht : Clean (H ⊔ van t) (c+1)) (ne : H ⊔ van t ≠ ⊤) :
    ∃ δ : P.Diff, Logs δ H ∧ δ t = 1 := by
  obtain ⟨z, _, rfl⟩ := h (proper_of_le le_sup_left ne)
  have hco : P.Coord (Sum.elim z (fun _ : Unit => t)) :=
    ht.coord ne (by rw [gen_elim, gen_const]) (by rw [Nat.card_sum, Nat.card_fin, Nat.card_unique])
  obtain ⟨δ, hd⟩ := hco.diff (Sum.elim 0 1)
  refine ⟨δ, logs_gen fun i => ?_, hd (.inr ())⟩
  rw [show δ (z i) = 0 from hd (.inl i)]
  exact Ideal.zero_mem _

open IsLocalRing in
lemma Place.neat_m (P : Place k) : Neat P.m := by
  have h : ((residue P.A).comp P.scalar).FormallySmooth := by
    let := ((residue P.A).comp P.scalar).toAlgebra
    have : Algebra.EssFiniteType k (ResidueField P.A) :=
      P.eft.comp (RingHom.FiniteType.of_surjective _ residue_surjective).essFiniteType
    exact Algebra.FormallySmooth.of_perfectField
  obtain ⟨z, hz, e⟩ := h.exists_formalCoord_ker P.formallySmooth P.eft
    residue_surjective (IsNoetherian.noetherian _)
  have eq : P.m = gen z := ker_residue.symm.trans e
  rw [eq]
  exact (Place.coord_iff.mpr hz).clean.neat

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Smooth_NilLift
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.Hom.t2Space_an _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.Scheme.pt.complexPlots _root_.AlgebraicGeometry.Scheme.pt.complexTopology _root_.AlgebraicGeometry.Scheme.pt.t2Space _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Extension to nil thickenings

Smooth coordinates lift along nil thickenings, not necessarily
nilpotent. Étale coordinates give uniqueness; in fact two lifts
agree as soon as their reductions agree modulo an ideal contained
in the Jacobson radical.

Finally, a global lifting result for étale morphisms through any
universal homeomorphism. The proof is topological: a section after
base change is open. Thus its image comes from an open downstairs;
this open is itself isomorphic to the base by Mathlib's results on
universal injectivity, unramified morphisms and flat monomorphisms.
-/

section
noncomputable section

namespace RingHom

variable {R A B C : Type*} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
  {f : R →+* A} {p : B →+* C} {ι : Type*} {z : ι → A}

section uniqueness

variable {a b : A →+* B}

lemma UnramCoord.ext_local [IsLocalRing B] [Nontrivial C]
    (hu : f.UnramCoord z) (ft : f.EssFiniteType)
    (he : p.comp a = p.comp b) (hab : a.comp f = b.comp f)
    (hz : ∀ i, a (z i) = b (z i)) : a = b :=
  hu.ext_jacobson ft (by
    rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top]
    exact IsLocalRing.le_maximalIdeal (ker_ne_top _)) he hab hz

end uniqueness

open MvPolynomial

end RingHom

namespace AlgebraicGeometry

open CategoryTheory

universe u

variable {X S : Scheme.{u}} {x : X} {ι : Type*}

namespace Scheme.Hom

variable {f : X ⟶ S}

open Scheme.pt

variable {B C : Type u} [CommRing B] [CommRing C] [IsLocalRing B] [IsLocalRing C]
  {p : B →+* C}

omit [IsLocalRing B] in
private lemma ptOs_map (r : X.Os x →+* B) :
    f.pt ((X.ptOs x).map r) = (S.ptOs (f x)).map (r.comp (f.mapOs x)) := by
  rw [pt_map, pt_ptOs, map_map]

lemma pt_ext_of_unramCoord_local (z : ι → X.Raw)
    (hf : (f.mapOs x).UnramCoord (fun i ↦ z i x))
    (ft : (f.mapOs x).EssFiniteType) [IsLocalHom p]
    {a b : X.pt B} (hx : a.support = x) (hp : a.map p = b.map p)
    (he : f.pt a = f.pt b) (hz : ∀ i, a.eval (z i) = b.eval (z i)) :
    a = b := by
  have hy : b.support = x := by rw [← support_map b p, ← hp, support_map, hx]
  apply eq_of_evalOs' _ _ x hx hy
  apply hf.ext_local (p := p) ft
  · apply ptOs_map_injective
    rw [← map_map, ptOs_map_evalOs', ← map_map, ptOs_map_evalOs', hp]
  · apply ptOs_map_injective
    rw [← ptOs_map, ptOs_map_evalOs', ← ptOs_map, ptOs_map_evalOs', he]
  · intro i
    simpa only [eval_def' a _ hx, eval_def' b _ hy] using hz i

lemma Chart.ext_local (z : ι → X.Raw) (hf : f.Chart x (fun i ↦ z i x))
    [IsLocalHom p]
    {a b : X.pt B} (hx : a.support = x) (hp : a.map p = b.map p)
    (he : f.pt a = f.pt b) (hz : ∀ i, a.eval (z i) = b.eval (z i)) :
    a = b :=
  pt_ext_of_unramCoord_local z hf.formal.unramCoord hf.fpAt.essFiniteType hx hp he hz

end Scheme.Hom

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Smooth_Difference
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.Hom.t2Space_an _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.Scheme.pt.complexPlots _root_.AlgebraicGeometry.Scheme.pt.complexTopology _root_.AlgebraicGeometry.Scheme.pt.t2Space _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc
attribute [-simp] _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.PSpace.generates_pull_X_hom _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.ProjectiveLine.mkPt_inj _root_.AlgebraicGeometry.ProjectiveLine.mkPt_map _root_.AlgebraicGeometry.ProjectiveLine.π_pt_mkPt _root_.AlgebraicGeometry.SFT.Hom.pt_map _root_.AlgebraicGeometry.SFT.Hom.pt_over _root_.AlgebraicGeometry.SFT.anConj_symm_val _root_.AlgebraicGeometry.SFT.anConj_val _root_.AlgebraicGeometry.SFT.hom_inv_pt _root_.AlgebraicGeometry.SFT.inv_hom_pt _root_.AlgebraicGeometry.SFT.pt.cast_val _root_.AlgebraicGeometry.SFT.pt.map_val _root_.AlgebraicGeometry.SFT.pt_comp _root_.AlgebraicGeometry.SFT.pt_id _root_.AlgebraicGeometry.SFT.sectionEquiv_hom _root_.AlgebraicGeometry.Scheme.Hom.anConj_symm_val _root_.AlgebraicGeometry.Scheme.Hom.anConj_val _root_.AlgebraicGeometry.Scheme.Hom.anOf_val _root_.AlgebraicGeometry.Scheme.Hom.anOpenChart_source _root_.AlgebraicGeometry.Scheme.Hom.anOpenChart_target _root_.AlgebraicGeometry.Scheme.Hom.anSq_val _root_.AlgebraicGeometry.Scheme.Hom.an_val _root_.AlgebraicGeometry.Scheme.Hom.coe_anOpenChart _root_.AlgebraicGeometry.Scheme.Hom.coe_ptOpenChart _root_.AlgebraicGeometry.Scheme.Hom.isUnit_rawMap _root_.AlgebraicGeometry.Scheme.Hom.ptOpenChart_source _root_.AlgebraicGeometry.Scheme.Hom.ptOpenChart_target _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.IdealSheafData.map_germOs_ideal _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_bot _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_comap _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_iSup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_inf _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_ofStalk _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_radical _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_sup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_top _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.pt.conj_conj _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptRes _root_.AlgebraicGeometry.Scheme.pt.evalUnit_map _root_.AlgebraicGeometry.Scheme.pt.eval_conj _root_.AlgebraicGeometry.Scheme.pt.eval_ptRes _root_.AlgebraicGeometry.Scheme.pt.evalΓ_map _root_.AlgebraicGeometry.Scheme.pt.ptRes_map_evalRes _root_.AlgebraicGeometry.Scheme.pt.ptRes_map_evalRes' _root_.AlgebraicGeometry.Scheme.pt.pt_conj _root_.AlgebraicGeometry.Scheme.pt.support_conj _root_.AlgebraicGeometry.Scheme.pt.support_ptRes _root_.AlgebraicGeometry.Scheme.pt.val_evalUnit _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.AlgebraicGeometry.Scheme.unitOpen_coe_unit _root_.AlgebraicGeometry.Scheme.unitOpen_mul _root_.AlgebraicGeometry.Scheme.unitOpen_one _root_.AlgebraicGeometry.Scheme.unitOpen_zero _root_.AlgebraicGeometry.Sp.pt_conj _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.pull_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.scale_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principalLine_mul _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.chart_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_hom_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_inv_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.lift_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_hom_raw _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_inv_coord
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite differences and partial derivatives in étale coordinates; critical points

Given a regular function `g` on `X`, on `X ×_S X`, locally along the diagonal,

  `g(x₁) - g(x₂) = ∑ i, (zᵢ(x₁) - zᵢ(x₂)) uᵢ(x₁,x₂)`

for any given étale coordinates `z` over `S` (see `Chart.exists_difference`).
Restricting `uᵢ` to the diagonal yields the i-th partial derivative.
This gives an algebraic proof of regularity of the stalkwise-defined raw
partial derivatives (`Chart.regAt_derivRaw`).

We also introduce predicates `Critical` at local-ring-valued points, and
`Morse` meaning nondegenerate critical point at field-valued points (though
we state the definitions and some lemmas generally). These are phrased via
tangent vectors for ease of functoriality under base change and étale maps.
See `Chart.critical_iff`, `Chart.morse_iff` for coordinate descriptions.
-/

section
noncomputable section

open CategoryTheory Limits Filter Topology

universe u

namespace RingHom

variable {R A k : Type*} [CommRing R] [CommRing A] [CommRing k]
  {ι : Type*} {f : R →+* A} {z : ι → A}

lemma FormalChart.partDeriv_coord [inst : DecidableEq ι] (h : f.FormalChart z) (i j : ι) :
    f.partDeriv z i (z j) = if i = j then 1 else 0 := by
  rw [partDeriv, OAI.dite_eq_left h]
  obtain rfl : inst = fun _ _ ↦ Classical.propDecidable _ := Subsingleton.elim ..
  exact congrFun ((h.bijective_evalPi (RingHom.id A)).2
    (fun j ↦ @ite _ (i = j) (Classical.propDecidable _) 1 0)).choose_spec j

lemma partDir_apply (x : A →+* k) (i : ι) (a : A) :
    f.partDir x z i a = x (f.partDeriv z i a) := rfl

lemma FormalChart.partDir_coord [DecidableEq ι] (h : f.FormalChart z) (x : A →+* k) (i j : ι) :
    f.partDir x z i (z j) = if i = j then 1 else 0 := by
  rw [partDir_apply, h.partDeriv_coord]
  split <;> simp

lemma FormalChart.sum_smul_partDir [Fintype ι] (h : f.FormalChart z) {x : A →+* k}
    (v : f.Tangent x) : ∑ i, v (z i) • f.partDir x z i = v := by
  classical
  exact h.unramCoord.ext_tangent fun i ↦ by simp [h.partDir_coord]

lemma FormalChart.tangent_eq_sum [Fintype ι] (h : f.FormalChart z) {x : A →+* k}
    (v : f.Tangent x) (a : A) :
    v a = ∑ i, v (z i) * x (f.partDeriv z i a) := by
  simpa only [Tangent.sum_apply, Tangent.smul_apply, partDir_apply] using
    DFunLike.congr_fun (h.sum_smul_partDir v).symm a

lemma FormalChart.partDeriv_map {S B : Type*} [CommRing S] [CommRing B] {g : S →+* B}
    (h : f.FormalChart z) (a : R →+* S) (b : A →+* B) (sq : b.comp f = g.comp a)
    (hg : g.FormalChart (b ∘ z)) (i : ι) (c : A) :
    g.partDeriv (b ∘ z) i (b c) = b (f.partDeriv z i c) := by
  classical
  have : Tangent.push a b sq (RingHom.id_comp b) (g.partDeriv (b ∘ z) i) =
      f.partDir b z i :=
    h.unramCoord.ext_tangent fun j ↦ (hg.partDeriv_coord i j).trans (h.partDir_coord b i j).symm
  exact DFunLike.congr_fun this c

lemma Tangent.apply_mem_pow (v : f.Tangent (RingHom.id A))
    {I : Ideal A} {a : A} {n : ℕ} (h : a ∈ I ^ (n + 1)) :
    v a ∈ I ^ n := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [pow_succ'] at h
    refine Submodule.smul_induction_on h (fun b hb c hc ↦ ?_)
      (fun _ _ h₁ h₂ ↦ by rw [map_add]; exact add_mem h₁ h₂)
    rw [smul_eq_mul, Tangent.leibniz]
    refine add_mem ?_ (Ideal.mul_mem_right _ _ hc)
    rw [pow_succ']
    exact Ideal.mul_mem_mul hb (ih hc)

end RingHom

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} {f : X ⟶ S} {ι : Type*} {x : X}
  {A : Type u} [CommRing A] [IsLocalRing A] {p : X.pt A}

namespace Tangent

variable (v : f.Tangent p)

lemma raw_congr {s t : X.Raw} (h : s p.support = t p.support) :
    v.raw s = v.raw t := congrArg v h

end Tangent

variable (f) (z : ι → X.Raw)

lemma derivRaw_apply (i : ι) (g : X.Raw) (x : X) :
    f.derivRaw z i g x = (f.mapOs x).partDeriv (fun j ↦ z j x) i (g x) := rfl

lemma coordDir_raw (p : X.pt A) (i : ι) (g : X.Raw) :
    (f.coordDir z p i).raw g = p.eval (f.derivRaw z i g) := rfl

variable {f}

namespace Chart

lemma coordDir_raw_coord [DecidableEq ι]
    (c : f.Chart p.support (fun i ↦ z i p.support)) (i j : ι) :
    (f.coordDir z p i).raw (z j) = if i = j then 1 else 0 :=
  c.formal.partDir_coord p.evalOs i j

end Chart

/-! ## Finite differences -/

open Scheme.pt

lemma Chart.eval_sub_mem (c : f.Chart x (fun i ↦ z i x))
    {B : Type u} [CommRing B] [IsLocalRing B] {r : A →+* B} [IsLocalHom r]
    {p q : X.pt A} (hx : p.support = x)
    (hr : p.map r = q.map r) (e : f.pt p = f.pt q) (g : X.Raw) :
    p.eval g - q.eval g ∈ Ideal.span (Set.range fun i ↦ p.eval (z i) - q.eval (z i)) := by
  let I := Ideal.span (Set.range fun i ↦ p.eval (z i) - q.eval (z i))
  have le : I ≤ RingHom.ker r := Ideal.span_le.mpr (Set.range_subset_iff.mpr fun i ↦ by
    apply RingHom.mem_ker.mpr
    rw [map_sub, ← eval_map, ← eval_map, hr, sub_self])
  let r' := Ideal.Quotient.lift I r (fun _ ha ↦ le ha)
  have := r'.domain_nontrivial
  let π := Ideal.Quotient.mk I
  have surj : Function.Surjective π := Ideal.Quotient.mk_surjective
  have := IsLocalHom.of_surjective π surj
  have := IsLocalRing.of_surjective π surj
  have : IsLocalHom r' := ⟨by
    rintro a ha
    obtain ⟨b, rfl⟩ := surj a
    exact (IsUnit.of_map r b ha).map π⟩
  have : p.map π = q.map π := c.ext_local (p := r') z
    ((support_map ..).trans hx) (by rw [Scheme.pt.map_map, Scheme.pt.map_map]; exact hr)
    (by rw [pt_map, pt_map, e]) fun i ↦ by
      rw [eval_map, eval_map]
      exact Ideal.Quotient.eq.mpr (Ideal.subset_span (Set.mem_range_self i))
  apply Ideal.Quotient.eq.mp
  rw [← eval_map, ← eval_map, this]

variable {W : Scheme.{u}} {a b : W ⟶ X} {d : X ⟶ W}

lemma Chart.diff_mem (c : f.Chart x (fun i ↦ z i x))
    (e : a ≫ f = b ≫ f) (da : d ≫ a = 𝟙 X) (db : d ≫ b = 𝟙 X) (g : X.Raw) :
    a.rawMap g (d x) - b.rawMap g (d x) ∈
      Ideal.span (Set.range fun i ↦ a.rawMap (z i) (d x) - b.rawMap (z i) (d x)) := by
  simpa only [eval_pt, eval_ptOs] using
    c.eval_sub_mem z (p := a.pt (W.ptOs (d x))) (q := b.pt (W.ptOs (d x))) (r := d.mapOs x)
      (by rw [support_pt, support_ptOs, ← comp_apply, da]; rfl)
      (by rw [← pt_map, ← pt_map, ← pt_ptOs, ← pt_comp, ← pt_comp, da, db])
      (by rw [← pt_comp, ← pt_comp, e]) g

section fintype

variable [Fintype ι]

lemma Chart.exists_difference (c : f.Chart x (fun i ↦ z i x))
    (e : a ≫ f = b ≫ f) (da : d ≫ a = 𝟙 X) (db : d ≫ b = 𝟙 X) (g : X.Raw) :
    ∃ u : ι → W.Raw, (∀ i, W.RegAt (d x) (u i)) ∧ DifferenceAt a b (d x) z g u := by
  obtain ⟨v, hv⟩ := (Submodule.mem_span_range_iff_exists_fun (W.Os (d x))).mp
    (c.diff_mem z e da db g)
  choose u hu eu using fun i ↦ W.exists_regAt (v i)
  refine ⟨u, hu, hv.symm.trans (Finset.sum_congr rfl fun i _ ↦ ?_)⟩
  rw [smul_eq_mul, mul_comm, eu]

variable {z} {g : X.Raw} {u : ι → W.Raw}

lemma differenceAt_iff {y : W} : DifferenceAt a b y z g u ↔
    (a.rawMap g - b.rawMap g) y =
      (∑ i, (a.rawMap (z i) - b.rawMap (z i)) * u i) y := by
  simp [DifferenceAt]

lemma DifferenceAt.eventually {y : W} (h : DifferenceAt a b y z g u)
    (ha : a y = x) (hb : b y = x)
    (hz : ∀ i, X.RegAt x (z i)) (hg : X.RegAt x g) (hu : ∀ i, W.RegAt y (u i)) :
    ∀ᶠ y' in 𝓝 y, DifferenceAt a b y' z g u := by
  have reg {t} (ht : X.RegAt x t) : W.RegAt y (a.rawMap t - b.rawMap t) :=
    .sub (.map a y (ha.symm ▸ ht)) (.map b y (hb.symm ▸ ht))

  simp only [differenceAt_iff]
  refine (reg hg).eventuallyEq ?_ (differenceAt_iff.mp h)
  exact (W.regAtSubring y).sum_mem fun i _ ↦ (reg (hz i)).mul (hu i)

lemma DifferenceAt.raw_eq_sum (sq : IsPullback a b f f)
    {q : W.pt A} (ha : a.pt q = p) (hb : b.pt q = p)
    (h : DifferenceAt a b q.support z g u)
    (v : f.Tangent p) :
    v.raw g = ∑ i, v.raw (z i) * q.eval (u i) := by
  obtain ⟨w, hw⟩ := (bijective_prod_relD sq rfl sq.w.symm ha hb).2 (v, 0)
  obtain ⟨hwa, hwb⟩ := Prod.mk.inj hw
  have raw (t) : w.raw (a.rawMap t - b.rawMap t) = v.raw t := by
    rw [Tangent.raw_sub, ← relD_raw a (g := f) rfl ha,
      ← relD_raw b sq.w.symm hb, hwa, hwb, Tangent.zero_raw, sub_zero]
  rw [← raw, w.raw_congr (differenceAt_iff.mp h), Tangent.raw_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Tangent.raw_mul, map_sub, ← eval_pt, ← eval_pt, ha, hb, sub_self, zero_mul, zero_add,
      raw, mul_comm]

lemma DifferenceAt.eval_eq (sq : IsPullback a b f f)
    {q : W.pt A} (ha : a.pt q = p) (hb : b.pt q = p)
    (h : DifferenceAt a b q.support z g u)
    (c : f.Chart p.support (fun i ↦ z i p.support)) (i : ι) :
    q.eval (u i) = p.eval (f.derivRaw z i g) := by
  classical
  rw [← coordDir_raw, h.raw_eq_sum sq ha hb]
  simp [c.coordDir_raw_coord z]

lemma DifferenceAt.diag_eq (sq : IsPullback a b f f)
    (da : d ≫ a = 𝟙 X) (db : d ≫ b = 𝟙 X)
    (h : DifferenceAt a b (d x) z g u)
    (c : f.Chart x (fun i ↦ z i x)) (i : ι) :
    d.rawMap (u i) x = f.derivRaw z i g x := by
  simpa only [eval_pt, eval_ptOs] using
    DifferenceAt.eval_eq (z := z) (g := g) (u := u) sq
      (q := d.pt (X.ptOs x)) (p := X.ptOs x)
      (by rw [← pt_comp, da, pt_id]) (by rw [← pt_comp, db, pt_id])
      (by rwa [support_pt, support_ptOs]) (by rwa [support_ptOs]) i

end fintype

lemma Chart.regAt_derivRaw [Finite ι] (c : f.Chart x (fun i ↦ z i x))
    (hz : ∀ i, X.RegAt x (z i)) {g : X.Raw} (hg : X.RegAt x g) (i : ι) :
    X.RegAt x (f.derivRaw z i g) := by
  let := Fintype.ofFinite ι
  suffices ∀ {W : Scheme.{u}} {a b : W ⟶ X} {d : X ⟶ W}, IsPullback a b f f →
      d ≫ a = 𝟙 X → d ≫ b = 𝟙 X → X.RegAt x (f.derivRaw z i g) from
    this (.of_hasPullback f f) (pullback.diagonal_fst f) (pullback.diagonal_snd f)
  intro W a b d sq da db
  obtain ⟨u, hu, h⟩ := c.exists_difference z sq.w da db g
  refine ((hu i).map d x).congr ?_
  have ha : a (d x) = x := by rw [← comp_apply, da]; rfl
  have hb : b (d x) = x := by rw [← comp_apply, db]; rfl
  filter_upwards [c.eventually z hz, (d.continuous.tendsto x).eventually
    (h.eventually ha hb hz hg hu)] with y cy hy
  exact hy.diag_eq sq da db cy i

end AlgebraicGeometry.Scheme.Hom
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Resolution_Filtration
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Resolution.Step.instIsLocalHomAPlaceCoeContinuousMapCarrierCarrierCommRingCatXHomTopCatBaseFRingHomφMove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Order in a clean flag

On a smooth subspace, consider order along a smaller smooth center.
We work in the ambient ring, representing the subspace by
its ideal `H` and the center by `C`. Here we define the filtration,
prove differential detection by the elementary Euler identity, and
prepare to show that order is additive.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

variable {P : Place k} {H C I J : Ideal P.A} {a b : P.A} {n m : ℕ}


lemma le_fil : H ≤ fil H C n := le_sup_left
lemma pow_le_fil : C ^ n ≤ fil H C n := le_sup_right

lemma fil_zero : fil H C 0 = ⊤ := by simp [fil, Ideal.one_eq_top]
lemma fil_top_left : fil ⊤ C n = ⊤ := top_sup_eq _
lemma fil_top_right : fil H ⊤ n = ⊤ := by rw [fil, ← Ideal.one_eq_top, one_pow, Ideal.one_eq_top, sup_top_eq]

lemma fil_one (le : H ≤ C) : fil H C 1 = C := by rw [fil, pow_one, sup_eq_right.mpr le]
lemma Flag.fil_one (h : Flag H C) : fil H C 1 = C := Resolution.fil_one h.le

lemma fil_anti (h : n ≤ m) : fil H C m ≤ fil H C n :=
  sup_le_sup le_rfl (Ideal.pow_le_pow_right h)

lemma fil_mem_weaken (h : n ≤ m) (ha : a ∈ fil H C m) : a ∈ fil H C n := fil_anti h ha

lemma fil_le (le : H ≤ C) (hn : 0 < n) : fil H C n ≤ C :=
  (fil_anti hn).trans (fil_one le).le

lemma fil_mono (h : H ≤ I) (c : C ≤ J) : fil H C n ≤ fil I J n :=
  sup_le_sup h (Ideal.pow_right_mono c n)

lemma fil_mul : fil H C n * fil H C m ≤ fil H C (n+m) := by
  have hleft : H * (H ⊔ C ^ m) ≤ H := Ideal.mul_le_left
  have hright : C ^ n * H ≤ H := Ideal.mul_le_right
  unfold fil
  rw [Ideal.sup_mul, Ideal.mul_sup (C ^ n), pow_add]
  exact sup_le (hleft.trans le_sup_left) (sup_le (hright.trans le_sup_left) le_sup_right)

lemma mul_le_fil (hi : I ≤ fil H C n) (hj : J ≤ fil H C m) :
    I * J ≤ fil H C (n+m) :=
  (Ideal.mul_mono hi hj).trans fil_mul

lemma mul_mem_fil (ha : a ∈ fil H C n) (hb : b ∈ fil H C m) :
    a * b ∈ fil H C (n+m) :=
  fil_mul (Ideal.mul_mem_mul ha hb)

lemma power_le_fil (hi : I ≤ fil H C n) (r : ℕ) :
    I ^ r ≤ fil H C (r * n) := by
  induction r with
  | zero => rw [zero_mul, fil_zero]; exact le_top
  | succ r ih => rw [pow_succ, Nat.succ_mul]; exact mul_le_fil ih hi

lemma pow_mem_fil (ha : a ∈ fil H C n) (r : ℕ) :
    a ^ r ∈ fil H C (r * n) :=
  power_le_fil le_rfl r (Ideal.pow_mem_pow ha r)

lemma fil_succ : fil H C (n+1) = H ⊔ C * fil H C n := by
  unfold fil
  rw [pow_succ', Ideal.mul_sup, ← sup_assoc, sup_eq_left.mpr (Ideal.mul_le_right : C * H ≤ H)]

lemma map_fil {Q : Place k} (f : P.A →+* Q.A) :
    (fil H C n).map f = fil (H.map f) (C.map f) n := by
  unfold fil; rw [Ideal.map_sup, Ideal.map_pow]

lemma Logs.fil {δ : P.Diff} (h : Logs δ H)
    (ha : a ∈ fil H C (n+1)) : δ a ∈ Resolution.fil H C n := by
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp ha
  rw [map_add]
  exact Ideal.add_mem _ (le_fil (h hx)) (pow_le_fil (δ.apply_mem_pow hy))

lemma Sharp.proper (ha : Sharp H C n a) : C ≠ ⊤ := by
  intro e
  apply ha.notMem
  rw [e, fil_top_right]
  trivial

lemma sharp_zero_iff (le : H ≤ C) : Sharp H C 0 a ↔ a ∉ C := by
  constructor
  · intro h
    exact (fil_one le) ▸ h.notMem
  · intro h
    exact ⟨by rw [fil_zero]; trivial, by rw [fil_one le]; exact h⟩

lemma Neat.flag_m (h : Neat H) (ne : H ≠ ⊤) : Flag H P.m :=
  ⟨h, P.neat_m, le_m ne⟩

lemma Flag.coords (h : Flag H C) (ne : C ≠ ⊤) :
    ∃ (ι κ : Type) (_ : Finite ι) (_ : Finite κ) (z : ι → P.A) (v : κ → P.A),
      gen z = H ∧ H ⊔ gen v = C ∧ P.Coord (Sum.elim z v) := by
  obtain ⟨⟨_, hh⟩, ⟨_, hc⟩, le⟩ := h
  obtain ⟨z, hz, rfl⟩ := hh (proper_of_le le ne)
  obtain ⟨κ, _, v, _, he, he'⟩ := hc.extend ne hz le
  exact ⟨_,_,inferInstance,inferInstance,z,v,rfl,he,he'⟩

lemma fil_gen_induction {ι : Type} {v : ι → P.A} (he : H ⊔ gen v = C) {p : P.A → Prop}
    (base : ∀ x ∈ H, p x) (step : ∀ i x, x ∈ fil H C n → p (v i * x))
    (add : ∀ x y, p x → p y → p (x+y))
    (ha : a ∈ fil H C (n+1)) : p a := by
  rw [fil_succ] at ha
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp ha
  refine add _ _ (base x hx) ?_
  refine Submodule.smul_induction_on hy ?_ add
  intro r hr t ht
  rw [← he] at hr
  obtain ⟨u,hu,w,hw,rfl⟩ := Submodule.mem_sup.mp hr
  rw [smul_eq_mul, add_mul]
  refine add _ _ (base _ (H.mul_mem_right _ hu)) ?_
  revert t
  refine gen_induction (p := fun w => ∀ t ∈ fil H C n, p (w*t)) step ?_ ?_ ?_ hw
  · intro t _
    rw [zero_mul]
    exact base _ (H.zero_mem)
  · intro a b ha hb t ht
    rw [add_mul]
    exact add _ _ (ha t ht) (hb t ht)
  · intro a b _ hb t ht
    rw [mul_comm a, mul_assoc]
    exact hb _ (Ideal.mul_mem_left _ _ ht)

/-! ## Euler's identity -/

lemma euler {ι : Type} {v : ι → P.A} (he : H ⊔ gen v = C)
    (E : P.Diff) (hl : Logs E H) (hE : ∀ x, E x ∈ C) (hv : ∀ i, E (v i) = v i)
    (ha : a ∈ fil H C n) :
    E a - n*a ∈ fil H C (n+1) := by
  have le : H ≤ C := le_sup_left.trans he.le
  induction n generalizing a with
  | zero => simpa only [Nat.cast_zero, zero_mul, sub_zero, fil_one le] using hE a
  | succ n ih =>
    refine fil_gen_induction he (p := fun a => E a - ((n+1 : ℕ) : P.A) * a ∈ fil H C (n+1+1))
      ?_ ?_ ?_ ha
    · intro x hx
      exact le_fil (H.sub_mem (hl hx) (H.mul_mem_left _ hx))
    · intro i x hx
      have : E (v i * x) - ((n+1 : ℕ) : P.A) * (v i * x) = (E x - n*x) * v i := by
        rw [E.mul, hv]
        push_cast <;> ring
      rw [this]
      refine mul_mem_fil (ih hx) ?_
      rw [fil_one le, ← he]
      exact Submodule.mem_sup_right (mem_gen v i)
    · intro x y hx hy
      rw [map_add, mul_add, add_sub_add_comm]
      exact Ideal.add_mem _ hx hy

/-- Differential detection of symbols, using the Euler field. -/
lemma Flag.detect (h : Flag H C) (ha : Sharp H C (n+1) a) :
    ∃ δ : P.Diff, Logs δ H ∧ Sharp H C n (δ a) := by
  classical
  by_contra! bad
  obtain ⟨ι, κ, _, _, z, v, rfl, he, hv⟩ := h.coords ha.proper
  let := Fintype.ofFinite κ
  choose d hd using fun i : κ => hv.diff (Sum.elim 0 (fun j => if i = j then 1 else 0))
  have dl (i) : Logs (d i) (gen z) :=
    logs_gen fun j => by rw [show (d i) (z j) = 0 from hd i (.inl j)]; exact Ideal.zero_mem _
  have vc (i) : v i ∈ C := he ▸ Submodule.mem_sup_right (mem_gen v i)
  let E : P.Diff := ∑ i, v i • d i
  have eq (x) : E x = ∑ i, v i * d i x := by simp [E]
  have ea : E a ∈ fil (gen z) C (n+1+1) := by
    rw [eq]
    refine Ideal.sum_mem _ fun i _ => ?_
    rw [mul_comm]
    refine mul_mem_fil ?_ (by rw [h.fil_one]; exact vc i)
    by_contra hn
    exact bad _ (dl i) ⟨(dl i).fil ha.mem, hn⟩
  apply ha.notMem
  apply (Ideal.unit_mul_mem_iff_mem _ (P.isUnit_cast (Nat.succ_ne_zero n))).mp
  suffices E a - ((n+1 : ℕ) : P.A) * a ∈ fil (gen z) C (n+1+1) by
    simpa using Ideal.sub_mem _ ea this
  refine euler he E ?_ ?_ ?_ ha.mem
  · intro x hx; rw [eq]
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (dl i hx)
  · intro x; rw [eq]
    exact C.sum_mem fun i _ => C.mul_mem_right _ (vc i)
  · intro j
    have this (i) : d i (v j) = if i = j then 1 else 0 := hd i (.inr j)
    simp [eq, this]

/-! ## Products

Very roughly, a symbol killed in a product can be squared so as to
kill a derivative of the other factor, whose degree is lower.
Iterating, some power kills a nonzero scalar, so must vanish
(we check multiplication by scalars separately). This reduces to
excluding nilpotents, which we also do by induction.
-/

private lemma scalar_mul (h : Flag H C) (hc : C.IsPrime)
    (ha : a ∉ C) (hb : Sharp H C n b) :
    Sharp H C n (a*b) := by
  induction n generalizing b with
  | zero =>
    rw [sharp_zero_iff h.le] at *
    exact fun hm => (hc.mem_or_mem hm).elim ha hb
  | succ n ih =>
    refine ⟨Ideal.mul_mem_left _ _ hb.mem, fun hm => ?_⟩
    obtain ⟨δ, hl, hd⟩ := h.detect hb
    apply (ih hd).notMem
    have := hl.fil hm
    rwa [δ.mul, Ideal.add_mem_iff_left _ (Ideal.mul_mem_right _ _ hb.mem)] at this

private lemma reduced_mul (h : Flag H C) (hc : C.IsPrime)
    (hr : reduced_sym H C n a) (hb : Sharp H C m b) :
    Sharp H C (n+m) (a*b) := by
  have ha : Sharp H C n a := by simpa only [one_mul, pow_one] using hr 1
  induction m generalizing a b n with
  | zero =>
    rw [add_zero, mul_comm]
    exact scalar_mul h hc ((sharp_zero_iff h.le).mp hb) ha
  | succ m ih =>
    cases n with
    | zero =>
      rw [zero_add]
      exact scalar_mul h hc ((sharp_zero_iff h.le).mp ha) hb
    | succ n =>
      refine ⟨mul_mem_fil ha.mem hb.mem, fun hm => ?_⟩
      obtain ⟨δ, hl, hd⟩ := h.detect hb
      have hr' : reduced_sym H C (2*(n+1)) (a^2) := by
        intro r; rw [← pow_mul, ← mul_assoc, mul_comm r 2]; exact hr _
      apply (ih hr' hd (hr 2)).notMem
      have e : a^2 * δ b = a * δ (a*b) - a*b*δ a := by rw [δ.mul]; ring
      rw [e]
      apply Ideal.sub_mem
      · exact fil_mem_weaken (by omega) (mul_mem_fil ha.mem (hl.fil hm))
      · exact fil_mem_weaken (by omega) (mul_mem_fil hm (hl.fil ha.mem))

private lemma reduced_of_sharp (h : Flag H C) (hc : C.IsPrime)
    (ha : Sharp H C n a) :
    reduced_sym H C n a := by
  induction n generalizing a with
  | zero =>
    intro r
    rw [mul_zero, sharp_zero_iff h.le]
    exact fun hm => ((sharp_zero_iff h.le).mp ha) (hc.mem_of_pow_mem _ hm)
  | succ n ih =>
    obtain ⟨δ, hl, hd⟩ := h.detect ha
    intro r
    induction r with
    | zero =>
      rw [zero_mul, pow_zero, sharp_zero_iff h.le]
      exact fun hm => hc.ne_top (C.eq_top_iff_one.mpr hm)
    | succ r hr =>
      refine ⟨pow_mem_fil ha.mem _, fun hm => ?_⟩
      apply (reduced_mul h hc (ih hd) hr).notMem
      have hmem := hl.fil hm
      rwa [δ.pow_step, mul_assoc, Ideal.unit_mul_mem_iff_mem _ (P.isUnit_cast (Nat.succ_ne_zero r)),
        mul_comm _ (δ a), show (r+1)*(n+1) = n + r*(n+1) + 1 by ring] at hmem

private lemma sharp_product (h : Flag H C) (hc : C.IsPrime)
    (ha : Sharp H C n a) (hb : Sharp H C m b) :
    Sharp H C (n+m) (a*b) :=
  reduced_mul h hc (reduced_of_sharp h hc ha) hb

/-! ## Separation and primality -/

lemma fil_sep (ne : C ≠ ⊤) (ha : ∀ n, a ∈ fil H C n) : a ∈ H := by
  by_cases he : H = ⊤
  · rw [he]; trivial
  have : Nontrivial (P.A ⧸ H) := Ideal.Quotient.nontrivial_iff.mpr he
  have : IsLocalRing (P.A ⧸ H) := .of_surjective' _ Ideal.Quotient.mk_surjective
  have : IsLocalHom (Ideal.Quotient.mk H) := .of_surjective _ Ideal.Quotient.mk_surjective
  have hp : C.map (Ideal.Quotient.mk H) ≠ ⊤ :=
    proper_of_le ((Ideal.map_mono (le_m ne)).trans (IsLocalRing.map_maximalIdeal_le _))
      (IsLocalRing.maximalIdeal.isMaximal _).ne_top
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [← Ideal.mem_bot, ← Ideal.iInf_pow_eq_bot_of_isLocalRing _ hp]
  refine Ideal.mem_iInf.mpr fun n => ?_
  have := Ideal.mem_map_of_mem (Ideal.Quotient.mk H) (ha n)
  rwa [fil, Ideal.map_sup, Ideal.map_quotient_self, Ideal.map_pow, bot_sup_eq] at this

lemma exists_sharp (ne : C ≠ ⊤) (ha : a ∉ H) : ∃ n, Sharp H C n a := by
  by_contra! hn
  apply ha
  apply fil_sep ne
  intro n
  induction n with
  | zero => rw [fil_zero]; trivial
  | succ n ih => by_contra hm; exact hn n ⟨ih, hm⟩

lemma Neat.isPrime (h : Neat H) (ne : H ≠ ⊤) : H.IsPrime := by
  refine ⟨ne, fun {a b} hm => ?_⟩
  by_contra! hn
  obtain ⟨n, ha⟩ := exists_sharp P.proper hn.1
  obtain ⟨m, hb⟩ := exists_sharp P.proper hn.2
  exact (sharp_product (h.flag_m ne) inferInstance ha hb).notMem (le_fil hm)

instance instIsDomainA : IsDomain P.A := by
  have h : (⊥ : Ideal P.A).IsPrime := neat_bot.isPrime bot_ne_top
  have : NoZeroDivisors P.A := ⟨fun {_ _} => h.mem_or_mem⟩
  exact NoZeroDivisors.to_isDomain _

lemma Flag.product (h : Flag H C) (ha : Sharp H C n a) (hb : Sharp H C m b) :
    Sharp H C (n+m) (a*b) :=
  sharp_product h (h.right.isPrime ha.proper) ha hb

lemma Flag.pow (h : Flag H C) (ha : Sharp H C n a) (r : ℕ) :
    Sharp H C (r*n) (a^r) :=
  reduced_of_sharp h (h.right.isPrime ha.proper) ha r

/-! ## Order of an ideal -/

lemma Grade.exists_sharp (g : Grade H C n I) :
    ∃ a ∈ I, Sharp H C n a := by
  by_contra! hn
  apply g.not_le
  intro x hx
  by_contra hx'
  exact hn x hx ⟨g.le hx, hx'⟩

lemma Sharp.grade (ha : Sharp H C n a) (hi : I ≤ fil H C n) (hm : a ∈ I) :
    Grade H C n I :=
  ⟨hi, fun h => ha.notMem (h hm)⟩

lemma Grade.le_fil_iff (g : Grade H C n I) :
    I ≤ fil H C m ↔ m ≤ n :=
  ⟨fun h => not_lt.mp fun hn => g.not_le (h.trans (fil_anti hn)),
    fun h => g.le.trans (fil_anti h)⟩

lemma Grade.unique (g : Grade H C n I) (g' : Grade H C m I) : n = m :=
  (g'.le_fil_iff.mp g.le).antisymm (g.le_fil_iff.mp g'.le)

lemma Grade.not_le_left (g : Grade H C n I) : ¬ I ≤ H :=
  fun h => g.not_le (h.trans le_fil)

lemma Grade.sup_left (g : Grade H C n I) : Grade H C n (H ⊔ I) :=
  ⟨sup_le le_fil g.le, fun h => g.not_le (le_sup_right.trans h)⟩

lemma grade_van : Grade H C n (van a) ↔ Sharp H C n a :=
  ⟨fun g => ⟨van_le.mp g.le, mt van_le.mpr g.not_le⟩, fun h =>
    h.grade (van_le.mpr h.mem) (mem_van _)⟩

lemma grade_zero_iff (le : H ≤ C) : Grade H C 0 I ↔ ¬ I ≤ C := by
  conv_rhs => rw [← fil_one le]
  exact ⟨Grade.not_le, fun h => ⟨by rw [fil_zero]; exact le_top, h⟩⟩

lemma grade_top (le : H ≤ C) (ne : C ≠ ⊤) : Grade H C 0 ⊤ :=
  (grade_zero_iff le).mpr (mt top_unique ne)

lemma exists_grade (ne : C ≠ ⊤) (hn : ¬ I ≤ H) : ∃ n, Grade H C n I := by
  by_contra! bad
  have le (n) : I ≤ fil H C n := by
    induction n with
    | zero => rw [fil_zero]; exact le_top
    | succ n ih => by_contra hi; exact bad n ⟨ih, hi⟩
  exact hn fun a ha => fil_sep ne fun n => le n ha

lemma exists_grade_of_not_le (hi : ¬ I ≤ fil H C n) :
    ∃ m < n, Grade H C m I := by
  have ne : C ≠ ⊤ := fun e => hi (by rw [e, fil_top_right]; exact le_top)
  obtain ⟨m, g⟩ := exists_grade ne (show ¬ I ≤ H from fun h => hi (h.trans le_fil))
  exact ⟨m, not_le.mp (mt g.le_fil_iff.mpr hi), g⟩

lemma Grade.mul (g : Grade H C n I) (h : Flag H C) (g' : Grade H C m J) :
    Grade H C (n+m) (I*J) := by
  obtain ⟨a, ha, hs⟩ := g.exists_sharp
  obtain ⟨b, hb, ht⟩ := g'.exists_sharp
  exact (h.product hs ht).grade (mul_le_fil g.le g'.le) (Ideal.mul_mem_mul ha hb)

lemma Grade.pow (g : Grade H C n I) (h : Flag H C) (r : ℕ) :
    Grade H C (r*n) (I^r) := by
  obtain ⟨a, ha, hs⟩ := g.exists_sharp
  exact (h.pow hs r).grade (power_le_fil g.le r) (Ideal.pow_mem_pow ha r)

lemma Flag.pow_le_iff (h : Flag H C) {r : ℕ} (hr : 0 < r) :
    I ^ r ≤ fil H C (r*n) ↔ I ≤ fil H C n := by
  refine ⟨fun hi => ?_, fun hi => power_le_fil hi _⟩
  by_contra hn
  obtain ⟨m, hm, g⟩ := exists_grade_of_not_le hn
  exact not_lt_of_ge ((g.pow h r).le_fil_iff.mp hi) (Nat.mul_lt_mul_of_pos_left hm hr)

lemma Grade.mul_le_iff (g : Grade H C n I) (h : Flag H C) :
    I * J ≤ fil H C m ↔ J ≤ fil H C (m-n) := by
  constructor
  · intro hi
    by_contra hn
    obtain ⟨r, hr, g'⟩ := exists_grade_of_not_le hn
    have := (g.mul h g').le_fil_iff.mp hi
    omega
  · intro hj
    exact (mul_le_fil g.le hj).trans (fil_anti (by omega))

/-! ## Order one -/

lemma sharp_one_of_diff (le : H ≤ C) (ha : a ∈ C)
    {δ : P.Diff} (hl : Logs δ H) (hd : δ a ∉ C) :
    Sharp H C 1 a := by
  refine ⟨by rw [fil_one le]; exact ha, fun hn => hd ?_⟩
  have := hl.fil hn
  rwa [fil_one le] at this

lemma Clean.sharp_section {c : ℕ} (h : Clean H c)
    (hs : Clean (H ⊔ van a) (c+1)) (le : H ≤ C) (ne : C ≠ ⊤) (ha : a ∈ C) :
    Sharp H C 1 a := by
  obtain ⟨δ, hl, hd⟩ := h.diff_section hs (proper_of_le (sup_le le (van_le.mpr ha)) ne)
  refine sharp_one_of_diff le ha hl ?_
  rw [hd]
  exact mt C.eq_top_iff_one.mpr ne

lemma Clean.of_sharp_one {c : ℕ} (h : Clean H c) (hs : Sharp H P.m 1 a) :
    Clean (H ⊔ van a) (c+1) := by
  by_cases he : H = ⊤
  · rw [he, top_sup_eq]; exact clean_top
  obtain ⟨δ, hl, hd⟩ := (h.neat.flag_m he).detect hs
  apply h.section_of_diff _ hl
  exact not_not.mp ((sharp_zero_iff (le_m he)).mp hd)

lemma Clean.section_iff {c : ℕ} (h : Clean H c) (ne : H ≠ ⊤) :
    Clean (H ⊔ van a) (c+1) ↔ a ∉ fil H P.m 2 := by
  constructor
  · intro hs ha
    exact (h.sharp_section hs (le_m ne) P.proper (fil_le (le_m ne) (by decide) ha)).notMem ha
  · intro ha
    by_cases he : IsUnit a
    · rw [van_eq_top.mpr he, sup_top_eq]; exact clean_top
    exact h.of_sharp_one ⟨by rw [fil_one (le_m ne)]; exact he, ha⟩

lemma Flag.grade_one (h : Flag H I) (hlt : H ≠ I) (le : I ≤ C) (ne : C ≠ ⊤) :
    Grade H C 1 I := by
  have hf : I ≤ fil H C 1 := by rw [Resolution.fil_one (h.le.trans le)]; exact le
  obtain ⟨ι, κ, _, _, z, v, rfl, he, hv⟩ := h.coords (proper_of_le le ne)
  cases isEmpty_or_nonempty κ with
  | inl _ =>
    rw [gen_empty v, sup_bot_eq] at he
    exact (hlt he).elim
  | inr hk =>
    obtain ⟨j⟩ := hk
    have hvj : v j ∈ I := he ▸ Submodule.mem_sup_right (mem_gen v j)
    obtain ⟨δ, hd⟩ := hv.diff (Sum.elim 0 1)
    have hl := logs_gen (z := z) (δ := δ) fun i => by
      rw [show δ (z i) = 0 from hd (.inl i)]
      exact Ideal.zero_mem _
    refine (sharp_one_of_diff (h.le.trans le) (le hvj) hl ?_).grade hf hvj
    rw [show δ (v j) = 1 from hd (.inr j)]
    exact mt C.eq_top_iff_one.mpr ne

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Resolution_Modulo
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Resolution.Step.instIsLocalHomAPlaceCoeContinuousMapCarrierCarrierCommRingCatXHomTopCatBaseFRingHomφMove _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Calculation modulo an ideal

Congruence of ideals after adding another (`Same`), and Cartier
ideals on a subspace (`Cuts`). We will use these to organize the
arithmetic of controlled transforms and monomial factors.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

variable {R : Type} [CommRing R] {H G I J I' J' : Ideal R}

namespace Same

lemma trans (e : Same H I J) (e' : Same H J I') : Same H I I' := Eq.trans e e'

lemma of_eq (e : I = J) : Same H I J := by rw [e]

lemma mono (e : Same H I J) (h : H ≤ G) : Same G I J := by
  unfold Same at *
  rw [← sup_eq_left.mpr h, sup_assoc, sup_assoc, e]

lemma le_iff (e : Same H I J) (h : H ≤ G) : I ≤ G ↔ J ≤ G := by
  simpa [sup_le_iff, h] using Iff.of_eq (congrArg (· ≤ G) e)

lemma le (e : Same H I J) : I ≤ H ⊔ J := le_sup_right.trans (Eq.le e)

lemma of_le (h : I ≤ H ⊔ J) (h' : J ≤ H ⊔ I) : Same H I J :=
  le_antisymm (sup_le le_sup_left h) (sup_le le_sup_left h')


lemma add_left : Same H I (H ⊔ I) := of_le
  (le_sup_right.trans le_sup_right) le_rfl

lemma eq (e : Same H I J) (h : H ≤ I) (h' : H ≤ J) : I = J := by
  unfold Same at e
  rwa [sup_eq_right.mpr h, sup_eq_right.mpr h'] at e

lemma bot (e : Same ⊥ I J) : I = J := e.eq bot_le bot_le

lemma sup (e : Same H I J) (e' : Same H I' J') : Same H (I ⊔ I') (J ⊔ J') := by
  unfold Same at *
  rw [← sup_assoc, e, sup_right_comm H J, e', sup_right_comm H J', sup_assoc]

lemma mul_right (e : Same H I J) (I' : Ideal R) : Same H (I*I') (J*I') := by
  have := congrArg (fun K => H ⊔ K*I') e
  simpa only [Same, Ideal.sup_mul, ← sup_assoc,
    sup_eq_left.mpr (Ideal.mul_le_left : H*I' ≤ H)] using this

lemma mul_left (e : Same H I J) (I' : Ideal R) : Same H (I'*I) (I'*J) := by
  rw [mul_comm, mul_comm I']; exact e.mul_right _

lemma mul (e : Same H I J) (e' : Same H I' J') : Same H (I*I') (J*J') :=
  (e.mul_right _).trans (e'.mul_left _)

lemma pow (e : Same H I J) (n : ℕ) : Same H (I^n) (J^n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]
  | succ _ ih => rw [pow_succ, pow_succ]; exact ih.mul e

lemma map {S : Type} [CommRing S] (e : Same H I J) (f : R →+* S) :
    Same (H.map f) (I.map f) (J.map f) := by
  unfold Same at *
  rw [← Ideal.map_sup, ← Ideal.map_sup, e]

section

variable {P : Place k} {H I J C : Ideal P.A} {n : ℕ}

lemma fil_iff (e : Same H I J) : I ≤ fil H C n ↔ J ≤ fil H C n :=
  e.le_iff le_fil

end

end Same

variable {E : Ideal R} {a t : R}

lemma mem_quotBy_van : a ∈ I.quotBy (van t) ↔ t * a ∈ I := by
  rw [van, Ideal.mem_quotBy_span_singleton, mul_comm]

lemma mem_van_mul : a ∈ van t * I ↔ ∃ x ∈ I, t * x = a :=
  Ideal.mem_span_singleton_mul

lemma factor_van (h : I ≤ H ⊔ van t) :
    Same H I (van t * (H ⊔ I).quotBy (van t)) := by
  refine Same.of_le ?_ (by rw [mul_comm]; exact Ideal.quotBy_mul_le)
  intro x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp (h hx)
  obtain ⟨c, rfl⟩ := mem_van_iff.mp hb
  refine Submodule.mem_sup.mpr
    ⟨_, ha, _, mem_van_mul.mpr ⟨c, mem_quotBy_van.mpr ?_, rfl⟩, rfl⟩
  exact ((H ⊔ I).add_mem_iff_right (Submodule.mem_sup_left ha)).mp (Submodule.mem_sup_right hx)

namespace Cuts

lemma of_van (h : ∀ x, t * x ∈ H → x ∈ H) : Cuts H (van t) :=
  ⟨⟨_, rfl⟩, fun x hx => h x (mem_quotBy_van.mp hx)⟩

lemma of_prime (he : ∃ t, van t = E)
    (hp : H ≠ ⊤ → H.IsPrime) (hn : H ≠ ⊤ → ¬ E ≤ H) : Cuts H E := by
  obtain ⟨t, rfl⟩ := he
  apply of_van
  by_cases ne : H = ⊤
  · subst H; exact fun _ _ => trivial
  exact fun _ hx => ((hp ne).mem_or_mem hx).resolve_left (mt van_le.mpr (hn ne))

lemma exists_generator (h : Cuts H E) : ∃ t, van t = E := h.1

lemma cancel_mem (h : Cuts H E) (e : van t = E) (ha : t * a ∈ H) : a ∈ H := by
  subst E; exact h.2 (mem_quotBy_van.mpr ha)

lemma mul_mem_iff (h : Cuts H E) (e : van t = E) :
    t*a ∈ H ⊔ E*I ↔ a ∈ H ⊔ I := by
  subst E
  constructor
  · intro ha
    obtain ⟨x, hx, y, hy, eq⟩ := Submodule.mem_sup.mp ha
    obtain ⟨z, hz, rfl⟩ := mem_van_mul.mp hy
    refine Submodule.mem_sup.mpr
      ⟨a-z, h.cancel_mem rfl ?_, z, hz, sub_add_cancel _ _⟩
    rwa [mul_sub, ← eq, add_sub_cancel_right]
  · intro ha
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp ha
    exact Submodule.mem_sup.mpr ⟨t*x, H.mul_mem_left _ hx, t*y,
      mem_van_mul.mpr ⟨y, hy, rfl⟩, (mul_add ..).symm⟩

lemma factor (h : Cuts H E) (hi : I ≤ H ⊔ E) : Same H I (E * (H ⊔ I).quotBy E) := by
  obtain ⟨t, rfl⟩ := h.1; exact factor_van hi

lemma quot_mul (h : Cuts H E) (I : Ideal R) : (H ⊔ E*I).quotBy E = H ⊔ I := by
  obtain ⟨t, rfl⟩ := h.1
  exact Ideal.ext fun _ => mem_quotBy_van.trans (h.mul_mem_iff rfl)

lemma cancel_le (h : Cuts H E) (hi : E * I ≤ H ⊔ E * J) : I ≤ H ⊔ J := by
  rw [← h.quot_mul, Ideal.le_quotBy_iff, mul_comm I]
  exact hi

lemma cancel (h : Cuts H E) (e : Same H (E*I) (E*J)) : Same H I J :=
  Same.of_le (h.cancel_le e.le) (h.cancel_le e.symm.le)

lemma cancel_eq (h : Cuts ⊥ E) (e : E*I = E*J) : I = J :=
  (h.cancel (Same.of_eq e)).bot

lemma mul (h : Cuts H I) (h' : Cuts H J) : Cuts H (I*J) := by
  obtain ⟨x, rfl⟩ := h.1
  obtain ⟨y, rfl⟩ := h'.1
  rw [← van_mul]
  apply of_van
  intro a ha
  rw [mul_assoc] at ha
  exact h'.cancel_mem rfl (h.cancel_mem rfl ha)

lemma top : Cuts H ⊤ := by
  rw [← van_one]; apply of_van; simp

lemma one : Cuts H 1 := by rw [Ideal.one_eq_top]; exact top

lemma pow (h : Cuts H E) (n : ℕ) : Cuts H (E^n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ n ih => rw [pow_succ]; exact ih.mul h

lemma prod {ι : Type} (s : Finset ι) (I : ι → Ideal R) (h : ∀ i ∈ s, Cuts H (I i)) :
    Cuts H (∏ i ∈ s, I i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact (h i (by simp)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Cuts

lemma Clean.cuts {P : Place k} {H E : Ideal P.A} {c : ℕ}
    (h : Clean H c) (he : Clean E 1) (hs : Clean (H ⊔ E) (c+1)) :
    Cuts H E := by
  refine Cuts.of_prime he.exists_generator h.neat.isPrime fun ne le => ?_
  rw [sup_eq_left.mpr le] at hs
  exact Nat.succ_ne_self _ (hs.codim_unique h ne)

lemma Clean.cuts_bot {P : Place k} {E : Ideal P.A} (he : Clean E 1) :
    Cuts ⊥ E :=
  clean_bot.cuts he (by rw [bot_sup_eq]; exact he)

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Resolution_Move
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Resolution.Step.instIsLocalHomAPlaceCoeContinuousMapCarrierCarrierCommRingCatXHomTopCatBaseFRingHomφMove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instNonemptyAmbient
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local moves

A single permissible modification of the ambient space,
as seen between two places. For testing purposes this can
also be passive (`C = ⊤`), increasing dimension or localizing.

Here we study the strict transform (`strict`) of a subspace
containing the center and the way clean flags transform.
Compatibility with a given resolution problem will be
additional conditions on the center, not baked into `Move`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

namespace Move

variable {P Q : Place k} (s : Move P Q)
  {H I J K : Ideal P.A} {c d : ℕ}


lemma E_passive (h : s.C = ⊤) : s.E = ⊤ := by rw [E, h, Ideal.map_top]

lemma map_proper [IsLocalHom s.φ] (ne : I ≠ ⊤) : I.map s.φ ≠ ⊤ :=
  le_m_iff.mp ((Ideal.map_mono (le_m ne)).trans (IsLocalRing.map_maximalIdeal_le _))

lemma E_proper (h : s.C ≠ ⊤) : s.E ≠ ⊤ :=
  letI := s.isLocal h
  s.map_proper h

lemma clean_E : Clean s.E 1 := by
  by_cases h : s.C = ⊤
  · rw [s.E_passive h]; exact clean_top
  obtain ⟨_, hc⟩ := s.neat
  obtain ⟨z, hz, e⟩ := hc h
  obtain ⟨_, hw⟩ := hz.exists_chart
  obtain ⟨i, v, hv, eq, _, _⟩ := s.changeCoord h hw.coord e
  have hi : Q.Coord (fun _ : Unit => v i) :=
    hv.left.restrict (Function.injective_of_subsingleton (fun _ : Unit => i))
  rw [E, ← eq, ← gen_const (ι := Unit)]
  simpa only [Nat.card_unique] using hi.clean

lemma cuts_E : Cuts ⊥ s.E := s.clean_E.cuts_bot

lemma exists_generator : ∃ e, van e = s.E := s.clean_E.exists_generator

lemma strict_passive (h : s.C = ⊤) : s.strict H = H.map s.φ := by
  rw [strict, s.E_passive h, Ideal.quotBy_top]

lemma map_le_strict : H.map s.φ ≤ s.strict H := Ideal.le_quotBy

lemma strict_mono (h : H ≤ I) : s.strict H ≤ s.strict I :=
  Ideal.quotBy_mono (Ideal.map_mono h) le_rfl

lemma map_eq (le : H ≤ s.C) : H.map s.φ = s.E * s.strict H := by
  have := (s.cuts_E.factor ((Ideal.map_mono (f := s.φ) le).trans le_sup_right)).bot
  rwa [bot_sup_eq] at this

lemma strict_center : s.strict s.C = ⊤ := by
  apply s.cuts_E.cancel_eq
  rw [← s.map_eq le_rfl, Ideal.mul_top]; rfl

lemma strict_bot : s.strict ⊥ = ⊥ := by
  apply s.cuts_E.cancel_eq
  rw [← s.map_eq bot_le, Ideal.map_bot]
  simp

lemma strict_top : s.strict ⊤ = ⊤ :=
  top_unique (s.strict_center.ge.trans (s.strict_mono le_top))

lemma proper_of_strict (hne : s.strict H ≠ ⊤) : H ≠ ⊤ :=
  fun e => hne (e ▸ s.strict_top)

lemma strict_sup (hi : I ≤ s.C) (hj : J ≤ s.C) :
    s.strict (I ⊔ J) = s.strict I ⊔ s.strict J := by
  apply s.cuts_E.cancel_eq
  rw [← s.map_eq (sup_le hi hj), Ideal.map_sup, Ideal.mul_sup, ← s.map_eq hi, ← s.map_eq hj]

lemma strict_van {t : P.A} {e t' : Q.A} (ht : t ∈ s.C) (he : van e = s.E)
    (eq : s.φ t = e * t') : s.strict (van t) = van t' := by
  apply s.cuts_E.cancel_eq
  rw [← s.map_eq (van_le.mpr ht), map_van, eq, van_mul, he]

lemma exists_ratio {t : P.A} (ht : t ∈ s.C) {e : Q.A} (he : van e = s.E) :
    ∃ t', s.φ t = e*t' :=
  mem_van_iff.mp (by rw [he]; exact Ideal.mem_map_of_mem _ ht)

lemma strict_gen {ι : Type} {z : ι → P.A} (le : gen z ≤ s.C)
    {e : Q.A} (he : van e = s.E) {v : ι → Q.A}
    (eq : ∀ i, s.φ (z i) = e * v i) :
    s.strict (gen z) = gen v := by
  apply s.cuts_E.cancel_eq
  rw [← s.map_eq le, map_gen, ← he]
  apply le_antisymm
  · apply gen_le.mpr
    intro i
    rw [Function.comp_apply, eq]
    exact Ideal.mul_mem_mul (mem_van _) (mem_gen v i)
  · rw [mul_comm, ← Ideal.le_quotBy_iff]
    refine gen_le.mpr fun i => mem_quotBy_van.mpr ?_
    rw [← eq]
    exact mem_gen (s.φ ∘ z) i

lemma passive_clean (hs : s.C = ⊤) (h : Clean H c) : Clean (H.map s.φ) c := by
  by_cases he : H = ⊤
  · rw [he, Ideal.map_top]; exact clean_top
  obtain ⟨z, hz, rfl⟩ := h he
  rw [map_gen]; exact (s.passive hs hz).clean_fin

private lemma coord_pick {ι κ τ : Type} {v : ι ⊕ κ → Q.A} {w : τ → Q.A}
    (h : Q.Coord (Sum.elim v w)) (i : κ) :
    Q.Coord (Sum.elim (Sum.elim (v ∘ Sum.inl) w) (fun _ : Unit => v (.inr i))) := by
  let f : (ι ⊕ τ) ⊕ Unit → (ι ⊕ κ) ⊕ τ :=
    Sum.elim (Sum.elim (fun x => .inl (.inl x)) Sum.inr)
      (fun _ => .inl (.inr i))
  have inj : Function.Injective f := by
    rintro ((_|_)|⟨⟩) ((_|_)|⟨⟩) <;> simp [f]
  convert h.restrict inj using 1
  all_goals try with_reducible_and_instances rfl
  funext x
  rcases x with ((_|_)|⟨⟩) <;> rfl

/-- Strict transform of a subspace containing the center,
together with transversal parameters and the exceptional divisor. -/
lemma transverse {r : ℕ} (hc : Clean s.C r) (le : H ≤ s.C)
    (h : Clean H c) (j : Clean J d)
    (hj : Clean (H ⊔ J) (c+d)) (cj : Clean (s.C ⊔ J) (r+d)) :
    Clean (s.strict H ⊔ J.map s.φ) (c+d) ∧
      Clean ((s.strict H ⊔ J.map s.φ) ⊔ s.E) (c+d+1) := by
  by_cases hs : s.C = ⊤
  · rw [s.strict_passive hs, ← Ideal.map_sup, s.E_passive hs, sup_top_eq]
    exact ⟨s.passive_clean hs hj, clean_top⟩
  by_cases ej : J = ⊤
  · rw [ej, Ideal.map_top, sup_top_eq, top_sup_eq]; exact ⟨clean_top, clean_top⟩
  obtain ⟨z, hz, rfl⟩ := h (proper_of_le le hs)
  obtain ⟨κ, _, t, card, eq, _⟩ := hc.extend hs hz le
  have et : gen (Sum.elim z t) = s.C := (gen_elim ..).trans eq
  obtain ⟨w, _, rfl⟩ := j ej
  have hzw : P.Coord (Sum.elim (Sum.elim z t) w) :=
    cj.coord (sup_proper hs ej) (by rw [gen_elim, et])
      (by rw [Nat.card_sum, Nat.card_sum, card, Nat.card_fin])
  obtain ⟨(i|i), v, hv, he, hi, he'⟩ := s.changeCoord hs hzw et
  · -- a defining equation of H is exceptional: strict H is empty.
    have : s.strict (gen z) = ⊤ := by
      apply s.cuts_E.cancel_eq
      rw [← s.map_eq le, Ideal.mul_top]
      refine le_antisymm (Ideal.map_mono le) ?_
      rw [E, ← he, ← hi]
      exact van_le.mpr (Ideal.mem_map_of_mem _ (mem_gen z i))
    rw [this, top_sup_eq, top_sup_eq]
    exact ⟨clean_top, clean_top⟩
  · let v' := v ∘ Sum.inl
    have ht : s.strict (gen z) = gen v' :=
      s.strict_gen le he fun i' => he' (.inl i') (by simp)
    rw [ht, map_gen, E, ← he]
    have h' := coord_pick hv i
    constructor
    · simpa only [gen_elim, Nat.card_sum, Nat.card_fin] using h'.left.clean
    · simpa only [gen_elim, gen_const, Nat.card_sum, Nat.card_fin, Nat.card_unique] using h'.clean

lemma clean_pair (h : Clean H c) (le : H ≤ s.C) :
    Clean (s.strict H) c ∧ Clean (s.strict H ⊔ s.E) (c+1) := by
  obtain ⟨_, hc⟩ := s.neat
  simpa only [Ideal.map_bot, sup_bot_eq, add_zero] using
    s.transverse hc le h clean_bot (by simpa) (by simpa)

lemma clean_strict (h : Clean H c) (le : H ≤ s.C) : Clean (s.strict H) c :=
  (s.clean_pair h le).1

lemma neat_strict (h : Neat H) (le : H ≤ s.C) : Neat (s.strict H) :=
  let ⟨_, hh⟩ := h
  (s.clean_strict hh le).neat

lemma cuts_strict (h : Neat H) (le : H ≤ s.C) : Cuts (s.strict H) s.E :=
  let ⟨_, h⟩ := h
  let ⟨h', h''⟩ := s.clean_pair h le
  h'.cuts s.clean_E h''

lemma grade_E (hs : s.C ≠ ⊤) (h : Neat H) (le : H ≤ s.C)
    (ne : s.strict H ≠ ⊤) :
    Grade (s.strict H) Q.m 1 s.E := by
  obtain ⟨_, h⟩ := h
  obtain ⟨h', h''⟩ := s.clean_pair h le
  obtain ⟨e, he⟩ := s.exists_generator
  have hm : e ∈ Q.m := le_m (s.E_proper hs) (van_le.mp he.le)
  rw [← he] at h'' ⊢
  exact grade_van.mpr (h'.sharp_section h'' (le_m ne) Q.proper hm)

/-! ## Controlled transform -/

variable {n m : ℕ} {I' J' : Ideal Q.A}

lemma ctrl_passive (hs : s.C = ⊤) (hi : H ≤ I) :
    s.ctrl H n I = I.map s.φ := by
  rw [ctrl, s.strict_passive hs, sup_eq_right.mpr (Ideal.map_mono hi), s.E_passive hs,
    ← Ideal.one_eq_top, one_pow, Ideal.one_eq_top, Ideal.quotBy_top]

lemma map_le_ctrl : I.map s.φ ≤ s.ctrl H n I :=
  le_sup_right.trans Ideal.le_quotBy

lemma ctrl_top : s.ctrl H n ⊤ = ⊤ :=
  top_unique ((Ideal.map_top _).ge.trans s.map_le_ctrl)

lemma ctrl_mono (hi : I ≤ J) : s.ctrl H n I ≤ s.ctrl H n J :=
  Ideal.quotBy_mono (sup_le_sup le_rfl (Ideal.map_mono hi)) le_rfl

lemma carries_ctrl (hi : I ≤ fil H s.C n) :
    s.Carries H n I (s.ctrl H n I) := by
  obtain ⟨e, he⟩ := (s.cuts_E.pow n).exists_generator
  unfold Carries ctrl
  rw [← he]
  apply factor_van
  rw [he]
  refine (Ideal.map_mono hi).trans ?_
  rw [fil, Ideal.map_sup, Ideal.map_pow]
  exact sup_le_sup s.map_le_strict le_rfl

lemma carries_strict (hi : I ≤ s.C) : s.Carries H 1 I (s.strict I) := by
  unfold Carries; rw [pow_one, s.map_eq hi]

lemma carries_map : s.Carries H 0 I (I.map s.φ) := by
  unfold Carries; rw [pow_zero, one_mul]

namespace Carries

variable {s}

lemma same (hc : s.Carries H n I I') : Same (s.strict H) (I.map s.φ) (s.E ^ n * I') := hc

lemma mono (hc : s.Carries H n I I') (h : H ≤ K) : s.Carries K n I I' :=
  hc.same.mono (s.strict_mono h)

lemma change (hc : s.Carries H n I I')
    (h : Same H I J) (h' : Same (s.strict H) I' J') :
    s.Carries H n J J' :=
  ((h.symm.map s.φ).mono s.map_le_strict).trans (hc.same.trans (h'.mul_left _))

lemma mul (hc : s.Carries H n I I') (hc' : s.Carries H m J J') :
    s.Carries H (n+m) (I*J) (I'*J') := by
  unfold Carries
  rw [Ideal.map_mul, pow_add, mul_mul_mul_comm]
  exact hc.same.mul hc'.same

lemma pow (hc : s.Carries H n I I') (r : ℕ) :
    s.Carries H (r*n) (I^r) (I'^r) := by
  unfold Carries
  rw [Ideal.map_pow, mul_comm r, pow_mul, ← mul_pow]
  exact hc.same.pow _

lemma sup (hc : s.Carries H n I I') (hc' : s.Carries H n J J') :
    s.Carries H n (I ⊔ J) (I' ⊔ J') := by
  unfold Carries
  rw [Ideal.map_sup, Ideal.mul_sup]
  exact hc.same.sup hc'.same

lemma finset_sup {ι : Type} (t : Finset ι)
    (I : ι → Ideal P.A) (I' : ι → Ideal Q.A)
    (hc : ∀ i ∈ t, s.Carries H n (I i) (I' i)) :
    s.Carries H n (t.sup I) (t.sup I') := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [Carries, Same]
  | insert i t hi ih =>
    rw [Finset.sup_insert, Finset.sup_insert]
    exact (hc i (by simp)).sup (ih fun j hj => hc j (Finset.mem_insert_of_mem hj))

lemma ctrl_eq (hc : s.Carries H n I I') (h : Neat H) (le : H ≤ s.C) :
    s.ctrl H n I = s.strict H ⊔ I' := by
  unfold Carries Same at hc
  rw [ctrl, hc, ((s.cuts_strict h le).pow n).quot_mul]

lemma drop (hc : s.Carries H n I I') (hm : m ≤ n) :
    s.Carries H m I (s.E ^ (n-m) * I') := by
  unfold Carries
  rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hm]
  exact hc

end Carries

/-! ## Compatibility with clean orders -/

/-- Transform a center bound along an intermediate smooth ideal. -/
lemma ctrl_le_fil (h : Neat H) (le : H ≤ s.C)
    (hj : J ≤ s.C) (hi : I ≤ fil H J n) :
    s.ctrl H n I ≤ fil (s.strict H) (s.strict J) n := by
  have hc : s.Carries H n (fil H J n) (s.strict J ^ n) := by
    rw [fil]
    apply Carries.change (I := J ^ n) (I' := s.strict J ^ n)
    · simpa only [mul_one] using (s.carries_strict (H := H) hj).pow n
    · exact Same.add_left
    · rfl
  exact (s.ctrl_mono hi).trans (hc.ctrl_eq h le).le

end Move

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Resolution_Border
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Resolution.Step.instIsLocalHomAPlaceCoeContinuousMapCarrierCarrierCommRingCatXHomTopCatBaseFRingHomφMove _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Normal crossings border

We use a label for each hypersurface of the border. An elementary
step retains all labels (as strict transforms) and appends a new
label for the exceptional divisor, even when empty. In particular
we have an unambiguous notion of the old border.

When studying a resolution problem carried by a smooth subspace,
some labels are frozen: the subspace is contained in those walls
and transverse to the rest. Centers can be thought of as the
same sort of subspace.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

variable {P Q : Place k} {H C I J : Ideal P.A} {c d : ℕ}
  {F S T : Finset ℕ} {i : ℕ}

namespace Border

variable (B : Border P)

lemma mem_labels : i ∈ B.labels ↔ i < B.n := Finset.mem_range

lemma old (hi : B.wall i ≠ ⊤) : i ∈ B.labels :=
  B.mem_labels.mpr (not_le.mp fun hn => hi (B.past i hn))

lemma zone_singleton (i : ℕ) : B.zone {i} = B.wall i := by simp [zone]

lemma zone_union (S T : Finset ℕ) : B.zone (S ∪ T) = B.zone S ⊔ B.zone T :=
  Finset.sup_union


lemma zone_mono (h : S ⊆ T) : B.zone S ≤ B.zone T := Finset.sup_mono h

lemma le_zone (hi : i ∈ T) : B.wall i ≤ B.zone T := Finset.le_sup hi

lemma zone_le : B.zone T ≤ I ↔ ∀ i ∈ T, B.wall i ≤ I := Finset.sup_le_iff

lemma clean_zone (T : Finset ℕ) : Clean (B.zone T) T.card := B.clean T

lemma clean_wall (i : ℕ) : Clean (B.wall i) 1 := by
  simpa only [zone_singleton, Finset.card_singleton] using B.clean_zone {i}

lemma mem_active : i ∈ B.active ↔ B.wall i ≠ ⊤ := by
  rw [active, Finset.mem_filter]
  exact ⟨And.right, fun h => ⟨B.old h, h⟩⟩

lemma active_subset : B.active ⊆ B.labels := Finset.filter_subset ..

lemma zone_proper : B.zone T ≠ ⊤ ↔ T ⊆ B.active := by
  rw [← le_m_iff, zone_le]
  simp only [le_m_iff, ← mem_active]
  exact ⟨fun h _ => h _, fun h _ hi => h hi⟩

end Border

variable {B : Border P}

lemma meets_iff : Meets B F H c ↔
    ∀ T ⊆ B.active, Disjoint F T → Clean (H ⊔ B.zone T) (c + T.card) := by
  refine ⟨fun h T _ hd => h T hd, fun h T hd => ?_⟩
  by_cases hn : B.zone T = ⊤
  · rw [hn, sup_top_eq]; exact clean_top
  exact h T (B.zone_proper.mp hn) hd

lemma meets_of_subset (hs : B.active ⊆ F) (h : Clean H c) : Meets B F H c := by
  rw [meets_iff]
  intro T ht hd
  have he : T = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
    fun i hi => Finset.disjoint_left.mp hd (hs (ht hi)) hi
  rw [he, B.zone_empty, sup_bot_eq, Finset.card_empty, add_zero]
  exact h

lemma meets_top : Meets B F ⊤ c := by
  intro T _
  rw [top_sup_eq]
  exact clean_top

lemma fits_top (h : F ⊆ B.labels) : Fits B F ⊤ c :=
  ⟨h, le_top, meets_top⟩

lemma fits_bot : Fits B ∅ ⊥ 0 where
  labels := Finset.empty_subset _
  le := le_rfl
  meets T _ := by rw [bot_sup_eq, zero_add]; exact B.clean_zone T

lemma fits_max (h : Clean P.m c) : Fits B B.active P.m c :=
  ⟨B.active_subset, le_m (B.zone_proper.mpr le_rfl), meets_of_subset le_rfl h⟩

namespace Meets

lemma mono_active (h : Meets B F H c) (le : F ∩ B.active ⊆ S) : Meets B S H c := by
  refine meets_iff.mpr fun T ht hd => h T (Finset.disjoint_left.mpr fun i hi hit => ?_)
  exact Finset.disjoint_left.mp hd (le (Finset.mem_inter.mpr ⟨hi, ht hit⟩)) hit

lemma mono (h : Meets B F H c) (le : F ⊆ S) : Meets B S H c :=
  h.mono_active ((Finset.inter_subset_left).trans le)

lemma clean_wall (h : Meets B F H c) (hi : i ∉ F) :
    Clean (H ⊔ B.wall i) (c+1) := by
  simpa only [B.zone_singleton, Finset.card_singleton] using
    h {i} (Finset.disjoint_singleton_right.mpr hi)

lemma wall_not_le (h : Meets B F H c) (ne : H ≠ ⊤) (hi : i ∉ F) :
    ¬ B.wall i ≤ H := by
  intro hl
  have hc := h.clean_wall hi
  rw [sup_eq_left.mpr hl] at hc
  exact Nat.succ_ne_self _ (hc.codim_unique h.clean ne)

lemma cuts (h : Meets B F H c) (hi : i ∉ F) : Cuts H (B.wall i) :=
  h.clean.cuts (B.clean_wall _) (h.clean_wall hi)

lemma grade (h : Meets B F H c) (hi : i ∉ F)
    (le : H ≤ C) (ne : C ≠ ⊤) (mem : B.wall i ≤ C) :
    Grade H C 1 (B.wall i) := by
  obtain ⟨t, ht⟩ := (B.clean_wall i).exists_generator
  rw [← ht, grade_van]
  exact h.clean.sharp_section (by rw [ht]; exact h.clean_wall hi) le ne
    (van_le.mp (ht.le.trans mem))

lemma zone (h : Meets B F H c) (hd : Disjoint F S) :
    Meets B (F ∪ S) (H ⊔ B.zone S) (c + S.card) := by
  intro T ht
  rw [Finset.disjoint_union_left] at ht
  rw [sup_assoc, ← B.zone_union, Nat.add_assoc, ← Finset.card_union_of_disjoint ht.2]
  exact h _ (Finset.disjoint_union_right.mpr ⟨hd, ht.1⟩)

end Meets

namespace Fits

lemma wall_le (h : Fits B F H c) (hi : i ∈ F) : B.wall i ≤ H :=
  (B.le_zone hi).trans h.le

lemma wall_le_iff (h : Fits B F H c) (ne : H ≠ ⊤) : B.wall i ≤ H ↔ i ∈ F :=
  ⟨fun hi => by_contra fun hn => h.meets.wall_not_le ne hn hi, h.wall_le⟩

lemma active (h : Fits B F H c) (ne : H ≠ ⊤) : F ⊆ B.active :=
  B.zone_proper.mp (proper_of_le h.le ne)

lemma zone (h : Fits B F H c) (hs : S ⊆ B.labels) (hd : Disjoint F S) :
    Fits B (F ∪ S) (H ⊔ B.zone S) (c + S.card) where
  labels := Finset.union_subset h.labels hs
  le := by rw [B.zone_union]; exact sup_le_sup h.le le_rfl
  meets := h.meets.zone hd

lemma wall (h : Fits B F H c) (old : i ∈ B.labels) (hi : i ∉ F) :
    Fits B (insert i F) (H ⊔ B.wall i) (c+1) := by
  simpa [B.zone_singleton] using h.zone (Finset.singleton_subset_iff.mpr old)
    (Finset.disjoint_singleton_right.mpr hi)

end Fits

/-! ## Crossing a border with a move -/

lemma Move.strict_sup_finset (s : Move P Q) {ι : Type} (T : Finset ι)
    (I : ι → Ideal P.A) (h : ∀ i ∈ T, I i ≤ s.C) :
    s.strict (T.sup I) = T.sup (s.strict ∘ I) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact s.strict_bot
  | insert i T hi ih =>
    have ht : ∀ j ∈ T, I j ≤ s.C := fun j hj => h j (Finset.mem_insert_of_mem hj)
    rw [Finset.sup_insert, Finset.sup_insert,
      s.strict_sup (h i (by simp)) (Finset.sup_le ht), ih ht]
    rfl

namespace Border

lemma after_past (B : Border P) (s : Move P Q) (S : Finset ℕ)
    (i : ℕ) (hi : B.n+1 ≤ i) : B.after s S i = ⊤ := by
  rw [after, ite_eq_right (show i ≠ B.n by omega), B.past i (by omega),
    s.strict_top, Ideal.map_top, ite_self]


namespace Center

lemma labels (h : B.Center S C) : S ⊆ B.labels := h.choose_spec.labels
lemma wall_le (h : B.Center S C) (hi : i ∈ S) : B.wall i ≤ C := h.choose_spec.wall_le hi
lemma wall_le_iff (h : B.Center S C) (ne : C ≠ ⊤) : B.wall i ≤ C ↔ i ∈ S :=
  h.choose_spec.wall_le_iff ne

end Center

lemma center_max (B : Border P) : B.Center B.active P.m :=
  let ⟨_, h⟩ := P.neat_m
  ⟨_, fits_max h⟩

lemma center_top (h : S ⊆ B.labels) : B.Center S ⊤ :=
  ⟨0, fits_top h⟩

variable {s : Move P Q}

lemma Center.after_strict (hc : B.Center S s.C) (hi : i ∈ S) :
    B.after s S i = s.strict (B.wall i) := by
  rw [after, ite_eq_right (B.mem_labels.mp (hc.labels hi)).ne, ite_eq_left hi]

lemma Center.after_zone_strict (hc : B.Center S s.C) (le : T ⊆ S) :
    T.sup (B.after s S) = s.strict (B.zone T) := by
  rw [zone, s.strict_sup_finset T _ (fun i hi => hc.wall_le (le hi))]
  exact Finset.sup_congr rfl fun i hi => hc.after_strict (le hi)

lemma after_zone_map (s : Move P Q) (hd : Disjoint S T) (hn : B.n ∉ T) :
    T.sup (B.after s S) = (B.zone T).map s.φ := by
  simp only [zone, Finset.sup_eq_iSup, Ideal.map_iSup]
  refine iSup_congr fun i => iSup_congr fun hi => ?_
  rw [after, ite_eq_right (show i ≠ B.n from fun e => hn (e ▸ hi)),
    ite_eq_right (Finset.disjoint_right.mp hd hi)]

private lemma after_transverse (hc : B.Center S s.C) (h : Meets B F H c)
    (le : H ≤ s.C) (ht : Disjoint F T) (hn : B.n ∉ T) :
    Clean (s.strict H ⊔ T.sup (B.after s S)) (c+T.card) ∧
      Clean (s.strict H ⊔ T.sup (B.after s S) ⊔ s.E) (c+T.card+1) := by
  let L := T ∩ S
  let R := T \ S
  have ls : L ⊆ S := Finset.inter_subset_right
  have dr : Disjoint S R := Finset.disjoint_sdiff
  have lr : Disjoint L R := dr.mono_left ls
  have eq : L ∪ R = T := by ext; simp [L, R]; tauto
  have hz : B.zone L ≤ s.C := B.zone_le.mpr fun i hi => hc.wall_le (ls hi)
  rw [← eq, Finset.sup_union, hc.after_zone_strict ls, after_zone_map s dr
    (fun hi => hn (Finset.sdiff_subset hi)), ← sup_assoc, ← s.strict_sup le hz,
    Finset.card_union_of_disjoint lr, ← add_assoc]
  obtain ⟨_, hc⟩ := hc
  refine s.transverse hc.clean (sup_le le hz)
    (h L (ht.mono_right Finset.inter_subset_left)) (B.clean_zone R) ?_ (hc.meets R dr)
  rw [sup_assoc, ← B.zone_union, add_assoc, ← Finset.card_union_of_disjoint lr, eq]
  exact h T ht

lemma after_meets (hc : B.Center S s.C) (h : Meets B F H c)
    (le : H ≤ s.C) (ht : Disjoint F T) :
    Clean (s.strict H ⊔ T.sup (B.after s S)) (c+T.card) := by
  by_cases hn : B.n ∈ T
  · have hh := (after_transverse hc h le
      (ht.mono_right (Finset.erase_subset B.n T)) (Finset.notMem_erase _ _)).2
    rw [← Finset.insert_erase hn, Finset.card_insert_of_notMem (Finset.notMem_erase _ _),
      ← add_assoc, Finset.sup_insert, show B.after s S B.n = _ from ite_eq_left rfl,
      sup_comm s.E, ← sup_assoc]
    exact hh
  exact (after_transverse hc h le ht hn).1

lemma after_clean (hc : B.Center S s.C) (T : Finset ℕ) :
    Clean (T.sup (B.after s S)) T.card := by
  simpa only [s.strict_bot, bot_sup_eq, zero_add] using
    after_meets (T := T) hc fits_bot.meets bot_le (by simp)

end Border

variable {B' : Border Q} {s : Move P Q}

lemma Border.Center.exists_cross (hc : B.Center S s.C) :
    ∃ B', Cross B B' s S :=
  ⟨⟨_, _, B.after_past s S, Border.after_clean hc⟩, hc, rfl, rfl⟩

namespace Cross

lemma labels (x : Cross B B' s S) : B.labels ⊆ B'.labels := by
  rw [Border.labels, Border.labels, x.next]
  exact Finset.range_mono (Nat.le_succ _)

lemma new (x : Cross B B' s S) : B'.wall B.n = s.E := by
  rw [x.wall, Border.after, ite_eq_left rfl]

lemma strict (x : Cross B B' s S) (hi : i ∈ S) : B'.wall i = s.strict (B.wall i) := by
  rw [x.wall, x.center.after_strict hi]

lemma zone_strict (x : Cross B B' s S) (le : T ⊆ S) :
    B'.zone T = s.strict (B.zone T) := by
  rw [Border.zone, x.wall, x.center.after_zone_strict le]

lemma map (x : Cross B B' s S) (hn : i ≠ B.n) (hi : i ∉ S) :
    B'.wall i = (B.wall i).map s.φ := by
  rw [x.wall, Border.after, ite_eq_right hn, ite_eq_right hi]

lemma meets (x : Cross B B' s S) (h : Meets B F H c) (le : H ≤ s.C) :
    Meets B' F (s.strict H) c := by
  intro T ht
  rw [Border.zone, x.wall]
  exact Border.after_meets x.center h le ht

lemma wall_le_strict (x : Cross B B' s S) (hn : i ≠ B.n) :
    B'.wall i ≤ s.strict (B.wall i) := by
  by_cases hi : i ∈ S
  · rw [x.strict hi]
  rw [x.map hn hi]
  exact s.map_le_strict

lemma map_le_wall (x : Cross B B' s S) (hn : i ≠ B.n) :
    (B.wall i).map s.φ ≤ B'.wall i := by
  by_cases hi : i ∈ S
  · rw [x.strict hi]; exact s.map_le_strict
  rw [x.map hn hi]

lemma fits (x : Cross B B' s S) (h : Fits B F H c) (le : H ≤ s.C) :
    Fits B' F (s.strict H) c where
  labels := h.labels.trans x.labels
  le := B'.zone_le.mpr fun _ hi =>
    (x.wall_le_strict (B.mem_labels.mp (h.labels hi)).ne).trans (s.strict_mono (h.wall_le hi))
  meets := x.meets h.meets le

lemma map_passive (x : Cross B B' s S) (hs : s.C = ⊤) (i : ℕ) :
    B'.wall i = (B.wall i).map s.φ := by
  by_cases hn : i = B.n
  · rw [hn, x.new, s.E_passive hs, B.past _ le_rfl, Ideal.map_top]
  exact le_antisymm ((x.wall_le_strict hn).trans (s.strict_passive hs).le) (x.map_le_wall hn)

lemma active_old (x : Cross B B' s S) (hn : i ≠ B.n) (hi : i ∈ B'.active) :
    i ∈ B.active := by
  rw [B'.mem_active] at hi
  rw [B.mem_active]
  intro eq
  exact hi (top_unique ((show (B.wall i).map s.φ = ⊤ by rw [eq, Ideal.map_top]).ge.trans
    (x.map_le_wall hn)))

lemma strict_of_le (x : Cross B B' s S) (hi : B.wall i ≤ s.C) :
    B'.wall i = s.strict (B.wall i) := by
  by_cases hs : s.C = ⊤
  · rw [x.map_passive hs, s.strict_passive hs]
  exact x.strict ((x.center.wall_le_iff hs).mp hi)

end Cross

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Resolution_Derivative
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Resolution.Step.instIsLocalHomAPlaceCoeContinuousMapCarrierCarrierCommRingCatXHomTopCatBaseFRingHomφMove _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Derivative ideals

Build derivative ideals relative to a clean space, for the coefficient
step of resolution. They detect order; also a division lemma along
a hypersurface of contact.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

variable {P : Place k} {H C I J : Ideal P.A} {a b : P.A}
  {n m : ℕ} {δ : P.Diff}

lemma le_D : I ≤ D H I := le_sup_left

lemma Logs.mem_D (hl : Logs δ H) (ha : a ∈ I) : δ a ∈ D H I :=
  Submodule.mem_sup_right (Ideal.subset_span ⟨δ, hl, a, ha, rfl⟩)

lemma D_le (h : I ≤ J)
    (hd : ∀ δ : P.Diff, Logs δ H → ∀ a ∈ I, δ a ∈ J) :
    D H I ≤ J :=
  sup_le h (Ideal.span_le.mpr (by rintro _ ⟨δ, hl, a, ha, rfl⟩; exact hd δ hl a ha))

lemma D_mono (h : I ≤ J) : D H I ≤ D H J :=
  D_le (h.trans le_D) fun _ hl _ ha => hl.mem_D (h ha)

lemma D_le_fil (hi : I ≤ fil H C (n+1)) : D H I ≤ fil H C n :=
  D_le (hi.trans (fil_anti (Nat.le_succ _))) fun _ hl _ ha => hl.fil (hi ha)


lemma Grade.derivative (g : Grade H C (n+1) I) (h : Flag H C) :
    Grade H C n (D H I) := by
  obtain ⟨a, ha, hs⟩ := g.exists_sharp
  obtain ⟨δ, hl, hd⟩ := h.detect hs
  exact hd.grade (D_le_fil g.le) (hl.mem_D ha)

lemma Flag.D_le_iff (h : Flag H C) (hn : 0 < n) :
    D H I ≤ fil H C n ↔ I ≤ fil H C (n+1) := by
  refine ⟨fun hi => ?_, D_le_fil⟩
  by_contra hi'
  obtain ⟨m, hm, g⟩ := exists_grade_of_not_le hi'
  cases m with
  | zero =>
    have := g.le_fil_iff.mp (le_D.trans hi)
    omega
  | succ m =>
    have := (g.derivative h).le_fil_iff.mp hi
    omega

lemma jets_succ : jets H (n+1) I = D H (jets H n I) :=
  Function.iterate_succ_apply' ..

lemma jets_add : jets H (n+m) I = jets H n (jets H m I) :=
  Function.iterate_add_apply ..

lemma le_jets : I ≤ jets H n I := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [jets_succ]; exact ih.trans le_D

lemma jets_step (hn : n ≤ m) : jets H n I ≤ jets H m I := by
  rw [← Nat.sub_add_cancel hn, jets_add]
  exact le_jets

lemma jets_le_fil (hi : I ≤ fil H C m) (n : ℕ) :
    jets H n I ≤ fil H C (m-n) := by
  induction n with
  | zero => exact hi
  | succ n ih =>
    rcases lt_or_ge n m with hn|hn
    · rw [jets_succ]
      apply D_le_fil
      rwa [show m-(n+1)+1 = m-n by omega]
    · rw [Nat.sub_eq_zero_of_le (hn.trans (Nat.le_succ _)), fil_zero]
      exact le_top

lemma Flag.jets_le_iff (h : Flag H C) (hm : 0 < m) :
    jets H n I ≤ fil H C m ↔ I ≤ fil H C (m+n) := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    rw [jets_succ, h.D_le_iff hm, ih (Nat.succ_pos _), Nat.add_right_comm m 1 n]
    rfl

lemma Flag.detect_order (h : Flag H C) :
    I ≤ fil H C (n+1) ↔ jets H n I ≤ C := by
  rw [Nat.add_comm, ← h.jets_le_iff Nat.one_pos, h.fil_one]

lemma Flag.detect_order' (h : Flag H C) (hn : 0 < n) :
    I ≤ fil H C n ↔ jets H (n-1) I ≤ C := by
  cases n with
  | zero => omega
  | succ n => exact h.detect_order

lemma Neat.jets_maximal (h : Neat H) (ne : H ≠ ⊤) :
    jets H n I = ⊤ ↔ ¬ I ≤ fil H P.m (n+1) := by
  rw [(h.flag_m ne).detect_order, le_m_iff, not_ne_iff]

lemma Clean.exists_contact {c : ℕ} (h : Clean H c) (hn : 0 < n)
    (hi : ¬ I ≤ fil H P.m (n+1)) :
    ∃ t ∈ jets H (n-1) I, Clean (H ⊔ van t) (c+1) := by
  have ne : H ≠ ⊤ := fun e => hi (by rw [e, fil_top_left]; exact le_top)
  by_contra! bad
  apply hi
  rw [show n+1 = 2 + (n-1) by omega, ← (h.neat.flag_m ne).jets_le_iff (by decide)]
  intro t ht
  by_contra hh
  exact bad t ht ((h.section_iff ne).mpr hh)

lemma Logs.mem_D_of_pow (hl : Logs δ H) (u : IsUnit (δ a))
    (ha : a ^ (n+1) ∈ I) : a ^ n ∈ D H I := by
  have := hl.mem_D ha
  rwa [δ.pow_step, mul_comm _ (δ a), Ideal.unit_mul_mem_iff_mem _ u,
    Ideal.unit_mul_mem_iff_mem _ (P.isUnit_cast (Nat.succ_ne_zero _))] at this

lemma Logs.mem_jets_of_pow (hl : Logs δ H) (u : IsUnit (δ a))
    (ha : a ^ n ∈ I) : a ∈ jets H (n-1) I := by
  induction n generalizing I with
  | zero =>
    rw [pow_zero] at ha
    exact le_jets (by rw [I.eq_top_iff_one.mpr ha]; trivial)
  | succ n ih =>
    cases n with
    | zero => rw [pow_one] at ha; exact ha
    | succ n =>
      change a ∈ jets H n (D H I)
      exact ih (hl.mem_D_of_pow u ha)

lemma Clean.mem_jets_of_pow {c : ℕ} (h : Clean H c)
    (hs : Clean (H ⊔ van a) (c+1)) (hi : H ≤ I)
    (ha : a ^ n ∈ I) : a ∈ jets H (n-1) I := by
  by_cases it : I = ⊤
  · exact le_jets (by rw [it]; trivial)
  have ane : van a ≠ ⊤ := fun e =>
    (le_m it ha) ((van_eq_top.mp e).pow n)
  obtain ⟨δ, hl, hd⟩ := h.diff_section hs (sup_proper (proper_of_le hi it) ane)
  exact hl.mem_jets_of_pow (by rw [hd]; exact isUnit_one) ha

/-! ## Division lemma -/

/-- Testing an order threshold, using restriction and one derivative
in a direction normal to the section. -/
lemma mem_fil_of_section (hl : Logs δ H) {t : P.A} (u : IsUnit (δ t)) (ht : t ∈ C)
    (sec : a ∈ fil (H ⊔ van t) C (n+1))
    (hd : δ a ∈ fil H C n) :
    a ∈ fil H C (n+1) := by
  have ht1 : t ∈ fil H C 1 := pow_le_fil (by simpa)
  let K := fil H C (n+1)
  suffices hh : ∀ r : ℕ, a ∈ K ⊔ van (t ^ (r+1)) by
    have hle : K ⊔ van (t ^ (n+1)) ≤ K :=
      sup_le le_rfl (van_le.mpr (pow_le_fil (Ideal.pow_mem_pow ht _)))
    exact hle (hh n)
  intro r
  induction r with
  | zero =>
    simpa only [zero_add, pow_one, K, fil, sup_right_comm H (van t)] using sec
  | succ r ih =>
    obtain ⟨x,hx,y,hy,e⟩ := Submodule.mem_sup.mp ih
    obtain ⟨z,rfl⟩ := mem_van_iff.mp hy
    rw [← e, map_add, Ideal.add_mem_iff_right _ (hl.fil hx)] at hd
    rw [← e]
    apply Ideal.add_mem _ (Submodule.mem_sup_left hx)
    -- Euler identity modulo a higher power of t.
    apply (Ideal.unit_mul_mem_iff_mem _ ((P.isUnit_cast (Nat.succ_ne_zero r)).mul u)).mp
    have eq : (((r+1 : ℕ) : P.A) * δ t) * (t^(r+1) * z) =
        δ (t^(r+1) * z) * t - t^(r+1+1) * δ z := by
      rw [δ.mul, δ.pow_step]
      ring
    rw [eq]
    exact Ideal.sub_mem _
      (Submodule.mem_sup_left (mul_mem_fil hd ht1))
      (Submodule.mem_sup_right (Ideal.mul_mem_right _ _ (mem_van _)))

lemma test_sequence_of_section (hl : Logs δ H) {t : P.A} (u : IsUnit (δ t)) (ht : t ∈ C)
    (K : ℕ → Ideal P.A)
    (hd : ∀ i : ℕ, i+1 < m → ∀ a ∈ K i, δ a ∈ K i ⊔ K (i+1))
    (sec : ∀ i, i < m → K i ≤ fil (H ⊔ van t) C (m-i)) :
    K 0 ≤ fil H C m := by
  suffices ∀ n i, i+n ≤ m → K i ≤ fil H C n by
    exact this _ _ (by omega)
  intro n
  induction n with
  | zero => intro i _; rw [fil_zero]; exact le_top
  | succ n ih =>
    intro i hi a ha
    apply mem_fil_of_section hl u ht (fil_mem_weaken (by omega) (sec i (by omega) ha))
    by_cases hn : n = 0
    · rw [hn, fil_zero]; trivial
    exact sup_le (ih i (by omega)) (ih (i+1) (by omega)) (hd i (by omega) a ha)

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Resolution_Lift
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.Hom.t2Space_an _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.Scheme.pt.complexPlots _root_.AlgebraicGeometry.Scheme.pt.complexTopology _root_.AlgebraicGeometry.Scheme.pt.t2Space _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Resolution.Step.instIsLocalHomAPlaceCoeContinuousMapCarrierCarrierCommRingCatXHomTopCatBaseFRingHomφMove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Lifting derivations through moves

If `e` is exceptional, the multiple `e δ` of each derivation lifts.
This gives the two inclusions needed for the coefficient-ideal step:

* transforming derivatives gives part of the derivative ideal
  for the transformed problem;
* differential containments between adjacent coefficient levels
  persist in lifted directions.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

variable {P Q : Place k} {H C I J K : Ideal P.A}
  {δ : P.Diff} {δ' : Q.Diff}

lemma Logs.diffIn (h : Logs δ I) : DiffIn δ I I := ⟨le_rfl, h⟩

namespace DiffIn

lemma mono (h : DiffIn δ I J) (hj : J ≤ K) : DiffIn δ I K :=
  ⟨h.le.trans hj, fun _ hx => hj (h.send hx)⟩

lemma sup (h : DiffIn δ I K) (h' : DiffIn δ J K) : DiffIn δ (I ⊔ J) K := by
  refine ⟨sup_le h.le h'.le, fun x hx => ?_⟩
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add]
  exact K.add_mem (h.send ha) (h'.send hb)

lemma add (h : DiffIn δ I J) (hl : Logs δ H) : DiffIn δ (H ⊔ I) (H ⊔ J) :=
  (hl.diffIn.mono le_sup_left).sup (h.mono le_sup_right)


lemma quotBy (h : DiffIn δ I J) (hl : Logs δ H) :
    DiffIn δ (I.quotBy H) (J.quotBy H) := by
  refine ⟨Ideal.quotBy_mono h.le le_rfl, fun x hx => Ideal.mem_quotBy.mpr fun y hy => ?_⟩
  have ha := Ideal.mem_quotBy.mp hx
  have hb := h.send (ha y hy)
  rw [δ.mul, J.add_mem_iff_right (h.le (ha _ (hl hy)))] at hb
  rwa [mul_comm]

lemma mul (h : DiffIn δ I J) (hl : Logs δ H) : DiffIn δ (H*I) (H*J) := by
  refine ⟨Ideal.mul_mono le_rfl h.le, fun x hx => ?_⟩
  refine Submodule.smul_induction_on (p := fun x => δ x ∈ H*J) hx ?_ ?_
  · intro a ha b hb
    rw [smul_eq_mul, δ.mul, mul_comm b]
    exact Ideal.add_mem _ (Ideal.mul_mem_mul ha (h.send hb))
      (Ideal.mul_mem_mul (hl ha) (h.le hb))
  · intro x y hx hy
    rw [map_add]; exact Ideal.add_mem _ hx hy

lemma of_map {J' : Ideal Q.A} (φ : P.A →+* Q.A)
    (le : I.map φ ≤ J') (h : ∀ x ∈ I, δ' (φ x) ∈ J') :
    DiffIn δ' (I.map φ) J' := by
  let v := fun x : I => φ x.val
  have eq : I.map φ = gen v := by
    apply le_antisymm
    · exact Ideal.map_le_iff_le_comap.mpr fun x hx => mem_gen v ⟨x,hx⟩
    · exact gen_le.mpr fun x => Ideal.mem_map_of_mem _ x.2
  rw [eq] at le ⊢
  exact ⟨le, fun _ => diff_gen le (fun x => h _ x.2)⟩

end DiffIn

lemma Logs.pow (hl : Logs δ H) (n : ℕ) : Logs δ (H^n) := by
  induction n with
  | zero => rw [pow_zero, Ideal.one_eq_top]; exact fun _ _ => trivial
  | succ n ih => rw [pow_succ]; exact (hl.diffIn.mul ih).send

namespace Move

variable (s : Move P Q)

variable {e : Q.A}

private lemma lifts_of_coords {ι : Type} {z : ι → P.A}
    (he : van e = s.E) (hz : P.Chart z)
    (hd : ∀ i, δ' (s.φ (z i)) = e * s.φ (δ (z i))) :
    s.Lifts e δ δ' := by
  let a : P.scalar.Tangent s.φ :=
    RingHom.Tangent.push (RingHom.id k) s.φ s.scalar rfl δ'
  let b : P.scalar.Tangent s.φ := e • RingHom.Tangent.map s.φ δ
  have eq : a = b := hz.unique hd
  exact ⟨he, DFunLike.congr_fun eq⟩

private lemma lifts_passive (h : s.C = ⊤) (he : van e = s.E) (δ : P.Diff) :
    ∃ δ', s.Lifts e δ δ' := by
  obtain ⟨w, hw⟩ := (P.coord_empty (0 : Empty → P.A)).exists_chart
  let z := Sum.elim (0 : Empty → P.A) w
  obtain ⟨δ', hd⟩ := (s.passive h hw.coord).diff (fun i => e * s.φ (δ (z i)))
  exact ⟨δ', s.lifts_of_coords he hw hd⟩

lemma lift (he : van e = s.E) (δ : P.Diff) : ∃ δ', s.Lifts e δ δ' := by
  by_cases h : s.C = ⊤
  · exact s.lifts_passive h he δ
  obtain ⟨_, hc⟩ := s.neat
  obtain ⟨z, hz, eq⟩ := hc h
  obtain ⟨w, hw⟩ := hz.exists_chart
  obtain ⟨i,v,hv,hi,hi',hj⟩ := s.changeCoord h hw.coord eq
  obtain ⟨q,hq⟩ := mem_van_iff.mp (show e ∈ van (v i) from van_le.mp (he.trans hi.symm).le)
  let a j := if j = i then e * s.φ (δ (z i))
    else q * (s.φ (δ (z j)) - v j * s.φ (δ (z i)))
  obtain ⟨δ', hd⟩ := hv.diff (Sum.elim a (fun j => e * s.φ (δ (w j))))
  refine ⟨δ', s.lifts_of_coords he hw ?_⟩
  rintro (j|j)
  · have di : δ' (v i) = e * s.φ (δ (z i)) :=
      (hd (.inl i)).trans (ite_eq_left rfl)
    change δ' (s.φ (z j)) = e * s.φ (δ (z j))
    by_cases hji : j = i
    · rw [hji, hi']; exact di
    rw [hj j hji, δ'.mul, di, show δ' (v j) = a j from hd (.inl j)]
    dsimp only [a]; rw [ite_eq_right hji, hq]; ring
  · exact hd (.inr j)

variable {s}

lemma Lifts.mem (hd : s.Lifts e δ δ') : e ∈ s.E :=
  van_le.mp hd.exceptional.le

lemma Lifts.logs (hd : s.Lifts e δ δ') : Logs δ' s.E :=
  (DiffIn.of_map (I := s.C) s.φ le_rfl fun x _ => by
    rw [hd.eq]; exact Ideal.mul_mem_right _ _ hd.mem).send

lemma Lifts.logs_strict (hd : s.Lifts e δ δ') (hl : Logs δ H) :
    Logs δ' (s.strict H) := by
  have d : DiffIn δ' (H.map s.φ) (H.map s.φ) :=
    DiffIn.of_map _ le_rfl fun x hx => by
      rw [hd.eq]; exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (hl hx))
  exact (d.quotBy hd.logs).send

lemma generator_ne (he : van e = s.E) : e ≠ 0 := fun hz =>
  one_ne_zero (s.cuts_E.cancel_mem (a := 1) he (by rw [hz, zero_mul]; exact rfl))

lemma Lifts.unit (hd : s.Lifts e δ δ') {t : P.A} {t' : Q.A}
    (u : IsUnit (δ t)) (eq : s.φ t = e*t') (ht : ¬ IsUnit t') :
    IsUnit (δ' t') := by
  have hm := hd.logs hd.mem
  rw [← hd.exceptional] at hm
  obtain ⟨q,hq⟩ := mem_van_iff.mp hm
  have ha : s.φ (δ t) = δ' t' + t' * q := by
    apply mul_left_cancel₀ (s.generator_ne hd.exceptional)
    rw [← hd.eq, eq, δ'.mul, hq, mul_add, mul_left_comm t']
  have hb := u.map s.φ
  rw [ha] at hb
  exact (IsLocalRing.isUnit_or_isUnit_of_isUnit_add hb).resolve_right
    (fun hw => ht (isUnit_of_mul_isUnit_left hw))

variable (s) {n : ℕ}

/-- Transforming a derivative ideal gives a subideal of
the derivative ideal of the transform. -/
lemma ctrl_D_le (h : Neat H) (le : H ≤ s.C)
    (hi : I ≤ fil H s.C (n+1)) :
    s.ctrl H n (D H I) ≤ D (s.strict H) (s.ctrl H (n+1) I) := by
  let I' := s.ctrl H (n+1) I
  let L := D (s.strict H) I'
  have hlo : s.strict H ≤ L := s.le_ctrl.trans le_D
  have cut := s.cuts_strict h le
  suffices hv : (D H I).map s.φ ≤ s.strict H ⊔ s.E ^ n * L by
    change _ ≤ L
    calc
      _ ≤ (s.strict H ⊔ s.E ^ n * L).quotBy (s.E ^ n) :=
        Ideal.quotBy_mono (sup_le le_sup_left hv) le_rfl
      _ = L := by rw [(cut.pow n).quot_mul, sup_eq_right.mpr hlo]
  obtain ⟨e,he⟩ := s.exists_generator
  have hm : I.map s.φ ≤ s.strict H ⊔ s.E ^ (n+1) * I' := (s.carries_ctrl hi).same.le
  rw [Ideal.map_le_iff_le_comap]
  apply D_le
  · rw [← Ideal.map_le_iff_le_comap]
    exact hm.trans (sup_le_sup le_rfl (Ideal.mul_mono
      (Ideal.pow_le_pow_right (Nat.le_succ _)) le_D))
  · intro δ hl x hx
    obtain ⟨δ',hd⟩ := s.lift he δ
    have hl' := hd.logs_strict hl
    have df : DiffIn δ' I' L := ⟨le_D, fun _ => hl'.mem_D⟩
    change s.φ (δ x) ∈ s.strict H ⊔ s.E ^ n * L
    apply (cut.mul_mem_iff he).mp
    rw [← hd.eq, ← mul_assoc, ← pow_succ']
    exact ((df.mul (hd.logs.pow _)).add hl').send (hm (Ideal.mem_map_of_mem _ hx))

lemma ctrl_jets_le (h : Neat H) (le : H ≤ s.C) (hi : I ≤ fil H s.C n)
    {r : ℕ} (hr : r ≤ n) :
    s.ctrl H (n-r) (jets H r I) ≤ jets (s.strict H) r (s.ctrl H n I) := by
  induction r with
  | zero => exact le_rfl
  | succ r ih =>
    rw [jets_succ, jets_succ]
    have eq : n-(r+1) + 1 = n-r := by omega
    refine (s.ctrl_D_le h le (by rw [eq]; exact jets_le_fil hi r)).trans ?_
    rw [eq]
    exact D_mono (ih (by omega))

/-- The order cannot increase through the marked level.
The nonemptiness condition is about the subspace. -/
lemma order_le (h : Neat H) (le : H ≤ s.C)
    (hi : I ≤ fil H s.C n) (ne : s.strict H ≠ ⊤)
    {r : ℕ} (hr : r ≤ n+1)
    (ho : s.ctrl H n I ≤ fil (s.strict H) Q.m r) :
    I ≤ fil H P.m r := by
  cases r with
  | zero => rw [fil_zero]; exact le_top
  | succ r =>
    apply not_not.mp
    rw [← h.jets_maximal (s.proper_of_strict ne)]
    intro he
    rw [((s.neat_strict h le).flag_m ne).detect_order] at ho
    have hn := (s.ctrl_jets_le h le hi (show r ≤ n by omega)).trans ho
    rw [he, s.ctrl_top] at hn
    exact Q.proper (top_unique hn)

lemma order_le_passive (hs : s.C = ⊤) (h : Neat H)
    (ne : H.map s.φ ≠ ⊤) (ho : I.map s.φ ≤ fil (H.map s.φ) Q.m n) :
    I ≤ fil H P.m n := by
  apply s.order_le (n := n) h (by rw [hs]; exact le_top)
    (by rw [hs, fil_top_right]; exact le_top)
    (by rwa [s.strict_passive hs]) (Nat.le_succ _)
  rw [ctrl, s.strict_passive hs, s.E_passive hs,
    ← Ideal.one_eq_top, one_pow, Ideal.one_eq_top, Ideal.quotBy_top]
  exact sup_le le_fil ho

/-- A contact element transforms to a contact element
(the jets condition). -/
lemma jets_ratio (h : Neat H) (le : H ≤ s.C)
    (hi : I ≤ fil H s.C n) (hn : 0 < n)
    {t : P.A} (ht : t ∈ jets H (n-1) I)
    {t' : Q.A} (he : van e = s.E) (eq : s.φ t = e*t') :
    t' ∈ jets (s.strict H) (n-1) (s.ctrl H n I) := by
  apply s.ctrl_jets_le h le hi (Nat.sub_le _ _)
  rw [show n-(n-1) = 1 by omega, ctrl, pow_one, ← he, mem_quotBy_van, ← eq]
  exact Submodule.mem_sup_right (Ideal.mem_map_of_mem _ ht)

variable {s}

/-- A differential containment for adjacent levels of a coefficient
system is preserved. -/
lemma Lifts.diffIn (hd : s.Lifts e δ δ') (h : Neat H) (le : H ≤ s.C)
    (hl : Logs δ H)
    (hi : I ≤ fil H s.C (n+1)) (hj : J ≤ fil H s.C n)
    (d : DiffIn δ I (I ⊔ J)) :
    DiffIn δ' (s.ctrl H (n+1) I)
      (s.ctrl H (n+1) I ⊔ s.ctrl H n J) := by
  let I' := s.ctrl H (n+1) I
  let J' := s.ctrl H n J
  let K := I' ⊔ J'
  have im : I.map s.φ ≤ s.strict H ⊔ s.E ^ (n+1) * K :=
    (s.carries_ctrl hi).same.le.trans
      (sup_le_sup le_rfl (Ideal.mul_mono le_rfl le_sup_left))
  have jm : J.map s.φ ≤ s.strict H ⊔ s.E ^ n * K :=
    (s.carries_ctrl hj).same.le.trans
      (sup_le_sup le_rfl (Ideal.mul_mono le_rfl le_sup_right))
  have lo : s.strict H ≤ K := s.le_ctrl.trans le_sup_left
  suffices d' : DiffIn δ' (I.map s.φ) (s.strict H ⊔ s.E ^ (n+1) * K) by
    have := (((hd.logs_strict hl).diffIn.mono le_sup_left).sup d').quotBy (hd.logs.pow (n+1))
    rw [((s.cuts_strict h le).pow _).quot_mul, sup_eq_right.mpr lo] at this
    exact this
  have hm : (I ⊔ J).map s.φ ≤ s.strict H ⊔ s.E ^ n * K := by
    rw [Ideal.map_sup]
    exact sup_le (im.trans (sup_le_sup le_rfl (Ideal.mul_mono
      (Ideal.pow_le_pow_right (Nat.le_succ _)) le_rfl))) jm
  apply DiffIn.of_map _ im
  intro x hx
  rw [hd.eq, pow_succ', mul_assoc]
  exact ((s.cuts_strict h le).mul_mem_iff hd.exceptional).mpr
    (hm (Ideal.mem_map_of_mem _ (d.send hx)))

end Move

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Resolution_Problem
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Resolution.Step.instIsLocalHomAPlaceCoeContinuousMapCarrierCarrierCommRingCatXHomTopCatBaseFRingHomφMove _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The resolution game at a place

A problem records two ideals: ambient equations for a smooth subspace,
and a marked ideal on it (represented upstairs). Two problems are
equivalent if they have the same permissible centers and this remains
true after any sequence of permissible moves.

This local formulation means we need only elementary places and moves,
even though the equivalence ultimately serves a global glueing role.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

variable {P Q : Place k} {m n : ℕ+}
  {B : Border P} {B' : Border Q} {c : ℕ} {F S : Finset ℕ}
  {p : Problem P m} {q : Problem P n} {s : Move P Q}
  {C : Ideal P.A}

namespace Problem

variable (p)

lemma accepts_top : p.Accept ⊤ := ⟨le_top, by rw [fil_top_right]; exact le_top⟩


lemma accept_one_iff (p : Problem P 1) : p.Accept C ↔ p.I ≤ C := by
  constructor
  · intro a; exact a.order.trans (fil_one a.le).le
  · intro h
    have e := p.le.trans h
    exact ⟨e, h.trans (fil_one e).ge⟩

variable {p}

lemma Accept.mono (a : p.Accept C) {K : Ideal P.A} (le : C ≤ K) : p.Accept K :=
  ⟨a.le.trans le, a.order.trans (fil_mono le_rfl le)⟩

lemma Accept.sub (a : p.Accept C) : p.I ≤ C := a.order.trans (fil_le a.le m.pos)

lemma Accept.flag (a : p.Accept C) (h : Neat p.H) (hc : Neat C) : Flag p.H C :=
  ⟨h, hc, a.le⟩

lemma Accept.hit (a : p.Accept C) (ne : C ≠ ⊤) : p.Hit :=
  a.mono (le_m ne)

lemma Hit.proper (a : p.Hit) : p.H ≠ ⊤ := le_m_iff.mp a.le
lemma Hit.proper_I (a : p.Hit) : p.I ≠ ⊤ := le_m_iff.mp a.sub

lemma neat_turn (h : Neat p.H) (a : p.Accept s.C) : Neat (p.turn s).H :=
  s.neat_strict h a.le

lemma fit_turn (h : Fits B F p.H c) (x : Cross B B' s S) (a : p.Accept s.C) :
    Fits B' F (p.turn s).H c :=
  x.fits h a.le

lemma hit_of_turn (h : Neat p.H) (a : p.Accept s.C) (b : (p.turn s).Hit) : p.Hit :=
  ⟨le_m (s.proper_of_strict b.proper),
    s.order_le h a.le a.order b.proper (Nat.le_succ _) b.order⟩

lemma simple_iff : p.Simple ↔ (p.Hit → Grade p.H P.m m p.I) := by
  refine ⟨fun h a => ⟨a.order, h a.proper⟩, fun h ne le => ?_⟩
  exact (h ⟨le_m ne, le.trans (fil_anti (Nat.le_succ _))⟩).not_le le

lemma accept_jets (h : Neat p.H) (hc : Neat C) :
    p.Accept C ↔ jets p.H ((m:ℕ)-1) p.I ≤ C := by
  constructor
  · intro a
    exact ((a.flag h hc).detect_order' m.pos).mp a.order
  · intro hi
    have le := p.le.trans (le_jets.trans hi)
    exact ⟨le, (Flag.detect_order' ⟨h,hc,le⟩ m.pos).mpr hi⟩

variable {W : Ideal P.A}

lemma Pure.accept (hp : p.Pure W) : p.Accept W := ⟨hp.le, hp.eq.le⟩

lemma Pure.le_of_accept (hp : p.Pure W) (a : p.Accept C) (hc : Neat C) : W ≤ C := by
  by_cases ne : C = ⊤
  · rw [ne]; exact le_top
  intro x hx
  exact (hc.isPrime ne).mem_of_pow_mem m
    (a.sub (hp.eq.ge (pow_le_fil (Ideal.pow_mem_pow hx m))))

lemma Pure.grade (hp : p.Pure W) (h : Neat p.H) (hlt : p.H ≠ W)
    (a : p.Accept C) (hc : Neat C) (ne : C ≠ ⊤) :
    Grade p.H C m p.I := by
  have g := (hp.accept.flag h hp.neat).grade_one hlt (hp.le_of_accept a hc) ne
  rw [hp.eq]
  apply Grade.sup_left
  simpa only [mul_one] using g.pow (a.flag h hc) m

end Problem

namespace Similar

lemma coinduct (R : Simulation k m n) (h : R B p q) (hr : IsBisim R) : Similar B p q :=
  ⟨R,hr,h⟩

lemma accept (h : Similar B p q) (hc : B.Center S C) : p.Accept C ↔ q.Accept C :=
  let ⟨_,hr,h⟩ := h
  hr.accept h hc

lemma hit (h : Similar B p q) : p.Hit ↔ q.Hit := h.accept B.center_max

lemma turn (h : Similar B p q) (x : Cross B B' s S) (a : p.Accept s.C) :
    Similar B' (p.turn s) (q.turn s) :=
  let ⟨R,hr,h⟩ := h
  ⟨R,hr,hr.turn h x a⟩

@[refl]
lemma refl : Similar B p p := by
  refine coinduct (fun _ p q => p = q) rfl ?_
  constructor
  · rintro _ _ _ _ rfl; intros; rfl
  · rintro _ _ _ _ rfl; intros; rfl

@[symm]
lemma symm (h : Similar B p q) : Similar B q p := by
  refine coinduct (fun B p q => Similar B q p) h ?_
  constructor
  · intro _ _ _ _ h _ _ hc
    exact (h.accept hc).symm
  · intro _ _ _ _ h _ _ _ _ x a
    exact h.turn x ((h.accept x.center).mpr a)

lemma trans {m' : ℕ+} {p' : Problem P m'}
    (h : Similar B p q) (h' : Similar B q p') : Similar B p p' := by
  refine coinduct (fun {P} B p p' => ∃ q : Problem P n, Similar B p q ∧ Similar B q p')
    ⟨_,h,h'⟩ ?_
  constructor
  · rintro _ _ _ _ ⟨_,h,h'⟩ _ _ hc
    exact (h.accept hc).trans (h'.accept hc)
  · rintro _ _ _ _ ⟨_,h,h'⟩ _ _ _ _ x a
    exact ⟨_, h.turn x a, h'.turn x ((h.accept x.center).mp a)⟩

end Similar

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Resolution_Bound
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Resolution.Step.instIsLocalHomAPlaceCoeContinuousMapCarrierCarrierCommRingCatXHomTopCatBaseFRingHomφMove _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bounded problems

Assign weights to border labels, zero on the frozen ones.
A problem with bound r has a factorization with this border
monomial, the residual ideal having order at most r on the
cosupport.

Suitably controlled moves update this factorization, with the
residual ideal transforming at any marking subject to compatibility.
We will use this calculation both when lowering the bound and
later when stripping off monomials.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

variable {P Q : Place k} {B : Border P} {B' : Border Q}
  {m : ℕ+} {c : ℕ} {gentle : Prop} {F R S : Finset ℕ} {i : ℕ}
  {C : Ideal P.A} {p : Problem P m} {s : Move P Q}
  {T : Finset ℕ} {w : ℕ → ℕ}

lemma weight_union (w : ℕ → ℕ) (hd : Disjoint S T) :
    weight w (S ∪ T) = weight w S + weight w T :=
  Finset.sum_union hd

lemma weight_mono (w : ℕ → ℕ) (h : S ⊆ T) : weight w S ≤ weight w T :=
  Finset.sum_le_sum_of_subset h

lemma weight_zero_iff : weight w F = 0 ↔ NullWeights w F := Finset.sum_eq_zero_iff

lemma weight_ite (w : ℕ → ℕ) (hs : S ⊆ T) :
    weight w S = ∑ i ∈ T, if i ∈ S then w i else 0 := by
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hs]; rfl

lemma exists_pos_of_weight (hw : 0 < weight w S) : ∃ i ∈ S, 0 < w i := by
  by_contra! h
  exact hw.ne' (weight_zero_iff.mpr fun i hi => Nat.eq_zero_of_le_zero (h i hi))

section

variable {n m a : ℕ}

lemma reweight_old (hi : i ≠ n) : reweight w n S m a i = w i :=
  Function.update_of_ne hi ..

lemma reweight_new : reweight w n S m a n = weight w S + a - m :=
  Function.update_self ..

lemma weight_reweight (h : n ∉ T) : weight (reweight w n S m a) T = weight w T :=
  Finset.sum_congr rfl fun i hi => reweight_old (by rintro rfl; exact h hi)

lemma NullWeights.reweight_old (h : NullWeights w F) (hn : n ∉ F) :
    NullWeights (reweight w n S m a) F :=
  weight_zero_iff.mp ((weight_reweight hn).trans (weight_zero_iff.mpr h))

end

lemma Border.fresh (B : Border P) : B.n ∉ B.labels := by rw [B.mem_labels]; exact lt_irrefl _

lemma Border.mon_top (h : NullWeights w B.active) : B.mon w = ⊤ := by
  rw [Border.mon, ← Ideal.one_eq_top]
  apply Finset.prod_eq_one
  intro i _
  by_cases e : B.wall i = ⊤
  · rw [e, ← Ideal.one_eq_top, one_pow]
  rw [h i (B.mem_active.mpr e), pow_zero]

lemma Border.mon_zero (B : Border P) : B.mon 0 = ⊤ := Border.mon_top (fun _ _ => rfl)

lemma Border.Bare.mon_top (h : B.Bare) : B.mon w = ⊤ :=
  Border.mon_top (fun i hi => (B.mem_active.mp hi (h i)).elim)

lemma Border.mon_le_wall (hi : i ∈ B.labels) (hw : 0 < w i) : B.mon w ≤ B.wall i :=
  Ideal.prod_le_inf.trans ((Finset.inf_le hi).trans (Ideal.pow_le_self hw.ne'))

variable {H : Ideal P.A}

lemma Flag.grade_prod (h : Flag H C) (ne : C ≠ ⊤) {ι : Type}
    (t : Finset ι) (d : ι → ℕ) (I : ι → Ideal P.A) (g : ∀ i ∈ t, Grade H C (d i) (I i)) :
    Grade H C (∑ i ∈ t, d i) (∏ i ∈ t, I i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.prod_empty, Ideal.one_eq_top]
    exact grade_top h.le ne
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact (g i (by simp)).mul h (ih fun j hj => g j (Finset.mem_insert_of_mem hj))

lemma Fits.cuts_mon (h : Fits B F H c) (hw : NullWeights w F) : Cuts H (B.mon w) := by
  apply Cuts.prod
  intro i _
  by_cases hi : i ∈ F
  · rw [hw i hi, pow_zero]; exact Cuts.one
  exact (h.meets.cuts hi).pow _

lemma Fits.grade_mon (h : Fits B F H c) (hw : NullWeights w F)
    (hc : B.Center S C) (le : H ≤ C) (ne : C ≠ ⊤) :
    Grade H C (weight w S) (B.mon w) := by
  have flag : Flag H C := ⟨h.neat, hc.neat, le⟩
  rw [weight_ite w hc.labels]
  apply flag.grade_prod ne
  intro i _
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi]
    by_cases hf : i ∈ F
    · rw [hw i hf, pow_zero, Ideal.one_eq_top]
      exact grade_top le ne
    simpa only [mul_one] using (h.meets.grade hf le ne (hc.wall_le hi)).pow flag (w i)
  · have g := (grade_zero_iff le).mpr ((hc.wall_le_iff ne).not.mpr hi)
    rw [ite_eq_right hi]
    simpa only [mul_zero] using g.pow flag (w i)

lemma Cross.map_mon (x : Cross B B' s S) (w : ℕ → ℕ) :
    (B.mon w).map s.φ = s.E ^ weight w S * ∏ i ∈ B.labels, B'.wall i ^ w i := by
  change (Ideal.mapHom s.φ) (B.mon w) = _
  rw [Border.mon, map_prod, weight_ite w x.center.labels, ← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i hi => ?_
  change ((B.wall i ^ w i).map s.φ) = _
  rw [Ideal.map_pow]
  by_cases h : i ∈ S
  · rw [ite_eq_left h, x.strict h, s.map_eq (x.center.wall_le h), mul_pow]
  · rw [ite_eq_right h, pow_zero, one_mul, x.map (B.mem_labels.mp hi).ne h]

lemma Cross.labels_eq (x : Cross B B' s S) : B'.labels = insert B.n B.labels := by
  rw [Border.labels, x.next, Finset.range_add_one]
  rfl

lemma Cross.reweighted (x : Cross B B' s S) {a m : ℕ}
    (hle : s.C ≠ ⊤ → m ≤ weight w S + a) :
    (B.mon w).map s.φ * s.E ^ a =
      s.E ^ m * B'.mon (reweight w B.n S m a) := by
  rw [x.map_mon, Border.mon, x.labels_eq, Finset.prod_insert B.fresh,
    x.new, reweight_new, mul_right_comm, ← mul_assoc, ← pow_add, ← pow_add]
  refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun i hi => by
    rw [reweight_old (B.mem_labels.mp hi).ne])
  by_cases e : s.C = ⊤
  · rw [s.E_passive e, ← Ideal.one_eq_top, one_pow, one_pow]
  rw [Nat.add_sub_of_le (hle e)]

namespace Problem

lemma le_residual : p.I ≤ p.residual B w := Ideal.le_quotBy

lemma residual_eq (h : B.mon w = ⊤) : p.residual B w = p.I := by
  rw [residual, h, Ideal.quotBy_top]

variable {r : ℕ}

lemma bound_zero (h : Fits B F p.H c)
    (low : p.Hit → ¬ p.I ≤ fil p.H P.m (r+1)) :
    p.Bound B F c 0 r :=
  ⟨h, fun _ _ => rfl, by rw [B.mon_zero, sup_top_eq]; exact le_top,
    by rw [residual_eq B.mon_zero]; exact low⟩

namespace Bound

variable (h : p.Bound B F c w r)
include h

lemma neat : Neat p.H := h.fit.neat

lemma factor : Same p.H p.I (B.mon w * p.residual B w) := by
  have := (h.fit.cuts_mon h.null).factor h.divides
  rw [sup_eq_right.mpr p.le] at this
  exact this

lemma mono {r' : ℕ} (le : r ≤ r') : p.Bound B F c w r' :=
  { h with low := fun a g => h.low a (g.trans (fil_anti (Nat.succ_le_succ le))) }

lemma low_of_accept (a : p.Accept C) (ne : C ≠ ⊤) :
    ¬ p.residual B w ≤ fil p.H C (r+1) :=
  fun g => h.low (a.hit ne) (g.trans (fil_mono le_rfl (le_m ne)))

lemma order_iff (hc : B.Center S C) (le : p.H ≤ C) (n : ℕ) :
    p.I ≤ fil p.H C n ↔ p.residual B w ≤ fil p.H C (n - weight w S) := by
  by_cases ne : C = ⊤
  · simp only [ne, fil_top_right, le_top]
  exact h.factor.fil_iff.trans
    ((h.fit.grade_mon h.null hc le ne).mul_le_iff ⟨h.neat,hc.neat,le⟩)

lemma residual_order (hc : B.Center S C) (le : p.H ≤ C) (n : ℕ) :
    p.residual B w ≤ fil p.H C n ↔ p.I ≤ fil p.H C (weight w S + n) := by
  rw [h.order_iff hc le, Nat.add_sub_cancel_left]

lemma weight_add (a : p.Accept C) (hc : B.Center S C) (ne : C ≠ ⊤) :
    (m:ℕ) ≤ weight w S + r := by
  by_contra! lt
  exact h.low_of_accept a ne ((h.residual_order hc a.le _).mpr
    (a.order.trans (fil_anti lt)))

variable {a : ℕ}

lemma null_turn : NullWeights (reweight w B.n S m a) F :=
  h.null.reweight_old (fun hn => B.fresh (h.fit.labels hn))

lemma factor_turn (x : Cross B B' s S) (ha : p.Accept s.C)
    (hj : p.residual B w ≤ fil p.H s.C a)
    (hle : s.C ≠ ⊤ → (m:ℕ) ≤ weight w S + a) :
    (p.turn s).I = (p.turn s).H ⊔
      B'.mon (reweight w B.n S m a) * s.ctrl p.H a (p.residual B w) := by
  refine Move.Carries.ctrl_eq ?_ h.neat ha.le
  unfold Move.Carries
  refine ((h.factor.map s.φ).mono s.map_le_strict).trans ?_
  rw [Ideal.map_mul, ← mul_assoc, ← x.reweighted hle, mul_assoc]
  exact (s.carries_ctrl hj).same.mul_left _

lemma residual_turn (x : Cross B B' s S) (ha : p.Accept s.C)
    (hj : p.residual B w ≤ fil p.H s.C a)
    (hle : s.C ≠ ⊤ → (m:ℕ) ≤ weight w S + a) :
    (p.turn s).residual B' (reweight w B.n S m a) =
      s.ctrl p.H a (p.residual B w) := by
  have fit := fit_turn h.fit x ha
  rw [residual, h.factor_turn x ha hj hle, (fit.cuts_mon h.null_turn).quot_mul]
  exact sup_eq_right.mpr s.le_ctrl

lemma turn_of_order (x : Cross B B' s S) (ha : p.Accept s.C)
    (hj : p.residual B w ≤ fil p.H s.C a)
    (hle : s.C ≠ ⊤ → (m:ℕ) ≤ weight w S + a)
    (ord : s.strict p.H ≠ ⊤ →
      s.ctrl p.H a (p.residual B w) ≤ fil (s.strict p.H) Q.m (r+1) →
        p.residual B w ≤ fil p.H P.m (r+1)) :
    (p.turn s).Bound B' F c (reweight w B.n S m a) r where
  fit := fit_turn h.fit x ha
  null := h.null_turn
  divides := by
    rw [h.factor_turn x ha hj hle]
    exact sup_le_sup le_rfl Ideal.mul_le_left
  low hit := by
    rw [h.residual_turn x ha hj hle]
    exact mt (ord hit.proper) (h.low (hit_of_turn h.neat ha hit))

lemma turn (x : Cross B B' s S) (ha : p.Accept s.C)
    (hj : p.residual B w ≤ fil p.H s.C r) :
    (p.turn s).Bound B' F c (reweight w B.n S m r) r :=
  h.turn_of_order x ha hj (h.weight_add ha x.center)
    (fun ne => s.order_le h.neat ha.le hj ne le_rfl)

end Bound

end Problem

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Resolution_Contact
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Resolution.Step.instIsLocalHomAPlaceCoeContinuousMapCarrierCarrierCommRingCatXHomTopCatBaseFRingHomφMove _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Permitted centers and contact

The goal is to obtain a problem which is not Bad, using only Permitted
centers. The gentle mode is used with mark 1 and asks for a transverse
section at the end instead of empty cosupport. In this mode centers
must avoid points with a transverse section.

Simple problems admit a contact section; we allow an exceptional set of
labels for transversality, which will shrink.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

variable {P Q : Place k} {B : Border P} {B' : Border Q}
  {m : ℕ+} {c : ℕ} {gentle : Prop} {F R S : Finset ℕ} {i : ℕ}
  {C : Ideal P.A} {p : Problem P m} {s : Move P Q}

namespace Problem

variable (p)

lemma bad_iff (hn : ¬ gentle) : p.Bad B gentle ↔ p.Hit :=
  ⟨And.left, fun h => ⟨h, fun hg => (hn hg).elim⟩⟩

lemma permitted_iff (hn : ¬ gentle) :
    p.Permitted B gentle C ↔ p.Accept C ∧ p.Shield B C :=
  ⟨fun h => ⟨h.accept, h.shield⟩, fun ⟨a,h⟩ =>
    ⟨a,h,fun ne => (p.bad_iff hn).mpr (a.hit ne)⟩⟩

lemma permits_top : p.Permitted B gentle ⊤ :=
  ⟨p.accepts_top, fun _ ne => (ne rfl).elim, fun ne => (ne rfl).elim⟩

variable {p} {t : P.A}

lemma Accept.topJet (a : p.Accept C) (h : Neat p.H) (hc : Neat C) : p.topJet ≤ C :=
  (accept_jets h hc).mp a

lemma contact_empty (e : p.H = ⊤) : p.Contact B R c :=
  ⟨0, p.topJet.zero_mem, by rw [e, top_sup_eq]; exact meets_top⟩

lemma Simple.contact (hs : p.Simple) (h : Clean p.H c) :
    p.Contact B B.labels c := by
  by_cases ne : p.H = ⊤
  · exact contact_empty ne
  obtain ⟨t, ht, hc⟩ := h.exists_contact m.pos (hs ne)
  exact ⟨t, ht, meets_of_subset B.active_subset hc⟩

lemma Contact.mono (hc : p.Contact B F c) (le : F ⊆ R) : p.Contact B R c :=
  let ⟨t, ht, hm⟩ := hc
  ⟨t, ht, hm.mono le⟩

lemma section_iff {H : Ideal P.A} (h : Fits B F H c) (ne : H ≠ ⊤) :
    Meets B F (H ⊔ van t) (c+1) ↔ t ∉ B.deep H := by
  rw [meets_iff]
  have iffT (T) (ht : T ⊆ B.active) (hd : Disjoint F T) :
      Clean (H ⊔ van t ⊔ B.zone T) (c+1+T.card) ↔
        t ∉ fil (H ⊔ B.zone T) P.m 2 := by
    rw [sup_right_comm, add_right_comm]
    exact (h.meets T hd).section_iff (sup_proper ne (B.zone_proper.mpr ht))
  constructor
  · intro hm
    have ht := Finset.sdiff_subset (s := B.active) (t := F)
    have hd := Finset.disjoint_sdiff (s := F) (t := B.active)
    have e : F ∪ B.active \ F = B.active := Finset.union_sdiff_of_subset (h.active ne)
    rw [Border.deep, ← e, B.zone_union, ← sup_assoc, sup_eq_left.mpr h.le]
    exact (iffT _ ht hd).mp (hm _ ht hd)
  · exact fun hn _ ht hd => (iffT _ ht hd).mpr fun he =>
      hn (fil_mono (sup_le_sup le_rfl (B.zone_mono ht)) le_rfl he)

lemma contact_iff (h : Fits B F p.H c) :
    p.Contact B F c ↔ (p.H ≠ ⊤ → ¬ p.topJet ≤ B.deep p.H) := by
  constructor
  · rintro ⟨t,ht,hm⟩ ne le
    exact (section_iff h ne).mp hm (le ht)
  · intro hn
    by_cases ne : p.H = ⊤
    · exact contact_empty ne
    obtain ⟨t,ht,ht'⟩ := SetLike.not_le_iff_exists.mp (hn ne)
    exact ⟨t,ht,(section_iff h ne).mpr ht'⟩

lemma contact_of_not_bad (h : Fits B F p.H c) (hb : ¬ p.Bad B gentle) :
    p.Contact B F c := by
  refine (contact_iff h).mpr fun ne le => hb ⟨?_, fun _ => le_jets.trans le⟩
  exact (accept_jets h.neat P.neat_m).mpr (le.trans (fil_le
    (sup_le (le_m ne) (le_m (B.zone_proper.mpr le_rfl))) (by decide : 0 < 2)))

lemma Contact.not_bad (hc : p.Contact B F c) (h : Fits B F p.H c)
    (hg : gentle) (hm : m = 1) :
    ¬ p.Bad B gentle := by
  subst m
  exact fun hb => (contact_iff h).mp hc hb.1.proper (hb.2 hg)

lemma Accept.contact_ratio (a : p.Accept s.C) (h : Neat p.H)
    (ht : t ∈ p.topJet) {e : Q.A} (he : van e = s.E) :
    ∃ t' ∈ (p.turn s).topJet, s.φ t = e*t' ∧
      s.strict (p.H ⊔ van t) = (p.turn s).H ⊔ van t' := by
  have hm := a.topJet h s.neat ht
  obtain ⟨t',eq⟩ := s.exists_ratio hm he
  refine ⟨t',s.jets_ratio h a.le a.order m.pos ht he eq,eq,?_⟩
  rw [s.strict_sup a.le (van_le.mpr hm), s.strict_van hm he eq]
  rfl

lemma Contact.turn (hc : p.Contact B R c) (h : Neat p.H)
    (x : Cross B B' s S) (a : p.Accept s.C) :
    (p.turn s).Contact B' R c := by
  obtain ⟨t,ht,hm⟩ := hc
  obtain ⟨e,he⟩ := s.exists_generator
  obtain ⟨t',ht',_,eq⟩ := a.contact_ratio h ht he
  refine ⟨t',ht',?_⟩
  rw [← eq]
  exact x.meets hm (sup_le a.le (van_le.mpr (a.topJet h s.neat ht)))

lemma Contact.remove (hc : p.Contact B (insert i R) c) (h : Fits B F p.H c)
    (le : F ⊆ R) (hb : i ∈ B.active → ¬ p.Bad B gentle) :
    p.Contact B R c := by
  by_cases hi : i ∈ B.active
  · exact (contact_of_not_bad h (hb hi)).mono le
  obtain ⟨t,ht,hm⟩ := hc
  refine ⟨t,ht,hm.mono_active fun j hj => ?_⟩
  obtain ⟨hj,ha⟩ := Finset.mem_inter.mp hj
  exact (Finset.mem_insert.mp hj).resolve_left (by rintro rfl; exact hi ha)

end Problem

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Resolution_Probe
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Resolution.Step.instIsLocalHomAPlaceCoeContinuousMapCarrierCarrierCommRingCatXHomTopCatBaseFRingHomφMove _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Probing a problem

This file and `Axis` implement the Hironaka trick: a similarity
forces equality of orders on the cosupport, at least when dimensions
and marks agree. We isolate the two geometric inputs as `Probes`.

Here we analyze the terminal phase of the probe: testing order
along a wall, in units of the mark. In `Axis` we build up a wall
of sufficiently high order.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

variable {P Q : Place k} {s : Move P Q}
  {H C I T : Ideal P.A} {c n : ℕ}


lemma proper_of_reflects (φ : P.A →+* Q.A) {C' : Ideal Q.A}
    (href : C'.comap φ ≤ C) (ne : C ≠ ⊤) : C' ≠ ⊤ := by
  intro he
  rw [he, Ideal.comap_top] at href
  exact ne (top_unique href)

lemma fil_sup : fil H (H ⊔ T) n = H ⊔ T^n :=
  ((Same.add_left (H := H) (I := T)).symm).pow _

namespace Move

/-- Nonincrease through level n at a center, if the new testing ideal
contracts into the old one. -/
lemma order_le_center (s : Move P Q) (h : Flag H C) (le : H ≤ s.C)
    (hi : I ≤ fil H s.C n)
    {C' : Ideal Q.A} (h' : Flag (s.strict H) C')
    (href : C'.comap s.φ ≤ C)
    (ho : s.ctrl H n I ≤ fil (s.strict H) C' (n+1)) :
    I ≤ fil H C (n+1) := by
  rw [h.detect_order]
  apply le_trans _ href
  apply Ideal.map_le_iff_le_comap.mp
  exact s.map_le_ctrl.trans
    ((s.ctrl_jets_le h.left le hi le_rfl).trans (h'.detect_order.mp ho))

lemma Watch.proper (w : s.Watch H C) (ne : C ≠ ⊤) : s.strict H ⊔ s.E ≠ ⊤ :=
  proper_of_reflects s.φ w.reflects ne

lemma Watch.strict_proper (w : s.Watch H C) (ne : C ≠ ⊤) : s.strict H ≠ ⊤ :=
  proper_of_le le_sup_left (w.proper ne)

lemma Watch.exceptional (w : s.Watch H C) (ne : C ≠ ⊤) (e : C = H ⊔ T) :
    T.map s.φ = s.E := by
  have eq : s.C = H ⊔ T := w.center.trans e
  have ht : T ≤ s.C := le_sup_right.trans eq.ge
  have st : s.strict T = ⊤ := by
    by_contra hn
    apply sup_proper (w.strict_proper ne) hn
    rw [← s.strict_sup (le_sup_left.trans eq.ge) ht, ← eq, s.strict_center]
  rw [s.map_eq ht, st, Ideal.mul_top]

lemma Watch.recover (w : s.Watch H C) (h : Neat H) (ne : C ≠ ⊤)
    (t : Clean T 1) (e : C = H ⊔ T) :
    (s.strict H ⊔ s.E^n).comap s.φ ≤ H ⊔ T^n := by
  obtain ⟨a, rfl⟩ := t.exists_generator
  have le : H ≤ s.C := le_sup_left.trans (w.center.trans e).ge
  have eg : van (s.φ a) = s.E := (map_van ..).symm.trans (w.exceptional ne e)
  induction n with
  | zero => rw [pow_zero, pow_zero, Ideal.one_eq_top, Ideal.one_eq_top, sup_top_eq, sup_top_eq]; exact le_top
  | succ n ih =>
    intro f hf
    have h0 : f ∈ H ⊔ van a := e.le (w.reflects ((Ideal.comap_mono
      (sup_le_sup le_rfl (Ideal.pow_le_self (Nat.succ_ne_zero _)))) hf))
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp h0
    obtain ⟨y,rfl⟩ := mem_van_iff.mp hy
    have hfx : s.φ x ∈ s.strict H := s.map_le_strict (Ideal.mem_map_of_mem _ hx)
    rw [Ideal.mem_comap, map_add, map_mul,
      Ideal.add_mem_iff_right _ (Submodule.mem_sup_left hfx), pow_succ',
      (s.cuts_strict h le).mul_mem_iff eg, ← Ideal.mem_comap] at hf
    obtain ⟨z,hz,b,hb,rfl⟩ := Submodule.mem_sup.mp (ih hf)
    rw [mul_add, ← add_assoc, pow_succ']
    exact Ideal.add_mem _ (Submodule.mem_sup_left (H.add_mem hx (H.mul_mem_left _ hz)))
      (Submodule.mem_sup_right (Ideal.mul_mem_mul (mem_van _) hb))

/-- At this observation point, the order along C drops by
the marking. -/
lemma Watch.drop (w : s.Watch H C) (h : Neat H) (ne : C ≠ ⊤)
    (t : Clean T 1) (e : C = H ⊔ T)
    {m : ℕ} (hi : I ≤ fil H C m) (r : ℕ) :
    s.ctrl H m I ≤ fil (s.strict H) (s.strict H ⊔ s.E) r ↔
    I ≤ fil H C (m+r) := by
  have hi' : I ≤ fil H s.C m := by rwa [w.center]
  have carries := (s.carries_ctrl hi').same
  have cut := (s.cuts_strict h (le_sup_left.trans (w.center.trans e).ge)).pow m
  rw [fil_sup]
  constructor
  · intro hq
    rw [e, fil_sup]
    apply le_trans _ (w.recover h ne t e)
    apply Ideal.map_le_iff_le_comap.mp
    rw [carries.le_iff le_sup_left]
    refine (Ideal.mul_mono le_rfl hq).trans ?_
    rw [pow_add, Ideal.mul_sup]
    exact sup_le_sup Ideal.mul_le_right le_rfl
  · intro ho
    apply cut.cancel_le
    rw [← carries.le_iff le_sup_left, ← pow_add]
    apply (Ideal.map_mono ho).trans
    rw [← w.center, fil, Ideal.map_sup, Ideal.map_pow]
    exact sup_le_sup s.map_le_strict le_rfl

end Move

namespace Similar

variable {B : Border P} {F : Finset ℕ} {i : ℕ} {m : ℕ+} {p q : Problem P m}

/-- At a nonfrozen wall: if the restriction of the wall to one
space is an accepted center, it agrees with the restriction to
the other space. -/
lemma wall_eq (sim : Similar B p q)
    (hp : Fits B F p.H c) (hq : Fits B F q.H c)
    (hi : i ∉ F) (eq : C = p.H ⊔ B.wall i)
    (ne : C ≠ ⊤) (a : p.Accept C) :
    q.Accept C ∧ C = q.H ⊔ B.wall i := by
  subst C
  have old := B.old (proper_of_le le_sup_right ne)
  have wf := hp.wall old hi
  have b := (sim.accept (S := insert i F) ⟨_, wf⟩).mp a
  exact ⟨b, ((hq.wall old hi).clean.eq_of_le wf.clean
    (sup_le b.le le_sup_right) ne).symm⟩

/-- Reading orders in units of the marking by blowing up
repeatedly along a wall. -/
lemma peel (probes : Probes k)
    (sim : Similar B p q)
    (hp : Fits B F p.H c) (hq : Fits B F q.H c)
    (hi : i ∉ F) (eq : C = p.H ⊔ B.wall i) (ne : C ≠ ⊤)
    (r : ℕ) (ho : p.I ≤ fil p.H C ((r+1) * (m : ℕ))) :
    C = q.H ⊔ B.wall i ∧ q.I ≤ fil q.H C ((r+1) * (m : ℕ)) := by
  induction r generalizing P i with
  | zero =>
    rw [zero_add, one_mul] at ho ⊢
    obtain ⟨b,e⟩ := sim.wall_eq hp hq hi eq ne ⟨le_sup_left.trans eq.ge, ho⟩
    exact ⟨e, b.order⟩
  | succ r ih =>
    rw [add_mul, one_mul, add_comm _ (m : ℕ)] at ho ⊢
    have a : p.Accept C :=
      ⟨le_sup_left.trans eq.ge, ho.trans (fil_anti (Nat.le_add_right ..))⟩
    obtain ⟨b,e⟩ := sim.wall_eq hp hq hi eq ne a
    have old := B.old (proper_of_le (le_sup_right.trans eq.ge) ne)
    have wf : Fits B (insert i F) C (c+1) := eq ▸ hp.wall old hi
    obtain ⟨Q,s,w⟩ := probes.watch (B.clean_wall i) eq hp.neat (hp.meets.cuts hi) wf.neat ne
    have center : B.Center (insert i F) s.C := ⟨_, w.center ▸ wf⟩
    obtain ⟨B', x⟩ := center.exists_cross
    have a' := w.center.symm ▸ a
    have b' := w.center.symm ▸ b
    have fresh : B.n ∉ F := fun hn => lt_irrefl _ (B.mem_labels.mp (hp.labels hn))
    obtain ⟨e', hq'⟩ := ih (sim.turn x a')
      (Problem.fit_turn hp x a') (Problem.fit_turn hq x b')
      fresh (by rw [x.new]; rfl) (w.proper ne)
      ((w.drop hp.neat ne (B.clean_wall i) eq a.order _).mpr ho)
    -- Thus the very same observation point works to read q.
    rw [x.new] at e'
    change _ = s.strict q.H ⊔ s.E at e'
    have wq : s.Watch q.H C := ⟨w.center, by rw [← e']; exact w.reflects⟩
    rw [e'] at hq'
    exact ⟨e, (wq.drop hq.neat ne (B.clean_wall i) e b.order _).mp hq'⟩

end Similar

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Resolution_Axis
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Resolution.Step.instIsLocalHomAPlaceCoeContinuousMapCarrierCarrierCommRingCatXHomTopCatBaseFRingHomφMove _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Probing along an axis

We prove invariance of order under similarity, by adding a line
and repeatedly blowing up along the zero point on the axis.
Everything works also starting with a permissible center
instead of the closed point of the germ: order along the
center is invariant too.

Here is the count. Suppose p has order at least r+1, while
q has order at least r, with r at least the mark m.
After N blows there is a wall with p in order at least
N(r+1-m), a multiple of m if N was. Thus q is also in that
order by peeling the wall. This forces q's residual (after
removing a factor of degree N(r-m)) into order at least r+1
if N was chosen large. Working back down, control of derivative
ideals now gives order at least r+1 for q itself.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

variable {P Q : Place k} {B : Border P} {B' : Border Q} {s : Move P Q}
  {L C T I J : Ideal P.A} {F S : Finset ℕ} {c l d n : ℕ}
  {m : ℕ+} {p q : Problem P m}

namespace Axis


namespace Along

lemma accept (a : Along p L T I d n) : p.Accept L :=
  ⟨a.le, a.factor.fil_iff.mpr (Ideal.mul_le_right.trans
    (a.order.trans (fil_anti (Nat.le_add_right ..))))⟩

lemma wall (a : Along p L T I d n) :
    p.I ≤ fil p.H (p.H ⊔ T) (n*d) := by
  rw [fil_sup, a.factor.le_iff le_sup_left]
  exact Ideal.mul_le_left.trans le_sup_right

lemma next (a : Along p L T I d n) (h : Neat p.H) (le : L ≤ s.C)
    (e : T.map s.φ = s.E) :
    Along (p.turn s) (s.strict L) s.E (s.ctrl p.H ((m:ℕ)+d) I) d (n+1) := by
  have lc := a.le.trans le
  refine ⟨s.strict_mono a.le, ?_, s.ctrl_le_fil h lc le a.order⟩
  let I' := s.ctrl p.H ((m:ℕ)+d) I
  change Same (s.strict p.H) (s.ctrl p.H m p.I) (s.E ^ ((n+1)*d) * I')
  have ct : s.Carries p.H 0 (T ^ (n*d)) (s.E ^ (n*d)) := by
    simpa only [Ideal.map_pow, e] using
      (s.carries_map (H := p.H) (I := T ^ (n*d)))
  have ci : s.Carries p.H m I (s.E ^ d * I') := by
    simpa only [Nat.add_sub_cancel_left] using
      (s.carries_ctrl (a.order.trans (fil_mono le_rfl le))).drop (Nat.le_add_right ..)
  have cm := (ct.mul ci).change a.factor.symm Same.refl
  rw [zero_add, ← mul_assoc, ← pow_add, ← Nat.succ_mul] at cm
  rw [cm.ctrl_eq h lc]
  exact Same.add_left.symm

end Along

private lemma terminal (probes : Probes k) (sim : Similar B p q)
    (hp : Fits B F p.H c) (hq : Fits B F q.H c)
    (hc : Neat (L ⊔ T)) (ne : L ⊔ T ≠ ⊤)
    (wall : ∃ i, i ∉ F ∧ T = B.wall i)
    (a : Along p L T I (d+1) n) (b : Along q L T J d n)
    (count : n = ((m:ℕ)+d+1) * (m:ℕ)) :
    J ≤ fil q.H (L ⊔ T) ((m:ℕ)+d+1) := by
  obtain ⟨i, hi, rfl⟩ := wall
  obtain ⟨r, er⟩ : ∃ r, n*(d+1) = (r+1) * (m:ℕ) :=
    ⟨((m:ℕ)+d+1)*d + ((m:ℕ)+d), by rw [count]; ring⟩
  have le := sup_le_sup a.le (le_refl (B.wall i))
  have ho := a.wall
  rw [er] at ho
  have hpq := (sim.peel probes hp hq hi rfl (proper_of_le le ne) r ho).2
  rw [← er, mul_add, mul_one] at hpq
  have ho' := hpq.trans (fil_mono le_rfl le)
  have lc : q.H ≤ L ⊔ B.wall i := b.le.trans le_sup_left
  have hz : Flag q.H (L ⊔ B.wall i) := ⟨hq.neat, hc, lc⟩
  have g := (hq.meets.grade hi lc ne le_sup_right).pow hz (n*d)
  rw [mul_one] at g
  rw [b.factor.fil_iff, g.mul_le_iff hz, Nat.add_sub_cancel_left] at ho'
  refine ho'.trans (fil_anti ?_)
  nth_rw 1 [count]
  exact Nat.le_mul_of_pos_right _ m.pos

private lemma iterate (probes : Probes k) (N : ℕ)
    (sim : Similar B p q)
    (hp : Fits B F p.H c) (hq : Fits B F q.H c)
    (hl : Fits B S L l) (ht : Clean T 1)
    {A : Finset ℕ} (hc : Fits B A (L ⊔ T) (l+1))
    (ne : L ⊔ T ≠ ⊤)
    (wall : 0 < n → ∃ i, i ∉ F ∧ T = B.wall i)
    (a : Along p L T I (d+1) n) (b : Along q L T J d n)
    (count : n + N = ((m:ℕ)+d+1) * (m:ℕ)) :
    J ≤ fil q.H (L ⊔ T) ((m:ℕ)+d+1) := by
  induction N generalizing P n A with
  | zero =>
    rw [add_zero] at count
    exact terminal probes sim hp hq hc.neat ne
      (wall (by rw [count]; exact Nat.mul_pos (Nat.succ_pos _) m.pos)) a b count
  | succ N ih =>
    obtain ⟨Q, s, w⟩ := probes.watch ht rfl hl.neat
      (hl.clean.cuts ht hc.clean) hc.neat ne
    have center : B.Center A s.C := ⟨_, w.center ▸ hc⟩
    obtain ⟨B', x⟩ := center.exists_cross
    have le : L ≤ s.C := le_sup_left.trans w.center.ge
    have ex := w.exceptional ne rfl
    have ap := a.accept.mono le
    have bq := b.accept.mono le
    have hl' := x.fits hl le
    have hq' := Problem.fit_turn hq x bq
    have hc' : Fits B' (insert B.n S) (s.strict L ⊔ s.E) (l+1) := by
      rw [← x.new]
      exact hl'.wall (B'.mem_labels.mpr (by rw [x.next]; exact Nat.lt_succ_self _))
        (fun hn => lt_irrefl _ (B.mem_labels.mp (hl.labels hn)))
    have result := ih (sim.turn x ap)
      (Problem.fit_turn hp x ap) hq' hl' s.clean_E hc' (w.proper ne)
      (fun _ => ⟨B.n, fun hn => lt_irrefl _ (B.mem_labels.mp (hp.labels hn)), x.new.symm⟩)
      (a.next hp.neat le ex) (b.next hq.neat le ex) (by omega)
    exact s.order_le_center ⟨hq.neat, hc.neat, b.le.trans le_sup_left⟩ bq.le
      (b.order.trans (fil_mono le_rfl le))
      ⟨hq'.neat, hc'.neat, (s.strict_mono b.le).trans le_sup_left⟩ w.reflects result

variable {U : Ideal Q.A}

private lemma along_line (line : s.Line U) (le : p.H ≤ C)
    (hi : p.I ≤ fil p.H C ((m:ℕ)+d)) :
    Along (p.turn s) (s.strict C) U (s.ctrl p.H ((m:ℕ)+d) p.I) d 0 := by
  refine ⟨s.strict_mono le, ?_, ?_⟩
  · change Same _ (s.ctrl _ _ _) _
    rw [zero_mul, pow_zero, one_mul, s.ctrl_passive line.passive p.le,
      s.ctrl_passive line.passive p.le]
  · change _ ≤ fil (s.strict p.H) _ _
    rw [s.ctrl_passive line.passive p.le, s.strict_passive line.passive,
      s.strict_passive line.passive, ← map_fil]
    exact Ideal.map_mono hi

private lemma fits_line (line : s.Line U) (x : Cross B B' s ∅)
    (hc : Fits B S C l) :
    Fits B' S (s.strict C ⊔ U) (l+1) := by
  have h := x.fits hc (by rw [line.passive]; exact le_top)
  refine ⟨h.labels, h.le.trans le_sup_left, fun T hd => ?_⟩
  have eq : B'.zone T = (B.zone T).map s.φ := by
    simp only [Border.zone, Finset.sup_eq_iSup, Ideal.map_iSup, x.map_passive line.passive]
  rw [sup_right_comm, eq, s.strict_passive line.passive,
    ← Ideal.map_sup, Nat.add_right_comm l 1]
  exact line.clean (hc.meets T hd)

lemma step (probes : Probes k)
    (sim : Similar B p q)
    (hp : Fits B F p.H c) (hq : Fits B F q.H c)
    (center : B.Center S C) (ne : C ≠ ⊤)
    (ple : p.H ≤ C) (qle : q.H ≤ C)
    (hp' : p.I ≤ fil p.H C ((m:ℕ)+d+1))
    (hq' : q.I ≤ fil q.H C ((m:ℕ)+d)) :
    q.I ≤ fil q.H C ((m:ℕ)+d+1) := by
  obtain ⟨l,hc⟩ := center
  obtain ⟨Q,s,U,line⟩ := probes.line P
  have ctr : B.Center ∅ s.C := line.passive ▸ Border.center_top (Finset.empty_subset _)
  obtain ⟨B', x⟩ := ctr.exists_cross
  have le : C ≤ s.C := line.passive ▸ le_top
  have ap : p.Accept s.C := line.passive ▸ p.accepts_top
  have bq : q.Accept s.C := line.passive ▸ q.accepts_top
  have hc' := fits_line line x hc
  have hq'' := Problem.fit_turn hq x bq
  have ht : Clean U 1 := by
    simpa only [Ideal.map_bot, bot_sup_eq] using line.clean clean_bot
  have ref : (s.strict C ⊔ U).comap s.φ ≤ C := by
    rw [s.strict_passive line.passive]; exact line.reflects C
  have result := iterate (d := d) probes _ (sim.turn x ap)
    (Problem.fit_turn hp x ap) hq'' (x.fits hc le) ht hc' (proper_of_reflects _ ref ne)
    (fun hn => ((Nat.lt_irrefl _) hn).elim)
    (along_line line ple (by rwa [← add_assoc]))
    (along_line line qle hq') (zero_add _)
  exact s.order_le_center ⟨hq.neat,hc.neat,qle⟩ bq.le
    (hq'.trans (fil_mono le_rfl le))
    ⟨hq''.neat,hc'.neat,(s.strict_mono qle).trans le_sup_left⟩ ref result

end Axis

lemma Similar.order_of_probes (probes : Probes k)
    (sim : Similar B p q)
    (hp : Fits B F p.H c) (hq : Fits B F q.H c)
    (center : B.Center S C) (a : p.Accept C)
    (ho : p.I ≤ fil p.H C n) :
    q.I ≤ fil q.H C n := by
  by_cases ne : C = ⊤
  · rw [ne, fil_top_right]; exact le_top
  have b := (sim.accept center).mp a
  rcases le_total n (m:ℕ) with h|h
  · exact b.order.trans (fil_anti h)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction d with
  | zero => exact b.order
  | succ d ih =>
    exact Axis.step probes sim hp hq center ne a.le b.le ho
      (ih (ho.trans (fil_anti (Nat.le_succ _))))

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Resolution_Geom
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Resolution.Step.instIsLocalHomAPlaceCoeContinuousMapCarrierCarrierCommRingCatXHomTopCatBaseFRingHomφMove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Blowup moves

Produce moves from geometric blowups, at any point over
a smooth point where the center is neat.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

open AlgebraicGeometry CategoryTheory Scheme IdealSheafData AffineSpace

variable {X Y : Scheme.{0}} {π : X ⟶ Sp k} {p : Y ⟶ X}
  {I : X.IdealSheafData} {y : Y}

lemma blow_smooth (hx : π.SmoothAt (p y))
    (b : I.IsBlowup p) (fg : FGAt (p y) I.stalk)
    (hc : Neat (P := site hx) (I.stalk (p y))) : (p ≫ π).SmoothAt y := by
  by_cases e : I.stalk (p y) = ⊤
  · exact (passive_smooth b e).comp hx
  obtain ⟨_, hc⟩ := hc
  obtain ⟨z, hz, eq⟩ := hc e
  obtain ⟨_, hw⟩ := hz.exists_chart
  obtain ⟨_, _, hy, _⟩ := substitution b fg (π := π) hw.coord eq
  exact hy.smoothAt

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Resolution_Order
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.Hom.t2Space_an _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.Scheme.pt.complexPlots _root_.AlgebraicGeometry.Scheme.pt.complexTopology _root_.AlgebraicGeometry.Scheme.pt.t2Space _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Resolution.Step.instIsLocalHomAPlaceCoeContinuousMapCarrierCarrierCommRingCatXHomTopCatBaseFRingHomφMove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instNonemptyAmbient
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Order detected by similarity

Complete the Hironaka trick by providing the probes for
places of schemes.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

open AlgebraicGeometry CategoryTheory Scheme IdealSheafData

variable {X Y : Scheme.{0}} {π : X ⟶ Sp k} {f : Y ⟶ X}
  {x : X} {y : Y} {P : Place k}

private lemma extend_ideal (C : Ideal P.A) :
    ∃ I : P.X.IdealSheafData, I.stalk P.x = C := by
  let f : Sp P.A ⟶ P.X := (P.X.ptOs P.x).hom
  have : IsPreimmersion f := inferInstanceAs (IsPreimmersion (P.X.fromSpecStalk P.x))
  let I := (Sp.ideal C).map f
  refine ⟨I, Sp.ideal_injective ?_⟩
  rw [← eval_ptOs, ideal_eval]
  exact comap_map (Sp.ideal C) f

omit [CharZero k] in
private lemma fg_here (hx : π.SmoothAt x) (I : X.IdealSheafData) :
    FGAt x I.stalk := by
  obtain ⟨U,hxU,h⟩ := hx.nhds
  have := LocallyOfFiniteType.isLocallyNoetherian (U.ι ≫ π)
  exact (fgAt_comap_iff I U.ι ⟨x,hxU⟩).mp ((I.comap U.ι).fg.fgAt _)

private lemma principal {R : Type} [CommRing R] {H T : Ideal R} (h : Cuts H T) :
    PrincipalCartier ((H ⊔ T).map (Ideal.Quotient.mk H)) := by
  obtain ⟨a, rfl⟩ := h.exists_generator
  rw [Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq, map_van]
  refine ⟨_, mem_nonZeroDivisors_iff_left.mpr ?_, rfl⟩
  intro b
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.Quotient.eq_zero_iff_mem]
  exact h.cancel_mem rfl

private lemma cuts_bot {R : Type} [CommRing R] {I : Ideal R}
    (h : PrincipalCartier I) : Cuts ⊥ I := by
  obtain ⟨a,ha,rfl⟩ := h
  exact Cuts.of_van (mem_nonZeroDivisors_iff_left.mp ha)

private lemma move_reflects {Q : Place k} (s : Move P Q)
    {H : Ideal P.A} (le : H ≤ s.C)
    (pc : PrincipalCartier (s.C.map (Ideal.Quotient.mk H)))
    (g : Q.A →+* P.A ⧸ H) (e : g.comp s.φ = Ideal.Quotient.mk H) :
    (s.strict H ⊔ s.E).comap s.φ ≤ s.C := by
  have ee : s.E.map g = s.C.map (Ideal.Quotient.mk H) := by
    rw [Move.E, Ideal.map_map, e]
  have eh : (s.strict H).map g = ⊥ := by
    apply (cuts_bot pc).cancel_eq
    rw [← ee, ← Ideal.map_mul, ← s.map_eq le, Ideal.map_map, e, Ideal.map_quotient_self]
    simp
  refine le_trans (Ideal.comap_mono (Ideal.le_comap_map (f := g))) ?_
  rw [Ideal.map_sup, ee, eh, bot_sup_eq, Ideal.comap_comap, e, Ideal.comap_map_mk le]

private lemma support_retract {R : Type} [CommRing R] [IsLocalRing R]
    (q : X.Os x →+* R) [IsLocalHom q]
    (a : Y.pt R) (ea : f.pt a = (X.ptOs x).map q) :
    ∃ h : f a.support = x, a.evalOs.comp (f.mapOs' _ _ h) = q := by
  have h : f a.support = x := by
    rw [← pt.support_pt, ea, pt.support_map, pt.support_ptOs]
  refine ⟨h, (pt.evalOs'_pt f a _ _ rfl h).symm.trans ?_⟩
  apply ptOs_map_injective x
  erw [pt.ptOs_map_evalOs']
  exact ea

private lemma exists_lift {R : Type} [CommRing R] [IsLocalRing R]
    (q : X.Os x →+* R) [IsLocalHom q] {I : X.IdealSheafData} (b : I.IsBlowup f)
    (pc : PrincipalCartier ((I.stalk x).map q)) :
    ∃ (y : Y) (h : f y = x) (g : Y.Os y →+* R), g.comp (f.mapOs' _ _ h) = q := by
  have : (I.comap ((X.ptOs x).map q).hom).IsCartier := by
    rw [← ideal_eval, eval_map, eval_ptOs]
    exact Sp.isCartier_ideal _ pc
  let a : Y.pt R := ⟨b.lift _ this⟩
  obtain ⟨h,e⟩ := support_retract q a (f := f) (pt.ext (b.lift_fac _ this))
  exact ⟨_,h,_,e⟩

private lemma watch (hx : π.SmoothAt x) (H C : Ideal (X.Os x)) (le : H ≤ C)
    (hc : Neat (P := site hx) C) (ne : C ≠ ⊤)
    (pc : PrincipalCartier (C.map (Ideal.Quotient.mk H))) :
    ∃ Q, ∃ s : Move (site hx) Q, s.Watch H C := by
  obtain ⟨I, eq⟩ := extend_ideal (P := site hx) C
  change X.IdealSheafData at I
  change I.stalk x = C at eq
  subst C
  obtain ⟨Y,f,b⟩ := I.exists_isBlowup
  obtain ⟨y,e,g,w⟩ : ∃ (y : Y) (h : f y = x) (g : Y.Os y →+* X.Os x ⧸ H),
      g.comp (f.mapOs' _ _ h) = Ideal.Quotient.mk H := by
    have : Nontrivial (X.Os x ⧸ H) := Ideal.Quotient.nontrivial_iff.mpr (proper_of_le le ne)
    have : IsLocalRing (X.Os x ⧸ H) := .of_surjective' _ Ideal.Quotient.mk_surjective
    have : IsLocalHom (Ideal.Quotient.mk H) := .of_surjective _ Ideal.Quotient.mk_surjective
    exact exists_lift _ b pc
  subst x
  have fg := fg_here hx I
  have hy := blow_smooth hx b fg hc
  let s := blowMove hx hy rfl b fg hc
  exact ⟨_,s,rfl,move_reflects s le pc g w⟩

private lemma line_of_retract (hx : π.SmoothAt x)
    (h : f y = x) (w : Unit → Y.Os y) (hw : f.Coord y w)
    (g : Y.Os y →+* X.Os x) (e : g.comp (f.mapOs' _ _ h) = RingHom.id _)
    (gw : ∀ i, g (w i) = 0) :
    ∃ Q, ∃ s : Move (site hx) Q, ∃ T, s.Line T := by
  subst x
  let Q := site (hw.smoothAt.comp hx)
  let s : Move (site hx) Q := {
    C := ⊤
    neat := neat_top
    φ := f.mapOs y
    scalar := site_scalar ..
    passive := fun _ _ _ _ hz => Hom.Coord.precomp hz hw.smoothAt
    isLocal := fun hh => (hh rfl).elim
    changeCoord := fun hh => (hh rfl).elim }
  refine ⟨Q,s,gen w,rfl,?_,?_⟩
  · intro H c hc
    by_cases ne : H = ⊤
    · rw [ne, Ideal.map_top, top_sup_eq]; exact clean_top
    obtain ⟨z,hz,rfl⟩ := hc ne
    have hzw : Q.Coord (Sum.elim (s.φ ∘ z) w) := hw.comp hz
    erw [map_gen, ← gen_elim]
    simpa only [Nat.card_sum, Nat.card_fin, Nat.card_unique] using hzw.clean
  · intro H
    change Q.A →+* (site hx).A at g
    change g.comp s.φ = RingHom.id _ at e
    refine le_trans (Ideal.comap_mono (Ideal.le_comap_map (f := g))) ?_
    erw [Ideal.map_sup, Ideal.map_map, Ideal.comap_comap, e,
      Ideal.comap_id, Ideal.map_id, map_gen, sup_le_iff]
    refine ⟨le_rfl, gen_le.mpr fun i => ?_⟩
    have : (g ∘ w) i = 0 := gw i
    exact this.symm ▸ H.zero_mem

private lemma line (hx : π.SmoothAt x) :
    ∃ Q, ∃ s : Move (site hx) Q, ∃ T, s.Line T := by
  obtain ⟨a,e,h⟩ := AffineSpace.exists_pt_raw (X.ptOs x) (fun _ : Unit => 0)
  obtain ⟨he,eq⟩ := support_retract (RingHom.id (X.Os x)) a (e.trans (pt.map_id _).symm)
  exact line_of_retract hx he _ (AffineSpace.chart _).coord _ eq h

lemma has_probes : Probes k where
  line P := line P.smooth
  watch {P H C T} _ e _ cut hc ne := by
    subst C
    exact watch P.smooth H _ le_sup_left hc ne (principal cut)

/-- Orders along accepted centers are intrinsic under similarity. -/
lemma Similar.order_iff {B : Border P} {C : Ideal P.A} {F S : Finset ℕ}
    {c : ℕ} {m : ℕ+} {p q : Problem P m}
    (sim : Similar B p q)
    (hp : Fits B F p.H c) (hq : Fits B F q.H c)
    (center : B.Center S C) (a : p.Accept C) (n : ℕ) :
    p.I ≤ fil p.H C n ↔ q.I ≤ fil q.H C n :=
  ⟨sim.order_of_probes has_probes hp hq center a,
    sim.symm.order_of_probes has_probes hq hp center ((sim.accept center).mp a)⟩

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Resolution_Companion
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Resolution.Step.instIsLocalHomAPlaceCoeContinuousMapCarrierCarrierCommRingCatXHomTopCatBaseFRingHomφMove _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The companion problem

At a positive bound r, we create a new problem asking to
lower that bound. The companion tests both the original
ideal at the original marking and the residual ideal at r.
Using intrinsicness of order it is compatible with similarity.
Crucially it is simple, since the residual ideal already has
order at most r on the cosupport.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

variable {P Q : Place k} {B : Border P} {B' : Border Q}
  {m : ℕ+} {c : ℕ} {gentle : Prop} {F R S : Finset ℕ} {i : ℕ}
  {C : Ideal P.A} {p : Problem P m} {s : Move P Q}
  {T : Finset ℕ} {w : ℕ → ℕ}
  {r : ℕ+}

namespace Problem

lemma accept_companion (h : Neat p.H) (hc : Neat C) :
    (p.companion B w r).Accept C ↔
      p.Accept C ∧ p.residual B w ≤ fil p.H C r := by
  constructor
  · intro a
    have le : p.H ≤ C := a.le
    have flag : Flag p.H C := ⟨h,hc,le⟩
    have e : p.I ^ (r:ℕ) ⊔ p.residual B w ^ (m:ℕ) ≤ fil p.H C ((m:ℕ)*r) :=
      le_sup_right.trans a.order
    refine ⟨⟨le,(flag.pow_le_iff r.pos).mp ?_⟩,
      (flag.pow_le_iff m.pos).mp (le_sup_right.trans e)⟩
    rw [mul_comm]
    exact le_sup_left.trans e
  · rintro ⟨a,j⟩
    refine ⟨a.le,sup_le le_fil (sup_le ?_ (power_le_fil j m))⟩
    rw [PNat.mul_coe, Nat.mul_comm]
    exact power_le_fil a.order r

namespace Bound

variable (h : p.Bound B F c w r)
include h

lemma simple_companion : (p.companion B w r).Simple := by
  refine simple_iff.mpr fun a => ⟨a.order, fun lt => ?_⟩
  obtain ⟨hit,j⟩ := (accept_companion h.neat P.neat_m).mp a
  have g : Grade p.H P.m r (p.residual B w) := ⟨j,h.low hit⟩
  exact (g.pow (hit.flag h.neat P.neat_m) m).not_le
    (le_sup_right.trans (le_sup_right.trans lt))

lemma turn_of_companion (x : Cross B B' s S)
    (a : (p.companion B w r).Accept s.C) :
    (p.turn s).Bound B' F c (reweight w B.n S m r) r := by
  obtain ⟨a,j⟩ := (accept_companion h.neat s.neat).mp a
  exact h.turn x a j

lemma turn_companion (x : Cross B B' s S)
    (a : (p.companion B w r).Accept s.C) :
    (p.companion B w r).turn s =
      (p.turn s).companion B' (reweight w B.n S m r) r := by
  obtain ⟨a,j⟩ := (accept_companion h.neat s.neat).mp a
  have carries : s.Carries p.H ((m:ℕ)*r)
      (p.companion B w r).I
      ((p.turn s).I ^ (r:ℕ) ⊔ (p.turn s).residual B' (reweight w B.n S m r) ^ (m:ℕ)) := by
    rw [h.residual_turn x a j (h.weight_add a x.center)]
    have := (s.carries_ctrl a.order).pow r
    rw [Nat.mul_comm] at this
    exact (this.sup ((s.carries_ctrl j).pow m)).change Same.add_left (by rfl)
  exact Problem.ext rfl (carries.ctrl_eq h.neat a.le)

lemma companion_iff {q : Problem P m} (h' : q.Bound B F c w r)
    (sim : Similar B p q) (hc : B.Center S C) :
    (p.companion B w r).Accept C ↔ (q.companion B w r).Accept C := by
  rw [accept_companion h.neat hc.neat, accept_companion h'.neat hc.neat,
    ← sim.accept hc]
  apply and_congr_right
  intro a
  rw [h.residual_order hc a.le,
    h'.residual_order hc ((sim.accept hc).mp a).le,
    sim.order_iff h.fit h'.fit hc a]

lemma similar_companion {q : Problem P m} (h' : q.Bound B F c w r)
    (sim : Similar B p q) :
    Similar B (p.companion B w r) (q.companion B w r) := by
  refine Similar.coinduct (fun {P} B p' q' => ∃ (p q : Problem P m) (w : ℕ → ℕ),
    p' = p.companion B w r ∧ q' = q.companion B w r ∧
    p.Bound B F c w r ∧ q.Bound B F c w r ∧ Similar B p q)
    ⟨_,_,_,rfl,rfl,h,h',sim⟩ ?_
  constructor
  · rintro _ _ _ _ ⟨_,_,_,rfl,rfl,h,h',sim⟩
    exact fun _ _ => h.companion_iff h' sim
  · rintro _ _ _ _ ⟨_,_,_,rfl,rfl,h,h',sim⟩ _ _ s _ x a
    have b := (h.companion_iff h' sim x.center).mp a
    exact ⟨_,_,_,h.turn_companion x a,h'.turn_companion x b,
      h.turn_of_companion x a,h'.turn_of_companion x b,
      sim.turn x ((accept_companion h.neat s.neat).mp a).1⟩

lemma pure_companion {W : Ideal P.A} (hp : p.Pure W)
    (hb : B.Bare) (hit : (p.companion B w r).Hit) :
    (p.companion B w r).Pure W := by
  obtain ⟨a,j⟩ := (accept_companion h.neat P.neat_m).mp hit
  have g : Grade p.H P.m r p.I := by
    rw [← residual_eq (w := w) hb.mon_top]
    exact ⟨j,h.low a⟩
  have ne : p.H ≠ W := by
    intro eq
    apply g.not_le_left
    rw [eq]
    exact hp.accept.sub
  have e : r = m := Subtype.ext (g.unique (hp.grade h.neat ne a P.neat_m P.proper))
  subst r
  have acc := (accept_companion (B := B) (w := w) (r := m) h.neat hp.neat).mpr
    ⟨hp.accept, by rw [residual_eq hb.mon_top]; exact hp.eq.le⟩
  refine ⟨hp.neat, hp.le, le_antisymm acc.order (sup_le (p.companion B w m).le ?_)⟩
  rw [PNat.mul_coe, pow_mul]
  exact (Ideal.pow_right_mono (pow_le_fil.trans hp.eq.ge) m).trans
    (le_sup_left.trans le_sup_right)

lemma permit_of_companion (hr : gentle → 2 ≤ (r:ℕ))
    (hc : Neat C) (ok : (p.companion B w r).Permitted B False C) :
    p.Permitted B gentle C := by
  obtain ⟨a,j⟩ := (accept_companion h.neat hc).mp ok.accept
  refine ⟨a, fun hb ne W hp =>
    ok.shield hb ne W (h.pure_companion hp hb (ok.accept.hit ne)),
    fun ne => ⟨a.hit ne, fun hg => ?_⟩⟩
  exact (le_residual.trans j).trans ((fil_anti (hr hg)).trans
    (fil_mono le_sup_left (le_m ne)))

lemma lower {a : ℕ} (ha : a+1 = (r:ℕ))
    (done : ¬ (p.companion B w r).Bad B False) :
    p.Bound B F c w a :=
  { h with
    low := fun hit g => done
      ⟨(accept_companion h.neat P.neat_m).mpr ⟨hit,by rwa [ha] at g⟩, False.elim⟩ }

end Bound

end Problem

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Resolution_Scene
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.PSpace.compactSpace_absolute _root_.AlgebraicGeometry.SFT.instCompactSpaceCarrierCarrierCommRingCatX _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instNonemptyAmbient
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scenes and steps

A scene is a smooth qc scheme over the ground field
equipped with a border, given by wall ideal sheaves.
A step between scenes is a blowup with a center suited
to the border, appending a new label.
It induces moves between places and preserves dimension.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

open AlgebraicGeometry CategoryTheory Scheme IdealSheafData

variable {X Y : Scene k} {A : Finset ℕ} {C : X.X.IdealSheafData}

namespace Scene

variable (X)

variable {X}

variable {Z : Scheme.{0}} {f : Z ⟶ X.X} {π : Z ⟶ Sp k}

lemma Center.wall (h : X.Center A C)
    (b : C.IsBlowup f) (e : f ≫ X.π = π) [Smooth π] (z : Z) (i : ℕ) :
    (X.newWall A C f i).stalk z =
      (X.border (f z)).after (h.move b e z) A i := by
  rw [newWall, Border.after, show (X.border _).n = X.n from rfl]
  split
  · exact stalk_comap ..
  split
  · rw [stalk_quotBy _ b.isCartier.fg, stalk_comap, stalk_comap]
    rfl
  · exact stalk_comap ..

end Scene

lemma Scene.Center.step (h : X.Center A C) :
    ∃ Y, ∃ s : Step X Y, s.A = A ∧ s.C = C := by
  obtain ⟨Z,f,b⟩ := C.exists_isBlowup
  have := b.smooth h.smoothIdeal
  have := b.proper C.fg
  let move := h.move b rfl
  have wall (z : Z) : (fun i => ((X.newWall A C f i).stalk z :
      Ideal (site ((f ≫ X.π).smoothAt z)).A)) =
      (X.border (f z)).after (move z) A := funext (h.wall b rfl z)
  let Y : Scene k := {
    X := Z, π := f ≫ X.π
    compact := QuasiCompact.compactSpace_of_compactSpace f
    n := X.n + 1, wall := X.newWall A C f
    past := fun z i hi => (h.wall b rfl z i).trans (Border.after_past _ _ _ _ hi)
    clean := fun z T => by
      rw [wall]
      exact Border.after_clean (h (f z)) T }
  exact ⟨Y, ⟨C,A,h,f,rfl,b,rfl,rfl⟩, rfl,rfl⟩

lemma Scene.exists_dim (X : Scene k) : ∃ d, X.DimLE d :=
  let ⟨d,h⟩ := X.π.isLocallyConstant_rdim.range_finite.bddAbove
  ⟨d,fun x => h (Set.mem_range_self x)⟩

namespace Step

variable (s : Step X Y)

lemma cross (y : Y.X) :
    Cross (X.border (s.f y)) (Y.border y) (s.move y) s.A :=
  ⟨s.center (s.f y), s.next,
    funext fun i => (congrArg (fun W : ℕ → Y.X.IdealSheafData => (W i).stalk y)
      s.walls).trans (s.center.wall s.blow s.over y i)⟩

include s

lemma labels : X.labels ⊆ Y.labels := by
  rw [Scene.labels, Scene.labels, s.next]
  exact Finset.range_mono (Nat.le_succ _)

lemma dim {d : ℕ} (h : X.DimLE d) : Y.DimLE d := by
  intro y
  change Y.π.rdim y ≤ d
  rw [← s.over, s.blow.rdim s.center.smoothIdeal y (X.π.smoothAt _)]
  exact h (s.f y)

end Step

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Resolution_Spread
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Spreading ideal families

Ideal families occurring in coherent problems are locally generated
by finite systems of functions. We prove preservation by jets,
and openness of cleanness and of meeting a border.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

open AlgebraicGeometry CategoryTheory Scheme IdealSheafData Filter Topology

variable {X Y : Scene k} {x : X.X}

namespace Spread

variable {I J H : Ideals X} {t : Terms X}
  {ι κ : Type} {c : ℕ}

lemma fgAt (h : Spread x I) : FGAt x I := h

lemma congr (h : Spread x I) (e : ∀ᶠ y in 𝓝 x, I y = J y) : Spread x J :=
  h.fgAt.congr e

lemma eventually_eq (h : Spread x I) (h' : Spread x J) (e : I x = J x) :
    ∀ᶠ y in 𝓝 x, I y = J y :=
  h.fgAt.eventually_eq h' e

lemma eventually_le (h : Spread x I) (h' : Spread x J) (e : I x ≤ J x) :
    ∀ᶠ y in 𝓝 x, I y ≤ J y :=
  h.fgAt.eventually_le h'.fgAt.qcAt e

lemma eventually_mem (h : Spread x I) (ht : X.X.RegAt x t) (hm : t x ∈ I x) :
    ∀ᶠ y in 𝓝 x, t y ∈ I y :=
  h.fgAt.qcAt.eventually_mem ht hm

lemma top : Spread x (fun _ => ⊤) := fgAt_top x

lemma bot : Spread x (fun _ => ⊥) := fgAt_bot x

lemma one : Spread x (fun _ => 1) := by simp only [Ideal.one_eq_top]; exact top

lemma stalk (K : X.X.IdealSheafData) : Spread x K.stalk :=
  K.fg.fgAt x

lemma sup (h : Spread x I) (h' : Spread x J) : Spread x (fun y => I y ⊔ J y) :=
  h.fgAt.sup h'

lemma mul (h : Spread x I) (h' : Spread x J) : Spread x (fun y => I y * J y) :=
  h.fgAt.mul h'

lemma pow (h : Spread x I) (n : ℕ) : Spread x (fun y => I y ^ n) :=
  h.fgAt.pow n

lemma quot (h : Spread x I) (h' : Spread x J) : Spread x (fun y => (I y).quotBy (J y)) :=
  h.fgAt.quotBy h'

lemma pull (s : Step X Y) (y : Y.X) (h : Spread (s.f y) I) :
    Spread y (fun z => (I (s.f z)).map (s.move z).φ) :=
  h.fgAt.comap s.f y

lemma span [Finite ι] (z : ι → Terms X) (hz : ∀ i, X.X.RegAt x (z i)) :
    Spread x (fun y => gen (fun i => z i y)) :=
  fgAt_span hz

lemma principal (ht : X.X.RegAt x t) : Spread x (fun y => van (t y)) :=
  fgAt_span_singleton ht

lemma prod (s : Finset ι) (L : ι → Ideals X) (h : ∀ i, Spread x (L i)) :
    Spread x (fun y => ∏ i ∈ s, L i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact one
  | insert i s hi ih => simp only [Finset.prod_insert hi]; exact (h i).mul ih

lemma finite_sup (s : Finset ι) (L : ι → Ideals X) (h : ∀ i, Spread x (L i)) :
    Spread x (fun y => s.sup (fun i => L i y)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sup_empty]; exact bot
  | insert i s _ ih => simp only [Finset.sup_insert]; exact (h i).sup ih

lemma wall (i : ℕ) : Spread x (fun y => (X.border y).wall i) :=
  stalk (X.wall i)

lemma zone (T : Finset ℕ) : Spread x (fun y => (X.border y).zone T) :=
  finite_sup T _ wall

lemma extend_term (a : (X.place x).A) :
    ∃ t : Terms X, X.X.RegAt x t ∧ t x = a :=
  X.X.exists_regAt a

lemma extend_terms (z : ι → (X.place x).A) :
    ∃ u : ι → Terms X, (∀ i, X.X.RegAt x (u i)) ∧ (fun i => u i x) = z := by
  choose u hu e using fun i => extend_term (z i)
  exact ⟨u,hu,funext e⟩

lemma clean (h : Spread x H) (hc : Clean (H x) c) :
    ∀ᶠ y in 𝓝 x, Clean (H y) c := by
  by_cases ne : H x = ⊤
  · filter_upwards [h.eventually_eq top ne] with y e
    rw [e]; exact clean_top
  obtain ⟨z,hz,eq⟩ := hc ne
  obtain ⟨u,hu,rfl⟩ := extend_terms z
  have hz' : ∀ᶠ y in 𝓝 x, (X.place y).Coord (fun i => u i y) :=
    Hom.Coord.eventually u hz hu
  filter_upwards [hz', h.eventually_eq (span u hu) eq.symm] with y hy e
  rw [e]; exact hy.clean_fin

lemma meets {F : Finset ℕ} (h : Spread x H) (hm : Meets (X.border x) F (H x) c) :
    ∀ᶠ y in 𝓝 x, Meets (X.border y) F (H y) c := by
  have he (T : X.labels.powerset) :
      ∀ᶠ y in 𝓝 x, Disjoint F T.val →
        Clean (H y ⊔ (X.border y).zone T) (c + T.val.card) := by
    by_cases hd : Disjoint F T.val
    · exact ((h.sup (zone T)).clean (hm T hd)).mono fun _ hc _ => hc
    · exact Eventually.of_forall fun _ hd' => (hd hd').elim
  filter_upwards [eventually_all.mpr he] with y hy
  exact meets_iff.mpr fun T ht =>
    hy ⟨T,Finset.mem_powerset.mpr (ht.trans (X.border y).active_subset)⟩

/-! ## Jets -/

section

-- In a chart adapted to H, the derivative ideal is generated using
-- just the coordinate differentials tangent to H.

variable {P : Place k} {σ : Type} [Fintype ι] [Fintype κ]

private lemma chart_deriv {z : ι ⊕ κ → P.A} (hz : P.Chart z) (g : σ → P.A)
    (le : gen (z ∘ Sum.inl) ≤ gen g) :
    D (gen (z ∘ Sum.inl)) (gen g) =
      gen g ⊔ gen (fun i : κ × σ => P.scalar.partDeriv z (.inr i.1) (g i.2)) := by
  classical
  have hf := Place.chart_iff.mp hz
  apply le_antisymm
  · refine D_le le_sup_left fun δ hl a ha => diff_gen le_sup_left (fun j => ?_) ha
    rw [hf.tangent_eq_sum δ]
    refine Ideal.sum_mem _ ?_
    rintro (i|i) _
    · exact Ideal.mul_mem_right _ _ (Submodule.mem_sup_left
        (le (hl (mem_gen (z ∘ Sum.inl) i))))
    · exact Ideal.mul_mem_left _ _ (Submodule.mem_sup_right (mem_gen _ (i,j)))
  · refine sup_le le_D (gen_le.mpr ?_)
    rintro ⟨i,j⟩
    have hl : Logs (P.scalar.partDeriv z (.inr i)) (gen (z ∘ Sum.inl)) := by
      apply logs_gen
      intro t
      simp [hf.partDeriv_coord]
    exact hl.mem_D (mem_gen g j)

end

private lemma deriv_raw (z : ι → Terms X)
    (hz : (X.place x).Chart (fun j => z j x)) (i : ι) (t : Terms X) :
    (X.place x).scalar.partDeriv (fun j => z j x) i (t x) = X.π.derivRaw z i t x := by
  erw [Hom.derivRaw_apply]
  exact ((Place.chart_iff.mp hz).partDeriv_map
    ((Sp k).ptOs (X.π x)).toRingHom (RingHom.id (X.place x).A)
    (g := X.π.mapOs x) (X.place x).scalar_eq (Hom.Chart.formal hz) i (t x)).symm

private lemma deriv_spread [Fintype ι] [Fintype κ]
    (h : Spread x H) (hi : Spread x I) (le : H x ≤ I x)
    {v : ι ⊕ κ → (X.place x).A} (hv : (X.place x).Chart v)
    (e : H x = gen (v ∘ Sum.inl)) :
    Spread x (fun y => D (H y) (I y)) := by
  obtain ⟨z,hz,rfl⟩ := extend_terms v
  have hc : ∀ᶠ y in 𝓝 x, (X.place y).Chart (fun i => z i y) :=
    Hom.Chart.eventually z hv hz
  have eh := h.eventually_eq (span (z ∘ Sum.inl) (fun i => hz (.inl i))) e
  obtain ⟨n,g,hg,eg⟩ := hi.fgAt.exists_span
  change Fin n → Terms X at g
  change ∀ᶠ y in 𝓝 x, I y = gen (fun i => g i y) at eg
  let t (i : κ × Fin n) : Terms X := X.π.derivRaw z (.inr i.1) (g i.2)
  have ht (i) : X.X.RegAt x (t i) :=
    Hom.Chart.regAt_derivRaw z hv hz (hg i.2) _
  refine (hi.sup (span t ht)).congr ?_
  filter_upwards [hc, eh, eg, h.eventually_le hi le] with y hy eh' eg' le'
  change H y = gen ((fun i => z i y) ∘ Sum.inl) at eh'
  rw [eh', eg'] at le' ⊢
  rw [chart_deriv hy _ le']
  exact congrArg (_ ⊔ ·) (congrArg gen (funext fun i => (deriv_raw z hy _ (g i.2)).symm))

lemma derivs (h : Spread x H) (hn : Neat (H x)) (hi : Spread x I) (le : H x ≤ I x) :
    Spread x (fun y => D (H y) (I y)) := by
  by_cases ne : H x = ⊤
  · apply top.congr
    filter_upwards [hi.eventually_eq top (top_unique (ne.ge.trans le))] with y e
    exact (top_unique (e.ge.trans le_D)).symm
  obtain ⟨_,hn⟩ := hn
  obtain ⟨z,hz,e⟩ := hn ne
  obtain ⟨t,ht⟩ := hz.exists_chart
  exact deriv_spread h hi le ht e.symm

lemma jet (h : Spread x H) (hn : Neat (H x)) (hi : Spread x I)
    (le : H x ≤ I x) (n : ℕ) :
    Spread x (fun y => jets (H y) n (I y)) := by
  induction n with
  | zero => exact hi
  | succ n ih =>
    simp only [jets_succ]
    exact h.derivs hn ih (le.trans le_jets)

end Spread

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Resolution_Family
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Families of similar problems

On each scene we work with a family, a collection of local problems
at each point. For validity we require similarity, and only a mild
coherence condition: at every point, some problem of the family
extends in a neighborhood. This makes it easy to enlarge families
when passing to auxiliary problems.

Similarity will ensure the centers we choose only depend on the
family and not on the particular local member used to construct them.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

open AlgebraicGeometry CategoryTheory Scheme IdealSheafData Filter Topology

variable {X Y : Scene k} {x : X.X}
  {m n : ℕ+} {gentle : Prop} {F : Finset ℕ} {c d : ℕ}

namespace Family

variable (L : Family X m)

variable {L}

lemma Nearby.here {p : Sys X m} (h : L.Nearby x p) : L.has x (p x) :=
  Eventually.self_of_nhds (p := fun y => L.has y (p y)) h

lemma Valid.member (h : L.Valid F c) (x : X.X) : ∃ p, L.has x p :=
  let ⟨_,hn,_⟩ := h.localize x
  ⟨_,hn.here⟩

lemma Allows.accept {s : Step X Y} (ok : L.Allows gentle s) {y : Y.X} {p}
    (hp : L.has (s.f y) p) : p.Accept (s.move y).C :=
  (ok _ p hp).accept

lemma Valid.after (v : L.Valid F c) {s : Step X Y} (ok : L.Allows gentle s) :
    (L.after s).Valid F c where
  labels := v.labels.trans s.labels
  fit := by
    rintro y _ ⟨p,hp,rfl⟩
    exact Problem.fit_turn (v.fit hp) (s.cross y) (ok.accept hp)
  similar := by
    rintro y _ _ ⟨p,hp,rfl⟩ ⟨q,hq,rfl⟩
    exact (v.similar hp hq).turn (s.cross y) (ok.accept hp)
  localize y := by
    obtain ⟨p,hp,h⟩ := v.localize (s.f y)
    have he : Spread y (fun z => (s.move z).E) :=
      Spread.pull s y (Spread.stalk s.C)
    have hh : Spread y (fun z => (s.move z).strict (p (s.f z)).H) :=
      (Spread.pull s y h.space).quot he
    refine ⟨fun z => (p (s.f z)).turn (s.move z), ?_,
      hh, (hh.sup (Spread.pull s y h.ideal)).quot (he.pow m)⟩
    exact ((s.f.continuous.tendsto y).eventually hp).mono fun z hz => ⟨_,hz,rfl⟩

/-- Glue local center ideals defined using any member of the family. -/
lemma Valid.step (v : L.Valid F c)
    (J : ∀ x, Problem (X.place x) m → Ideal (X.place x).A) (A : Finset ℕ)
    (intrinsic : ∀ x p q, L.has x p → L.has x q → J x p = J x q)
    (spread : ∀ x (p : Sys X m), L.has x (p x) → RegularSys x p →
      Spread x (fun y => J y (p y)))
    (perm : ∀ x p, L.has x p → (X.border x).Center A (J x p) ∧
      p.Permitted (X.border x) gentle (J x p)) :
    ∃ Y, ∃ s : Step X Y, L.Allows gentle s ∧ s.A = A ∧
      ∀ y p, L.has (s.f y) p → J (s.f y) p = (s.move y).C := by
  choose p hp using v.member
  have h (x) : QCAt x (fun y => J y (p y)) := by
    obtain ⟨q,hq,hr⟩ := v.localize x
    exact ((spread x q hq.here hr).congr
      (Eventually.mono hq fun y hy => intrinsic y _ _ hy (hp y))).fgAt.qcAt
  have hc : X.Center A (ofStalk _ h) := by
    intro x
    erw [stalk_ofStalk]
    exact (perm x _ (hp x)).1
  obtain ⟨Y,s,a,c⟩ := hc.step
  have e (x q) (hq : L.has x q) : J x q = s.C.stalk x := by
    erw [c, stalk_ofStalk]; exact intrinsic x _ _ hq (hp x)
  exact ⟨Y,s,fun x q hq => e x q hq ▸ (perm x q hq).2, a, fun y => e _⟩

end Family

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Resolution_Coefficient
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Resolution.Step.instIsLocalHomAPlaceCoeContinuousMapCarrierCarrierCommRingCatXHomTopCatBaseFRingHomφMove _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Coefficient descent

The lower dimensional problem determined by a section t of maximal
contact. For descent from mark m use the jets of orders j = 0 to m−1
with markings m−j; combine them with common mark m!.

We give a direct differential proof of equivalence. The coefficient
system itself needn't transform exactly as jets. We keep auxiliary
ideals K(j) that do transform exactly; they stay contained in jets,
and are related by a derivation transverse to the section. That is
enough both to test by restriction and to continue.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

variable {P Q : Place k} {B : Border P} {B' : Border Q}
  {m : ℕ+} {c : ℕ} {gentle : Prop} {F R S : Finset ℕ} {i : ℕ}
  {C : Ideal P.A} {p : Problem P m} {s : Move P Q}

lemma big_one : big 1 = 1 := rfl

lemma copies_mul {j : ℕ} (hj : j < m) :
    copies m j * ((m:ℕ)-j) = (big m:ℕ) :=
  Nat.div_mul_cancel (Nat.dvd_factorial (Nat.sub_pos_of_lt hj) (Nat.sub_le ..))

lemma copies_pos {j : ℕ} (hj : j < m) : 0 < copies m j := by
  have := (big m).pos
  rw [← copies_mul hj] at this
  exact Nat.pos_of_mul_pos_right this

namespace Problem

variable {K : ℕ → Ideal P.A} {q : Problem P (big m)} {t : P.A} {j : ℕ}

lemma pow_le_combined (hj : j < m) : K j ^ copies m j ≤ combined m K :=
  Finset.le_sup (f := fun j => K j ^ copies m j) (Finset.mem_range.mpr hj)

lemma combined_le_fil {H : Ideal P.A} (h : Flag H C) :
    combined m K ≤ fil H C (big m) ↔ ∀ j < (m:ℕ), K j ≤ fil H C ((m:ℕ)-j) := by
  simp only [combined, Finset.sup_le_iff, Finset.mem_range]
  exact forall₂_congr fun j hj => by rw [← copies_mul hj, h.pow_le_iff (copies_pos hj)]

lemma combined_one (K : ℕ → Ideal P.A) : combined 1 K = K 0 := by
  simp [combined, copies, big_one]

lemma expands_coeff (h : Clean p.H c)
    (ht : t ∈ p.topJet) (hc : Clean (p.H ⊔ van t) (c+1)) :
    p.Expands (p.coeff (van t)) := by
  refine ⟨⟨h.neat,hc.neat,t,ht,rfl,fun j => jets p.H j p.I,rfl,rfl,fun j _ => le_rfl,?_⟩⟩
  intro ne
  obtain ⟨δ,hl,u⟩ := h.diff_section hc ne
  refine ⟨δ,hl,u.symm ▸ isUnit_one,fun j _ => ⟨le_sup_left, fun _ hx => ?_⟩⟩
  exact Submodule.mem_sup_right (by rw [jets_succ]; exact hl.mem_D hx)

namespace Expansion

variable (e : Expansion p q)
include e

lemma le : p.H ≤ q.H := le_sup_left.trans e.eq.ge

lemma sub_fil (a : p.Accept C) (hj : j < m) :
    e.K j ≤ fil p.H C ((m:ℕ)-j) :=
  (e.sub j hj).trans (jets_le_fil a.order j)

lemma accept (hc : Neat C) : p.Accept C ↔ q.Accept C := by
  constructor
  · intro a
    have le := e.eq.le.trans (sup_le a.le (van_le.mpr (a.topJet e.neat hc e.mem)))
    refine ⟨le,e.formula.le.trans (sup_le le_sup_left
      ((combined_le_fil ⟨e.neat', hc, le⟩).mpr fun j hj => ?_))⟩
    exact (e.sub_fil a hj).trans (fil_mono e.le le_rfl)
  · intro b
    by_cases ne : C = ⊤
    · exact ne ▸ p.accepts_top
    obtain ⟨δ,hl,u,hd⟩ := e.diff (proper_of_le b.le ne)
    have ht := van_le.mp (le_sup_right.trans (e.eq.ge.trans b.le))
    refine ⟨e.le.trans b.le,e.first.ge.trans (test_sequence_of_section hl u ht e.K
      (fun j hj _ hx => (hd j hj).send hx) ?_)⟩
    rw [← e.eq]
    exact (combined_le_fil (b.flag e.neat' hc)).mp
      (le_sup_right.trans (e.formula.ge.trans b.order))

lemma turn (a : p.Accept s.C) : (p.turn s).Expands (q.turn s) := by
  let K' (j : ℕ) := s.ctrl p.H ((m:ℕ)-j) (e.K j)
  have b := (e.accept s.neat).mp a
  have carries : s.Carries q.H (big m) (combined m e.K) (combined m K') := by
    apply Move.Carries.finset_sup
    intro j hj
    rw [Finset.mem_range] at hj
    rw [← copies_mul hj]
    exact ((s.carries_ctrl (e.sub_fil a hj)).mono e.le).pow _
  have carries' : s.Carries q.H (big m) q.I (combined m K') :=
    carries.change (by rw [e.formula]; exact Same.add_left) (by rfl)
  obtain ⟨u,hu⟩ := s.exists_generator
  obtain ⟨t',ht',eq,he⟩ := a.contact_ratio e.neat e.mem hu
  rw [← e.eq] at he
  refine ⟨⟨neat_turn e.neat a, neat_turn e.neat' b, t', ht', he, K', ?_,
    carries'.ctrl_eq e.neat' b.le, ?_, ?_⟩⟩
  · unfold K'
    rw [e.first, Nat.sub_zero]
    rfl
  · intro j hj
    exact (s.ctrl_mono (e.sub j hj)).trans (s.ctrl_jets_le e.neat a.le a.order hj.le)
  · intro ne
    obtain ⟨δ,hl,hδ,hd⟩ := e.diff (s.proper_of_strict ne)
    obtain ⟨δ',hlift⟩ := s.lift hu δ
    have ht : van t' ≠ ⊤ := proper_of_le (le_sup_right.trans he.ge) ne
    refine ⟨δ', hlift.logs_strict hl, hlift.unit hδ eq (van_eq_top.not.mp ht), fun j hj => ?_⟩
    have hi := e.sub_fil a (j := j) (by omega)
    unfold K'
    rw [show (m:ℕ)-j = m-(j+1) + 1 by omega] at hi ⊢
    exact hlift.diffIn e.neat a.le hl hi (e.sub_fil a hj) (hd j hj)

end Expansion

namespace Expands

variable (h : p.Expands q)
include h

lemma accept (hc : Neat C) : p.Accept C ↔ q.Accept C :=
  h.some.accept hc

lemma turn (a : p.Accept s.C) : (p.turn s).Expands (q.turn s) :=
  h.some.turn a

lemma similar : Similar B p q := by
  refine Similar.coinduct (fun _ p q => p.Expands q) h ?_
  exact ⟨fun _ _ _ _ h _ _ hc => h.accept hc.neat, fun _ _ _ _ h _ _ _ _ _ a => h.turn a⟩

lemma ideal_one (hm : m = 1) : q.I = p.I := by
  subst m
  obtain ⟨e⟩ := h
  rw [e.formula, combined_one, e.first, e.eq]
  exact sup_eq_right.mpr (sup_le p.le (van_le.mpr e.mem))

lemma pure {W : Ideal P.A} (hp : p.Pure W) : q.Pure W := by
  have a := (h.accept hp.neat).mp hp.accept
  refine ⟨hp.neat, a.le, le_antisymm a.order (sup_le q.le ?_)⟩
  obtain ⟨e⟩ := h
  rw [e.formula, ← copies_mul m.pos, Nat.sub_zero, pow_mul']
  refine le_trans ?_ ((pow_le_combined m.pos).trans le_sup_right)
  rw [e.first, hp.eq]
  exact Ideal.pow_right_mono pow_le_fil _

lemma permit (hn : ¬ gentle) (hc : Neat C)
    (ok : q.Permitted B gentle C) : p.Permitted B gentle C :=
  (p.permitted_iff hn).mpr
    ⟨(h.accept hc).mpr ok.accept, fun hb ne W hp => ok.shield hb ne W (h.pure hp)⟩

lemma not_bad (hn : ¬ gentle) (hq : ¬ q.Bad B gentle) : ¬ p.Bad B gentle :=
  fun hp => hq ((q.bad_iff hn).mpr ((h.accept P.neat_m).mp hp.1))

end Expands

end Problem

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Resolution_Wall
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Resolution.Step.instIsLocalHomAPlaceCoeContinuousMapCarrierCarrierCommRingCatXHomTopCatBaseFRingHomφMove _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Clearing a wall

To upgrade a contact across an old border label, cut by
that wall (adding its marked power), then descend the cut
problem via coefficient expansion.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

variable {P Q : Place k} {B : Border P} {B' : Border Q}
  {m : ℕ+} {c : ℕ} {gentle : Prop} {F R S : Finset ℕ} {i : ℕ}
  {C : Ideal P.A} {p : Problem P m} {s : Move P Q}

namespace Problem

lemma accept_cut (hc : Neat C) :
    (p.cut B i).Accept C ↔ p.Accept C ∧ B.wall i ≤ C := by
  constructor
  · intro a
    refine ⟨⟨a.le, le_sup_left.trans a.order⟩, ?_⟩
    by_cases e : C = ⊤
    · rw [e]; exact le_top
    exact fun _ hx => (hc.isPrime e).mem_of_pow_mem m
      (a.sub (Submodule.mem_sup_right (Ideal.pow_mem_pow hx m)))
  · rintro ⟨a,h⟩
    exact ⟨a.le, sup_le a.order ((Ideal.pow_right_mono h _).trans pow_le_fil)⟩

lemma turn_cut (h : Neat p.H) (x : Cross B B' s S)
    (a : (p.cut B i).Accept s.C) :
    (p.cut B i).turn s = (p.turn s).cut B' i := by
  obtain ⟨ha,hi⟩ := (accept_cut s.neat).mp a
  have carries : s.Carries p.H m (p.cut B i).I ((p.turn s).cut B' i).I := by
    apply (s.carries_ctrl ha.order).sup
    rw [x.strict_of_le hi]
    simpa only [mul_one] using (s.carries_strict (H := p.H) hi).pow m
  exact Problem.ext rfl ((carries.ctrl_eq h a.le).trans
    (sup_eq_right.mpr ((p.turn s).cut B' i).le))

lemma similar_cut {p' : Problem P m}
    (h : Neat p.H) (h' : Neat p'.H) (sim : Similar B p p') :
    Similar B (p.cut B i) (p'.cut B i) := by
  refine Similar.coinduct (fun B q q' => ∃ p p', q = cut p B i ∧ q' = cut p' B i ∧
    Neat p.H ∧ Neat p'.H ∧ Similar B p p') ⟨_,_,rfl,rfl,h,h',sim⟩ ?_
  constructor
  · rintro _ _ _ _ ⟨p,p',rfl,rfl,_,_,s⟩ _ _ hc
    rw [accept_cut hc.neat, accept_cut hc.neat, s.accept hc]
  · rintro _ _ _ _ ⟨p,p',rfl,rfl,h,h',sim⟩ _ _ s _ x a
    obtain ⟨ha,hi⟩ := (accept_cut s.neat).mp a
    have b := (sim.accept x.center).mp ha
    exact ⟨_,_,turn_cut h x a,turn_cut h' x ((accept_cut s.neat).mpr ⟨b,hi⟩),
      neat_turn h ha, neat_turn h' b, sim.turn x ha⟩

lemma wall_coeff (h : Fits B F p.H c) (hi : i ∉ F) :
    p.Wall B i (p.wallCoeff B i) := by
  refine ⟨rfl,?_⟩
  obtain ⟨t,e⟩ := (B.clean_wall i).exists_generator
  have hc : Clean ((p.cut B i).H ⊔ van t) (c+1) := by
    rw [e]; exact h.meets.clean_wall hi
  rw [wallCoeff, ← e]
  apply expands_coeff (p := p.cut B i) h.clean _ hc
  apply h.clean.mem_jets_of_pow hc (p.cut B i).le
  apply Submodule.mem_sup_right
  exact Ideal.pow_mem_pow (van_le.mp e.le) m

namespace Wall

variable {q : Problem P (big m)} (h : p.Wall B i q)
include h

lemma neat : Neat p.H := h.expands.some.neat

lemma similar {p' : Problem P m} {q' : Problem P (big m)}
    (h' : p'.Wall B i q') (sim : Similar B p p') :
    Similar B q q' :=
  (h.expands.similar.symm.trans (similar_cut h.neat h'.neat sim)).trans h'.expands.similar

lemma accept (hc : Neat C) :
    q.Accept C ↔ p.Accept C ∧ B.wall i ≤ C := by
  rw [← h.expands.accept hc, accept_cut hc]

lemma hit : q.Hit ↔ p.Hit ∧ i ∈ B.active := by
  rw [Hit, h.accept P.neat_m, le_m_iff, B.mem_active]

lemma turn (x : Cross B B' s S) (a : q.Accept s.C) :
    (p.turn s).Wall B' i (q.turn s) := by
  constructor
  · obtain ⟨b,hi⟩ := (h.accept s.neat).mp a
    change s.strict q.H = s.strict p.H ⊔ _
    rw [h.space, s.strict_sup b.le hi, x.strict_of_le hi]
  · have b := (h.expands.accept s.neat).mpr a
    rw [← turn_cut h.neat x b]
    exact h.expands.turn b

lemma deep_iff (hi : i ∈ B.active) (hm : m = 1) :
    q.I ≤ B.deep q.H ↔ p.I ≤ B.deep p.H := by
  rw [h.expands.ideal_one hm, Border.deep, h.space,
    sup_assoc, sup_eq_right.mpr (B.le_zone hi)]
  exact sup_le_iff.trans (and_iff_left ((Ideal.pow_le_self m.ne_zero).trans
    ((B.le_zone hi).trans (le_sup_right.trans le_sup_left))))

lemma bad (hm : gentle → m = 1) :
    q.Bad B gentle ↔ p.Bad B gentle ∧ i ∈ B.active := by
  rw [Bad, h.hit]
  exact ⟨fun ⟨⟨a,hi⟩,d⟩ => ⟨⟨a, fun hg => (h.deep_iff hi (hm hg)).mp (d hg)⟩,hi⟩,
    fun ⟨⟨a,d⟩,hi⟩ => ⟨⟨a,hi⟩, fun hg => (h.deep_iff hi (hm hg)).mpr (d hg)⟩⟩

lemma permit (hm : gentle → m = 1) (hc : Neat C)
    (ok : q.Permitted B gentle C) : p.Permitted B gentle C := by
  obtain ⟨a,hi⟩ := (h.accept hc).mp ok.accept
  exact ⟨a, fun hb ne => (proper_of_le hi ne (hb i)).elim,
    fun ne => ((h.bad hm).mp (ok.bad ne)).1⟩

end Wall

end Problem

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Resolution_Simple
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Solving a simple family

Inductively suppose we can solve all families in codimension c+1.
On this basis we solve a simple family in codimension c.

With full contact, descend directly to coefficient problems,
solving simultaneously for all choices. To achieve full contact,
count the number of nonfrozen labels we exclude from the
transversality requirement. To exclude one fewer, solve a
wall-coefficient problem for such a label: afterwards we are good
wherever it is active, so the exclusion is no longer needed.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

open AlgebraicGeometry CategoryTheory Scheme IdealSheafData Filter Topology

variable {X Y : Scene k} {x : X.X}
  {m n : ℕ+} {gentle : Prop} {F : Finset ℕ} {c d : ℕ}

lemma RegularSys.coeff {p : Sys X m} {V : Ideals X}
    (h : RegularSys x p) (hn : Neat (p x).H) (hv : Spread x V) :
    RegularSys x (fun y => (p y).coeff (V y)) := by
  have left := h.space.sup hv
  exact ⟨left, left.sup (Spread.finite_sup (Finset.range m)
    (fun j y => jets (p y).H j (p y).I ^ copies m j)
    (fun j => (h.space.jet hn h.ideal (p x).le j).pow _))⟩

namespace Family

variable {L : Family X m} {R : Finset ℕ}

lemma Valid.has_coeff (v : L.Valid F c) {p} (hp : L.has x p)
    {t} (ht : t ∈ p.topJet)
    (hm : Meets (X.border x) F (p.H ⊔ van t) (c+1)) :
    (L.descent F c).has x (p.coeff (van t)) :=
  ⟨⟨v.labels, (v.fit hp).le.trans le_sup_left, hm⟩, p, hp,
    Problem.expands_coeff (v.fit hp).clean ht hm.clean⟩

lemma Valid.descent (v : L.Valid F c) (h : L.Contact F c) :
    (L.descent F c).Valid F (c+1) where
  labels := v.labels
  fit h := h.1
  similar := by
    rintro x _ _ ⟨_,_,hp,e⟩ ⟨_,_,hp',e'⟩
    exact e.similar.symm.trans ((v.similar hp hp').trans e'.similar)
  localize x := by
    obtain ⟨p,nh,reg⟩ := v.localize x
    have hn := (v.fit nh.here).neat
    obtain ⟨t,ht,hm⟩ := h x _ nh.here
    obtain ⟨t,rt,rfl⟩ := Spread.extend_term t
    have rv := Spread.principal (x := x) (t := t) rt
    have jets : Spread x (fun y => (p y).topJet) :=
      reg.space.jet hn reg.ideal (p x).le _
    refine ⟨_, ?_, reg.coeff hn rv⟩
    filter_upwards [nh,jets.eventually_mem rt ht,(reg.space.sup rv).meets hm] with y hy hy' hy''
    exact v.has_coeff hy hy' hy''

lemma Solved.of_expands {K : Family X (big m)}
    (solve : K.Solved gentle) (hn : ¬ gentle)
    (rel : ∀ x p, L.has x p → ∃ q, K.has x q ∧ p.Expands q) :
    L.Solved gentle := by
  induction solve with
  | finish done =>
    refine .finish (fun x p hp => ?_)
    obtain ⟨q,hq,h⟩ := rel x p hp
    exact h.not_bad hn (done x q hq)
  | step s ok _ ih =>
    have ok' : L.Allows gentle s := by
      intro x p hp
      obtain ⟨q,hq,h⟩ := rel x p hp
      exact h.permit hn (s.center x).neat (ok x q hq)
    refine .step s ok' (ih ?_)
    rintro y _ ⟨p,hp,rfl⟩
    obtain ⟨q,hq,h⟩ := rel _ p hp
    exact ⟨_,⟨q,hq,rfl⟩,h.turn (ok'.accept hp)⟩

lemma full_contact (ind : Goal k d (c+1))
    (dim : X.DimLE d) (v : L.Valid F c) (hm : gentle → m = 1)
    (h : L.Contact F c) : L.Solved gentle := by
  by_cases hg : gentle
  · exact .finish (fun x p hp => (h x p hp).not_bad (v.fit hp) hg (hm hg))
  · have solv := ind (gentle := gentle) dim (v.descent h) fun hh => (hg hh).elim
    refine Solved.of_expands solv hg (fun x p hp => ?_)
    obtain ⟨t,ht,meet⟩ := h x p hp
    exact ⟨_, v.has_coeff hp ht meet, Problem.expands_coeff (v.fit hp).clean ht meet.clean⟩

variable {i : ℕ}

lemma Valid.wall (v : L.Valid F c) (old : i ∈ X.labels) (hi : i ∉ F) :
    (L.wall i).Valid (insert i F) (c+1) where
  labels := Finset.insert_subset old v.labels
  fit := by
    rintro x q ⟨p,hp,h⟩
    rw [h.space]
    exact (v.fit hp).wall old hi
  similar := by
    rintro x _ _ ⟨_,hp,h⟩ ⟨_,hp',h'⟩
    exact h.similar h' (v.similar hp hp')
  localize x := by
    obtain ⟨p,nh,reg⟩ := v.localize x
    have rw : Spread x (fun y => (X.border y).wall i) := Spread.wall i
    have rc : RegularSys x (fun y => (p y).cut (X.border y) i) :=
      ⟨reg.space, reg.ideal.sup (rw.pow m)⟩
    refine ⟨fun y => (p y).wallCoeff (X.border y) i, ?_,
      rc.coeff (v.fit nh.here).neat rw⟩
    filter_upwards [nh] with y hy
    exact ⟨_,hy,Problem.wall_coeff (v.fit hy) hi⟩

lemma Contact.after (h : L.Contact R c) (v : L.Valid F c)
    {s : Step X Y} (ok : L.Allows gentle s) :
    (L.after s).Contact R c := by
  rintro y _ ⟨p,hp,rfl⟩
  exact (h _ p hp).turn (v.fit hp).neat (s.cross y) (ok.accept hp)

lemma Solved.of_wall {K : Family X (big m)} (solve : K.Solved gentle)
    (dim : X.DimLE d) (v : L.Valid F c) (hm : gentle → m = 1)
    (le : F ⊆ R) (old : R ⊆ X.labels)
    (h : L.Contact (insert i R) c)
    (rel : ∀ x p, L.has x p → ∃ q, K.has x q ∧ p.Wall (X.border x) i q)
    (cont : ∀ {X : Scene k} {L : Family X m}, X.DimLE d → L.Valid F c →
      R ⊆ X.labels → L.Contact R c → L.Solved gentle) :
    L.Solved gentle := by
  induction solve with
  | finish done =>
    refine cont dim v old (fun x p hp => ?_)
    obtain ⟨q,hq,w⟩ := rel x p hp
    exact (h x p hp).remove (v.fit hp) le
      (fun hi bad => done x q hq ((w.bad hm).mpr ⟨bad,hi⟩))
  | step s ok _ ih =>
    have ok' : L.Allows gentle s := by
      intro x p hp
      obtain ⟨q,hq,w⟩ := rel x p hp
      exact w.permit hm (s.center x).neat (ok x q hq)
    refine .step s ok' (ih (s.dim dim) (v.after ok') (old.trans s.labels)
      (h.after v ok') ?_)
    rintro y _ ⟨p,hp,rfl⟩
    obtain ⟨q,hq,w⟩ := rel _ p hp
    exact ⟨_,⟨q,hq,rfl⟩,w.turn (s.cross y) (ok.accept hq)⟩

lemma solve_contact (ind : Goal k d (c+1))
    (dim : X.DimLE d) (v : L.Valid F c) (hm : gentle → m = 1)
    (le : F ⊆ R) (old : R ⊆ X.labels)
    (h : L.Contact R c) : L.Solved gentle := by
  induction R using Finset.strongInductionOn generalizing X with
  | _ R ih =>
    by_cases hr : R ⊆ F
    · exact full_contact ind dim v hm (hr.antisymm le ▸ h)
    obtain ⟨i,hi,hf⟩ := Finset.not_subset.mp hr
    have le' : F ⊆ R.erase i := fun j hj =>
      Finset.mem_erase.mpr ⟨by rintro rfl; exact hf hj, le hj⟩
    have solv := ind (gentle := gentle) dim (v.wall (old hi) hf)
      (fun hg => by rw [hm hg, big_one])
    rw [← Finset.insert_erase hi] at h
    refine Solved.of_wall solv dim v hm le' ((R.erase_subset i).trans old) h ?_
      (fun dim v => ih _ (Finset.erase_ssubset hi) dim v le')
    intro x p hp
    have w := Problem.wall_coeff (v.fit hp) hf
    exact ⟨_, ⟨_,hp,w⟩, w⟩

lemma solve_simple (ind : Goal k d (c+1))
    (dim : X.DimLE d) (v : L.Valid F c) (hm : gentle → m = 1)
    (h : L.Simple) : L.Solved gentle :=
  solve_contact ind dim v hm v.labels le_rfl
    (fun x p hp => (h x p hp).contact (v.fit hp).clean)

end Family

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Resolution_Strip
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Resolution.Step.instIsLocalHomAPlaceCoeContinuousMapCarrierCarrierCommRingCatXHomTopCatBaseFRingHomφMove _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Endgame for bounded problems

If a set T of nonfrozen labels has weight at least m,
its stratum within the subspace H is an intrinsic permissible center.
At final bound zero, we can strip away such strata until there are none.
In gentle mode we use final bound one; T may be taken of size one and
the move along a codimension one stratum preserves linear terms.
This file gives the local calculus for these steps.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

variable {P Q : Place k} {B : Border P} {B' : Border Q}
  {m : ℕ+} {c : ℕ} {gentle : Prop} {F R S : Finset ℕ} {i : ℕ}
  {C : Ideal P.A} {p : Problem P m} {s : Move P Q}
  {T : Finset ℕ} {w : ℕ → ℕ}

namespace Move

/-- A move along a codimension one subspace within H
remains immersive on linear coordinates. -/
lemma reflects_linear (s : Move P Q) {H I : Ideal P.A}
    (h : Clean H c) (hc : Clean s.C (c+1)) (le : H ≤ s.C)
    (ne : s.strict H ≠ ⊤)
    (hi : I.map s.φ ≤ fil (s.strict H) Q.m 2) :
    I ≤ fil H P.m 2 := by
  by_cases hs : s.C = ⊤
  · rw [s.strict_passive hs] at ne hi
    exact s.order_le_passive hs h.neat ne hi
  have hs' := s.clean_strict h le
  have nh := proper_of_le le hs
  intro x hx
  have hx' := hi (Ideal.mem_map_of_mem s.φ hx)
  by_contra sharp
  have hlin := (h.section_iff nh).mpr sharp
  have hvan : Clean (van x) 1 := by
    have := (clean_bot.section_iff bot_ne_top).mpr
      (fun hyp => sharp (fil_mono bot_le le_rfl hyp))
    rwa [bot_sup_eq] at this
  have : x ∈ fil s.C P.m 2 := by
    by_contra dn
    have := (s.transverse hc le h hvan hlin ((hc.section_iff hs).mpr dn)).1
    rw [map_van] at this
    exact (hs'.section_iff ne).mp this hx'
  have := s.isLocal hs
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp ‹x ∈ fil s.C P.m 2›
  have hsY : y ∉ fil H P.m 2 := fun e => sharp (Ideal.add_mem _ e (pow_le_fil hz))
  have hz' : s.φ z ∈ fil (s.strict H) Q.m 2 := by
    have := Ideal.mem_map_of_mem s.φ hz
    rw [Ideal.map_pow] at this
    exact pow_le_fil (Ideal.pow_right_mono (IsLocalRing.map_maximalIdeal_le _) 2 this)
  rw [map_add, Ideal.add_mem_iff_left _ hz'] at hx'
  have e := ((h.section_iff nh).mpr hsY).eq_of_le hc (sup_le le (van_le.mpr hy)) hs
  apply (s.grade_E hs h.neat le ne).not_le
  rw [E, ← e, Ideal.map_sup, map_van]
  exact sup_le (s.map_le_strict.trans le_fil) (van_le.mpr hx')

end Move

lemma stop_one (h : gentle) : stop gentle = 1 := ite_eq_left h
lemma stop_zero (h : ¬ gentle) : stop gentle = 0 := ite_eq_right h
lemma stop_le : stop gentle ≤ 1 := by unfold stop; split <;> decide

lemma Heavy.exists_pos (h : Heavy m F w T) : ∃ i ∈ T, 0 < w i :=
  exists_pos_of_weight (m.pos.trans_le h.weight_ge)

lemma Heavy.union_ge (h : Heavy m F w T) : (m:ℕ) ≤ weight w (F ∪ T) :=
  h.weight_ge.trans (weight_mono w Finset.subset_union_right)

namespace Problem

lemma stratum_proper : p.stratum B T ≠ ⊤ ↔ p.H ≠ ⊤ ∧ T ⊆ B.active := by
  rw [← B.zone_proper, ← le_m_iff, ← le_m_iff, ← le_m_iff]
  exact sup_le_iff

variable {r t : ℕ}

namespace Bound

section

variable (h : p.Bound B F c w r) (heavy : Heavy m F w T) (labels : T ⊆ B.labels)
include h heavy labels

lemma stratum_fit : Fits B (F ∪ T) (p.stratum B T) (c+T.card) :=
  h.fit.zone labels heavy.disjoint

lemma stratum_center : B.Center (F ∪ T) (p.stratum B T) :=
  ⟨_,h.stratum_fit heavy labels⟩

lemma stratum_accept : p.Accept (p.stratum B T) := by
  refine ⟨le_sup_left, (h.order_iff (h.stratum_center heavy labels) le_sup_left _).mpr ?_⟩
  rw [Nat.sub_eq_zero_of_le heavy.union_ge, fil_zero]
  exact le_top

lemma stratum_le {q : Problem P m} (sim : Similar B p q) :
    q.stratum B T ≤ p.stratum B T :=
  sup_le ((sim.accept (h.stratum_center heavy labels)).mp (h.stratum_accept heavy labels)).le
    le_sup_right

lemma stratum_eq {q : Problem P m} (sim : Similar B p q) (h' : q.Bound B F c w r) :
    p.stratum B T = q.stratum B T :=
  le_antisymm (h'.stratum_le heavy labels sim.symm) (h.stratum_le heavy labels sim)

lemma stratum_permit : p.Permitted B gentle (p.stratum B T) := by
  have a := h.stratum_accept heavy labels
  obtain ⟨i,hi,pos⟩ := heavy.exists_pos
  refine ⟨a, fun hb ne =>
    (B.mem_active.mp ((stratum_proper.mp ne).2 hi) (hb i)).elim,
    fun ne => ⟨a.hit ne, fun _ => ?_⟩⟩
  exact h.divides.trans ((sup_le_sup le_rfl ((B.mon_le_wall (labels hi) pos).trans
    (B.le_zone ((stratum_proper.mp ne).2 hi)))).trans le_fil)

end

lemma strip (h : p.Bound B F c w (stop gentle))
    (heavy : Heavy m F w T) (card : gentle → T.card = 1)
    (x : Cross B B' s (F ∪ T)) (e : p.stratum B T = s.C) :
    (p.turn s).Bound B' F c (reweight w B.n (F ∪ T) m 0) (stop gentle) := by
  have labels : T ⊆ B.labels := Finset.subset_union_right.trans x.center.labels
  have a := e ▸ h.stratum_accept heavy labels
  by_cases hg : gentle
  · rw [stop_one hg] at h ⊢
    have hc := (h.stratum_fit heavy labels).clean
    rw [card hg, e] at hc
    refine h.turn_of_order x a (by rw [fil_zero]; exact le_top)
      (fun _ => heavy.union_ge) ?_
    exact fun ne hi => s.reflects_linear h.fit.clean hc a.le ne (s.map_le_ctrl.trans hi)
  · rw [stop_zero hg] at h ⊢
    exact h.turn x a (by rw [fil_zero]; exact le_top)

end Bound

/-! ## Termination measure for stripping -/

lemma Bound.simple_terminal (h : p.Bound B F c w (stop gentle))
    (cold : ∀ T, ¬ p.Hot B F w 0 T) : p.Simple := by
  intro ne ord
  have e : weight w (B.active \ F) = weight w B.active := by
    have hw := weight_union w (Finset.disjoint_sdiff (s := F) (t := B.active))
    rw [Finset.union_sdiff_of_subset (h.fit.active ne),
      weight_zero_iff.mpr h.null, zero_add] at hw
    exact hw.symm
  have lt : weight w B.active < m := by
    rw [← e]
    exact not_le.mp fun hw => cold _ ⟨⟨Finset.disjoint_sdiff, hw⟩, fun _ _ => Nat.zero_le _,
      stratum_proper.mpr ⟨ne,Finset.sdiff_subset⟩⟩
  have hit : p.Hit := ⟨le_m ne, ord.trans (fil_anti (Nat.le_succ _))⟩
  apply h.low hit
  refine (h.residual_order B.center_max hit.le _).mpr (ord.trans (fil_anti ?_))
  have : stop gentle ≤ 1 := stop_le
  omega

namespace Hot

lemma active (h : p.Hot B F w t T) : T ⊆ B.active := (stratum_proper.mp h.proper).2

lemma labels (h : p.Hot B F w t T) : T ⊆ B.labels :=
  h.active.trans B.active_subset

lemma bound (h : p.Hot B F w t T) : t ≤ B.labels.sup w :=
  let ⟨i,hi,_⟩ := h.heavy.exists_pos
  (h.ge i hi).trans (Finset.le_sup (h.labels hi))

lemma select (hw : NullWeights w F)
    (hex : ∃ T, p.Hot B F w t T)
    (cold : ∀ T, ¬ p.Hot B F w (t+1) T) :
    ∃ T, p.Hot B F w t T ∧ (m = 1 → T.card = 1) ∧
      weight w (F ∪ T) - m < t := by
  obtain ⟨T,h,hmin⟩ := wellFounded_lt.has_min {T | p.Hot B F w t T} hex
  change p.Hot B F w t T at h
  have min (R) (hr : R ⊂ T) : weight w R < m :=
    not_le.mp fun high => hmin R (show p.Hot B F w t R from
      ⟨⟨h.heavy.disjoint.mono_right hr.1, high⟩,
        fun i hi => h.ge i (hr.1 hi),
        stratum_proper.mpr ⟨(stratum_proper.mp h.proper).1, hr.1.trans h.active⟩⟩) hr
  refine ⟨T,h,fun e => ?_,?_⟩
  · obtain ⟨i,hi,pos⟩ := h.heavy.exists_pos
    suffices {i} = T by rw [← this]; exact Finset.card_singleton _
    by_contra hn
    have := min {i} (lt_of_le_of_ne (Finset.singleton_subset_iff.mpr hi) hn)
    rw [weight, Finset.sum_singleton, e] at this
    exact not_lt_of_ge pos this
  · obtain ⟨i,hi,lo⟩ : ∃ i ∈ T, w i ≤ t := by
      by_contra! dn
      exact cold T { h with ge := dn }
    rw [weight_union w h.heavy.disjoint, weight_zero_iff.mpr hw, zero_add]
    have := min _ (Finset.erase_ssubset hi)
    have := h.heavy.weight_ge
    have e : weight w (T.erase i) + w i = weight w T := T.sum_erase_add w hi
    omega

lemma of_strip (x : Cross B B' s (F ∪ T))
    (e : p.stratum B T = s.C)
    (lo : weight w (F ∪ T) - m < t)
    (h : (p.turn s).Hot B' F (reweight w B.n (F ∪ T) m 0) t R) :
    p.Hot B F w t R ∧ R ≠ T := by
  have fresh : B.n ∉ R := by
    intro hm
    have := h.ge B.n hm
    rw [reweight_new, add_zero] at this
    exact not_le_of_gt lo this
  have old (i) (hi : i ∈ R) : i ≠ B.n := fun eq => fresh (eq ▸ hi)
  constructor
  · have hw := h.heavy.weight_ge
    rw [weight_reweight fresh] at hw
    refine ⟨⟨h.heavy.disjoint,hw⟩, fun i hi => ?_,
      stratum_proper.mpr ⟨s.proper_of_strict ((stratum_proper.mp h.proper).1),
        fun _ hi => x.active_old (old _ hi) (h.active hi)⟩⟩
    have := h.ge i hi
    rwa [reweight_old (old i hi)] at this
  · rintro rfl
    apply h.proper
    unfold stratum at e
    change s.strict p.H ⊔ B'.zone R = ⊤
    rw [x.zone_strict Finset.subset_union_right,
      ← s.strict_sup (le_sup_left.trans e.le) (le_sup_right.trans e.le), e, s.strict_center]

end Hot

end Problem

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Resolution_Bounded
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Solving a family of bounded problems

We finish the inductions for a bounded family, assuming the
result for higher codimension.

* Main induction on the bound r, solving companions
  (a simple family) to lower the bound.
* At the stopping bound we strip heavy strata until
  there are none. The family then becomes simple.
  Stripping terminates: if no hot strata at threshold t+1,
  one can strip hotspots at threshold t without creating
  new ones.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

open AlgebraicGeometry CategoryTheory Scheme IdealSheafData Filter Topology

variable {X Y : Scene k} {x : X.X}
  {m n : ℕ+} {gentle : Prop} {F : Finset ℕ} {c d : ℕ}

namespace Family

variable {L : Family X m} {w : ℕ → ℕ} {t r : ℕ} {T : Finset ℕ}

lemma Valid.stratum (v : L.Valid F c) (b : L.Bounded F c w r)
    (heavy : Heavy m F w T) (labels : T ⊆ X.labels) :
    ∃ Y, ∃ s : Step X Y, L.Allows gentle s ∧ s.A = F ∪ T ∧
      ∀ y p, L.has (s.f y) p →
        p.stratum (X.border (s.f y)) T = (s.move y).C := by
  exact v.step (fun x p => p.stratum (X.border x) T) _
    (fun x p q hp hq =>
      (b x p hp).stratum_eq heavy labels (v.similar hp hq) (b x q hq))
    (fun _ _ _ h => h.space.sup (Spread.zone T))
    (fun x p hp => ⟨(b x p hp).stratum_center heavy labels,
      (b x p hp).stratum_permit heavy labels⟩)

private lemma cool
    (hm : gentle → m = 1)
    (cont : ∀ {X : Scene k} {L : Family X m} {w}, X.DimLE d → L.Valid F c →
      L.Bounded F c w (stop gentle) → L.Cold F w t → L.Solved gentle)
    (dim : X.DimLE d) (v : L.Valid F c) (b : L.Bounded F c w (stop gentle))
    (cold : L.Cold F w (t+1))
    (pool : Finset (Finset ℕ))
    (contains : ∀ x p, L.has x p → ∀ T, p.Hot (X.border x) F w t T → T ∈ pool) :
    L.Solved gentle := by
  induction pool using Finset.strongInductionOn generalizing X w with
  | _ pool ih =>
    by_cases done : L.Cold F w t
    · exact cont dim v b done
    unfold Cold at done
    push Not at done
    obtain ⟨x,p,hp,hex⟩ := done
    obtain ⟨T,hT,card,lt⟩ := Problem.Hot.select (b x p hp).null hex (cold x p hp)
    obtain ⟨Y,s,ok,a,e⟩ := v.stratum (gentle := gentle) b hT.heavy hT.labels
    have cr (y) : Cross (X.border (s.f y)) (Y.border y) (s.move y) (F ∪ T) :=
      a ▸ s.cross y
    refine .step s ok (ih _ (Finset.erase_ssubset (contains x p hp T hT))
      (w := reweight w X.n (F ∪ T) m 0) (s.dim dim) (v.after ok) ?_ ?_ ?_)
    · rintro y _ ⟨p,hp,rfl⟩
      exact (b _ p hp).strip hT.heavy (fun hg => card (hm hg)) (cr y) (e y p hp)
    · rintro y _ ⟨p,hp,rfl⟩ R hr
      exact cold _ p hp R
        (Problem.Hot.of_strip (cr y) (e y p hp) (lt.trans (Nat.lt_succ_self _)) hr).1
    · rintro y _ ⟨p,hp,rfl⟩ R hr
      obtain ⟨hr',ne⟩ := Problem.Hot.of_strip (cr y) (e y p hp) lt hr
      exact Finset.mem_erase.mpr ⟨ne,contains _ p hp R hr'⟩

private lemma cold_finish (ind : Goal k d (c+1)) (hm : gentle → m = 1)
    (dim : X.DimLE d) (v : L.Valid F c) (b : L.Bounded F c w (stop gentle))
    (cold : L.Cold F w t) : L.Solved gentle := by
  induction t generalizing X w with
  | zero =>
    exact solve_simple ind dim v hm
      (fun x p hp => (b x p hp).simple_terminal (cold x p hp))
  | succ _ ih =>
    exact cool hm ih dim v b cold X.labels.powerset
      (fun _ _ _ _ h => Finset.mem_powerset.mpr h.labels)

lemma solve_stop (ind : Goal k d (c+1)) (hm : gentle → m = 1)
    (dim : X.DimLE d) (v : L.Valid F c)
    (b : L.Bounded F c w (stop gentle)) : L.Solved gentle :=
  cold_finish (t := X.labels.sup w + 1) ind hm dim v b
    (fun _ _ _ _ h => Nat.not_succ_le_self _ h.bound)

section
variable {a : ℕ+}

lemma Valid.companion (v : L.Valid F c) (b : L.Bounded F c w a) :
    (L.companion w a).Valid F c where
  labels := v.labels
  fit := by rintro x _ ⟨_,hp,rfl⟩; exact v.fit hp
  similar := by
    rintro x _ _ ⟨p,hp,rfl⟩ ⟨q,hq,rfl⟩
    exact (b x p hp).similar_companion (b x q hq) (v.similar hp hq)
  localize x := by
    obtain ⟨p,nh,reg⟩ := v.localize x
    have mon : Spread x (fun y => (X.border y).mon w) :=
      Spread.prod X.labels (fun i y => (X.border y).wall i ^ w i)
        (fun i => (Spread.wall i).pow _)
    refine ⟨fun y => (p y).companion (X.border y) w a, ?_, reg.space,
      reg.space.sup ((reg.ideal.pow a).sup ((reg.ideal.quot mon).pow m))⟩
    filter_upwards [nh] with y hy
    exact ⟨_,hy,rfl⟩

lemma simple_companion (b : L.Bounded F c w a) : (L.companion w a).Simple := by
  rintro x _ ⟨p,hp,rfl⟩
  exact (b x p hp).simple_companion

lemma Solved.of_companion {K : Family X (m*a)} (solve : K.Solved False)
    (hr : gentle → 2 ≤ (a:ℕ)) (ha : r+1 = (a:ℕ))
    (cont : ∀ {X : Scene k} {L : Family X m} {w},
      X.DimLE d → L.Valid F c → L.Bounded F c w r → L.Solved gentle)
    (dim : X.DimLE d) (v : L.Valid F c) (b : L.Bounded F c w a)
    (rel : ∀ x p, L.has x p → K.has x (p.companion (X.border x) w a)) :
    L.Solved gentle := by
  induction solve generalizing w with
  | finish done =>
    exact cont dim v (fun x p hp => (b x p hp).lower ha (done x _ (rel x p hp)))
  | @step X Y K s ok _ ih =>
    have ok' : L.Allows gentle s :=
      fun x p hp => (b x p hp).permit_of_companion hr (s.center x).neat
        (ok _ _ (rel x p hp))
    refine .step s ok' (ih (w := reweight w X.n s.A m a)
      (s.dim dim) (v.after ok') ?_ ?_)
    · rintro y _ ⟨p,hp,rfl⟩
      exact (b _ p hp).turn_of_companion (s.cross y) (ok.accept (rel _ p hp))
    · rintro y _ ⟨p,hp,rfl⟩
      exact ⟨_, rel _ p hp, (b _ p hp).turn_companion (s.cross y)
        (ok.accept (rel _ p hp))⟩

end

lemma Bounded.mono (b : L.Bounded F c w r) (le : r ≤ t) : L.Bounded F c w t :=
  fun x p hp => (b x p hp).mono le

lemma solve_bounded (ind : Goal k d (c+1)) (hm : gentle → m = 1)
    (dim : X.DimLE d) (v : L.Valid F c)
    (b : L.Bounded F c w r) : L.Solved gentle := by
  induction r generalizing X w with
  | zero => exact solve_stop ind hm dim v (b.mono (Nat.zero_le _))
  | succ r ih =>
    by_cases low : r+1 ≤ stop gentle
    · exact solve_stop ind hm dim v (b.mono low)
    let a : ℕ+ := ⟨r+1, Nat.succ_pos r⟩
    change L.Bounded F c w a at b
    have hr (hg : gentle) : 2 ≤ (a:ℕ) := by
      rw [stop_one hg] at low
      exact not_le.mp low
    have solv := solve_simple ind dim (v.companion b) False.elim (simple_companion b)
    exact Solved.of_companion solv hr rfl ih dim v b (fun _ p hp => ⟨p,hp,rfl⟩)

end Family

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Resolution_Start
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Resolution.Step.instIsLocalHomAPlaceCoeContinuousMapCarrierCarrierCommRingCatXHomTopCatBaseFRingHomφMove _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The initial center

Eventually the jet ideal is either the subspace ideal or the unit ideal.
This stabilization is open and, for sufficiently high jet level, transfers
across similarity. At a common such level the jet ideal is a well-defined
permissible center, and the transforms over it have bounded order.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

variable {P Q : Place k} {B : Border P} {B' : Border Q}
  {m : ℕ+} {c : ℕ} {gentle : Prop} {F R S : Finset ℕ} {i : ℕ}
  {C : Ideal P.A} {p : Problem P m} {s : Move P Q}

namespace Problem

variable {r : ℕ}

lemma le_start : p.H ≤ p.start r := p.le.trans le_jets

lemma start_proper (h : Neat p.H) :
    p.start r ≠ ⊤ ↔ p.H ≠ ⊤ ∧ p.I ≤ fil p.H P.m (r+1) := by
  constructor
  · intro ne
    have hh := proper_of_le le_start ne
    exact ⟨hh,(h.flag_m hh).detect_order.mpr (le_m ne)⟩
  · rintro ⟨ne,hp⟩
    exact le_m_iff.mp ((h.flag_m ne).detect_order.mp hp)

lemma start_eq (h : Neat p.H) (le : p.I ≤ p.H) : p.start r = p.H :=
  le_antisymm ((Flag.detect_order ⟨h,h,le_rfl⟩).mp (le.trans le_fil)) le_start

lemma exists_ready (h : Neat p.H) : ∃ r, p.Ready r := by
  by_cases hp : p.I ≤ p.H
  · exact ⟨0,.inl (start_eq h hp)⟩
  obtain ⟨r,g⟩ := exists_grade P.proper hp
  refine ⟨r,.inr (by_contra fun ne => g.not_le ((start_proper h).mp ne).2)⟩

namespace Ready

variable (hr : p.Ready r)
include hr

lemma mono (h : Neat p.H) {r' : ℕ} (le : r ≤ r') : p.Ready r' := by
  rcases hr with a|a
  · exact .inl (start_eq h (le_jets.trans a.le))
  · exact .inr (top_unique (a.ge.trans (jets_step le)))

lemma fits (h : Fits B F p.H c) : Fits B F (p.start r) c := by
  rcases hr with a|a
  · rwa [a]
  · rw [a]; exact fits_top h.labels

lemma center (h : Fits B F p.H c) : B.Center F (p.start r) := ⟨_,hr.fits h⟩

lemma permit (h : Neat p.H) : p.Permitted B gentle (p.start r) := by
  rcases hr with e|e
  · have le : p.I ≤ p.H := le_jets.trans e.le
    have a : p.Accept p.H := ⟨le_rfl, le.trans le_fil⟩
    rw [e]
    exact ⟨a, fun _ _ _ hp => le_antisymm hp.le (hp.le_of_accept a h),
      fun ne => ⟨a.hit ne, fun _ => le.trans (le_sup_left.trans le_fil)⟩⟩
  · rw [e]; exact p.permits_top

lemma accept : p.Accept (p.start r) := by
  rcases hr with e|e
  · rw [e]; exact ⟨le_rfl, le_jets.trans (e.le.trans le_fil)⟩
  · rw [e]; exact p.accepts_top

lemma transfer {q : Problem P m} (h : Fits B F p.H c) (h' : Fits B F q.H c)
    (sim : Similar B p q) (large : (m:ℕ) ≤ r) :
    q.Ready r ∧ p.start r = q.start r := by
  by_cases e : p.start r = ⊤
  · have eq : q.start r = ⊤ := by
      by_contra ne
      obtain ⟨nq,g⟩ := (start_proper h'.neat).mp ne
      have a : q.Hit := ⟨le_m nq, g.trans (fil_anti (large.trans (Nat.le_succ _)))⟩
      have b := sim.hit.mpr a
      exact (start_proper h.neat).mpr
        ⟨b.proper,(sim.order_iff h h' B.center_max b _).mpr g⟩ e
    exact ⟨.inr eq,e.trans eq.symm⟩
  · have b := (sim.accept (hr.center h)).mp hr.accept
    have eq := h'.clean.eq_of_le (hr.fits h).clean b.le e
    have eq' := start_eq (r := r) h'.neat (b.sub.trans eq.ge)
    exact ⟨.inl eq', (eq'.trans eq).symm⟩

lemma start_bound (h : Fits B F p.H c) (x : Cross B B' s S) (e : p.start r = s.C) :
    (p.turn s).Bound B' F c 0 r := by
  refine bound_zero (fit_turn h x (e ▸ hr.accept)) (fun hit high => ?_)
  have ne : s.strict p.H ≠ ⊤ := hit.proper
  rcases hr with hh|hh
  · exact ne (by rw [← hh, e, s.strict_center])
  · have hs := e.symm.trans hh
    apply (start_proper h.neat).mpr _ hh
    refine ⟨s.proper_of_strict ne, ?_⟩
    change s.ctrl p.H m p.I ≤ fil (s.strict p.H) _ _ at high
    rw [s.strict_passive hs] at ne high
    exact s.order_le_passive hs h.neat ne (s.map_le_ctrl.trans high)

end Ready

end Problem

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Resolution_Algorithm
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.PSpace.compactSpace_absolute _root_.AlgebraicGeometry.SFT.instCompactSpaceCarrierCarrierCommRingCatX _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instNonemptyAmbient
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Solving arbitrary valid families

Final induction on dimension minus codimension.
To start with a bounded problem, use compactness to
choose a uniform sufficiently high jet level.
The jet ideals then give a global permissible center;
over it the family becomes bounded.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

open AlgebraicGeometry CategoryTheory Scheme IdealSheafData Filter Topology

variable {X Y : Scene k} {x : X.X}
  {m n : ℕ+} {gentle : Prop} {F : Finset ℕ} {c d : ℕ}

private lemma RegularSys.start {p : Sys X m} (reg : RegularSys x p)
    (h : Neat (p x).H) (r : ℕ) :
    Spread x (fun y => (p y).start r) :=
  reg.space.jet h reg.ideal (p x).le r

private lemma RegularSys.ready {p : Sys X m} (reg : RegularSys x p)
    (h : Neat (p x).H) {r : ℕ} (hr : (p x).Ready r) :
    ∀ᶠ y in 𝓝 x, (p y).Ready r := by
  rcases hr with e|e
  · exact ((reg.start h r).eventually_eq reg.space e).mono fun _ => Or.inl
  · exact ((reg.start h r).eventually_eq Spread.top e).mono fun _ => Or.inr

namespace Family

variable {L : Family X m}

private lemma Valid.ready (v : L.Valid F c) :
    ∃ r, (m:ℕ) ≤ r ∧ ∀ x p, L.has x p → p.Ready r := by
  let P (r : ℕ) (x : X.X) := ∀ p, L.has x p → p.Ready (max r m)
  have mono : Monotone P := fun _ _ le _ h p hp =>
    (h p hp).mono (v.fit hp).neat (max_le_max le le_rfl)
  have localize (x : X.X) : ∃ r, ∀ᶠ y in 𝓝 x, P r y := by
    obtain ⟨p,nh,reg⟩ := v.localize x
    have h := (v.fit nh.here).neat
    obtain ⟨r,hr⟩ := Problem.exists_ready h
    refine ⟨r, ?_⟩
    filter_upwards [nh,reg.ready h (hr.mono h (le_max_left r (m:ℕ)))] with y hy hry
    exact fun _ hq =>
      (hry.transfer (v.fit hy) (v.fit hq) (v.similar hy hq) (le_max_right ..)).1
  obtain ⟨r,hr⟩ := compact_directed isCompact_univ P mono.directed_le
    (fun x _ => localize x)
  exact ⟨_,le_max_right ..,fun x => hr x trivial⟩

private lemma goal_step (ind : Goal k d (c+1)) : Goal k d c := by
  intro X m F L gentle dim v hm
  obtain ⟨r,large,h⟩ := v.ready
  obtain ⟨Y,s,ok,_,e⟩ := v.step (gentle := gentle) (fun _ p => p.start r) F
    (fun x p _ hp hq =>
      ((h x p hp).transfer (v.fit hp) (v.fit hq) (v.similar hp hq) large).2)
    (fun _ _ hp reg => reg.start (v.fit hp).neat _)
    (fun x p hp => ⟨(h x p hp).center (v.fit hp), (h x p hp).permit (v.fit hp).neat⟩)
  refine .step s ok (solve_bounded (w := 0) (r := r) ind hm (s.dim dim) (v.after ok) ?_)
  rintro y _ ⟨p,hp,rfl⟩
  exact (h _ p hp).start_bound (v.fit hp) (s.cross y) (e y p hp)

private lemma goal_high (high : d < c) : Goal k d c := by
  intro X m F L gentle dim v _
  exact .finish (fun x _ hp bad => not_le_of_gt high
    (((v.fit hp).clean.le_dim bad.1.proper).trans (dim x)))

private lemma goal_ind (t : ℕ) (high : d < c + t) : Goal k d c := by
  induction t generalizing c with
  | zero => exact goal_high high
  | succ t ih => exact goal_step (ih (by omega))

theorem Valid.solved (v : L.Valid F c) (hm : gentle → m = 1) :
    L.Solved gentle :=
  let ⟨d,dim⟩ := X.exists_dim
  goal_ind (d+1) (by omega) dim v hm

end Family

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Resolution_Disjoint
attribute [-instance] _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.ProjectiveLine.instIsClosedImmersionMk _root_.AlgebraicGeometry.ProjectiveLine.instIsProperπ _root_.AlgebraicGeometry.SFT.instIsIsoPost _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarConstOfModule _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarPullAb _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarPullCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarTermOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarConst _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarPtPullSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Lines, sections, ample unit loci and ideal sheaves on disjoint unions
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution


open AlgebraicGeometry CategoryTheory Limits Scheme LineBundle
open IdealSheafData Filter Topology

variable {ι : Type} {X : ι → Scheme.{0}}

lemma sigma_cover (y : (∐ X :)) : ∃ i, y ∈ Set.range (Sigma.ι X i) :=
  (sigmaOpenCover X).exists_eq y

lemma sigma_open (i : ι) : IsOpenImmersion (Sigma.ι X i) :=
  (sigmaOpenCover X).map_prop i

attribute [local instance] sigma_open

lemma sigma_closed (i : ι) : IsClosedImmersion (Sigma.ι X i) := by
  apply IsClosedImmersion.of_isPreimmersion
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro y hy
  obtain ⟨j,x,rfl⟩ := sigma_cover y
  refine ⟨_, ?_, (Sigma.ι X j).isOpenEmbedding.isOpen_range, Set.mem_range_self x⟩
  rintro _ ⟨x',rfl⟩ ⟨z,e⟩
  cases (sigmaι_eq_iff ..).mp e
  exact hy (Set.mem_range_self _)

attribute [local instance] sigma_closed

lemma sigma_raw (s : ∀ i, (X i).Raw) :
    ∃ t : (∐ X).Raw, ∀ i, (Sigma.ι X i).rawMap t = s i := by
  have h (y : (∐ X :)) : ∃ a, ∀ i x e, (Sigma.ι X i).mapOs' x y e a = s i x := by
    obtain ⟨i,x,rfl⟩ := sigma_cover y
    obtain ⟨a,ha⟩ := ((Sigma.ι X i).bijective_mapOs x).surjective (s i x)
    refine ⟨a,fun j z e => ?_⟩
    cases (sigmaι_eq_iff ..).mp e
    exact ha
  choose t ht using h
  exact ⟨t, fun i => funext fun x => ht _ _ _ rfl⟩

lemma sigma_raw_unit (s : ∀ i, (X i).Rawˣ) :
    ∃ t : (∐ X).Rawˣ, ∀ i, (Sigma.ι X i).rawMap t = (s i).val := by
  obtain ⟨t,ht⟩ := sigma_raw fun i => (s i).val
  have u : IsUnit t := by
    refine Pi.isUnit_iff.mpr fun y => ?_
    obtain ⟨i,x,rfl⟩ := sigma_cover y
    apply (isUnit_map_iff ((Sigma.ι X i).mapOs x) _).mp
    change IsUnit ((Sigma.ι X i).rawMap t x)
    rw [ht]
    exact Pi.isUnit_iff.mp (s i).isUnit x
  exact ⟨u.unit,ht⟩

lemma sigma_line (M : ∀ i, (X i).Line) :
    ∃ L : (∐ X).Line, ∀ i, (Sigma.ι X i).lineMap L = M i := by
  classical
  let P (y : (∐ X :)) (u : (∐ X).Rawˣ) :=
    ∃ i x, Sigma.ι X i x = y ∧ (M i).RegAt x ((Sigma.ι X i).rawMap u)
  have pull {i} {x} {u} (h : P (Sigma.ι X i x) u) :
      (M i).RegAt x ((Sigma.ι X i).rawMap u) := by
    obtain ⟨j,z,e,hz⟩ := h
    cases (sigmaι_eq_iff ..).mp e
    exact hz
  let a : Atlas (∐ X).𝒪 := {
    Frame := P
    cover := by
      intro y
      obtain ⟨i,x,rfl⟩ := sigma_cover y
      obtain ⟨v,hv⟩ := (M i).exists_frame' x
      obtain ⟨u,hu⟩ := sigma_raw_unit (X := X) (Function.update 1 i v)
      exact ⟨u,i,x,rfl, by rwa [hu, Function.update_self]⟩
    eventually := by
      rintro y u ⟨i,x,rfl,h⟩
      exact ((Sigma.ι X i).isOpenEmbedding.isOpenMap.nhds_le x)
        (eventually_map.mpr (h.eventually.mono fun z hz => ⟨i,z,rfl,hz⟩))
    compat := by
      rintro y u v ⟨i,x,rfl,h⟩ hv
      apply Scheme.RegAt.line
      apply ((Sigma.ι X i).regAt_rawMap_iff x _).mp
      let w := Units.map (Sigma.ι X i).rawMap.toMonoidHom u
      rw [map_mul]
      exact (RegAt.frame_iff' (u := w) h).mp (pull hv) }
  refine ⟨a.line,fun i => ext_frame fun x => ?_⟩
  obtain ⟨u,h⟩ := a.cover (Sigma.ι X i x)
  exact ⟨Units.map (Sigma.ι X i).rawMap.toMonoidHom u,
    (a.regAt_line h).pull (Sigma.ι X i) x, pull h⟩

lemma sigma_ample [Finite ι] {V : Set (∐ X :)}
    (h : ∀ i, AmpleUnit ((Sigma.ι X i) ⁻¹' V)) :
    AmpleUnit V := by
  choose M s hM hs hV using h
  obtain ⟨L,hL⟩ := sigma_line M
  obtain ⟨t,ht⟩ := sigma_raw s
  refine ⟨L,t,?_,?_,?_⟩
  · exact (isAmple_iff_clopen_cover _ sigma_cover).mpr fun i => by rw [hL]; exact hM i
  · intro y
    obtain ⟨i,x,rfl⟩ := sigma_cover y
    apply (regAt_pull_iff (Sigma.ι X i) x).mp
    rw [hL, ht]
    exact hs i x
  · intro y
    obtain ⟨i,x,rfl⟩ := sigma_cover y
    rw [← isUnit_map_iff ((Sigma.ι X i).mapOs x)]
    change IsUnit ((Sigma.ι X i).rawMap t x) ↔ _
    rw [ht]
    exact hV i x

lemma sigma_ideal [Finite ι] (I : ∀ i, (X i).IdealSheafData) :
    ∃ J : (∐ X).IdealSheafData, ∀ i, J.comap (Sigma.ι X i) = I i := by
  let := Fintype.ofFinite ι
  refine ⟨∏ j, (I j).map (Sigma.ι X j), fun i => ?_⟩
  rw [IdealSheafData.comap_prod, Finset.prod_eq_single_of_mem i (Finset.mem_univ i), IdealSheafData.comap_map]
  intro j _ ne
  rw [one_eq_top, ← support_eq_bot_iff, support_comap, support_map]
  apply bot_unique
  intro x hx
  obtain ⟨y,e⟩ := closure_minimal (Set.image_subset_range ..)
    (Sigma.ι X j).isClosedMap.isClosed_range
    (show Sigma.ι X i x ∈ closure ((Sigma.ι X j) '' ((I j).support : Set (X j))) from hx)
  cases (sigmaι_eq_iff ..).mp e
  exact (ne rfl).elim

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Resolution_Run
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptRes _root_.AlgebraicGeometry.Scheme.pt.eval_conj _root_.AlgebraicGeometry.Scheme.pt.eval_ptRes _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.chart_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_hom_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_inv_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.lift_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_hom_raw _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_inv_coord
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Principalization and its gentle variant

Existence of a finite sequence of smooth blowups principalizing a
given ideal sheaf compatibly with a border, over any characteristic
zero field. Each step divides the controlled ideal by the exceptional
ideal once; the end condition says that only exceptional factors remain.

In the gentle variant we leave points alone wherever one element of
the ideal would already give a smooth divisor transverse to the border;
at the end this holds everywhere.

The centers have an auxiliary property in either variant. Away
from the border, if the algorithm hits a point where the ideal
already defines a smooth subscheme, the center must agree with
this subscheme there.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

open AlgebraicGeometry CategoryTheory Scheme IdealSheafData

variable {X Y : Scene k} {gentle : Prop} {I : X.X.IdealSheafData}

lemma Scene.good_normal (x : X.X) :
    X.Good False I x ↔ I.stalk x = ⊤ := by simp [Good]

namespace Step

variable (s : Step X Y)

lemma exceptional_stalk (y : Y.X) :
    s.exceptional.stalk y = (s.move y).E := stalk_comap ..

lemma exceptional_wall : Y.wall X.n = s.exceptional := by
  rw [s.walls, Scene.newWall, ite_eq_left rfl]
  rfl

lemma transform_stalk (I : X.X.IdealSheafData) (y : Y.X) :
    (s.transform I).stalk y = (s.move y).strict (I.stalk (s.f y)) := by
  rw [transform, stalk_quotBy _ s.exceptional.fg, stalk_comap, exceptional_stalk]
  rfl

end Step

section

private lemma good (x : X.X) :
    X.Good gentle I x ↔ ¬ (start I x).Bad (X.border x) gentle := by
  have fit : Fits (X.border x) ∅ (start I x).H 0 := fits_bot
  constructor
  · rintro (e|⟨g,t,ht,h⟩)
    · exact fun bad => bad.1.proper_I e
    · exact Problem.Contact.not_bad
        ⟨t,ht,by change Meets _ _ (⊥ ⊔ _) _; rw [bot_sup_eq]; exact h⟩ fit g rfl
  · intro hn
    by_cases e : I.stalk x = ⊤
    · exact .inl e
    have hit : (start I x).Hit :=
      ((start I x).accept_one_iff).mpr (le_m e)
    have g : gentle := by_contra fun hg => hn ⟨hit, fun H => (hg H).elim⟩
    obtain ⟨t,ht,h⟩ := Problem.contact_of_not_bad fit hn
    exact .inr ⟨g,t,ht,by rw [← bot_sup_eq (van t)]; exact h⟩

private lemma start_turn (s : Step X Y) (I : X.X.IdealSheafData) (y : Y.X) :
    (start I (s.f y)).turn (s.move y) = start (s.transform I) y := by
  refine Problem.ext (s.move y).strict_bot ?_
  change (s.move y).ctrl ⊥ 1 (I.stalk (s.f y)) = (s.transform I).stalk y
  unfold Move.ctrl
  rw [s.transform_stalk, (s.move y).strict_bot, bot_sup_eq, pow_one]
  rfl

private lemma of_solved {L : Family X 1} (solve : L.Solved gentle)
    (hL : ∀ x, L.has x (start I x)) :
    Run gentle X I := by
  induction solve with
  | finish done => exact .finish (fun x => (good x).mpr (done _ _ (hL x)))
  | step s ok _ ih =>
    refine .step s ⟨?_,?_,?_⟩ (ih (fun y => ⟨_,hL _,start_turn s _ y⟩))
    · exact (le_iff_stalk ..).mpr fun x => (ok _ _ (hL x)).accept.sub
    · exact fun x g => by_contra fun ne =>
        (good x).mp g ((ok _ _ (hL x)).bad ne)
    · exact fun x ne hb hn => (ok _ _ (hL x)).shield hb ne _
        ⟨hn,bot_le,(fil_one bot_le).symm⟩

end

/-- The principalization algorithm (`gentle := False`) and
the variant used for extending horizontal borders (`gentle := True`). -/
theorem Scene.run (X : Scene k) (gentle : Prop) (I : X.X.IdealSheafData) :
    Run gentle X I := by
  let L : Family X 1 := ⟨fun x p => p = start I x⟩
  have v : L.Valid ∅ 0 := by
    refine ⟨Finset.empty_subset _, ?_, ?_, ?_⟩
    · rintro x _ rfl; exact fits_bot
    · rintro x _ _ rfl rfl; rfl
    · intro x
      exact ⟨start I, Filter.Eventually.of_forall (fun _ => rfl),
        Spread.bot, Spread.stalk I⟩
  exact of_solved (v.solved (fun _ => rfl)) (fun _ => rfl)

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Resolution_SceneBorder
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField
attribute [-simp] _root_.AlgebraicGeometry.A1.lift_coord _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.Gm.lift_coord _root_.AlgebraicGeometry.Gm.lift_coord_val _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.Gm.toA1_coord _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.SFT.sectionEquiv_hom _root_.AlgebraicGeometry.SFT.sectionEquiv_pt _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptRes _root_.AlgebraicGeometry.Scheme.pt.eval_conj _root_.AlgebraicGeometry.Scheme.pt.eval_ptRes _root_.AlgebraicGeometry.Sp.pt_conj _root_.AlgebraicGeometry.Sp.unitMap_map_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit_symm _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_sp _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.affineChart_geom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_geom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.unitsChart_geom _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.liftLog_hom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.pull_liftLog _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pre _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pull _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.chart_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_hom_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_inv_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.lift_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_hom_raw _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_inv_coord
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bridge from scenes to strict normal crossings
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

open AlgebraicGeometry CategoryTheory Scheme IdealSheafData

section

variable {X Y : Scheme.{0}} {f : X ⟶ Sp k} {i : Y ⟶ X} {y : Y} {c d : ℕ}

lemma map_top_iff {R S : Type} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
    {φ : R →+* S} [IsLocalHom φ] {I : Ideal R} :
    I.map φ = ⊤ ↔ I = ⊤ := by
  refine ⟨fun e => by_contra fun ne => ?_, fun e => by rw [e, Ideal.map_top]⟩
  apply (IsLocalRing.maximalIdeal.isMaximal S).ne_top
  apply top_unique
  rw [← e, Ideal.map_le_iff_le_comap]
  intro x hx
  exact fun u => IsLocalRing.le_maximalIdeal ne hx ((isUnit_map_iff φ x).mp u)

lemma clean_of_open [IsOpenImmersion i] {g : Y ⟶ Sp k} (e : i ≫ f = g)
    {I : Ideal (X.Os (i y))} {hx : f.SmoothAt (i y)} {hy : g.SmoothAt y}
    (h : CleanAt hy (I.map (i.mapOs y)) c) :
    CleanAt hx I c := by
  subst g
  intro ne
  have ne' : I.map (i.mapOs y) ≠ ⊤ := fun e => ne (map_top_iff.mp e)
  obtain ⟨t,ht,eq⟩ := h ne'
  have b := i.bijective_mapOs_flat y
  choose z hz using fun j => b.surjective (t j)
  obtain rfl : i.mapOs y ∘ z = t := funext hz
  have hn : f.Coord (i y) z := (Hom.coord_iff_open i y z).mpr ht
  refine ⟨z,hn,?_⟩
  have e' : (gen z).map (i.mapOs y) = I.map (i.mapOs y) := (map_gen ..).trans eq
  exact (Ideal.comap_map_of_bijective _ b).symm.trans
    ((congrArg (Ideal.comap _) e').trans (Ideal.comap_map_of_bijective _ b))

lemma neat_ker [Smooth f] (i : Y ⟶ X) [IsClosedImmersion i] [Smooth (i ≫ f)] (x : X) :
    Neat (P := site (f.smoothAt x)) (i.ker.stalk x) := by
  have h : f.SmoothIdeal i.ker :=
    Hom.smoothIdeal_ker_iff.mpr ⟨inferInstance,fun _ => f.smoothAt _⟩
  by_cases e : i.ker.stalk x = ⊤
  · rw [e]; exact neat_top
  obtain ⟨_,_,z,hz,eq⟩ := h.coord x ((mem_support_iff_stalk_ne_top _).mpr e)
  rw [eq]
  have h' : (site (f.smoothAt x)).Coord z := hz
  exact h'.clean.neat

variable {ι κ : Type} {D : ι → X.IdealSheafData}

lemma clean_snc {x : X} {hx : f.SmoothAt x} [Finite κ]
    (h : f.SNC D) {e : κ → ι} (he : Function.Injective e) :
    CleanAt hx (⨆ i, (D (e i)).stalk x) (Nat.card κ) := by
  rw [← stalk_iSup]
  by_cases eq : (⨆ i, D (e i)).stalk x = ⊤
  · rw [eq]; exact clean_top
  obtain ⟨t,ht,_,eq⟩ := (h.sncAt x).exists_coord_range he
    ((mem_support_iff_stalk_ne_top _).mpr eq)
  rw [eq]
  exact Place.Coord.clean (P := site hx) (z := t) ht

end

lemma gen_eq_iSup_van {R ι : Type} [CommRing R] (z : ι → R) :
    gen z = ⨆ i, van (z i) := by
  apply eq_of_forall_ge_iff
  intro I
  simp_rw [gen_le, iSup_le_iff, van_le]

namespace Scene

variable {X : Scene k} {ι : Type}

lemma clean_range (X : Scene k) (x : X.X) [Finite ι]
    {e : ι → ℕ} (he : Function.Injective e) :
    CleanAt (X.π.smoothAt x) (⨆ i, (X.wall (e i)).stalk x) (Nat.card ι) := by
  let := Fintype.ofFinite ι
  have h := X.cleanAt x (Finset.univ.image e)
  rw [Finset.sup_image, Finset.card_image_of_injective _ he] at h
  simpa [Finset.sup_eq_iSup, Nat.card_eq_fintype_card] using h

lemma snc (X : Scene k) [Finite ι] {e : ι → ℕ} (he : Function.Injective e) :
    X.π.SNC (X.wall ∘ e) := by
  refine ⟨inferInstance,inferInstance,fun _ => fg _,fun x => ?_⟩
  let a : Hom.active x (X.wall ∘ e) → ℕ := e ∘ Subtype.val
  have h := X.clean_range x (show Function.Injective a from he.comp Subtype.val_injective)
  have ne : (⨆ i, (X.wall (a i)).stalk x) ≠ ⊤ := by
    apply (le_m_iff (P := X.place x)).mp
    exact iSup_le fun i => le_m ((mem_support_iff_stalk_ne_top _).mp i.property)
  have gen' (i) : ∃ t : X.X.Os x, van t = (X.wall (a i)).stalk x :=
    ((X.border x).clean_wall (a i)).exists_generator
  choose t ht using gen'
  have eq : gen t = (⨆ i, (X.wall (a i)).stalk x) :=
    (gen_eq_iSup_van t).trans (iSup_congr ht)
  exact ⟨t,h.coord ne eq rfl,fun i => (ht i).symm⟩

variable {C : X.X.IdealSheafData}

namespace Center

lemma bare_scene (h : X.Center ∅ C) (z : C.subscheme) :
    (h.scene.border z).Bare ↔ (X.border (C.subschemeι z)).Bare := by
  change (∀ i, ((X.wall i).comap C.subschemeι).stalk z = ⊤) ↔ _
  simp only [stalk_comap, map_top_iff]
  rfl

end Center

variable {K : X.X.IdealSheafData}

lemma bare_trivialBorder {B : Scheme.{0}} [CompactSpace B] (f : B ⟶ Sp k) [Smooth f] (x : B) :
    ((trivialBorder f).border x).Bare := fun _ => stalk_top _

end Scene

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Resolution_Journey
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.ProjectiveLine.instIsClosedImmersionMk _root_.AlgebraicGeometry.ProjectiveLine.instIsProjectiveπ _root_.AlgebraicGeometry.ProjectiveLine.instIsProperπ _root_.AlgebraicGeometry.SFT.instCompactSpaceCarrierCarrierCommRingCatX _root_.AlgebraicGeometry.SFT.instIsIsoPost _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField
attribute [-simp] _root_.AlgebraicGeometry.A1.lift_coord _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.Gm.lift_coord _root_.AlgebraicGeometry.Gm.lift_coord_val _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.Gm.toA1_coord _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.SFT.sectionEquiv_hom _root_.AlgebraicGeometry.SFT.sectionEquiv_pt _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptRes _root_.AlgebraicGeometry.Scheme.pt.eval_conj _root_.AlgebraicGeometry.Scheme.pt.eval_ptRes _root_.AlgebraicGeometry.Sp.pt_conj _root_.AlgebraicGeometry.Sp.unitMap_map_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit_symm _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_sp _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.affineChart_geom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_geom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.unitsChart_geom _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.liftLog_hom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.pull_liftLog _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pre _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pull _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.chart_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_hom_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_inv_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.lift_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_hom_raw _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_inv_coord
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Keeping track of the interior
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

open AlgebraicGeometry CategoryTheory Scheme IdealSheafData

variable {B U : Scheme.{0}} {f : B ⟶ Sp k} {V : Set B} {g : U ⟶ B}
  {X Y : Scene k}

namespace Step

variable (s : Step X Y) {y : Y.X}

lemma lift {j : U ⟶ X.X} [IsOpenImmersion j] (h : s.Avoids j) :
    ∃ j' : U ⟶ Y.X, IsOpenImmersion j' ∧ j' ≫ s.f = j ∧
      Set.range j' = s.f ⁻¹' Set.range j := by
  have := s.blow.isIso_restrict j.opensRange (by
    rintro _ ⟨u,rfl⟩ hu
    exact (mem_support_iff_stalk_ne_top _).mp hu (h u))
  let i := j.isoOpensRange.hom ≫ inv (s.f ∣_ j.opensRange)
  let W := s.f ⁻¹ᵁ j.opensRange
  refine ⟨i ≫ W.ι, inferInstance, ?_, ?_⟩
  · unfold i W
    rw [Category.assoc, Category.assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc,
      j.isoOpensRange_hom_ι]
  · change Set.range (W.ι ∘ i) = _
    rw [Set.range_comp, i.surjective.range_eq, Set.image_univ, W.range_ι]
    rfl

lemma wall_off (e : s.C.stalk (s.f y) = ⊤) (i : ℕ) :
    (Y.wall i).stalk y = ((X.wall i).comap s.f).stalk y := by
  rw [stalk_comap]
  exact (s.cross y).map_passive e i

lemma transform_off (e : s.C.stalk (s.f y) = ⊤) (I : X.X.IdealSheafData) :
    (s.transform I).stalk y = (I.comap s.f).stalk y := by
  rw [transform_stalk, stalk_comap]
  exact (s.move y).strict_passive e

end Step

lemma Scene.free_empty (X : Scene k) (x : X.X) :
    X.Free ∅ x ↔ (X.border x).Bare :=
  ⟨fun h i => h i (by simp), fun h i _ => h i⟩

lemma Step.free_iff (s : Step X Y) {H : Set ℕ} (h : X.n ∉ H) (y : Y.X) :
    Y.Free H y ↔ X.Free H (s.f y) ∧ s.C.stalk (s.f y) = ⊤ := by
  constructor
  · intro hy
    have e := hy _ h
    rw [s.exceptional_wall, Step.exceptional, stalk_comap, map_top_iff] at e
    refine ⟨fun i hi => ?_,e⟩
    have e' := hy _ hi
    rwa [s.wall_off e, stalk_comap, map_top_iff] at e'
  · rintro ⟨hx,e⟩ i hi
    rw [s.wall_off e, stalk_comap, map_top_iff]
    exact hx _ hi

namespace Journey

variable (T : Journey f V g X) {H : Set ℕ}

include T in
lemma qp [IsQuasiProjective f] : IsQuasiProjective X.π := by
  have := IsProjective.isQuasiProjective T.p
  rw [← T.over]
  infer_instance

lemma base : T.j ≫ X.π = g ≫ f := by rw [← T.over, ← Category.assoc, T.comm]

lemma bare_iff (h : T.Complete ∅) (x : X.X) :
    (X.border x).Bare ↔ x ∈ Set.range T.j := (X.free_empty x).symm.trans (h x)

lemma step [IsQuasiProjective f] (s : Step X Y) (h : s.Avoids T.j) :
    ∃ T', T.Follows s T' := by
  obtain ⟨j,_,e,range⟩ := s.lift h
  have := T.qp
  have := s.blow.isProjective s.C.fg X.π
  let T' : Journey f V g Y := {
    p := s.f ≫ T.p
    «over» := by rw [Category.assoc, T.over, s.over]
    j := j
    comm := by rw [← Category.assoc, e, T.comm]
    interior := by rw [range, T.interior]; rfl
    ample := fun ha => by
      rw [range]
      exact (T.ample ha).blowup s.blow s.C.fg (by rintro _ ⟨u,rfl⟩; exact h u) }
  exact ⟨T',h,e,rfl⟩

namespace Follows

variable {T} {s : Step X Y} {T' : Journey f V g Y} (q : T.Follows s T')

include q

lemma mem_iff (y : Y.X) :
    y ∈ Set.range T'.j ↔ s.f y ∈ Set.range T.j := by
  rw [T.interior, T'.interior, q.p]; rfl

lemma off {y : Y.X} (hy : y ∈ Set.range T'.j) :
    s.C.stalk (s.f y) = ⊤ := by
  obtain ⟨u,e⟩ := (q.mem_iff y).mp hy
  rw [← e]
  exact q.avoids u

lemma complete (h : T.Complete H) (hn : X.n ∉ H) : T'.Complete H := by
  intro y
  rw [s.free_iff hn, h, ← q.mem_iff]
  exact ⟨And.left,fun hy => ⟨hy,q.off hy⟩⟩

lemma transform (I : X.X.IdealSheafData) :
    (s.transform I).comap T'.j = I.comap T.j := by
  rw [← q.comm, comap_comp]
  refine ext_stalk fun u => ?_
  rw [stalk_comap, stalk_comap, s.transform_off (q.off (Set.mem_range_self u))]

lemma wall (i : ℕ) :
    (Y.wall i).comap T'.j = (X.wall i).comap T.j := by
  rw [← q.comm, comap_comp]
  refine ext_stalk fun u => ?_
  rw [stalk_comap, stalk_comap, s.wall_off (q.off (Set.mem_range_self u))]

end Follows

end Journey

namespace Journey

/-- For producing vertical resolutions when the initial immersion
is an open immersion into a smooth scheme. -/
private lemma from_open [IsQuasiProjective f] (T : Journey f V g X)
    {I : X.X.IdealSheafData} (r : Run False X I)
    (inv : ∀ x, X.Free ∅ x ∧ I.stalk x = ⊤ ↔ x ∈ Set.range T.j) :
    Vertical f V g := by
  induction r with
  | finish h =>
    exact ⟨_, T, fun x =>
      (and_iff_left ((Scene.good_normal x).mp (h x))).symm.trans (inv x)⟩
  | @step X Y I s suit _ ih =>
    obtain ⟨T',q⟩ := T.step s fun u => suit.avoids _ (.inl
      (((inv _).mpr (Set.mem_range_self u)).2))
    apply ih T'
    intro y
    rw [s.free_iff (by simp)]
    by_cases e : s.C.stalk (s.f y) = ⊤
    · rw [and_iff_left e, s.transform_off e, stalk_comap, map_top_iff, inv, q.mem_iff]
    · exact iff_of_false (fun h => e h.1.2) (fun h => e (q.off h))

end Journey

lemma vertical_open (f : B ⟶ Sp k) [IsQuasiProjective f] [Smooth f]
    (a : U ⟶ B) [IsOpenImmersion a] : Vertical f (Set.range a) a := by
  have : QuasiCompact f := IsQuasiProjective.quasiCompact
  have := QuasiCompact.compactSpace_of_compactSpace f
  let T : Journey f (Set.range a) a (Scene.trivialBorder f) := {
    p := 𝟙 B
    proj := inferInstanceAs (IsProjective (𝟙 B))
    op := inferInstanceAs (IsOpenImmersion a)
    «over» := Category.id_comp f
    j := a
    comm := Category.comp_id a
    interior := rfl
    ample := id }
  let I : B.IdealSheafData :=
    vanishingIdeal ⟨_, a.opensRange.isOpen.isClosed_compl⟩
  apply T.from_open ((Scene.trivialBorder f).run False I)
  intro x
  rw [Scene.free_empty, and_iff_right (Scene.bare_trivialBorder f x)]
  have h : x ∉ Set.range a ↔ I.stalk x ≠ ⊤ := mem_support_iff_stalk_ne_top I
  exact (not_iff_not.mp h).symm

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Resolution_Extraction
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.ProjectiveLine.instIsClosedImmersionMk _root_.AlgebraicGeometry.ProjectiveLine.instIsProjectiveπ _root_.AlgebraicGeometry.ProjectiveLine.instIsProperπ _root_.AlgebraicGeometry.SFT.instIsIsoPost _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instNonemptyAmbient
attribute [-simp] _root_.AlgebraicGeometry.A1.lift_coord _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.Gm.lift_coord _root_.AlgebraicGeometry.Gm.lift_coord_val _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.Gm.toA1_coord _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.SFT.sectionEquiv_hom _root_.AlgebraicGeometry.SFT.sectionEquiv_pt _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptRes _root_.AlgebraicGeometry.Scheme.pt.eval_conj _root_.AlgebraicGeometry.Scheme.pt.eval_ptRes _root_.AlgebraicGeometry.Sp.pt_conj _root_.AlgebraicGeometry.Sp.unitMap_map_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit_symm _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_sp _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.affineChart_geom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_geom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.unitsChart_geom _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.liftLog_hom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.pull_liftLog _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pre _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pull _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.chart_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_hom_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_inv_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.lift_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_hom_raw _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_inv_coord
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Extracting a model at the first hit
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

open AlgebraicGeometry CategoryTheory Scheme IdealSheafData

variable {B U : Scheme.{0}} {f : B ⟶ Sp k} {V : Set B} {g : U ⟶ B}
  {X Y : Scene k}

namespace Journey

variable {W : Scheme.{0}} {a : W ⟶ B}

lemma extract (T : Journey f V a X) (hT : T.Complete ∅)
    (i : U ⟶ W) [IsClosedImmersion i]
    {C : X.X.IdealSheafData} (h : X.Center ∅ C) (eq : C.comap T.j = i.ker) :
    Vertical f V (i ≫ a) := by
  have eq' : C.subschemeι.ker.comap T.j = i.ker := by rw [C.ker_subschemeι, eq]
  have le : C.subschemeι.ker ≤ (i ≫ T.j).ker := by
    rw [Hom.ker_comp, le_map_iff_comap_le, eq']
  let l := IsClosedImmersion.lift _ _ le
  have fac : l ≫ C.subschemeι = i ≫ T.j := IsClosedImmersion.lift_fac ..
  have sq := isPullback_of_isClosedImmersion _ _ _ _ fac.symm eq'
  have range : Set.range l = C.subschemeι ⁻¹' Set.range T.j := by
    rw [← Pullback.range_fst, ← sq.flip.isoPullback_inv_fst]
    change _ = Set.range (l ∘ sq.flip.isoPullback.inv)
    rw [Set.range_comp, sq.flip.isoPullback.inv.surjective.range_eq, Set.image_univ]
  have op : IsOpenImmersion l :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) sq inferInstance
  have := IsProjective.of_isClosedImmersion C.subschemeι
  let q := C.subschemeι ≫ T.p
  have interior : Set.range l = q ⁻¹' V := by rw [range, T.interior]; rfl
  have ample : AmpleUnit V → AmpleUnit (Set.range l) := fun hv => by
    rw [range]; exact (T.ample hv).preimage _
  have «over» : q ≫ f = C.subschemeι ≫ X.π := by unfold q; rw [Category.assoc, T.over]
  have comm : l ≫ q = i ≫ a := by unfold q; rw [← Category.assoc, fac, Category.assoc, T.comm]
  let R : Journey f V (i ≫ a) h.scene := {
    p := q, proj := inferInstanceAs (IsProjective q), «over» := «over»
    j := l, op := op, comm := comm, interior := interior, ample := ample }
  refine ⟨_,R,fun z => ?_⟩
  erw [Scene.free_empty, h.bare_scene, T.bare_iff hT]
  change _ ↔ z ∈ Set.range l
  rw [range]
  rfl

private lemma range_iff (i : U ⟶ W) [IsClosedImmersion i] (w : W) :
    w ∈ Set.range i ↔ i.ker.stalk w ≠ ⊤ := by
  rw [← mem_support_iff_stalk_ne_top]
  change _ ↔ w ∈ (i.ker.support : Set W)
  rw [i.support_ker, i.isClosedMap.isClosed_range.closure_eq]

private lemma eq_of_connected [IsLocallyNoetherian W] [PreconnectedSpace U]
    (i : U ⟶ W) [IsClosedImmersion i] {J : W.IdealSheafData} {w : W}
    (hw : J.stalk w ≠ ⊤) (e : ∀ v, J.stalk v ≠ ⊤ → J.stalk v = i.ker.stalk v) :
    J = i.ker := by
  have wr : w ∈ Set.range i := (range_iff i w).mpr (by rwa [← e w hw])
  let P := i ⁻¹' (J.support : Set W)
  have mem (u) : u ∈ P ↔ J.stalk (i u) ≠ ⊤ := mem_support_iff_stalk_ne_top _
  have eq : P = Set.univ := by
    have op : IsOpen P := by
      refine isOpen_iff_mem_nhds.mpr fun u hu => ?_
      have ev := (J.fg.fgAt _).eventually_eq (i.ker.fg.fgAt _) (e _ ((mem u).mp hu))
      refine Filter.mem_of_superset (i.continuous.continuousAt.eventually ev) ?_
      intro v (hv : J.stalk (i v) = i.ker.stalk (i v))
      refine (mem v).mpr ?_
      rw [hv, ← range_iff]
      exact Set.mem_range_self _
    have cl : IsClosed P := J.support.isClosed.preimage i.continuous
    apply IsClopen.eq_univ ⟨cl,op⟩
    obtain ⟨u,rfl⟩ := wr
    exact ⟨u,(mem u).mpr hw⟩
  refine ext_stalk fun v => ?_
  by_cases hv : J.stalk v = ⊤
  · exact hv.trans (Eq.symm (by_contra fun hn => by
      obtain ⟨u,rfl⟩ := (range_iff i v).mpr hn
      exact (mem u).mp (by rw [eq]; trivial) hv))
  exact e v hv

private lemma first_hit [PreconnectedSpace U] [Smooth (a ≫ f)]
    (T : Journey f V a X) (hT : T.Complete ∅)
    (i : U ⟶ W) [IsClosedImmersion i] [Smooth (i ≫ a ≫ f)]
    {I : X.X.IdealSheafData} (e : I.comap T.j = i.ker)
    (s : Step X Y) (h : s.Suitable False I)
    {w : W} (hw : s.C.stalk (T.j w) ≠ ⊤) :
    Vertical f V (i ≫ a) := by
  have bare (v) := (T.bare_iff hT _).mpr (Set.mem_range_self v)
  have empty : s.A = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr fun l hl => ?_
    have le := (s.center (T.j w)).wall_le hl
    exact hw (top_unique ((bare w l).ge.trans le))
  have := LocallyOfFiniteType.isLocallyNoetherian (a ≫ f)
  apply T.extract hT i (empty ▸ s.center)
  refine eq_of_connected (w := w) i (by rwa [stalk_comap, Ne, map_top_iff]) ?_
  intro v hv
  rw [stalk_comap, Ne, map_top_iff] at hv
  rw [← e, stalk_comap, stalk_comap, h.shield _ hv (bare v) ?_]
  obtain ⟨c,hc⟩ := neat_ker (f := a ≫ f) i v
  refine ⟨c, clean_of_open (hy := (a ≫ f).smoothAt v) T.base ?_⟩
  rw [← stalk_comap, e]
  exact hc

private lemma extract_run [ConnectedSpace U] [Smooth (a ≫ f)] [IsQuasiProjective f]
    (i : U ⟶ W) [IsClosedImmersion i] [Smooth (i ≫ a ≫ f)]
    {I : X.X.IdealSheafData} (r : Run False X I)
    (T : Journey f V a X) (hT : T.Complete ∅)
    (e : I.comap T.j = i.ker) :
    Vertical f V (i ≫ a) := by
  induction r with
  | finish h =>
    obtain ⟨u⟩ := (inferInstance : Nonempty U)
    exact ((range_iff i _).mp (Set.mem_range_self u) (by
      rw [← e, stalk_comap, map_top_iff]
      exact (Scene.good_normal _).mp (h _))).elim
  | step s suit _ ih =>
    by_cases avoids : s.Avoids T.j
    · obtain ⟨T',q⟩ := T.step s avoids
      exact ih T' (q.complete hT (by simp)) ((q.transform _).trans e)
    · obtain ⟨w,ne⟩ := not_forall.mp avoids
      exact first_hit T hT i e s suit ne

end Journey

lemma vertical_connected {W : Scheme.{0}} [ConnectedSpace U]
    (f : B ⟶ Sp k) [IsQuasiProjective f] [Smooth f]
    (a : W ⟶ B) [IsOpenImmersion a]
    (i : U ⟶ W) [IsClosedImmersion i] [Smooth (i ≫ a ≫ f)] :
    Vertical f (Set.range a) (i ≫ a) := by
  obtain ⟨X,T,hT⟩ := vertical_open f a
  exact Journey.extract_run i (X.run False (i.ker.map T.j)) T hT (comap_map _ _)

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Resolution_Horizontal
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.ProjectiveLine.instIsProjectiveπ _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture
attribute [-simp] _root_.AlgebraicGeometry.A1.lift_coord _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.Gm.lift_coord _root_.AlgebraicGeometry.Gm.lift_coord_val _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.Gm.toA1_coord _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.SFT.sectionEquiv_hom _root_.AlgebraicGeometry.SFT.sectionEquiv_pt _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptRes _root_.AlgebraicGeometry.Scheme.pt.eval_conj _root_.AlgebraicGeometry.Scheme.pt.eval_ptRes _root_.AlgebraicGeometry.Sp.pt_conj _root_.AlgebraicGeometry.Sp.unitMap_map_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit_symm _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_sp _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.affineChart_geom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_geom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.unitsChart_geom _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.liftLog_hom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.pull_liftLog _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pre _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pull _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.chart_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_hom_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_inv_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.lift_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_hom_raw _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_inv_coord
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Adding horizontal labels
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

open AlgebraicGeometry CategoryTheory Scheme IdealSheafData

variable {B U : Scheme.{0}} {f : B ⟶ Sp k} {V : Set B} {g : U ⟶ B}
  {X Y : Scene k}

variable {ι : Type} {D : ι → U.IdealSheafData} {S : Set ι} {e : ι → ℕ} {b : ι}
  {T : Journey f V g X} {I : X.X.IdealSheafData}

namespace Journey

lemma Labels.follows (h : T.Labels D S e)
    {s : Step X Y} {T' : Journey f V g Y} (q : T.Follows s T') :
    T'.Labels D S e where
  inj := h.inj
  lt i hi := by rw [s.next]; exact Nat.lt_succ_of_lt (h.lt i hi)
  label i hi := (q.wall _).trans (h.label i hi)
  complete := q.complete h.complete (by rintro ⟨i,hi,eq⟩; exact (h.lt i hi).ne eq)

-- Next horizontal is already good on the interior.

lemma Labels.meets (h : T.Labels D S e) (snc : (g ≫ f).SNC D)
    (hb : b ∉ S) (eq : I.comap T.j = D b) (u : U) :
    Meets (X.border (T.j u)) ∅ (I.stalk (T.j u)) 1 := by
  refine meets_iff.mpr fun L hL _ => ?_
  have free := (h.complete _).mpr (Set.mem_range_self u)
  have ex (l : L) : l.val ∈ e '' S :=
    by_contra fun hn =>
      ((X.border _).mem_active.mp (hL l.property)) (free _ hn)
  choose a ha ea using ex
  let r : Option L → ι
    | none => b
    | some l => a l
  have inj : Function.Injective r := by
    have ne (l) : b ≠ a l := fun h => hb (h.symm ▸ ha l)
    rintro (_|l) (_|m) he
    · rfl
    · exact (ne m he).elim
    · exact (ne l he.symm).elim
    · exact congrArg some (Subtype.ext ((ea l).symm.trans ((congrArg e he).trans (ea m))))
  have := snc.smooth
  have hc := clean_snc (hx := (g ≫ f).smoothAt u) snc inj
  rw [iSup_option, show Nat.card (Option L) = 1 + L.card from by
    simp [Nat.card_eq_fintype_card, add_comm]] at hc
  change CleanAt (X.π.smoothAt (T.j u))
    (I.stalk (T.j u) ⊔ L.sup (fun l => (X.wall l).stalk (T.j u))) _
  apply clean_of_open T.base (hy := (g ≫ f).smoothAt u)
  rw [Ideal.map_sup, ← stalk_comap, eq, Finset.sup_eq_iSup, iSup_subtype', Ideal.map_iSup]
  have he (l : L) :
      ((X.wall l).stalk (T.j u)).map (T.j.mapOs u) = (D (a l)).stalk u := by
    rw [← ea l, ← stalk_comap, h.label _ (ha l)]
  rw [iSup_congr he]
  exact hc

lemma Labels.good (h : T.Labels D S e) (snc : (g ≫ f).SNC D)
    (hb : b ∉ S) (eq : I.comap T.j = D b) (u : U) :
    X.Good True I (T.j u) := by
  have m := h.meets snc hb eq u
  obtain ⟨t,ht⟩ := m.clean.exists_generator
  exact .inr ⟨trivial,t,van_le.mp ht.le,ht.symm ▸ m⟩

open Filter Topology

private lemma clean_eq {x : X.X} {J K : Ideals X} {c : ℕ}
    (hJ : Spread x J) (hK : Spread x K)
    (le : J x ≤ K x) (ne : K x ≠ ⊤) (hc : Clean (J x) c)
    (fr : ∃ᶠ y in 𝓝 x, K y ≠ ⊤ ∧ Clean (K y) c) :
    J x = K x := by
  refine le_antisymm le (by_contra fun hn => ?_)
  have le' := (((hc.neat.isPrime (proper_of_le le ne)).mul_le).mp
    (Ideal.quotBy_mul_le (J := K x))).resolve_right hn
  obtain ⟨y,⟨ny,cy⟩,ly,jy,ry⟩ := (fr.and_eventually
    ((hJ.eventually_le hK le).and
      ((hJ.clean hc).and ((hJ.quot hK).eventually_le hJ le')))).exists
  rw [jy.eq_of_le cy ly ny] at ry
  refine ny (top_unique (le_trans ?_ ry))
  exact Ideal.le_quotBy_iff.mpr Ideal.mul_le_right

lemma Labels.closure (h : T.Labels D S e) (snc : (g ≫ f).SNC D)
    (hb : b ∉ S) (eq : I.comap T.j = D b)
    (good : ∀ x, X.Good True I x) :
    X.CanAdd ((D b).map T.j) := by
  let K := (D b).map T.j
  have eq' : K.comap T.j = D b := comap_map ..
  have le : I ≤ K := le_map_iff_comap_le.mpr eq.le
  intro x
  change Meets (X.border x) ∅ (K.stalk x) _
  by_cases nx : K.stalk x = ⊤
  · rw [nx]; exact meets_top
  obtain ⟨-,r,mr,meets⟩ := (good x).resolve_left (proper_of_le (stalk_mono le x) nx)
  obtain ⟨t,ht,rfl⟩ := Spread.extend_term r
  have cl : x ∈ _root_.closure (T.j '' ((D b).support : Set U)) := by
    have hx : x ∈ ((D b).map T.j).support := (mem_support_iff_stalk_ne_top K).mpr nx
    rw [support_map] at hx
    exact hx
  have e : van (t x) = K.stalk x := by
    apply clean_eq (Spread.principal ht) (Spread.stalk K)
      (van_le.mpr (stalk_mono le x mr)) nx meets.clean
    refine (mem_closure_iff_frequently.mp cl).mono ?_
    rintro _ ⟨u,hu,rfl⟩
    refine ⟨?_,(h.meets snc hb eq' u).clean⟩
    have ne' := (mem_support_iff_stalk_ne_top (D b)).mp hu
    rwa [← eq', stalk_comap, Ne, map_top_iff] at ne'
  rw [← e]
  exact meets

lemma free_add {K : X.X.IdealSheafData} (a : X.CanAdd K)
    (H : Set ℕ) (x : X.X) :
    a.scene.Free (insert X.n H) x ↔ X.Free H x := by
  change (∀ l, l ∉ insert X.n H → (X.more K l).stalk x = ⊤) ↔ _
  simp only [Set.mem_insert_iff, not_or]
  constructor
  · intro h l hl
    by_cases he : l = X.n
    · exact X.past x l he.ge
    have := h l ⟨he,hl⟩
    rwa [Scene.more, ite_eq_right he] at this
  · rintro h l ⟨he,hl⟩
    rw [Scene.more, ite_eq_right he, h l hl]

end Journey

namespace Journey.Labels

lemma add (h : T.Labels D S e) (hb : b ∉ S)
    {K : X.X.IdealSheafData} (a : X.CanAdd K) (eq : K.comap T.j = D b) :
    Horizontal f V g D (insert b S) := by
  classical
  let l := Function.update e b X.n
  have lb : l b = X.n := Function.update_self ..
  have old (i) (hi : i ∈ S) : l i = e i :=
    Function.update_of_ne (fun (he : i = b) => hb (he ▸ hi)) ..
  let R : Journey f V g a.scene := {
    p := T.p, proj := T.proj, «over» := T.over, j := T.j, op := T.op
    comm := T.comm, interior := T.interior, ample := T.ample }
  refine ⟨_,R,l,?_,?_,?_,?_⟩
  · rw [Set.injOn_insert hb, lb, Set.image_congr old]
    exact ⟨h.inj.congr (fun i hi => (old i hi).symm),
      by rintro ⟨i,hi,eq⟩; exact (h.lt i hi).ne eq⟩
  · rintro i (hi|hi)
    · rw [hi, lb]; exact Nat.lt_succ_self _
    · rw [old i hi]; exact Nat.lt_succ_of_lt (h.lt i hi)
  · intro i hi
    change (X.more K (l i)).comap T.j = D i
    rcases hi with hi|hi
    · rw [hi, lb, Scene.more, ite_eq_left rfl, eq]
    · rw [old i hi, Scene.more, ite_eq_right (h.lt i hi).ne, h.label i hi]
  · rw [Set.image_insert_eq, lb, Set.image_congr old]
    exact fun x => (free_add a _ x).trans (h.complete x)

/-- The gentle principalization of the closure can be run away from the interior.
At the end the label extends as an additional wall. -/
lemma run [IsQuasiProjective f] (h : T.Labels D S e) (snc : (g ≫ f).SNC D)
    (hb : b ∉ S) (eq : I.comap T.j = D b)
    (r : Run True X I) :
    Horizontal f V g D (insert b S) := by
  induction r with
  | finish good =>
    exact h.add hb (h.closure snc hb eq good) (comap_map ..)
  | step s suit _ ih =>
    obtain ⟨_,q⟩ := T.step s (fun u => suit.avoids _ (h.good snc hb eq u))
    exact ih (h.follows q) ((q.transform _).trans eq)

end Journey.Labels

lemma Vertical.horizontal [IsQuasiProjective f] (v : Vertical f V g)
    (snc : (g ≫ f).SNC D) (S : Set ι) : Horizontal f V g D S := by
  have := snc.finite
  refine Set.Finite.induction_on S S.toFinite ?_ ?_
  · obtain ⟨X,T,hT⟩ := v
    exact ⟨X,T,fun _ => 0, Set.injOn_empty _, by simp, by simp, by rwa [Set.image_empty]⟩
  · rintro b S hb _ ⟨X,T,e,h⟩
    exact h.run snc hb (comap_map ..) (X.run True _)

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Spectral_Basic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Spectral spaces via ultrafilters

Helpers for spectral spaces and their inverse limits. In a spectral space each
ultrafilter has a unique limit in the patch (constructible) topology, characterized
by compact opens. Conversely one can show a space is spectral by exhibiting would-be
patch limits satisfying this characterization at least on a subbasis.

This elementwise presentation is also handy to show a patch-closed subset or an
inverse limit is spectral. We offer a basic API for patch-closed sets, always on the
same carrier to limit the amount of type-changing.

We work primarily over spectral spaces (can localize on the base first).
-/

section
noncomputable section

open Topology TopologicalSpace Set Filter

namespace OAI.NumberTheory.Transcendence.Spectral

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-! ## Patch-closed sets -/

theorem IsPatchClosed.mem_closure_iff [SpectralSpace X] {s : Set X} (hs : IsPatchClosed s)
    {x : X} : x ∈ closure s ↔ ∃ y ∈ s, y ⤳ x := by
  constructor
  · intro hx
    obtain ⟨u, hu, hx⟩ := mem_closure_iff_ultrafilter.mp hx
    exact ⟨_, isPatchClosed_iff_lim.mp hs u hu, (isLimit_lim u).specializes hx⟩
  · rintro ⟨_, hy, h⟩
    exact h.mem_closed isClosed_closure (subset_closure hy)

end OAI.NumberTheory.Transcendence.Spectral
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Smooth_DimensionSmooth
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.PSpace.compactSpace_absolute _root_.AlgebraicGeometry.SFT.instCompactSpaceCarrierCarrierCommRingCatX _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.Hom.t2Space_an _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.Scheme.pt.complexPlots _root_.AlgebraicGeometry.Scheme.pt.complexTopology _root_.AlgebraicGeometry.Scheme.pt.t2Space _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Regularity and relative dimension of smooth schemes

For points over fields: smooth implies regular; converse over perfect fields.
Relative dimension equals dimension plus codimension.

Also:
* coordinate-vs-cotangent-space criterion;
* relative dimension formula over more general noetherian bases;
* irreducible components of smooth schemes are open.
-/

section

open CategoryTheory IsLocalRing

namespace AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}} {x : X} {ι : Type*}
variable {R : Type u} [CommRing R] {k : Type u} [Field k]

namespace Scheme

section Components

open TopologicalSpace Topology

/-- Domain stalk gives a unique largest generization. -/
lemma exists_top_ge (x : X) [IsDomain (X.Os x)] :
    ∃ η : X, x ≤ η ∧ ∀ y, x ≤ y → y ≤ η := by
  let i : Sp (X.Os x) ⟶ X := (X.ptOs x).hom
  have hr (y : X) : y ∈ Set.range i ↔ x ≤ y := Set.ext_iff.mp range_fromSpecStalk y
  refine ⟨i ⊤,(hr _).mp (Set.mem_range_self _),fun y hy => ?_⟩
  obtain ⟨z,rfl⟩ := (hr y).mpr hy
  exact (show (⊤ : Sp _) ⤳ z from (show z ≤ ⊤ from le_top)).map i.continuous

lemma le_max_of_ge [IsDomain (X.Os x)]
    {y η : X} (hy : x ≤ y) (hη : x ≤ η) (hm : IsMax η) : y ≤ η := by
  obtain ⟨_,_,htop⟩ := exists_top_ge x
  exact (htop y hy).trans (hm (htop η hη))

lemma isMax_iff_generic : IsMax x ↔ x ∈ genericPoints X := by
  refine ⟨fun hm => ⟨isIrreducible_singleton.closure, ?_⟩, fun h y hy =>
    specializes_iff_closure_subset.mpr (h.2 isIrreducible_singleton.closure
      (specializes_iff_closure_subset.mp hy))⟩
  intro s hs hx
  have he : closure {hs.genericPoint} = closure s := hs.isGenericPoint_genericPoint_closure
  have hle : x ≤ hs.genericPoint :=
    specializes_iff_closure_subset.mpr (hx.trans (subset_closure.trans he.ge))
  exact subset_closure.trans (he.ge.trans (specializes_iff_closure_subset.mp (hm hle)))

lemma component_iff {s : Set X} :
    s ∈ irreducibleComponents X ↔ ∃ η, IsMax η ∧ closure {η} = s := by
  constructor
  · intro h
    have e := h.1.closure_genericPoint (isClosed_of_mem_irreducibleComponents _ h)
    exact ⟨_,isMax_iff_generic.mpr (show closure _ ∈ _ from e ▸ h),e⟩
  · rintro ⟨η,hη,rfl⟩; exact isMax_iff_generic.mp hη

open OAI.NumberTheory.Transcendence.Spectral in
lemma mem_closure_open_iff [IsLocallyNoetherian X] {s : Set X} (hs : IsOpen s) :
    x ∈ closure s ↔ ∃ y ∈ s, x ≤ y := by
  refine ⟨?_,fun ⟨y,hy,hxy⟩ => (show y ⤳ x from hxy).mem_closed isClosed_closure
    (subset_closure hy)⟩
  intro hx
  obtain ⟨i,a,rfl⟩ := X.affineCover.exists_eq x
  let f := X.affineCover.f i
  have : IsNoetherian (X.affineCover.X i) := {}
  have : SpectralSpace (X.affineCover.X i) := ⟨⟩
  have ha : a ∈ closure (f ⁻¹' s) := by
    rw [← f.isOpenEmbedding.isOpenMap.preimage_closure_eq_closure_preimage f.continuous]
    exact hx
  obtain ⟨b,hb,h⟩ := (isPatchClosed_of_isOpen (hs.preimage f.continuous)
    (NoetherianSpace.isCompact _)).mem_closure_iff.mp ha
  exact ⟨_,hb,h.map f.continuous⟩

variable [IsLocallyNoetherian X]

lemma mem_interior_closed_iff {s : Set X} (hs : IsClosed s) :
    x ∈ interior s ↔ ∀ y, x ≤ y → y ∈ s := by
  rw [← Set.notMem_compl_iff, ← closure_compl, mem_closure_open_iff hs.isOpen_compl]
  simp only [Set.mem_compl_iff, not_exists]
  exact forall_congr' fun _ => by tauto

lemma mem_interior_component [IsDomain (X.Os x)] {s : Set X}
    (hs : s ∈ irreducibleComponents X) (hx : x ∈ s) :
    x ∈ interior s := by
  obtain ⟨η,hη,rfl⟩ := component_iff.mp hs
  exact (mem_interior_closed_iff isClosed_closure).mpr fun y hy =>
    specializes_iff_mem_closure.mp (le_max_of_ge hy (specializes_iff_mem_closure.mpr hx) hη)

lemma isClopen_component (h : ∀ x, IsDomain (X.Os x))
    {s : Set X} (hs : s ∈ irreducibleComponents X) : IsClopen s := by
  have ho : IsOpen s := isOpen_iff_mem_nhds.mpr fun _ hx =>
    mem_interior_iff_mem_nhds.mp (mem_interior_component hs hx)
  exact ⟨isClosed_of_mem_irreducibleComponents _ hs, ho⟩

lemma connectedComponent_eq (h : ∀ x, IsDomain (X.Os x))
    {s : Set X} (hs : s ∈ irreducibleComponents X) (hx : x ∈ s) :
    _root_.connectedComponent x = s :=
  ((isClopen_component h hs).connectedComponent_subset hx).antisymm
    (hs.1.2.isPreconnected.subset_connectedComponent hx)

end Components

namespace Hom
variable (f : X ⟶ Sp k) [Smooth f]
include f

lemma isClopen_component_of_smooth {s : Set X} (hs : s ∈ irreducibleComponents X) :
    IsClopen s :=
  have := LocallyOfFiniteType.isLocallyNoetherian f
  isClopen_component f.isDomain_os hs

end Hom
end Scheme
end AlgebraicGeometry
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Resolution_Vertical
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.ProjectiveLine.instIsClosedImmersionMk _root_.AlgebraicGeometry.ProjectiveLine.instIsProjectiveπ _root_.AlgebraicGeometry.ProjectiveLine.instIsProperπ _root_.AlgebraicGeometry.SFT.instCompactSpaceCarrierCarrierCommRingCatX _root_.AlgebraicGeometry.SFT.instIsIsoPost _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instNonemptyAmbient
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Vertical models: assembling the connected components
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

open AlgebraicGeometry CategoryTheory Scheme IdealSheafData

variable {B U : Scheme.{0}} {f : B ⟶ Sp k} {V : Set B} {g : U ⟶ B}
  {X Y : Scene k}

open Limits

variable {ι : Type} [Finite ι]

attribute [local instance] sigma_open sigma_closed

namespace Vertical

lemma of_iso {U' : Scheme.{0}} (e : U' ⟶ U) [IsIso e] (h : Vertical f V (e ≫ g)) :
    Vertical f V g := by
  obtain ⟨X,T,hT⟩ := h
  have range : Set.range (inv e ≫ T.j) = Set.range T.j := by
    change Set.range (T.j ∘ inv e) = _
    rw [Set.range_comp, (inv e).surjective.range_eq, Set.image_univ]
  let R : Journey f V g X := {
    T with
    j := inv e ≫ T.j
    op := inferInstance
    comm := by rw [Category.assoc, T.comm, IsIso.inv_hom_id_assoc]
    interior := range.trans T.interior
    ample := by rw [range]; exact T.ample }
  exact ⟨X,R,fun x => (hT x).trans (Set.ext_iff.mp range.symm x)⟩

private lemma of_coproduct (Z : ι → Scene k)
    (π : (∐ fun i => (Z i).X) ⟶ Sp k) [Smooth π]
    (base : ∀ i, Sigma.ι _ i ≫ π = (Z i).π)
    (p : (∐ fun i => (Z i).X) ⟶ B) [IsProjective p] («over» : p ≫ f = π)
    (j : U ⟶ ∐ fun i => (Z i).X) [IsOpenImmersion j] (comm : j ≫ p = g)
    (interior : Set.range j = p ⁻¹' V)
    (ample : AmpleUnit V → AmpleUnit (Set.range j))
    (bare : ∀ i x, ((Z i).border x).Bare ↔ Sigma.ι (fun i => (Z i).X) i x ∈ Set.range j) :
    Vertical f V g := by
  let Y := fun i => (Z i).X
  have comp : CompactSpace (∐ Y :) := by
    have c (i) : CompactSpace (Y i) := (Z i).compact
    exact (sigmaMk Y).compactSpace
  obtain ⟨n,hn⟩ := (Set.finite_range fun i => (Z i).n).bddAbove
  choose w e using fun l => sigma_ideal (X := Y) fun i => (Z i).wall l
  have top (l i x) : (w l).stalk (Sigma.ι Y i x) = ⊤ ↔
      ((Z i).wall l).stalk x = ⊤ := by
    rw [← e, stalk_comap, map_top_iff]
  have past (y) (l) (hl : n ≤ l) : (w l).stalk y = ⊤ := by
    obtain ⟨i,x,rfl⟩ := sigma_cover y
    exact (top l i x).mpr ((Z i).past x l ((hn (Set.mem_range_self i)).trans hl))
  have clean (y) (T : Finset ℕ) :
      CleanAt (π.smoothAt y) (T.sup fun l => (w l).stalk y) T.card := by
    obtain ⟨i,x,rfl⟩ := sigma_cover y
    apply clean_of_open (base i) (hy := (Z i).π.smoothAt x)
    dsimp only [Y] at e ⊢
    simp_rw [Finset.sup_eq_iSup, Ideal.map_iSup, ← stalk_comap, e, ← Finset.sup_eq_iSup]
    exact (Z i).cleanAt x T
  let X : Scene k := {
    X := ∐ Y, π := π, n := n, wall := w, past := past, clean := clean }
  let R : Journey f V g X := {
    p := p, proj := inferInstanceAs (IsProjective p), «over» := «over», j := j
    op := inferInstanceAs (IsOpenImmersion j)
    comm := comm, interior := interior, ample := ample }
  refine ⟨_,R,fun y => ?_⟩
  rw [Scene.free_empty]
  change (∀ l, (w l).stalk y = ⊤) ↔ y ∈ Set.range j
  obtain ⟨i,x,rfl⟩ := sigma_cover (X := Y) y
  exact (forall_congr' (fun l => top l i x)).trans (bare i x)

lemma sigma {W : ι → Scheme.{0}} {g : (∐ W) ⟶ B}
    (h : ∀ i, Vertical f V (Sigma.ι W i ≫ g)) :
    Vertical f V g := by
  choose Z R hR using h
  let Y := fun i => (Z i).X
  let p : (∐ Y) ⟶ B := Sigma.desc (fun i => (R i).p)
  let π : (∐ Y) ⟶ Sp k := Sigma.desc (fun i => (Z i).π)
  let j := Sigma.desc (fun i => (R i).j ≫ Sigma.ι Y i)
  have base (i) : Sigma.ι Y i ≫ π = (Z i).π := Sigma.ι_desc ..
  have po (i) : Sigma.ι Y i ≫ p = (R i).p := Sigma.ι_desc ..
  have jo (i) : Sigma.ι W i ≫ j = (R i).j ≫ Sigma.ι Y i := Sigma.ι_desc ..
  have localSmooth : IsZariskiLocalAtSource (@Smooth : MorphismProperty Scheme.{0}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.Smooth)
  have : Smooth π := IsZariskiLocalAtSource.sigmaDesc (P := @Smooth)
    (fun i => (Z i).smooth)
  have : IsProjective p :=
    (IsProjective.iff_clopen_cover p _ sigma_cover).mpr fun i => by
      rw [po]; exact (R i).proj
  have : IsOpenImmersion j := by
    apply isOpenImmersion_sigmaDesc
    intro i l ne
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,rfl⟩ ⟨y,e⟩
    exact ne (congrArg Sigma.fst ((sigmaι_eq_iff Y i l _ _).mp e.symm))
  have «over» : p ≫ f = π :=
    Sigma.hom_ext _ _ fun i => by rw [← Category.assoc, po, base, (R i).over]
  have comm : j ≫ p = g :=
    Sigma.hom_ext _ _ fun i => by
      rw [← Category.assoc, jo, Category.assoc, po, (R i).comm]
  have range (i x) : Sigma.ι Y i x ∈ Set.range j ↔ x ∈ Set.range (R i).j := by
    constructor
    · rintro ⟨u,e⟩
      obtain ⟨l,v,rfl⟩ := sigma_cover u
      rw [← Hom.comp_apply, jo, Hom.comp_apply] at e
      cases (sigmaι_eq_iff ..).mp e
      exact Set.mem_range_self _
    · rintro ⟨u,rfl⟩
      rw [← Hom.comp_apply, ← jo, Hom.comp_apply]
      exact Set.mem_range_self _
  refine of_coproduct Z π base p «over» j comm ?_ ?_ ?_
  · apply Set.ext
    intro y
    obtain ⟨i,x,rfl⟩ := sigma_cover y
    change _ ↔ p (Sigma.ι Y i x) ∈ V
    rw [range, (R i).interior, ← Hom.comp_apply, po]
    rfl
  · intro hv
    refine sigma_ample (X := Y) fun i => ?_
    rw [show (Sigma.ι Y i) ⁻¹' Set.range j = _ from Set.ext (range i)]
    exact (R i).ample hv
  · exact fun i x => ((R i).bare_iff (hR i) x).trans (range i x).symm

end Vertical

lemma vertical {W : Scheme.{0}}
    (f : B ⟶ Sp k) [IsQuasiProjective f] [Smooth f]
    (a : W ⟶ B) [IsOpenImmersion a]
    (i : U ⟶ W) [IsClosedImmersion i] [Smooth (i ≫ a ≫ f)] :
    Vertical f (Set.range a) (i ≫ a) := by
  have := LocallyOfFiniteType.isLocallyNoetherian f
  have : QuasiCompact f := IsQuasiProjective.quasiCompact
  let u := i ≫ a ≫ f
  have := LocallyOfFiniteType.isLocallyNoetherian u
  have := QuasiCompact.compactSpace_of_compactSpace u
  have : AlgebraicGeometry.IsNoetherian U := {}
  have := AlgebraicGeometry.IsNoetherian.noetherianSpace (X := U)
  let I := irreducibleComponents U
  have : Finite I := TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  have cl (c : I) := u.isClopen_component_of_smooth c.property
  let O (c : I) : U.Opens := ⟨_,(cl c).isOpen⟩
  let Z (c : I) : Scheme := O c
  let e : (∐ Z) ⟶ U := Sigma.desc (fun c => (O c).ι)
  have : IsIso e := by
    rw [isIso_iff_isOpenImmersion_and_surjective]
    constructor
    · apply isOpenImmersion_sigmaDesc
      intro c d ne
      apply Set.disjoint_left.mpr
      intro x (hx : x ∈ Set.range (O c).ι) (hd : x ∈ Set.range (O d).ι)
      rw [Opens.range_ι] at hx hd
      exact ne (Subtype.ext
        ((Scheme.connectedComponent_eq u.isDomain_os c.property hx).symm.trans
          (Scheme.connectedComponent_eq u.isDomain_os d.property hd)))
    · refine ⟨fun x => ?_⟩
      let c : I := ⟨_,irreducibleComponent_mem_irreducibleComponents x⟩
      let y : Z c := (⟨x,mem_irreducibleComponent⟩ : O c)
      refine ⟨Sigma.ι Z c y, (Hom.comp_apply (Sigma.ι Z c) e y).symm.trans ?_⟩
      exact congrArg (fun f : Z c ⟶ U => f y) (Sigma.ι_desc _ _)
  apply Vertical.of_iso e
  apply Vertical.sigma
  intro c
  have : IsClosedImmersion (O c).ι := by
    apply IsClosedImmersion.of_isPreimmersion
    rw [Opens.range_ι]
    exact (cl c).isClosed
  have : Smooth (((O c).ι ≫ i) ≫ a ≫ f) := by
    rw [Category.assoc]; infer_instance
  have : ConnectedSpace (Z c) :=
    isConnected_iff_connectedSpace.mp c.property.1.isConnected
  rw [← Category.assoc, show Sigma.ι Z c ≫ e = _ from Sigma.ι_desc .., ← Category.assoc]
  exact vertical_connected f a ((O c).ι ≫ i)

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Smooth_Split
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.PSpace.compactSpace_absolute _root_.AlgebraicGeometry.ProjectiveLine.instIsClosedImmersionMk _root_.AlgebraicGeometry.ProjectiveLine.instIsProperπ _root_.AlgebraicGeometry.SFT.instCompactSpaceCarrierCarrierCommRingCatX _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture
attribute [-simp] _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.PSpace.generates_pull_X_hom _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Scheme.Hom.isUnit_rawMap _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.pt.eval_conj _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.AlgebraicGeometry.Scheme.unitOpen_coe_unit _root_.AlgebraicGeometry.Scheme.unitOpen_mul _root_.AlgebraicGeometry.Scheme.unitOpen_one _root_.AlgebraicGeometry.Scheme.unitOpen_zero _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.pull_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.scale_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principalLine_mul _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.chart_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_hom_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_inv_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.lift_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_hom_raw _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_inv_coord
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Splitting SNC labels

A label can be split into disjoint pieces without changing the SNC
property. Over a field, we can split into irreducible labels (assuming
quasi-compact to ensure finiteness). We can also compute equations of
all Cartier divisors supported in the union as monomials in the labels.
-/

section

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.Scheme
open IdealSheafData

universe u
variable {X Y : Scheme.{u}}
variable {ι κ μ : Type*}

namespace IdealSheafData

namespace Splitting

variable {D : ι → X.IdealSheafData} {E : κ → X.IdealSheafData} {p : κ → ι}

lemma sum_right (h : Splitting D E p) (H : μ → X.IdealSheafData) :
    Splitting (Sum.elim H D) (Sum.elim H E) (Sum.map id p) where
  mem_iff i x := by cases i <;> simp [h.mem_iff]
  unique {j j' x} := by
    cases j <;> cases j' <;> simp
    · exact fun h _ _ => h
    · exact h.unique
  stalk {j x} := by cases j <;> simp; exact h.stalk

lemma forall_notMem (h : Splitting D E p) (x : X) :
    (∀ i, x ∉ (D i).support) ↔ ∀ j, x ∉ (E j).support :=
  ⟨fun g j hx => g _ ((h.mem_iff _ x).mpr ⟨j,rfl,hx⟩), fun g i hx => by
    obtain ⟨j,-,hj⟩ := (h.mem_iff _ x).mp hx
    exact g j hj⟩

open Filter Topology

lemma eventually_stalk [Finite κ] (h : Splitting D E p) {j : κ} {x : X}
    (hx : x ∈ (E j).support) :
    ∀ᶠ y in 𝓝 x, (E j).stalk y = (D (p j)).stalk y := by
  have hev : ∀ᶠ y in 𝓝 x, ∀ k, y ∈ (E k).support → x ∈ (E k).support := by
    rw [eventually_all]
    intro k
    by_cases hk : x ∈ (E k).support
    · exact .of_forall (fun _ _ => hk)
    · filter_upwards [(E k).support.isClosed.isOpen_compl.mem_nhds hk] with y hy
      exact fun g => False.elim (hy g)
  filter_upwards [hev] with y hy
  by_cases he : y ∈ (E j).support
  · exact h.stalk he
  · have hd : y ∉ (D (p j)).support := by
      rw [h.mem_iff]
      rintro ⟨k,hk,g⟩
      exact he (h.unique hk (hy k g) hx ▸ g)
    simp [mem_support_iff_stalk_ne_top] at he hd
    exact he.trans hd.symm

lemma sncAt_iff [Finite ι] [Finite κ] (h : Splitting D E p) {f : X ⟶ Y} {x : X} :
    f.SNCAt x D ↔ f.SNCAt x E := by
  constructor
  · intro hd
    exact hd.of_eventually_eq (e := fun j => p j)
      (fun j j' he => Subtype.ext (h.unique he j.property j'.property))
      (fun j => h.eventually_stalk j.property)
  · intro he
    choose q hq hm using fun i : Hom.active x D => (h.mem_iff _ _).mp i.property
    exact he.of_eventually_eq (e := q)
      (fun i i' e => Subtype.ext (by rw [← hq i, ← hq i', e]))
      (fun i => (h.eventually_stalk (hm i)).mono (by rw [hq i]; exact fun _ => Eq.symm))

lemma snc_iff [Finite ι] [Finite κ] (h : Splitting D E p) {f : X ⟶ Y} :
    f.SNC D ↔ f.SNC E := by
  simp only [Hom.snc_iff,h.sncAt_iff]

lemma reindex (h : Splitting D E p) (e : μ ≃ κ) : Splitting D (E ∘ e) (p ∘ e) where
  mem_iff i x := (h.mem_iff i x).trans (e.exists_congr_right.symm)
  unique he hx hy := e.injective (h.unique he hx hy)
  stalk hx := h.stalk hx

end Splitting

lemma exists_open_piece (I : X.IdealSheafData) (U : I.subscheme.Opens)
    (hu : IsClosed (U : Set I.subscheme)) :
    ∃ J : X.IdealSheafData, (J.support : Set X) = I.subschemeι '' U ∧
      ∀ x ∈ J.support, J.stalk x = I.stalk x := by
  have : IsClosedImmersion U.ι := .of_isPreimmersion _ (by rwa [U.range_ι])
  let i := U.ι ≫ I.subschemeι
  refine ⟨i.ker, ?_, ?_⟩
  · rw [Hom.support_ker,i.isClosedEmbedding.isClosed_range.closure_eq]
    change Set.range (I.subschemeι ∘ U.ι) = _
    rw [Set.range_comp,U.range_ι]
  · intro x hx
    obtain ⟨y,rfl⟩ := (i.mem_support_ker _).mp hx
    have e : I.stalk (i y) = RingHom.ker (I.subschemeι.mapOs (U.ι y)) := by
      simpa using! I.subschemeι.stalk_ker (U.ι y)
    rw [Hom.stalk_ker,e]
    unfold i
    rw [Hom.comp_mapOs]
    exact RingHom.ker_comp_of_injective _ (U.ι.bijective_mapOs_flat y).injective

lemma exists_splitting [Finite ι] [IsNoetherian X] (D : ι → X.IdealSheafData)
    (hd : ∀ i z, IsDomain ((D i).subscheme.Os z)) :
    ∃ (n : ℕ) (E : Fin n → X.IdealSheafData) (p : Fin n → ι), Splitting D E p ∧
      ∀ j, IsIrreducible ((E j).support : Set X) := by
  have (i : ι) : IsNoetherian (D i).subscheme := by
    have := LocallyOfFiniteType.isLocallyNoetherian (D i).subschemeι
    have : CompactSpace (D i).subscheme :=
      (D i).subschemeι.isClosedEmbedding.compactSpace
    exact {}
  have (i : ι) : Finite (irreducibleComponents (D i).subscheme) :=
    NoetherianSpace.finite_irreducibleComponents
  choose J hJ hs using fun (i : ι) (z : irreducibleComponents (D i).subscheme) =>
    exists_open_piece (D i) ⟨z.val,(isClopen_component (hd i) z.property).isOpen⟩
      (isClopen_component (hd i) z.property).isClosed
  let A := Σ i : ι, irreducibleComponents (D i).subscheme
  let E : A → X.IdealSheafData := fun a => J a.1 a.2
  have hr (i z) : ((J i z).support : Set X) = (D i).subschemeι '' z.val := hJ i z
  have split : Splitting D E Sigma.fst := by
    refine ⟨?_,?_,fun hx => hs _ _ _ hx⟩
    · intro i x
      constructor
      · intro hx
        obtain ⟨y,rfl⟩ := (D i).range_subschemeι.ge hx
        exact ⟨⟨i,⟨_,irreducibleComponent_mem_irreducibleComponents y⟩⟩,rfl,
          (hr i _).ge ⟨y,mem_irreducibleComponent,rfl⟩⟩
      · rintro ⟨⟨_,z⟩,rfl,hx⟩
        obtain ⟨y,-,rfl⟩ := (hr _ z).le hx
        exact range_subschemeι _ |>.le (Set.mem_range_self _)
    · rintro ⟨i,z⟩ ⟨i',z'⟩ x (h : i = i') hx hx'
      subst i'
      obtain ⟨y,hy,rfl⟩ := (hr i z).le hx
      obtain ⟨y',hy',he⟩ := (hr i z').le hx'
      obtain rfl := (D i).subschemeι.isEmbedding.injective he
      have : z = z' := Subtype.ext
        ((connectedComponent_eq (hd i) z.property hy).symm.trans
          (connectedComponent_eq (hd i) z'.property hy'))
      subst z'
      rfl
  let e := (Finite.equivFin A).symm
  refine ⟨_,_,_,split.reindex e,fun j => ?_⟩
  change IsIrreducible ((J _ (e j).2).support : Set X)
  rw [hr]
  exact (e j).2.property.1.image _ (Hom.continuous _).continuousOn

end IdealSheafData

namespace Hom.SNC

lemma smooth_label {f : X ⟶ Y} {D : ι → X.IdealSheafData}
    (h : f.SNC D) (i : ι) : Smooth ((D i).subschemeι ≫ f) :=
  (smoothIdeal_iff.mp (h.smoothIdeal_mem i)).1

variable {k : Type u} [Field k] {f : X ⟶ Sp k} {D : ι → X.IdealSheafData}

lemma split [CompactSpace X] (h : f.SNC D) :
    ∃ (n : ℕ) (E : Fin n → X.IdealSheafData) (p : Fin n → ι),
      f.SNC E ∧ (∀ j, IsIrreducible ((E j).support : Set X)) ∧ Splitting D E p := by
  have := h.finite
  have := h.smooth
  have := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsNoetherian X := {}
  obtain ⟨n,E,p,g,r⟩ := exists_splitting D (fun i =>
    have := h.smooth_label i
    ((D i).subschemeι ≫ f).isDomain_os)
  exact ⟨n,E,p,g.snc_iff.mp h,r,g⟩

lemma split_right [CompactSpace X] {H : κ → X.IdealSheafData}
    (h : f.SNC (Sum.elim H D)) :
    ∃ (n : ℕ) (E : Fin n → X.IdealSheafData) (p : Fin n → ι),
      f.SNC (Sum.elim H E) ∧ (∀ j, IsIrreducible ((E j).support : Set X)) ∧ Splitting D E p := by
  have hd : f.SNC D := h.restrict Sum.inr_injective
  have := hd.finite
  have := (h.restrict Sum.inl_injective).finite
  obtain ⟨n,E,p,-,r,g⟩ := hd.split
  exact ⟨n,E,p,(g.sum_right H).snc_iff.mp h,r,g⟩

end Hom.SNC

end AlgebraicGeometry.Scheme
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Resolution_Output
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.ProjectiveLine.instIsProjectiveπ _root_.AlgebraicGeometry.SFT.instCompactSpaceCarrierCarrierCommRingCatX _root_.AlgebraicGeometry.SFT.instMonoClosedImm _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Read off a model
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

open AlgebraicGeometry CategoryTheory Scheme IdealSheafData

variable {U B : Scheme.{0}} {f : B ⟶ Sp k} {g : U ⟶ B} {u : U ⟶ Sp k}
    {ι : Type} {D : ι → U.IdealSheafData}

omit [CharZero k] in
lemma Model.resolves_of [Mono g] (M : Model u) {p : M.Y ⟶ B}
    [IsProjective p] (hp : p ≫ f = M.π) (hj : M.j ≫ p = g)
    (sub : p ⁻¹' Set.range g ⊆ Set.range M.j) :
    M.Resolves g f p where
  projective := inferInstance
  projective_comp _ := by rw [← hp]; infer_instance
  «over» := hp
  comm := hj
  preimage := sub.antisymm (by
    rintro _ ⟨x,rfl⟩
    rw [Set.mem_preimage, ← Hom.comp_apply, hj]
    exact Set.mem_range_self _)
  isPullback := by
    refine IsPullback.mk' (by rw [hj, Category.id_comp])
      (fun _ _ _ h _ => (cancel_mono M.j).mp h) ?_
    intro Z a b e
    have le : Set.range a ⊆ Set.range M.j := by
      rintro _ ⟨x,rfl⟩
      apply sub
      rw [Set.mem_preimage, ← Hom.comp_apply, e, Hom.comp_apply]
      exact Set.mem_range_self _
    refine ⟨_,IsOpenImmersion.lift_fac _ _ le,?_⟩
    rw [Category.comp_id, ← cancel_mono g, ← e, ← hj,
      ← Category.assoc, IsOpenImmersion.lift_fac]

private lemma output {X : Scene k} {V : Set B}
    [IsQuasiProjective f] [Mono g] [Finite ι] (eq : g ≫ f = u)
    (T : Journey f V g X) {e : ι → ℕ} (h : T.Labels D Set.univ e) :
    ∃ (M : Model u) (p : M.Y ⟶ B), M.Resolves g f p ∧ M.Extends D ∧
      (AmpleUnit V → AmpleUnit (Set.range M.j)) := by
  let J := {i // i < X.n ∧ i ∉ e '' Set.univ}
  have : Finite J :=
    Finite.of_injective (fun i => (⟨i.val,i.property.1⟩ : Fin X.n))
      (fun i j he => Subtype.ext (congrArg Fin.val he))
  let H := X.wall ∘ e
  let A : J → X.X.IdealSheafData := X.wall ∘ Subtype.val
  let w : ι ⊕ J → ℕ := Sum.elim e Subtype.val
  have snc : X.π.SNC (Sum.elim H A) := by
    have inj : Function.Injective w := by
      rintro (i|i) (j|j) he
      · exact congrArg Sum.inl (h.inj trivial trivial he)
      · exact (j.property.2 ⟨i,trivial,he⟩).elim
      · exact (i.property.2 ⟨j,trivial,he.symm⟩).elim
      · exact congrArg Sum.inr (Subtype.ext he)
    rw [show Sum.elim H A = X.wall ∘ w from funext fun i => by cases i <;> rfl]
    exact X.snc inj
  obtain ⟨n,E,_,snc',ir,split⟩ := snc.split_right
  have vs : X.π.SNC E := snc'.restrict Sum.inr_injective
  have range (x) : x ∈ Set.range T.j ↔ ∀ i, x ∉ (E i).support := by
    rw [← split.forall_notMem, ← h.complete]
    simp only [mem_support_iff_stalk_ne_top, not_not]
    refine ⟨fun hx i => hx i i.property.2, fun hx i hi => ?_⟩
    rcases lt_or_ge i X.n with lt|le
    · exact hx ⟨i,lt,hi⟩
    · exact X.past x i le
  have dense : DenseRange T.j := by
    refine (isCartier_prod (s := Finset.univ) (fun i _ => vs.isCartier i)).dense_compl.mono ?_
    exact fun x hx => (range x).mpr fun i hi =>
        hx (mem_support_prod.mpr ⟨i,Finset.mem_univ i,hi⟩)
  let M : Model u := {
    Y := X.X, π := X.π, quasiProjective := T.qp
    j := T.j, «over» := T.base.trans eq, dense := dense
    n := n, V := E, snc := vs, irreducible := ir, range := range }
  refine ⟨M,T.p,?_,⟨H,fun i => h.label i trivial,snc'⟩,T.ample⟩
  let p : M.Y ⟶ B := T.p
  have : IsProjective p := T.proj
  apply M.resolves_of (p := p) T.over T.comm
  change T.p ⁻¹' Set.range g ⊆ Set.range T.j
  rw [T.interior]
  refine Set.preimage_mono ?_
  rintro _ ⟨x,rfl⟩
  have hx := Set.ext_iff.mp T.interior (T.j x)
  rw [Set.mem_preimage, ← Hom.comp_apply, T.comm] at hx
  exact hx.mp (Set.mem_range_self _)

/-- Flexible form with a chosen smooth ambient and interior chart. -/
theorem embedded {W : Scheme.{0}}
    (f : B ⟶ Sp k) [IsQuasiProjective f] [Smooth f]
    (a : W ⟶ B) [IsOpenImmersion a]
    (i : U ⟶ W) [IsClosedImmersion i]
    (eq : (i ≫ a) ≫ f = u) (snc : u.SNC D) :
    ∃ (M : Model u) (p : M.Y ⟶ B), M.Resolves (i ≫ a) f p ∧ M.Extends D ∧
      (AmpleUnit (Set.range a) → AmpleUnit (Set.range M.j)) := by
  subst u
  have : Smooth (i ≫ a ≫ f) := by rw [← Category.assoc]; exact snc.smooth
  obtain ⟨_,T,_,h⟩ := (vertical f a i).horizontal snc Set.univ
  have := snc.finite
  exact output rfl T h

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Resolution_Main
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.ProjectiveLine.instIsClosedImmersionMk _root_.AlgebraicGeometry.ProjectiveLine.instIsProjectiveπ _root_.AlgebraicGeometry.ProjectiveLine.instIsProperπ _root_.AlgebraicGeometry.SFT.instMonoClosedImm _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture
attribute [-simp] _root_.AlgebraicGeometry.A1.lift_coord _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.Gm.lift_coord _root_.AlgebraicGeometry.Gm.lift_coord_val _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.Gm.toA1_coord _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.SFT.sectionEquiv_hom _root_.AlgebraicGeometry.SFT.sectionEquiv_pt _root_.AlgebraicGeometry.Sp.pt_conj _root_.AlgebraicGeometry.Sp.unitMap_map_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit_symm _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_sp _root_.OAI.NumberTheory.Transcendence.LogSch.affineChart_geom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_geom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.unitsChart_geom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.liftLog_hom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.pull_liftLog _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pre _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pull
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Proof of resolution and SNC compactification
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

open AlgebraicGeometry CategoryTheory Scheme IdealSheafData Limits

variable {U X B : Scheme.{0}} {f : X ⟶ Sp k} {g : U ⟶ X} {u : U ⟶ Sp k}
    {ι : Type} {D : ι → U.IdealSheafData}

private lemma in_smooth (f : X ⟶ Sp k) [Smooth f] [IsQuasiProjective f]
    (g : U ⟶ X) [IsImmersion g] (eq : g ≫ f = u) (snc : u.SNC D) :
    ∃ (M : Model u) (p : M.Y ⟶ X), M.Resolves g f p ∧ M.Extends D := by
  obtain ⟨_,i,a,_,_,rfl⟩ := (IsImmersion.isImmersion_iff_exists (f := g)).mp inferInstance
  obtain ⟨M,p,r,h,_⟩ := embedded f a i eq snc
  exact ⟨M,p,r,h⟩

private lemma using_ambient [IsImmersion g] (snc : (g ≫ f).SNC D)
    (b : B ⟶ Sp k) [Smooth b] [IsQuasiProjective b]
    (i : X ⟶ B) [IsClosedImmersion i] (e : i ≫ b = f) :
    ∃ (M : Model (g ≫ f)) (p : M.Y ⟶ X), M.Resolves g f p ∧ M.Extends D := by
  obtain ⟨M,q,r,h⟩ := in_smooth b (g ≫ i) (by rw [Category.assoc, e]) snc
  have := Smooth.isReduced M.π
  have : IsDominant M.j := ⟨M.dense⟩
  have := IsSchemeTheoreticallyDominant.of_isDominant M.j
  have le : i.ker ≤ q.ker := by
    have eq : (g ≫ i).ker = q.ker := by
      rw [← r.comm, Hom.ker_comp, M.j.ker_eq_bot, IdealSheafData.map_bot]
    rw [← eq, Hom.ker_comp, ← IdealSheafData.map_bot]
    exact map_mono i bot_le
  let p := IsClosedImmersion.lift i q le
  have fac : p ≫ i = q := IsClosedImmersion.lift_fac ..
  have := IsProjective.of_isClosedImmersion i
  have : IsProjective p := by rw [← IsProjective.comp_iff p i, fac]; exact r.projective
  refine ⟨M,p,M.resolves_of ?_ ?_ ?_,h⟩
  · exact (congrArg (p ≫ ·) e.symm).trans (by rw [← Category.assoc, fac, r.over])
  · rw [← cancel_mono i, Category.assoc, fac, r.comm]
  · rw [← r.preimage, ← fac]
    rintro y ⟨x,hx⟩
    exact ⟨x,congrArg i hx⟩

open scoped AlgebraicGeometry

private lemma smooth_p (S : Scheme.{0}) (σ : Type) [Finite σ] :
    Smooth (prod.fst : S ⨯ PSpace σ ⟶ S) := by
  rw [Hom.smooth_iff_forall_smoothAt]
  intro x
  obtain ⟨i,hi⟩ := PSpace.exists_mem_relChart S x
  rw [← PSpace.opensRange_ofAffine] at hi
  obtain ⟨y,rfl⟩ := hi
  apply Hom.SmoothAt.of_open
  rw [PSpace.ofAffine_fst]
  exact Hom.smoothAt _ _

attribute [local instance] smooth_p

theorem resolveExt_proof [IsImmersion g] [IsQuasiProjective f] (snc : (g ≫ f).SNC D) :
    ∃ (M : Model (g ≫ f)) (p : M.Y ⟶ X), M.Resolves g f p ∧ M.Extends D := by
  obtain ⟨σ,_,l,hl⟩ := IsQuasiProjective.embedding (f := f)
  obtain ⟨B,i,a,_,_,eq⟩ := IsImmersion.isImmersion_iff_exists.mp hl
  have := LocallyOfFiniteType.isLocallyNoetherian (prod.fst : Sp k ⨯ PSpace σ ⟶ Sp k)
  have := IsQuasiProjective.of_isImmersion a
  exact using_ambient snc (a ≫ prod.fst) i (by rw [← Category.assoc, eq, prod.lift_fst])

theorem compactifyExt_proof [IsQuasiProjective u] (snc : u.SNC D) :
    ∃ M : Model u, IsProjective M.π ∧ M.Extends D := by
  obtain ⟨_,_,l,_⟩ := IsQuasiProjective.embedding (f := u)
  obtain ⟨M,_,r,h⟩ := in_smooth prod.fst (prod.lift u l) (prod.lift_fst ..) snc
  exact ⟨M,r.projective_comp inferInstance,h⟩

open LineBundle

omit [CharZero k] in
private lemma hyperplane (M : Model u) [IsProjective M.π]
    (ha : M.Y.AmpleUnit (Set.range M.j)) : M.Hyperplane := by
  obtain ⟨L,t,hL,ht,hu⟩ := ha
  obtain ⟨d,hd,v⟩ := hL.exists_isVeryAmple M.π
  obtain ⟨σ,_,s,h,_⟩ := isVeryAmple_iff.mp v
  let s' : Option σ → M.Y.Raw
    | none => t ^ d
    | some i => s i
  have g : (L ^ d).Generates s' := by
    constructor
    · rintro (_|i)
      · exact ht.pow d
      · exact h.reg i
    · intro y
      obtain ⟨i,hi⟩ := h.exists_isUnit y
      exact ⟨some i,hi⟩
  refine ⟨_,inferInstance,g.hom,none,?_,fun y => (g.hasCoords.mem_chart _ y).trans
    ((isUnit_pow_iff hd.ne').trans (hu y))⟩
  have := IsProjective.isProper M.π
  rw [IsClosedImmersion.iff_isProper_and_mono, ← IsProper.comp_iff (g := prod.fst),
    prod.lift_fst]
  refine ⟨inferInstance,⟨?_⟩⟩
  intro Z a b e
  have e' := congrArg (· ≫ prod.snd) e
  have e'' := congrArg (· ≫ prod.fst) e
  simp only [Category.assoc, prod.lift_snd, prod.lift_fst] at e' e''
  rw [← cancel_mono (prod.lift M.π h.hom)]
  apply prod.hom_ext
  · simpa only [Category.assoc, prod.lift_fst]
  · simp only [Category.assoc, prod.lift_snd]
    rw [(h.hasCoords.comp a).eq_iff_cross (h.hasCoords.comp b)]
    rw [(g.hasCoords.comp a).eq_iff_cross (g.hasCoords.comp b)] at e'
    exact fun i j => e' (some i) (some j)

private lemma ample_chart {σ : Type} [Finite σ] (S : Scheme.{0}) [IsAffine S] (i : σ) :
    AmpleUnit (Set.range (PSpace.ofAffine S i)) := by
  refine ⟨_,_,?_,PSpace.reg_relX S i,fun x => ?_⟩
  · have : IsAffineHom (prod.snd : S ⨯ PSpace σ ⟶ _) :=
      MorphismProperty.of_isPullback (P := @IsAffineHom)
        (IsPullback.of_hasBinaryProduct' _ _) inferInstance
    exact (PSpace.isAmple_O1 σ).pull_affine prod.snd
  · rw [PSpace.isUnit_relX, ← PSpace.opensRange_ofAffine]
    rfl

theorem compactifyAffineExt_proof [IsAffine U] (snc : u.SNC D) :
    ∃ M : Model u, IsProjective M.π ∧ M.Hyperplane ∧ M.Extends D := by
  classical
  have := snc.smooth
  obtain ⟨σ,_,l,hl,_⟩ := exists_isClosedImmersion_affineSpace u
  -- As for quasi-projectivity of affine space.
  let i : Option σ := none
  let e : { j // j ≠ i } ≃ σ := (Equiv.optionSubtype i ⟨Equiv.refl _, rfl⟩).symm
  have : IsIso (AffineSpace.reindex e (Sp k)) := by
    refine ⟨AffineSpace.reindex e.symm _, ?_, ?_⟩
    · exact (AffineSpace.reindex_comp (TypeCat.ofHom (⇑e.symm)) (TypeCat.ofHom (⇑e)) (Sp k)).symm.trans
        ((congrArg (fun f : σ → σ => AffineSpace.reindex f (Sp k))
          (funext e.apply_symm_apply)).trans (AffineSpace.reindex_id (Sp k)))
    · exact (AffineSpace.reindex_comp (TypeCat.ofHom (⇑e)) (TypeCat.ofHom (⇑e.symm)) (Sp k)).symm.trans
        ((congrArg (fun f : {j // j ≠ i} → {j // j ≠ i} => AffineSpace.reindex f (Sp k))
          (funext e.symm_apply_apply)).trans (AffineSpace.reindex_id (Sp k)))
  obtain ⟨M,_,r,h,ha⟩ := embedded prod.fst (PSpace.ofAffine (Sp k) i)
      (l ≫ AffineSpace.reindex e (Sp k)) (by simp [hl]) snc
  have hp := r.projective_comp inferInstance
  exact ⟨M,hp,hyperplane M (ha (ample_chart (Sp k) i)),h⟩

omit [CharZero k] in
private lemma empty_snc (h : Smooth u) : u.SNC Empty.elim :=
  Hom.snc_empty.mpr h

/-- Resolution in characteristic zero and SNC compactification.
See `Spec.lean` for the statements. -/
theorem assemblyStep : Resolution where
  resolve _ _ _ _ h := by
    obtain ⟨M,p,r,_⟩ := resolveExt_proof (empty_snc h)
    exact ⟨M,p,r⟩
  compactify _ _ h := by
    obtain ⟨M,hp,_⟩ := compactifyExt_proof (empty_snc h)
    exact ⟨M,hp⟩
  compactifyAffine _ _ h := by
    obtain ⟨M,hp,ha,_⟩ := compactifyAffineExt_proof (empty_snc h)
    exact ⟨M,hp,ha⟩
  resolveExt _ _ _ _ _ _ := resolveExt_proof
  compactifyExt _ _ _ _ := compactifyExt_proof
  compactifyAffineExt _ _ _ _ := compactifyAffineExt_proof

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Geometry_Birational_IsomorphismLocus
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.SFT.instIsIsoPost _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

open AlgebraicGeometry CategoryTheory Limits

namespace OAI.NumberTheory.Vojta.Geometry

universe u
variable {X Y Z W : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}

lemma Birat.isDominant (h : Birat f) : IsDominant f := by
  obtain ⟨_, i, _, _, _, _⟩ := h
  exact .of_comp i f

section

variable {p : W ⟶ X} {q : W ⟶ Y} {a : X ⟶ Z} {b : Y ⟶ Z}

lemma range_fst_of_isPullback (h : IsPullback p q a b) :
    Set.range p = a ⁻¹' Set.range b := by
  simpa only [Set.preimage_univ, Set.image_univ] using
    Scheme.image_preimage_eq_of_isPullback h.flip Set.univ

lemma isDominant_fst_of_isPullback_open (h : IsPullback p q a b)
    (ha : IsOpenMap a) [IsDominant b] : IsDominant p := by
  constructor
  rw [DenseRange, range_fst_of_isPullback h]
  exact b.denseRange.preimage ha

end

lemma Birat.comp (hf : Birat f) (hg : Birat g) : Birat (f ≫ g) := by
  obtain ⟨U, i, _, _, _, _⟩ := hf
  obtain ⟨V, j, _, _, _, _⟩ := hg
  have hpb := IsPullback.of_hasPullback (i ≫ f) j
  have := isDominant_fst_of_isPullback_open hpb (i ≫ f).isOpenMap
  have := isDominant_fst_of_isPullback_open hpb.flip j.isOpenMap
  refine ⟨_, pullback.fst (i ≫ f) j ≫ i, inferInstance, inferInstance, ?_⟩
  rw [Category.assoc, ← Category.assoc i, pullback.condition_assoc]
  exact ⟨inferInstance, inferInstance⟩

lemma mem_isoLocus {y : Y} : y ∈ isoLocus f ↔ ∃ U : Y.Opens, IsIso (f ∣_ U) ∧ y ∈ U := by
  simp [isoLocus]

private lemma isIso_refine {W₁ W₂ : Scheme.{u}} {a : W₁ ⟶ Y} {b : W₂ ⟶ Y}
    {p : Z ⟶ W₁} {q : Z ⟶ X} (h : IsPullback q p f a)
    {p' : W ⟶ W₂} {q' : W ⟶ X} (h' : IsPullback q' p' f b)
    (hp : IsIso p') [IsOpenImmersion b] (hle : Set.range a ⊆ Set.range b) :
    IsIso p := by
  let t := IsOpenImmersion.lift b a hle
  have e : t ≫ b = a := IsOpenImmersion.lift_fac ..
  obtain ⟨s, hq, hp'⟩ := h'.exists_lift q (p ≫ t) (by rw [Category.assoc, e, h.w])
  have hpb : IsPullback s p p' t := .of_right (by rwa [hq, e]) hp' h'
  exact MorphismProperty.of_isPullback (P := .isomorphisms _) hpb hp

lemma isIso_of_range_subset_isoLocus {p : W ⟶ X} {f' : W ⟶ Z} {q : Z ⟶ Y}
    (h : IsPullback p f' f q) (hle : Set.range q ⊆ isoLocus f) : IsIso f' := by
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := .isomorphisms _)
  intro z
  obtain ⟨U, e, hz⟩ := mem_isoLocus.mp (hle (Set.mem_range_self z))
  refine ⟨q ⁻¹ᵁ U, hz, isIso_refine ((isPullback_morphismRestrict ..).flip.paste_horiz h)
    (isPullback_morphismRestrict ..).flip e ?_⟩
  rintro _ ⟨x, rfl⟩
  exact ⟨⟨_, x.2⟩, rfl⟩

lemma isIso_iff_range_subset_isoLocus {p : W ⟶ X} {f' : W ⟶ Z} {q : Z ⟶ Y}
    (h : IsPullback p f' f q) [IsOpenImmersion q] :
    IsIso f' ↔ Set.range q ⊆ isoLocus f := by
  refine ⟨fun hi _ hy ↦ mem_isoLocus.mpr ⟨q.opensRange,
      isIso_refine (isPullback_morphismRestrict ..).flip h hi ?_, hy⟩,
    isIso_of_range_subset_isoLocus h⟩
  rintro _ ⟨x, rfl⟩
  exact x.2

lemma isIso_restrict_iff {U : Y.Opens} :
    IsIso (f ∣_ U) ↔ U ≤ isoLocus f := by
  simpa using isIso_iff_range_subset_isoLocus (isPullback_morphismRestrict f U).flip

instance instIsIsoSchemeMorphismRestrictIsoLocus (f : X ⟶ Y) : IsIso (f ∣_ isoLocus f) :=
  isIso_restrict_iff.mpr le_rfl

section

variable [IsSeparated f] [AlgebraicGeometry.IsReduced X]

lemma isPullback_of_dominant_section {i : Z ⟶ X} {j : Z ⟶ Y}
    [IsDominant i] [IsOpenImmersion j] (h : i ≫ f = j) :
    IsPullback i (𝟙 Z) f j := by
  have h' : i ≫ f = 𝟙 Z ≫ j := h.trans (Category.id_comp _).symm
  obtain ⟨s, h₁, h₂⟩ := (IsPullback.of_hasPullback f j).exists_lift _ _ h'
  have : IsClosedImmersion (s ≫ pullback.snd f j) := by rw [h₂]; infer_instance
  have := IsClosedImmersion.of_comp s (pullback.snd f j)
  have : IsDominant (s ≫ pullback.fst f j) := by rw [h₁]; infer_instance
  have := IsDominant.of_comp_of_isOpenImmersion s (pullback.fst f j)
  have := isReduced_of_isOpenImmersion (pullback.fst f j)
  have := IsSchemeTheoreticallyDominant.of_isDominant s
  have : IsIso s := IsClosedImmersion.isIso_iff_ker_eq_bot.mpr s.ker_eq_bot
  exact .of_iso_pullback ⟨h'⟩ (asIso s) h₁ h₂

lemma range_subset_isoLocus_of_dominant_section {i : Z ⟶ X} {j : Z ⟶ Y}
    [IsDominant i] [IsOpenImmersion j] (h : i ≫ f = j) :
    Set.range j ⊆ isoLocus f :=
  (isIso_iff_range_subset_isoLocus (isPullback_of_dominant_section h)).mp inferInstance

end

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Geometry_Birational_Existence
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instNonemptyAmbient
attribute [-simp] _root_.AlgebraicGeometry.A1.lift_coord _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.Gm.lift_coord _root_.AlgebraicGeometry.Gm.lift_coord_val _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.Gm.toA1_coord _root_.AlgebraicGeometry.SFT.sectionEquiv_hom _root_.AlgebraicGeometry.SFT.sectionEquiv_pt _root_.AlgebraicGeometry.Sp.pt_conj _root_.AlgebraicGeometry.Sp.unitMap_map_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit_symm _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_sp _root_.OAI.NumberTheory.Transcendence.LogSch.affineChart_geom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_geom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.unitsChart_geom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.liftLog_hom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.pull_liftLog _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pre _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pull
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Existence of projective resolutions, with boundary

`exists_resolves` is used throughout (including A to handle nonprojective
proper varieties). Use the Chow lemma projective modification from
`Transcendence.Deep.PBC`, followed by two applications of
`Transcendence.Geo` resolution in characteristic zero: first to obtain
a smooth projective model, then again to resolve the inverse image of D
(using its open complement as input). Doing this in two steps gives SNC even for boundaries of
arbitrary codimension.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Vojta.Geometry

variable {X Y : Scheme.{0}} {k : Type} [Field k]

lemma integral_of_denseOpen [IsIntegral X] (U : X.Opens) (h : Dense (U : Set X)) :
    IsIntegral (U : Scheme) := by
  have : Nonempty (U : Scheme) := h.nonempty.to_subtype
  exact isIntegral_of_isOpenImmersion U.ι

lemma chow (π : X ⟶ Sp k) [IsIntegral X] [IsProper π] :
    ∃ (Y : Scheme) (p : Y ⟶ X), IsIntegral Y ∧ IsProjective (p ≫ π) ∧ Birat p := by
  obtain ⟨Y, p, U, j, -, hd, hpb, _, _, -, -, hp⟩ := BoxProjective.chow π
  have := integral_of_denseOpen U hd
  refine ⟨Y, p, isIntegral_of_schemeDominant j, hp.isProjective, _, j, ?_, inferInstance, ?_⟩
  · exact MorphismProperty.of_isPullback (P := @IsOpenImmersion) hpb.flip inferInstance
  · rw [hpb.w, Category.id_comp, isDominant_iff, DenseRange, U.range_ι]
    exact ⟨inferInstance, hd⟩

variable [CharZero k]

lemma modification (π : X ⟶ Sp k) [IsIntegral X] [IsProjective π] (U : X.Opens)
    (hd : Dense (U : Set X)) (hs : Smooth (U.ι ≫ π)) :
    ∃ (Y : Scheme) (p : Y ⟶ X), IsIntegral Y ∧ IsProjective (p ≫ π) ∧ Birat p ∧
      U ≤ isoLocus p ∧ Smooth (p ≫ π) ∧ SNC (p ≫ π) (p ⁻¹' (U : Set X)ᶜ) := by
  have := IsProjective.isQuasiProjective π
  have := Resolution.assemblyStep
  have := integral_of_denseOpen U hd
  obtain ⟨M, p, hp⟩ := Resolution.resolve U.ι π hs
  have : IsDominant M.j := ⟨M.dense⟩
  have := Smooth.isReduced M.π
  have := irreducibleSpace_of_isDominant M.j
  refine ⟨M.Y, p, isIntegral_of_irreducibleSpace_of_isReduced _, ?_⟩
  have hproj : IsProjective M.π := hp.projective_comp inferInstance
  have : IsProper (p ≫ π) := hp.over.symm ▸ IsProjective.isProper M.π
  have := IsSeparated.of_comp p π
  rw [hp.over]
  refine ⟨hproj, ⟨_, M.j, inferInstance, inferInstance, ?_⟩,
    ?_, inferInstance, _, M.V, M.snc, ?_⟩
  · rw [hp.comm, isDominant_iff, DenseRange, U.range_ι]
    exact ⟨inferInstance, hd⟩
  · exact fun _ hx => range_subset_isoLocus_of_dominant_section hp.comm
      (U.range_ι.symm.subset hx)
  · intro y
    rw [Set.preimage_compl, ← U.range_ι, hp.preimage, Set.mem_compl_iff, M.range]
    simp

attribute [local instance] IsProjective.isProper

/-- For projective X, we may also require that the resolution is isomorphic over
the smooth locus off D. -/
theorem exists_resolves_projective (π : X ⟶ Sp k) [IsIntegral X] [IsProjective π]
    {D : Set X} (hD : IsClosed D) (hD' : D ≠ Set.univ) :
    ∃ (Y : Scheme) (f : Y ⟶ X), Resolves π D f ∧
      IsIso (f ∣_ (π.smoothLocus ⊓ ⟨_, hD.isOpen_compl⟩)) := by
  have := IsProjective.isProper π
  have hs : Smooth (π.smoothLocus.ι ≫ π) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq π.smoothLocus.ι π]
    exact top_unique fun x _ => x.2
  obtain ⟨Y, p, _, _, hb, hi, _, -⟩ :=
    modification π _ π.dense_smoothLocus_of_perfectField hs
  have := hb.isDominant
  let U : Y.Opens := ⟨_, hD.isOpen_compl.preimage p.continuous⟩
  have hd : Dense (U : Set Y) :=
    U.isOpen.dense (p.denseRange.exists_mem_open hD.isOpen_compl (Set.nonempty_compl.mpr hD'))
  obtain ⟨Z, q, hZ, hq, hb', hi', -, hn⟩ :=
    modification (p ≫ π) U hd inferInstance
  refine ⟨Z, q ≫ p, ⟨hZ, (Category.assoc q p π).symm ▸ hq, hb'.comp hb, ?_⟩, ?_⟩
  · rw [Category.assoc]
    rwa [show (U : Set Y) = (p ⁻¹' D)ᶜ from rfl, compl_compl] at hn
  · let W := π.smoothLocus ⊓ ⟨_, hD.isOpen_compl⟩
    have : IsIso (p ∣_ W) := isIso_restrict_iff.mpr (inf_le_left.trans hi)
    have : IsIso (q ∣_ p ⁻¹ᵁ W) := isIso_restrict_iff.mpr (fun _ hx => hi' hx.2)
    change IsIso ((q ≫ p) ∣_ W)
    rw [morphismRestrict_comp]
    exact inferInstanceAs (IsIso (q ∣_ p ⁻¹ᵁ W ≫ p ∣_ W))

theorem exists_resolves_s845_oai (π : X ⟶ Sp k) [IsIntegral X] [IsProper π]
    {D : Set X} (hD : IsClosed D) (hD' : D ≠ Set.univ) :
    ∃ (Y : Scheme) (f : Y ⟶ X), Resolves π D f := by
  obtain ⟨Y, p, _, _, hb⟩ := chow π
  have := hb.isDominant
  have hd : p ⁻¹' D ≠ Set.univ :=
    Set.nonempty_compl.mp (p.denseRange.exists_mem_open hD.isOpen_compl
      (Set.nonempty_compl.mpr hD'))
  obtain ⟨Z, q, hq, -⟩ :=
    exists_resolves_projective (p ≫ π) (hD.preimage p.continuous) hd
  refine ⟨Z, q ≫ p, hq.integral, (Category.assoc q p π).symm ▸ hq.projective,
    hq.birat.comp hb, ?_⟩
  rw [Category.assoc]
  exact hq.snc

end OAI.NumberTheory.Vojta.Geometry
end
end

theorem solution : type_of% @OAI.NumberTheory.Vojta.Geometry.exists_resolves_s845_oai := @OAI.NumberTheory.Vojta.Geometry.exists_resolves_s845_oai
