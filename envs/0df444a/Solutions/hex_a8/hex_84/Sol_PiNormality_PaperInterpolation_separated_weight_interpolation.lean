-- Prove2me | solution 1 for PiNormality.PaperInterpolation.separated_weight_interpolation
-- status  : ACCEPTED   (prove)
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T12:03:35.195257+00:00
-- url     : https://prove2.me/submissions/597d1d91-5e45-44dd-8b5e-85e0dc7e4970

import Mathlib
import Definitions.hex_dd.hex_f2.Def_OAIQ068A046
import Definitions.hex_48.hex_72.Def_OAIQ068A045
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
import Definitions.hex_3b.hex_29.Def_PiBaseB_ClearedMinor
import Definitions.hex_f3.hex_eb.Def_PiBaseB_TaylorDenominator
import Definitions.hex_0e.hex_dd.Def_PiBaseB_GeneralInterpolation
import Definitions.hex_98.hex_9f.Def_PiBaseB_Ampleness_AdmissibleBlowupGeometry
import Definitions.hex_8f.hex_bf.Def_PiBaseB_Ampleness_AdmissibleBlowupMargin
import Definitions.hex_74.hex_e6.Def_PiBaseB_Ampleness_AdmissibleBlowupPolarization
import Definitions.hex_09.hex_37.Def_PiBaseB_Ampleness_AdmissibleCurveModelDegrees
import Definitions.hex_e9.hex_49.Def_PiBaseB_Ampleness_BlowupCurveMargin
import Definitions.hex_5c.hex_33.Def_PiBaseB_Approximation_AdmissibleMatrixInterpolation
import Definitions.hex_f4.hex_dd.Def_PiBaseB_Geometry_AdmissibleCurveModel
import Definitions.hex_1d.hex_75.Def_PiBaseB_Geometry_AdmissibleCurveWeights
import Definitions.hex_d9.hex_83.Def_PiBaseB_Jets_AdmissibleJetPackets
import Definitions.hex_49.hex_3b.Def_PiBaseB_ResearchPaperInterpolation
import Theorems.hex_47.hex_dc.Thm_OAI_PiExponent_AdmissibleBlowupMargin_uniform_margin_of_affine_curve_data
import Theorems.hex_25.hex_8e.Thm_OAI_PiExponent_AdmissibleCurveModel_existsModelData
import Theorems.hex_77.hex_9c.Thm_OAI_PiExponent_AdmissibleJetPackets_formalPackets_surjective_of_jetRestriction
import Theorems.hex_64.hex_b4.Thm_OAI_PiExponent_AffineReesCanonicalRecovery_eventually_comap_bijective_q68
import Theorems.hex_25.hex_1f.Thm_OAI_PiExponent_BlowupJetSurjectivity_eventual_blowup_jetRestriction_surjective_of_affine_recovery_q68
import Theorems.hex_2a.hex_8d.Thm_OAI_PiExponent_GeometrySupport_ProjectiveGlobalPolynomialAlgebra_vertexLaurent_dehomogenize
import Theorems.hex_d4.hex_c3.Thm_OAI_PiExponent_GradedH0_zeroth_cocycle_unique_homogeneous_polynomial
import Theorems.hex_09.hex_b9.Thm_OAI_PiExponent_NumericalAmpleness_ample_finite_projective_embedding
import Theorems.hex_6a.hex_dd.Thm_OAI_PiExponent_NumericalAmpleness_isAmple_of_integral_closed_restrictions_q68
import Theorems.hex_c3.hex_c7.Thm_OAI_PiExponent_NumericalAmpleness_isAmple_of_lower_numerical_criterion_q68
import Theorems.hex_8f.hex_8e.Thm_OAI_PiExponent_ProjectiveSectionExtension_eventual_projective_pullbackPowerSection_surjective_q68
import Theorems.hex_da.hex_31.Thm_OAI_PiExponent_ProperAmpleFiniteDimension_exists_dimension_bound_of_proper_ample
import Theorems.hex_2c.hex_af.Thm_OAI_PiExponent_WeightedPullbackDegree_pullback_supportBound
import Theorems.hex_3a.hex_d4.Thm_OAI_PiExponentSeshadri_Projective_coordinateTupleCoefficient_restrictVertex
namespace OAI

namespace PiExponent

theorem exists_small_rational_sigma
    (m : ℕ) (α β θ : ℝ) (hα : α < 1) (hβ : β < 1) (hθ : θ < 1) :
    ∃ σ : ℚ, 0 < (σ : ℝ) ∧
      (1 + 3 * (σ : ℝ)) ^ (m + 1) * α < 1 ∧
      (1 + 3 * (σ : ℝ)) ^ m * β < 1 ∧
      (1 + (σ : ℝ)) * θ < 1 := by
  have hopenα : IsOpen {s : ℝ | (1 + 3 * s) ^ (m + 1) * α < 1} :=
    isOpen_lt (by fun_prop) continuous_const
  have hopenβ : IsOpen {s : ℝ | (1 + 3 * s) ^ m * β < 1} :=
    isOpen_lt (by fun_prop) continuous_const
  have hopenθ : IsOpen {s : ℝ | (1 + s) * θ < 1} :=
    isOpen_lt (by fun_prop) continuous_const
  have hopen : IsOpen {s : ℝ |
      (1 + 3 * s) ^ (m + 1) * α < 1 ∧
      (1 + 3 * s) ^ m * β < 1 ∧
      (1 + s) * θ < 1} :=
    hopenα.inter (hopenβ.inter hopenθ)
  have hzero : (0 : ℝ) ∈ {s : ℝ |
      (1 + 3 * s) ^ (m + 1) * α < 1 ∧
      (1 + 3 * s) ^ m * β < 1 ∧
      (1 + s) * θ < 1} := by
    simpa using And.intro hα (And.intro hβ hθ)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 hzero
  obtain ⟨σ, hσ0, hσε⟩ := exists_rat_btwn hε
  have hσmem : (σ : ℝ) ∈ Metric.ball 0 ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hσ0]
    exact hσε
  exact ⟨σ, hσ0, hball hσmem⟩

end PiExponent

end OAI


namespace OAI

namespace PiExponent

theorem interpolationSeparationConstant_pos (m : ℕ) (sigma : ℚ)
    (hsigma : 0 < (sigma : ℝ)) : 0 < interpolationSeparationConstant m sigma := by
  unfold interpolationSeparationConstant
  positivity

namespace AdmissibleParameters

variable {nu Lambda c : ℝ} (d : AdmissibleParameters nu Lambda c)

end AdmissibleParameters

end PiExponent

end OAI


namespace OAI

namespace PiExponentApprox

noncomputable section

theorem weightSeparationFactor_pos
    (m : ℕ) (C w0 v0 theta : ℝ) (hC : 0 < C) :
    0 < weightSeparationFactor m C w0 v0 theta := by
  unfold weightSeparationFactor
  have hbase : 0 < max 1 (max v0 (1 / theta) / min w0 1) :=
    lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  exact mul_pos hC (pow_pos hbase _)

end
end PiExponentApprox

end OAI


/- Modified for the fixed-power denominator theorem and Lean 4.36 compatibility. -/

variable {restrictedBase : ℕ}

namespace OAI

noncomputable section
namespace PiExponent.AdmissibleMatrixInterpolation
open Filter
open PiNormality.RestrictedComparison AdmissibleBlowupGeometry
variable {ν : ℝ} (d : FixedData restrictedBase ν)

section Geometry
variable (d : InterpolationDatum)

theorem packetMap_surjective_of_family {α : Type*} (n : ℕ)
    (P : α → PiExponentApprox.FramePolynomial d.m)
    (hdegree : ∀ a, WeightedSliceDegree.SupportBound
      (fun i => (d.curveDegreeWeights i : ℝ)) ((n : ℝ) * (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.scale d).radius) (P a))
    (hpacket : Function.Surjective (fun a => fun j : Fin d.K =>
      JetGeometry.rationalCoefficientPacket d.curveJetWeights
        ((n : ℚ) * (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.scale d).radius) (FormalLogJet.formalJet (d.curveCenters j) (P a)))) :
    Function.Surjective (_root_.OAI.PiExponent.AdmissibleMatrixInterpolation.General.packetMap d n) := by
  intro y
  obtain ⟨a,ha⟩ := hpacket y
  exact ⟨⟨P a,hdegree a⟩,ha⟩

end Geometry

end PiExponent.AdmissibleMatrixInterpolation

end

end OAI


namespace OAI

namespace PiExponent.NumericalAmpleness
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
variable {X : Scheme.{0}}

theorem isAmple_of_global_frame_affine [IsAffine X] (L : LineBundle X)
    (e : L.sheaf ≅ structureSheaf X) : L.IsAmple := by
  intro x V hx
  obtain ⟨r,hr,hxr⟩ := (isAffineOpen_top X).exists_basicOpen_le ⟨x,hx⟩ (by trivial)
  let E := globalPowerFrame e 1
  let s : GlobalSections X (L.pow 1).sheaf := scalarEnd r ≫ E.inv
  have he : coefficient E s = r := by
    have hcomp : (scalarEnd r ≫ E.inv) ≫ E.hom = scalarEnd r := by
      exact (Category.assoc (scalarEnd r) E.inv E.hom).trans
        ((congrArg (fun g : structureSheaf X ⟶ structureSheaf X => scalarEnd r ≫ g)
          E.inv_hom_id).trans (Category.comp_id (scalarEnd r)))
    exact (congrArg (fun f : structureSheaf X ⟶ structureSheaf X => endValue f)
      hcomp).trans (endValue_scalarEnd r)
  have hopen : sectionOpen X s = X.basicOpen r := by
    change PiExponentSeshadri.SectionOpens.isoOpen s = _
    exact (isoOpen_eq_basicOpen E s).trans (congrArg X.basicOpen he)
  exact ⟨1,by decide,s,hopen.symm ▸ hxr,hopen.le.trans hr,hopen.symm ▸ (isAffineOpen_top X).basicOpen r⟩

theorem isAmple_of_proper_dimension_zero [IsLocallyNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (hdim : topologicalKrullDim X ≤ 0) (L : LineBundle X) : L.IsAmple := by
  let : IsLocallyArtinian X := IsLocallyArtinian.of_topologicalKrullDim_le_zero hdim
  let : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  let : Finite X := finite_of_compact_of_discrete
  let : IsAffine X := proper_finite_scheme_isAffine p
  obtain ⟨e⟩ := PiExponentSeshadri.FiniteSupport.lineBundle_trivial L
  exact isAmple_of_global_frame_affine L e

end
end PiExponent.NumericalAmpleness

end OAI


namespace OAI

namespace PiExponent.NumericalAmpleness
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open PiExponentSeshadri.Geometry

theorem curveDegree_mapClosed {X Y : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of ℂ))
    (L : LineBundle X) (i : Y ⟶ X) [IsClosedImmersion i] (C : IntegralCurve Y) :
    curveDegree p L (C.mapClosed i) = curveDegree (i ≫ p) (L.pullback i) C := by
  unfold curveDegree IntegralCurve.mapClosed LineBundle.pullback
  simp only [Category.assoc]
  congr 1
  exact eulerCharacteristic_iso (C.embedding ≫ i ≫ p)
    ((Scheme.Modules.pullbackComp C.embedding i).app L.sheaf).symm 1

theorem uniform_curve_margin_restrict {X Y : Scheme.{0}}
    (p : X ⟶ Spec (CommRingCat.of ℂ)) (L H : LineBundle X) (ε : ℝ)
    (hmargin : ∀ C : IntegralCurve X,
      ε * (curveDegree p H C : ℝ) ≤ (curveDegree p L C : ℝ))
    (i : Y ⟶ X) [IsClosedImmersion i] :
    ∀ C : IntegralCurve Y,
      ε * (curveDegree (i ≫ p) (H.pullback i) C : ℝ) ≤
        (curveDegree (i ≫ p) (L.pullback i) C : ℝ) := by
  intro C
  simpa only [curveDegree_mapClosed] using hmargin (C.mapClosed i)

end
end PiExponent.NumericalAmpleness

end OAI


namespace OAI

noncomputable section
namespace PiExponent.ProperAmpleFiniteDimension
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry PiExponentSeshadri.Projective

section Graded
variable {A S : Type*} [CommRing A] [SetLike S A] [AddSubmonoidClass S A]
    (G : ℕ → S) [GradedRing G]

end Graded

theorem closedImmersion_dimension_le {X Y : Scheme} (i : X ⟶ Y)
    [IsClosedImmersion i] : topologicalKrullDim X ≤ topologicalKrullDim Y :=
  i.isEmbedding.isInducing.topologicalKrullDim_le

end PiExponent.ProperAmpleFiniteDimension

end

end OAI


namespace OAI

open Set
open scoped Pointwise

namespace PiExponent.NefAmple

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousConstSMul ℝ E]

theorem combination_denominator_pos {a σ : ℝ} (ha : 1 < a) (hσ : 0 < σ) :
    0 < a * (1 + σ) - 1 := by
  have hp : 0 < a * σ := mul_pos (zero_lt_one.trans ha) hσ
  nlinarith

end PiExponent.NefAmple

end OAI


namespace OAI

noncomputable section
namespace PiExponent.IdealSectionRestriction
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open PiExponentSeshadri.IdealModule
variable {X Y : Scheme.{0}}

theorem sectionsEquiv_inclusion (I : Y.IdealSheafData) (f : X ⟶ Y)
    [IsOpenImmersion f] (U : X.Opens) (s : Γ(closedModule I, f ''ᵁ U)) :
    (closedInclusion (I.comap f)).app U (sectionsEquiv I f U s) =
      (f.appIso U).hom ((closedInclusion I).app (f ''ᵁ U) s) := by
  have h := congrArg (fun g => g.app U s) (restrictedToClosed_inclusion I f)
  exact h

theorem inclusion_injective (I : Y.IdealSheafData) (U : Y.Opens) :
    Function.Injective ((closedInclusion I).app U) := by
  let : Mono (closedInclusion I).val := inferInstanceAs
    (Mono ((Scheme.Modules.toPresheafOfModules Y).map (closedInclusion I)))
  exact PresheafOfModules.injective_of_mono (closedInclusion I).val (op U)

theorem pullback_inclusion (f : X ⟶ Y) [QuasiCompact f] (I : Y.IdealSheafData)
    (U : Y.Opens) (V : X.Opens) (h : V ≤ f ⁻¹ᵁ U)
    (s : Γ(closedModule I,U)) :
    (closedInclusion (I.comap f)).app V (pullback f I U V h s) =
      f.appLE U V h ((closedInclusion I).app U s) := by
  have hn := PresheafOfModules.naturality_apply (closedInclusion (I.comap f)).val
    (homOfLE h).op ((GeometrySupport.IdealPullbackMap.comap f I).app U s)
  change (closedInclusion (I.comap f)).app V (pullback f I U V h s) =
    X.presheaf.map (homOfLE h).op
      ((closedInclusion (I.comap f)).app (f ⁻¹ᵁ U)
        ((GeometrySupport.IdealPullbackMap.comap f I).app U s)) at hn
  have he := congrArg (fun g => g.app U s)
    (GeometrySupport.IdealPullbackMap.comap_inclusion f I)
  exact hn.trans (congrArg (X.presheaf.map (homOfLE h).op) he)

theorem idealCongr_inclusion {I J : Y.IdealSheafData} (h : I = J) (U : Y.Opens)
    (s : Γ(closedModule I,U)) :
    (closedInclusion J).app U (idealCongr h U s) = (closedInclusion I).app U s := by
  subst J
  rfl

theorem pullback_self (f : X ⟶ Y) [QuasiCompact f] (I : Y.IdealSheafData)
    (U : Y.Opens) :
    pullback f I U (f ⁻¹ᵁ U) le_rfl =
      ((GeometrySupport.IdealPullbackMap.comap f I).app U).hom := by
  ext s
  exact congrArg (fun a => a ((GeometrySupport.IdealPullbackMap.comap f I).app U s))
    ((closedModule (I.comap f)).presheaf.map_id (op (f ⁻¹ᵁ U)))

theorem pullback_bijective_iff_comap (f : X ⟶ Y) [QuasiCompact f]
    (I : Y.IdealSheafData) (U : Y.Opens) (V : X.Opens)
    (h : V ≤ f ⁻¹ᵁ U) (he : V = f ⁻¹ᵁ U) :
    Function.Bijective (pullback f I U V h) ↔
      Function.Bijective ((GeometrySupport.IdealPullbackMap.comap f I).app U) := by
  subst V
  rw [pullback_self]
  rfl

end PiExponent.IdealSectionRestriction

end

end OAI


namespace OAI

noncomputable section

namespace PiExponent.WeightedCompactification

open MvPolynomial AlgebraicGeometry CategoryTheory Topology

universe u
variable {R ι σ : Type u} [CommRing R]

theorem affineChartMap_range (a : σ → ι →₀ ℕ) (z : σ) (hz : a z = 0)
    (coordinate : ι → σ) (hcoordinate : ∀ i, a (coordinate i) = Finsupp.single i 1) :
    Set.range (affineChartMap (R := R) a z hz coordinate hcoordinate) =
      (Proj.basicOpen (imageGrade (R := R) a) (imageCoordinate a z) : Set (Proj (imageGrade (R := R) a))) := by
  let e := constantProjectiveChartIso (R := R) a z hz coordinate hcoordinate
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact (e.inv y).2
  · intro hx
    refine ⟨e.hom ⟨x, hx⟩, ?_⟩
    change ((e.hom ≫ e.inv) ⟨x, hx⟩).1 = x
    simp only [Iso.hom_inv_id]
    rfl

end PiExponent.WeightedCompactification

end

end OAI


namespace OAI

noncomputable section

namespace PiExponent.WeightedCompactification

open AlgebraicGeometry CategoryTheory
open PiExponentSeshadri.Geometry PiExponentSeshadri.Projective PiExponentSeshadri.Frames

variable {R ι σ : Type} [CommRing R]

theorem coordinateSection_isoOpen (a : σ → ι →₀ ℕ) (i : σ) :
    PiExponentSeshadri.SectionOpens.isoOpen (coordinateSection (R := R) a i) =
      Proj.basicOpen (imageGrade a) (imageCoordinate a i) := by
  have h := pullback_isoOpen_eq (ProjectiveO1.lineBundle (R := R) (σ := σ))
    (ProjectiveO1.coordinateSection i) (projectiveMonomialMap a)
  rw [ProjectiveO1.coordinateSection_isoOpen] at h
  exact h

end PiExponent.WeightedCompactification

end

end OAI


/- Modified for the fixed-power denominator theorem and Lean 4.36 compatibility. -/

namespace OAI

namespace PiExponent.WeightedHomogeneousSubstitution
noncomputable section
open scoped BigOperators
open MvPolynomial
open WeightedSliceDegree
open PiExponentSeshadri.Projective

variable {σ ι K : Type*}

theorem admissible_exponent_budget  (d : OAI.PiExponent.InterpolationDatum)
    (j : _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.Index d) :
    Finsupp.weight (fun i => (d.curveDegreeWeights i : ℝ))
      (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.exponents d j) ≤ (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.scale d).radius := by
  have hq := (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.scale d).budget d.curveDegreeWeights_pos j
  have hr : (∑ i, (d.curveDegreeWeights i : ℝ) *
      (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.exponents d j i : ℝ)) ≤
      (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.scale d).radius := by
    exact_mod_cast hq
  simpa only [Finsupp.weight_eq_sum, nsmul_eq_mul, mul_comm] using hr

end
end PiExponent.WeightedHomogeneousSubstitution

end OAI


namespace OAI

noncomputable section

namespace PiExponent.GeometrySupport.ProjectiveLaurentVertex

section

attribute [local instance] Classical.propDecidable
open scoped BigOperators
open PiExponent.ProjectiveMonomialCech

variable {ι : Type*} [Fintype ι]

variable {R : Type*} [CommRing R]

theorem vertexLaurent_injective (i : ι) (d : ℤ) :
    Function.Injective (vertexLaurent (R := R) i d) :=
  Subtype.val_injective.comp (vertexPolynomialEquiv i d).injective

end

section
attribute [local instance] Classical.propDecidable
open scoped BigOperators
open PiExponent.ProjectiveMonomialCech
variable {ι R : Type*} [Fintype ι] [CommRing R]

end

section
variable {ι R : Type*} [Fintype ι] [CommRing R]

end

attribute [local instance] Classical.propDecidable
open scoped BigOperators
open PiExponent.ProjectiveMonomialCech
variable {ι R : Type*} [Fintype ι] [CommRing R]

end PiExponent.GeometrySupport.ProjectiveLaurentVertex

end

end OAI


namespace OAI

namespace PiExponent.NumericalAmpleness
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry

theorem isAmple_of_uniform_curve_margin_dimension (d : ℕ) :
    ∀ {X : Scheme.{0}} [IsNoetherian X]
      (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
      (H L : LineBundle X), H.IsAmple → topologicalKrullDim X ≤ d →
      ∀ ε : ℝ, 0 < ε →
        (∀ C : IntegralCurve X,
          ε * (curveDegree p H C : ℝ) ≤ (curveDegree p L C : ℝ)) → L.IsAmple := by
  induction d with
  | zero =>
    intro X _ p _ H L hH hdim ε hε hmargin
    exact isAmple_of_proper_dimension_zero p (by simpa using hdim) L
  | succ d ih =>
    have hintegral : ∀ {Y : Scheme.{0}} [IsNoetherian Y] [IsIntegral Y]
        (p : Y ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
        (H L : LineBundle Y), H.IsAmple → topologicalKrullDim Y ≤ ((d+1:ℕ):WithBot ℕ∞) →
        ∀ ε : ℝ, 0 < ε →
          (∀ C : IntegralCurve Y,
            ε * (curveDegree p H C : ℝ) ≤ (curveDegree p L C : ℝ)) → L.IsAmple := by
      intro Y _ _ p _ H L hH hdim ε hε hmargin
      by_cases hsmall : topologicalKrullDim Y ≤ d
      · exact ih p H L hH hsmall ε hε hmargin
      have heq : topologicalKrullDim Y = ((d+1:ℕ):WithBot ℕ∞) := by
        apply le_antisymm hdim
        have hnot : ¬ topologicalKrullDim Y < (d:WithBot ℕ∞)+1 := by
          simpa only [ENat.WithBot.lt_add_one_iff] using hsmall
        simpa only [Nat.cast_add, Nat.cast_one] using le_of_not_gt hnot
      obtain ⟨r, i, hiClosed, hi⟩ := ample_finite_projective_embedding p H hH
      let : IsClosedImmersion i := hiClosed
      apply _root_.OAI.PiExponent.NumericalAmpleness.isAmple_of_lower_numerical_criterion_q68 p r i hi H L hH d heq _ ε hε hmargin
      intro I hI M δ hδ hM
      let : IsLocallyNoetherian I.subscheme :=
        LocallyOfFiniteType.isLocallyNoetherian I.subschemeι
      let : CompactSpace I.subscheme := QuasiCompact.compactSpace_of_compactSpace I.subschemeι
      let : IsNoetherian I.subscheme := {}
      exact ih (I.subschemeι ≫ p) (H.pullback I.subschemeι) M
        (hH.pullback_closedImmersion H I.subschemeι) hI δ hδ hM
    intro X _ p _ H L hH hdim ε hε hmargin
    apply _root_.OAI.PiExponent.NumericalAmpleness.isAmple_of_integral_closed_restrictions_q68 p L H hH
    intro Y _ j _
    let : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian j
    let : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace j
    let : IsNoetherian Y := {}
    apply hintegral (j ≫ p) (H.pullback j) (L.pullback j)
      (hH.pullback_closedImmersion H j)
      ((ProperAmpleFiniteDimension.closedImmersion_dimension_le j).trans hdim) ε hε
    exact uniform_curve_margin_restrict p L H ε hmargin j

theorem isAmple_of_uniform_curve_margin {X : Scheme.{0}}
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (H L : LineBundle X) (hH : H.IsAmple) (ε : ℝ) (hε : 0 < ε)
    (hmargin : ∀ C : IntegralCurve X,
      ε * (curveDegree p H C : ℝ) ≤ (curveDegree p L C : ℝ)) : L.IsAmple := by
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  let : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  let : IsNoetherian X := {}
  obtain ⟨d,hd⟩ := ProperAmpleFiniteDimension.exists_dimension_bound_of_proper_ample p H hH
  exact isAmple_of_uniform_curve_margin_dimension d p H L hH hd ε hε hmargin

end
end PiExponent.NumericalAmpleness

end OAI


/- Modified for the fixed-power denominator theorem and Lean 4.36 compatibility. -/

namespace OAI

noncomputable section
namespace PiExponent.BlowupCurveMargin
open AlgebraicGeometry CategoryTheory
open PiExponentSeshadri.Geometry
open NumericalAmpleness
variable {B X : Scheme.{0}}

theorem marginCoefficient_pos {a : ℕ} (ha : 1 < a) {σ : ℝ} (hσ : 0 < σ) :
    0 < marginCoefficient a σ := by
  apply div_pos hσ
  exact NefAmple.combination_denominator_pos (by exact_mod_cast ha) hσ

variable (d : OAI.PiExponent.InterpolationDatum)
variable {E : Type*} [Field E] [Algebra ℂ E] [Algebra.EssFiniteType ℂ E]

end PiExponent.BlowupCurveMargin

end

end OAI


namespace OAI

noncomputable section
namespace PiExponent.IdealSectionRestriction
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open PiExponentSeshadri.IdealModule

private theorem bijective_iff_of_square {A B C D : Type*}
    (p : A → B) (q : C → D) (a : A → C) (b : B → D)
    (ha : Function.Bijective a) (hb : Function.Bijective b)
    (h : ∀ x, b (p x) = q (a x)) : Function.Bijective p ↔ Function.Bijective q := by
  have he : b ∘ p = q ∘ a := funext h
  rw [← hb.of_comp_iff' p, he]
  exact Function.Bijective.of_comp_iff q ha

private theorem appLE_congr {X Y : Scheme.{0}} {f g : X ⟶ Y} (h : f = g)
    (U : Y.Opens) (V : X.Opens) (hf : V ≤ f ⁻¹ᵁ U) (hg : V ≤ g ⁻¹ᵁ U) :
    f.appLE U V hf = g.appLE U V hg := by
  subst g
  rfl

theorem pullback_open_square {X Y X' Y' : Scheme.{0}}
    (f : Y ⟶ X) [QuasiCompact f]
    (j : X' ⟶ X) [IsOpenImmersion j]
    (k : Y' ⟶ Y) [IsOpenImmersion k]
    (f' : Y' ⟶ X') [QuasiCompact f'] (h : k ≫ f = f' ≫ j)
    (I : X.IdealSheafData) (U : X'.Opens) (V : Y'.Opens)
    (hV : k ''ᵁ V ≤ f ⁻¹ᵁ (j ''ᵁ U)) (hV' : V ≤ f' ⁻¹ᵁ U)
    (s : Γ(closedModule I, j ''ᵁ U)) :
    idealCongr (squareIdeal f j k f' h I) V
      (sectionsEquiv (I.comap f) k V
        (pullback f I (j ''ᵁ U) (k ''ᵁ V) hV s)) =
      pullback f' (I.comap j) U V hV' (sectionsEquiv I j U s) := by
  apply inclusion_injective ((I.comap j).comap f') V
  rw [idealCongr_inclusion]
  have h₁ := sectionsEquiv_inclusion (I.comap f) k V
    (pullback f I (j ''ᵁ U) (k ''ᵁ V) hV s)
  have h₂ := pullback_inclusion f I (j ''ᵁ U) (k ''ᵁ V) hV s
  have h₃ := pullback_inclusion f' (I.comap j) U V hV' (sectionsEquiv I j U s)
  have h₄ := sectionsEquiv_inclusion I j U s
  rw [Scheme.Hom.appIso_hom'] at h₁ h₄
  have hh : f.appLE (j ''ᵁ U) (k ''ᵁ V) hV ≫
      k.appLE (k ''ᵁ V) V (k.preimage_image_eq V).ge =
      j.appLE (j ''ᵁ U) U (j.preimage_image_eq U).ge ≫ f'.appLE U V hV' := by
    rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
    exact appLE_congr h _ _ _ _
  exact (h₁.trans (congrArg (k.appLE (k ''ᵁ V) V (k.preimage_image_eq V).ge) h₂)).trans
    ((congrArg (fun a => a ((closedInclusion I).app (j ''ᵁ U) s)) hh).trans
      ((congrArg (f'.appLE U V hV') h₄).symm.trans h₃.symm))

theorem pullback_open_square_bijective_iff {X Y X' Y' : Scheme.{0}}
    (f : Y ⟶ X) [QuasiCompact f]
    (j : X' ⟶ X) [IsOpenImmersion j]
    (k : Y' ⟶ Y) [IsOpenImmersion k]
    (f' : Y' ⟶ X') [QuasiCompact f'] (h : k ≫ f = f' ≫ j)
    (I : X.IdealSheafData) (U : X'.Opens) (V : Y'.Opens)
    (hV : k ''ᵁ V ≤ f ⁻¹ᵁ (j ''ᵁ U)) (hV' : V ≤ f' ⁻¹ᵁ U) :
    Function.Bijective (pullback f I (j ''ᵁ U) (k ''ᵁ V) hV) ↔
      Function.Bijective (pullback f' (I.comap j) U V hV') := by
  exact bijective_iff_of_square
    (pullback f I (j ''ᵁ U) (k ''ᵁ V) hV)
    (pullback f' (I.comap j) U V hV')
    (sectionsEquiv I j U)
    (fun z => idealCongr (squareIdeal f j k f' h I) V
      (sectionsEquiv (I.comap f) k V z))
    (sectionsEquiv I j U).bijective
    ((idealCongr (squareIdeal f j k f' h I) V).bijective.comp
      (sectionsEquiv (I.comap f) k V).bijective)
    (pullback_open_square f j k f' h I U V hV hV')

theorem comap_app_bijective_iff_open_square {X Y X' Y' : Scheme.{0}}
    (f : Y ⟶ X) [QuasiCompact f]
    (j : X' ⟶ X) [IsOpenImmersion j]
    (k : Y' ⟶ Y) [IsOpenImmersion k]
    (f' : Y' ⟶ X') [QuasiCompact f'] (h : k ≫ f = f' ≫ j)
    (I : X.IdealSheafData) (U : X.Opens) (U' : X'.Opens) (V' : Y'.Opens)
    (hj : j ''ᵁ U' = U) (hk : k ''ᵁ V' = f ⁻¹ᵁ U)
    (hv : V' = f' ⁻¹ᵁ U') :
    Function.Bijective ((GeometrySupport.IdealPullbackMap.comap f I).app U) ↔
      Function.Bijective ((GeometrySupport.IdealPullbackMap.comap f' (I.comap j)).app U') := by
  subst U
  exact (pullback_bijective_iff_comap f I (j ''ᵁ U') (k ''ᵁ V') hk.le hk).symm.trans
    ((pullback_open_square_bijective_iff f j k f' h I U' V' hk.le hv.le).trans
      (pullback_bijective_iff_comap f' (I.comap j) U' V' hv.le hv))

end PiExponent.IdealSectionRestriction

end

end OAI


namespace OAI

namespace PiExponent.WeightedAffineFrame
noncomputable section
open AlgebraicGeometry CategoryTheory
open PiExponentSeshadri.Geometry PiExponentSeshadri.Projective PiExponentSeshadri.Frames
open PiExponent.WeightedCompactification

theorem frame_nonempty_of_isoOpen_eq {X : Scheme} (M : X.Modules)
    (s : O X ⟶ M) (U : X.Opens) (h : PiExponentSeshadri.SectionOpens.isoOpen s = U) :
    Nonempty (M.restrict U.ι ≅ O U.toScheme) := by
  subst U
  exact ⟨sectionFrame s⟩

variable {R ι σ : Type} [CommRing R]

attribute [local irreducible] WeightedCompactification.lineBundle
  WeightedCompactification.affineChartMap WeightedCompactification.coordinateSection

theorem affineChart_isoOpen (a : σ → ι →₀ ℕ) (z : σ) (hz : a z = 0)
    (coordinate : ι → σ) (hcoordinate : ∀ i, a (coordinate i) = Finsupp.single i 1) :
    PiExponentSeshadri.SectionOpens.isoOpen (coordinateSection (R := R) a z) =
      (affineChartMap (R := R) a z hz coordinate hcoordinate).opensRange := by
  rw [coordinateSection_isoOpen]
  apply TopologicalSpace.Opens.ext
  exact (affineChartMap_range (R := R) a z hz coordinate hcoordinate).symm

theorem affineFrame_nonempty (a : σ → ι →₀ ℕ) (z : σ) (hz : a z = 0)
    (coordinate : ι → σ) (hcoordinate : ∀ i, a (coordinate i) = Finsupp.single i 1) :
    Nonempty ((lineBundle (R := R) a).sheaf.restrict
      (affineChartMap (R := R) a z hz coordinate hcoordinate).opensRange.ι ≅
        O (affineChartMap (R := R) a z hz coordinate hcoordinate).opensRange.toScheme) :=
  frame_nonempty_of_isoOpen_eq (lineBundle (R := R) a).sheaf (coordinateSection (R := R) a z)
    (affineChartMap (R := R) a z hz coordinate hcoordinate).opensRange
    (affineChart_isoOpen (R := R) a z hz coordinate hcoordinate)

end
end PiExponent.WeightedAffineFrame

end OAI


namespace OAI

namespace PiExponent.ProjectiveGlobalPolynomials
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry PiExponentSeshadri.ModuleFlasque
open GeometrySupport ProjectiveTwistCech ProjectiveMonomialCech

variable {X : Scheme.{0}} {σ R : Type} [CommRing R] [Fintype σ]
variable {U : σ → X.Opens} {M : X.Modules} {n : ℕ}

lemma globalLaurent_closed (P : LaurentCechPresentation (K := R) U M (n : ℤ))
    (b : structureSheaf X ⟶ M) :
    ProjectiveMonomialCechHigher.differential (globalLaurent P b) = 0 := by
  rw [globalLaurent, ← P.toLaurent_differential]
  rw [globalCochain]
  erw [CechHigher.augmentation_closed]
  funext t
  exact map_zero _

theorem existsUnique_polynomial [Nonempty σ] (P : LaurentCechPresentation (K := R) U M (n : ℤ))
    (b : structureSheaf X ⟶ M) :
    ∃! p : MvPolynomial.homogeneousSubmodule σ R n,
      ∀ t, GradedH0.polynomialLaurent n p = globalLaurent P b t := by
  exact GradedH0.zeroth_cocycle_unique_homogeneous_polynomial n (globalLaurent P b)
    (fun t => P.regular 0 t _) (globalLaurent_closed P b)

omit [Fintype σ] in
lemma globalCochain_restrict (U : σ → X.Opens) (N : X.Modules)
    (b : structureSheaf X ⟶ N) (t : Fin 1 → σ) :
    globalCochain U N b t = freeOpenMap X.ringCatSheaf
      (homOfLE (iInf_le (fun j => U (t j)) 0)) ≫ representedRestriction (U (t 0)) N b := by
  change freeOpenMap X.ringCatSheaf _ ≫ _ = freeOpenMap X.ringCatSheaf _ ≫
    (freeOpenMap X.ringCatSheaf _ ≫ _)
  simp only [freeOpenMap]
  erw [← Functor.map_comp_assoc, ← Functor.map_comp, ← Functor.map_comp]
  rfl

open PiExponentSeshadri.Projective PiExponentSeshadri.Frames PiExponentSeshadri.ProjectiveChartSections
open GeometrySupport.ProjectiveCoordinateAcyclicity GeometrySupport.ProjectiveTupleCharts
open GeometrySupport.ProjectiveLaurentVertex GeometrySupport.ProjectiveGlobalPolynomialAlgebra
attribute [local instance] MvPolynomial.gradedAlgebra
variable (L : X.Modules) (s : σ → (structureSheaf X ⟶ L)) (k : R →+* Γ(X,⊤))
    (hc : (⨆ i, PiExponentSeshadri.SectionOpens.isoOpen (s i)) = ⊤)
    (f : X ≅ Proj (PolyGrade R σ)) (hf : sectionsMorphism k s hc = f.hom)

lemma coordinate_globalLaurent_vertex (n : ℕ)
    (b : structureSheaf X ⟶ modulePow X L n) (t : Fin 1 → σ) :
    globalLaurent (coordinateLaurentCechPresentation L s k hc f hf n) b t =
      vertexLaurent (t 0) (n : ℤ) (coordinateChartPolynomial L s k hc f hf n (t 0) b) := by
  change coordinateTupleCoefficient L s k hc f hf n 0 t
    (globalCochain (fun i => PiExponentSeshadri.SectionOpens.isoOpen (s i)) _ b t) = _
  rw [globalCochain_restrict]
  exact coordinateTupleCoefficient_restrictVertex L s k hc f hf n 0 t _

theorem coordinate_existsUnique_polynomial [Nonempty σ] (n : ℕ)
    (b : structureSheaf X ⟶ modulePow X L n) :
    ∃! p : MvPolynomial.homogeneousSubmodule σ R n,
      ∀ i, dehomogenize i p.val = coordinateChartPolynomial L s k hc f hf n i b := by
  obtain ⟨p, hp, hu⟩ := existsUnique_polynomial
    (coordinateLaurentCechPresentation L s k hc f hf n) b
  refine ⟨p, ?_, ?_⟩
  · intro i
    apply vertexLaurent_injective i (n : ℤ)
    rw [vertexLaurent_dehomogenize]
    exact (hp (fun _ => i)).trans (coordinate_globalLaurent_vertex L s k hc f hf n b _)
  · intro q hq
    apply hu q
    intro t
    calc
      GradedH0.polynomialLaurent n q = vertexLaurent (t 0) (n : ℤ)
          (dehomogenize (t 0) q.val) := (vertexLaurent_dehomogenize (t 0) n q).symm
      _ = vertexLaurent (t 0) (n : ℤ)
          (coordinateChartPolynomial L s k hc f hf n (t 0) b) := congrArg _ (hq (t 0))
      _ = _ := (coordinate_globalLaurent_vertex L s k hc f hf n b t).symm

end
end PiExponent.ProjectiveGlobalPolynomials

namespace PiExponent.ProjectiveO1
noncomputable section
open AlgebraicGeometry CategoryTheory
open PiExponentSeshadri.Geometry PiExponentSeshadri.Projective
open ProjectiveGlobalPolynomials
attribute [local irreducible] lineBundle coordinateSection scalars sectionsMorphism
variable {R σ : Type} [CommRing R] [Fintype σ]

theorem globalSection_homogeneous_polynomial [Nonempty σ] (n : ℕ)
    (b : structureSheaf (projectiveSpace R σ) ⟶
      modulePow (projectiveSpace R σ) (lineBundle (R := R) (σ := σ)).sheaf n) :
    ∃! p : MvPolynomial.homogeneousSubmodule σ R n,
      ∀ i, dehomogenize i p.val = globalSectionChartPolynomial n i b := by
  exact coordinate_existsUnique_polynomial (X := projectiveSpace R σ) (R := R) (σ := σ)
    (lineBundle (R := R) (σ := σ)).sheaf (coordinateSection (R := R) (σ := σ))
    (scalars (R := R) (σ := σ)) (coordinateSection_cover (R := R) (σ := σ))
    (Iso.refl (projectiveSpace R σ))
    (coordinate_sectionsMorphism_identity (R := R) (σ := σ)) n b

end
end PiExponent.ProjectiveO1

end OAI


/- Modified for the fixed-power denominator theorem and Lean 4.36 compatibility. -/

namespace OAI

noncomputable section
namespace PiExponent.AdmissibleBlowupGeometry
open AlgebraicGeometry CategoryTheory
open PiExponentSeshadri.Geometry NumericalAmpleness
variable (d : OAI.PiExponent.InterpolationDatum)

theorem ampleExponent_gt_one : 1 < _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.ampleExponent d := (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.exists_ampleExponent d).choose_spec.1

theorem uniformMargin_pos : 0 < _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.uniformMargin d :=
  BlowupCurveMargin.marginCoefficient_pos (ampleExponent_gt_one d) d.sigma_pos

theorem uniform_curve_margin_of_affine_curve_data
    (hdata : ∀ C : IntegralCurve (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.blowup d),
      (¬ ∃ x : _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.compactification d, Set.range (C.embedding ≫ _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.projection d) ⊆ ({x} : Set _)) →
      (∃ c : C.scheme, (C.embedding ≫ _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.projection d) c ∈ (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.affineChart d).opensRange) →
      Nonempty (_root_.OAI.PiExponent.AdmissibleBlowupMargin.General.AffineCurveDegreeData d C)) :
    ∀ C : IntegralCurve (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.blowup d),
      _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.uniformMargin d * (curveDegree (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.structureMap d) (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.H d) C : ℝ) ≤
        (curveDegree (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.structureMap d) (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.interpolationBundle d) C : ℝ) :=
  AdmissibleBlowupMargin.uniform_margin_of_affine_curve_data d (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.ampleExponent d)
    (ampleExponent_gt_one d) (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.H_ample d) hdata

end PiExponent.AdmissibleBlowupGeometry

end

end OAI


namespace OAI

noncomputable section
namespace PiExponent.CanonicalRecoveryProperties
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry
open GeometrySupport

theorem ordinary_iff_comap {X Y : Scheme.{0}} (f : Y ⟶ X) [QuasiCompact f]
    (I : X.IdealSheafData) (E : LineBundle Y)
    (ι : E.sheaf ⟶ structureSheaf Y) (hE : PresentsPullbackIdeal I f E ι)
    (n : ℕ) (U : X.Opens) :
    OrdinaryBijective f I E ι hE n U ↔ ComapBijective f (I^n) U := by
  have hb := ConcreteCategory.bijective_of_isIso
    ((PresentedIdealIso.powerIso I f E ι hE n).inv.app (f ⁻¹ᵁ U))
  change Function.Bijective
    (((PresentedIdealIso.powerIso I f E ι hE n).inv.app (f ⁻¹ᵁ U)) ∘
      ((IdealPullbackMap.comap f (I^n)).app U)) ↔ _
  exact hb.of_comp_iff' _

theorem comap_open_square {X Y X' Y' : Scheme.{0}}
    (f : Y ⟶ X) [QuasiCompact f]
    (j : X' ⟶ X) [IsOpenImmersion j]
    (k : Y' ⟶ Y) [IsOpenImmersion k]
    (f' : Y' ⟶ X') [QuasiCompact f'] (h : k ≫ f = f' ≫ j)
    (I : X.IdealSheafData) (U : X.Opens) (U' : X'.Opens) (V' : Y'.Opens)
    (hj : j ''ᵁ U' = U) (hk : k ''ᵁ V' = f ⁻¹ᵁ U)
    (hv : V' = f' ⁻¹ᵁ U') :
    ComapBijective f I U ↔ ComapBijective f' (I.comap j) U' :=
  IdealSectionRestriction.comap_app_bijective_iff_open_square f j k f' h I U U' V' hj hk hv

end PiExponent.CanonicalRecoveryProperties

end

end OAI


/- Modified for the fixed-power denominator theorem and Lean 4.36 compatibility. -/

namespace OAI

noncomputable section
namespace PiExponent.AdmissibleMatrixInterpolation
open AdmissibleBlowupGeometry AlgebraicGeometry CategoryTheory PiExponentSeshadri.Geometry
attribute [local irreducible] WeightedCompactification.lineBundle
  WeightedCompactification.affineChartMap
  AffineJetCoefficientInterface.Frame

theorem frame_exists_of_actual {X : Scheme} {R : Type} [CommRing R]
    (j : Spec (CommRingCat.of R) ⟶ X) [IsOpenImmersion j] (A : LineBundle X)
    (h : Nonempty (A.sheaf.restrict j.opensRange.ι ≅
      structureSheaf j.opensRange.toScheme)) :
    Nonempty (AffineJetCoefficientInterface.Frame j A) := by
  unfold AffineJetCoefficientInterface.Frame
  exact h

theorem monomialFrame_exists {R ι σ : Type} [CommRing R]
    (a : σ → ι →₀ ℕ) (z : σ) (hz : a z = 0)
    (coordinate : ι → σ) (hcoordinate : ∀ i, a (coordinate i) = Finsupp.single i 1) :
    Nonempty (AffineJetCoefficientInterface.Frame
      (WeightedCompactification.affineChartMap (R := R) a z hz coordinate hcoordinate)
      (WeightedCompactification.lineBundle (R := R) a)) := by
  exact frame_exists_of_actual
    (X := Proj (WeightedCompactification.imageGrade (R := R) a))
    (R := MvPolynomial ι R)
    (WeightedCompactification.affineChartMap (R := R) a z hz coordinate hcoordinate)
    (WeightedCompactification.lineBundle (R := R) a)
    (WeightedAffineFrame.affineFrame_nonempty (R := R) a z hz coordinate hcoordinate)

theorem actualFrame_exists  (d : OAI.PiExponent.InterpolationDatum) :
    Nonempty (AffineJetCoefficientInterface.Frame (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.affineChart d) (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.hyperplane d)) := by
  exact monomialFrame_exists (R := ℂ)
    (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.exponents d) (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.constantIndex d)
    ((_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.scale d).exponents_constant d.curveDegreeWeights_pos)
    (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.coordinateIndex d) ((_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.scale d).exponents_coordinate d.curveDegreeWeights_pos)
end PiExponent.AdmissibleMatrixInterpolation

end

end OAI


namespace OAI

noncomputable section
namespace PiExponent.ProjectiveSectionExtension
open AlgebraicGeometry CategoryTheory
open PiExponentSeshadri.Geometry
open PiExponent.GeometrySupport
variable {X Y : Scheme.{0}}

theorem eventual_projective_homogeneous_extension
    {R σ : Type} [CommRing R] [IsNoetherianRing R] [Fintype σ] [Nonempty σ]
    (f : X ⟶ ProjectiveO1.projectiveSpace R σ) [IsClosedImmersion f] :
    ∃ N, ∀ n, N ≤ n →
      ∀ t : GlobalSections X (modulePow X
        ((ProjectiveO1.lineBundle (R := R) (σ := σ)).pullback f).sheaf n),
      ∃ s : GlobalSections (ProjectiveO1.projectiveSpace R σ)
          (modulePow _ (ProjectiveO1.lineBundle (R := R) (σ := σ)).sheaf n),
        ∃ p : MvPolynomial.homogeneousSubmodule σ R n,
          pullbackPowerSection (ProjectiveO1.lineBundle (R := R) (σ := σ)) f n s = t ∧
          ∀ i, PiExponentSeshadri.Projective.dehomogenize i p.val =
            ProjectiveO1.globalSectionChartPolynomial n i s := by
  obtain ⟨N, hN⟩ := _root_.OAI.PiExponent.ProjectiveSectionExtension.eventual_projective_pullbackPowerSection_surjective_q68 f
  refine ⟨N, fun n hn t => ?_⟩
  obtain ⟨s, hs⟩ := hN n hn t
  obtain ⟨p, hp, _⟩ := ProjectiveO1.globalSection_homogeneous_polynomial n s
  exact ⟨s, p, hs, hp⟩

end PiExponent.ProjectiveSectionExtension
end

end OAI


/- Modified for the fixed-power denominator theorem and Lean 4.36 compatibility. -/

namespace OAI

noncomputable section
namespace PiExponent.AdmissibleBlowupMargin
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AdmissibleBlowupGeometry CurveNormalizationModel
variable (d : OAI.PiExponent.InterpolationDatum)

theorem affineCurveDegreeData (C : NumericalAmpleness.IntegralCurve (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.blowup d))
    (hn : ¬ ∃ x : _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.compactification d, Set.range (C.embedding ≫ _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.projection d) ⊆ {x})
    (hm : ∃ c : C.scheme, (C.embedding ≫ _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.projection d) c ∈ (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.affineChart d).opensRange) :
    Nonempty (_root_.OAI.PiExponent.AdmissibleBlowupMargin.General.AffineCurveDegreeData d C) := by
  obtain ⟨r⟩ := AdmissibleCurveModel.existsModelData d C hn hm
  exact ⟨_root_.OAI.PiExponent.AdmissibleCurveModel.General.degreeData d C r⟩

end PiExponent.AdmissibleBlowupMargin

namespace PiExponent.AdmissibleBlowupGeometry
open AlgebraicGeometry
variable (d : OAI.PiExponent.InterpolationDatum)

theorem uniform_curve_margin :
    ∀ C : NumericalAmpleness.IntegralCurve (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.blowup d),
      _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.uniformMargin d * (NumericalAmpleness.curveDegree (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.structureMap d) (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.H d) C : ℝ) ≤
        (NumericalAmpleness.curveDegree (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.structureMap d) (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.interpolationBundle d) C : ℝ) :=
  uniform_curve_margin_of_affine_curve_data d (AdmissibleBlowupMargin.affineCurveDegreeData d)

end PiExponent.AdmissibleBlowupGeometry

end

end OAI


namespace OAI

noncomputable section
namespace PiExponent.GlobalReesRecoveryComparison
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open PiExponentSeshadri.Geometry PiExponentSeshadri.IdealModule
open GeometrySupport CanonicalRecoveryProperties

attribute [local irreducible] PiExponentSeshadri.BlowupGluing.affineRestrictionIso
  PiExponentSeshadri.ReesGrading.affineBlowup PiExponentSeshadri.ReesGrading.projection
  IdealPullbackMap.map IdealPullbackMap.comap

theorem comap_app_bijective_iff_affine_raw {X : Scheme.{0}} [IsLocallyNoetherian X]
    (I J : X.IdealSheafData) (U : X.affineOpens) :
    ComapBijective (PiExponentSeshadri.BlowupGluing.projection I) J U.1 ↔
      ComapBijective (PiExponentSeshadri.ReesGrading.projection
        (PiExponentSeshadri.BlowupGluing.affineCenterIdeal I U))
        (J.comap (PiExponentSeshadri.BlowupGluing.baseChart U)) ⊤ :=
  CanonicalRecoveryProperties.comap_open_square
    (PiExponentSeshadri.BlowupGluing.projection I)
    (PiExponentSeshadri.BlowupGluing.baseChart U)
    (PiExponentSeshadri.BlowupGluing.totalChart I U)
    (PiExponentSeshadri.ReesGrading.projection
      (PiExponentSeshadri.BlowupGluing.affineCenterIdeal I U))
    (PiExponentSeshadri.BlowupGluing.totalChart_projection I U) J U.1 ⊤ ⊤
    (by simp only [Scheme.Hom.image_top_eq_opensRange,
      PiExponentSeshadri.BlowupGluing.baseChart_opensRange])
    (by simp only [Scheme.Hom.image_top_eq_opensRange,
      PiExponentSeshadri.BlowupGluing.totalChart_opensRange])
    (by simp)

theorem comap_app_bijective_iff_affine {X : Scheme.{0}} [IsLocallyNoetherian X]
    (I : X.IdealSheafData) (U : X.affineOpens) (n : ℕ) :
    ComapBijective (PiExponentSeshadri.BlowupGluing.projection I) (I^n) U.1 ↔
      ComapBijective (PiExponentSeshadri.ReesGrading.projection
        (PiExponentSeshadri.BlowupGluing.affineCenterIdeal I U))
        (PiExponentSeshadri.IdealPullback.specIdeal
          ((PiExponentSeshadri.BlowupGluing.affineCenterIdeal I U)^n)) ⊤ := by
  have hh := comap_app_bijective_iff_affine_raw I (I^n) U
  have he : (I^n).comap (PiExponentSeshadri.BlowupGluing.baseChart U) =
      PiExponentSeshadri.IdealPullback.specIdeal
        ((PiExponentSeshadri.BlowupGluing.affineCenterIdeal I U)^n) := by
    rw [PiExponentSeshadri.IdealPullback.comap_pow,
      PiExponentSeshadri.BlowupGluing.center_comap_baseChart,
      PiExponentSeshadri.IdealPullback.specIdeal_pow]
  exact hh.trans (iff_of_eq (congrArg (fun J => ComapBijective
    (PiExponentSeshadri.ReesGrading.projection
      (PiExponentSeshadri.BlowupGluing.affineCenterIdeal I U)) J ⊤) he))

end PiExponent.GlobalReesRecoveryComparison

end

end OAI


namespace OAI

namespace PiExponent.ProjectiveSectionInterface
noncomputable section
open AlgebraicGeometry CategoryTheory
open PiExponentSeshadri.Geometry
open PiExponent.AffineJetCoefficientInterface

variable {X Y : Scheme.{0}}

theorem sectionHom_injective (L : LineBundle X) (n : ℕ) :
    Function.Injective (sectionHom L n) := fun _ _ h => h

attribute [local irreducible] AffineJetCoefficientInterface.Frame
  AffineJetCoefficientInterface.Sections

theorem eventual_homogeneous_extension
    {R σ : Type} [CommRing R] [IsNoetherianRing R] [Fintype σ] [Nonempty σ]
    (f : X ⟶ ProjectiveO1.projectiveSpace R σ) [IsClosedImmersion f] :
    ∃ N, ∀ n, N ≤ n →
      ∀ s : Sections ((ProjectiveO1.lineBundle (R := R) (σ := σ)).pullback f) n,
      ∃ t : Sections (ProjectiveO1.lineBundle (R := R) (σ := σ)) n,
      ∃ p : MvPolynomial.homogeneousSubmodule σ R n,
        pullback (ProjectiveO1.lineBundle (R := R) (σ := σ)) f n t = s ∧
        ∀ z, PiExponentSeshadri.Projective.dehomogenize z p.val =
          ProjectiveO1.globalSectionChartPolynomial n z
            (sectionHom (ProjectiveO1.lineBundle (R := R) (σ := σ)) n t) := by
  obtain ⟨N, hN⟩ := ProjectiveSectionExtension.eventual_projective_homogeneous_extension f
  refine ⟨N, fun n hn s => ?_⟩
  obtain ⟨t, p, ht, hp⟩ := hN n hn
    (sectionHom ((ProjectiveO1.lineBundle (R := R) (σ := σ)).pullback f) n s)
  refine ⟨ofSectionHom (ProjectiveO1.lineBundle (R := R) (σ := σ)) n t, p, ?_, ?_⟩
  · apply sectionHom_injective ((ProjectiveO1.lineBundle (R := R) (σ := σ)).pullback f) n
    rw [sectionHom_pullback, sectionHom_ofSectionHom, ht]
  · simpa only [sectionHom_ofSectionHom] using hp

end
end PiExponent.ProjectiveSectionInterface

end OAI


/- Modified for the fixed-power denominator theorem and Lean 4.36 compatibility. -/

namespace OAI

noncomputable section
namespace PiExponent.AdmissibleBlowupGeometry
variable (d : OAI.PiExponent.InterpolationDatum)

theorem interpolationBundle_ample : (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.interpolationBundle d).IsAmple :=
  NumericalAmpleness.isAmple_of_uniform_curve_margin (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.structureMap d)
    (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.H d) (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.interpolationBundle d) (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.H_ample d) (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.uniformMargin d)
    (uniformMargin_pos d) (uniform_curve_margin d)

end PiExponent.AdmissibleBlowupGeometry

end

end OAI


namespace OAI

noncomputable section
namespace PiExponent.GlobalReesRecoveryComparison
open AlgebraicGeometry CategoryTheory
open PiExponentSeshadri.Geometry PiExponentSeshadri.BlowupGluing
open CanonicalRecoveryProperties

theorem eventually_ordinaryMap_app_bijective {X : Scheme.{0}} [IsLocallyNoetherian X]
    (I : X.IdealSheafData) (U : X.affineOpens) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      OrdinaryBijective (projection I) I (exceptionalLineBundle I)
        (exceptionalInclusion I) (exceptional_presents I) n U.1 := by
  let : IsAffine U.1.toScheme := U.2
  let : IsNoetherianRing Γ(U.1.toScheme,⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top U.1.toScheme⟩
  obtain ⟨N,hN⟩ := _root_.OAI.PiExponent.AffineReesCanonicalRecovery.eventually_comap_bijective_q68 (affineCenterIdeal I U)
  exact ⟨N, fun n hn => (ordinary_iff_comap (projection I) I
    (exceptionalLineBundle I) (exceptionalInclusion I) (exceptional_presents I) n U.1).mpr
      ((comap_app_bijective_iff_affine I U n).mpr (hN n hn))⟩

end PiExponent.GlobalReesRecoveryComparison

end

end OAI


namespace OAI

noncomputable section
namespace PiExponent.ProjectiveCoefficientBound
open AlgebraicGeometry CategoryTheory
open PiExponentSeshadri.Geometry PiExponentSeshadri.Projective
open PiExponent.AffineJetCoefficientInterface PiExponent.WeightedSliceDegree

variable {X : Scheme.{0}} {K ι σ : Type} [Field K] [Fintype σ] [Nonempty σ]

theorem eventual_of_homogeneous
    (f : X ⟶ ProjectiveO1.projectiveSpace K σ) [IsClosedImmersion f]
    (φ : Spec (CommRingCat.of (MvPolynomial ι K)) ⟶ X) [IsOpenImmersion φ]
    (ρ : ι → ℝ) (B : ℝ) (h : HomogeneousPullbackBound f φ ρ B) :
    EventualBound φ ((ProjectiveO1.lineBundle (R := K) (σ := σ)).pullback f) ρ B := by
  obtain ⟨N, hN⟩ := ProjectiveSectionInterface.eventual_homogeneous_extension f
  refine ⟨N, fun n hn e s => ?_⟩
  obtain ⟨t, p, ht, hp⟩ := hN n hn s
  rw [← ht]
  exact h n e t p hp

end PiExponent.ProjectiveCoefficientBound
end

end OAI


/- Modified for the fixed-power denominator theorem and Lean 4.36 compatibility. -/

namespace OAI

namespace PiExponent.AdmissibleJetSurjectivity
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry
open PiExponent.AdmissibleBlowupGeometry PiExponent.BlowupJetSurjectivity
attribute [local irreducible] _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.centerIdeal
  _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.hyperplane
variable (d : OAI.PiExponent.InterpolationDatum)

theorem blowupBundle_ample :
    (blowupBundle (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.centerIdeal d) (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.hyperplane d)).IsAmple := by
  apply PiExponent.AmpleIso.isAmple_of_sheaf_iso (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.interpolationBundle d)
    (blowupBundle (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.centerIdeal d) (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.hyperplane d))
    (moduleTensorComm (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.A d).sheaf (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.J d).sheaf)
  exact interpolationBundle_ample d

end
end PiExponent.AdmissibleJetSurjectivity

end OAI


namespace OAI

namespace PiExponent.BlowupJetSurjectivity
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry
variable {X : Scheme.{0}} {R : Type} [CommRing R] [IsNoetherianRing R]

theorem eventual_blowup_jetRestriction_surjective
    (p : X ⟶ Spec (CommRingCat.of R)) [IsProper p]
    (I : X.IdealSheafData) (A : LineBundle X)
    (hample : LineBundle.IsAmple _ (blowupBundle I A)) :
    ∃ N, ∀ n, N ≤ n → Function.Surjective (jetRestriction I A n) := by
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  exact _root_.OAI.PiExponent.BlowupJetSurjectivity.eventual_blowup_jetRestriction_surjective_of_affine_recovery_q68 p I A hample
    (fun U => GlobalReesRecoveryComparison.eventually_ordinaryMap_app_bijective I U)

end
end PiExponent.BlowupJetSurjectivity

end OAI


/- Modified for the fixed-power denominator theorem and Lean 4.36 compatibility. -/

namespace OAI

noncomputable section
namespace PiExponent.WeightedGlobalSectionBound
open AlgebraicGeometry CategoryTheory
open PiExponentSeshadri.Geometry
open PiExponent.WeightedCompactification PiExponent.WeightedSliceDegree
open PiExponent.AffineJetCoefficientInterface PiExponent.ProjectiveCoefficientBound
variable {K ι σ : Type} [Field K] [Fintype σ]
attribute [local irreducible] Frame Sections AffineJetCoefficientInterface.coefficient
  LineBundle.pullback EventualBound ProjectiveO1.lineBundle
  WeightedCompactification.affineChartMap
  _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.affineChart _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.hyperplane

set_option maxHeartbeats 640000 in
theorem eventual_supportBound (a : σ → ι →₀ ℕ) (z : σ) (hz : a z = 0)
    (coordinate : ι → σ) (hcoordinate : ∀ i, a (coordinate i) = Finsupp.single i 1)
    (ρ : ι → ℝ) (B : ℝ) (ha : ∀ j, Finsupp.weight ρ (a j) ≤ B) :
    EventualBound (affineChartMap (R := K) a z hz coordinate hcoordinate)
      (lineBundle (R := K) a) ρ B := by
  let : Nonempty σ := ⟨z⟩
  apply eventual_of_homogeneous (X := Proj (imageGrade (R := K) a))
    (K := K) (ι := ι) (σ := σ) (projectiveMonomialMap (R := K) a)
    (affineChartMap (R := K) a z hz coordinate hcoordinate) ρ B
  intro n e t p hp
  exact WeightedPullbackDegree.pullback_supportBound (K := K) (ι := ι) (σ := σ)
    a z hz coordinate hcoordinate ρ B ha n e t p (hp z)

theorem eventual_admissible_supportBound (d : OAI.PiExponent.InterpolationDatum) :
    EventualBound (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.affineChart d) (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.hyperplane d)
      (fun i => (d.curveDegreeWeights i : ℝ)) (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.scale d).radius := by
  unfold _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.affineChart _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.hyperplane
  exact eventual_supportBound (K := ℂ) (ι := Fin (d.m+1))
    (σ := _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.Index d) (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.exponents d)
    (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.constantIndex d)
    ((_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.scale d).exponents_constant d.curveDegreeWeights_pos)
    (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.coordinateIndex d)
    ((_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.scale d).exponents_coordinate d.curveDegreeWeights_pos)
    (fun i => (d.curveDegreeWeights i : ℝ)) (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.scale d).radius
    (WeightedHomogeneousSubstitution.admissible_exponent_budget d)

end PiExponent.WeightedGlobalSectionBound
end

end OAI


/- Modified for the fixed-power denominator theorem and Lean 4.36 compatibility. -/

namespace OAI

namespace PiExponent.AdmissibleJetSurjectivity
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry
open PiExponent.AdmissibleBlowupGeometry PiExponent.BlowupJetSurjectivity
attribute [local irreducible] _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.centerIdeal
  _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.hyperplane
variable (d : OAI.PiExponent.InterpolationDatum)

theorem eventual_jetRestriction_surjective :
    ∃ N, ∀ n, N ≤ n → Function.Surjective
      (jetRestriction (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.centerIdeal d) (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.hyperplane d) n) := by
  exact eventual_blowup_jetRestriction_surjective
    (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.compactificationStructureMap d) (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.centerIdeal d) (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.hyperplane d) (blowupBundle_ample d)

theorem eventually_jetRestriction_surjective :
    ∀ᶠ n in Filter.atTop, Function.Surjective
      (jetRestriction (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.centerIdeal d) (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.hyperplane d) n) := by
  obtain ⟨N,hN⟩ := eventual_jetRestriction_surjective d
  exact Filter.eventually_atTop.mpr ⟨N,hN⟩

end
end PiExponent.AdmissibleJetSurjectivity

end OAI


/- Modified for the fixed-power denominator theorem and Lean 4.36 compatibility. -/

variable {restrictedBase : ℕ}

namespace OAI

noncomputable section
namespace PiExponent.AdmissibleMatrixInterpolation
open AlgebraicGeometry CategoryTheory Filter
open PiExponentSeshadri.Geometry
open PiNormality.RestrictedComparison AdmissibleBlowupGeometry AdmissibleJetPackets
attribute [local irreducible] WeightedCompactification.lineBundle
  WeightedCompactification.affineChartMap
  AffineJetCoefficientInterface.Frame AffineJetCoefficientInterface.Sections
  AffineJetCoefficientInterface.coefficient
variable (d : InterpolationDatum)

theorem eventual_packets_of_eventual_jetRestriction
    (hjet : ∀ᶠ n : ℕ in atTop, Function.Surjective
      (BlowupJetSurjectivity.jetRestriction (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.centerIdeal d) (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.hyperplane d) n)) :
    ∀ᶠ n : ℕ in atTop, Function.Surjective (_root_.OAI.PiExponent.AdmissibleMatrixInterpolation.General.packetMap d n) := by
  obtain ⟨N,hN⟩ := WeightedGlobalSectionBound.eventual_admissible_supportBound d
  obtain ⟨e⟩ := actualFrame_exists d
  filter_upwards [hjet, eventually_ge_atTop N] with n hn hnN
  apply packetMap_surjective_of_family d n (_root_.OAI.PiExponent.AdmissibleJetPackets.General.sectionPolynomial d n e)
  · intro s
    exact hN n hnN e s
  · exact formalPackets_surjective_of_jetRestriction d n e hn

theorem eventual_packets :
    ∀ᶠ n : ℕ in atTop, Function.Surjective (_root_.OAI.PiExponent.AdmissibleMatrixInterpolation.General.packetMap d n) :=
  eventual_packets_of_eventual_jetRestriction d
    (AdmissibleJetSurjectivity.eventually_jetRestriction_surjective d)

end PiExponent.AdmissibleMatrixInterpolation

end

end OAI


open Filter OAI OAI.PiExponent
open scoped BigOperators

namespace PiNormality.PaperInterpolation

noncomputable section

private theorem quotient_of_coefficients {m K : ℕ} {W V : Fin (m + 1) → ℚ} {H : ℕ}
    {c : Fin K → Fin m → ℂ} (hV : ∀ i, 0 ≤ V i) (h : CoefficientInterpolation W V H H c) :
    Interpolates W V H c := by
  classical
  refine ⟨hV, ?_⟩
  intro y
  choose f hf using fun j => Ideal.Quotient.mk_surjective (y j)
  obtain ⟨P, hP⟩ := h (fun j => JetGeometry.rationalCoefficientPacket V H (f j))
  refine ⟨P, funext fun j => ?_⟩
  rw [← hf j]
  apply Ideal.Quotient.eq.mpr
  intro a ha
  rw [map_sub, sub_eq_zero]
  exact congrFun (congrFun hP j) ⟨a, ha⟩

private theorem heightMultiple_pos {k : ℕ} (W V : Fin k → ℚ) :
    0 < heightMultiple W V := by
  classical
  unfold heightMultiple
  split
  · exact WeightedGeometryScale.Scale.radius_pos _
  · decide

private theorem at_divisible_heights (d : InterpolationDatum) :
    ∀ᶠ H : ℕ in atTop, heightMultiple d.curveDegreeWeights d.curveJetWeights ∣ H →
      Interpolates d.curveDegreeWeights d.curveJetWeights H d.curveCenters := by
  classical
  let R := (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.scale d).radius
  have hR : heightMultiple d.curveDegreeWeights d.curveJetWeights = R := by
    have hp := And.intro d.curveDegreeWeights_pos d.curveJetWeights_pos
    unfold heightMultiple
    rw [dif_pos hp]
    rfl
  obtain ⟨N, hN⟩ := eventually_atTop.mp (AdmissibleMatrixInterpolation.eventual_packets d)
  refine eventually_atTop.mpr ⟨R * N, ?_⟩
  intro H hH hdiv
  rw [hR] at hdiv
  obtain ⟨n, rfl⟩ := hdiv
  have hn : N ≤ n := Nat.le_of_mul_le_mul_left hH (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.scale d).radius_pos
  rw [Nat.mul_comm R n]
  apply quotient_of_coefficients (fun i => (d.curveJetWeights_pos i).le)
  simp only [Nat.cast_mul]
  exact hN n hn

private theorem normalized_one_le {m : ℕ} {w : Fin m → ℚ} {D : ℝ}
    (hw : ∀ i, max 1 (D * previousProduct w i) < (w i : ℝ)) :
    ∀ j, 1 ≤ (weightSequence w j : ℝ) := by
  intro j
  cases j with
  | zero => simp [weightSequence]
  | succ j =>
    by_cases hj : j < m
    · simpa only [weightSequence, fibreWeight, dif_pos hj] using
        (le_max_left 1 (D * previousProduct w ⟨j, hj⟩)).trans (hw ⟨j, hj⟩).le
    · simp [weightSequence, fibreWeight, hj]

private theorem growth_of_successive {m : ℕ} {w : Fin m → ℚ} {D : ℝ}
    (hw : ∀ i, max 1 (D * previousProduct w i) < (w i : ℝ)) :
    PiExponentApprox.SeparatedWeightGrowth m D (fun j => (weightSequence w j : ℝ)) := by
  intro i hi him
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  have hj : j < m := by omega
  have h := (le_max_right 1 (D * previousProduct w ⟨j, hj⟩)).trans_lt (hw ⟨j, hj⟩)
  simpa only [Finset.prod_range_succ', weightSequence, Rat.cast_one, mul_one, previousProduct,
    fibreWeight, dif_pos hj] using h

/-- Separated-weight interpolation on the logarithmic curve. The constant and successive
lower thresholds precede the choice of centres. The height step depends only on W and V. -/
theorem _root_.PiBaseBProof.PiNormality_PaperInterpolation_separated_weight_interpolation (m K : ℕ) (hm : 1 ≤ m) (_hK : 1 ≤ K)
    (w₀ v₀ θ : ℚ) (hw₀ : 0 < w₀) (hv₀ : 0 < v₀) (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hcentres : (K : ℚ) * θ ^ m < 1)
    (hvolume : (K : ℚ) * (w₀ / v₀) * θ ^ m < 1) :
    ∃ D : ℝ, 0 < D ∧ ∀ w : Fin m → ℚ,
      (∀ i, max 1 (D * previousProduct w i) < (w i : ℝ)) →
      let W := Fin.cases w₀ w
      let V := Fin.cases v₀ (fun i => w i / θ)
      0 < heightMultiple W V ∧ ∀ c : Fin K → Fin m → ℂ,
        (∀ i, Function.Injective (fun j => c j i)) →
        ∀ᶠ H : ℕ in atTop, heightMultiple W V ∣ H → Interpolates W V H c := by
  obtain ⟨σ, hσ, hσv, hσc, hσθ⟩ := exists_small_rational_sigma m
    ((K : ℝ) * ((w₀ : ℝ) / v₀) * (θ : ℝ) ^ m) ((K : ℝ) * (θ : ℝ) ^ m) θ
    (by exact_mod_cast hvolume) (by exact_mod_cast hcentres) (by exact_mod_cast hθ₁)
  let D := PiExponentApprox.weightSeparationFactor m (interpolationSeparationConstant m σ) w₀ v₀ θ
  refine ⟨D, PiExponentApprox.weightSeparationFactor_pos _ _ _ _ _
    (interpolationSeparationConstant_pos _ _ hσ), ?_⟩
  intro w hw
  refine ⟨heightMultiple_pos _ _, ?_⟩
  intro c hc
  let d : InterpolationDatum := {
    m := m, K := K, m_pos := hm, w0 := w₀, v0 := v₀, theta := θ, sigma := σ
    w0_pos := by exact_mod_cast hw₀
    v0_pos := by exact_mod_cast hv₀
    theta_pos := by exact_mod_cast hθ
    sigma_pos := hσ
    rationalWeight := weightSequence w
    x := fun j => (weightSequence w j : ℝ)
    cast_rationalWeight := fun _ => rfl
    x_zero := by simp [weightSequence]
    x_one_le := normalized_one_le hw
    weight_growth := growth_of_successive hw
    sigma_volume := hσv, sigma_centers := hσc, sigma_theta := hσθ
    curveCenters := c, curveCenters_injective := hc }
  have hW : d.curveDegreeWeights = Fin.cases w₀ w := by
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    simp [InterpolationDatum.curveDegreeWeights, d, weightSequence, fibreWeight]
  have hV : d.curveJetWeights = Fin.cases v₀ (fun i => w i / θ) := by
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    simp [InterpolationDatum.curveJetWeights, d, weightSequence, fibreWeight]
  simpa only [hW, hV] using at_divisible_heights d

end
end PiNormality.PaperInterpolation

theorem solution : type_of% @PiBaseBProof.PiNormality_PaperInterpolation_separated_weight_interpolation := @PiBaseBProof.PiNormality_PaperInterpolation_separated_weight_interpolation
