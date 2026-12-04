-- Prove2me | solution 1 for OAI.PiExponent.AdmissibleBlowupMargin.uniform_margin_of_affine_curve_data
-- status  : ACCEPTED   (prove)
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T11:46:00.59921+00:00
-- url     : https://prove2.me/submissions/8fcdcd76-3058-47cf-a314-cb46ab7834f9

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
import Definitions.hex_e9.hex_49.Def_PiBaseB_Ampleness_BlowupCurveMargin
import Definitions.hex_1d.hex_75.Def_PiBaseB_Geometry_AdmissibleCurveWeights
import Theorems.hex_30.hex_da.Thm_OAI_PiExponent_BlowupCurveMargin_margin_of_contracted_q68
import Theorems.hex_bf.hex_71.Thm_OAI_PiExponent_BlowupCurveMargin_margin_of_image_outside_chart_q68
import Theorems.hex_dd.hex_2e.Thm_OAI_PiExponent_BlowupCurveMargin_margin_of_nonnegative_degree_q68
import Theorems.hex_a2.hex_1a.Thm_OAI_PiExponent_CurveInequality_weighted_curve_inequality_q68
import Theorems.hex_e5.hex_2d.Thm_OAI_PiExponent_InterpolationDatum_curve_separated_weight_products
/- Modified for the fixed-power denominator theorem and Lean 4.36 compatibility. -/

namespace OAI

noncomputable section
namespace PiExponent.AdmissibleBlowupGeometry
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry
open WeightedGeometryScale
variable (d : OAI.PiExponent.InterpolationDatum)

theorem centerIdeal_support_subset_chart :
    ((_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.centerIdeal d).support : Set (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.compactification d)) ⊆ (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.affineChart d).opensRange := by
  rw [_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.centerIdeal_support]
  intro x hx
  obtain ⟨j,z,rfl⟩ := Set.mem_iUnion.mp hx
  exact ⟨CompactLogJetIdeal.point (d.curveCenters j) z,rfl⟩

end PiExponent.AdmissibleBlowupGeometry

end

end OAI


/- Modified for the fixed-power denominator theorem and Lean 4.36 compatibility. -/

open OAI OAI.PiExponent

namespace OAI.PiExponent.InterpolationDatum
noncomputable section
open scoped BigOperators
variable (d : InterpolationDatum)

@[simp] lemma curveJetWeights_succ (i : Fin d.m) :
    d.curveJetWeights i.succ = d.rationalWeight (i.val + 1) / d.theta := rfl

lemma curve_fibre_product_ratio :
    (∏ i : Fin d.m, (d.curveDegreeWeights i.succ : ℝ)) /
      (∏ i : Fin d.m, (d.curveJetWeights i.succ : ℝ)) = (d.theta : ℝ) ^ d.m := by
  have hp : (∏ i : Fin d.m, (d.rationalWeight (i.val + 1) : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => by exact_mod_cast ne_of_gt (d.rationalWeight_pos _))
  simp only [curveDegreeWeights_succ, curveJetWeights_succ, Rat.cast_div,
    Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  field_simp [hp]

lemma curve_product_ratio :
    (∏ i : Fin (d.m + 1), (d.curveDegreeWeights i : ℝ)) /
      (∏ i : Fin (d.m + 1), (d.curveJetWeights i : ℝ)) =
      ((d.w0 : ℝ) / d.v0) * (d.theta : ℝ) ^ d.m := by
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ, mul_div_mul_comm, d.curve_fibre_product_ratio]
  rfl

lemma curve_volume :
    (d.K : ℝ) * (1 + 3 * (d.sigma : ℝ)) ^ (d.m + 1) *
      (∏ i, (d.curveDegreeWeights i : ℝ)) / (∏ i, (d.curveJetWeights i : ℝ)) < 1 := by
  calc
    _ = (1 + 3 * (d.sigma : ℝ)) ^ (d.m + 1) *
        ((d.K : ℝ) * ((∏ i, (d.curveDegreeWeights i : ℝ)) /
          (∏ i, (d.curveJetWeights i : ℝ)))) := by ring
    _ = (1 + 3 * (d.sigma : ℝ)) ^ (d.m + 1) *
        ((d.K : ℝ) * ((d.w0 : ℝ) / d.v0) * (d.theta : ℝ) ^ d.m) := by
      rw [d.curve_product_ratio]
      ring
    _ < 1 := d.sigma_volume

lemma curve_fibre_volume :
    (d.K : ℝ) * (1 + 3 * (d.sigma : ℝ)) ^ d.m *
      (∏ i : Fin d.m, (d.curveDegreeWeights i.succ : ℝ)) /
      (∏ i : Fin d.m, (d.curveJetWeights i.succ : ℝ)) < 1 := by
  calc
    _ = (1 + 3 * (d.sigma : ℝ)) ^ d.m *
        ((d.K : ℝ) * ((∏ i : Fin d.m, (d.curveDegreeWeights i.succ : ℝ)) /
          (∏ i : Fin d.m, (d.curveJetWeights i.succ : ℝ)))) := by ring
    _ = (1 + 3 * (d.sigma : ℝ)) ^ d.m *
        ((d.K : ℝ) * (d.theta : ℝ) ^ d.m) := by rw [d.curve_fibre_product_ratio]
    _ < 1 := d.sigma_centers

lemma curve_coordinate_ratio (i : Fin d.m) :
    (1 + (d.sigma : ℝ)) * (d.curveDegreeWeights i.succ : ℝ) <
      (d.curveJetWeights i.succ : ℝ) := by
  simp only [curveDegreeWeights_succ, curveJetWeights_succ, Rat.cast_div]
  apply (lt_div_iff₀ d.theta_pos).mpr
  have hi : (0 : ℝ) < d.rationalWeight (i.val + 1) := by exact_mod_cast d.rationalWeight_pos _
  nlinarith [mul_lt_mul_of_pos_right d.sigma_theta hi]

end
end OAI.PiExponent.InterpolationDatum


/- Modified for the fixed-power denominator theorem and Lean 4.36 compatibility. -/

namespace OAI

noncomputable section
open scoped BigOperators
namespace PiExponent.CurveInequality

open CurveValuationCenter PlaceValuationRing CurveContactFamily PersistentWeightComparison

variable {E : Type*} [Field E] [Algebra ℂ E]

variable [Algebra.EssFiniteType ℂ E]

theorem admissible_weighted_curve_inequality
    (d : OAI.PiExponent.InterpolationDatum)
    (y : E) (x : Fin d.m → E) (c : Fin d.K → Fin d.m → ℂ)
    (hc : ∀ i, Function.Injective (fun j => c j i))
    (hgen : IntermediateField.adjoin ℂ
      (Set.range (Fin.cases y x : Fin (d.m+1) → E)) = ⊤)
    (htrdeg : Algebra.trdeg ℂ E = 1) :
    let hres := PlaceLocalRing.residue_integral htrdeg.le
    let hfinite := CurveParameterFinite.finite_over_every_parameter ℂ E htrdeg
    let z : Fin (d.m+1) → E := Fin.cases y x
    let hz := nonconstant_coordinates z hgen htrdeg
    (1+(d.sigma : ℝ)) * ∑ p ∈ places hfinite z c hz,
      (contact hres hfinite z c hz d.curveJetWeights p : ℝ) ≤
        CurveContactSum.weightedDegree hfinite z d.curveDegreeWeights :=
  _root_.OAI.PiExponent.CurveInequality.weighted_curve_inequality_q68 y x c hc hgen htrdeg
    d.curveDegreeWeights d.curveJetWeights d.curveDegreeWeights_pos d.curveJetWeights_pos
    d.sigma (by exact_mod_cast d.sigma_pos) d.curve_volume d.curve_fibre_volume
    d.curve_separated_weight_products d.curve_coordinate_ratio

end PiExponent.CurveInequality
end

end OAI


/- Modified for the fixed-power denominator theorem and Lean 4.36 compatibility. -/

variable {restrictedBase : ℕ}

open OAI OAI.PiExponent

noncomputable section
open scoped BigOperators
namespace PiNormality.RestrictedParameters.Data

variable {nu Lambda C : ℝ} (d : PiNormality.RestrictedParameters.Data restrictedBase nu Lambda C)

end PiNormality.RestrictedParameters.Data

namespace OAI.PiExponent.InterpolationDatum
variable (d : InterpolationDatum)

theorem exact_weighted_curve_inequality
    {E : Type*} [Field E] [Algebra ℂ E] [Algebra.EssFiniteType ℂ E]
    (y : E) (x : Fin d.m → E)
    (hgen : IntermediateField.adjoin ℂ
      (Set.range (Fin.cases y x : Fin (d.m+1) → E)) = ⊤)
    (htrdeg : Algebra.trdeg ℂ E = 1) :
    let hres := PlaceLocalRing.residue_integral htrdeg.le
    let hfinite := CurveParameterFinite.finite_over_every_parameter ℂ E htrdeg
    let z : Fin (d.m+1) → E := Fin.cases y x
    let hz := CurveInequality.nonconstant_coordinates z hgen htrdeg
    (1+(d.sigma : ℝ)) * ∑ p ∈ CurveContactFamily.places hfinite z d.curveCenters hz,
      (CurveContactFamily.contact hres hfinite z d.curveCenters hz d.curveJetWeights p : ℝ) ≤
        CurveContactSum.weightedDegree hfinite z d.curveDegreeWeights :=
  CurveInequality.admissible_weighted_curve_inequality d y x d.curveCenters
    d.curveCenters_injective hgen htrdeg

end OAI.PiExponent.InterpolationDatum
end


/- Modified for the fixed-power denominator theorem and Lean 4.36 compatibility. -/

namespace OAI

noncomputable section
namespace PiExponent.BlowupCurveMargin
open AlgebraicGeometry CategoryTheory
open PiExponentSeshadri.Geometry
open NumericalAmpleness
variable {B X : Scheme.{0}}

variable (d : OAI.PiExponent.InterpolationDatum)
variable {E : Type*} [Field E] [Algebra ℂ E] [Algebra.EssFiniteType ℂ E]

theorem actual_contact_bound (y : E) (x : Fin d.m → E)
    (hgen : IntermediateField.adjoin ℂ
      (Set.range (Fin.cases y x : Fin (d.m+1) → E)) = ⊤)
    (htrdeg : Algebra.trdeg ℂ E = 1) :
    (1 + (d.sigma : ℝ)) * _root_.OAI.PiExponent.BlowupCurveMargin.General.contactSum d y x hgen htrdeg ≤ _root_.OAI.PiExponent.BlowupCurveMargin.General.poleDegree d y x htrdeg :=
  d.exact_weighted_curve_inequality y x hgen htrdeg

theorem margin_of_actual_contact_degrees
    (p : B ⟶ Spec (.of ℂ)) [IsProper p] (A J : LineBundle B)
    (a : ℕ) (ha : 1 < a) (hample : ((A.pow a).tensor J).IsAmple)
    (C : IntegralCurve B) (y : E) (x : Fin d.m → E)
    (hgen : IntermediateField.adjoin ℂ
      (Set.range (Fin.cases y x : Fin (d.m+1) → E)) = ⊤)
    (htrdeg : Algebra.trdeg ℂ E = 1) (R : ℚ) (hR : 0 < R)
    (hA : (curveDegree p A C : ℝ) = (R : ℝ) * _root_.OAI.PiExponent.BlowupCurveMargin.General.poleDegree d y x htrdeg)
    (hJ : (curveDegree p J C : ℝ) = -(R : ℝ) * _root_.OAI.PiExponent.BlowupCurveMargin.General.contactSum d y x hgen htrdeg) :
    marginCoefficient a d.sigma * (curveDegree p ((A.pow a).tensor J) C : ℝ) ≤
      (curveDegree p (A.tensor J) C : ℝ) := by
  apply _root_.OAI.PiExponent.BlowupCurveMargin.margin_of_nonnegative_degree_q68 p A J a ha hample d.sigma d.sigma_pos C
  rw [hA, hJ]
  have hR' : (0 : ℝ) ≤ R := by exact_mod_cast hR.le
  have h := mul_le_mul_of_nonneg_left (actual_contact_bound d y x hgen htrdeg) hR'
  nlinarith

end PiExponent.BlowupCurveMargin

end

end OAI


/- Modified for the fixed-power denominator theorem and Lean 4.36 compatibility. -/

namespace OAI

noncomputable section
namespace PiExponent.AdmissibleBlowupMargin
open AlgebraicGeometry CategoryTheory
open PiExponentSeshadri.Geometry NumericalAmpleness
open AdmissibleBlowupGeometry BlowupCurveMargin
variable (d : OAI.PiExponent.InterpolationDatum)

theorem _root_.PiBaseBProof.OAI_PiExponent_AdmissibleBlowupMargin_uniform_margin_of_affine_curve_data
    (a : ℕ) (ha : 1 < a) (hample : (((_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.A d).pow a).tensor (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.J d)).IsAmple)
    (hdata : ∀ C : IntegralCurve (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.blowup d),
      (¬ ∃ x : _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.compactification d, Set.range (C.embedding ≫ _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.projection d) ⊆ ({x} : Set _)) →
      (∃ c : C.scheme, (C.embedding ≫ _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.projection d) c ∈ (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.affineChart d).opensRange) →
      Nonempty (_root_.OAI.PiExponent.AdmissibleBlowupMargin.General.AffineCurveDegreeData d C)) :
    ∀ C : IntegralCurve (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.blowup d),
      marginCoefficient a d.sigma *
          (curveDegree (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.structureMap d) (((_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.A d).pow a).tensor (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.J d)) C : ℝ) ≤
        (curveDegree (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.structureMap d) ((_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.A d).tensor (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.J d)) C : ℝ) := by
  classical
  intro C
  by_cases hc : ∃ x : _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.compactification d,
      Set.range (C.embedding ≫ _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.projection d) ⊆ ({x} : Set _)
  · obtain ⟨x,hx⟩ := hc
    exact _root_.OAI.PiExponent.BlowupCurveMargin.margin_of_contracted_q68 (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.structureMap d) (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.projection d) (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.hyperplane d) (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.J d)
      a ha hample d.sigma d.sigma_pos C x hx
  · by_cases hm : ∃ c : C.scheme,
        (C.embedding ≫ _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.projection d) c ∈ (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.affineChart d).opensRange
    · obtain ⟨r⟩ := hdata C hc hm
      let := r.field
      let := r.algebra
      let := r.essFiniteType
      exact margin_of_actual_contact_degrees d (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.structureMap d) (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.A d) (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.J d)
        a ha hample C r.y r.x r.coordinates_generate r.trdeg_one
        (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.scale d).radius (by exact_mod_cast (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.scale d).radius_pos)
        r.hyperplane_degree r.exceptional_degree
    · exact _root_.OAI.PiExponent.BlowupCurveMargin.margin_of_image_outside_chart_q68 (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.structureMap d) (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.centerIdeal d)
        (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.projection d) (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.A d) (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.J d) (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.exceptionalInclusion d) (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.exceptional_presents d)
        a ha hample d.sigma d.sigma_pos C (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.affineChart d).opensRange
        (centerIdeal_support_subset_chart d) (fun c hh => hm ⟨c,hh⟩)

end PiExponent.AdmissibleBlowupMargin

end

end OAI

theorem solution : type_of% @PiBaseBProof.OAI_PiExponent_AdmissibleBlowupMargin_uniform_margin_of_affine_curve_data := @PiBaseBProof.OAI_PiExponent_AdmissibleBlowupMargin_uniform_margin_of_affine_curve_data
