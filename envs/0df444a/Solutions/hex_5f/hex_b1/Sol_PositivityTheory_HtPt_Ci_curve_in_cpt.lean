-- Prove2me | solution 1 for PositivityTheory.HtPt.Ci.curve_in_cpt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:22:54.936168+00:00
-- url     : https://prove2.me/submissions/fe873ddb-88f1-4cc3-8c11-09e790645aa8

import Mathlib
import Definitions.hex_ed.hex_d5.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CurveSemiAbelianConjecture
import Definitions.hex_81.hex_15.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_SeparableFormGroupElementFixesUniquePositiveLine
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_f5.hex_57.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsUnitIffUnitAt
import Definitions.hex_1f.hex_47.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueCentreLocalHomStatement
import Definitions.hex_f6.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValuativeLiftExistsUniqueStatement
import Definitions.hex_9e.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalizationStatement
import Definitions.hex_eb.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeChartExistsUniquePointStatement
import Definitions.hex_75.hex_43.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_OfMem
import Definitions.hex_ef.hex_ea.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CiCurveIn
import Theorems.hex_d5.hex_31.Thm_PositivityTheory_HtPt_Ci_ne_zero_of_le
import Theorems.hex_f6.hex_98.Thm_PositivityTheory_HtPt_Ci_exists_chart_hom
import Theorems.hex_ea.hex_ac.Thm_PositivityTheory_HtPt_Ci_exists_point
import Theorems.hex_6c.hex_06.Thm_PositivityTheory_HtPt_Ci_unitAt_of_val
import Theorems.hex_c5.hex_b5.Thm_PositivityTheory_HtPt_Ci_inFibre_of_zero
import Theorems.hex_07.hex_1d.Thm_PositivityTheory_HtPt_Ci_exists_chart_fun
import Theorems.hex_02.hex_31.Thm_GlobalTheory_CompanionTheory_Ar_LieTangent_valAt_base
import Theorems.hex_8a.hex_bc.Thm_GlobalTheory_CompanionTheory_Ar_LieTangent_valAt_unique
import Theorems.hex_54.hex_b9.Thm_GlobalTheory_T_valuative_lift_existsUnique
import Theorems.hex_61.hex_3c.Thm_GroundTheory_FunctionField_Pic_deg_mk
import Theorems.hex_20.hex_85.Thm_GroundTheory_FunctionField_Place_ordHom_apply
import Theorems.hex_0e.hex_c5.Thm_PositivityTheory_HtPt_Ci_Val_mem
import Theorems.hex_e8.hex_92.Thm_PositivityTheory_HtPt_Ci_Val_mul
import Theorems.hex_17.hex_24.Thm_PositivityTheory_HtPt_Ci_Val_of_mem
import Theorems.hex_1a.hex_6c.Thm_PositivityTheory_HtPt_Ci_Val_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.FunctionField.Pic.deg_mk
attribute [local simp] GroundTheory.FunctionField.Place.ordHom_apply



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ci
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
namespace PositivityTheory.HtPt.Ci
theorem _root_.solution : ∀ (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X) (B : Type) [Fintype B] (J : B → Type) [∀ k, Fintype (J k)] (y : (Σ k, J k) → Ω), CoordTie ℤ ξ (segre y) → ∀ (K : Type) [Field K] (C : ACurve K) (w : (Σ k, J k) → K), mCoordIdeal y ≤ mCoordIdeal w → (∀ k, ∃ c, w ⟨k, c⟩ ≠ 0) → ∃ (z : Spec (CommRingCat.of K) ⟶ X) (Y : CurveIn C z) (h₀ : genPt ξ ⤳ centre z) (h : ∀ i, genPt ξ ⤳ centre (Y.x i)), CoordsAt ξ y z w ∧ ∀ p : ℕ, (p : K) = 0 → InFibre ξ p ⟨centre z, h₀⟩ ∧ ∀ i, InFibre ξ p ⟨centre (Y.x i), h i⟩ := by
  intro X Ω _ ξ B _ J _ y tie K _ C w hle hw
  classical
  have hξ := tie.gen
  choose c hc using hw
  have hy := fun k => ne_zero_of_le hle (hc k)
  have hsc : segre y c ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => hy k
  obtain ⟨ψ, hψ⟩ := exists_chart_hom hle c hc
  obtain ⟨z, hz⟩ := exists_point tie hsc ψ
  have h₀ : genPt ξ ⤳ centre z := (hz 0).1
  have hmem : ∀ j, segre y j / segre y c ∈ Algebra.adjoin ℤ (Set.range fun j => segre y j / segre y c) :=
    fun j => Algebra.subset_adjoin ⟨j, rfl⟩
  have hch : InChart ξ (segre y) c ⟨centre z, h₀⟩ := ⟨hsc, fun j => Val.mem (hz ⟨_, hmem j⟩) h₀⟩
  choose x hx using fun i => (GlobalTheory.T.valuative_lift_existsUnique X Ω ξ _ _ tie K (C.v i).valuationSubring z h₀).exists
  have hgen : ∀ i, Spec.map (CommRingCat.ofHom (C.v i).valuationSubring.subtype) ≫ x i = z := fun i => (hx i).2
  have hunit : ∀ i (a : Ω) (r : K), a ∈ regAt ξ ⟨centre (x i), (hx i).1⟩ → ValAt ξ z a r → C.v i r = 1 →
      unitAt ξ ⟨centre (x i), (hx i).1⟩ a := by
    intro i a r ha hr hv
    obtain ⟨ρ, hρ⟩ := Val.of_mem ha
    have h1 := LieTangent.valAt_base hξ (C.v i).valuationSubring.subtype hρ
    rw [hgen i] at h1
    refine (unitAt_of_val hξ _ hρ).1 ?_
    have h2 : (ρ : K) = r := LieTangent.valAt_unique hξ h1 hr
    have h3 : r ≠ 0 := fun h0 => by simp [h0] at hv
    refine IsUnit.of_mul_eq_one ⟨r⁻¹, ?_⟩ (Subtype.ext ?_)
    · change C.v i r⁻¹ ≤ 1
      rw [map_inv₀, hv, inv_one]
    · change (ρ : K) * r⁻¹ = 1
      rw [h2, mul_inv_cancel₀ h3]
  have hF : (⋃ j : {j // ψ ⟨_, hmem j⟩ ≠ 0}, {i | C.v i (ψ ⟨_, hmem j.1⟩) ≠ 1}).Finite :=
    Set.finite_iUnion fun j => C.fin _ j.2
  have hgood : ∀ i, i ∉ (⋃ j : {j // ψ ⟨_, hmem j⟩ ≠ 0}, {i | C.v i (ψ ⟨_, hmem j.1⟩) ≠ 1}) →
      InChart ξ (segre y) c ⟨centre (x i), (hx i).1⟩ := by
    intro i hi
    obtain ⟨d, hd⟩ := tie.cover ⟨centre (x i), (hx i).1⟩
    obtain ⟨ρ, hρ⟩ := Val.of_mem (hd.2 c)
    have h1 := LieTangent.valAt_base hξ (C.v i).valuationSubring.subtype hρ
    rw [hgen i] at h1
    have h2 := Val.mul h1 (hz ⟨_, hmem d⟩)
    change ValAt ξ z (segre y c / segre y d * (segre y d / segre y c)) _ at h2
    rw [div_mul_div_cancel₀ hd.1, div_self hsc] at h2
    have h3 := LieTangent.valAt_unique hξ h2 (Val.one h₀)
    have h4 : C.v i (ψ ⟨_, hmem d⟩) = 1 := by
      by_contra hcon
      exact hi (Set.mem_iUnion.2 ⟨⟨d, right_ne_zero_of_mul_eq_one h3⟩, hcon⟩)
    have h5 := congrArg (C.v i) h3
    rw [map_mul, h4, mul_one, map_one] at h5
    have h6 := hunit i _ _ (hd.2 c) h1 h5
    refine ⟨hsc, fun j => ?_⟩
    have h7 := mul_mem (hd.2 j) h6.2.2
    rwa [inv_div, div_mul_div_cancel₀ hd.1] at h7
  refine ⟨z, ⟨x, hgen, fun U hU => ?_⟩, h₀, fun i => (hx i).1, ⟨fun k => ⟨c k, IsUnit.mk0 _ (hc k)⟩,
    fun k d hd => ⟨ne_zero_of_le hle hd.ne_zero, fun j => ?_⟩⟩, fun p hp => ⟨inFibre_of_zero hξ h₀ hp, fun i =>
      inFibre_of_zero hξ _ (Subtype.ext (by simpa using hp))⟩⟩
  · obtain ⟨a, ha, hu, hq⟩ := exists_chart_fun tie hch hU
    have ha0 : ψ ⟨a, ha⟩ ≠ 0 := ((unitAt_of_val hξ h₀ (hz ⟨a, ha⟩)).2 hu).ne_zero
    refine (hF.union (C.fin _ ha0)).subset fun i hi => ?_
    by_contra hcon
    rw [Set.mem_union, not_or] at hcon
    have h1 := hgood i hcon.1
    exact hi (hq _ h1 (hunit i a _ ((tie.ring c hsc a).1 ha _ h1) (hz ⟨a, ha⟩) (not_not.1 hcon.2)))
  · obtain ⟨m1, e1⟩ := hψ k d
    obtain ⟨m2, e2⟩ := hψ k j
    have v1 : ValAt ξ z (y ⟨k, d⟩ / y ⟨k, c k⟩) (w ⟨k, d⟩ / w ⟨k, c k⟩) := e1 ▸ hz ⟨_, m1⟩
    have v2 : ValAt ξ z (y ⟨k, j⟩ / y ⟨k, c k⟩) (w ⟨k, j⟩ / w ⟨k, c k⟩) := e2 ▸ hz ⟨_, m2⟩
    have hu := (unitAt_of_val hξ h₀ v1).1 (IsUnit.mk0 _ (div_ne_zero hd.ne_zero (hc k)))
    have hr := mul_mem (Val.mem v2 h₀) hu.2.2
    rw [inv_div, div_mul_div_cancel₀ (hy k)] at hr
    obtain ⟨r, hr⟩ := Val.of_mem hr
    refine ⟨r, hr, ?_⟩
    have h1 := Val.mul hr v1
    rw [div_mul_div_cancel₀ (ne_zero_of_le hle hd.ne_zero)] at h1
    have h2 := LieTangent.valAt_unique hξ h1 v2
    rw [← mul_div_assoc, div_left_inj' (hc k)] at h2
    exact h2.symm
end PositivityTheory.HtPt.Ci
