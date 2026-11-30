-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SpecialCurvesDim_eval__ratio_eq_zero_ebbd8b911bb1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:59:10.349045+00:00
-- url     : https://prove2.me/submissions/89f21cb3-b37f-4001-b0a5-908a0681a4ed

import Mathlib
import Definitions.hex_00.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTailLast
import Definitions.hex_7f.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TrdegEqOfLeOfIsAlgebraic
import Definitions.hex_a5.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PModelGenericPoint
import Definitions.hex_08.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSpecialCurvesDim
import Theorems.hex_30.hex_60.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SpecialCurvesDim_exists_clear_denominators_2af290170bb4
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_dc.hex_9c.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ModelGenericPoint_aeval_genPt_eq_zero_569a92072629
import Theorems.hex_71.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
import Theorems.hex_df.hex_31.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
import Theorems.hex_9a.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
import Theorems.hex_be.hex_39.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
import Theorems.hex_d2.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
import Theorems.hex_6e.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver mConeMapOver chartRingOver)
open GroundTheory.Heights₂.Heights.FieldNumbers (relDim)
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.SpecialCurvesDim
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {K : Type} [Fintype K] {ι : K → Type}
  {Ω : Type} [Field Ω] [Algebra O Ω]
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.SpecialCurvesDim
theorem _root_.solution (y : (Σ k, ι k) → Ω) (W : Ideal (NumbersDVR.MRing ι (IsLocalRing.ResidueField O)))
    [W.IsPrime] (hW : NumbersDVR.specialIdeal (mIdealOver O y) ≤ W) (c : ∀ k, ι k)
    (hyc : ∀ k, y ⟨k, c k⟩ ≠ 0) (hwc : ∀ k, ModelGenericPoint.genPt W ⟨k, c k⟩ ≠ 0)
    {f : MvPolynomial (Σ k, ι k) O} (hf : aeval (fun p => y p / y ⟨p.1, c p.1⟩) f = 0) :
    eval₂ ((algebraMap (IsLocalRing.ResidueField O) (FractionRing (NumbersDVR.MRing ι (IsLocalRing.ResidueField O) ⧸ W))).comp
      (IsLocalRing.residue O))
      (fun p => ModelGenericPoint.genPt W p / ModelGenericPoint.genPt W ⟨p.1, c p.1⟩) f = 0 := by
  obtain ⟨F, n, hF⟩ := exists_clear_denominators c f
  let χE : O →+* FractionRing (MvPolynomial K Ω) :=
    (algebraMap (MvPolynomial K Ω) (FractionRing (MvPolynomial K Ω))).comp
      ((algebraMap Ω (MvPolynomial K Ω)).comp (algebraMap O Ω))
  let vE : (Σ k, ι k) → FractionRing (MvPolynomial K Ω) := fun p =>
    algebraMap (MvPolynomial K Ω) (FractionRing (MvPolynomial K Ω)) (C (y p) * X p.1)
  have hinj : Function.Injective (algebraMap (MvPolynomial K Ω) (FractionRing (MvPolynomial K Ω))) :=
    IsFractionRing.injective _ _
  have hvE : ∀ k, vE ⟨k, c k⟩ ≠ 0 := fun k h =>
    mul_ne_zero (C_ne_zero.2 (hyc k)) (X_ne_zero _) ((map_eq_zero_iff _ hinj).1 h)
  have hcone : ∀ g, eval₂ χE vE g =
      algebraMap (MvPolynomial K Ω) (FractionRing (MvPolynomial K Ω)) (mConeMapOver O y g) := by
    intro g
    have : eval₂Hom χE vE =
        (algebraMap (MvPolynomial K Ω) (FractionRing (MvPolynomial K Ω))).comp (mConeMapOver O y).toRingHom := by
      refine MvPolynomial.ringHom_ext (fun a => ?_) (fun p => ?_)
      · simp [χE, mConeMapOver, MvPolynomial.algebraMap_eq]
      · simp [vE, mConeMapOver]
    exact RingHom.congr_fun this g
  have hv : (fun p : Σ k, ι k => vE p / vE ⟨p.1, c p.1⟩) =
      fun p => algebraMap (MvPolynomial K Ω) (FractionRing (MvPolynomial K Ω)) (C (y p / y ⟨p.1, c p.1⟩)) := by
    funext p
    rw [div_eq_iff (hvE p.1)]
    show algebraMap (MvPolynomial K Ω) (FractionRing (MvPolynomial K Ω)) (C (y p) * X p.1) =
      algebraMap (MvPolynomial K Ω) (FractionRing (MvPolynomial K Ω)) (C (y p / y ⟨p.1, c p.1⟩)) *
        algebraMap (MvPolynomial K Ω) (FractionRing (MvPolynomial K Ω)) (C (y ⟨p.1, c p.1⟩) * X p.1)
    rw [← map_mul, ← mul_assoc, ← C_mul, div_mul_cancel₀ _ (hyc p.1)]
  have hratio : ∀ g, eval₂ χE (fun p => vE p / vE ⟨p.1, c p.1⟩) g =
      algebraMap (MvPolynomial K Ω) (FractionRing (MvPolynomial K Ω))
        (C (aeval (fun p => y p / y ⟨p.1, c p.1⟩) g)) := by
    intro g
    rw [hv]
    have : eval₂Hom χE (fun p => algebraMap (MvPolynomial K Ω) (FractionRing (MvPolynomial K Ω))
        (C (y p / y ⟨p.1, c p.1⟩))) =
        ((algebraMap (MvPolynomial K Ω) (FractionRing (MvPolynomial K Ω))).comp C).comp
          (aeval (fun p => y p / y ⟨p.1, c p.1⟩)).toRingHom := by
      refine MvPolynomial.ringHom_ext (fun a => ?_) (fun p => ?_)
      · simp [χE, MvPolynomial.algebraMap_eq]
      · simp
    exact RingHom.congr_fun this g
  have hFI : F ∈ mIdealOver O y := by
    have h := hF _ χE vE hvE
    rw [hratio, hf, map_zero, map_zero, mul_zero, hcone] at h
    exact (map_eq_zero_iff _ hinj).1 h
  have hFW : MvPolynomial.map (IsLocalRing.residue O) F ∈ W := hW (Ideal.mem_map_of_mem _ hFI)
  rw [← ModelGenericPoint.aeval_genPt_eq_zero, aeval_def, eval₂_map] at hFW
  have h := hF _ ((algebraMap (IsLocalRing.ResidueField O) _).comp (IsLocalRing.residue O))
    (ModelGenericPoint.genPt W) hwc
  rw [hFW] at h
  exact (mul_eq_zero.1 h.symm).resolve_left (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun k _ => hwc k))
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.SpecialCurvesDim
