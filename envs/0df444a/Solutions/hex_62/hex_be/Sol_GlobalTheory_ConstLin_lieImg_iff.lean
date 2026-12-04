-- Prove2me | solution 1 for GlobalTheory.ConstLin.lieImg_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:04:06.585151+00:00
-- url     : https://prove2.me/submissions/fb1b7ddf-581f-48fc-8424-c0dd98d627c5

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_d9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueIsPointOfDualNumber
import Definitions.hex_6e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsGtPtGenRelRField
import Definitions.hex_2a.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstantTangentEqFormalPointTransported
import Definitions.hex_ca.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstantTangentReductionEqOrigin
import Definitions.hex_45.hex_19.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LieImgIffIsLieComb
import Theorems.hex_b9.hex_d3.Thm_GlobalTheory_ConstLin_hasCoords_iff_genRelR
import Theorems.hex_33.hex_60.Thm_GlobalTheory_ConstLin_dualMapR_over
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_14.hex_b3.Thm_GlobalTheory_ConstTanFormal_dualMapR_surjective
import Theorems.hex_cf.hex_ea.Thm_GlobalTheory_ConstTanFormal_ker_dualMapR_mk
import Theorems.hex_38.hex_a0.Thm_GlobalTheory_ConstTan_dualMapR_eps
import Theorems.hex_81.hex_22.Thm_GlobalTheory_ConstTan_dualMapR_inl
import Theorems.hex_2b.hex_ed.Thm_GlobalTheory_ConstTan_eq_dualMapR
import Theorems.hex_f2.hex_a2.Thm_GlobalTheory_ConstTan_isLocalRing_dual
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_2b.hex_0b.Thm_GlobalTheory_FormalPoint_isPointOf_iff_reduction
import Theorems.hex_3a.hex_6b.Thm_GlobalTheory_FormalPoint_reduction_fstG
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Chart (dualMapR)
open GlobalTheory GlobalTheory.ConstLin
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.ArcQ GlobalTheory.ConstTan
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β} {A : Type} [CommRing A]
  [IsDomain A] [IsLocalRing A] {b : O →+* A} {a : ArcIn Dw l β A b} {χ : Sp (PowerSeries A) ⟶ Y.X}
namespace GlobalTheory.ConstLin
theorem _root_.solution (W : Wit Y a χ) {ν : GtPt a.D₀ (epsR A)} {g : GtPt W.P.D.toPre (epsR (PowerSeries A))}
    (h : Reads W ν g) (v : epsR (PowerSeries A) ⟶ W.t.G) :
    LieImg W ν v ↔ FormalPoint.IsPointOf W.P.U.toUnifPre g v := by
  let I : Ideal (PowerSeries A) := Ideal.span {PowerSeries.X}
  have hI : I ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    exact PowerSeries.X_prime.not_unit
  have loc : ∀ n, IsLocalRing (DualNumber (PowerSeries A ⧸ I ^ (n + 1))) := fun n =>
    have : IsLocalRing (PowerSeries A ⧸ I ^ (n + 1)) := isLocalRing_quotient_pow hI n
    isLocalRing_dual _
  have hκ : ∀ n, spMap (dualMapR (Ideal.Quotient.mk (I ^ (n + 1)))) ≫ spMap (dualMapR (PowerSeries.C (R := A))) =
      spMap ((dualMapR (Ideal.Quotient.mk (I ^ (n + 1)))).comp (dualMapR (PowerSeries.C (R := A)))) := fun n =>
    (Spec.map_comp _ _).symm
  constructor
  · intro hL
    refine (FormalPoint.isPointOf_iff_reduction _ g v).2 fun n => ?_
    have := loc n
    let ρ : DualNumber (PowerSeries A) →+* DualNumber (PowerSeries A ⧸ I ^ (n + 1)) := dualMapR (Ideal.Quotient.mk _)
    let s : Sp (DualNumber (PowerSeries A ⧸ I ^ (n + 1))) ⟶ Sp (PowerSeries A ⧸ I ^ (n + 1)) := spMap (algebraMap _ _)
    have hs : s ≫ thick (PowerSeries A) I n = spMap ρ ≫ (epsR (PowerSeries A)).hom := (dualMapR_over _).symm
    let xe : Sp (DualNumber (PowerSeries A ⧸ I ^ (n + 1))) ⟶ (thickObj (PowerSeries A) I n W.t.G).left :=
      pullback.lift (spMap ρ ≫ v.left) s (by rw [Category.assoc, Over.w v, hs])
    have hx : xe ≫ (fstG I n W.t.G).left = spMap ρ ≫ v.left := pullback.lift_fst _ _ _
    have h' := hL n ρ (ρ.comp (dualMapR (PowerSeries.C (R := A)))) xe (dualMapR_inl _) (dualMapR_eps _)
      (fun r => (congrArg ρ (dualMapR_inl _ r)).trans (dualMapR_inl _ _))
      ((congrArg ρ (dualMapR_eps _)).trans (dualMapR_eps _)) (pullback.lift_snd _ _ _) hx
    rw [← hκ n] at h'
    have hc := (hasCoords_iff_genRelR W.P.U.toUnifPre W.spec.1 W.spec.2.1 W.e.toEquiv h n (spMap ρ) xe
      (by rw [← Category.assoc, hx, Category.assoc, Over.w v])).2 h'
    let J : Ideal (DualNumber (PowerSeries A)) := I.map (algebraMap (PowerSeries A) (DualNumber (PowerSeries A)))
    have hk : RingHom.ker ρ ≤ RingHom.ker (Ideal.Quotient.mk (J ^ (n + 1))) := by
      rw [Ideal.mk_ker, ← Ideal.map_pow]
      exact ConstTanFormal.ker_dualMapR_mk _
    have hsurj : Function.Surjective ρ := ConstTanFormal.dualMapR_surjective Ideal.Quotient.mk_surjective
    let q := ρ.liftOfSurjective hsurj ⟨_, hk⟩
    have hq : spMap q ≫ spMap ρ = adicLevelι J (n + 1) :=
      (spMap_comp _ _).symm.trans (congrArg spMap (RingHom.liftOfSurjective_comp ρ hsurj _))
    have hr : FormalPoint.reduction I v n = spMap q ≫ xe := by
      rw [← cancel_mono (fstG I n W.t.G).left, FormalPoint.reduction_fstG, Category.assoc, hx, ← Category.assoc, hq]
    have := hc.comp (spMap q)
    rw [hq, ← hr] at this
    exact this
  · intro hP n ρ κ vn h₁ h₂ h₃ h₄ _ h₆
    have := loc n
    obtain rfl := eq_dualMapR (Ideal.Quotient.mk (I ^ (n + 1))) ρ h₁ h₂
    obtain rfl : κ = (dualMapR (Ideal.Quotient.mk (I ^ (n + 1)))).comp (dualMapR (PowerSeries.C (R := A))) :=
      (eq_dualMapR ((Ideal.Quotient.mk (I ^ (n + 1))).comp (PowerSeries.C (R := A))) κ h₃ h₄).trans
        (eq_dualMapR _ _ (fun r => (congrArg _ (dualMapR_inl _ r)).trans (dualMapR_inl _ _))
          ((congrArg _ (dualMapR_eps _)).trans (dualMapR_eps _))).symm
    rw [← hκ n]
    exact (hasCoords_iff_genRelR W.P.U.toUnifPre W.spec.1 W.spec.2.1 W.e.toEquiv h n _ vn
      (by rw [← Category.assoc, h₆, Category.assoc, Over.w v])).1 (hP n _ _ vn h₆)
end GlobalTheory.ConstLin
