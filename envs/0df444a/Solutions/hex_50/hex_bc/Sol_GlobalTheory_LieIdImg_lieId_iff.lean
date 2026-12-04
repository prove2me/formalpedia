-- Prove2me | solution 1 for GlobalTheory.LieIdImg.lieId_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:11:11.330358+00:00
-- url     : https://prove2.me/submissions/885a99e7-085f-422c-92aa-b32e4f785d86

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_75.hex_43.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_ArcFramePointTruncation
import Definitions.hex_f6.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueConstantTangentVectorsAlongArc
import Definitions.hex_cb.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PmapsOfGenRelR
import Definitions.hex_8a.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_LieIdentityArcWitnessIff
import Theorems.hex_29.hex_ff.Thm_GlobalTheory_LieIdImg_genRelR_iff_genThrough
import Theorems.hex_71.hex_67.Thm_GlobalTheory_LieIdImg_dualMap_inl
import Theorems.hex_2d.hex_8c.Thm_GlobalTheory_LieIdImg_dualMap_eps
import Theorems.hex_fc.hex_40.Thm_GlobalTheory_LieIdImg_eq_dualMap
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_90.hex_dc.Thm_GlobalTheory_ConstLie_span_X_ne_top
import Theorems.hex_f2.hex_a2.Thm_GlobalTheory_ConstTan_isLocalRing_dual
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_32.hex_0e.Thm_P2M_GlobalTheory_ConstLie_spMap_comp__3c46dab742c0
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_62.hex_4a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_thick_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField CartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.ArcQ
open GlobalTheory GlobalTheory.LieIdImg
open ReciprocityTheory.ChartRestriction.G.Chart (dualMapR)
namespace GlobalTheory.LieIdImg
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model Xo c β) (A : Type) [CommRing A] [IsDomain A] [IsLocalRing A] (b : O →+* A) (a : ArcIn Dw l β A b) (χ : Sp (PowerSeries A) ⟶ Y.X) (W : Wit Y a χ) (ν : Out.GtPt a.D₀ (epsR A)) (v : epsR (PowerSeries A) ⟶ W.t.G), GlobalTheory.IndefiniteRowSideFullHecke.SectionsThroughEpsilonPoints.LieId W ν v ↔ (GlobalTheory.IndefiniteRowSideFullHecke.SectionsThroughEpsilonPoints.IsTanGt ν ∧ LieImg W ν v) := by
  intro E _ _ _ H Dw l Xo c O _ β Y A _ _ _ b a χ W ν v
  refine and_congr_right fun _ => ?_
  let I : Ideal (PowerSeries A) := Ideal.span {PowerSeries.X}
  have hloc : ∀ n, IsLocalRing (DualNumber (PowerSeries A ⧸ I ^ (n + 1))) := fun n =>
    have : IsLocalRing (PowerSeries A ⧸ I ^ (n + 1)) :=
      isLocalRing_quotient_pow (ConstLie.span_X_ne_top (A := A)) n
    ConstTan.isLocalRing_dual _
  have hs : ∀ n, spMap (algebraMap (PowerSeries A ⧸ I ^ (n + 1)) (DualNumber (PowerSeries A ⧸ I ^ (n + 1)))) ≫
      Out.thick (PowerSeries A) I n =
      spMap (dualMap (Ideal.Quotient.mk (I ^ (n + 1)))) ≫ (epsR (PowerSeries A)).hom := fun n =>
    (ConstLie.spMap_comp' _ _).trans ((congrArg spMap
      (RingHom.ext fun r => (dualMap_inl (Ideal.Quotient.mk (I ^ (n + 1))) r).symm)).trans
        (ConstLie.spMap_comp' _ _).symm)
  constructor
  · intro h n ρ κ vn h₁ h₂ h₃ h₄ _ h₆ x
    have := hloc n
    obtain ⟨vn', k₁, -, k₃⟩ := h n
    obtain rfl := eq_dualMap _ ρ h₁ h₂
    obtain rfl := eq_dualMap ((Ideal.Quotient.mk _).comp (PowerSeries.C (R := A))) κ h₃ h₄
    have := thick_mono (PowerSeries A) I n
    have hm : Mono (pullback.fst W.t.G.hom (Out.thick (PowerSeries A) I n)) := inferInstance
    obtain rfl : vn = vn' := hm.right_cancellation _ _ (h₆.trans k₁.symm)
    exact (genRelR_iff_genThrough W.spec.2.1 W.P.D.toPre.P.isLB a.D₀.P.isLB
      (DVR.pullGen_isGen _ _ _ _ ((W.P.U.gt n).t_gen _) vn) (ν.isGen x) _).2 (k₃ x)
  · intro h n
    have := hloc n
    let vn : Sp (DualNumber (PowerSeries A ⧸ I ^ (n + 1))) ⟶ (Out.thickObj (PowerSeries A) I n W.t.G).left :=
      pullback.lift (spMap (dualMap (Ideal.Quotient.mk (I ^ (n + 1)))) ≫ v.left) (spMap (algebraMap _ _))
        (by rw [Category.assoc, Over.w v, hs])
    have h' := h n _ _ vn (dualMap_inl _) (dualMap_eps _)
      (dualMap_inl ((Ideal.Quotient.mk _).comp (PowerSeries.C (R := A)))) (dualMap_eps _)
      (pullback.lift_snd _ _ _) (pullback.lift_fst _ _ _)
    refine ⟨vn, pullback.lift_fst _ _ _, (Category.assoc _ _ _).symm.trans ((h' 0).1 2), fun x => ?_⟩
    exact (genRelR_iff_genThrough W.spec.2.1 W.P.D.toPre.P.isLB a.D₀.P.isLB
      (DVR.pullGen_isGen _ _ _ _ ((W.P.U.gt n).t_gen _) vn) (ν.isGen x) _).1 (h' x)
end GlobalTheory.LieIdImg
