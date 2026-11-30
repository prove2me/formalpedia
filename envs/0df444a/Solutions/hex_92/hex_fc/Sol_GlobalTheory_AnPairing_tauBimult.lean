-- Prove2me | solution 1 for GlobalTheory.AnPairing.tauBimult
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:41:06.514618+00:00
-- url     : https://prove2.me/submissions/caf86ec3-323f-4371-bc47-b629d368e222

import Mathlib
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_82.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ExistsChartComplexPoint
import Definitions.hex_de.hex_88.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueFamOfReps
import Definitions.hex_4f.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FormalThetaSumShiftPeriodDiv
import Definitions.hex_4a.hex_92.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SectionsEquivAnArcTheta
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_90.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPhiEqShift
import Theorems.hex_ab.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_DVR_comp_cP
import Theorems.hex_4f.hex_fd.Thm_ReciprocityTheory_ChartRestriction_G_DVR_gt_mul
import Theorems.hex_b4.hex_88.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tau_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_72.hex_48.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_cub
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AnPairing
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open FrameValue TwistedTheta
variable {O : Type} [CommRing O] [StarRing O] [Algebra (FractionRing ℂ) ℂ] [IsScalarTower ℂ (FractionRing ℂ) ℂ]
  {D : DegPre ℂ} [Module O D.X] {oa : D.OAct O} (d : GtDict D oa)
include d
namespace GlobalTheory.AnPairing
theorem _root_.solution : D.TauBimult := by
  intro a a' b
  obtain ⟨b, rfl⟩ := d.eX.surjective b
  have hb : Function.Bijective (algebraMap (FractionRing ℂ) ℂ) := ⟨RingHom.injective _, fun x =>
    ⟨algebraMap ℂ _ x, (IsScalarTower.algebraMap_apply ℂ (FractionRing ℂ) ℂ x).symm⟩⟩
  have : IsIso (CommRingCat.ofHom (algebraMap (FractionRing ℂ) ℂ)) :=
    (RingEquiv.ofBijective _ hb).toCommRingCatIso.isIso_hom
  have : IsIso (jFK (R := ℂ) ℂ) := inferInstanceAs (IsIso (Spec.map _))
  let σ : TK ℂ ⟶ TF (R := ℂ) ℂ := Over.homMk (inv (jFK (R := ℂ) ℂ)) (IsIso.inv_hom_id_assoc _ _)
  have hσ : σ.left ≫ jFK (R := ℂ) ℂ = 𝟙 _ := IsIso.inv_hom_id _
  have hι := d.iota (AnArc.La.mk b 0 0)
  refine corr_of_val D.P.isLB fun y J hJ => ?_
  have hv : ∀ χ, val ((d.ex₀ (d.A.P0 (AnArc.La.mk b 0 0))).s χ) σ.left y J = val (D.tau χ (d.eX b)) (𝟙 _) y J :=
    fun χ => (val_corr hJ (hι.2 χ) σ.left).trans ((val_pull hJ _ _ _).trans ((tau_symm σ hJ _ _).trans (by rw [hσ]; rfl)))
  have e := gt_mul σ hJ (d.ex₀ (d.A.P0 (AnArc.La.mk b 0 0))) a a'
  have e₁ : σ ≫ (d.ex₀ (d.A.P0 (AnArc.La.mk b 0 0))).b = cP D _ (d.eX b) := by
    rw [hι.1]; exact comp_cP D σ _
  rw [hv, hv, hv, e₁] at e
  refine (val_mul hJ _ _ _).trans (Eq.trans (congrArg₂ (· * ·) rfl ?_) (e.trans (val_mul hJ _ _ _).symm))
  refine (val_cub D.cub (𝟙 (TK ℂ)) hJ (cP D _ a) (cP D _ a') (cP D _ (d.eX b))).trans ?_
  rw [Category.id_comp, Category.id_comp, Category.id_comp]
end GlobalTheory.AnPairing
