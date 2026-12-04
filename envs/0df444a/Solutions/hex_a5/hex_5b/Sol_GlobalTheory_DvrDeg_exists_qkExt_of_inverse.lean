-- Prove2me | solution 1 for GlobalTheory.DvrDeg.exists_qkExt_of_inverse
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T04:04:25.011125+00:00
-- url     : https://prove2.me/submissions/59fdbb67-60ac-45bc-939a-f64e0833480b

import Mathlib
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
import Definitions.hex_36.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsDegenerationPreDataOverSubfield
import Definitions.hex_d6.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsDegenerationDataExtensionOverDvr
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_32.hex_dd.Thm_GlobalTheory_TorusExt_eq_gtExt_iff
import Theorems.hex_d5.hex_f2.Thm_GlobalTheory_TorusExt_extMap_jFK
import Theorems.hex_05.hex_ef.Thm_GlobalTheory_TorusExt_gtExt_b
import Theorems.hex_01.hex_54.Thm_GlobalTheory_TorusExt_gtExt_val
import Theorems.hex_cc.hex_1e.Thm_GlobalTheory_TorusExt_isNsmul_iff_eq
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_ab.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_DVR_comp_cP
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_1e.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isIota_iff
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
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
open GlobalTheory GlobalTheory.DvrDeg
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ArcPull GlobalTheory.PsiEvenPull
attribute [local instance] Over.cartesianMonoidalCategory
variable {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R']
attribute [local instance] TorusExt.gtGroup
namespace GlobalTheory.DvrDeg
theorem _root_.solution {D : DegPre R} {F F' : Type} [Field F] [Field F'] [Algebra (FractionRing R) F]
    [Algebra (FractionRing R) F'] (f : F →+* F') (σ : F' →+* F) (h : f.comp σ = RingHom.id F')
    (hσ : σ.comp (algebraMap (FractionRing R) F') = algebraMap (FractionRing R) F) {k : ℕ} (q : QkPt D F' k) :
    ∃ p : QkPt D F k, QkExt f p q := by
  obtain ⟨g, h₁, h₂⟩ := q.eq
  obtain ⟨hb, hv⟩ := (isIota_iff _ _).1 h₂
  have e₁ : GtPtF.IsNsmul k (TorusExt.gtExt D σ hσ q.g) (TorusExt.gtExt D σ hσ g) := by
    rw [TorusExt.isNsmul_iff_eq] at h₁ ⊢
    rw [h₁, map_nsmul]
  have e₂ : GtPtF.IsIota q.y (TorusExt.gtExt D σ hσ g) :=
    (isIota_iff _ _).2 ⟨by rw [TorusExt.gtExt_b, hb, DVR.comp_cP], fun χ y J hJ =>
      (TorusExt.gtExt_val σ hσ _ χ hJ).trans ((val_corr hJ (h₂.2 χ) _).trans ((val_pull hJ _ _ _).trans
        (congrArg (fun r => val (D.tau q.y χ) r y J) (TorusExt.extMap_jFK σ hσ))))⟩
  have hs : spMap f ≫ spMap σ = 𝟙 _ := by
    rw [← spMap_comp, h]; exact Spec.map_id (CommRingCat.of F')
  obtain ⟨b, v⟩ := (TorusExt.eq_gtExt_iff σ hσ q.g _).1 rfl
  refine ⟨⟨q.y, TorusExt.gtExt D σ hσ q.g, _, e₁, e₂⟩, rfl, ?_, fun χ => corr_of_val D.P.isLB fun y J hJ => ?_⟩
  · show q.g.b.left = spMap f ≫ (TorusExt.gtExt D σ hσ q.g).b.left
    rw [b, ← Category.assoc, hs]
    exact (Category.id_comp _).symm
  · refine Eq.symm ((val_pull hJ _ _ _).trans ((val_corr hJ (v χ) _).trans ((val_pull hJ _ _ _).trans ?_)))
    exact congrArg (fun r => val (q.g.s χ) r y J) ((Category.assoc _ _ _).trans
      ((congrArg (𝟙 _ ≫ ·) hs).trans (Category.id_comp _)))
end GlobalTheory.DvrDeg
