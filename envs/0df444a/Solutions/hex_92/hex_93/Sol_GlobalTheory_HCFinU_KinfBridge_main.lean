-- Prove2me | solution 1 for GlobalTheory.HCFinU.KinfBridge.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:18:05.634736+00:00
-- url     : https://prove2.me/submissions/8bfd9ae9-1574-4ecc-8d5f-027a609ffdfa

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_5d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFundamentalDomainMulRight
import Definitions.hex_25.hex_b8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_AdelicIsomorphismStatement
import Definitions.hex_45.hex_c4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_UnitaryPointsRankZeroSubsingleton
import Definitions.hex_e6.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BridgeSIsBridge
import Definitions.hex_e1.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmLatticeSelfDualHermitianExists
import Theorems.hex_78.hex_56.Thm_GlobalTheory_HCFinU_KinfBridge_bridgeS_mat
import Theorems.hex_1b.hex_f7.Thm_GlobalTheory_HCFinU_KinfBridge_thetaV_eq
import Theorems.hex_47.hex_fb.Thm_GlobalTheory_HCFinU_KinfBridge_bridge_kinf
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_1c.hex_3b.Thm_GlobalTheory_ThK_SquareIntegrability_toGAd_mat
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_34.hex_03.Thm_PI_InvTopW_thetaV_eq
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability GlobalTheory.ThetaCplV
open Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.HCFinU GlobalTheory.HCFinU.KinfBridge
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.AdBridge
namespace GlobalTheory.HCFinU.KinfBridge
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (hσ : ∀ x, σ (σ x) = x) (B : Base F E) (d r s : ℕ) (W : Spc F E d), B.IsGood σ → W.IsSkew σ B r s → ∀ (c : E) (hc : c ≠ 0), σ c = -c → ∀ (cm : @Formalism.BasicNotions.CMData F E _ _ _ _ (GlobalTheory.HCFinU.starOf σ hσ) _) (hJ : ∀ i j, σ ((c • W.J.map σ) j i) = (c • W.J.map σ) i j) (hdet : (c • W.J.map σ).det ≠ 0) (L : Submodule (𝓞 E) (Fin d → E)) (hfg : L.FG) (hspan : Submodule.span E (L : Set (Fin d → E)) = ⊤) (hdual : ∀ x : Fin d → E, x ∈ L ↔ ∀ y ∈ L, Formalism.UG.hform (σ : E →+* E) (c • W.J.map σ) y x ∈ (algebraMap (𝓞 E) E).range) (ε : InfinitePlace F → Fin d → Bool) (hφ : ∀ v (a : F), (B.emb v).1 (algebraMap F E a) = v.embedding a) (P : InfinitePlace F → Matrix (Fin d) (Fin d) ℂ) (hPu : ∀ v, IsUnit (P v)) (hP : ∀ v, (P v)ᴴ * (c • W.J.map σ).map (B.emb v).1 * P v = Formalism.REAL.Jm (ε v)), (∀ v, (P v)⁻¹ * W.θ v * P v = Formalism.REAL.Jm (ε v) ∨ (P v)⁻¹ * W.θ v * P v = -Formalism.REAL.Jm (ε v)) → ∀ (hs : σ = (GlobalTheory.HCFinU.mkI σ hσ cm (c • W.J.map σ) hJ hdet L hfg hspan hdual ε (fun v => (B.emb v).1) hφ P hPu hP).cm.sig) (k : GlobalTheory.Dec.Kinf (GlobalTheory.HCFinU.mkI σ hσ cm (c • W.J.map σ) hJ hdet L hfg hspan hdual ε (fun v => (B.emb v).1) hφ P hPu hP)), (toGAd hσ W.J hc).symm (GlobalTheory.HCFinU.bridgeS (GlobalTheory.HCFinU.mkI σ hσ cm (c • W.J.map σ) hJ hdet L hfg hspan hdual ε (fun v => (B.emb v).1) hφ P hPu hP) σ hs ((fun v => (k v).1), 1)) ∈ KInf σ W B.emb := by
  intro F E _ _ _ _ _ σ hσ B d r s W _ _ c hc _ cm hJ hdet L hfg hspan hdual ε hφ P hPu hP hθ hs k
  have hb := bridge_kinf (GlobalTheory.HCFinU.mkI σ hσ cm (c • W.J.map σ) hJ hdet L hfg hspan hdual ε (fun v => (B.emb v).1) hφ P hPu hP) k
  have hm := bridgeS_mat (GlobalTheory.HCFinU.mkI σ hσ cm (c • W.J.map σ) hJ hdet L hfg hspan hdual ε (fun v => (B.emb v).1) hφ P hPu hP) σ hs ((fun v => (k v).1), 1)
  rw [← hm] at hb
  generalize GlobalTheory.HCFinU.bridgeS (GlobalTheory.HCFinU.mkI σ hσ cm (c • W.J.map σ) hJ hdet L hfg hspan hdual ε (fun v => (B.emb v).1) hφ P hPu hP) σ hs ((fun v => (k v).1), 1) = h at hb ⊢
  have hg := toGAd_mat hσ W.J hc ((toGAd hσ W.J hc).symm h)
  replace hg := (congrArg (HA.mat (AF F) σ (c • W.J.map σ)) ((toGAd hσ W.J hc).apply_symm_apply h)).symm.trans hg
  have hg' : mat ((toGAd hσ W.J hc).symm h) =
      ((HA.mat (AF F) σ (c • W.J.map σ) h : GL (Fin d) (AF F ⊗[F] E)) : Matrix (Fin d) (Fin d) (AF F ⊗[F] E)) :=
    (congrArg Units.val hg).symm
  refine ⟨?_, fun w => ?_⟩
  · show At (evI F) (mat ((toGAd hσ W.J hc).symm h) - 1)
    rw [hg']
    exact hb.1
  · rw [hg']
    have h2 := hb.2 w (W.θ w) (hθ w)
    have h3 : (thetaV (GlobalTheory.HCFinU.mkI σ hσ cm (c • W.J.map σ) hJ hdet L hfg hspan hdual ε (fun v => (B.emb v).1) hφ P hPu hP) w : AF F ⊗[F] E → ℂ) = piInf (B.emb w) :=
      funext fun z => thetaV_eq (GlobalTheory.HCFinU.mkI σ hσ cm (c • W.J.map σ) hJ hdet L hfg hspan hdual ε (fun v => (B.emb v).1) hφ P hPu hP) w (B.emb w) rfl z
    rw [← h3]
    exact h2
end GlobalTheory.HCFinU.KinfBridge
