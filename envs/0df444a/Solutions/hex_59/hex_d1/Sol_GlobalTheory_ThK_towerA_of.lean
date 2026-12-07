-- Prove2me | solution 1 for GlobalTheory.ThK.towerA_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:11:01.527491+00:00
-- url     : https://prove2.me/submissions/05dff583-0876-441a-a4a1-3df867c6e971

import Mathlib
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_61.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHyperbolicPlaneSplitHermitianLatticeSpace
import Definitions.hex_13.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewHermitianSelfDualLatticeHyperbolicPlaneSplit
import Definitions.hex_99.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGoodSchrodingerModel
import Definitions.hex_c8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharactersRestrictionEta
import Definitions.hex_af.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTowerProperties
import Theorems.hex_d5.hex_b1.Thm_GlobalTheory_ThK_resEtaPow_of_add_two
import Theorems.hex_b0.hex_78.Thm_GlobalTheory_ThK_resEtaPow_div
import Theorems.hex_d8.hex_bd.Thm_GlobalTheory_ThK_isHecke_div
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_c5.hex_6e.Thm_Formalism_MainNotions_G_EpDef_lt
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_41.hex_8a.Thm_Formalism_PairingDivisionLocalBalance_GeV_sub
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_f5.hex_63.Thm_GlobalTheory_AbLaw_FromCube_weil
import Theorems.hex_2e.hex_52.Thm_GlobalTheory_Chamber_IsOrth_sub
import Theorems.hex_d8.hex_bd.Thm_GlobalTheory_HasQExpansion_sub
import Theorems.hex_d4.hex_81.Thm_GlobalTheory_HolDS_IsHolChamber_lt
import Theorems.hex_b0.hex_03.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CompletedLStripBounds_CompletedLBoundedInStrips_even
import Theorems.hex_d0.hex_8a.Thm_GlobalTheory_KTowerPlane_exists_hyperbolic_split
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_bb.hex_be.Thm_GlobalTheory_ModelEx_model_exists
import Theorems.hex_4b.hex_76.Thm_GlobalTheory_NbVec_IntE_sub
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_82.hex_0e.Thm_GlobalTheory_PlaneSkew_plane_skew
import Theorems.hex_61.hex_a1.Thm_GlobalTheory_RealWeil_Sm_good
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_b4.hex_e7.Thm_GlobalTheory_SplitHecke_IntM_sub
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_8b.hex_03.Thm_GlobalTheory_WeilExGen_exists_isWeil
import Theorems.hex_ce.hex_c8.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_sub
import Theorems.hex_c4.hex_5d.Thm_ReciprocityTheory_L2DbarEstimates_Ck_sub
import Theorems.hex_73.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Holo_sub
import Theorems.hex_9e.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_sub
import Theorems.hex_75.hex_af.Thm_UpperTheory_MUQ_even
import Theorems.hex_28.hex_be.Thm_UpperTheory_MU_even


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK
open scoped TensorProduct
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
namespace GlobalTheory.ThK
theorem _root_.solution (hP : GlobalTheory.FunPr.Hypotheses₂) : TowerA := by
  intro F E _ _ _ _ _ σ B b a' G X om om' hT hq0 hp
  have g := hT.geo
  have c := hT.chars
  have hb := g.aBig
  have hl := g.lt
  have he := g.eBig
  rw [hq0] at hb he
  obtain ⟨Y', V₁, H, hY', hV₁, hH⟩ := GlobalTheory.KTowerPlane.exists_hyperbolic_split F E σ B hT.base (b + 2) b rfl (by omega) G.V (b + 2 - G.p) G.p
    (by omega) hp g.hV 0 (b + 1) (by omega) (by omega)
  have hW0 := g.hW
  rw [hq0] at hW0
  obtain ⟨W', W₁, H', hW', hW₁, hH'⟩ := GlobalTheory.PlaneSkew.plane_skew F E σ B hT.base (b + 2 + a') (b + a') (by omega) (by omega) G.W
    (b + 2 + a' - (G.p + 0)) (G.p + 0) (by omega) (by omega) hW0 0 (b + 1) (by omega) (by omega)
  have hV0' : (reS G.V' G.V').IsHerm σ B 0 (a' - 0) := by
    have := g.hV'
    rw [hq0] at this
    exact this
  obtain ⟨M₁, hM₁⟩ := GlobalTheory.ModelEx.model_exists F E σ B hT.base b (b + a') V₁ W₁ _ _ _ _ hV₁ hW₁
  obtain ⟨M₁', hM₁'⟩ := GlobalTheory.ModelEx.model_exists F E σ B hT.base a' (b + a') (reS G.V' G.V') W₁ _ _ _ _ hV0' hW₁
  have rβ : ResEtaPow (Units.map (algebraMap F (AF F)).toMonoidHom).range X.β b := resEtaPow_of_add_two c.resβ
  obtain ⟨om₁, hom₁⟩ := GlobalTheory.WeilExGen.exists_isWeil hP F E σ B hT.base b (b + a') V₁ W₁ _ _ _ _ hV₁ hW₁ M₁ hM₁ X.β (X.β / X.α)
    c.heckeβ (isHecke_div c.heckeβ c.heckeα) rβ (resEtaPow_div rβ c.resα)
  obtain ⟨om₁', hom₁'⟩ := GlobalTheory.WeilExGen.exists_isWeil hP F E σ B hT.base a' (b + a') (reS G.V' G.V') W₁ _ _ _ _ hV0' hW₁ M₁' hM₁' X.α (X.α / X.β)
    c.heckeα (isHecke_div c.heckeα c.heckeβ) c.resα (by rw [Nat.add_comm]; exact resEtaPow_div c.resα rβ)
  refine ⟨Y', G.V', W', ⟨hT.base, ⟨g.lt, g.even, g.kappa, g.eBig, g.aBig, hY', g.hV',
      (by show (reS G.W W').IsSkew σ B (b + 2 + a' - (G.p + G.q)) (G.p + G.q); rw [hq0]; exact hW'),
      ⟨g.hM.rat, g.hM.vac, g.hM.std, g.hM.haar, g.hM.dom⟩, ⟨g.hM'.rat, g.hM'.vac, g.hM'.std, g.hM'.haar, g.hM'.dom⟩⟩,
      c, hT.weil, hT.weil'⟩,
    ⟨G.p - 1, 0, V₁, reS G.V' G.V', W₁, M₁, M₁'⟩, H, H', ⟨rfl, hq0, rfl, ?_, hH, hH'⟩, om₁, om₁', ⟨hT.base, ?_, ?_, hom₁, hom₁'⟩⟩
  · show G.p - 1 + 1 = G.p
    omega
  · refine ⟨?_, ?_, fun w => ?_, ?_, ?_, ?_, hV0', ?_, hM₁, hM₁'⟩
    · show a' < b
      omega
    · obtain ⟨k, hk⟩ := g.even
      exact ⟨k - 1, by omega⟩
    · have := g.kappa w
      push_cast at this ⊢
      omega
    · show 2 * (G.p - 1 + 0) + 1 < (b - a') / 2
      omega
    · show 2 * (G.p - 1 + 0) + 1 < a'
      omega
    · show V₁.IsHerm σ B (b - (G.p - 1)) (G.p - 1)
      rw [show b - (G.p - 1) = b + 2 - G.p - 1 by omega]
      exact hV₁
    · show W₁.IsSkew σ B (b + a' - (G.p - 1 + 0)) (G.p - 1 + 0)
      rw [show b + a' - (G.p - 1 + 0) = b + 2 + a' - (G.p + 0) - 1 by omega,
        show G.p - 1 + 0 = G.p + 0 - 1 by omega]
      exact hW₁
  · exact ⟨c.heckeα, c.heckeβ, c.resα, rβ, c.expα, c.expβ, c.disj, c.sub, c.ram, c.unrα, c.unrβ, c.good⟩
end GlobalTheory.ThK
