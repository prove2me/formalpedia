-- Prove2me | solution 1 for PositivityTheory.ThKCT.tateAbs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T13:05:57.102388+00:00
-- url     : https://prove2.me/submissions/1df221c1-7532-4834-99d9-fe1508552a02

import Mathlib
import Definitions.hex_82.hex_5b.Def_Development_WeilBound_ThetaLifts_SmallCones_ThetaUniq
import Definitions.hex_74.hex_6c.Def_Development_WeilBound_ThetaLifts_SmallCones_IdeleTop
import Definitions.hex_f7.hex_af.Def_GroundTheory_GlobalFields_TateThesis_GlobalZeta
import Definitions.hex_6f.hex_39.Def_CompanionTheory_AutomorphicTheory_UnitriangularMeasure_AdeleCoordinateMeasure_EllipticTorusNorm
import Definitions.hex_7a.hex_b1.Def_Development_WeilBound_ThetaLifts_SmallCones_TateAbs
import Theorems.hex_48.hex_79.Thm_PositivityTheory_ThKCT_Tate_transport
import Theorems.hex_c1.hex_b7.Thm_PositivityTheory_ThKCT_Tate_absE_eq
import Theorems.hex_55.hex_b1.Thm_PositivityTheory_ThKCT_Tate_norm_le
import Theorems.hex_6e.hex_b0.Thm_PositivityTheory_ThKCT_Tate_snd_eq
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_a0.hex_57.Thm_GlobalTheory_Doubling_IsIwasawa_norm_le
import Theorems.hex_da.hex_bb.Thm_GlobalTheory_LFun_Bounded_norm_le
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_59.hex_b7.Thm_GroundTheory_Global_exists_subset_idealFiniteAdeles
import Theorems.hex_9a.hex_0d.Thm_GroundTheory_Global_ideleModule_rpow_eq
import Theorems.hex_e3.hex_27.Thm_GroundTheory_Global_isOpen_idealFiniteAdeles
import Theorems.hex_e1.hex_c6.Thm_PositivityTheory_ThKCT_ideleTop


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKCT
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GroundTheory.Global GroundTheory.Global.AdeleBaseChange
namespace PositivityTheory.ThKCT
theorem _root_.solution : TateAbs := by
  intro F E _ _ _ _ _ σ B hB μ hμ z hz
  classical
  obtain ⟨-, _, _, _, _, _, -⟩ := ideleTop F E
  have hz1 : (1 : ℝ) < z := by exact_mod_cast hz
  have hk : 2 * (z : ℝ) + 2 < (2 * z + 3 : ℕ) := by push_cast; linarith
  refine ⟨(2 * z + 3) * Fintype.card (InfinitePlace E), fun C hC => ?_⟩
  obtain ⟨L, hL⟩ := exists_subset_idealFiniteAdeles (hC.image (continuous_snd.comp (Tate.cont_Φ (F := F) (E := E))))
  refine lt_of_le_of_lt ?_ (Tate.transport (Tate.Ψ F E) μ hz1 hk L)
  have hT : IsOpen {l : (AE F E)ˣ | (Tate.Φ F E l).2 ∈ idealFiniteAdeles L} :=
    (isOpen_idealFiniteAdeles L).preimage (continuous_snd.comp (Tate.cont_Φ.comp Units.continuous_val))
  refine le_trans (lintegral_mono_set (t := {l : (AE F E)ˣ | (Tate.Φ F E l).2 ∈ idealFiniteAdeles L})
    fun l ⟨c, hc, hl⟩ => hL ⟨c, hc, (Tate.snd_eq hl).symm⟩) ?_
  refine le_trans (setLIntegral_mono' hT.measurableSet fun l hl => ENNReal.ofReal_le_ofReal ?_) (setLIntegral_le_lintegral _ _)
  have hm : (IdeleGroup.toFinite E (Tate.Ψ F E l) : FiniteAdeleRing (𝓞 E) E) ∈ idealFiniteAdeles L := hl
  rw [finiteZetaBound, if_pos hm, Tate.absE_eq, ← Real.rpow_natCast, ideleModule_rpow_eq, infiniteZetaBound,
    Finset.prod_div_distrib, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_left (mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity)
    (Real.rpow_nonneg (IdeleGroup.finiteModule_pos _).le _)) (Finset.prod_pos fun _ _ => by positivity) ?_
  rw [pow_mul, ← Finset.card_univ, ← Finset.prod_const]
  refine Finset.prod_le_prod (fun _ _ => by positivity) fun W _ => pow_le_pow_left₀ (by positivity) ?_ _
  exact add_le_add le_rfl (Tate.norm_le hB.cm B.emb W l)
end PositivityTheory.ThKCT
