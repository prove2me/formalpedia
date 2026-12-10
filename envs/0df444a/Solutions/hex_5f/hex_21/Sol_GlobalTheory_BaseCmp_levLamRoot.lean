-- Prove2me | solution 1 for GlobalTheory.BaseCmp.levLamRoot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T13:18:41.802682+00:00
-- url     : https://prove2.me/submissions/82dfc3bb-c0be-4e5e-861b-aafe184f6ba0

import Mathlib
import Definitions.hex_df.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NabBaseChange
import Definitions.hex_3d.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevelCharacterApplyEqLevelFunctionSwap
import Definitions.hex_9e.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelCharacterFiniteOrderDefiniteForms
import Theorems.hex_c0.hex_bb.Thm_GlobalTheory_BaseCmp_levFn_isOfFinOrder
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_79.hex_49.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_val_one
import Theorems.hex_da.hex_74.Thm_Formalism_L2_SG_Pf_LatDictZ_Z5_val_one
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_8b.hex_dc.Thm_GlobalTheory_AnalyticHom_val_one
import Theorems.hex_db.hex_76.Thm_GlobalTheory_MtLatConj_levelCharacter_apply_eq_levelFunction_swap
import Theorems.hex_68.hex_62.Thm_GlobalTheory_SeriesTie_IsRatScalar_intro
import Theorems.hex_38.hex_4a.Thm_GlobalTheory_ZH_RatModel_val_one
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism.L2.DIV NumberField
open scoped TensorProduct
open GlobalTheory GlobalTheory.BaseCmp
set_option maxHeartbeats 1600000
namespace GlobalTheory.BaseCmp
theorem _root_.solution : LevLamRoot := by
  intro D S T B t k
  have h : IsOfFinOrder (B.levLam t k) := by
    rw [GlobalTheory.MtLatConj.levelCharacter_apply_eq_levelFunction_swap]
    exact levFn_isOfFinOrder _ _ _
  obtain ⟨m, hm, hmo⟩ := (isOfFinOrder_iff_pow_eq_one).1 h
  exact ⟨m, hm.ne', by rw [← Units.val_pow_eq_pow_val, hmo, Units.val_one]⟩
end GlobalTheory.BaseCmp
