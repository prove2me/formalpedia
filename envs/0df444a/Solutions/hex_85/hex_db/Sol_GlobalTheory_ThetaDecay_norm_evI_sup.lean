-- Prove2me | solution 1 for GlobalTheory.ThetaDecay.norm_evI_sup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:57:21.860736+00:00
-- url     : https://prove2.me/submissions/45cebdff-aff0-4455-bf56-08d6f3aaaddc

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_af.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DHRealAdSmul
import Definitions.hex_f0.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchAt
import Definitions.hex_ec.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormArchLeSupInfinite
import Theorems.hex_ba.hex_40.Thm_GlobalTheory_ThetaDecay_evI_fst
import Theorems.hex_b0.hex_d6.Thm_GlobalTheory_ThetaDecay_evI_snd
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThetaDecay
open scoped TensorProduct NNReal Matrix
open scoped Classical
open GlobalTheory GlobalTheory.ThetaDecay
namespace GlobalTheory.ThetaDecay
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (a : AF F),
    (∀ w, ‖archAt F w a‖ ≤ ‖evI F a‖) ∧ ∀ B : ℝ, 0 ≤ B → (∀ w, ‖archAt F w a‖ ≤ B) → ‖evI F a‖ ≤ B := by
  intro F _ _ a
  refine ⟨fun w => ?_, fun B hB h => ?_⟩
  · rcases w.isReal_or_isComplex with hw | hw
    · have e := evI_fst F a ⟨w, hw⟩
      have : ‖archAt F w a‖ = ‖(evI F a).1 ⟨w, hw⟩‖ := by
        rw [← e, Complex.norm_real]
      rw [this]
      exact (norm_le_pi_norm _ _).trans (norm_fst_le _)
    · have e := evI_snd F a ⟨w, hw⟩
      have : ‖archAt F w a‖ = ‖(evI F a).2 ⟨w, hw⟩‖ := by rw [e]
      rw [this]
      exact (norm_le_pi_norm _ _).trans (norm_snd_le _)
  · rw [Prod.norm_def, max_le_iff]
    refine ⟨(pi_norm_le_iff_of_nonneg hB).2 fun v => ?_, (pi_norm_le_iff_of_nonneg hB).2 fun v => ?_⟩
    · have := h v.1
      rw [← evI_fst F a v, Complex.norm_real] at this
      exact this
    · have := h v.1
      rw [← evI_snd F a v] at this
      exact this
end GlobalTheory.ThetaDecay
