-- Prove2me | solution 1 for GlobalTheory.HatNF.Den.star_fns
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T14:04:17.657222+00:00
-- url     : https://prove2.me/submissions/45598273-4dfc-4823-ab90-68759852b41b

import Mathlib
import Definitions.hex_8c.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Jets_SameFns
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_5d.hex_33.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HatLettersPassDiGIBoundedFactors
import Theorems.hex_fb.hex_71.Thm_GlobalTheory_HatNF_Den_star_inv
import Theorems.hex_4a.hex_5b.Thm_Formalism_FourierDecayAlt_P_Fr10_star_inv
import Theorems.hex_e4.hex_ae.Thm_Formalism_FourierDecayAlt_P_Fr7_star_inv
import Theorems.hex_a5.hex_5d.Thm_Formalism_FourierDecayAlt_P_Fr8_star_inv
import Theorems.hex_26.hex_1c.Thm_Formalism_FourierDecayAlt_P_RuleGD_m_GG
import Theorems.hex_6f.hex_88.Thm_Formalism_FourierDecayAlt_P_RuleGD_m_GGi
import Theorems.hex_d5.hex_4e.Thm_Formalism_FourierDecayAlt_P_RuleGD_m_c
import Theorems.hex_77.hex_e7.Thm_Formalism_FourierDecayAlt_P_RuleGD_m_cb
import Theorems.hex_b2.hex_07.Thm_Formalism_FourierDecayAlt_P_RuleGD_m_cbi
import Theorems.hex_cc.hex_ac.Thm_Formalism_FourierDecayAlt_P_RuleGD_m_ci
import Theorems.hex_af.hex_6b.Thm_P2M_Formalism_FourierDecayAlt_P_RuleGD_m___020c678e767a
import Theorems.hex_98.hex_ca.Thm_P2M_Formalism_FourierDecayAlt_P_RuleGD_m__b_202003117e66
import Theorems.hex_a4.hex_0a.Thm_P2M_Formalism_FourierDecayAlt_P_RuleGD_m__bi_812628c5ee53
import Theorems.hex_bd.hex_db.Thm_P2M_Formalism_FourierDecayAlt_P_RuleGD_m__i_0b1ea39e3534


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.HatNF GlobalTheory.HatNF.Den
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
open Formalism.FourierDecayAlt.P.RuleGD
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] {r : ℕ} (L : LevelData A r)
namespace GlobalTheory.HatNF.Den
theorem _root_.solution [StarModule ℂ A] (hs : IsStarLevel L) (hc : ∀ l, star (L.c l) = L.cb l)
    (hci : ∀ l, star (L.ci l) = L.cbi l) {f : A} (hf : f ∈ L.fns) : star f ∈ L.fns := by
  have hs' : star L.ζ = L.ζb ∧ star L.nab = L.nabs ∧ star L.TT = L.TT := hs
  have hzb : star L.ζb = L.ζ := by rw [← hs'.1, star_star]
  have hGG : star L.GG = L.GG := by
    rw [L.GG_def, star_sub, star_mul, hs'.1, hzb, ← algebraMap_star_comm, hs'.2.2]
  rcases hf with ((((⟨l, rfl⟩ | ⟨l, rfl⟩) | ⟨l, rfl⟩) | ⟨l, rfl⟩) | hf)
  · rw [hc]; exact m_cb L l
  · rw [hci]; exact m_cbi L l
  · rw [← hc, star_star]; exact m_c L l
  · rw [← hci, star_star]; exact m_ci L l
  · rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hs'.1]; exact m_ζb L
    · rw [star_inv L.ζ_ζi L.ζb_ζbi hs'.1]; exact m_ζbi L
    · rw [hzb]; exact m_ζ L
    · rw [star_inv L.ζb_ζbi L.ζ_ζi hzb]; exact m_ζi L
    · rw [hGG]; exact m_GG L
    · rw [star_inv L.GG_GGi L.GG_GGi hGG]; exact m_GGi L
end GlobalTheory.HatNF.Den
