-- Prove2me | solution 1 for GlobalTheory.HatNF.StartForm.phase
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:11:30.29416+00:00
-- url     : https://prove2.me/submissions/9de08d2e-1a22-42fe-b152-475a26418c01

import Mathlib
import Definitions.hex_8c.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Jets_SameFns
import Definitions.hex_ef.hex_32.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FrameStartConstantsNormalFormEmptyWord
import Theorems.hex_70.hex_58.Thm_GlobalTheory_HatNF_StartForm_prod_mul_prod_eq_one
import Theorems.hex_16.hex_01.Thm_GlobalTheory_HatNF_StartForm_comm_of_closure
import Theorems.hex_63.hex_0c.Thm_GlobalTheory_HatNF_StartForm_prod_mem
import Theorems.hex_8d.hex_ca.Thm_Formalism_FourierDecayAlt_P_Fr8_mGGi
import Theorems.hex_87.hex_99.Thm_P2M_Formalism_FourierDecayAlt_P_Fr6_m__a48552dddec1
import Theorems.hex_13.hex_31.Thm_P2M_Formalism_FourierDecayAlt_P_Fr6_m_b_7adf99bcd4b9
import Theorems.hex_45.hex_1a.Thm_P2M_Formalism_FourierDecayAlt_P_Fr6_m_bi_eceda3456cd5
import Theorems.hex_ab.hex_c7.Thm_P2M_Formalism_FourierDecayAlt_P_Fr6_m_i_a463cf438c72
import Theorems.hex_3c.hex_99.Thm_P2M_Formalism_FourierDecayAlt_P_Fr8_m__071036119794
import Theorems.hex_01.hex_75.Thm_P2M_Formalism_FourierDecayAlt_P_Fr8_m_b_8bb7912692ae
import Theorems.hex_b8.hex_76.Thm_P2M_Formalism_FourierDecayAlt_P_Fr8_m_bi_189708a67289
import Theorems.hex_99.hex_c8.Thm_P2M_Formalism_FourierDecayAlt_P_Fr8_m_i_b966c50babe5
import Theorems.hex_5f.hex_b9.Thm_P2M_Formalism_FourierDecayAlt_P_Fr9_m__99f5b295c9de
import Theorems.hex_01.hex_a7.Thm_P2M_Formalism_FourierDecayAlt_P_Fr9_m_b_c2aaaddc0865
import Theorems.hex_29.hex_7c.Thm_P2M_Formalism_FourierDecayAlt_P_Fr9_m_bi_ff10c4ded450
import Theorems.hex_02.hex_fc.Thm_P2M_Formalism_FourierDecayAlt_P_Fr9_m_i_e9f2f11151ee


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
open GlobalTheory GlobalTheory.HatNF GlobalTheory.HatNF.StartForm
variable {A : Type} [Ring A] [Algebra ℂ A] {r : ℕ}
namespace GlobalTheory.HatNF.StartForm
theorem _root_.solution (L : LevelData A r) : L.ζb * L.ζi * L.GGi * (L.D * L.Dbi) * (L.Drb * L.Dri) = L.GGi := by
  have mc : ∀ i, L.c i ∈ L.fns := fun i => by simp [LevelData.fns]
  have mci : ∀ i, L.ci i ∈ L.fns := fun i => by simp [LevelData.fns]
  have mcb : ∀ i, L.cb i ∈ L.fns := fun i => by simp [LevelData.fns]
  have mcbi : ∀ i, L.cbi i ∈ L.fns := fun i => by simp [LevelData.fns]
  have h1 : L.Dr * L.Dri = 1 :=
    prod_mul_prod_eq_one r _ _ (fun i j => L.fns_comm _ (mc i) _ (mci j)) L.c_ci
  have h2 : L.Drbi * L.Drb = 1 :=
    prod_mul_prod_eq_one r _ _ (fun i j => L.fns_comm _ (mcbi i) _ (mcb j)) L.cbi_cb
  have mDr : L.Dr ∈ Submonoid.closure L.fns := prod_mem L _ mc
  have mζ : L.ζ ∈ Submonoid.closure L.fns := Submonoid.subset_closure (by simp [LevelData.fns])
  have mζi : L.ζi ∈ Submonoid.closure L.fns := Submonoid.subset_closure (by simp [LevelData.fns])
  have mζb : L.ζb ∈ Submonoid.closure L.fns := Submonoid.subset_closure (by simp [LevelData.fns])
  have mζbi : L.ζbi ∈ Submonoid.closure L.fns := Submonoid.subset_closure (by simp [LevelData.fns])
  have mGGi : L.GGi ∈ Submonoid.closure L.fns := Submonoid.subset_closure (by simp [LevelData.fns])
  have e1 : L.D * L.Dbi * (L.Drb * L.Dri) = L.ζ * L.ζbi := by
    calc L.D * L.Dbi * (L.Drb * L.Dri) = L.Dr * (L.ζ * L.ζbi) * (L.Drbi * L.Drb) * L.Dri := by
          simp only [LevelData.D, LevelData.Dbi, mul_assoc]
      _ = L.ζ * L.ζbi := by
          rw [h2, mul_one, (comm_of_closure L mDr (mul_mem mζ mζbi)).eq, mul_assoc, h1, mul_one]
  rw [mul_assoc _ (L.D * L.Dbi), e1, (comm_of_closure L (mul_mem mζb mζi) mGGi).eq]
  calc L.GGi * (L.ζb * L.ζi) * (L.ζ * L.ζbi) = L.GGi * (L.ζb * (L.ζi * L.ζ) * L.ζbi) := by simp only [mul_assoc]
    _ = L.GGi := by rw [L.ζi_ζ, mul_one, L.ζb_ζbi, mul_one]
end GlobalTheory.HatNF.StartForm
