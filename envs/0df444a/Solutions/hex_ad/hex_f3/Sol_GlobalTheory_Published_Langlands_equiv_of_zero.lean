-- Prove2me | solution 1 for GlobalTheory.Published.Langlands.equiv_of_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T18:16:09.892209+00:00
-- url     : https://prove2.me/submissions/5957cb6a-df75-404d-ad5c-be76632d66c8

import Mathlib
import Definitions.hex_2e.hex_f4.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsStandardIndModule
import Definitions.hex_99.hex_4f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LanglandsClassification
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_89.hex_a6.Thm_Formalism_IndefR_Lift_IsAdjOf_unique
import Theorems.hex_20.hex_f5.Thm_Formalism_IndefR_Lift_IsBu_unique
import Theorems.hex_f3.hex_37.Thm_Formalism_IndefR_Lift_IsIo_unique
import Theorems.hex_67.hex_a5.Thm_Formalism_IndefR_Lift_IsKap_unique
import Theorems.hex_2c.hex_cd.Thm_Formalism_IndefR_Lift_IsLamP_unique
import Theorems.hex_f3.hex_0f.Thm_Formalism_IndefR_Lift_IsThetaP_unique
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_45.hex_7c.Thm_GlobalTheory_Dec_IsFdegG_unique
import Theorems.hex_cf.hex_0b.Thm_GlobalTheory_Dec_IsOpOf_unique
import Theorems.hex_fe.hex_08.Thm_GlobalTheory_Orb_IsCharFn_unique
import Theorems.hex_8b.hex_6c.Thm_GlobalTheory_Orb_IsQuotMeasure_unique
import Theorems.hex_1a.hex_31.Thm_GlobalTheory_RealInd_IsIndModel_unique
import Theorems.hex_00.hex_10.Thm_GlobalTheory_RealInd_isIndModel_zero
import Theorems.hex_eb.hex_30.Thm_GlobalTheory_RealInd_leviOne_zero
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_RestrMeas_IsHaarProd_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar)
open scoped InnerProductSpace Topology
open GlobalTheory GlobalTheory.Published
namespace GlobalTheory.Published
namespace Langlands
theorem _root_.solution {n : ℕ} {ε : Fin n → Bool} (I : IndModule ε) (h : I.a = 0) :
    I.M = ⊤ ∧ ∃ U : I.H ≃ₗᵢ[ℂ] I.V, ∀ g ∈ UJset ε, ∀ v, U (I.ρ g v) = I.σ g (U v) := by
  obtain ⟨⟨a, j, W, hW, hj, V, σ, hσ, s⟩, H, ρ, ι, hm⟩ := I
  obtain rfl : a = 0 := h
  have hU : IsURepOn (UJset ε) σ := by
    have := hσ.2.2.1
    rwa [leviOne_zero hW, mats_top] at this
  obtain ⟨U, -, hU⟩ := hm.unique (isIndModel_zero hW hU s) fun _ hf _ hy => indFun_mul_right hf hy
  exact ⟨leviOne_zero hW, U, mats_top (ε := ε) ▸ hU⟩
end Langlands
end GlobalTheory.Published
