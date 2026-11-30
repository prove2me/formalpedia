-- Prove2me | solution 1 for GlobalTheory.LiftPole.hasSimplePole_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:12:31.103711+00:00
-- url     : https://prove2.me/submissions/ca12feb8-23e8-485c-b9c5-08453556a8c5

import Mathlib
import Definitions.hex_6d.hex_f5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SimplePoleTwistedLift
import Definitions.hex_64.hex_7b.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HeckeLPartialContinuationHolds
import Definitions.hex_b4.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyEqOfIsZetaCont
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_HeckeGal_IsLAdicOf_inv
import Theorems.hex_4b.hex_08.Thm_GlobalTheory_HeckeGal_IsLAdicOf_mul
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_2a.hex_e6.Thm_GlobalTheory_LFun_UnrAt_inv
import Theorems.hex_b5.hex_55.Thm_GlobalTheory_LFun_UnrAt_mul
import Theorems.hex_8b.hex_04.Thm_GlobalTheory_Mem_PosDirichlet_congr
import Theorems.hex_cc.hex_b4.Thm_GlobalTheory_Mem_PosDirichlet_mul
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono
import Theorems.hex_b2.hex_34.Thm_GlobalTheory_SmGL_IsSmoothChar_inv
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LiftPole
open scoped Topology
open NumberField IsDedekindDomain Filter GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.SimplePoleTwistedLift
namespace GlobalTheory.LiftPole
theorem _root_.solution {Λ G : ℂ → ℂ} {s₀ : ℂ} (hG : AnalyticAt ℂ G s₀) (h0 : G s₀ ≠ 0)
    (h : ∀ᶠ s in 𝓝[≠] s₀, Λ s = (s - s₀)⁻¹ * G s) : HasSimplePole Λ s₀ := by
  have hM : MeromorphicAt (fun s => (s - s₀)⁻¹ * G s) s₀ :=
    ((analyticAt_id.sub analyticAt_const : AnalyticAt ℂ (fun s : ℂ => s - s₀) s₀).meromorphicAt.inv).mul
      hG.meromorphicAt
  have hΛ : MeromorphicAt Λ s₀ := hM.congr (h.mono fun s hs => hs.symm)
  refine ⟨hΛ, ?_, G s₀, h0, ?_⟩
  · rw [meromorphicOrderAt_eq_int_iff hΛ]
    refine ⟨G, hG, h0, h.mono fun s hs => ?_⟩
    rw [hs, zpow_neg_one, smul_eq_mul]
  · have hc : Tendsto G (𝓝[≠] s₀) (𝓝 (G s₀)) := hG.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine hc.congr' ?_
    filter_upwards [h, self_mem_nhdsWithin] with s hs hne
    rw [hs, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hne), one_mul]
end GlobalTheory.LiftPole
