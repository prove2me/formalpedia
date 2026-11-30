-- Prove2me | solution 1 for GlobalTheory.MomN.exists_per
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:50:31.046491+00:00
-- url     : https://prove2.me/submissions/13a2ca37-bd85-427d-8044-7d82bcc32c4e

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_e9.hex_44.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ThetaLawsUnitPeriod
import Definitions.hex_26.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LawsAndChart
import Theorems.hex_34.hex_b4.Thm_GlobalTheory_MomN_PeriodData_laws_and_chart
import Theorems.hex_6e.hex_b0.Thm_GlobalTheory_MomOne_FormalMul_hs
import Theorems.hex_71.hex_2c.Thm_GlobalTheory_MomOne_GenusOne_thetaLaws_unit_period
import Theorems.hex_2e.hex_8d.Thm_GlobalTheory_T_exists_imagQuadOrder_pair_and_evenTheta


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne GlobalTheory.MomN
open scoped ComplexConjugate BigOperators Topology
open GlobalTheory GlobalTheory.MomN
namespace GlobalTheory.MomN
theorem _root_.solution : ∀ (d q : ℕ) [Fact q.Prime] (ι : ℂ ≃+* ℂ_[q]), d.Prime → d % 16 = 7 → Split d q →
    ∃ (δ₀ : ℂ) (θ : ℂ → ℂ) (Ω : ℂ_[q]), Per d ι δ₀ θ Ω := by
  intro d q _ ι hd h7 hs
  obtain ⟨δ₀, hδ⟩ := IsAlgClosed.exists_pow_nat_eq (discr d) (by norm_num : 0 < 12)
  obtain ⟨⟨L, hL, hD⟩, θ, hθ⟩ := GlobalTheory.T.exists_imagQuadOrder_pair_and_evenTheta d hd h7
  have hδ0 : δ₀ ≠ 0 := (GenusOne.thetaLaws_unit_period d q δ₀ hd h7 hs hδ).choose_spec.2.1
  obtain ⟨Ω, hΩ, hT, hM⟩ := PeriodData.laws_and_chart d ι δ₀ θ L hd h7 hs hL hD hδ hδ0 hθ
  refine ⟨δ₀, θ, Ω, hθ, hδ, hδ0, fun ι' => ?_, hΩ, hT, hM⟩
  obtain ⟨Ω', h1, h2, -⟩ := PeriodData.laws_and_chart d ι' δ₀ θ L hd h7 hs hL hD hδ hδ0 hθ
  exact ⟨Ω', h1, h2⟩
end GlobalTheory.MomN
