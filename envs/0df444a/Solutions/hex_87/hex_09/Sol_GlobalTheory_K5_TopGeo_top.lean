-- Prove2me | solution 1 for GlobalTheory.K5.TopGeo.top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T18:39:30.738976+00:00
-- url     : https://prove2.me/submissions/fd3d735e-afc3-43fb-b031-853af52e1e45

import Mathlib
import Definitions.hex_1c.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IntegralLocallyConstCochainModPow
import Definitions.hex_45.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTopologicalGeneratorTauTowerStatement
import Definitions.hex_b0.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricGaloisDenseTauPowMulFixingQRootsStatement
import Definitions.hex_40.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricH1ZetaSubOneKillsStatement
import Definitions.hex_87.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFiniteLevelApproxOfGeometricInvariantModPoStatement
import Definitions.hex_ac.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerTowerIntegerDecompositionByTauStatement
import Definitions.hex_aa.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricGaloisCoboundaryCongZeroModPrimePowStatement
import Definitions.hex_d3.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerCocycleTwistedCoboundary
import Theorems.hex_06.hex_60.Thm_GlobalTheory_K5_TopGeo_isInt_natCast
import Theorems.hex_7b.hex_3f.Thm_GlobalTheory_K5_TopGeo_cong_zero_k
import Theorems.hex_92.hex_8e.Thm_GlobalTheory_K5_TopGeo_coker_part
import Theorems.hex_c9.hex_44.Thm_GlobalTheory_K5_TopGeo_kern_part
import Theorems.hex_47.hex_8d.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_mul
import Theorems.hex_63.hex_bb.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_pow
import Theorems.hex_5f.hex_1e.Thm_Formalism_G_LogCR_Agree_mul
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
open GlobalTheory.K5
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.TopGeo
namespace GlobalTheory.K5.TopGeo
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∃ c : ℕ, ∀ (Ω : Type) [Field Ω] [Algebra (O0 p) Ω], IsClo p Ω →
  ∀ (T : Tower p Ω) (k : ℕ) (χ κ : Gal p Ω → ZMod (p ^ k)), IsKum T k (Ggeo p Ω) (T.qq k) κ →
  (∀ a : Gal p Ω → Ω, IntegralLocallyConstCochainModPow k (Ggeo p Ω) a → IsTwistedOneCocycle 0 k (Ggeo p Ω) χ a →
      ∃ o : Ω, IsInt p o ∧ (∀ g ∈ Ggeo p Ω, g o = o) ∧
        IsTwistedOneCoboundary 0 k (Ggeo p Ω) χ (fun g => (p : Ω) ^ c * a g - o * ((κ g).val : Ω))) ∧
  (∀ o : Ω, IsInt p o → (∀ g ∈ Ggeo p Ω, g o = o) →
      IsTwistedOneCoboundary 0 k (Ggeo p Ω) χ (fun g => o * ((κ g).val : Ω)) → Cong p k ((p : Ω) ^ c * o) 0) := by
  intro p _ hp
  refine ⟨3, fun Ω _ _ hΩ T k χ κ hκ => ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨fun a ha _ => ⟨0, isIntegral_zero, fun g _ => by simp, 0, isIntegral_zero, fun g hg => ?_⟩,
      fun o ho _ _ => cong_zero_k ?_⟩
    · apply cong_zero_k
      simp only [map_zero, sub_zero, zero_mul, mul_zero]
      exact ((isInt_natCast p).pow 3).mul (ha.1 g hg)
    · rw [sub_zero]; exact ((isInt_natCast p).pow 3).mul ho
  · refine ⟨fun a ha hc => ?_, fun o ho hoG hc => ?_⟩
    · obtain ⟨o, ho, hoG, X, hX, hXc⟩ := coker_part hp hΩ T k hk κ hκ a ha
        (fun g hg h hh => by simpa using hc g hg h hh)
      exact ⟨o, ho, hoG, X, hX, fun g hg => by simpa using hXc g hg⟩
    · obtain ⟨x, hx, hxc⟩ := hc
      exact kern_part hp hΩ T k hk κ hκ o ho hoG x hx (fun g hg => by simpa using hxc g hg)
end GlobalTheory.K5.TopGeo
