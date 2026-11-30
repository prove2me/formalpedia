-- Prove2me | solution 1 for GlobalTheory.K5.EmbInj.emb_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:15:23.268794+00:00
-- url     : https://prove2.me/submissions/c28739d2-1057-4086-9c24-d34d38ce6f73

import Mathlib
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_07.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsTrDataGaussianIntOne
import Definitions.hex_26.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBasisOnZetaPowMulQPow
import Definitions.hex_ae.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingCyclotomicTowerLevel
import Definitions.hex_9b.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerEmbeddingInjective
import Theorems.hex_1d.hex_f7.Thm_GlobalTheory_K5_OnDVR_isDVR_On
import Theorems.hex_23.hex_85.Thm_GlobalTheory_K5_OnFree_on_free


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt GlobalTheory.K5
open scoped NNReal
noncomputable section
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.EmbInj
namespace GlobalTheory.K5.EmbInj
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [Algebra (O0 p) Ω], IsClo p Ω →
    ∀ (T : Tower p Ω) (n : ℕ), 1 ≤ n → ∀ ι : On p n →ₐ[O0 p] Ω, IsEmb T n ι →
      Function.Injective ι := by
  intro p _ Ω _ _ hc T n hn ι _
  obtain ⟨hdom, -, -⟩ := GlobalTheory.K5.OnDVR.isDVR_On p n hn
  obtain ⟨b, -⟩ := GlobalTheory.K5.OnFree.on_free p n
  haveI : Module.Finite (O0 p) (On p n) := Module.Finite.of_basis b
  haveI : Algebra.IsIntegral (O0 p) (On p n) := Algebra.IsIntegral.of_finite _ _
  rw [injective_iff_map_eq_zero]
  have hker : RingHom.ker (ι : On p n →+* Ω) = ⊥ := by
    apply Ideal.eq_bot_of_comap_eq_bot (R := O0 p)
    rw [eq_bot_iff]
    intro a ha
    rw [Ideal.mem_comap, RingHom.mem_ker] at ha
    have : algebraMap (O0 p) Ω a = 0 := by
      rw [← ι.commutes a]; exact ha
    rw [Ideal.mem_bot]
    exact hc.inj (this.trans (map_zero _).symm)
  intro x hx
  have : x ∈ RingHom.ker (ι : On p n →+* Ω) := hx
  rwa [hker, Ideal.mem_bot] at this
end GlobalTheory.K5.EmbInj
