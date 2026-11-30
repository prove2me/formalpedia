-- Prove2me | solution 1 for GlobalTheory.NeedB.KumLemma.kum_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:46:19.044367+00:00
-- url     : https://prove2.me/submissions/dce938ab-eb47-47c5-8f8b-7b50ba44f2c1

import Mathlib
import Definitions.hex_05.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFirstChernClassOfLineBundle
import Definitions.hex_2e.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerExponentOfGaloisElementIsKummerCharacter
import Theorems.hex_47.hex_85.Thm_GlobalTheory_NeedB_KumLemma_exists_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial IntermediateField
open GlobalTheory GlobalTheory.NeedB GlobalTheory.NeedB.KumLemma
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
namespace GlobalTheory.NeedB.KumLemma
theorem _root_.solution {N : ℕ} [NeZero N] {ζ θ : Ω} (hζ : IsPrimitiveRoot ζ N) (hθ : θ ≠ 0)
    (hN : θ ^ N ∈ Set.range (algebraMap K Ω)) (g : Ω ≃ₐ[K] Ω) :
    g θ = ζ ^ (kum (N := N) ζ θ g).val * θ := by
  have h := exists_pow hζ hθ hN g
  unfold kum
  rw [dif_pos h]
  exact h.choose_spec
end GlobalTheory.NeedB.KumLemma
