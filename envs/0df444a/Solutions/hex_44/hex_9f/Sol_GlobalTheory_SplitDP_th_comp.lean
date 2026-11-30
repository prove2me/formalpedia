-- Prove2me | solution 1 for GlobalTheory.SplitDP.th_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:26:39.40528+00:00
-- url     : https://prove2.me/submissions/230aafe6-e937-46bb-bccb-ac1de582e998

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_12.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDividedPowersOfCompOnGeneratorsStatement
import Definitions.hex_49.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDividedPowersSplitAugmentationExtension
import Theorems.hex_f2.hex_c1.Thm_GlobalTheory_SplitDP_th_of_mem
import Theorems.hex_3f.hex_1b.Thm_GlobalTheory_SplitDP_th_algebraMap
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DividedPowers GlobalTheory.Cris GlobalTheory.PDA
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SplitDP
open Finset
variable {B : Type} [CommRing B] {J : Ideal B} {P : Type} [CommRing P] [Algebra B P]
  {𝔞 : Ideal P}
variable {δ : DividedPowers J} {ε : P →ₐ[B] B} {η : DividedPowers 𝔞}
namespace GlobalTheory.SplitDP
theorem _root_.solution (h𝔞 : ∀ p, p ∈ 𝔞 ↔ ε p = 0) :
    ∀ x ∈ algebraMap B P '' (J : Set B) ∪ (𝔞 : Set P), ∀ m n : ℕ, n ≠ 0 →
      th δ ε η m (th δ ε η n x) = (m.uniformBell n : P) * th δ ε η (m * n) x := by
  rintro x (⟨j, hj, rfl⟩ | hx) m n hn
  · rw [th_algebraMap, th_algebraMap, th_algebraMap, δ.dpow_comp hn hj, map_mul, map_natCast]
  · rw [th_of_mem h𝔞 hx n, th_of_mem h𝔞 (η.dpow_mem hn hx), th_of_mem h𝔞 hx, η.dpow_comp hn hx]
end GlobalTheory.SplitDP
