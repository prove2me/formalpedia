-- Prove2me | solution 1 for GlobalTheory.SplitDP.mem_ext_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T12:49:04.257685+00:00
-- url     : https://prove2.me/submissions/5468a347-938c-4ed7-b254-4ee8a1f31ae2

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_12.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDividedPowersOfCompOnGeneratorsStatement
import Definitions.hex_49.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDividedPowersSplitAugmentationExtension
import Theorems.hex_0c.hex_0e.Thm_GlobalTheory_SplitDP_sub_mem_aug
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul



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
theorem _root_.solution (h𝔞 : ∀ p, p ∈ 𝔞 ↔ ε p = 0) (x : P) :
    x ∈ J.map (algebraMap B P) ⊔ 𝔞 ↔ ε x ∈ J := by
  constructor
  · intro hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
    have hy' : y ∈ J.comap ε := by
      refine Ideal.map_le_iff_le_comap.2 ?_ hy
      intro a ha
      simp [Ideal.mem_comap, ha]
    rw [map_add, (h𝔞 z).1 hz, add_zero]
    exact hy'
  · intro h
    have hx : x = algebraMap B P (ε x) + (x - algebraMap B P (ε x)) := by ring
    rw [hx]
    exact Submodule.add_mem_sup (Ideal.mem_map_of_mem _ h) (sub_mem_aug h𝔞 x)
end GlobalTheory.SplitDP
