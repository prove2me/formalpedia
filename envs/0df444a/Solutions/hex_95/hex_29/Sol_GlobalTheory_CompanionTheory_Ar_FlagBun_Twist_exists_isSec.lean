-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FlagBun.Twist.exists_isSec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:15:47.573034+00:00
-- url     : https://prove2.me/submissions/d4c5e3f9-4964-41c3-a84a-7416144b9a6a

import Mathlib
import Definitions.hex_4e.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordTieCompEquiv
import Definitions.hex_b2.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsTwistedGenerators
import Theorems.hex_59.hex_c7.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_Twist_isSec_one_apply
import Theorems.hex_19.hex_4c.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_Twist_IsSec_mul
import Theorems.hex_a0.hex_87.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_Twist_IsSec_add
import Theorems.hex_64.hex_25.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_Twist_isSec_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.FlagBun.Twist
open AlgebraicGeometry CategoryTheory
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X} {κ : Type} {x : κ → Ω}
variable {E : Type} [AddCommGroup E] [Module Ω E]
namespace GlobalTheory.CompanionTheory.Ar.FlagBun.Twist
theorem _root_.solution {c : κ} (hc : x c ≠ 0) {s : Ω} (hs : s ∈ chartR x c) :
    ∃ d, ∀ d', d ≤ d' → IsSec x d' (s * x c ^ d') := by
  have key : ∃ d, IsSec x d (s * x c ^ d) := by
    induction hs using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      refine ⟨1, ?_⟩
      have : x j / x c * x c ^ 1 = x j := by
        rw [pow_one]
        field_simp
      rw [this]
      exact isSec_one_apply j
    | algebraMap n =>
      refine ⟨0, fun c' _ => ?_⟩
      simpa using (chartR x c').algebraMap_mem n
    | add a b _ _ ha hb =>
      obtain ⟨d, hd⟩ := ha
      obtain ⟨e, he⟩ := hb
      refine ⟨d + e, ?_⟩
      have : (a + b) * x c ^ (d + e) = a * x c ^ d * x c ^ e + b * x c ^ e * x c ^ d := by ring
      rw [this]
      refine (hd.mul (isSec_pow c e)).add ?_
      rw [add_comm d e]
      exact he.mul (isSec_pow c d)
    | mul a b _ _ ha hb =>
      obtain ⟨d, hd⟩ := ha
      obtain ⟨e, he⟩ := hb
      refine ⟨d + e, ?_⟩
      have : a * b * x c ^ (d + e) = a * x c ^ d * (b * x c ^ e) := by ring
      rw [this]
      exact hd.mul he
  obtain ⟨d, hd⟩ := key
  refine ⟨d, fun d' hd' => ?_⟩
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hd'
  have : s * x c ^ (d + e) = s * x c ^ d * x c ^ e := by ring
  rw [this]
  exact hd.mul (isSec_pow c e)
end GlobalTheory.CompanionTheory.Ar.FlagBun.Twist
