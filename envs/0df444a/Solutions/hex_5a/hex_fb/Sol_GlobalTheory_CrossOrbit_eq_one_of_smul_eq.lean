-- Prove2me | solution 1 for GlobalTheory.CrossOrbit.eq_one_of_smul_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:13:11.541198+00:00
-- url     : https://prove2.me/submissions/81a0c291-13d4-400e-9418-19891a5075d5

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_fb.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_VirtualCharactersMulComapConjIndLinear
import Definitions.hex_4b.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsVirtualCharacterSemidirectOrbitCrossTerms

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical Pointwise
noncomputable section
open GlobalTheory GlobalTheory.CrossOrbit
variable {G Γ : Type} [Group G] [Group Γ] [Fintype Γ]
namespace GlobalTheory.CrossOrbit
theorem _root_.solution (hp : (Nat.card Γ).Prime) {S : Finset Γ} {w : Γ} (hw : w • S = S)
    (h0 : S ≠ ∅) (h1 : S ≠ Finset.univ) : w = 1 := by
  by_contra hne
  haveI : Fact (Nat.card Γ).Prime := ⟨hp⟩
  have htop : Subgroup.zpowers w = ⊤ := zpowers_eq_top_of_prime_card rfl hne
  have hst : MulAction.stabilizer Γ S = ⊤ := by
    rw [eq_top_iff, ← htop, Subgroup.zpowers_le]; exact hw
  obtain ⟨t, ht⟩ := Finset.nonempty_iff_ne_empty.2 h0
  apply h1
  ext v
  simp only [Finset.mem_univ, iff_true]
  have hv : (v * t⁻¹) • S = S := by
    have : v * t⁻¹ ∈ MulAction.stabilizer Γ S := by rw [hst]; trivial
    exact this
  rw [← hv]
  have := Finset.smul_mem_smul_finset (a := v * t⁻¹) ht
  rwa [smul_eq_mul, inv_mul_cancel_right] at this
end GlobalTheory.CrossOrbit
