-- Prove2me | solution 1 for GlobalTheory.AddExt.ker_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:07:35.143801+00:00
-- url     : https://prove2.me/submissions/6ac07b0f-8a14-4420-ba9c-30927920847a

import Mathlib
import Definitions.hex_6d.hex_8c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDetEltOne
import Definitions.hex_ff.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveFunctionOnMonoidLinear
import Theorems.hex_5a.hex_da.Thm_GlobalTheory_AddExt_nat_comb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.AddExt
namespace GlobalTheory.AddExt
theorem _root_.solution {ι : Type} (S : Set (ι → ℕ)) (c : (ι → ℕ) → ℝ)
    (hS : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S ∧ c (x + y) = c x + c y) {x0 : ι → ℕ} (hx0 : x0 ∈ S)
    (l : S →₀ ℤ)
    (hl : Finsupp.linearCombination ℤ (fun s : S => fun i => ((s : ι → ℕ) i : ℤ)) l = 0) :
    Finsupp.linearCombination ℤ (fun s : S => c s) l = 0 := by
  classical
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at hl ⊢
  obtain ⟨p, hp⟩ : ∃ p : S → ℕ, ∀ s, p s = (l s).toNat := ⟨_, fun _ => rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : S → ℕ, ∀ s, q s = (-l s).toNat := ⟨_, fun _ => rfl⟩
  have hpq : ∀ s, l s = (p s : ℤ) - q s := fun s => by
    rw [hp, hq]; omega
  have heq : ∑ s ∈ l.support, p s • (s : ι → ℕ) = ∑ s ∈ l.support, q s • (s : ι → ℕ) := by
    funext i
    have := congrFun hl i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hpq, sub_mul] at this
    rw [Finset.sum_sub_distrib, sub_eq_zero] at this
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact_mod_cast this
  have h1 := (nat_comb S c hS hx0 l.support p).2
  have h2 := (nat_comb S c hS hx0 l.support q).2
  rw [heq, h2] at h1
  have h3 : ∑ s ∈ l.support, (p s : ℝ) * c s = ∑ s ∈ l.support, (q s : ℝ) * c s := by linarith
  simp only [hpq, zsmul_eq_mul, Int.cast_sub, Int.cast_natCast, sub_mul, Finset.sum_sub_distrib, h3, sub_self]
end GlobalTheory.AddExt
