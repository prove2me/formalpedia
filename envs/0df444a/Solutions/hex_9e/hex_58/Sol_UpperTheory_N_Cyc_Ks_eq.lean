-- Prove2me | solution 1 for UpperTheory.N.Cyc.Ks_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T04:01:33.401166+00:00
-- url     : https://prove2.me/submissions/78747573-4b33-401d-90d3-201528d4da5a

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_5f.hex_4e.Def_Development_AutomorphicArithmetic_ResidueCharacters_FiniteRoots

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Polynomial
open UpperTheory UpperTheory.N UpperTheory.N.Cyc
variable {l : ℕ} [Fact l.Prime]
namespace UpperTheory.N.Cyc
theorem _root_.solution {M M' s : ℕ} (hM : 0 < M) (hM' : M = l ^ s * M') (hl : ¬ l ∣ M') :
    Ks (Kc l M hM) s = (Kc l M hM).1 := by
  have hM'0 : 0 < M' := Nat.pos_of_ne_zero (by rintro rfl; simp at hl)
  apply le_antisymm
  · refine sup_le inf_le_left (IntermediateField.adjoin.mono _ _ _ fun x hx => ?_)
    have hx' : x ^ (l ^ s) = 1 := hx
    show x ^ M = 1
    rw [hM', pow_mul, hx', one_pow]
  · refine IntermediateField.adjoin_le_iff.2 fun x hx => ?_
    have hx' : x ^ M = 1 := hx
    have hcop : Nat.Coprime (l ^ s) M' := Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 hl)
    have h0 : x ≠ 0 := by
      rintro rfl
      rw [zero_pow hM.ne'] at hx'
      exact zero_ne_one hx'
    have hb : ((1 : ℕ) : ℤ) = (l ^ s : ℕ) * Nat.gcdA (l ^ s) M' + M' * Nat.gcdB (l ^ s) M' := by
      rw [← Nat.gcd_eq_gcd_ab, hcop]
    have e : x = (x ^ (l ^ s)) ^ Nat.gcdA (l ^ s) M' * (x ^ M') ^ Nat.gcdB (l ^ s) M' := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add₀ h0, ← hb]; simp
    have hxK : x ∈ (Kc l M hM).1 := IntermediateField.subset_adjoin _ _ hx
    have h1 : x ^ (l ^ s) ∈ Ks (Kc l M hM) s := by
      refine (le_sup_left : K0 _ ≤ _) ⟨pow_mem hxK _, IntermediateField.subset_adjoin _ _ ⟨M', hM'0, hl, ?_⟩⟩
      rw [← pow_mul, ← hM', hx']
    have h2 : x ^ M' ∈ Ks (Kc l M hM) s := by
      refine (le_sup_right : _ ≤ Ks _ s) (IntermediateField.subset_adjoin _ _ ?_)
      show (x ^ M') ^ (l ^ s) = 1
      rw [← pow_mul, mul_comm, ← hM', hx']
    show x ∈ Ks (Kc l M hM) s
    rw [e]
    exact mul_mem (zpow_mem h1 _) (zpow_mem h2 _)
end UpperTheory.N.Cyc
