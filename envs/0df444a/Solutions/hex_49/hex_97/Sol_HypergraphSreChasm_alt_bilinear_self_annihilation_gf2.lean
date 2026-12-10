-- Prove2me | solution 1 for HypergraphSreChasm.alt_bilinear_self_annihilation_gf2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T17:48:00.815663+00:00
-- url     : https://prove2.me/submissions/8aadadfa-9108-43c3-8d27-83ba62570a84

import Definitions.hex_6b.hex_cd.Def_HypergraphSreChasm_8HBTXD
import Theorems.hex_18.hex_7f.Thm_HypergraphSreChasm_xorSum_xor

open HypergraphSreChasm

theorem solution
    {n : Nat} (M : Fin n → Fin n → Bool)
    (hdiag : ∀ v, M v v = false)
    (hsym : ∀ v w, M v w = M w v)
    (a : Fin n → Bool) :
    xorSum (fun v => xorSum (fun w => a v && a w && M v w)) = false := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [xorSum]
    have h00 : (a ⟨0, Nat.zero_lt_succ k⟩ && a ⟨0, Nat.zero_lt_succ k⟩ &&
        M ⟨0, Nat.zero_lt_succ k⟩ ⟨0, Nat.zero_lt_succ k⟩) = false := by
      rw [hdiag]; simp
    rw [h00, Bool.false_xor, xorSum_xor]
    have hcross :
        xorSum (fun w : Fin k => a ⟨0, Nat.zero_lt_succ k⟩ && a w.succ &&
          M ⟨0, Nat.zero_lt_succ k⟩ w.succ) =
        xorSum (fun v : Fin k => a v.succ && a ⟨0, Nat.zero_lt_succ k⟩ &&
          M v.succ ⟨0, Nat.zero_lt_succ k⟩) := by
      congr 1
      funext i
      rw [hsym ⟨0, Nat.zero_lt_succ k⟩ i.succ, Bool.and_comm (a ⟨0, Nat.zero_lt_succ k⟩) (a i.succ)]
    have hsub : xorSum (fun v : Fin k => xorSum (fun w : Fin k =>
        a v.succ && a w.succ && M v.succ w.succ)) = false :=
      ih (fun v w => M v.succ w.succ) (fun v => hdiag v.succ) (fun v w => hsym v.succ w.succ)
         (fun i => a i.succ)
    rw [hcross, hsub, Bool.xor_false, Bool.xor_self]
