-- Prove2me | solution 1 for JwsEmsaPss.mgf1_length
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-17T21:35:45.899398+00:00
-- url     : https://prove2.me/submissions/c2543bac-3d61-4259-919c-e659791ecc31

import Mathlib
import Definitions.hex_aa.hex_68.Def_JwsEmsaPss

namespace JwsEmsaPss


/-! ## MGF1 has the output length the abstract hypothesis requires -/

/-- RFC 8017 §B.2.1: MGF1 over a hash with `hLen > 0` octet outputs returns exactly `maskLen` octets
for every `maskLen ≤ 2^32 * hLen` (it is the "mask too long" error beyond that). -/
theorem mgf1_length (Hash : Octets → Octets) (hLen : ℕ)
    (hHash : ∀ x, (Hash x).length = hLen) (hpos : 0 < hLen)
    (seed : Octets) (maskLen : ℕ) (hbound : maskLen ≤ 2 ^ 32 * hLen) :
    ∃ mask, mgf1 Hash hLen seed maskLen = some mask ∧ mask.length = maskLen := by
  have hnot : ¬ 2 ^ 32 * hLen < maskLen := by omega
  have hdef : mgf1 Hash hLen seed maskLen = some (((List.range ((maskLen + hLen - 1) / hLen)).flatMap
      (fun counter => Hash (seed ++ i2osp counter 4))).take maskLen) := by
    simp only [mgf1, hnot, if_false]
  refine ⟨_, hdef, ?_⟩
  set c := (maskLen + hLen - 1) / hLen with hc
  have hdm := Nat.div_add_mod (maskLen + hLen - 1) hLen
  have hlt := Nat.mod_lt (maskLen + hLen - 1) hpos
  have hge : maskLen ≤ hLen * c := by
    generalize hLen * c = P at hdm
    omega
  have hflat : ((List.range c).flatMap
      (fun counter => Hash (seed ++ i2osp counter 4))).length = hLen * c := by
    rw [List.length_flatMap]
    simp [hHash]
    ring
  rw [List.length_take, hflat]
  exact Nat.min_eq_left hge

end JwsEmsaPss

open JwsEmsaPss

/-- RFC 8017 §B.2.1: MGF1 over a hash with `hLen > 0` octet outputs returns exactly `maskLen` octets
for every `maskLen ≤ 2^32 * hLen` (it is the "mask too long" error beyond that). -/
theorem solution (Hash : Octets → Octets) (hLen : ℕ)
    (hHash : ∀ x, (Hash x).length = hLen) (hpos : 0 < hLen)
    (seed : Octets) (maskLen : ℕ) (hbound : maskLen ≤ 2 ^ 32 * hLen) :
    ∃ mask, mgf1 Hash hLen seed maskLen = some mask ∧ mask.length = maskLen := by
  apply JwsEmsaPss.mgf1_length <;> assumption
