-- Prove2me | solution 1 for MMSAuditStability.evalColsSum_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T20:34:29.94823+00:00
-- url     : https://prove2.me/submissions/c686d9ab-7ab9-4338-a9f0-a0c0e6b4a57b

import Definitions.hex_f2.hex_81.Def_MMSAuditStabilitySharp_99VAFE

open MMSAuditStability

theorem solution (x y aw bw : Int) (r : List Int) (rs : BPoly)
    (k m : Nat) (hlen : r.length = k + m) :
    evalColsSum x y aw bw 0 (r :: rs) k m = evalHom x y (r.drop k) := by
  induction m generalizing k with
  | zero =>
    have hd : r.drop k = [] := List.drop_eq_nil_of_le (by omega)
    rw [hd]; rfl
  | succ s ih =>
    unfold evalColsSum
    have hlt : k < r.length := by omega
    have hcons : r.drop k = r.getD k 0 :: r.drop (k + 1) := by
      have h1 : r.drop k = r[k] :: r.drop (k + 1) := List.drop_eq_getElem_cons hlt
      have h2 : r.getD k 0 = r[k] := by simp [List.getD, List.getElem?_eq_getElem hlt]
      rw [h1, h2]
    have hdlen : (r.drop (k + 1)).length = s := by rw [List.length_drop]; omega
    rw [ih (k + 1) (by omega), hcons]
    change r.getD k 0 * (y ^ s) + x * evalHom x y (r.drop (k + 1))
           = r.getD k 0 * (y ^ (r.drop (k + 1)).length) + x * evalHom x y (r.drop (k + 1))
    rw [hdlen]
