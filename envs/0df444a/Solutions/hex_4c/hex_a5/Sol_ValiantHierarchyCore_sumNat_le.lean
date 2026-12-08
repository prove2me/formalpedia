-- Prove2me | solution 1 for ValiantHierarchyCore.sumNat_le
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T16:53:19.195046+00:00
-- url     : https://prove2.me/submissions/b150d62d-030e-444b-b75a-f29983c49679

import Definitions.hex_cd.hex_ec.Def_ValiantHierarchyCore_8VAS9J

open ValiantHierarchyCore

theorem solution {n : Nat} (f g : Fin n → Nat) (h : ∀ i, f i ≤ g i) :
    sumNat f ≤ sumNat g := by
  induction n with
  | zero => unfold sumNat; omega
  | succ n ih =>
    unfold sumNat
    have h1 := ih (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => h i.castSucc)
    have h2 := h (Fin.last n)
    omega
