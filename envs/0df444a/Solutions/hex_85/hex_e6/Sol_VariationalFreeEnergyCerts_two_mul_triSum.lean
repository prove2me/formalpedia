-- Prove2me | solution 1 for VariationalFreeEnergyCerts.two_mul_triSum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:37:35.030137+00:00
-- url     : https://prove2.me/submissions/783d8391-d21a-4c73-b109-853f12c212fb

import Definitions.hex_1d.hex_4b.Def_VariationalFreeEnergyCerts_9EQ96Z
import Theorems.hex_8d.hex_35.Thm_VariationalFreeEnergyCerts_add_assoc_pure
import Theorems.hex_f9.hex_16.Thm_VariationalFreeEnergyCerts_add_comm_pure
import Theorems.hex_97.hex_ed.Thm_VariationalFreeEnergyCerts_add_mul_pure
import Theorems.hex_0d.hex_99.Thm_VariationalFreeEnergyCerts_mul_two_comm_pure
import Theorems.hex_ce.hex_8f.Thm_VariationalFreeEnergyCerts_one_mul_pure

open VariationalFreeEnergyCerts

theorem solution (n : Nat) : triSum n * 2 = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have h1 : (triSum k + (k + 1)) * 2 = triSum k * 2 + (k + 1) * 2 := add_mul_pure (triSum k) (k + 1) 2
    have h2 : triSum k * 2 + (k + 1) * 2 = k * (k + 1) + (k + 1) * 2 :=
      congrArg (fun x => x + (k + 1) * 2) ih
    have h3 : k * (k + 1) + (k + 1) * 2 = k * (k + 1) + 2 * (k + 1) :=
      congrArg (fun x => k * (k + 1) + x) (mul_two_comm_pure (k + 1))
    have h4 : k * (k + 1) + 2 * (k + 1) = (k + 2) * (k + 1) := (add_mul_pure k 2 (k + 1)).symm
    have h5 : (k + 2) * (k + 1) = (k + 1) * (k + 2) := by
      have p1 : (k + 2) * (k + 1) = (k + 2) * k + (k + 2) := rfl
      have p2 : (k + 1) * (k + 2) = (k + 1) * k + (k + 1) + (k + 1) := rfl
      have p3 : (k + 2) * k = (k + 1) * k + k :=
        (add_mul_pure (k + 1) 1 k).trans (congrArg (fun x => (k + 1) * k + x) (one_mul_pure k))
      have p4 : ((k + 1) * k + k) + (k + 2) = (k + 1) * k + (k + (k + 2)) := add_assoc_pure _ _ _
      have p5 : k + (k + 2) = (k + 1) + (k + 1) :=
        (add_assoc_pure k k 2).symm.trans
          ((congrArg (fun x => x + 1) (add_comm_pure k (k + 1))).trans
            (add_assoc_pure (k + 1) k 1))
      have p6 : (k + 1) * k + ((k + 1) + (k + 1)) = ((k + 1) * k + (k + 1)) + (k + 1) :=
        (add_assoc_pure _ _ _).symm
      exact p1.trans ((congrArg (fun x => x + (k + 2)) p3).trans (p4.trans ((congrArg (fun x => (k + 1) * k + x) p5).trans (p6.trans p2.symm))))
    exact h1.trans (h2.trans (h3.trans (h4.trans h5)))
