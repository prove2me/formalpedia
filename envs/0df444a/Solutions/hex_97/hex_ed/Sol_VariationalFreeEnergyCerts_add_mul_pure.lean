-- Prove2me | solution 1 for VariationalFreeEnergyCerts.add_mul_pure
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:36:50.68088+00:00
-- url     : https://prove2.me/submissions/b2f5e61d-cdb5-4d8a-a02d-90437c3fc244

import Definitions.hex_1d.hex_4b.Def_VariationalFreeEnergyCerts_9EQ96Z
import Theorems.hex_8d.hex_35.Thm_VariationalFreeEnergyCerts_add_assoc_pure
import Theorems.hex_f9.hex_16.Thm_VariationalFreeEnergyCerts_add_comm_pure

open VariationalFreeEnergyCerts

theorem solution (a b c : Nat) : (a + b) * c = a * c + b * c := by
  induction c with
  | zero => rfl
  | succ k ih =>
    -- (a+b)*(k+1) = (a+b)*k + (a+b) = (a*k + b*k) + (a+b) = (a*k + a) + (b*k + b)
    have h1 : (a + b) * k + (a + b) = (a * k + b * k) + (a + b) :=
      congrArg (fun x => x + (a + b)) ih
    have h2 : (a * k + b * k) + (a + b) = a * k + (b * k + (a + b)) := add_assoc_pure _ _ _
    have h3 : b * k + (a + b) = (b * k + a) + b := (add_assoc_pure _ _ _).symm
    have h4 : (b * k + a) + b = (a + b * k) + b := congrArg (fun x => x + b) (add_comm_pure _ _)
    have h5 : (a + b * k) + b = a + (b * k + b) := add_assoc_pure _ _ _
    have h6 : a * k + (a + (b * k + b)) = (a * k + a) + (b * k + b) := (add_assoc_pure _ _ _).symm
    exact h1.trans (h2.trans ((congrArg (fun x => a * k + x) (h3.trans (h4.trans h5))).trans h6))
