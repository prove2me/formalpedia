-- Prove2me | solution 1 for Nikodym.Scaffold.prod_Ico_one_eq_prod_fin
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:43:05.251282+00:00
-- url     : https://prove2.me/submissions/acd0291d-d482-45fc-b83e-4103823a90ab

import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
import Definitions.hex_19.hex_35.Def_Nikodym_Construction_Tangent
import Definitions.hex_8a.hex_88.Def_Nikodym_Construction_Count

set_option autoImplicit true
open Finset Real
open Nikodym
open Nikodym.Scaffold
namespace Nikodym.Scaffold
theorem _root_.solution (f : ℕ → ℝ) (k : ℕ) :
    ∏ i ∈ Ico 1 (k + 1), f i = ∏ i : Fin k, f (i.val + 1) := by
  rw [prod_Ico_eq_prod_range, Nat.add_sub_cancel, ← Fin.prod_univ_eq_prod_range (fun i ↦ f (1 + i))]
  exact prod_congr rfl fun i _ ↦ by rw [add_comm]
end Nikodym.Scaffold
