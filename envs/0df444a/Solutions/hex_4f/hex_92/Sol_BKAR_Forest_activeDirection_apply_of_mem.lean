-- Prove2me | solution 1 for BKAR.Forest.activeDirection_apply_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T08:21:09.638802+00:00
-- url     : https://prove2.me/submissions/a559e7ca-66b3-457c-8c31-5603ce61e580

import Mathlib.Analysis.Calculus.Deriv.Prod
import Definitions.hex_e1.hex_e9.Def_BKAR_PartialDeriv
import Definitions.hex_c5.hex_4e.Def_BKAR_Differential
import Theorems.hex_64.hex_61.Thm_BKAR_edgeBasis_of_ne
import Theorems.hex_2e.hex_ca.Thm_BKAR_edgeBasis_self
attribute [local simp] BKAR.edgeBasis_self



set_option autoImplicit false
open BKAR
open BKAR.Forest
variable {V : Type*} [Fintype V] [DecidableEq V]
namespace BKAR.Forest
theorem _root_.solution (F : Forest V) {e : Edge V}
    (he : e ∈ F.activeEdges) :
    F.activeDirection e = 1 := by
  rw [activeDirection]
  rw [Finset.sum_apply]
  classical
  calc
    (Finset.sum F.activeEdges fun e' => edgeBasis e' e) =
        edgeBasis e e := by
          exact Finset.sum_eq_single_of_mem e he (fun e' _ hne => by
            exact edgeBasis_of_ne hne.symm)
    _ = 1 := edgeBasis_self e
end BKAR.Forest
