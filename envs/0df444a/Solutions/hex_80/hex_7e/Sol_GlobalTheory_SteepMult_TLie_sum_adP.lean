-- Prove2me | solution 1 for GlobalTheory.SteepMult.TLie.sum_adP
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:05:48.257312+00:00
-- url     : https://prove2.me/submissions/3714403d-cd0e-45e3-b481-b6a92e9cdd06

import Mathlib
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_6c.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorActionIsLieAction
import Theorems.hex_ca.hex_24.Thm_GlobalTheory_SteepMult_TLie_same_trans
import Theorems.hex_86.hex_02.Thm_GlobalTheory_SteepMult_TLie_sum_NC
import Theorems.hex_40.hex_33.Thm_GlobalTheory_SteepMult_TLie_sum_all
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
open GlobalTheory GlobalTheory.SteepMult GlobalTheory.SteepMult.TLie
variable {R S : ℕ}
theorem solution {Y : Mat R S} (hY : IsKC Y) (M : Mat R S) (y : NC R S) :
    ∑ x : NC R S, adP Y y x * M x.1.1 x.1.2 = (Y * M - M * Y) y.1.1 y.1.2 := by
  obtain ⟨⟨a, b⟩, h⟩ := y
  refine Eq.trans ?_ (sum_all Y M a b)
  refine sum_NC (fun p =>
    (Y a p.1 * (if b = p.2 then 1 else 0) - (if a = p.1 then 1 else 0) * Y p.2 b) * M p.1 p.2) ?_
  rintro ⟨c, d⟩ hs
  have e1 : Y a c * (if b = d then 1 else 0) = 0 := by
    split_ifs with hbd
    · subst hbd
      rw [hY a c (fun hac => h (same_trans hac hs)), zero_mul]
    · exact mul_zero _
  have e2 : (if a = c then 1 else 0) * Y d b = 0 := by
    split_ifs with hac
    · subst hac
      rw [hY d b (fun hdb => h (same_trans hs hdb)), mul_zero]
    · exact zero_mul _
  simp only [e1, e2, sub_zero, zero_mul]
