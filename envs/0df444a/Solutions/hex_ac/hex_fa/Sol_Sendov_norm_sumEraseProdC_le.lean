-- Prove2me | solution 1 for Sendov.norm_sumEraseProdC_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T19:03:53.168834+00:00
-- url     : https://prove2.me/submissions/e7fe73e9-da6f-4a8f-acba-cc67b57e4ca4

import Definitions.hex_8a.hex_68.Def_Sendov_Counterexample_Identities
import Definitions.hex_91.hex_96.Def_Sendov_Analytic_Maclaurin
import Definitions.hex_e6.hex_02.Def_Sendov_Analytic_Defect
import Definitions.hex_58.hex_af.Def_Sendov_Common_Quadratic
import Definitions.hex_33.hex_80.Def_Sendov_Analytic_Polar
import Definitions.hex_de.hex_6d.Def_Sendov_Analytic_Origin
import Theorems.hex_3e.hex_04.Thm_Sendov_sumEraseProdMap_cons
import Theorems.hex_7e.hex_5c.Thm_Sendov_sumEraseProdC_zero
import Theorems.hex_a0.hex_68.Thm_Sendov_sumEraseProdC_cons
import Theorems.hex_a5.hex_a8.Thm_Sendov_norm_prod_map
import Theorems.hex_ee.hex_98.Thm_Sendov_prod_map_norm_nonneg
import Theorems.hex_0d.hex_b3.Thm_Sendov_sumEraseProd_zero
attribute [local simp] Sendov.sumEraseProd_zero


attribute [local simp] Sendov.sumEraseProdC_zero

set_option autoImplicit false
open Sendov
namespace Sendov
theorem _root_.solution (g f : ℂ → ℂ) : ∀ (s : Multiset ℂ), (∀ v ∈ s, ‖g v‖ ≤ 1) →
    ‖sumEraseProdC s g f‖ ≤ sumEraseProdMap s (fun v => ‖f v‖) := by
  intro s
  induction s using Multiset.induction_on with
  | empty => intro _; simp [sumEraseProdMap]
  | cons v t ih =>
    intro hg
    have hv := hg v (Multiset.mem_cons_self v t)
    have ht : ∀ u ∈ t, ‖g u‖ ≤ 1 := fun u hu => hg u (Multiset.mem_cons_of_mem hu)
    rw [sumEraseProdC_cons, sumEraseProdMap_cons]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_prod_map]
    have h2 : (0 : ℝ) ≤ (t.map (fun v => ‖f v‖)).prod := prod_map_norm_nonneg t f
    nlinarith [ih ht, norm_nonneg (f v), norm_nonneg (sumEraseProdC t g f), h2, hv]
end Sendov
