-- Prove2me | solution 1 for GlobalTheory.T.coboundaryOne_teichmullerLift_isCocycle_mod_p
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:31:25.541453+00:00
-- url     : https://prove2.me/submissions/c902f419-5843-470e-ac6c-e851860ae52a

import Mathlib
import Definitions.hex_63.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoboundaryOneTeichmullerLiftIsCocycleModP
import Mathlib
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_5e.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoboundaryOneTeichmullerLiftIsCocycleModPStatement
import Theorems.hex_9d.hex_ca.Thm_GlobalTheory_Katz_cob2_cob1_lift_mem_intBy_and_swap_sub_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Katz
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectRing k p] (d : ℕ) (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) k), IsLaw μ → ∀ f ∈ quasiInt p k (Fin d), cob2 (fun i => Katz.lift p (μ i)) (cob1 (fun i => Katz.lift p (μ i)) f) ∈ intBy p k _ p ∧ swap (cob1 (fun i => Katz.lift p (μ i)) f) - cob1 (fun i => Katz.lift p (μ i)) f ∈ intBy p k _ p := by
  first | exact @GlobalTheory.Katz.cob2_cob1_lift_mem_intBy_and_swap_sub_mem | exact GlobalTheory.Katz.cob2_cob1_lift_mem_intBy_and_swap_sub_mem | (intros; apply GlobalTheory.Katz.cob2_cob1_lift_mem_intBy_and_swap_sub_mem <;> assumption)
end _root_.GlobalTheory.T
