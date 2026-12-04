-- Prove2me | solution 1 for GlobalTheory.T.katz_quasi_integral_criterion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T13:45:32.578548+00:00
-- url     : https://prove2.me/submissions/d69aac0d-ebfd-4660-bad4-3b3d6d638eeb

import Mathlib
import Definitions.hex_13.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KatzQuasiIntegralCriterion
import Mathlib
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_28.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KatzQuasiIntegralCriterionStatement
import Theorems.hex_18.hex_b0.Thm_GlobalTheory_Katz_quasiInt_of_cob1_int_of_lin_int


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
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectRing k p] (d : ℕ) (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) k), IsLaw μ → ∀ f : MvPowerSeries (Fin d) (Fr p k), (∀ i, ∃ w : WittVector p k, lin f i = algebraMap (WittVector p k) (Fr p k) w) → cob1 (fun i => Katz.lift p (μ i)) f ∈ intBy p k _ 1 → f ∈ quasiInt p k (Fin d) := by
  first | exact @GlobalTheory.Katz.quasiInt_of_cob1_int_of_lin_int | exact GlobalTheory.Katz.quasiInt_of_cob1_int_of_lin_int | (intros; apply GlobalTheory.Katz.quasiInt_of_cob1_int_of_lin_int <;> assumption)
end _root_.GlobalTheory.T
