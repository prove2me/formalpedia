-- Prove2me | solution 1 for GlobalTheory.T.eq_zero_of_eval_cube_levels
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T02:32:44.781529+00:00
-- url     : https://prove2.me/submissions/29acac48-3d22-4df5-bb8e-568826cd1b35

import Mathlib
import Definitions.hex_03.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfEvalCubeLevels
import Mathlib
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_5a.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfEvalCubeLevelsStatement
import Theorems.hex_ba.hex_5d.Thm_GlobalTheory_Katz_Chart_eq_zero_of_ev_cube
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
theorem _root_.solution : ∀ (p : ℕ) (k : Type) [CommRing k] (d : ℕ) (G : PDivGroup p k) (c : Chart G d), (∀ n i, IsNilpotent ((Sum.elim (fun i => c.x n i ⊗ₜ[k] (1 : G.A n ⊗[k] G.A n)) (fun j => (1 : G.A n) ⊗ₜ[k] c.x₂ n j)) i)) ∧ ∀ f : MvPowerSeries (Fin d ⊕ (Fin d ⊕ Fin d)) k, (∀ n (h : ∀ i, IsNilpotent ((Sum.elim (fun i => c.x n i ⊗ₜ[k] (1 : G.A n ⊗[k] G.A n)) (fun j => (1 : G.A n) ⊗ₜ[k] c.x₂ n j)) i)), evA k _ h f = 0) → f = 0 := by
  first | exact @GlobalTheory.Katz.Chart.eq_zero_of_ev_cube | exact GlobalTheory.Katz.Chart.eq_zero_of_ev_cube | (intros; apply GlobalTheory.Katz.Chart.eq_zero_of_ev_cube <;> assumption)
end _root_.GlobalTheory.T
