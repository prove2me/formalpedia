-- Prove2me | solution 1 for GlobalTheory.T.nsq_act_le_of_isSiegel_of_entries_zero_or_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:24:16.814987+00:00
-- url     : https://prove2.me/submissions/bf072373-a74f-4996-aaf5-a2142c7479df

import Mathlib
import Definitions.hex_f8.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_BorelHarishChandra
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_43.hex_04.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_BorelHarishChandraStatement
import Theorems.hex_1f.hex_6c.Thm_GlobalTheory_ClassFin_SiegelBound_borel_harishChandra


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] [LinearOrder ι] (m : ℕ) (d : Fin m → ℕ) (v : TIdx ι d → ℂ), (∀ C : ℝ, ∃ C' : ℝ, ∀ y : Matrix ι ι ℂ, y.det = 1 → nsq (act d v y) ≤ C → ∃ h : Matrix ι ι ℂ, h.det = 1 ∧ act d v h = v ∧ ∀ i j, ‖(h * y) i j‖ ≤ C') → (∀ g : Matrix ι ι ℂ, g.det = 1 → act d v g = v → act d v gᴴ = v) → ∀ C c : ℝ, 0 < c → ∃ C' : ℝ, ∀ (k : Matrix ι ι ℝ) (a : ι → ℝ) (n : Matrix ι ι ℝ), IsSiegel C k a n → (∀ j, act d v ((k * diagonal a * n).map (fun r : ℝ => (r : ℂ))) j = 0 ∨ c ≤ ‖act d v ((k * diagonal a * n).map (fun r : ℝ => (r : ℂ))) j‖) → nsq (act d v ((k * diagonal a * n).map (fun r : ℝ => (r : ℂ)))) ≤ C' := by
  first | exact @GlobalTheory.ClassFin.SiegelBound.borel_harishChandra | exact GlobalTheory.ClassFin.SiegelBound.borel_harishChandra | (intros; apply GlobalTheory.ClassFin.SiegelBound.borel_harishChandra <;> assumption)
end _root_.GlobalTheory.T
