-- Prove2me | solution 1 for GlobalTheory.GLm.mackey_cell_term
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:09:59.734558+00:00
-- url     : https://prove2.me/submissions/471237f2-9fde-4c43-b979-912ab6998c75

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_60.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockParabolicUnitriangularSubgroupsGLnPrimeFiel
import Definitions.hex_2f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MackeyCellTermOfBlockSizes
import Theorems.hex_07.hex_39.Thm_GlobalTheory_GLm_Cell_mackey_cell_term_of_block_sizes

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLm
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
namespace GlobalTheory.GLm
theorem _root_.solution : ∀ (g : ℕ) [Fact g.Prime] (a b c d n i : ℕ), n = a + b → n = c + d → i ≤ a → i ≤ c → c - i ≤ b → ∀ (Λ : Gn g c → Gn g d → ℂ) (Φ : Gn g a → Gn g b → ℂ), ((Finset.univ.filter fun x : Gn g n => InPar c (x : Mt g n) ∧ InPar a (((wI g a c i n)⁻¹ * x * wI g a c i n : Gn g n) : Mt g n)).card : ℂ)⁻¹ * (∑ x : Gn g n, if InPar c (x : Mt g n) ∧ InPar a (((wI g a c i n)⁻¹ * x * wI g a c i n : Gn g n) : Mt g n) then Λ (toG (tl c (x : Mt g n))) (toG (br c d (x : Mt g n))) * Φ (toG (tl a (((wI g a c i n)⁻¹ * x * wI g a c i n : Gn g n) : Mt g n))) (toG (br a b (((wI g a c i n)⁻¹ * x * wI g a c i n : Gn g n) : Mt g n))) else 0) = mean (fun y : (Gn g i × Gn g (a - i)) × (Gn g (c - i) × Gn g (b - (c - i))) => res i (c - i) (fun z => res (a - i) (b - (c - i)) (Λ z) y.1.2 y.2.2) y.1.1 y.2.1 * res i (a - i) (fun x => res (c - i) (b - (c - i)) (Φ x) y.2.1 y.2.2) y.1.1 y.1.2) := by
  intro g _ a b c d n i h₁ h₂ h₃ h₄ h₅ Λ Φ
  exact Cell.mackey_cell_term_of_block_sizes a b c d n i (c - i) (a - i) (b - (c - i)) (by omega) (by omega) (by omega) (by omega) h₂ Λ Φ
end GlobalTheory.GLm
