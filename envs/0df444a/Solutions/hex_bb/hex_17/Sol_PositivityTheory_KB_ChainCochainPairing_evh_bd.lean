-- Prove2me | solution 1 for PositivityTheory.KB.ChainCochainPairing.evh_bd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:46:24.700356+00:00
-- url     : https://prove2.me/submissions/c94861de-73f2-435d-8257-af689d27120f

import Definitions.hex_85.hex_6e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ActLPos
import Definitions.hex_45.hex_01.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_EvaluationSums_SuccAboveSuccEqCons
import Definitions.hex_27.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_EvaluationSums_EvhEqSum
import Theorems.hex_59.hex_ea.Thm_PositivityTheory_KB_ChainCochainPairing_evh_single

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.ChainCochainPairing
variable {G : Type} [Group G]
namespace PositivityTheory.KB.ChainCochainPairing
theorem _root_.solution {m : ℕ} (Φ : (Fin (m + 1) → G) → ℝ) (hΦ : ∀ (a : G) p, Φ (fun j => a * p j) = Φ p)
    (w : Chn G (m + 1)) : evh Φ (bd G m w) = evh (dC Φ) w := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single g r =>
    have h0 : (fun j => Fin.partialProd g ((0 : Fin (m + 2)).succAbove j)) =
        fun j => g 0 * Fin.partialProd (Fin.tail g) j := by
      funext j
      simp [Fin.partialProd_succ']
    have h1 : ∀ j : Fin (m + 1), (fun k => Fin.partialProd g ((Fin.succ j).succAbove k)) =
        Fin.partialProd (Fin.contractNth j (· * ·) g) := fun j => by
      rw [Fin.partialProd_contractNth]; rfl
    rw [evh_single, dC, Fin.sum_univ_succ, h0, hΦ]
    simp only [h1, bd, Finsupp.linearCombination_single, map_smul, map_add, map_sum, evh_single,
      smul_eq_mul, one_mul, Fin.val_zero, pow_zero, Fin.val_succ]
    rfl
end PositivityTheory.KB.ChainCochainPairing
