-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.idealStep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T07:31:49.037179+00:00
-- url     : https://prove2.me/submissions/dfbfcea3-8373-45f8-b599-f664539ed9f6

import Definitions.hex_a0.hex_15.Def_Formalism_WachLatticeTwists_HodgeTateChains_FrobeniusPowerCongruence
import Definitions.hex_ee.hex_ac.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_H2KilledByTateDuality
import Definitions.hex_c5.hex_42.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_FiltPow
import Definitions.hex_f4.hex_4e.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_FrobeniusPowerCongruenceHolds
import Theorems.hex_f2.hex_bd.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_h0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
namespace Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
theorem _root_.solution : StatIdealStep := by
  intro A _ I σ h0 h1 a
  induction a with
  | zero => intro r _; rw [zero_add, pow_one]; exact h0 r
  | succ a ih =>
    intro r hr
    rw [pow_succ] at hr
    refine Submodule.mul_induction_on hr ?_ ?_
    · intro x hx y hy
      have e : σ (x * y) - x * y = (σ x - x) * σ y + x * (σ y - y) := by rw [map_mul]; ring
      rw [e]
      apply Ideal.add_mem
      · rw [pow_succ I (a + 1)]
        refine Ideal.mul_mem_mul (ih x hx) ?_
        have : σ y = y + (σ y - y) := by ring
        rw [this]
        exact I.add_mem hy (Ideal.pow_le_self (by norm_num) (h1 y hy))
      · have e2 : a + 1 + 1 = a + 2 := rfl
        rw [e2, pow_add]
        exact Ideal.mul_mem_mul hx (h1 y hy)
    · intro x y hx hy
      have e : σ (x + y) - (x + y) = (σ x - x) + (σ y - y) := by rw [map_add]; ring
      rw [e]
      exact Ideal.add_mem _ hx hy
end Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
