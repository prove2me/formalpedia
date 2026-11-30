-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.filtStep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T21:51:25.580458+00:00
-- url     : https://prove2.me/submissions/819c9071-6927-4f4e-8166-8f2c2cecb325

import Definitions.hex_a0.hex_15.Def_Formalism_WachLatticeTwists_HodgeTateChains_FrobeniusPowerCongruence
import Definitions.hex_ee.hex_ac.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_H2KilledByTateDuality
import Definitions.hex_c5.hex_42.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_FiltPow
import Definitions.hex_f4.hex_4e.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_FrobeniusPowerCongruenceHolds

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
theorem _root_.solution : StatFiltStep := by
  intro A _ I σ N _ _ γ hsl hσ hW3 a x hx
  refine Submodule.smul_induction_on hx ?_ ?_
  · intro r hr n _
    have e : γ (r • n) - r • n = (σ r - r) • γ n + r • (γ n - n) := by
      rw [hsl, sub_smul, smul_sub]; abel
    rw [e]
    apply Submodule.add_mem
    · exact Submodule.smul_mem_smul (hσ a r hr) trivial
    · have h := Submodule.smul_mem_smul hr (hW3 n)
      rw [← Submodule.smul_assoc, smul_eq_mul, ← pow_succ] at h
      exact h
  · intro x y hx hy
    have e : γ (x + y) - (x + y) = (γ x - x) + (γ y - y) := by rw [map_add]; abel
    rw [e]
    exact Submodule.add_mem _ hx hy
end Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
