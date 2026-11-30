-- Prove2me | solution 1 for Formalism.ExponentWindows.G.xi_module_structure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T22:37:11.825812+00:00
-- url     : https://prove2.me/submissions/a2ce3422-7fdd-484c-9bfb-239438800488

import Mathlib
import Definitions.hex_13.hex_82.Def_Formalism_DistinguishedUnitIdeals_ExistsConstOfInvariantMod
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.G
open TensorProduct SlopeTestRemainingChoices
namespace Formalism.ExponentWindows.G
theorem _root_.solution : XiModule := by
  intro LL Ks D _ _ _ _ _ X hX a f hf i
  unfold cf
  rw [HahnModule.coeff_smul]
  refine Submodule.sum_mem _ fun ij hij => ?_
  rw [Finset.mem_vaddAntidiagonal] at hij
  obtain ⟨h1, -, h3⟩ := hij
  have h0 : 0 ≤ ij.1 := by
    by_contra hneg
    rw [not_le] at hneg
    apply h1
    have := PowerSeries.coeff_coe (R := Ks) (f := a) ij.1
    rw [if_pos hneg] at this
    exact this
  have h4 : ij.2 ≤ i := by
    have : ij.1 + ij.2 = i := h3
    omega
  exact Submodule.smul_mem _ _ (Submodule.baseChange_mono Ks (hX h4) (hf ij.2))
end Formalism.ExponentWindows.G
