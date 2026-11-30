-- Prove2me | solution 1 for GlobalTheory.BK.Cycle.exists_domTerm_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:07:31.374236+00:00
-- url     : https://prove2.me/submissions/3164da29-17d6-429a-bd78-e9f7cfe3e4d7

import Mathlib
import Definitions.hex_32.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NormPowLeNormFactorial
import Definitions.hex_6b.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormConstantCoeffEqOneOfEisensteinFrobeniusCycle
import Theorems.hex_05.hex_1c.Thm_GlobalTheory_BK_Cycle_exists_domTerm_of_max

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.BK GlobalTheory.BK.Cycle
open PowerSeries GlobalTheory.BK
variable {K : Type} [NormedField K] [IsUltrametricDist K]
omit [IsUltrametricDist K]
namespace GlobalTheory.BK.Cycle
theorem _root_.solution {f : K⟦X⟧} (h : ∀ n, ‖coeff n f‖ ≤ 1) (h' : ∃ n, ‖coeff n f‖ = 1) :
    ∃ i, DomTerm 1 f i 1 := by
  obtain ⟨n, hn⟩ := h'
  refine exists_domTerm_of_max one_pos (fun m => ?_) ⟨n, ?_⟩
  · rw [one_pow, mul_one]
    exact h m
  · rw [one_pow, mul_one, hn]
end GlobalTheory.BK.Cycle
