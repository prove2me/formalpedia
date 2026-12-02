-- Prove2me | solution 1 for LownerHeinzCore.nonneg_of_spectrum_subset_Ici
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:39:31.837489+00:00
-- url     : https://prove2.me/submissions/d8173caf-9381-4007-82fa-e16b4a9c9ff6

import Definitions.hex_19.hex_0e.Def_Quantum_TraceInequality_LownerHeinz_Defs
import Definitions.hex_a4.hex_84.Def_Quantum_TraceInequality_LownerHeinz_Reciprocal

set_option autoImplicit true
open LownerHeinzCore
universe u
open CFC
variable {𝓐 : Type u}
variable [CStarAlgebra 𝓐] [PartialOrder 𝓐] [StarOrderedRing 𝓐]
variable [Nontrivial 𝓐]
variable [NonnegSpectrumClass ℝ 𝓐]
omit [Nontrivial (𝓐)] [NonnegSpectrumClass ℝ 𝓐]
namespace LownerHeinzCore
theorem _root_.solution {X : 𝓐} (hX : IsSelfAdjoint X)
    (Xs : spectrum ℝ X ⊆ Set.Ici (0 : ℝ)) : 0 ≤ X := by
  have h0 : 0 ≤ cfcR (fun x : ℝ ↦ x) X := by
    dsimp [cfcR]
    exact cfc_nonneg fun x hx ↦ Set.mem_Ici.mp (Xs hx)
  simpa [cfcR, cfc_id' (R := ℝ) (a := X) (ha := hX)] using h0
end LownerHeinzCore
