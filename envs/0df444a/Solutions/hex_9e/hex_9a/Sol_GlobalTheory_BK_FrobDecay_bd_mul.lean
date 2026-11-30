-- Prove2me | solution 1 for GlobalTheory.BK.FrobDecay.bd_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:15:35.15323+00:00
-- url     : https://prove2.me/submissions/c20f8adc-a0fe-4257-93db-bc623f8dc351

import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_49.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusRecursionDifferencesDecayGaussNorm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK Filter Topology
open GlobalTheory GlobalTheory.BK GlobalTheory.BK.FrobDecay
variable {K : Type} [NormedField K] [IsUltrametricDist K]
namespace GlobalTheory.BK.FrobDecay
theorem _root_.solution {ρ a b : ℝ} {f g : K⟦X⟧} (hρ : 0 ≤ ρ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : CoeffBd ρ a f) (hg : CoeffBd ρ b g) : CoeffBd ρ (a * b) (f * g) := fun m =>
  norm_coeff_mul_le (w := fun m => ρ ^ m) (fun n => pow_nonneg hρ n)
    (fun i j => (pow_add ρ i j).le) ha hb hf hg m
end GlobalTheory.BK.FrobDecay
