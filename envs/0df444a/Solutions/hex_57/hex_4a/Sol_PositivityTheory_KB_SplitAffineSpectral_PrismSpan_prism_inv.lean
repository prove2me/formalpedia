-- Prove2me | solution 1 for PositivityTheory.KB.SplitAffineSpectral.PrismSpan.prism_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:23:46.749183+00:00
-- url     : https://prove2.me/submissions/927d12cc-6687-48a3-888f-8e6833048f86

import Mathlib
import Definitions.hex_7a.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_Transfer
import Definitions.hex_71.hex_d6.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DcCons
import Definitions.hex_17.hex_dd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_SpanPrism
import Theorems.hex_08.hex_89.Thm_PositivityTheory_KB_SplitAffineSpectral_PrismSpan_prism_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SplitAffineSpectral PositivityTheory.KB.SplitAffineSpectral.PrismSpan
open PositivityTheory.KB.SplitAffineSpectral
variable {Y : Type}
namespace PositivityTheory.KB.SplitAffineSpectral.PrismSpan
theorem _root_.solution {P : Type} [Group P] (φ : P → P) (S : Set P) (hφ : ∀ g ∈ S, ∀ z, φ (g * z) = g * φ z)
    {n : ℕ} (F : (Fin (n + 1) → P) → ℝ) (hF : InvS S F) : InvS S (prism φ F) := by
  intro g hg y
  rw [prism_mul]
  have e1 : (fun z => g⁻¹ * φ (g * z)) = φ := by funext z; rw [hφ g hg, inv_mul_cancel_left]
  have e2 : (fun z : Fin (n + 1) → P => F (fun i => g * z i)) = F := by funext z; exact hF g hg z
  rw [e1, e2]
end PositivityTheory.KB.SplitAffineSpectral.PrismSpan
