-- Prove2me | solution 1 for PositivityTheory.KB.SpectralGap.DesignMultiplication.rel_out
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:04:22.609454+00:00
-- url     : https://prove2.me/submissions/572d07c3-1d76-4035-b596-9db24c5af7ba

import Mathlib
import Definitions.hex_30.hex_2c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_AEConst
import Definitions.hex_5d.hex_aa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_PDesign

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SpectralGap PositivityTheory.KB.SpectralGap.DesignMultiplication
open Finset
namespace PositivityTheory.KB.SpectralGap.DesignMultiplication
theorem _root_.solution {Γ : Type*} [Group Γ] (H : Subgroup Γ) (φ : Γ → ℝ)
    (hφ : ∀ h ∈ H, ∀ k, φ (h * k) = φ k) (y : Γ) :
    φ (Quotient.mk (QuotientGroup.rightRel H) y).out = φ y := by
  have h1 : y * ((Quotient.mk (QuotientGroup.rightRel H) y).out)⁻¹ ∈ H :=
    QuotientGroup.rightRel_apply.mp (Quotient.mk_out (s := QuotientGroup.rightRel H) y)
  have e : (Quotient.mk (QuotientGroup.rightRel H) y).out
      = (y * ((Quotient.mk (QuotientGroup.rightRel H) y).out)⁻¹)⁻¹ * y := by group
  rw [e, hφ _ (H.inv_mem h1)]
end PositivityTheory.KB.SpectralGap.DesignMultiplication
