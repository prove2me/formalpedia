-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_IsHSDatum_equiv_7bb40f7daeae
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:42:52.155669+00:00
-- url     : https://prove2.me/submissions/b2fffc0e-2a6b-4cc2-b218-a4ad7211e89d

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_2c.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_IsConeAnalyticSubset
import Definitions.hex_01.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_EvalEqZeroOfAevalEqZero
import Theorems.hex_4e.hex_53.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_blockNonzero_eq_ne_zero_48f7d6358868

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm.M MeasureTheory
noncomputable section
set_option linter.unusedSectionVars false
variable {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace IsHSDatum
theorem _root_.solution (D : ℕ) (x : Ix κ → Ω) (m : ConeMetric ℂ (Ix κ)) :
    IsGoodDatum D x m ↔ ∃ P₀, IndefiniteRowSideFullHecke.HilbertSamuel.IsHSDatum D x m P₀ := by
  constructor
  · rintro ⟨h1, ha, hi, _, hc, P₀, hle, hsp⟩
    exact ⟨P₀, ⟨h1, ha, hi, hle, hsp, hc⟩⟩
  · rintro ⟨P₀, ⟨h1, ha, hi, hle, hsp, hc⟩⟩
    refine ⟨h1, ha, hi, ?_, hc, P₀, hle, hsp⟩
    have hs : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) m.ρ {z : Ix κ → ℂ | ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0} := hsp.1
    rw [blockNonzero_eq_ne_zero] at hs
    exact hs
end IsHSDatum
end GroundTheory.Heights₂.Heights.HilbertSamuel
