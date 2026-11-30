-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_integrable_blockPt_fa812dea64e2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:08:49.943888+00:00
-- url     : https://prove2.me/submissions/fd02e496-e2b9-42f1-9fe7-ea9549e03cb9

import Mathlib
import Definitions.hex_f6.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSupBoundCount
import Definitions.hex_41.hex_1c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSupBoundBlock
import Definitions.hex_84.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SupBoundCountIntegrals
import Theorems.hex_17.hex_28.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_continuous_blockPt_80d96aaa9c54
import Theorems.hex_ec.hex_32.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_continuous_conj_blockPt_debdb7e3d3e7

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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MeasureTheory Filter Topology Matrix
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.SupBoundCount
variable {D : ℕ} {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {Ω : Type} [Field Ω] [CharZero Ω]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.SupBoundCount
theorem _root_.solution {E : Type*} [NormedAddCommGroup E] (d : HSMBlockDatum D K ι Ω)
    {Φ : ((Σ k, ι k) → ℂ) → E} (hc : ContinuousOn Φ {z | ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0})
    (hinv : ∀ (c : K → ℂ) z, (∀ k, c k ≠ 0) → Φ (fun p => c p.1 * z p) = Φ z) :
    Integrable (fun x => Φ (blockPt d x)) d.dV ∧ Integrable (fun x => Φ (conjPt (blockPt d x))) d.dV := by
  have := d.vol.1
  exact ⟨integrableOn_univ.1 ((continuous_blockPt d hc hinv).continuousOn.integrableOn_compact isCompact_univ),
    integrableOn_univ.1 ((continuous_conj_blockPt d hc hinv).continuousOn.integrableOn_compact isCompact_univ)⟩
end GroundTheory.Heights₂.Heights.HilbertSamuel.SupBoundCount
