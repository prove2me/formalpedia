-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ptsIntegral_congr_integrand_514dace55faa
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:06:37.924035+00:00
-- url     : https://prove2.me/submissions/ed7a0943-066b-479c-9ea5-e33acce6bfc6

import Mathlib
import Definitions.hex_76.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPieceIntegral
import Definitions.hex_6c.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsClopenDegree
import Definitions.hex_a9.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_IntNumOffBlocks
import Definitions.hex_b4.hex_52.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPieceIntegral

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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
noncomputable section
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
theorem _root_.solution {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
    (P : Ideal (MRing ι)) {e : ℕ} (φ : Fin e → ((Σ k, ι k) → ℂ) → ℝ) {g g' : ((Σ k, ι k) → ℂ) → ℝ}
    (hg : ∀ z ∈ mcPts P, g z = g' z) : ptsIntegral P φ g = ptsIntegral P φ g' := by
  unfold ptsIntegral ptsIntegralAt
  split_ifs with hΨ
  · have hd : ∀ y w, sheetDensity P hΨ.choose φ g y w = sheetDensity P hΨ.choose φ g' y w := by
      intro y w
      unfold sheetDensity
      split_ifs with hγ
      · rw [hg _ hγ.choose_spec.2.self_of_nhds.2.1]
      · rfl
    simp only [hd]
  · rfl
end GroundTheory.Heights₂.Heights.HilbertSamuel
