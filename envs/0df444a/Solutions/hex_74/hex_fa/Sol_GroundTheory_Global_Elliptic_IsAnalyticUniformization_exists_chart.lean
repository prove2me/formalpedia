-- Prove2me | solution 1 for GroundTheory.Global.Elliptic.IsAnalyticUniformization.exists_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:08:35.013575+00:00
-- url     : https://prove2.me/submissions/a8fe5e6a-018e-468b-bab2-4fc215107687

import Mathlib
import Definitions.hex_fc.hex_ad.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticUniformization
import Definitions.hex_db.hex_c1.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticUniformizationClassification

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open Complex Filter Topology Set WeierstrassCurve GroundTheory.Arith.Abelian
open scoped PeriodPair
noncomputable section
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
variable {L L' : PeriodPair} {g : ℂ →+ (weierstrassCurve L').toAffine.Point}
namespace GroundTheory.Global.Elliptic
namespace IsAnalyticUniformization
theorem _root_.solution (hg : IsAnalyticUniformization L.lattice g)
    {z : ℂ} (hz : z ∈ L.lattice) :
    ∃ U V : ℂ → ℂ, AnalyticAt ℂ U z ∧ AnalyticAt ℂ V z ∧ U z = 0 ∧ V z = 0 ∧
      ∀ᶠ w in 𝓝[≠] z, V w ≠ 0 ∧ ptX (g w) = U w / V w ∧ ptY (g w) = 1 / V w := by
  obtain ⟨U, V, hU, hV, hev⟩ := hg.analyticAt_infinity z ((hg.map_eq_zero_iff z).2 hz)
  have h0 : U z = 0 ∧ V z = 0 := by
    rcases hev.self_of_nhds with ⟨_, hU0, hV0⟩ | ⟨_, _, e⟩
    · exact ⟨hU0, hV0⟩
    · exact absurd (e.symm.trans ((hg.map_eq_zero_iff z).2 hz)) (Affine.Point.some_ne_zero _)
  refine ⟨U, V, hU, hV, h0.1, h0.2, ?_⟩
  have hL : ∀ᶠ w in 𝓝[≠] z, w ∉ L.lattice := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [L.compl_lattice_sdiff_singleton_mem_nhds z] with w hw hwz hwL
    exact hw ⟨hwL, hwz⟩
  filter_upwards [nhdsWithin_le_nhds hev, hL] with w hw hwL
  rcases hw with ⟨hg0, -, -⟩ | ⟨hV0, h, e⟩
  · exact absurd ((hg.map_eq_zero_iff w).1 hg0) hwL
  · rw [e]
    exact ⟨hV0, rfl, rfl⟩
end IsAnalyticUniformization
end GroundTheory.Global.Elliptic
