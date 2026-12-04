-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5.WeierstrassODE.wpe_eventually
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T15:20:35.61503+00:00
-- url     : https://prove2.me/submissions/3e835c43-9c0a-4483-9715-429a032363a0

import Definitions.hex_1f.hex_57.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_ComplexMultiplication_UniqInvOfLat
import Definitions.hex_8f.hex_24.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_WeierstrassUniqueness_WeierstrassPEventuallyEq
import Theorems.hex_a5.hex_0f.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_B5_WeierstrassODE_hasDerivAt_wpe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5 Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5.WeierstrassODE
open Filter Topology
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5.WeierstrassODE
theorem _root_.solution (L : PeriodPair) :
    ∀ᶠ z in 𝓝 (0:ℂ), HasDerivAt (L.weierstrassPExcept 0) (L.derivWeierstrassPExcept 0 z) z ∧
      (z ≠ 0 → z ∉ L.lattice) := by
  filter_upwards [L.compl_lattice_sdiff_singleton_mem_nhds 0] with z hz
  refine ⟨hasDerivAt_wpe L hz, fun h0 hl => hz ⟨hl, h0⟩⟩
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5.WeierstrassODE
