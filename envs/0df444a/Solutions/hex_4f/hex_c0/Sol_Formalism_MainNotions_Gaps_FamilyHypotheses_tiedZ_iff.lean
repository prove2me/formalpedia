-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.FamilyHypotheses.tiedZ_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:55:21.025084+00:00
-- url     : https://prove2.me/submissions/2778192c-3957-440a-98e3-b60863097818

import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Definitions.hex_2e.hex_75.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_GlobalFamilyData
import Definitions.hex_13.hex_1c.Def_Formalism_LocalToGlobal_LatticeGeometry_ViewsC
import Definitions.hex_2c.hex_03.Def_Formalism_SharpRestriction_Divisibility_AbelianOpenPart_OEOsInjective
import Definitions.hex_0a.hex_f6.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_AdmissibleModuleIffLatticeQuotients

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Geo NumberField IsDedekindDomain
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.FamilyHypotheses
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
namespace Formalism.MainNotions.Gaps.FamilyHypotheses
theorem _root_.solution {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j} (G : Formalism.MainNotions.Gaps.EtaleWeightGaps.GlobalFamilyData X ka wL wF) (S : Scal B) (T : ℕ) (Gc : ℝ) :
    G.TiedZ S T Gc ↔
      (∀ k, G.th0 k ∈ X.Thc S.s0 (X.wF0 wL wF) ∧ G.th0 k ∈ B.Mlat j (X.wF0 wL wF) ∧
        WeightFamilies.meanLogSup B (G.th0 k) ≤ Gc * (X.wF0 wL wF).size) ∧ ZSel G T :=
  ⟨fun ⟨a, b, c⟩ => ⟨fun k => ⟨(a k).1, (a k).2.1, (a k).2.2.1⟩, fun k => (a k).2.2.2, b, c⟩,
    fun ⟨a, b, c, d⟩ => ⟨fun k => ⟨(a k).1, (a k).2.1, (a k).2.2, b k⟩, c, d⟩⟩
end Formalism.MainNotions.Gaps.FamilyHypotheses
