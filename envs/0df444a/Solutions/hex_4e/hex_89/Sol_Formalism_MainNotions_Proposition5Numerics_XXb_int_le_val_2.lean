-- Prove2me | solution 2 for Formalism.MainNotions.Proposition5Numerics.XXb.int_le_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T05:02:15.532801+00:00
-- url     : https://prove2.me/submissions/bc35052e-b220-4286-9e70-f64cfee8fbab

import Definitions.hex_b2.hex_ca.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PosULeIff
import Definitions.hex_46.hex_d3.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PosTLSurj
import Definitions.hex_ce.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_ThresholdGeOddPosition

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.G.WittFrameLocaliserOrders Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.Proposition5Numerics.XXb
namespace Formalism.MainNotions.Proposition5Numerics.XXb
theorem _root_.solution {z : ℤ} {t : ℝ} {v : WithTop ℤ} (h1 : (z : ℝ) ≤ t) (h2 : ((⌈t⌉ : ℤ) : WithTop ℤ) ≤ v) :
    ((z : ℤ) : WithTop ℤ) ≤ v := by
  have h3 : z ≤ ⌈t⌉ := by
    have h4 : (z : ℝ) ≤ ((⌈t⌉ : ℤ) : ℝ) := h1.trans (Int.le_ceil t)
    exact_mod_cast h4
  exact (WithTop.coe_le_coe.mpr h3).trans h2
end Formalism.MainNotions.Proposition5Numerics.XXb
