-- Prove2me | solution 1 for Formalism.L2.Pj.piSplit_depDataOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T18:32:09.912134+00:00
-- url     : https://prove2.me/submissions/94fd8a08-99de-47ce-8e02-8cce1ccc87f4

import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
import Definitions.hex_94.hex_f6.Def_Formalism_LocalToGlobal_ProjectiveLattices_HalfOneAddSqrtNegIsIntegral
import Definitions.hex_7c.hex_83.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthPins
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
import Theorems.hex_02.hex_0e.Thm_Formalism_L2_Pj_piOf_mul_barE
import Theorems.hex_de.hex_b6.Thm_Formalism_L2_Pj_bar_core

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions
variable {D : D7}
variable (T : Core D) (EX : ErrX D) (Tn : ℕ+) (vd : ℕ → ℝ) (aL aF : ℕ → (D.host.E →+* ℂ) × ℕ → ℕ) (nW Dp Dm : ℕ → ℕ)
namespace Formalism.L2.Pj
theorem _root_.solution [StarRing (𝓞 D.host.E)] :
    PiSplit (H := T.Q.H) (depDataOf T EX Tn vd aL aF nW Dp Dm) := by
  unfold PiSplit
  exact ⟨by rw [bar_core T]; exact piOf_mul_barE T EX 0, by rw [bar_core T]; exact piOf_mul_barE T EX 1⟩
end Formalism.L2.Pj
