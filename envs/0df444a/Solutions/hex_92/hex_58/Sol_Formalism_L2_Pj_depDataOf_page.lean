-- Prove2me | solution 1 for Formalism.L2.Pj.depDataOf_page
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:40:33.139253+00:00
-- url     : https://prove2.me/submissions/f012baa5-0d63-46fa-9d93-3fa8add5fc0e

import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
import Definitions.hex_94.hex_f6.Def_Formalism_LocalToGlobal_ProjectiveLattices_HalfOneAddSqrtNegIsIntegral
import Definitions.hex_7c.hex_83.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthPins
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie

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
theorem _root_.solution : (depDataOf T EX Tn vd aL aF nW Dp Dm).Q.g1 = D.host.g 0 ∧
    (depDataOf T EX Tn vd aL aF nW Dp Dm).Q.g2 = D.host.g 1 ∧ (depDataOf T EX Tn vd aL aF nW Dp Dm).Q.q1 = D.host.q ∧
    (depDataOf T EX Tn vd aL aF nW Dp Dm).Q.dd = D.host.d ∧ (depDataOf T EX Tn vd aL aF nW Dp Dm).Q.f = D.R.f ∧
    (depDataOf T EX Tn vd aL aF nW Dp Dm).Q.r = D.R.r := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
end Formalism.L2.Pj
