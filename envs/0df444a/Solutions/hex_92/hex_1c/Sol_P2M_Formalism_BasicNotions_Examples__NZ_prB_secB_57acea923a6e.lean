-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_prB_secB_57acea923a6e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T08:41:24.496476+00:00
-- url     : https://prove2.me/submissions/050758e8-ef77-46c7-8ac1-4afae6d39ac2

import Definitions.hex_fb.hex_54.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowP
import Definitions.hex_ec.hex_d6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowQ
import Theorems.hex_9a.hex_31.Thm_P2M_Formalism_BasicNotions_Examples__NZ_secB_apply_22ed2d764609

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Examples₂
variable {n : ℕ} {EE : Type} [NormedAddCommGroup EE] [InnerProductSpace ℂ EE]
  (b : OrthonormalBasis (Fin n) ℂ EE) (a n1 : ℕ) (hn : n ≤ n1) (h1 : n1 ≤ a)
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution (h : n ≤ a) (y : EE) : prB b a h (secB b a y) = y := by
  show ∑ k : Fin n, secB b a y (Fin.castLE h k) • b k = y
  conv_rhs => rw [← b.sum_repr y]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [secB_apply, dif_pos (show ((Fin.castLE h k : Fin a) : ℕ) < n from k.2)]
  rfl
end Formalism.BasicNotions.Examples₂.NZ
