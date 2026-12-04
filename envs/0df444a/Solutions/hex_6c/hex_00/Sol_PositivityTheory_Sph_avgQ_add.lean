-- Prove2me | solution 1 for PositivityTheory.Sph.avgQ_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:51:20.889962+00:00
-- url     : https://prove2.me/submissions/8d5d7a28-24e8-4f23-aa12-8a512944f165

import Definitions.hex_1d.hex_fa.Def_Development_WeilBound_ThetaLifts_SphericalLattices_FunDefs
import Definitions.hex_e4.hex_b9.Def_Development_WeilBound_ThetaLifts_SphericalLattices_FunAvg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Sph
variable {Γ : Type} [Group Γ]
namespace PositivityTheory.Sph
theorem _root_.solution {H : Subgroup Γ} (h0 : H.index ≠ 0) (f g : Γ → ℂ) :
    avgQ H (fun x => f x + g x) = avgQ H f + avgQ H g := by
  have : Finite (Γ ⧸ H) := Subgroup.index_ne_zero_iff_finite.1 h0
  unfold avgQ
  rw [finsum_add_distrib (Set.toFinite _) (Set.toFinite _), mul_add]
end PositivityTheory.Sph
