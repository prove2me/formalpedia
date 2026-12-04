-- Prove2me | solution 1 for Formalism.L2.G.Pend.norm_tw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:07:36.949617+00:00
-- url     : https://prove2.me/submissions/5b1fc0f4-26eb-4fb7-ba6f-ac6dbc956f0b

import Definitions.hex_76.hex_c7.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DelEquiv
import Definitions.hex_e1.hex_6e.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_WittFractionAlgebraCp
import Definitions.hex_5a.hex_71.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesTrivial
import Theorems.hex_b0.hex_82.Thm_Formalism_L2_G_Pend_norm_tw_unit
import Theorems.hex_59.hex_cd.Thm_Formalism_L2_G_Pend_ordP_eq
import Theorems.hex_bf.hex_63.Thm_Formalism_L2_G_setting
import Theorems.hex_93.hex_b5.Thm_P2M_Formalism_L2_G_Pend_exists_eq_unit_mul_zpow__8257470933cc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
variable [IsFractionRing X.G.O X.G.Kf] (E : CEmb X.G)
    (hfin : ∀ j c, (X.Lv.lev j c).FinClasses) (hst : FinStab X.Lv)
    (be : MvPowerSeries (Fin 2) (_root_.Formalism.L2.G.Pend.K0 p))
    (Th0 : ∀ j, X.Lt j → X.Lt (j + 1) → MvPowerSeries (X.ZA j) ℂ_[p])
namespace Formalism.L2.G.Pend
theorem _root_.solution (v : X.Pl) (s : Fin (X.G.P.n' v)) {x : X.G.P.Qq v} (hx : x ≠ 0) :
    letI := wittFractionAlgebraCp p
    letI := algKfC E
    ‖tw X ℂ_[p] v s x‖ = ‖(p : ℂ_[p])‖ ^ ordP (X.G.P.W v) p x := by
  let _ := wittFractionAlgebraCp p
  let _ := algKfC E
  have hS := X.G.P.setting v
  have := hS.frac_alt
  obtain ⟨n, u, rfl⟩ := exists_eq_unit_mul_zpow₂ hS.p_unif hx
  rw [ordP_eq hS.p_unif, map_mul, map_zpow₀, map_natCast, norm_mul, norm_zpow, norm_tw_unit X E v s u, one_mul]
end Formalism.L2.G.Pend
