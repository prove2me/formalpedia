-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.TB.SCPf.prod_mem_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T03:39:02.655723+00:00
-- url     : https://prove2.me/submissions/ad652e90-ecab-41fc-8b41-c234452cf279

import Definitions.hex_1c.hex_06.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_GermSCCols
import Definitions.hex_a5.hex_7e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_SCMain
import Definitions.hex_06.hex_64.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ProdMemPow
import Definitions.hex_35.hex_45.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_SCCols
import Theorems.hex_24.hex_ab.Thm_UpperTheory_Reformulated_B_Qk22_prod_mem_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.TB ReciprocityTheory.ChartRestriction.G.TB.SCPf
namespace ReciprocityTheory.ChartRestriction.G.TB.SCPf
theorem _root_.solution {R k : Type} [CommRing R] [CommRing k] [Algebra R k] (J : Submodule R k) {β : Type}
    (t : Finset β) (x : β → k) (e : β → ℕ) (hx : ∀ b ∈ t, x b ∈ J ^ e b) :
    ∏ b ∈ t, x b ∈ J ^ (∑ b ∈ t, e b) := by
  first | exact UpperTheory.Reformulated.B.Qk22.prod_mem_pow .. | (apply UpperTheory.Reformulated.B.Qk22.prod_mem_pow <;> assumption) | (intros; apply UpperTheory.Reformulated.B.Qk22.prod_mem_pow <;> assumption) | (apply @UpperTheory.Reformulated.B.Qk22.prod_mem_pow <;> assumption) | (intros; apply @UpperTheory.Reformulated.B.Qk22.prod_mem_pow <;> assumption) | (apply @UpperTheory.Reformulated.B.Qk22.prod_mem_pow <;> first | assumption | infer_instance)
end ReciprocityTheory.ChartRestriction.G.TB.SCPf
