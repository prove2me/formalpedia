-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.CSnc.theta_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T09:42:02.85107+00:00
-- url     : https://prove2.me/submissions/4cc77b95-975b-4380-a36b-d150d0f8a94a

import Definitions.hex_45.hex_da.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_ContinuousAtOfClosedRel
import Definitions.hex_e5.hex_55.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_GMonomial
import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_b3.hex_a9.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_SmoothContinuousAt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.UnitarySelfGeneration PositivityTheory.UnitarySelfGeneration.CSnc
open ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P Filter Topology Set Asymptotics HolomorphicMinorCharts
variable {e : ℕ} {X : Type} [TopologicalSpace X]
namespace PositivityTheory.UnitarySelfGeneration.CSnc
theorem _root_.solution {𝕜 : Type} [NormedField 𝕜] {l : Filter X} {v f : X → 𝕜} {c : 𝕜} (hc : c ≠ 0)
    (hv : Tendsto v l (𝓝 c)) : (fun w => v w * f w) =Θ[l] f :=
  (((isEquivalent_const_iff_tendsto hc).mpr hv).mul (IsEquivalent.refl (u := f))).isTheta.trans
    ((isTheta_const_mul_left hc).mpr isTheta_rfl)
end PositivityTheory.UnitarySelfGeneration.CSnc
