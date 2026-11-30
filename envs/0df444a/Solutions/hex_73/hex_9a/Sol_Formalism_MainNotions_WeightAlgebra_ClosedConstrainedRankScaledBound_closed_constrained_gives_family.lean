-- Prove2me | solution 1 for Formalism.MainNotions.WeightAlgebra.ClosedConstrainedRankScaledBound.closed_constrained_gives_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:42:50.275102+00:00
-- url     : https://prove2.me/submissions/3bcaaed2-2252-49b4-9b67-afd044224e2e

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_27.hex_26.Def_Formalism_SharpRestriction_Divisibility_WeightFamilies
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Theorems.hex_a7.hex_39.Thm_Formalism_MainNotions_WeightAlgebra_theorem_zero_family_of_constrained

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.WeightAlgebra
open Formalism.BasicNotions NumberField IsDedekindDomain
attribute [instance] PJ.rF PJ.aF PJ.aFO PJ.stF
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D}
namespace Formalism.MainNotions.WeightAlgebra
namespace ClosedConstrainedRankScaledBound
theorem _root_.solution {𝒪 : ObjClass} {𝒞 : Formalism.MainNotions.FamClass} (h : ClosedConstrainedRankScaledBound 𝒪 𝒞) :
    Formalism.MainNotions.Closed 𝒞 (fun Fm CH => ∀ (K : KAdm) (H : KHyp) (Ch Ah Cq Aq : ℝ), TieC K H Ch Ah Cq Aq Fm.CP Fm.eP 7 →
      PeriodFamilyStatement 𝒪 K H Ch Ah Cq Aq Fm.CP Fm.eP 7 Fm CH) := by
  unfold ClosedConstrainedRankScaledBound at h
  unfold Formalism.MainNotions.Closed at h ⊢
  obtain ⟨ε1, hε1, hc⟩ := h
  refine ⟨ε1, hε1, fun eps he1 he2 => ?_⟩
  obtain ⟨Kt, hKt⟩ := hc eps he1 he2
  exact ⟨Kt, fun Fm CH hC hL K H Ch Ah Cq Aq ht =>
    theorem_zero_family_of_constrained ht rfl rfl (hKt Fm CH hC hL K H Ch Ah Cq Aq)⟩
end ClosedConstrainedRankScaledBound
end Formalism.MainNotions.WeightAlgebra
