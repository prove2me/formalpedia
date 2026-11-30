-- Prove2me | solution 1 for PoleLengthBounds.THs.mem_pow_smul_HK_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:35:28.668606+00:00
-- url     : https://prove2.me/submissions/c7c64054-d9d6-4b19-9534-59ba80415f8e

import Definitions.hex_0f.hex_37.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_YmDerivSt
import Definitions.hex_9d.hex_6b.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HasseJidPow
import Definitions.hex_09.hex_3f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_YmDeriv
import Definitions.hex_d4.hex_73.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_TaylorHasse
import Theorems.hex_7f.hex_d3.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Jid_pow_smul_HK
import Theorems.hex_cb.hex_02.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_mem_JHs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module Formalism.MainNotions.Gaps.EtaleWeightGaps
open PoleLengthBounds
open PoleLengthBounds.THs
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j}
  (G : GlobalFamilyData X ka wL wF) (la : HeightOneSpectrum (𝓞 B.KO))
namespace PoleLengthBounds.THs
theorem _root_.solution (u : WeightFamilies.Wt D j) (a : ℕ) (z : Lw X la G.w) :
    z ∈ Jid X la G.w ^ a • HK X la G.w u ↔ z ∈ JHfr X la G.w u a := by
  rw [Jid_pow_smul_HK, mem_JHs, mem_JHfr]
end PoleLengthBounds.THs
