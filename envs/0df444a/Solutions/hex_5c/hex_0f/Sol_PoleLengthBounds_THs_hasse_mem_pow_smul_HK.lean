-- Prove2me | solution 1 for PoleLengthBounds.THs.hasse_mem_pow_smul_HK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:33:08.256949+00:00
-- url     : https://prove2.me/submissions/eda365ad-6688-4421-b6d3-310331236cbc

import Definitions.hex_0f.hex_37.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_YmDerivSt
import Definitions.hex_9d.hex_6b.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HasseJidPow
import Definitions.hex_09.hex_3f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_YmDeriv
import Definitions.hex_d4.hex_73.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_TaylorHasse
import Theorems.hex_aa.hex_0b.Thm_PoleLengthBounds_THs_mem_pow_smul_HK_iff
import Theorems.hex_23.hex_69.Thm_hasse_jid_power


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
theorem _root_.solution (u : WeightFamilies.Wt D j) (β : Idx D j G.N →₀ ℕ) (a : ℕ) (z : Lw X la G.w)
    (hz : z ∈ Jid X la G.w ^ a • HK X la G.w u) :
    hs G la β z ∈ Jid X la G.w ^ (a - β.sum fun _ n => n) • HK X la G.w u :=
  (mem_pow_smul_HK_iff G la u _ _).2 (hasse_jid_power X la G.w u β a z ((mem_pow_smul_HK_iff G la u a z).1 hz))
end PoleLengthBounds.THs
