-- Prove2me | solution 1 for PI.HJP.mem_JHfr_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:14:56.629521+00:00
-- url     : https://prove2.me/submissions/de1ec7e9-3d31-4c8f-b2d1-5b4f41bc3a49

import Definitions.hex_c8.hex_f8.Def_Formalism_PeriodIntegrals_HasseJidPow
import Definitions.hex_53.hex_58.Def_Formalism_PeriodIntegrals_HassePresH
import Definitions.hex_cd.hex_c3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HasseJacobsonPowers_SfrMulMemJHfr
import Theorems.hex_7f.hex_d3.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Jid_pow_smul_HK
import Theorems.hex_45.hex_84.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_mem_HK


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions.Gaps.EtaleWeightGaps Finset.HasAntidiagonal
open PI PI.HJP
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO))
  {N : ℕ} {wL : WeightFamilies.Wt D j} (w : Fin N → B.Cusp j wL)
namespace PI.HJP
theorem _root_.solution (u : WeightFamilies.Wt D j) {x : Lw X la w} : x ∈ JHfr X la w u 0 ↔ x ∈ Hfr X la w u := by
  have e := Jid_pow_smul_HK X la w u 0
  rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul] at e
  rw [← mem_HK X la w]
  show x ∈ JHs X la w u 0 ↔ _
  rw [← e]
end PI.HJP
