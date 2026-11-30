-- Prove2me | solution 1 for PI.HJP.JHfr_anti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:15:53.44538+00:00
-- url     : https://prove2.me/submissions/ea35eb7c-ced9-4011-a8aa-0169e077d3fb

import Definitions.hex_c8.hex_f8.Def_Formalism_PeriodIntegrals_HasseJidPow
import Definitions.hex_53.hex_58.Def_Formalism_PeriodIntegrals_HassePresH
import Definitions.hex_cd.hex_c3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HasseJacobsonPowers_SfrMulMemJHfr
import Theorems.hex_7f.hex_d3.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Jid_pow_smul_HK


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
theorem _root_.solution (u : WeightFamilies.Wt D j) {b c : ℕ} (h : c ≤ b) : JHfr X la w u b ≤ JHfr X la w u c := by
  intro x hx
  have hx' : x ∈ JHs X la w u b := hx
  rw [← Jid_pow_smul_HK] at hx'
  have : x ∈ JHs X la w u c := by
    rw [← Jid_pow_smul_HK]
    exact Submodule.smul_mono_left (Ideal.pow_le_pow_right h) hx'
  exact this
end PI.HJP
