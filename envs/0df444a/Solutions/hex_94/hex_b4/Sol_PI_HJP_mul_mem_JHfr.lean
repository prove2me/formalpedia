-- Prove2me | solution 1 for PI.HJP.mul_mem_JHfr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:14:58.578525+00:00
-- url     : https://prove2.me/submissions/350767b5-1950-48f9-94b1-13d5d7ba2e33

import Definitions.hex_c8.hex_f8.Def_Formalism_PeriodIntegrals_HasseJidPow
import Definitions.hex_53.hex_58.Def_Formalism_PeriodIntegrals_HassePresH
import Definitions.hex_cd.hex_c3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HasseJacobsonPowers_SfrMulMemJHfr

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
theorem _root_.solution {u : WeightFamilies.Wt D j} {a : ℕ} {c y : Lw X la w} (hc : c ∈ Hfr X la w (wt0 D j))
    (hy : y ∈ JHfr X la w u a) : c * y ∈ JHfr X la w u a :=
  (JHs X la w u a).smul_mem (⟨c, (mem_Frac0 X la w).2 hc⟩ : ↥(Frac0 X la w)) (show y ∈ JHs X la w u a from hy)
end PI.HJP
