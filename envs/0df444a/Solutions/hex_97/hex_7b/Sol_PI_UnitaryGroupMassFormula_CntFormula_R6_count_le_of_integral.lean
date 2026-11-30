-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.R6.count_le_of_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:37:46.331695+00:00
-- url     : https://prove2.me/submissions/896a8f28-1e86-42f3-b08a-fd096e3878ef

import Mathlib
import Definitions.hex_53.hex_fa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_CoordsUnique
import Definitions.hex_fa.hex_9b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_CountLeOfIntegral
import Theorems.hex_e5.hex_ac.Thm_PI_UnitaryGroupMassFormula_CntFormula_R6_count_span_mul
import Theorems.hex_d9.hex_45.Thm_PI_UnitaryGroupMassFormula_CntFormula_R6_count_span_inv
import Theorems.hex_ba.hex_63.Thm_PI_UnitaryGroupMassFormula_CntFormula_R6_count_span_prod
import Theorems.hex_82.hex_10.Thm_PI_UnitaryGroupMassFormula_CntFormula_R6_count_le_of_mem
import Theorems.hex_4c.hex_ae.Thm_PI_UnitaryGroupMassFormula_CntFormula_R6_count_span_unit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module IsDedekindDomain Formalism.HermitianLattices.Ext.L3 Formalism.L2.SG.Pf.Cnt
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula PI.UnitaryGroupMassFormula.CntFormula.R6
variable {K : Type} [Field K] [NumberField K]
namespace PI.UnitaryGroupMassFormula.CntFormula.R6
theorem _root_.solution {ι : Type} [Fintype ι] (P : HeightOneSpectrum (𝓞 K)) (c : K) (s : 𝓞 K)
    (z : ι → K) (hc : c ≠ 0) (hs : s ∉ P.asIdeal) (hz : ∀ i, z i ≠ 0)
    (hw : c⁻¹ * (s : K) * ∏ i, z i ∈ (1 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K)) :
    FractionalIdeal.count K P (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) c) ≤
      ∑ i, FractionalIdeal.count K P (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (z i)) := by
  have hs0 : (s : K) ≠ 0 := by
    intro h
    apply hs
    have : s = 0 := by exact_mod_cast h
    rw [this]; exact P.asIdeal.zero_mem
  have hprod : ∏ i, z i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hz i
  have hw0 : c⁻¹ * (s : K) * ∏ i, z i ≠ 0 :=
    mul_ne_zero (mul_ne_zero (inv_ne_zero hc) hs0) hprod
  have h1 := count_le_of_mem (K := K) P hw hw0
  rw [FractionalIdeal.count_one, count_span_mul P (mul_ne_zero (inv_ne_zero hc) hs0) hprod,
    count_span_mul P (inv_ne_zero hc) hs0, count_span_inv, count_span_prod P _ _ hz] at h1
  have h2 : FractionalIdeal.count K P (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (s : K)) = 0 :=
    count_span_unit (K := K) P s hs
  rw [h2] at h1
  linarith
end PI.UnitaryGroupMassFormula.CntFormula.R6
