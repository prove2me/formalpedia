-- Prove2me | solution 1 for PositivityTheory.Xgf.UI.not_dvd_den
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:45:03.286618+00:00
-- url     : https://prove2.me/submissions/21fe588b-a089-4d80-bf32-388cfce0dd4c

import Definitions.hex_d3.hex_e5.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_ExistsUnitValueSkewHermitian
import Definitions.hex_0e.hex_a6.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_NIdeal
import Definitions.hex_77.hex_7e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_FirstStatementF
import Definitions.hex_25.hex_35.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_PadicIntegralIffDenominator
import Theorems.hex_a1.hex_d9.Thm_PositivityTheory_Xgf_UI_norm_nat_cp_lt
import Theorems.hex_0a.hex_e3.Thm_PositivityTheory_Xgf_UI_norm_natAbs_cp
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_61.hex_54.Thm_PositivityTheory_Xgf_LocGen_norm_natCast_cp
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl Polynomial
open scoped ComplexOrder
noncomputable section
open PositivityTheory PositivityTheory.Xgf
open PositivityTheory.Xgf.UI
variable {p : Nat.Primes}
namespace PositivityTheory.Xgf.UI
theorem _root_.solution (c : ℚ) (hc : ‖algebraMap ℚ ℂ_[p] c‖ ≤ 1) : ¬ (p : ℕ) ∣ c.den := by
  intro hd
  have hnum : ¬ (p : ℕ) ∣ c.num.natAbs := fun h1 =>
    (Nat.Prime.coprime_iff_not_dvd p.2).mp (Nat.Coprime.coprime_dvd_left h1 c.reduced) hd
  have hden : ‖((c.den : ℕ) : ℂ_[p])‖ < 1 := norm_nat_cp_lt _ hd
  have e : algebraMap ℚ ℂ_[p] c * ((c.den : ℕ) : ℂ_[p]) = (c.num : ℂ_[p]) := by
    have := congrArg (algebraMap ℚ ℂ_[p]) (Rat.mul_den_eq_num c)
    rw [map_mul, map_natCast, map_intCast] at this
    exact this
  have h2 := congrArg norm e
  rw [norm_mul, norm_natAbs_cp, LocGen.norm_natCast_cp p _ hnum] at h2
  have : ‖algebraMap ℚ ℂ_[p] c‖ * ‖((c.den : ℕ) : ℂ_[p])‖ < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hc) hden
  linarith
end PositivityTheory.Xgf.UI
