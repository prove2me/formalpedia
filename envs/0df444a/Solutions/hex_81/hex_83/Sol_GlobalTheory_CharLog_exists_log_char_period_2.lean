-- Prove2me | solution 2 for GlobalTheory.CharLog.exists_log_char_period
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:22:19.734587+00:00
-- url     : https://prove2.me/submissions/bfcc28b8-d883-4ea9-9422-95953bc3746a

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_38.hex_01.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FormalExpMulFormalExpNeg
import Definitions.hex_51.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCharSeriesStatement
import Definitions.hex_97.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubstGroupLawEqMulOfDualTateCharacterStatement
import Definitions.hex_5f.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerSeriesLinearCoefficientsMvPowerSeriesFormalStatement
import Definitions.hex_72.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Cob1FormalLogMapMemKerStatement
import Definitions.hex_da.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusFormalLogSubSmulIntegralStatement
import Definitions.hex_ba.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DlogEqSumLinearCoefficientsFormExplicitStatement
import Definitions.hex_c3.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodFormalLogLiftCharacterSeriesStatement
import Definitions.hex_73.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsQuasiLogarithmOfDualCharacter
import Theorems.hex_f0.hex_d3.Thm_GlobalTheory_FormalCalc_constantCoeff_formalLog
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_4e.hex_ff.Thm_GlobalTheory_T_cob1_formalLog_mem_ker_of_map_grouplike
import Theorems.hex_ce.hex_5e.Thm_GlobalTheory_T_dlog_eq_sum_linearCoefficients_form_explicit
import Theorems.hex_cc.hex_1c.Thm_GlobalTheory_T_frobenius_formalLog_sub_smul_integral
import Theorems.hex_d5.hex_1b.Thm_GlobalTheory_T_period_formalLog_lift_characterSeries
import Theorems.hex_aa.hex_51.Thm_GlobalTheory_T_powerSeriesLinearCoefficients_mvPowerSeriesFormalLog
import Theorems.hex_08.hex_83.Thm_GlobalTheory_T_subst_groupLaw_eq_mul_of_dualTateCharacter
import Theorems.hex_9c.hex_f1.Thm_P2M_GlobalTheory_T_exists_charSeries__e321cac3a516
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat GlobalTheory.FormalCalc
namespace GlobalTheory.CharLog
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] [IsDomain O], v.Integers O → ∀ (ε : PreTilt O p) (hε : IsPrimitiveSystem ε), ∀ F : BFrame ε, ∀ (G : PDivGroup p O) (d : ℕ) (c : QLog.Chart G d) (μ' : Fin d → MvPowerSeries (Fin d ⊕ Fin d) F.B), IsLift F.θ μ' → (∀ i, map F.θ (μ' i) = c.μ i) → ∀ χ : G.dual.Tate, ∃ (f : MvPowerSeries (Fin d) F.Q) (w : Fin d → F.B), QL μ' ⊤ f ∧ In (RingHom.ker F.θ) (cob1 (up F.Q μ') f) ∧ In (⊤ : Ideal F.B) (frob p F.s f - (p : F.Q) • f) ∧ (∀ i, lin f i = algebraMap F.B F.Q (w i)) ∧ dlog G χ = ∑ i, F.θ (w i) • c.form i ∧ ∀ t, c.HasPeriod F.θ t f (F.a (Sandwich.mu ε * ofPadic p O (epsPairing hε G t χ))) := by
  intro p _ C _ _ _ v O _ _ _ _ _ hv ε hε F G d c μ' hlift hμ χ
  letI : Algebra ℚ F.Q := GlobalTheory.CharLog.ratAlgebra F.frame
  obtain ⟨u, hu0, hu⟩ := GlobalTheory.T.exists_charSeries' p O G d c χ
  have hmul := GlobalTheory.T.subst_groupLaw_eq_mul_of_dualTateCharacter p O G d c χ u hu
  choose g0 hg0 using fun α => F.frame.surj (coeff α u)
  let g : MvPowerSeries (Fin d) F.B := fun α => if α = 0 then 1 else g0 α
  have hg : map F.θ g = u := by
    ext α
    rw [coeff_map]
    by_cases h : α = 0
    · subst h
      change F.θ (if (0 : Fin d →₀ ℕ) = 0 then 1 else g0 0) = _
      rw [if_pos rfl, map_one, coeff_zero_eq_constantCoeff_apply, hu0]
    · change F.θ (if α = 0 then 1 else g0 α) = _
      rw [if_neg h, hg0]
  have hg1 : constantCoeff g = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    change (if (0 : Fin d →₀ ℕ) = 0 then 1 else g0 0) = 1
    rw [if_pos rfl]
  have hlin : ∀ i, lin (formalLog (map (algebraMap F.B F.Q) g)) i =
      algebraMap F.B F.Q (coeff (Finsupp.single i 1) g) := fun i => by
    rw [GlobalTheory.T.powerSeriesLinearCoefficients_mvPowerSeriesFormalLog F.Q d _ (by rw [constantCoeff_map, hg1, map_one]) i, lin, coeff_map]
  have hcob := GlobalTheory.T.cob1_formalLog_mem_ker_of_map_grouplike p F.B O F.Q F.θ F.frame d μ' hlift.const g hg1 (by
    rw [hg]; convert hmul using 2; funext i; exact hμ i)
  refine ⟨formalLog (map (algebraMap F.B F.Q) g), fun i => coeff (Finsupp.single i 1) g,
    ⟨constantCoeff_formalLog (by rw [constantCoeff_map, hg1, map_one]),
      fun i => ⟨_, Submodule.mem_top, hlin i⟩,
      fun α => by obtain ⟨b, -, hb⟩ := hcob α; exact ⟨b, Submodule.mem_top, hb⟩⟩,
    hcob, GlobalTheory.T.frobenius_formalLog_sub_smul_integral p F.B O F.Q F.θ F.frame F.σ F.s F.s_alg F.σ_pow d g hg1, hlin, ?_, ?_⟩
  · rw [GlobalTheory.T.dlog_eq_sum_linearCoefficients_form_explicit p O G d c χ u hu0 hu]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hg, lin, coeff_map]
  · exact GlobalTheory.T.period_formalLog_lift_characterSeries p C v O hv ε hε F G d c χ g hg1 (by rw [hg]; exact hu)
end GlobalTheory.CharLog
