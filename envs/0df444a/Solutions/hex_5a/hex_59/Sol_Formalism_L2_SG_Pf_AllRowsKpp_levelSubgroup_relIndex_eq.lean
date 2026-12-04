-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AllRowsKpp.levelSubgroup_relIndex_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T03:37:12.939119+00:00
-- url     : https://prove2.me/submissions/7bff27b1-b438-4494-8a4c-5a3c3a35c1bc

import Mathlib
import Definitions.hex_16.hex_08.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsFin
import Definitions.hex_cc.hex_16.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_DstarIdxPf
import Definitions.hex_a0.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsKpp
import Theorems.hex_ba.hex_f5.Thm_Formalism_L2_SG_Pf_AllRowsKpp_cJ_pos
import Theorems.hex_de.hex_90.Thm_Formalism_L2_SG_Pf_AllRowsKpp_le1
import Theorems.hex_04.hex_ec.Thm_Formalism_L2_SG_Pf_AllRowsKpp_le2
import Theorems.hex_49.hex_98.Thm_Formalism_L2_SG_Pf_AllRowsKpp_idx1
import Theorems.hex_07.hex_a3.Thm_Formalism_L2_SG_Pf_AllRowsKpp_natCard_codeWordStages_finiteGroup_eq
import Theorems.hex_17.hex_74.Thm_Formalism_FourierDecayAlt_P_B2x9_key
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_b9.hex_ec.Thm_Formalism_L2_SG_Pf_AllRowsFin_V_pos
import Theorems.hex_b6.hex_1b.Thm_Formalism_L2_SG_Pf_AllRowsFin_g_pos
import Theorems.hex_6c.hex_49.Thm_Formalism_L2_SG_Pf_DstarIdxPf_dstarIdx_holds
import Theorems.hex_20.hex_60.Thm_Formalism_L2_SG_Pf_DstarIdxPf_g_pos
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_4d.hex_72.Thm_Formalism_ResultantValuation_AdjugateJacobi_key
import Theorems.hex_9b.hex_d7.Thm_MassDataMassesW_NLev_key
import Theorems.hex_73.hex_94.Thm_PI_ET_HornW_key
import Theorems.hex_aa.hex_65.Thm_PI_MassDataKppVolLemmas_Glob_measure_eq_relIndex_mul
import Theorems.hex_eb.hex_f9.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_GN_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AllRowsKpp
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.ArithmeticCylinders Formalism.L2.SG.HidaSetting Formalism.L2.SG.AllRowsOf Formalism.L2.SG.Pf.AllRowsRhoX
  Formalism.L2.SG.Pf.AllRowsFin
variable {D : D7}
open PI.MassDataKppVolLemmas
variable (X : HidaSetting D)
variable {X}
namespace Formalism.L2.SG.Pf.AllRowsKpp
theorem _root_.solution (hS : Function.Surjective (rhoX X)) :
    (KgSub X).relIndex (concreteLevelAdelicSubset X) = cJ D (D.host.g 0) ^ D.R.f * cJ D (D.host.g 1) ^ D.R.f := by
  have : X.B.μf.IsHaarMeasure := X.B.haar
  have hopen : IsOpen ((KgSub X : Set X.B.I.Gf)) := X.B.I.topf_open X.B.g (g_pos X)
  have hc1 := idx1 hS
  have hpos1 : (KgSub X).relIndex (KSub X.B.I) ≠ 0 := by rw [hc1]; exact Fintype.card_ne_zero
  have hmul := Subgroup.relIndex_mul_relIndex (KgSub X) (concreteLevelAdelicSubset X) (KSub X.B.I) (le2 X) (le3 X)
  have hpos2 : (KgSub X).relIndex (concreteLevelAdelicSubset X) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hmul; exact hpos1 hmul.symm
  have hμ1 := Glob_measure_eq_relIndex_mul X.B.μf (KSub X.B.I) (KgSub X) (le1 X) hopen hpos1
  have hμ2 := Glob_measure_eq_relIndex_mul X.B.μf (concreteLevelAdelicSubset X) (KgSub X) (le2 X) hopen hpos2
  have hD := Formalism.L2.SG.Pf.DstarIdxPf.dstarIdx_holds X
  unfold Formalism.L2.SG.Pf.RowDictPf.DstarIdx at hD
  have e1 : (X.B.μf X.B.I.Kset).toReal = (Fintype.card (G0g D.nd) : ℝ) * V X := by
    have : X.B.μf X.B.I.Kset = X.B.μf (KSub X.B.I : Set X.B.I.Gf) := rfl
    rw [this, hμ1, ENNReal.toReal_mul, hc1, ENNReal.toReal_natCast]
    rfl
  have e2 : X.volK2 = ((KgSub X).relIndex (concreteLevelAdelicSubset X) : ℝ) * V X := by
    unfold HidaSetting.volK2
    have : X.B.μf X.K2 = X.B.μf (concreteLevelAdelicSubset X : Set X.B.I.Gf) := rfl
    rw [this, hμ2, ENNReal.toReal_mul, ENNReal.toReal_natCast]
    rfl
  rw [e1, e2] at hD
  unfold Formalism.MainNotions.StandardLattice.idxSig Formalism.MainNotions.StandardLattice.idxRowLoc Formalism.MainNotions.StandardLattice.idxLoc at hD
  rw [natCard_codeWordStages_finiteGroup_eq] at hD
  have hV := V_pos X
  have hJ0 := cJ_pos D 0
  have hJ1 := cJ_pos D 1
  have hG0 : 0 < Nat.card (GL (Fin D.R.r) (ZMod (D.host.g 0))) := Nat.card_pos
  have hG1 : 0 < Nat.card (GL (Fin D.R.r) (ZMod (D.host.g 1))) := Nat.card_pos
  have hD' : (((Nat.card (GL (Fin D.R.r) (ZMod (D.host.g 0))) ^ D.R.f *
      Nat.card (GL (Fin D.R.r) (ZMod (D.host.g 1))) ^ D.R.f : ℕ) : ℝ) * V X) /
      (((KgSub X).relIndex (concreteLevelAdelicSubset X) : ℝ) * V X) =
      ((Nat.card (GL (Fin D.R.r) (ZMod (D.host.g 0))) : ℝ) / (cJ D (D.host.g 0) : ℝ)) ^ D.R.f *
      ((Nat.card (GL (Fin D.R.r) (ZMod (D.host.g 1))) : ℝ) / (cJ D (D.host.g 1) : ℝ)) ^ D.R.f := hD
  have hc2 : (0 : ℝ) < ((KgSub X).relIndex (concreteLevelAdelicSubset X) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hpos2
  rw [mul_div_mul_right _ _ hV.ne', div_pow, div_pow, div_mul_div_comm,
    div_eq_div_iff hc2.ne' (by positivity)] at hD'
  push_cast at hD'
  have hne : ((Nat.card (GL (Fin D.R.r) (ZMod (D.host.g 0))) : ℝ) ^ D.R.f *
      (Nat.card (GL (Fin D.R.r) (ZMod (D.host.g 1))) : ℝ) ^ D.R.f) ≠ 0 := by positivity
  have key := mul_left_cancel₀ hne hD'
  exact_mod_cast key.symm
end Formalism.L2.SG.Pf.AllRowsKpp
