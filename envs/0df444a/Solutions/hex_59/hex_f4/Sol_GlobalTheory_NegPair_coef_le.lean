-- Prove2me | solution 1 for GlobalTheory.NegPair.coef_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:03:10.134236+00:00
-- url     : https://prove2.me/submissions/34ab93e4-f07b-4cd6-b0a9-6889becf9140

import Mathlib
import Definitions.hex_d5.hex_09.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NodeAgree
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_0a.hex_e4.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksLemmas
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_9d.hex_eb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DiscreteSeriesUpqExistsIffDsExists_9f0bd1a8d54ec461
import Definitions.hex_d7.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUniformRealThetaIntertwinerChainStep
import Definitions.hex_72.hex_40.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsItWOfGlobIt
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_4d.hex_33.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealThetaIntertwinerAdjointIsRealThetaIntertwine
import Definitions.hex_32.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasInfExpIffHasInfQ
import Definitions.hex_39.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridColumnParametersNegatedDataARPair
import Theorems.hex_15.hex_b5.Thm_GlobalTheory_NegPair_sLen_ge

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid GlobalTheory.ChiGrid GlobalTheory.GridJoin
open scoped Pointwise TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Chain.RealIt GlobalTheory.PairLift
noncomputable section
open GlobalTheory GlobalTheory.NegPair
open GlobalTheory.Grid
namespace GlobalTheory.NegPair
theorem _root_.solution (D : D7) {n q0 : ℕ} (hn : n ≤ GlobalTheory.Grid.bigN D) (hq : q0 ≤ D.R.m) :
    120 * (n : ℝ) * (q0 : ℝ) ^ ((3 : ℝ) / 2) ≤ 2 * (GlobalTheory.Grid.bigN D : ℝ) ^ 3 := by
  have h12 : 12 * D.R.m ≤ GlobalTheory.Grid.bigN D := by
    have ht := D.R.rank_add_five_le
    have hs := sLen_ge D
    unfold GlobalTheory.Grid.bigN
    have : D.R.m * 12 ≤ D.R.m * (D.R.t + GlobalTheory.Grid.sLen D + 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  have hq2 : (q0 : ℝ) ^ ((3 : ℝ) / 2) ≤ (q0 : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos q0 with h | h
    · subst h; rw [Nat.cast_zero, Real.zero_rpow (by norm_num)]; positivity
    · have : (1 : ℝ) ≤ q0 := by exact_mod_cast h
      calc (q0 : ℝ) ^ ((3 : ℝ) / 2) ≤ (q0 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le this (by norm_num)
        _ = (q0 : ℝ) ^ 2 := Real.rpow_two _
  have hnR : (n : ℝ) ≤ GlobalTheory.Grid.bigN D := by exact_mod_cast hn
  have hqR : (q0 : ℝ) ≤ D.R.m := by exact_mod_cast hq
  have h12R : 12 * (D.R.m : ℝ) ≤ GlobalTheory.Grid.bigN D := by exact_mod_cast h12
  have hq0 : (0 : ℝ) ≤ q0 := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ D.R.m := Nat.cast_nonneg _
  have hqq : (q0 : ℝ) ^ 2 * 144 ≤ (GlobalTheory.Grid.bigN D : ℝ) ^ 2 := by nlinarith
  have hp : (0 : ℝ) ≤ (q0 : ℝ) ^ ((3 : ℝ) / 2) := by positivity
  have hN0 : (0 : ℝ) ≤ GlobalTheory.Grid.bigN D := by positivity
  calc 120 * (n : ℝ) * (q0 : ℝ) ^ ((3 : ℝ) / 2) ≤ 120 * (GlobalTheory.Grid.bigN D : ℝ) * (q0 : ℝ) ^ 2 := by
        gcongr
    _ ≤ 2 * (GlobalTheory.Grid.bigN D : ℝ) ^ 3 := by nlinarith
end GlobalTheory.NegPair
