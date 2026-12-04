-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AllRowsEtOne.levelVolume_eq_index
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T06:24:59.315644+00:00
-- url     : https://prove2.me/submissions/30314041-819a-4a70-9c0f-2559f129aea3

import Mathlib
import Definitions.hex_b8.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsEtAlg
import Definitions.hex_a0.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsKpp
import Definitions.hex_e9.hex_07.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsWt
import Definitions.hex_84.hex_ea.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsEtOne
import Theorems.hex_b6.hex_1b.Thm_Formalism_L2_SG_Pf_AllRowsFin_g_pos
import Theorems.hex_ba.hex_f5.Thm_Formalism_L2_SG_Pf_AllRowsKpp_cJ_pos
import Theorems.hex_04.hex_ec.Thm_Formalism_L2_SG_Pf_AllRowsKpp_le2
import Theorems.hex_5a.hex_59.Thm_Formalism_L2_SG_Pf_AllRowsKpp_levelSubgroup_relIndex_eq
import Theorems.hex_20.hex_60.Thm_Formalism_L2_SG_Pf_DstarIdxPf_g_pos
import Theorems.hex_aa.hex_65.Thm_PI_MassDataKppVolLemmas_Glob_measure_eq_relIndex_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MonoidAlgebra MeasureTheory
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AllRowsEtOne
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.ArithmeticCylinders Formalism.L2.SG.HidaSetting Formalism.L2.SG.AllRowsOf Formalism.L2.SG.Pf.AllRowsGA
  Formalism.L2.SG.Pf.AllRowsFin Formalism.L2.SG.Pf.AllRowsRhoX Formalism.L2.SG.Pf.AllRowsES Formalism.L2.SG.Pf.AllRowsTr
  Formalism.L2.SG.Pf.AllRowsEtAlg Formalism.L2.SG.Pf.AllRowsKpp Formalism.L2.SG.Pf.AllRowsWt
variable {D : D7} {X : HidaSetting D}
namespace Formalism.L2.SG.Pf.AllRowsEtOne
theorem _root_.solution (hS : Function.Surjective (rhoX X)) :
    X.volK2 = ((cJ D (D.host.g 0) ^ D.R.f * cJ D (D.host.g 1) ^ D.R.f : ℕ) : ℝ) * V X := by
  have : X.B.μf.IsHaarMeasure := X.B.haar
  have hopen : IsOpen ((Formalism.L2.SG.Pf.AllRowsKpp.KgSub X : Set X.B.I.Gf)) := X.B.I.topf_open X.B.g (g_pos X)
  have hc := levelSubgroup_relIndex_eq hS
  have hpos2 : (Formalism.L2.SG.Pf.AllRowsKpp.KgSub X).relIndex (Formalism.L2.SG.Pf.AllRowsKpp.concreteLevelAdelicSubset X) ≠ 0 := by
    rw [hc]; exact Nat.pos_iff_ne_zero.1 (Nat.mul_pos (pow_pos (cJ_pos D 0) _) (pow_pos (cJ_pos D 1) _))
  have hμ2 := PI.MassDataKppVolLemmas.Glob_measure_eq_relIndex_mul X.B.μf (Formalism.L2.SG.Pf.AllRowsKpp.concreteLevelAdelicSubset X) (Formalism.L2.SG.Pf.AllRowsKpp.KgSub X) (Formalism.L2.SG.Pf.AllRowsKpp.le2 X) hopen hpos2
  unfold HidaSetting.volK2
  have e : X.B.μf X.K2 = X.B.μf (Formalism.L2.SG.Pf.AllRowsKpp.concreteLevelAdelicSubset X : Set X.B.I.Gf) := rfl
  rw [e, hμ2, ENNReal.toReal_mul, ENNReal.toReal_natCast, hc]
  rfl
end Formalism.L2.SG.Pf.AllRowsEtOne
