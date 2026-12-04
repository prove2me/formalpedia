-- Prove2me | solution 1 for GlobalTheory.HWL.Ser.evLaw_integers
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:26:08.430303+00:00
-- url     : https://prove2.me/submissions/656f8411-c1d6-42ae-8f0b-5ddbec7d04af

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_b1.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLayers
import Definitions.hex_1c.hex_98.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CyclotomicFrobeniusPowerSeriesXEqMulQuotient
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_cb.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankCyclotomicExtAndCyclotomicCharSurjective
import Definitions.hex_b4.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocPrimeVNormalised
import Definitions.hex_7b.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniqueEv
import Definitions.hex_2e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OneAddXMulDerivativeBinomial
import Theorems.hex_d8.hex_99.Thm_GlobalTheory_HWL_Ser_norm_sub_one_lt
import Theorems.hex_19.hex_a2.Thm_GlobalTheory_HWL_NormVal_locPrime_v_normalised
import Theorems.hex_58.hex_e4.Thm_GlobalTheory_HWL_SeriesEval_existsUnique_ev
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.Ser
open PowerSeries
namespace GlobalTheory.HWL.Ser
theorem _root_.solution {l : ℕ} [Fact l.Prime] (P : LocPrime l) (LL : FinExt l) :
    EvLaw l (O := ↥(OL LL)) (P.v LL) (OL LL).toAlgebra := by
  rintro x ⟨j, hj⟩
  have h1 : (((constantCoeff x + 1 : ↥LL.1)) : Om l) ^ l ^ j = 1 := by
    exact_mod_cast congrArg (fun x : ↥LL.1 => (x : Om l)) hj
  have h2 := norm_sub_one_lt h1
  have h3 : (((constantCoeff x + 1 : ↥LL.1)) : Om l) - 1 = ((constantCoeff x : ↥LL.1) : Om l) := by
    push_cast; ring
  rw [h3] at h2
  refine ⟨(GlobalTheory.HWL.SeriesEval.existsUnique_ev l LL x h2).1, fun ev hev a k r => ?_⟩
  have h := (GlobalTheory.HWL.SeriesEval.existsUnique_ev l LL x h2).2 ev hev a k
  have hl : (0 : ℝ) < (l : ℝ) ^ (-((r : ℚ) : ℝ)) :=
    Real.rpow_pos_of_pos (by exact_mod_cast (Fact.out : l.Prime).pos) _
  obtain ⟨m₀, hm⟩ := Metric.tendsto_atTop.1 h _ hl
  refine ⟨m₀, fun m hm' => ?_⟩
  rw [← WithTop.coe_natCast, (NormVal.locPrime_v_normalised l P LL).2.1]
  have := (hm m hm').le
  rw [dist_comm, dist_eq_norm] at this
  exact this
end GlobalTheory.HWL.Ser
