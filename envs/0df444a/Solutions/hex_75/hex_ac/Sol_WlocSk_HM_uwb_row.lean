-- Prove2me | solution 1 for WlocSk.HM.uwb_row
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:40:10.692121+00:00
-- url     : https://prove2.me/submissions/28bf0cf7-2411-40a1-9751-a999b630ded1

import Definitions.hex_a8.hex_12.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_InstLocallyCompactSpace
import Definitions.hex_4a.hex_56.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_NotMidCases
import Theorems.hex_1d.hex_95.Thm_WlocSk_HM_mulVec_bvec
import Theorems.hex_14.hex_f2.Thm_WlocSk_HM_bvec_apply
import Theorems.hex_5b.hex_64.Thm_WlocSk_HM_hpk_e
import Theorems.hex_44.hex_b3.Thm_WlocSk_HM_hpk_es
import Theorems.hex_e2.hex_ca.Thm_WlocSk_HM_not_mid_cases
import Theorems.hex_af.hex_a3.Thm_WlocSk_HM_fix_dual
import Theorems.hex_56.hex_c2.Thm_Formalism_FourierDecayAlt_P_B2x3_bvec_apply
import Theorems.hex_e4.hex_be.Thm_Formalism_FourierDecayAlt_P_B2x3_fix_dual
import Theorems.hex_e1.hex_6c.Thm_Formalism_FourierDecayAlt_P_B2x3_hpk_e
import Theorems.hex_45.hex_e5.Thm_Formalism_FourierDecayAlt_P_B2x3_hpk_es
import Theorems.hex_1a.hex_8d.Thm_Formalism_FourierDecayAlt_P_B2x3_mulVec_bvec
import Theorems.hex_b3.hex_2a.Thm_Formalism_FourierDecayAlt_P_B2x3_not_mid_cases
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_24.hex_17.Thm_Formalism_QuantumDeterminants_BruhatBigCell_mulVec_bvec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Topology
open scoped ComplexConjugate ENNReal NNReal
open WlocSk WlocSk.HM
open Formalism.QuantumDeterminants Formalism.MainNotions.S
variable {k r : ℕ}
namespace WlocSk.HM
theorem _root_.solution {g : Mx k r} (hg : g ∈ UWb k r) (i l : Fin (2 * r + k + 1)) (hi : ¬ mid k r i) :
    g i l = if i = l then 1 else 0 := by
  have key : ∀ j : Fin (2 * r + k + 1), gᴴ *ᵥ bvec j = bvec j → g j l = if j = l then 1 else 0 := by
    intro j hj
    have h := congrFun hj l
    rw [mulVec_bvec, bvec_apply, Matrix.conjTranspose_apply] at h
    have h2 := congrArg star h
    rw [star_star] at h2
    rw [h2]
    by_cases e : l = j
    · rw [if_pos e, if_pos e.symm, star_one]
    · rw [if_neg e, if_neg (fun e' => e e'.symm), star_zero]
  obtain ⟨a, rfl | rfl⟩ := not_mid_cases i hi
  · apply key
    have := fix_dual hg.1 (hg.2 a).2
    rwa [hpk_es] at this
  · apply key
    have := fix_dual hg.1 (hg.2 a).1
    rwa [hpk_e] at this
end WlocSk.HM
