-- Prove2me | solution 1 for WlocSk.HM.uwb_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:54:07.916027+00:00
-- url     : https://prove2.me/submissions/fe4f9c53-4b75-4089-acda-236d5313eeb3

import Definitions.hex_a8.hex_12.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_InstLocallyCompactSpace
import Definitions.hex_4a.hex_56.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_NotMidCases
import Theorems.hex_fc.hex_ac.Thm_WlocSk_HM_emb_mem
import Theorems.hex_09.hex_78.Thm_WlocSk_HM_not_mid_e
import Theorems.hex_54.hex_6d.Thm_WlocSk_HM_not_mid_es
import Theorems.hex_f4.hex_c0.Thm_WlocSk_HM_uwb_eq_emb
import Theorems.hex_ba.hex_05.Thm_WlocSk_HM_emb_fix
import Theorems.hex_7e.hex_fd.Thm_Formalism_FourierDecayAlt_P_B2x3_emb_fix
import Theorems.hex_90.hex_73.Thm_Formalism_FourierDecayAlt_P_B2x3_emb_mem
import Theorems.hex_63.hex_27.Thm_Formalism_FourierDecayAlt_P_B2x3_not_mid_e
import Theorems.hex_10.hex_ac.Thm_Formalism_FourierDecayAlt_P_B2x3_not_mid_es
import Theorems.hex_c2.hex_cf.Thm_Formalism_FourierDecayAlt_P_B2x3_uwb_eq_emb
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm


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
theorem _root_.solution (g : Mx k r) : g ∈ UWb k r ↔ ∃ a, aᴴ * Hb k * a = Hb k ∧ embWb k r a = g := by
  constructor
  · intro hg
    have h := uwb_eq_emb hg
    refine ⟨_, ?_, h.symm⟩
    rw [← emb_mem (r := r), ← h]
    exact hg.1
  · rintro ⟨a, ha, rfl⟩
    exact ⟨(emb_mem a).mpr ha, fun b => ⟨emb_fix a _ (not_mid_e b), emb_fix a _ (not_mid_es b)⟩⟩
end WlocSk.HM
