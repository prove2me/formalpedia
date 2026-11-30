-- Prove2me | solution 1 for WlocSk.HM.compactW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:07:20.730271+00:00
-- url     : https://prove2.me/submissions/64f376dc-f03f-4649-acf8-2c2d2696668e

import Definitions.hex_a8.hex_12.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_InstLocallyCompactSpace
import Definitions.hex_4a.hex_56.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_NotMidCases
import Theorems.hex_b9.hex_3b.Thm_WlocSk_HM_uw_clsub
import Theorems.hex_ca.hex_90.Thm_WlocSk_HM_emb_linv
import Theorems.hex_9d.hex_01.Thm_WlocSk_HM_uwb_iff
import Theorems.hex_cf.hex_3e.Thm_WlocSk_HM_emb_cont
import Theorems.hex_36.hex_ee.Thm_WlocSk_HM_col_bound
import Theorems.hex_06.hex_fa.Thm_WlocSk_HM_Em_EmT_mulVec
import Theorems.hex_73.hex_ef.Thm_WlocSk_HM_herm_wb
import Theorems.hex_f6.hex_cf.Thm_Formalism_FourierDecayAlt_P_B2x3_Em_EmT_mulVec
import Theorems.hex_0b.hex_6e.Thm_Formalism_FourierDecayAlt_P_B2x3_col_bound
import Theorems.hex_c8.hex_c5.Thm_Formalism_FourierDecayAlt_P_B2x3_emb_cont
import Theorems.hex_20.hex_78.Thm_Formalism_FourierDecayAlt_P_B2x3_emb_linv
import Theorems.hex_5a.hex_9a.Thm_Formalism_FourierDecayAlt_P_B2x3_herm_wb
import Theorems.hex_4e.hex_d1.Thm_Formalism_FourierDecayAlt_P_B2x3_uwb_iff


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
theorem _root_.solution (z : Fin (2 * r + k + 1) → ℂ) (hz : inWb k r z) (hT : 0 < Tz k r z) :
    IsCompact (UWset k r z : Set (Mx k r)) := by
  set zb := (Em k r)ᵀ *ᵥ z with hzb
  have hT' : (star zb ⬝ᵥ (Hb k *ᵥ zb)).re < 0 := by
    rw [hzb, ← herm_wb z hz]
    unfold Tz at hT
    linarith
  obtain ⟨R, hR⟩ := col_bound zb hT'
  have hK0 : IsCompact (Set.pi Set.univ fun _ : Fin (k + 1) => Set.pi Set.univ fun _ : Fin (k + 1) =>
      Metric.closedBall (0 : ℂ) R) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hK := hK0.image (emb_cont (k := k) (r := r))
  refine IsCompact.of_isClosed_subset hK (uw_clsub z).closed ?_
  intro g hg
  obtain ⟨a, ha, hag⟩ := (uwb_iff g).mp ⟨hg.1, hg.2.1⟩
  have hfix : a *ᵥ zb = zb := by
    have e : a = (Em k r)ᵀ * g * Em k r := by rw [← hag, emb_linv]
    rw [e, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hzb, Em_EmT_mulVec z hz, hg.2.2]
  refine ⟨a, ?_, hag⟩
  intro i _ j _
  rw [mem_closedBall_zero_iff]
  exact hR a ha hfix i j
end WlocSk.HM
