-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.Num.numRun_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:20:53.675926+00:00
-- url     : https://prove2.me/submissions/6ccd34ba-a196-424d-9bb7-587e54db91df

import Definitions.hex_62.hex_57.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_NonvanishingSectionCondition
import Definitions.hex_2c.hex_eb.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_PolyConstantLeZBasePowFour
import Definitions.hex_1b.hex_37.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_FourthHypothesisOfParams
import Theorems.hex_4b.hex_a2.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_setCn_of
import Theorems.hex_f1.hex_16.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_fourth_hypothesis_of_params
import Theorems.hex_72.hex_37.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_lk_bounds
import Theorems.hex_79.hex_bf.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_poly_of
import Theorems.hex_04.hex_f5.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_RunN_run_isSecondWeight
import Theorems.hex_f0.hex_4b.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_growth_at_one_eq_zBase
import Theorems.hex_ad.hex_4a.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_third_hypothesis_of_params


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.MainNotions.Gaps.EtaleWeightGaps.Num
variable {D : D7} {L : SizeData₂ D} {P : ParameterChoice' D L}
variable (T : ParamsT D L P) (S : SizesAt L) (hZ : 10 ^ 60 ≤ zBase L)
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps.Num
theorem _root_.solution (hCnW : P.CnW = 10) (hg : ∀ i, Real.log (D.host.g i) ≤ 9 * L.sc.L + 1) (hx : (10 : ℝ) ^ 60 ≤ L.sc.x)
    (e : 𝓞 D.host.E ≃+* D.what₂.O) (Sg : ∀ j, WeightFamilies.Wt D j → Prop) (τ0 : D.what₂.Tau) :
    Inh.NumRun L (Inh.provS D D.host.E e Sg) Kc0 (NonvanishingSectionCondition T) 1 2 1 1 T.CP T.eP 2 L.Ct 0 (1 / 2) (1 / 2) 0
      (WeightFamilies.PPv D L 1 1 * (1 + Real.log (runOf T S hZ).ka.size))
      (runOf T S hZ).ka (runOf T S hZ).wL (runOf T S hZ).wF T.TO T.nP T.nWn (h0R T) τ0 where
  parA := parA_of P S hg hx
  setC := setCn_of T S hZ _ (opo_of P e Sg) (domAt_of P T S hCnW hg hx)
  h3 := third_hypothesis_of_params T S hZ
  h4 := fourth_hypothesis_of_params T S hZ
  g2 := ⟨(runOf T S hZ).w2, (runOf T S hZ).run_isSecondWeight⟩
  Tx := T.TO_poly
  poly := poly_of T S hZ _ (obound_of P e Sg)
  page := le_rfl
  pd := by
    rw [growth_at_one_eq_zBase]
    have := (lk_bounds T S hZ).1
    have hZ0 : (0 : ℝ) ≤ zBase L := le_trans (by positivity) hZ
    exact mul_nonneg hZ0 (by linarith)
end Formalism.MainNotions.Gaps.EtaleWeightGaps.Num
