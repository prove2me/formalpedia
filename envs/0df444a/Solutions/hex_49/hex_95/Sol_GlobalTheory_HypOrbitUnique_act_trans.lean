-- Prove2me | solution 1 for GlobalTheory.HypOrbitUnique.act_trans
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T08:22:56.208719+00:00
-- url     : https://prove2.me/submissions/41d1cb73-da20-4621-90f9-77aae78150ed

import Mathlib
import Definitions.hex_b4.hex_24.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_HaarUniq
import Definitions.hex_76.hex_75.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_ConstTop
import Definitions.hex_c6.hex_f2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_OrbitPushCut
import Definitions.hex_a8.hex_fb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_OrbitPushI
import Definitions.hex_e0.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HyperboloidInvariantMeasureOrbitRepresentation
import Theorems.hex_89.hex_d8.Thm_GlobalTheory_HypOrbitUnique_opVec_wI
import Theorems.hex_ef.hex_a2.Thm_GlobalTheory_HypOrbitUnique_opVec_inWb
import Theorems.hex_e6.hex_1b.Thm_GlobalTheory_HypOrbitUnique_opCo_opVec
import Theorems.hex_ae.hex_18.Thm_GlobalTheory_HypOrbitUnique_act_pt
import Theorems.hex_37.hex_ec.Thm_PI_RhsWLim_W_herm_wb
import Theorems.hex_80.hex_21.Thm_PI_RhsWLim_W_hypS_iff
import Theorems.hex_c7.hex_1a.Thm_PI_RhsWLim_W_qf_eq
import Theorems.hex_b2.hex_82.Thm_PI_RhsWLim_W_transW


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Matrix
open scoped ENNReal
open GlobalTheory GlobalTheory.HypOrbitUnique
open PI.RhsWLim PI.RhsWLim.W PI.RhsWLim.W.HU PI.RhsWLim.W.MB
variable {k r : ℕ}
namespace GlobalTheory.HypOrbitUnique
theorem _root_.solution {T' : ℝ} (hT : 0 < T') {x : (Fin k → ℂ) × ℂ} (hx : x ∈ hypS k T') :
    ∃ g : Gp k r, act g (pt k T') = x := by
  have hTz : Tz k r (opVec k r x) = T' := by
    unfold Tz
    rw [herm_wb _ _ (opVec_inWb x)]
    have e : wbPart k r (opVec k r x) = toW k x := funext fun m => opVec_wI x m
    rw [e]
    unfold herm
    rw [← qf_eq, Complex.ofReal_re, (hypS_iff T' x).1 hx, neg_neg]
  obtain ⟨p, hp, hpz⟩ := transW k r (opVec k r x) (opVec_inWb x) (hTz ▸ hT)
  rw [hTz] at hpz
  refine ⟨⟨p, hp⟩, (act_pt T' _).trans ?_⟩
  show opCo k r (p *ᵥ ((Real.sqrt T' : ℂ) • wLast k r)) = x
  rw [hpz, opCo_opVec]
end GlobalTheory.HypOrbitUnique
