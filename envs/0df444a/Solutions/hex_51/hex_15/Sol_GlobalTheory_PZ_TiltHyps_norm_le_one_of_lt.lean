-- Prove2me | solution 1 for GlobalTheory.PZ.TiltHyps.norm_le_one_of_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:24:27.136613+00:00
-- url     : https://prove2.me/submissions/0bf38618-d772-4f8a-a5ef-a353dfba3696

import Mathlib
import Definitions.hex_31.hex_4a.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ColmezLT
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
import Definitions.hex_20.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKerPowDvd
import Definitions.hex_f8.hex_36.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NormLeOneOfMemOL
import Definitions.hex_76.hex_e9.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NDLocF
import Definitions.hex_fc.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LubinTateEndomorphismUniqueStatement
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_4e.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLeOneOfLt
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.PZ GlobalTheory.AinfK GroundTheory.LocalField.FormalGroup GlobalTheory.AcrisK GlobalTheory.Prism
open GlobalTheory GlobalTheory.PZ GlobalTheory.PZ.TiltHyps
namespace GlobalTheory.PZ.TiltHyps
theorem _root_.solution {l : ℕ} [Fact l.Prime] {c w : ℂ_[l]} {q : ℕ} (hq : 2 ≤ q) (hc : ‖c‖ ≤ 1)
    (h : ‖c * w + w ^ q‖ ≤ 1) : ‖w‖ ≤ 1 := by
  by_contra hw
  push_neg at hw
  have e : w ^ q = (c * w + w ^ q) + (-(c * w)) := by ring
  have h1 : ‖w ^ q‖ ≤ max ‖c * w + w ^ q‖ ‖-(c * w)‖ := by
    have := IsUltrametricDist.norm_add_le_max (c * w + w ^ q) (-(c * w))
    rwa [← e] at this
  have h2 : ‖-(c * w)‖ ≤ ‖w‖ := by
    rw [norm_neg, norm_mul]; nlinarith [norm_nonneg w, norm_nonneg c]
  have h3 : ‖w‖ ^ 2 ≤ ‖w‖ ^ q := pow_le_pow_right₀ hw.le hq
  rw [norm_pow] at h1
  have h4 : ‖w‖ ^ q ≤ ‖w‖ := h1.trans (max_le (h.trans hw.le) h2)
  nlinarith
end GlobalTheory.PZ.TiltHyps
