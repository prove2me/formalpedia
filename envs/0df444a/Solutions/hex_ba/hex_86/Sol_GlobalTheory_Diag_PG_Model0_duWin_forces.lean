-- Prove2me | solution 1 for GlobalTheory.Diag.PG.Model0.duWin_forces
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:58:23.040099+00:00
-- url     : https://prove2.me/submissions/4c335f15-4149-48f8-bc10-87328d4b90bb

import Mathlib
import Definitions.hex_b8.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ToGlob0
import Definitions.hex_86.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_CosetExpUnique
import Definitions.hex_e7.hex_7d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowGat
import Definitions.hex_8d.hex_af.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowW
import Definitions.hex_bc.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyRecordOfLocStage
import Definitions.hex_5b.hex_58.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsRecordOverChoices
import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Definitions.hex_e7.hex_7d.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_FourMulQLeCondN
import Definitions.hex_79.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GlobalRowsOfSizeParameters
import Theorems.hex_26.hex_ab.Thm_GlobalTheory_Diag_PG_Model0_scale_pos
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_8b.hex_7e.Thm_GlobalTheory_FormTies_ProductsShort_mem
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Diag GlobalTheory.Diag.PG GlobalTheory.Diag.PG.Model0
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
namespace GlobalTheory.Diag.PG.Model0
theorem _root_.solution {D : D7} {C0 : ℝ} (h : DuWin D C0) (h0 : C0 ≠ 0) : 1 ≤ C0 ∧ ∀ u, D.duS u ≠ 0 := by
  obtain ⟨a, b⟩ := h D.u₀
  have hp := scale_pos D D.u₀
  have hd : (0 : ℝ) ≤ D.duS D.u₀ := Nat.cast_nonneg _
  have hC : 0 < C0 := by
    rcases lt_or_gt_of_ne h0 with hc | hc
    · nlinarith
    · exact hc
  refine ⟨?_, fun u hu => ?_⟩
  · rw [div_le_iff₀ hC] at a
    by_contra hc
    have h1 : C0 < 1 := not_le.1 hc
    have h2 : (D.duS D.u₀ : ℝ) * C0 ≤ (D.mem D.u₀).A.GamP ^ (-2 : ℤ) * D.what₂.Dstar * C0 * C0 :=
      mul_le_mul_of_nonneg_right b hC.le
    have h3 : C0 * C0 < 1 := by nlinarith
    nlinarith
  · have a := (h u).1
    rw [hu, Nat.cast_zero] at a
    exact absurd a (not_le.2 (div_pos (scale_pos D u) hC))
end GlobalTheory.Diag.PG.Model0
