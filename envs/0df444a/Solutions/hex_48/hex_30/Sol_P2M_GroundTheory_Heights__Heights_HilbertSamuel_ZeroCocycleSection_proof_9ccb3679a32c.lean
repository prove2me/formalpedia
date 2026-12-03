-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_proof_9ccb3679a32c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T08:11:34.806057+00:00
-- url     : https://prove2.me/submissions/1c591625-910b-49f8-8330-0daaac4ab7b0

import Mathlib
import Definitions.hex_70.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsZeroCocycleSection
import Definitions.hex_93.hex_cd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PZeroCocycleSection
import Theorems.hex_85.hex_33.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_mem_chartRingZ_of_isRep_abafe821890f
import Theorems.hex_75.hex_c8.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_eq_chartCell_0e11c7255772
import Theorems.hex_2d.hex_b2.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_exists_isRep_25befb31c260
import Theorems.hex_a9.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_val_chart_eq_ac4d28e5f3c5
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_4b.hex_59.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_IsRep_unique_132ff10800f9
import Theorems.hex_64.hex_61.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_cellChart_mem_d182b281da33
import Theorems.hex_05.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_secCoch_spec_572b5ff79899
import Theorems.hex_a0.hex_e9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_subsingleton_loc_1a24d5a091bb
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open ZeroCocycleSection GenOnFibres
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace ZeroCocycleSection
theorem _root_.solution : ZeroCocycleSection.Statement := by
  intro K _ _ ι _ _ Ω _ y a v hv
  classical
  obtain ⟨hv1, hv2⟩ := hv
  have hloc : ∀ J : KH.Cell K ι 0,
      v J ∈ KH.locPart ι (KH.quotPart ℤ (idealOver y ℤ)) (KH.cellMon ℤ J.1) a :=
    fun J => hv1 J (Set.mem_univ _)
  have hz : KH.cechD ℤ ι _ 0 v = 0 := hv2
  by_cases hex : ∃ c : ∀ k, ι k, ∀ k, y ⟨k, c k⟩ ≠ 0
  · obtain ⟨c0, hc0⟩ := hex
    obtain ⟨s, hs⟩ := exists_isRep hc0 (hloc (chartCell c0))
    have hmem : s ∈ chartLat y a 1 := by
      intro c hc
      obtain ⟨t, ht⟩ := exists_isRep hc (hloc (chartCell c))
      rw [val_chart_eq hz hloc hc0 hc hs ht]
      simp only [Nat.cast_one, one_mul]
      exact mem_chartRingZ_of_isRep hc ht
    refine ⟨s, hmem, funext fun J => ?_⟩
    by_cases hJ : ∀ k, y ⟨k, cellChart J k⟩ ≠ 0
    · have eJ := eq_chartCell (cellChart_mem J)
      have h1 := secCoch_spec (S := ℤ) hmem J hJ
      obtain ⟨t, ht⟩ := exists_isRep hJ (hloc (chartCell (cellChart J)))
      have hst := val_chart_eq hz hloc hc0 hJ hs ht
      rw [← hst, ← eJ] at ht
      exact h1.unique ht
    · push Not at hJ
      obtain ⟨k, h0⟩ := hJ
      have := subsingleton_loc (S := ℤ) (y := y) (cellChart_mem J k) h0
      exact Subsingleton.elim _ _
  · refine ⟨0, zero_mem _, funext fun J => ?_⟩
    push Not at hex
    obtain ⟨k, h0⟩ := hex (cellChart J)
    have := subsingleton_loc (S := ℤ) (y := y) (cellChart_mem J k) h0
    exact Subsingleton.elim _ _
end ZeroCocycleSection
end GroundTheory.Heights₂.Heights.HilbertSamuel
