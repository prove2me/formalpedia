-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_exists_rep_e3cdedb553fc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:43:55.685338+00:00
-- url     : https://prove2.me/submissions/29a6c50f-263f-40e5-a367-acdb57d6d4e1

import Mathlib
import Definitions.hex_b0.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsChartLatQCech
import Definitions.hex_39.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenOnFibres
import Definitions.hex_93.hex_cd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PZeroCocycleSection
import Definitions.hex_cc.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChartLatQCech
import Theorems.hex_06.hex_d1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_homog_cmq_a915c8af2514
import Theorems.hex_d8.hex_14.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_aeval_cmq_07debb564a12
import Theorems.hex_b2.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_exists_fracQ_80fb68f133b6
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.ChartLatQCech
set_option linter.unusedSectionVars false
open GenOnFibres ZeroCocycleSection
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω] [CharZero Ω] {y : (Σ k, ι k) → Ω}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ChartLatQCech
theorem _root_.solution {T : Submonoid (MRingOver ℚ ι)} (hT : ∀ t ∈ T, aeval y t ≠ 0) (c : ∀ k, ι k)
    (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) (hcT : ∀ e, cmq c e ∈ T) {s : Ω} {b : K → ℤ}
    (hs : s * ∏ k, y ⟨k, c k⟩ ^ (-b k) ∈ chartRingQ y c) :
    ∃ x ∈ KH.locPart ι (KH.quotPart ℚ (idealOver y ℚ)) T b, val y T x = s := by
  obtain ⟨e, d, F, hF, hd, hv⟩ := exists_fracQ c hc b hs
  refine ⟨LocalizedModule.mk (Ideal.Quotient.mk _ F) ⟨_, hcT e⟩, ?_, ?_⟩
  · refine Submodule.subset_span ⟨_, ⟨_, hcT e⟩, e, homog_cmq c e, ?_, rfl⟩
    refine Submodule.subset_span ⟨F, ⟨fun k => ?_, ?_⟩, rfl⟩
    · have := hd k
      simp only [Pi.add_apply]
      omega
    · have hd' : (fun k => ((b + fun k => (e k : ℤ)) k).toNat) = d := funext fun k => by
        have := hd k
        simp only [Pi.add_apply]
        omega
      rw [hd']
      exact hF
  · rw [val_mk hT, evQ_mk, hv]
    show s * _ / aeval y (cmq c e) = s
    rw [aeval_cmq]
    have : ∏ k, y ⟨k, c k⟩ ^ e k ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (hc k)
    field_simp
end GroundTheory.Heights₂.Heights.HilbertSamuel.ChartLatQCech
