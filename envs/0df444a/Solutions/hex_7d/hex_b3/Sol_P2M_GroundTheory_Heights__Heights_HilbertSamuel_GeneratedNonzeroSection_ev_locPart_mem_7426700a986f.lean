-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedNonzeroSection_ev_locPart_mem_7426700a986f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:56:58.504169+00:00
-- url     : https://prove2.me/submissions/15c4d49c-d2f7-492b-b8d3-d84f37b8d4cd

import Mathlib
import Definitions.hex_c1.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGeneratedNonzeroSection
import Definitions.hex_39.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenOnFibres
import Definitions.hex_fd.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGeneratedNonzeroSection
import Theorems.hex_b9.hex_3c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedNonzeroSection_evQ_quotPart_mem_0aeee9e75ce1
import Theorems.hex_77.hex_d0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedNonzeroSection_mem_cellMon_chart_6965f9676455
import Theorems.hex_d2.hex_78.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedNonzeroSection_homog_prod_X_a793f7ec355e
import Theorems.hex_a3.hex_db.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedNonzeroSection_prod_X_ne_zero_71b2974ef96e
import Theorems.hex_42.hex_47.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedNonzeroSection_eq_of_homog_93ad16ee37c5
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.GeneratedNonzeroSection
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type} [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
variable {Ω : Type} [Field Ω] [CharZero Ω] (y : (Σ k, ι k) → Ω)
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.GeneratedNonzeroSection
theorem _root_.solution (c : ∀ k, ι k) (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) {n : K → ℤ}
    {x : LocalizedModule (KH.cellMon ℚ (chartCell c).1) (MRingOver ℚ ι ⧸ KH.genIdeal y)}
    (hx : x ∈ KH.locPart ι (KH.quotPart ℚ (KH.genIdeal y)) (KH.cellMon ℚ (chartCell c).1) n) :
    evHom y _ (nonzeroOn_chart y hc) x * ∏ k, y ⟨k, c k⟩ ^ (-n k) ∈ ratChart y c := by
  let L := LinearMap.mulRight ℚ (∏ k, y ⟨k, c k⟩ ^ (-n k)) ∘ₗ evLin y _ (nonzeroOn_chart y hc)
  have hle : KH.locPart ι (KH.quotPart ℚ (KH.genIdeal y)) (KH.cellMon ℚ (chartCell c).1) n ≤
      (ratChart y c).comap L := by
    unfold KH.locPart
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨m, t, a, ht, hm, rfl⟩
    change evHom y _ (nonzeroOn_chart y hc) (LocalizedModule.mk m t) * ∏ k, y ⟨k, c k⟩ ^ (-n k) ∈ ratChart y c
    rw [evHom_mk]
    obtain ⟨e, he⟩ := mem_cellMon_chart t.2
    have hea : a = e := eq_of_homog ht (by rw [he]; exact homog_prod_X c e) (by rw [he]; exact prod_X_ne_zero c e)
    have hval : aeval y (t : MRingOver ℚ ι) = ∏ k, y ⟨k, c k⟩ ^ a k := by
      rw [he, hea]; simp [map_prod]
    have key : evQ y m / aeval y (t : MRingOver ℚ ι) * ∏ k, y ⟨k, c k⟩ ^ (-n k) =
        evQ y m * ∏ k, y ⟨k, c k⟩ ^ (-(n + fun k => (a k : ℤ)) k) := by
      rw [hval, div_mul_eq_mul_div, mul_div_assoc]
      congr 1
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun k _ => ?_
      show _ = y ⟨k, c k⟩ ^ (-(n k + (a k : ℤ)))
      rw [neg_add, zpow_add₀ (hc k), zpow_neg _ (a k : ℤ), zpow_natCast, div_eq_mul_inv]
    rw [key]
    exact evQ_quotPart_mem y c hm
  exact hle hx
end GroundTheory.Heights₂.Heights.HilbertSamuel.GeneratedNonzeroSection
