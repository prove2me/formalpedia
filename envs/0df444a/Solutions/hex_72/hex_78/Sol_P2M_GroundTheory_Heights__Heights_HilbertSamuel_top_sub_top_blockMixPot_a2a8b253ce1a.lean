-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_top_sub_top_blockMixPot_a2a8b253ce1a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:20:14.97141+00:00
-- url     : https://prove2.me/submissions/dd77d179-1a20-4228-938e-d9767cad5443

import Mathlib
import Definitions.hex_41.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockDefectMetricChange
import Definitions.hex_06.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockRealGramComparison
import Definitions.hex_0e.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockComplexGramMetricChange
import Definitions.hex_62.hex_02.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockResolutionMixedIntegral
import Definitions.hex_8e.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsAntisym
import Definitions.hex_eb.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ATeleSt
import Definitions.hex_4d.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterFib
import Definitions.hex_17.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockDefectMetricChange
import Theorems.hex_4e.hex_e5.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_tensor_quotLine_e413caaa4cfb
import Theorems.hex_fa.hex_f2.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_isSmoothHerm_quotLine_1a5762f8aca0
import Theorems.hex_c7.hex_a0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_fam_degZero_block_ba4ba0437100
import Theorems.hex_a2.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ptsIntegral_log_sub_9817f56c0ad2
import Theorems.hex_de.hex_38.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_blockTeleFam_succAbove_eb050c4a5fad
import Theorems.hex_d5.hex_5d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_blockTeleFam_smooth_141780592f41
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
import Theorems.hex_30.hex_fa.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_tele_comp_perm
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory Filter Asymptotics MeasureTheory
noncomputable section
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
theorem _root_.solution (hInt : PtsIntegrableStatement) (I : AllFam) (hI : I.IsFamily)
    {P : Ideal (MRing ι)} {D : ℕ} (hP : IsArithVar P (D + 1)) {A A' C : HermLine ι} (hA : IsSmoothHerm A)
    (hA' : IsSmoothHerm A') (hC : IsSmoothHerm C) (ha : A.a = C.a) (ha' : A'.a = C.a)
    (hv : ∀ z, C.h z = 0 → A.h z = 0) (hv' : ∀ z, C.h z = 0 → A'.h z = 0) :
    I K ι P (D + 1) (fun _ => A') - I K ι P (D + 1) (fun _ => A) = ∑ i ∈ Finset.range (D + 1),
      ptsIntegral P (blockMixPot A A' D i) fun z => Real.log (A'.h z / A.h z) := by
  classical
  have hsymm := (hI K ι).1
  have hadd := (hI K ι).2.1
  have hB₀ := isSmoothHerm_quotLine ha hC hA
  have hB₁ := isSmoothHerm_quotLine ha' hC hA'
  have htel := Finset.sum_range_sub (fun i => I K ι P (D + 1) (blockTeleFam A A' (D + 1) i)) (D + 1)
  have hT0 : blockTeleFam A A' (D + 1) 0 = fun _ => A := by
    funext j
    simp [blockTeleFam]
  have hT1 : blockTeleFam A A' (D + 1) (D + 1) = fun _ => A' := by
    funext j
    simp [blockTeleFam, j.isLt]
  simp only [hT0, hT1] at htel
  rw [← htel]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  have hLs := blockTeleFam_smooth hA hA' D i
  have e1 : I K ι P (D + 1) (blockTeleFam A A' (D + 1) (i + 1)) =
      I K ι P (D + 1) (Fin.snoc (blockTeleFam A A' D i) A') := by
    have h := hsymm _ _ (blockTeleFam A A' (D + 1) (i + 1)) (tele_perm ⟨i, hi⟩) hP
      (blockTeleFam_smooth hA hA' _ _)
    have hv1 : blockTeleFam A A' (D + 1) (i + 1) ⟨i, hi⟩ = A' := by
      simp [blockTeleFam]
    rw [tele_comp_perm, blockTeleFam_succAbove A A' D i hi (i + 1) (Or.inr rfl), hv1] at h
    exact h.symm
  have e0 : I K ι P (D + 1) (blockTeleFam A A' (D + 1) i) =
      I K ι P (D + 1) (Fin.snoc (blockTeleFam A A' D i) A) := by
    have h := hsymm _ _ (blockTeleFam A A' (D + 1) i) (tele_perm ⟨i, hi⟩) hP
      (blockTeleFam_smooth hA hA' _ _)
    have hv0 : blockTeleFam A A' (D + 1) i ⟨i, hi⟩ = A := by
      simp [blockTeleFam]
    rw [tele_comp_perm, blockTeleFam_succAbove A A' D i hi i (Or.inl rfl), hv0] at h
    exact h.symm
  have hpot : pot (blockTeleFam A A' D i) = blockMixPot A A' D i := by
    funext j z
    simp only [pot, blockMixPot, blockTeleFam]
    split_ifs <;> rfl
  rw [e1, e0]
  have q1 : (Fin.snoc (α := fun _ => HermLine ι) (blockTeleFam A A' D i) A') =
      Fin.snoc (α := fun _ => HermLine ι) (blockTeleFam A A' D i) (C.tensor (quotLine C A' ha')) := by
    rw [tensor_quotLine C A' ha' hv']
  have q0 : (Fin.snoc (α := fun _ => HermLine ι) (blockTeleFam A A' D i) A) =
      Fin.snoc (α := fun _ => HermLine ι) (blockTeleFam A A' D i) (C.tensor (quotLine C A ha)) := by
    rw [tensor_quotLine C A ha hv]
  rw [q1, q0]
  rw [hadd _ _ _ _ _ hP hLs hC hB₁, hadd _ _ _ _ _ hP hLs hC hB₀, add_sub_add_left_eq_sub,
    fam_degZero_block I hI hP _ hLs _ hB₁ rfl, fam_degZero_block I hI hP _ hLs _ hB₀ rfl,
    ptsIntegral_log_sub hInt hP _ hLs _ _ hB₀ hB₁ rfl rfl (fun z => Real.log (A'.h z / A.h z)) ?_, hpot]
  intro z hz
  have hA0 := A.pos z hz.1
  have hA'0 := A'.pos z hz.1
  have hC0 := C.pos z hz.1
  show Real.log (A'.h z / A.h z) = Real.log (A'.h z / C.h z) - Real.log (A.h z / C.h z)
  rw [Real.log_div hA'0.ne' hA0.ne', Real.log_div hA'0.ne' hC0.ne', Real.log_div hA0.ne' hC0.ne']
  ring
end GroundTheory.Heights₂.Heights.HilbertSamuel
