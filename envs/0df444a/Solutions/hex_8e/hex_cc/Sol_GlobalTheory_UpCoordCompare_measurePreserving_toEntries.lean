-- Prove2me | solution 1 for GlobalTheory.UpCoordCompare.measurePreserving_toEntries
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T04:42:23.554647+00:00
-- url     : https://prove2.me/submissions/d978d78f-708c-4abf-9717-f03ba36afb35

import Mathlib
import Definitions.hex_55.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_IsOrth
import Definitions.hex_06.hex_0d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExhaustFStatementPfE
import Definitions.hex_e4.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExtFStatementPfA
import Definitions.hex_ce.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_PoincareCuspForms_ExhaustionFrames
import Definitions.hex_6e.hex_66.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_LeadingBlockLowerEntriesToBlockCoords
import Theorems.hex_aa.hex_6f.Thm_GlobalTheory_UpCoordCompare_measurePreserving_of_triangular
import Theorems.hex_df.hex_67.Thm_GlobalTheory_UpCoordCompare_contDiff_toEntries
import Theorems.hex_75.hex_e7.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExF_nM_diag
import Theorems.hex_55.hex_0b.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExF_nM_upper
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero



set_option autoImplicit false
open GlobalTheory GlobalTheory.UpCoordCompare
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates MeasureTheory
open ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.IndefiniteRowSideFullHecke.ExhaustionFrames
open scoped Matrix ComplexOrder ContDiff
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
namespace GlobalTheory.UpCoordCompare
theorem _root_.solution : MeasurePreserving (toEntries X) volume volume := by
  refine measurePreserving_of_triangular _
    (((contDiff_toEntries X).restrict_scalars ℝ).differentiable (by simp)) (coordEquiv X).bijective
    (fun i => (((Fintype.equivFin (Ent X)).symm i).2.1.1 : ℕ) -
      (((Fintype.equivFin (Ent X)).symm i).2.1.2 : ℕ)) ?_
  intro i z w h
  rw [← nmat_apply_idx X z i, ← nmat_apply_idx X w i]
  simp only [toEntries, coordOf, nFrame_apply]
  generalize (Fintype.equivFin (Ent X)).symm i = e at h ⊢
  obtain ⟨τ, ⟨a, b⟩, hab⟩ := e
  have hab' : (b : ℕ) < a := hab
  have h' : ∀ c d : Fin r, (c : ℕ) - d < (a : ℕ) - b → nmat X z τ c d = nmat X w τ c d := by
    intro c d hcd
    by_cases hl : d < c
    · simp only [nmat, dif_pos hl]
      apply h
      simpa using hcd
    · exact nmat_of_not_lt X _ _ τ hl
  dsimp only
  split_ifs with hW
  · have hs : ∀ y : V (nd X), (∑ c : Fin r, if (c : ℕ) < X.p0 then nmat X y τ a c * nmat X y τ c b else 0)
        - nmat X y τ a b = ∑ c ∈ Finset.univ.erase b,
          if (c : ℕ) < X.p0 then nmat X y τ a c * nmat X y τ c b else 0 := by
      intro y
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b), if_pos hW.2,
        show nmat X y τ b b = 1 from ExF.nM_diag X y τ b]
      ring
    rw [hs, hs]
    refine Finset.sum_congr rfl fun c hc => ?_
    split_ifs with hcp
    · rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hc) with hcb | hcb
      · rw [show nmat X z τ c b = 0 from ExF.nM_upper X z τ hcb,
          show nmat X w τ c b = 0 from ExF.nM_upper X w τ hcb, mul_zero, mul_zero]
      · have hcb' : (b : ℕ) < c := hcb
        rw [h' a c (by omega), h' c b (by omega)]
    · rfl
  · simp
end GlobalTheory.UpCoordCompare
