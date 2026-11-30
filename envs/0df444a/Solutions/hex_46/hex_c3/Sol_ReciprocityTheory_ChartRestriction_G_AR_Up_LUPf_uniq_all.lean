-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.LUPf.uniq_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T03:30:12.166204+00:00
-- url     : https://prove2.me/submissions/e37e0e3c-720f-48b6-b23e-012d6840b8db

import Definitions.hex_94.hex_bd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LUStatementPfA
import Definitions.hex_e4.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExtFStatementPfA
import Definitions.hex_ad.hex_94.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_LminorSubmatrixCastSucc
import Definitions.hex_96.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LUStatementPfB
import Theorems.hex_75.hex_79.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_LUPf_LowU_inv
import Theorems.hex_16.hex_1b.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_LUPf_nmat_lowU
import Theorems.hex_fd.hex_1e.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_LUPf_Mx_rmul
import Theorems.hex_8f.hex_1b.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_LUPf_nmat_zF
import Theorems.hex_0a.hex_41.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_upper_iff
import Theorems.hex_f1.hex_9e.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_LUPf_Lm_unique
import Theorems.hex_a2.hex_b9.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_LUPf_lminor_nb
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.LUPf
open Matrix NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates ReciprocityTheory.ChartRestriction.G.AR.Up.ExtFPf
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r) (x0 : Frame X.Ψ r)
variable {X x0}
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.LUPf
theorem _root_.solution (hx0 : IsOrth X x0) {z : V (nd X)} {b : Frame X.Ψ r} (hb : b ∈ Bor X.Ψ r) :
    DeltaF X x0 (rmul (cpt X x0 z) b) ≠ 0 ∧ zF X x0 (rmul (cpt X x0 z) b) = z ∧
      bF X x0 (rmul (cpt X x0 z) b) = b := by
  have hdet : ∀ τ, IsUnit (mat (nmat X z) τ).det := fun τ => by
    rw [(nmat_lowU X z τ).det]
    exact isUnit_one
  have key : ∀ τ, Lm (Mx X x0 (rmul (cpt X x0 z) b) τ) = (mat (nmat X z) τ)⁻¹ ∧
      ∀ k, lminor (Mx X x0 (rmul (cpt X x0 z) b) τ) k ≠ 0 := by
    intro τ
    have hN := nmat_lowU X z τ
    have hB : (mat b τ).BlockTriangular id := (ExtFPf.upper_iff X b τ).mp (hb τ).2
    have hdiag : ∀ i, mat b τ i i ≠ 0 := by
      intro i h0
      apply (hb τ).1
      rw [Matrix.det_of_upperTriangular hB]
      exact Finset.prod_eq_zero (Finset.mem_univ i) h0
    rw [Mx_rmul hx0 z b τ]
    have hmin : ∀ k, lminor (mat (nmat X z) τ * mat b τ) k ≠ 0 := by
      intro k
      rw [lminor_nb _ _ hN.1 hN.2 hB k]
      exact Finset.prod_ne_zero_iff.mpr fun j _ => hdiag _
    refine ⟨?_, hmin⟩
    symm
    apply Lm_unique _ _ hmin hN.inv.1 hN.inv.2
    intro i j hji
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (hdet τ), Matrix.one_mul]
    exact hB hji
  refine ⟨?_, ?_, ?_⟩
  · unfold DeltaF
    exact Finset.prod_ne_zero_iff.mpr fun τ _ => Finset.prod_ne_zero_iff.mpr fun k _ => (key τ).2 k
  · have hn : nF X x0 (rmul (cpt X x0 z) b) = nmat X z := by
      funext τ
      show ((Lm (Mx X x0 (rmul (cpt X x0 z) b) τ))⁻¹ : Matrix (Fin r) (Fin r) ℂ) = mat (nmat X z) τ
      rw [(key τ).1, Matrix.nonsing_inv_nonsing_inv _ (hdet τ)]
    have h2 := nmat_zF (X := X) (x0 := x0) (rmul (cpt X x0 z) b)
    rw [hn] at h2
    ext k
    have heta : (⟨((Fintype.equivFin (Ent X)).symm k).1, ⟨(((Fintype.equivFin (Ent X)).symm k).2.1.1,
        ((Fintype.equivFin (Ent X)).symm k).2.1.2), ((Fintype.equivFin (Ent X)).symm k).2.2⟩⟩ : Ent X) =
        (Fintype.equivFin (Ent X)).symm k := rfl
    have h3 := congrFun (congrFun (congrFun h2 ((Fintype.equivFin (Ent X)).symm k).1)
      ((Fintype.equivFin (Ent X)).symm k).2.1.1) ((Fintype.equivFin (Ent X)).symm k).2.1.2
    simp only [nmat, dif_pos ((Fintype.equivFin (Ent X)).symm k).2.2, heta] at h3
    have h4 : (Fintype.equivFin (Ent X)) ((Fintype.equivFin (Ent X)).symm k) = k :=
      Equiv.apply_symm_apply _ _
    rwa [h4] at h3
  · funext τ
    show Lm (Mx X x0 (rmul (cpt X x0 z) b) τ) * Mx X x0 (rmul (cpt X x0 z) b) τ = mat b τ
    rw [(key τ).1, Mx_rmul hx0 z b τ, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (hdet τ), Matrix.one_mul]
end ReciprocityTheory.ChartRestriction.G.AR.Up.LUPf
