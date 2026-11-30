-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.IW.avoid_base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T15:51:31.67624+00:00
-- url     : https://prove2.me/submissions/25d6d0fc-dbef-4f38-91f9-7d1b5c8ffa6a

import Definitions.hex_d8.hex_e6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfN
import Definitions.hex_11.hex_b0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfO
import Theorems.hex_b4.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_rmul_rmul
import Theorems.hex_83.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_bmul_mem
import Theorems.hex_e0.hex_33.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_binv_mem
import Theorems.hex_cb.hex_81.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_rmul_binv
import Theorems.hex_c3.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_lact_inv
import Theorems.hex_39.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_V_zero_app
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
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.AR.Up.IW.V_zero_app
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.IW
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates MeasureTheory Topology Filter
  Metric
open scoped ContDiff ENNReal Matrix
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.IW
theorem _root_.solution (Xa : ArchInM X) (Fl : FlatM X Xa) (j j' : Fin Fl.δ) {γ : GL (Fin r) E}
    (hγ : γ ∈ X.Γ) (hne : γ ≠ 1 ∨ j' ≠ j) (x0 b0 : Frame X.Ψ r) (hb0 : b0 ∈ Bor X.Ψ r)
    (hx : Fl.xs j = rmul x0 b0) (x1 b1 : Frame X.Ψ r) (hb1 : b1 ∈ Bor X.Ψ r)
    (hy : lact γ (Fl.xs j') = rmul x1 b1) (ε : ℝ)
    (hball : closedBall (0 : V (nd X)) (2 * ε) ⊆ OmF X x0)
    (hiso : ∀ y ∈ closedBall (0 : V (nd X)) (2 * ε), (∀ k, Fl.s k (cpt X x0 y) = 0) → y = 0)
    (hs1 : ∀ k, Fl.s k x1 = 0) :
    ∀ z ∈ closedBall (0 : V (nd X)) (2 * ε), ∀ b ∈ Bor X.Ψ r, x1 ≠ rmul (cpt X x0 z) b := by
  intro z hz b hb h1
  have hbc : ∀ c ∈ Bor X.Ψ r, bchar Xa.L c ≠ 0 := by
    intro c hc
    simp only [Bor, Set.mem_setOf_eq] at hc
    unfold bchar
    refine Finset.prod_ne_zero_iff.mpr fun τ _ =>
      Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ ?_
    obtain ⟨hd, ht⟩ := hc τ
    have hT : Matrix.BlockTriangular (mat c τ) id := by
      intro a e h
      exact ht a e h
    rw [Matrix.det_of_upperTriangular hT] at hd
    exact (Finset.prod_ne_zero_iff.mp hd) i (Finset.mem_univ _)
  have hzdom : cpt X x0 z ∈ X.dom := hball hz
  have hsz : ∀ k, Fl.s k (cpt X x0 z) = 0 := by
    intro k
    have hv := Fl.s_van k
    simp only [Data.SSgt, Data.SS, Data.IsBddSec, Data.IsSec, Set.mem_setOf_eq] at hv
    have hsec := hv.1.1.1.2.1 (cpt X x0 z) hzdom b hb
    have h0 := hs1 k
    rw [h1, hsec] at h0
    exact (mul_eq_zero.mp h0).resolve_left (hbc b hb)
  have hz0 : z = 0 := hiso z hz hsz
  have hc0 : cpt X x0 0 = x0 := by
    funext τ
    have hm : mat (nmat X 0) τ = 1 := by
      ext a e
      by_cases h : e < a
      · have hne : a ≠ e := ne_of_gt h
        simp only [mat, nmat, Matrix.of_apply, dif_pos h, Matrix.one_apply_ne hne]
        all_goals first | rfl | simp
      · simp only [mat, nmat, Matrix.of_apply, dif_neg h, Matrix.one_apply]
    show mat x0 τ * mat (nmat X 0) τ = x0 τ
    rw [hm, Matrix.mul_one]
    rfl
  have hx0 : rmul (Fl.xs j) (binv X b0) = x0 := by
    rw [hx]
    exact rmul_binv X x0 hb0
  have hcB : bmul X (binv X b0) (bmul X b b1) ∈ Bor X.Ψ r :=
    bmul_mem X (binv_mem X hb0) (bmul_mem X hb hb1)
  have hy' : lact γ (Fl.xs j') = rmul (Fl.xs j) (bmul X (binv X b0) (bmul X b b1)) := by
    rw [hy, h1, hz0, hc0, ← hx0, rmul_rmul X, rmul_rmul X]
  have hj := congrArg (lact γ⁻¹) hy'
  rw [lact_inv] at hj
  have hjj : j = j' := Fl.xs_inj j j' γ⁻¹ (X.Γ.inv_mem hγ) _ hcB hj
  subst hjj
  have hγ1 : γ = 1 := X.Γ_free γ hγ (Fl.xs j) (Fl.xs_mem j) _ hcB hy'
  rcases hne with h | h
  · exact h hγ1
  · exact h rfl
end ReciprocityTheory.ChartRestriction.G.AR.Up.IW
