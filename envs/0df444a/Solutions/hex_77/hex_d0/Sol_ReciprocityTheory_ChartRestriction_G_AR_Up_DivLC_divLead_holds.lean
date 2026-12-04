-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.DivLC.divLead_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T15:41:59.78917+00:00
-- url     : https://prove2.me/submissions/95cbed35-6738-4bdc-b165-86040db592e2

import Definitions.hex_8c.hex_6e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_DivStatementPfLC
import Definitions.hex_9c.hex_79.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_DivStatementPfLD
import Definitions.hex_5a.hex_6b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_DivStatementPfLE
import Theorems.hex_2e.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_DivLC_coordL
import Theorems.hex_42.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_DivLC_lead_ind
import Theorems.hex_5d.hex_1f.Thm_P2M_ReciprocityTheory_ChartRestriction_G_AR_Up_DivLC_cpt_zero__5071344b4ecc
import Theorems.hex_2b.hex_50.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_DivLA_lower_of_deriv
import Theorems.hex_a0.hex_52.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_DivLA_vanS_int
import Theorems.hex_63.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_DivLC_anal_loc
import Theorems.hex_1d.hex_ea.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_DivLC_s_xs_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.DivLC
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates MeasureTheory Topology Filter
  Asymptotics ReciprocityTheory.ChartRestriction.G.AR.Up
open scoped ContDiff ENNReal Matrix
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.DivLC
theorem _root_.solution : DivLeadStatement (E := E) := by
  intro r X Xa Fl δ t ht hval f hf
  obtain ⟨cc, hcc⟩ := lead_ind X Xa Fl t ht hval f hf (Xa.T - nd X) (Nat.sub_le _ _)
  refine ⟨cc, fun j => ?_⟩
  have hx := Fl.xs_mem j
  have hW := anal_loc X Fl.weightForm_vanishes.1.1.1.1 hx
  have hW0 : Fl.w0 (cpt X (Fl.xs j) 0) ≠ 0 := by rw [cpt_zero']; exact Fl.w0_ne j
  have hS := fun i => anal_loc X (Fl.s_van i).1.1.1.1 hx
  have hS0 : ∀ i, Fl.s i (cpt X (Fl.xs j) 0) = 0 := fun i => by
    rw [cpt_zero']; exact s_xs_zero X Fl j i
  obtain ⟨L, -, hLo⟩ := coordL _ _ hW hW0 hS hS0 (Fl.coord j)
  obtain ⟨c1, hc1, hlow⟩ := DivLA.lower_of_deriv L hLo
  set w := ‖Fl.w0 (cpt X (Fl.xs j) 0)‖ with hwdef
  have hw : 0 < w := norm_pos_iff.2 hW0
  have hWev : ∀ᶠ z in 𝓝 (0 : V (nd X)), w / 2 < ‖Fl.w0 (cpt X (Fl.xs j) z)‖ :=
    hW.continuousAt.norm.eventually (lt_mem_nhds (by linarith))
  have hSlow : ∀ᶠ z in 𝓝 (0 : V (nd X)),
      ((w / 2) ^ 2 * c1 ^ 2) * ‖z‖ ^ 2 ≤ ∑ k, ‖Fl.s k (cpt X (Fl.xs j) z)‖ ^ 2 := by
    filter_upwards [hlow, hWev] with z h1 h2
    have hWz : Fl.w0 (cpt X (Fl.xs j) z) ≠ 0 := by
      intro h; rw [h, norm_zero] at h2; linarith
    have hnorm : ‖(WithLp.toLp 2 fun k => Fl.s k (cpt X (Fl.xs j) z) / Fl.w0 (cpt X (Fl.xs j) z) :
        V (nd X))‖ ^ 2 * ‖Fl.w0 (cpt X (Fl.xs j) z)‖ ^ 2 = ∑ k, ‖Fl.s k (cpt X (Fl.xs j) z)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      have : ‖Fl.w0 (cpt X (Fl.xs j) z)‖ ≠ 0 := norm_ne_zero_iff.2 hWz
      simp only [norm_div, div_pow]
      field_simp
    rw [← hnorm]
    have h3 : c1 * ‖z‖ * (w / 2) ≤
        ‖(WithLp.toLp 2 fun k => Fl.s k (cpt X (Fl.xs j) z) / Fl.w0 (cpt X (Fl.xs j) z) : V (nd X))‖ *
          ‖Fl.w0 (cpt X (Fl.xs j) z)‖ :=
      mul_le_mul h1 h2.le (by positivity) (norm_nonneg _)
    have h4 := pow_le_pow_left₀ (by positivity) h3 2
    calc (w / 2) ^ 2 * c1 ^ 2 * ‖z‖ ^ 2 = (c1 * ‖z‖ * (w / 2)) ^ 2 := by ring
      _ ≤ _ := h4
      _ = _ := by ring
  have hn : 1 ≤ nd X := le_trans (by norm_num) Xa.n_ge
  exact DivLA.vanS_int hn (hcc j) (by positivity) hSlow
end ReciprocityTheory.ChartRestriction.G.AR.Up.DivLC
