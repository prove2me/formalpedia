-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.IW.coord_data
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:59:25.617548+00:00
-- url     : https://prove2.me/submissions/1d77e5ef-d959-4a3f-8c05-ed666526c585

import Definitions.hex_a6.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfK
import Definitions.hex_cd.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfL
import Definitions.hex_f6.hex_34.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExhaustFStatementPf
import Definitions.hex_06.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfM
import Theorems.hex_49.hex_28.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_idF_mem
import Theorems.hex_19.hex_86.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_rmul_idF
import Theorems.hex_05.hex_f6.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_bchar_ne_zero
import Theorems.hex_26.hex_04.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_etale_transfer
import Theorems.hex_0a.hex_a0.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_lact_one
import Theorems.hex_6c.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_orth_mem_dom


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.IW
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates MeasureTheory Topology Filter
  Metric
open scoped ContDiff ENNReal Matrix
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.IW
theorem _root_.solution (hLU : LUStatement (E := E)) (Xa : ArchInM X) (Fl : FlatM X Xa) (j : Fin Fl.δ)
    (x0 : Frame X.Ψ r) (ho : IsOrth X x0) (b0 : Frame X.Ψ r) (hb0 : b0 ∈ Bor X.Ψ r)
    (hx : Fl.xs j = rmul x0 b0) :
    Fl.w0 x0 ≠ 0 ∧ (∀ k, Fl.s k x0 = 0) ∧
      (fderiv ℂ (fun z => sig X Fl.w0 Fl.s (cpt X x0 z)) 0).det ≠ 0 := by
  have hw0 : X.IsSec Xa.L Fl.w0 := Fl.weightForm_vanishes.1.1.1
  have hs : ∀ k, X.IsSec Xa.L (Fl.s k) := fun k => (Fl.s_van k).1.1.1
  have hx0 := orth_mem_dom X x0 ho
  have hw : Fl.w0 x0 ≠ 0 := by
    intro h
    apply Fl.w0_ne j
    rw [hx, hw0.2.1 x0 hx0 b0 hb0, h, mul_zero]
  have hS : ∀ k, Fl.s k (Fl.xs j) = 0 :=
    (Fl.S_eq (Fl.xs j) (Fl.xs_mem j)).2 ⟨j, 1, X.Γ.one_mem, idF X, idF_mem X, by
      rw [rmul_idF, lact_one]⟩
  refine ⟨hw, fun k => ?_, ?_⟩
  · have h := hS k
    rw [hx, (hs k).2.1 x0 hx0 b0 hb0] at h
    exact (mul_eq_zero.1 h).resolve_left (bchar_ne_zero X hb0 _)
  · exact etale_transfer X hLU hw0 hs (Fl.xs_mem j) (Fl.coord j) X.Γ.one_mem (idF_mem X) ho hb0
      (by rw [rmul_idF, lact_one, hx]) hw
end ReciprocityTheory.ChartRestriction.G.AR.Up.IW
