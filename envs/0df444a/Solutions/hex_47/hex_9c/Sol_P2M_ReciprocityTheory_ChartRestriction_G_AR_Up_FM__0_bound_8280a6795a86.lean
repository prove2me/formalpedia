-- Prove2me | solution 1 for P2M_ReciprocityTheory_ChartRestriction_G_AR_Up_FM__0_bound_8280a6795a86
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T15:38:51.539164+00:00
-- url     : https://prove2.me/submissions/216103e9-1ffa-497c-bc6a-954fe1d9f1ca

import Definitions.hex_ba.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetMeasStatement
import Definitions.hex_32.hex_39.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_MeasInvStatementPf
import Definitions.hex_c2.hex_94.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FrameMeasStatementPfA
import Theorems.hex_5b.hex_bc.Thm_P2M_ReciprocityTheory_ChartRestriction_G_AR_Up_FM_cont__0_55f500e1d2be

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.FM
open NumberField Matrix MeasureTheory Topology ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FD.FrameDegreeData
  ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.MI
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.FM
theorem _root_.solution {C : Set (Frame X.Ψ r)} (hC : IsCompact C) (hCd : C ⊆ X.dom) :
    ∃ R0 : ℝ, ∀ x ∈ C, ∀ τ a b, ‖β0 X x τ a b‖ ≤ R0 := by
  have hcont : ∀ (τ : X.Ψ) (a b : Fin r), ContinuousOn (fun x => ‖β0 X x τ a b‖) C := by
    intro τ a b
    rw [continuousOn_iff_continuous_restrict]
    have h1 : Continuous fun y : X.dom => ‖β0 X y.1 τ a b‖ :=
      ((continuous_apply b).comp ((continuous_apply a).comp (cont_β0 X τ))).norm
    show Continuous fun x : C => ‖β0 X x.1 τ a b‖
    refine (h1.comp (continuous_inclusion hCd)).congr fun x => ?_
    simp only [Function.comp_apply, Set.coe_inclusion]
  choose R hR using fun (τ : X.Ψ) (a b : Fin r) => hC.bddAbove_image (hcont τ a b)
  refine ⟨∑ τ, ∑ a, ∑ b, max (R τ a b) 0, fun x hx τ a b => ?_⟩
  have h1 : ‖β0 X x τ a b‖ ≤ R τ a b := hR τ a b ⟨x, hx, rfl⟩
  calc ‖β0 X x τ a b‖ ≤ max (R τ a b) 0 := h1.trans (le_max_left _ _)
    _ ≤ ∑ b', max (R τ a b') 0 :=
        Finset.single_le_sum (f := fun b' => max (R τ a b') 0) (fun _ _ => le_max_right _ _)
          (Finset.mem_univ b)
    _ ≤ ∑ a', ∑ b', max (R τ a' b') 0 :=
        Finset.single_le_sum (f := fun a' => ∑ b', max (R τ a' b') 0)
          (fun _ _ => Finset.sum_nonneg fun _ _ => le_max_right _ _) (Finset.mem_univ a)
    _ ≤ ∑ τ', ∑ a', ∑ b', max (R τ' a' b') 0 :=
        Finset.single_le_sum (f := fun τ' => ∑ a', ∑ b', max (R τ' a' b') 0)
          (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => le_max_right _ _)
          (Finset.mem_univ τ)
end ReciprocityTheory.ChartRestriction.G.AR.Up.FM
