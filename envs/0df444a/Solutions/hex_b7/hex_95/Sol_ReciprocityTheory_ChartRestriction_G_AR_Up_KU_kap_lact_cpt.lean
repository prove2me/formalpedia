-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.KU.kap_lact_cpt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T05:12:12.944541+00:00
-- url     : https://prove2.me/submissions/5cb62d4f-03d5-4471-abcf-93dce482859d

import Definitions.hex_61.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_KaUnfoldPfA
import Definitions.hex_eb.hex_23.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExtFStatementPfB
import Definitions.hex_c4.hex_ff.Def_Lemmata_GeneralBFactVariant_Imports
import Definitions.hex_ae.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_KaUnfoldPfB
import Theorems.hex_7e.hex_31.Thm_P2M_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_tl_nM___dc987f14ebf4
import Theorems.hex_ff.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExF_det_unipotentFrame_eq_one
import Theorems.hex_6e.hex_5d.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_Mx_cpt
import Theorems.hex_02.hex_e2.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_Mx_lact
import Theorems.hex_21.hex_b1.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_Yb_mul
import Theorems.hex_34.hex_14.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_Yb_tl_nM


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.KU
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates MeasureTheory Topology Matrix
open scoped ENNReal ComplexOrder
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.KU
theorem _root_.solution (X : Data E r) {x0 : Frame X.Ψ r} (ho : IsOrth X x0) (bb : ℝ) (γ : GL (Fin r) E)
    (z : V (nd X)) :
    kap X x0 bb (lact γ (cpt X x0 z)) =
      ∏ k, dpow (mob (gm X x0 γ ((Fintype.equivFin X.Ψ).symm k))
        (ExF.Zt X z ((Fintype.equivFin X.Ψ).symm k))ᵀ) bb := by
  rw [kap, ← Equiv.prod_comp (Fintype.equivFin X.Ψ).symm]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [Mx_lact X ho, Mx_cpt X ho, Yb_mul _ _ (by rw [tl_nM₂₂, ExF.det_unipotentFrame_eq_one]; exact one_ne_zero), Yb_tl_nM]
end ReciprocityTheory.ChartRestriction.G.AR.Up.KU
