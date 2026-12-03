-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.KU.sum_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T05:27:54.782419+00:00
-- url     : https://prove2.me/submissions/a2e950c2-0103-4478-bf30-b64add11b0ab

import Definitions.hex_61.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_KaUnfoldPfA
import Definitions.hex_eb.hex_23.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExtFStatementPfB
import Definitions.hex_c4.hex_ff.Def_Lemmata_GeneralBFactVariant_Imports
import Definitions.hex_ae.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_KaUnfoldPfB
import Theorems.hex_5f.hex_27.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_rho_inj
import Theorems.hex_be.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_disc
import Theorems.hex_d8.hex_6e.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_upq_range
import Theorems.hex_b7.hex_95.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_kap_lact_cpt
import Theorems.hex_ed.hex_a4.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_Zof_vpt
import Theorems.hex_a8.hex_b0.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_posDef_Zt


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
theorem _root_.solution (hSB : SumBoundStatement) (X : Data E r) {x0 : Frame X.Ψ r} (ho : IsOrth X x0)
    (hPD : PropDisc X) (bb : ℝ) (hbb : 4 * (X.Ψ.card : ℝ) * (r : ℝ) ^ 2 < bb) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ z ∈ OmF X x0,
      ∑' γ : X.Γ, ENNReal.ofReal (kap X x0 bb (lact γ.1 (cpt X x0 z))) ≤ C := by
  have hs : 2 * (Fintype.card X.Ψ : ℝ) * (((r - X.p0 + X.p0 : ℕ)) : ℝ) ^ 2 < bb := by
    have e : r - X.p0 + X.p0 = r := by have := X.p0_le; omega
    rw [e, Fintype.card_coe]
    have : 0 ≤ (X.Ψ.card : ℝ) * (r : ℝ) ^ 2 := by positivity
    nlinarith
  have hdisc := disc X ho hPD
  obtain ⟨C, hC, hCb⟩ := hSB (Fintype.card X.Ψ) (r - X.p0) X.p0 bb hs _ hdisc (upq_range X ho)
  refine ⟨C, hC, fun z hz => ?_⟩
  have hv : vpt X z ∈ Dset (Fintype.card X.Ψ) (r - X.p0) X.p0 := fun k => by
    rw [Zof_vpt]; exact posDef_Zt X ho hz _
  refine le_trans (le_of_eq ?_) (hCb _ hv)
  rw [← (MonoidHom.ofInjective (rho_inj X ho)).toEquiv.tsum_eq]
  refine tsum_congr fun γ => ?_
  congr 1
  rw [kap_lact_cpt X ho]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [Zof_vpt]
  rfl
end ReciprocityTheory.ChartRestriction.G.AR.Up.KU
