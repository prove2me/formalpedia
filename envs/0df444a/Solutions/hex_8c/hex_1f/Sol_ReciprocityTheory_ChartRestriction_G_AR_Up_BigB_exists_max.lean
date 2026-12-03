-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.BigB.exists_max
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T08:03:42.763791+00:00
-- url     : https://prove2.me/submissions/3946c92f-6b20-4cc8-a46d-b3587926530b

import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_88.hex_ae.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ModeHalfStatementPfC
import Definitions.hex_eb.hex_23.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExtFStatementPfB
import Definitions.hex_f7.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_ArakelovInstances_PointwiseNormInvarianceHolds
import Definitions.hex_ee.hex_df.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_ModelNefness
import Definitions.hex_7d.hex_a5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_BoundedSectionAlgebra
import Definitions.hex_80.hex_39.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_BigStatementPfB
import Theorems.hex_32.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_BigB_S_pos
import Theorems.hex_cf.hex_54.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_BigB_Hf_inv
import Theorems.hex_37.hex_61.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_BigB_Hf_contOn
import Theorems.hex_ec.hex_d4.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_BigB_Hf_small
import Theorems.hex_4d.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_FD_BoundedSectionAlgebra_nfac_pos
import Theorems.hex_b2.hex_9e.Thm_ReciprocityTheory_ChartRestriction_G_FD_FlowCoefficientBounds_nfac_pos
import Theorems.hex_a0.hex_0d.Thm_ReciprocityTheory_ChartRestriction_G_FD_reductionTheory_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up
open ReciprocityTheory.ChartRestriction.G.AR.Up.BigB
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.BigB
theorem _root_.solution (X : Data E r) (Xa : ArchInM X) :
    ∃ xs ∈ X.dom, 0 < Hf X Xa xs ∧ ∀ x ∈ X.dom, Hf X Xa x ≤ Hf X Xa xs := by
  obtain ⟨x1, hx1, he1⟩ := Xa.et_ne
  have hH1 : 0 < Hf X Xa x1 := by
    unfold Hf
    have hp : 0 < X.pnorm ((Xa.i * (Xa.g0 / 2)) • Xa.de) Xa.et x1 :=
      mul_pos (norm_pos_iff.mpr he1) (BoundedSectionAlgebra.nfac_pos X hx1 _)
    exact div_pos (Real.rpow_pos_of_pos (by positivity) _) (pow_pos (S_pos X Xa hx1) 2)
  obtain ⟨ε, hε, hsmall⟩ := Hf_small X Xa hH1
  obtain ⟨Kc, hKc, hKsub, hrep⟩ := reductionTheory_holds r X ε hε
  have hl1 : ε ≤ X.la1 x1 := by
    by_contra h
    exact lt_irrefl _ (hsmall x1 hx1 (not_le.mp h))
  obtain ⟨γ1, hγ1, b1, hb1, hy1⟩ := hrep x1 hx1 hl1
  obtain ⟨xs, hxs, hmax⟩ := hKc.exists_isMaxOn ⟨_, hy1⟩ ((Hf_contOn X Xa).mono hKsub)
  have hy1H : Hf X Xa (lact γ1 (rmul x1 b1)) = Hf X Xa x1 := Hf_inv X Xa hγ1 hx1 hb1
  have hge : Hf X Xa x1 ≤ Hf X Xa xs := hy1H ▸ hmax hy1
  refine ⟨xs, hKsub hxs, lt_of_lt_of_le hH1 hge, fun x hx => ?_⟩
  by_cases hl : ε ≤ X.la1 x
  · obtain ⟨γ, hγ, b, hb, hy⟩ := hrep x hx hl
    rw [← Hf_inv X Xa hγ hx hb]
    exact hmax hy
  · exact ((hsmall x hx (not_le.mp hl)).trans_le hge).le
end ReciprocityTheory.ChartRestriction.G.AR.Up.BigB
