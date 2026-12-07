-- Prove2me | solution 2 for GlobalTheory.frames_isConnected
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T20:48:17.450815+00:00
-- url     : https://prove2.me/submissions/f465a5c8-8cc6-4ed4-ad80-35540c022a42

import Mathlib
import Definitions.hex_c9.hex_09.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_ArakelovInstances_QuotientIsHausdorff
import Definitions.hex_10.hex_67.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OmFConnPf
import Definitions.hex_24.hex_3f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LUStatementPf
import Definitions.hex_6b.hex_af.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfS
import Definitions.hex_61.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ContinuousRmulPair
import Theorems.hex_be.hex_5e.Thm_GlobalTheory_isPreconnected_bor
import Theorems.hex_36.hex_ba.Thm_GlobalTheory_continuous_rmul_pair
import Theorems.hex_1b.hex_d1.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OFC_radialRetraction_mem_chart
import Theorems.hex_45.hex_d8.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OmFConnStatement_holds
import Theorems.hex_b3.hex_37.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoS_dom_rmul
import Theorems.hex_16.hex_48.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_lu_holds
import Theorems.hex_c6.hex_cf.Thm_ReciprocityTheory_ChartRestriction_G_FD_FourierCoefficientDomain_isOpen_dom
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory
theorem _root_.solution :
    ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], GGConnStatement (E := E) := by
  intro E _ _ _ r X
  have ho : IsOrth X (x0F X) := fun τ => (X.signature τ).choose_spec.2
  obtain ⟨Δ, zOf, bOf, -, hdense, -, -, hsplit, -⟩ := lu_holds r X (x0F X) ho
  have hn : Continuous (nmat X) := by
    refine continuous_pi fun τ => continuous_pi fun a => continuous_pi fun c => ?_
    unfold nmat
    split_ifs <;> fun_prop
  have hc : Continuous (cpt X (x0F X)) :=
    (continuous_rmul_pair X.Ψ r).comp (continuous_const.prodMk hn)
  have hF : Continuous fun p : V (nd X) × Frame X.Ψ r => rmul (cpt X (x0F X) p.1) p.2 :=
    (continuous_rmul_pair X.Ψ r).comp ((hc.comp continuous_fst).prodMk continuous_snd)
  have hcell := ((OmFConnStatement_holds r X (x0F X) ho).prod
    (isPreconnected_bor X.Ψ r)).image _ hF.continuousOn
  refine ⟨⟨_, OFC.radialRetraction_mem_chart X (x0F X) ho 0 0⟩, hcell.subset_closure ?_ ?_⟩
  · rintro _ ⟨⟨z, b⟩, ⟨hz, hb⟩, rfl⟩
    exact OntoS.dom_rmul X hz hb
  · intro x hx
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨ε0, hε0, hb⟩ := Metric.isOpen_iff.mp (FourierCoefficientDomain.isOpen_dom X) x hx
    obtain ⟨y, hy, hΔ⟩ := hdense x hx (min ε ε0) (lt_min hε hε0)
    obtain ⟨hz, hb', hye⟩ := hsplit y (hb (Metric.ball_subset_ball (min_le_right _ _) hy)) hΔ
    refine ⟨y, ⟨(zOf y, bOf y), ⟨hz, hb'⟩, hye.symm⟩, ?_⟩
    rw [dist_comm]
    exact lt_of_lt_of_le (Metric.mem_ball.mp hy) (min_le_left _ _)
end GlobalTheory
