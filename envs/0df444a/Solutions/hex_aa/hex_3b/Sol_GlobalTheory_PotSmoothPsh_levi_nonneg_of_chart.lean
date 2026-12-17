-- Prove2me | solution 1 for GlobalTheory.PotSmoothPsh.levi_nonneg_of_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:22:47.073433+00:00
-- url     : https://prove2.me/submissions/faf64f82-987e-4f5f-85e2-01a2d7bff6e0

import Mathlib
import Definitions.hex_1c.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueLiesUnder
import Definitions.hex_37.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernPotentialPositiveOnComponents
import Definitions.hex_44.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMetricOnLineGram
import Definitions.hex_c7.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MIntEqOfLeviEq
import Definitions.hex_46.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetricSmoothPshIffPotentialPsh
import Theorems.hex_99.hex_89.Thm_GlobalTheory_PotSmoothPsh_contDiffAt_wt
import Theorems.hex_a7.hex_c5.Thm_P2M_GlobalTheory_PotSmoothPsh_contDiffAt_wt__2a3591d51c82
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_f5.hex_b8.Thm_GlobalTheory_AlgChart_exists_levi_eq
import Theorems.hex_0f.hex_0d.Thm_GlobalTheory_AlgChart_leviV_re_eq
import Theorems.hex_c1.hex_21.Thm_GlobalTheory_FibreFlat_FlatOver_source
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_d8.hex_5a.Thm_GlobalTheory_LiftsToSymplectic_levi
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_b1.hex_d8.Thm_GlobalTheory_Weight_IsSmooth_exists_levi_eq
import Theorems.hex_ba.hex_84.Thm_GlobalTheory_Weight_IsSmooth_leviV_re_eq
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_dd.hex_d8.Thm_ReciprocityTheory_L2DbarEstimates_Y_LocalMaximumSecondDerivative_leviV_re_eq
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.Mean4O
open Filter Topology GlobalTheory.ChartGlue
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PotSmoothPsh
variable {F : Type} [Field F] [NumberField F] {Y : Var F}
variable {e : ℕ} {M : Man e} (I : ManIs M Y) (a : Fin (M.n + 1)) {Δ : Y.Dv}
variable {σ : F →+* ℂ} {m : Var.Met Y σ Δ}
namespace GlobalTheory.PotSmoothPsh
theorem _root_.solution (hm : Var.mSmooth Y σ Δ m) {c c' : AlgChart Y.str σ Y.dim} {g : Y.Fnˣ}
    {y : Pts Y σ} (hy : y ∈ c.e.source) (hy' : y ∈ c'.e.source) (hg : y ∈ Var.eqnSet σ Δ g)
    (H : ∀ w, 0 ≤ c'.levi (m.wt g) y w) (ξ : Fin Y.dim → ℂ) : 0 ≤ c.levi (m.wt g) y ξ := by
  obtain ⟨w', -, hw⟩ := c.exists_levi_eq c' hy hy' (contDiffAt_wt hm c' hy' hg) ξ
  have e₁ := c.leviV_re_eq (contDiffAt_wt' hm c hy hg) ξ
  have e₂ := c'.leviV_re_eq (contDiffAt_wt' hm c' hy' hg) w'
  have h := H w'
  change 0 ≤ (ReciprocityTheory.L2DbarEstimates.leviV _ (fun v => (m.wt g (c.e.symm v) : ℂ)) (c.e y) ξ).re
  change 0 ≤ (ReciprocityTheory.L2DbarEstimates.leviV _ (fun v => (m.wt g (c'.e.symm v) : ℂ)) (c'.e y) w').re at h
  rw [e₁, hw, ← e₂]
  exact h
end GlobalTheory.PotSmoothPsh
