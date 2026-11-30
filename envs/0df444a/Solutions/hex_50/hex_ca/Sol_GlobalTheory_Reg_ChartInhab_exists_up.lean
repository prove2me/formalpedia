-- Prove2me | solution 1 for GlobalTheory.Reg.ChartInhab.exists_up
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T14:25:13.428658+00:00
-- url     : https://prove2.me/submissions/451f2ea1-a166-43ac-9f0d-c85b825e2204

import Mathlib
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_27.hex_93.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FramedPointBaseChangeLaws
import Definitions.hex_88.hex_6a.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntFrames
import Definitions.hex_d1.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThetaFramePf
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_32.hex_2f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RankLie
import Definitions.hex_b0.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsPChartOfFramedPoint
import Theorems.hex_34.hex_ac.Thm_GlobalTheory_Reg_ChartInhab_exists_inv
import Theorems.hex_f2.hex_2c.Thm_GlobalTheory_Reg_ChartInhab_le_toGx
import Theorems.hex_89.hex_ec.Thm_Formalism_L2_Pj_thf_secUp
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_19.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_appLE
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Reg GlobalTheory.Reg.ChartInhab
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}
variable {V : Type} [CommRing V] {x : Sp V ⟶ Xo.X} {G : SAB H (Sp V)} (m : SABMap G Xo.univ.t x)
variable {w : LB.Iso G.PP.L (Xo.univ.t.PP.L.pull m.φ)}
namespace GlobalTheory.Reg.ChartInhab
theorem _root_.solution (hw : PGen w) (τ : LB.Sec G.PP.L) : ∃ s, SecRel m w s τ := by
  obtain ⟨h, hφ, -, hg, -⟩ := exists_inv m
  obtain ⟨s1, hs1⟩ := thf_secUp hw Xo.univ.t.PP.isLB G.PP.isLB τ
  refine ⟨thfPull1 Xo.univ.t.PP.L h hφ s1, fun Z r z j k h₁ h₂ => ?_⟩
  have mg : (r ≫ toGx m) z ∈ (PPx x).U (fun _ => j) := le_toGx m j h₁
  refine (gs_appLE h _ _ (chart_le_pullback_open _ h hφ _) (r ≫ toGx m) z mg _).trans ?_
  rw [Category.assoc, hg, Category.comp_id]
  exact hs1 _ r z (fun _ => j) k (mem_pull.2 h₁) h₂
end GlobalTheory.Reg.ChartInhab
