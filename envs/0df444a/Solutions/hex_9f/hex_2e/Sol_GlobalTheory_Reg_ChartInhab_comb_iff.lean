-- Prove2me | solution 1 for GlobalTheory.Reg.ChartInhab.comb_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T03:55:00.847679+00:00
-- url     : https://prove2.me/submissions/2dddc4ea-73bd-4243-a84e-4038619a03c3

import Mathlib
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_27.hex_93.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FramedPointBaseChangeLaws
import Definitions.hex_88.hex_6a.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntFrames
import Definitions.hex_d1.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThetaFramePf
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_32.hex_2f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RankLie
import Definitions.hex_b0.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsPChartOfFramedPoint
import Theorems.hex_59.hex_50.Thm_GlobalTheory_Reg_ChartInhab_epsMul_alg
import Theorems.hex_df.hex_47.Thm_GlobalTheory_Reg_ChartInhab_push_left
import Theorems.hex_cf.hex_e0.Thm_GlobalTheory_Reg_ChartInhab_left_inj
import Theorems.hex_5d.hex_8a.Thm_GlobalTheory_Reg_ChartInhab_exists_lift
import Theorems.hex_db.hex_4c.Thm_GlobalTheory_Reg_ChartInhab_push_prod
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
namespace GlobalTheory.Reg.ChartInhab
theorem _root_.solution {n : ℕ} (b : Fin n → (epsOver V V ⟶ G.G)) (a : Fin n → V) (v : epsOver V V ⟶ G.G) :
    IsComb b a v ↔ IsCombAt x (fun i => (b i).left ≫ m.φ) a (v.left ≫ m.φ) := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨fun i => push m (u i), fun i => ?_, ?_⟩
    · rw [push_left, hu i, Category.assoc]
    · rw [push_prod, push_left]
  · rintro ⟨u, hu, hv⟩
    choose u' hu' using fun i => exists_lift m (u i).left (Over.w (u i))
    have e : u = fun i => push m (u' i) := funext fun i => Over.OverMorphism.ext (hu' i).symm
    refine ⟨u', fun i => m.cart.1.hom_ext ?_ ?_, left_inj m ?_⟩
    · rw [hu', hu, Category.assoc]
    · rw [Over.w, Category.assoc, Over.w]
      exact (epsMul_alg _).symm
    · rw [← hv, e, push_prod, push_left]
end GlobalTheory.Reg.ChartInhab
