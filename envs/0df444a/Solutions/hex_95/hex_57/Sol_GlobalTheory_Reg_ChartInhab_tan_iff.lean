-- Prove2me | solution 1 for GlobalTheory.Reg.ChartInhab.tan_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:07:42.769109+00:00
-- url     : https://prove2.me/submissions/b41b2db2-c122-4cc3-97c3-b20e79119edf

import Mathlib
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_27.hex_93.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FramedPointBaseChangeLaws
import Definitions.hex_88.hex_6a.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntFrames
import Definitions.hex_d1.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThetaFramePf
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_32.hex_2f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RankLie
import Definitions.hex_b0.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsPChartOfFramedPoint
import Theorems.hex_25.hex_46.Thm_GlobalTheory_Reg_ChartInhab_fst_alg
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_6d.hex_55.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Chart_one_left__f4b8b6e904c4
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
theorem _root_.solution (v : epsOver V V ⟶ G.G) : IsTan v ↔ IsTanAt x (v.left ≫ m.φ) := by
  have e0 : (ptOver V V).hom = 𝟙 _ := Spec.map_id _
  have e1 : (1 : ptOver V V ⟶ G.G).left ≫ m.φ = (1 : Over.mk x ⟶ Xo.univ.t.G).left := by
    refine (congrArg (fun q => q.left) (map_one (pushHom m.cart (ptOver V V)))).trans ?_
    rw [Chart.one_left', Chart.one_left']
    show ((ptOver V V).hom ≫ x) ≫ _ = x ≫ _
    rw [e0, Category.id_comp]
  have e2 : (1 : ptOver V V ⟶ G.G).left ≫ G.G.hom = 𝟙 _ := (Over.w _).trans e0
  have e3 : (spMap (TrivSqZeroExt.fstHom V V V).toRingHom ≫ v.left) ≫ G.G.hom = 𝟙 _ := by
    rw [Category.assoc, Over.w v]
    exact fst_alg
  constructor
  · intro hh
    refine ⟨Over.w (push m v), ?_⟩
    rw [← Category.assoc, hh, e1]
  · intro hh
    apply m.cart.1.hom_ext
    · rw [Category.assoc, hh.2, e1]
    · exact e3.trans e2.symm
end GlobalTheory.Reg.ChartInhab
