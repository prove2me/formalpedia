-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.DVR.QuadraticAlgebraValuation.qAl_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T07:16:00.155673+00:00
-- url     : https://prove2.me/submissions/fe4388a2-f0ee-45c5-a185-9cd37fd259f7

import Definitions.hex_9e.hex_9f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullbackValuationInvarianceOf
import Definitions.hex_ef.hex_78.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExistsRosatiGen
import Definitions.hex_46.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_QuadraticAlgebraValuation
import Theorems.hex_bc.hex_04.Thm_ReciprocityTheory_ChartRestriction_G_DVR_QForm_bHom_apply
import Theorems.hex_ba.hex_06.Thm_ReciprocityTheory_ChartRestriction_G_DVR_QForm_bOf_balance
import Theorems.hex_cd.hex_09.Thm_ReciprocityTheory_ChartRestriction_G_DVR_QForm_two_Q_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QuadraticAlgebraValuation
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm
namespace ReciprocityTheory.ChartRestriction.G.DVR.QuadraticAlgebraValuation
theorem _root_.solution (hLaws : Laws) : QAlStatement := by
  unfold QAlStatement
  intro V _ _ _ ϖ hϖ D Q hQ O _ _ _ oa a N h1 _ χ

  have hb : bOf D.toPre Q (star a • χ) (star a • χ) = bOf D.toPre Q χ ((N : O) • χ) := by
    rw [bOf_balance hϖ D hLaws oa hQ (star a) χ (star a • χ), star_star, smul_smul, h1]
  have hN : ((N : O) • χ) = N • χ := Nat.cast_smul_eq_nsmul O N χ

  have hlin : bOf D.toPre Q χ (N • χ) = N * bOf D.toPre Q χ χ := by
    rw [← bHom_apply hϖ D hQ, ← bHom_apply hϖ D hQ, map_nsmul, nsmul_eq_mul]
  have e1 := two_Q_eq hϖ D hQ (star a • χ)
  have e2 := two_Q_eq hϖ D hQ χ
  rw [hb, hN, hlin, ← e2] at e1
  linarith
end ReciprocityTheory.ChartRestriction.G.DVR.QuadraticAlgebraValuation
