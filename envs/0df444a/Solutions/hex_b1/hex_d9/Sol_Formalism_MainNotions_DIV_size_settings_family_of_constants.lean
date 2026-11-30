-- Prove2me | solution 1 for Formalism.MainNotions.DIV.size_settings_family_of_constants
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:35:09.686133+00:00
-- url     : https://prove2.me/submissions/5949f273-f694-40fd-8dff-6c6482cac933

import Mathlib
import Definitions.hex_d5.hex_36.Def_Formalism_SharpRestriction_Divisibility_FlipOneTwo
import Definitions.hex_49.hex_9b.Def_Formalism_DegreeFormula_PointDegree_FlagDeg
import Definitions.hex_b1.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArithmeticCylinders
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_fa.hex_c2.Def_Formalism_SharpRestriction_Divisibility_IntegralModelsLocalData
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
import Definitions.hex_81.hex_71.Def_Formalism_GelfandTransference_HadamardGelfand_Transference
import Definitions.hex_28.hex_80.Def_Formalism_SharpRestriction_Divisibility_AdmissibleRank_LogDiscriminantLeSquareSizeFamily
import Theorems.hex_4d.hex_d8.Thm_Formalism_MainNotions_DIV_one_le_parPP
import Theorems.hex_93.hex_32.Thm_Formalism_MainNotions_DIV_size_settings_family_of
import Theorems.hex_7b.hex_ec.Thm_Formalism_MainNotions_FamCore_exists_pt
import Theorems.hex_38.hex_54.Thm_Formalism_MainNotions_FamP_parT_CP
import Theorems.hex_10.hex_36.Thm_Formalism_MainNotions_FamP_parT_eP
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0c.hex_52.Thm_Formalism_MainNotions_placeRankTwoOne_PP_eq_par


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV
open Formalism.BasicNotions
namespace Formalism.MainNotions.DIV
theorem _root_.solution {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (hTu : Formalism.MainNotions.TuSize Fm) (Cq : ℝ)
    (hCq : Cq ≤ 2 * Fm.Ct + 5) (hCb : Fm.Ct ≤ Fm.Cb) (hCP3 : 10 ^ 3 ≤ Fm.CP) :
    placeRankTwoOne.SlopeSettingFamily Fm (Fm.CYL + 1) Fm.CP Fm.eP Cq := by
  have hAP : 12 ≤ Fm.eP := by
    obtain ⟨y, -, hy, -, ⟨i⟩⟩ := Fm.exists_pt 0
    rw [← Fm.parT_eP y hy i]; exact (Fm.parT _ _ i).eP_ge
  have e : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x),
      placeRankTwoOne.PP (Fm.D x i) (Fm.L x i) Fm.CP Fm.eP = (Fm.parT x hx i).PP := fun x hx i => by
    rw [← Fm.parT_CP x hx i, ← Fm.parT_eP x hx i]
    exact placeRankTwoOne.PP_eq_par _
  refine size_settings_family_of Fm hTu _ _ Cq (fun x hx i => ?_) (fun x hx i => (e x hx i).le) hCq hCb hCP3 hAP
  rw [e x hx i]
  have := one_le_parPP _ _ _ (Fm.parT x hx i)
  linarith
end Formalism.MainNotions.DIV
