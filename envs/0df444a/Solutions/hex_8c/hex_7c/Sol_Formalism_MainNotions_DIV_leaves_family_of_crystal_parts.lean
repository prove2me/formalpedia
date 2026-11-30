-- Prove2me | solution 1 for Formalism.MainNotions.DIV.leaves_family_of_crystal_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:17:43.930736+00:00
-- url     : https://prove2.me/submissions/e0c63dcc-6a59-4813-999d-4e6a2c5225c4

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
import Theorems.hex_b4.hex_94.Thm_Formalism_MainNotions_DIV_theta_field_admissible_of_jet
import Theorems.hex_74.hex_4f.Thm_Formalism_MainNotions_DIV_jet_family_of_crystal_parts
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1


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
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (Y : sizeConstantAtParamsWeight.LocF Fm)
  (XF : IntegralModelsLocalData.ProvF Fm) (YF : BoundaryLocalData.ProvF Fm (fun x hx i => (XF x hx i).P))
namespace Formalism.MainNotions.DIV
theorem _root_.solution (T : ∀ x (h1 : Fm.x1 < x) (i : Fm.Ix x), TieJet (Y.lo x h1 i) (XF x h1 i).P) (ka Ca Aa Ra : ℝ)
    (hR : 2 ≤ Ra) (hC : 16 ≤ Ca) (hA : 7 ≤ Aa)
    (sa : IntegralModelsLocalData.FamilyPacketImplication Fm XF) (sb : BoundaryLocalData.FamilyKeyFormulaOfAdmissible Fm (fun x hx i => (XF x hx i).P) YF ka)
    (a : IntegralModelsLocalData.AdmFx Fm XF) (lv : BoundaryLocalHypothesesAlongFamily Fm XF YF)
    (lf : ∃ x0 : ℝ, ∀ x (h1 : Fm.x1 < x), x0 ≤ x → ∀ i : Fm.Ix x,
      sizeConstantAtParamsWeight.adm3 (Fm.D x i) (Fm.X x i) (Y.fl x h1 i) (Y.lo x h1 i) ∧
      FieldSizeClauses (Fm.L x i) (Y.lo x h1 i) Ca Aa Ra ∧
      sizeConstantAtParamsWeight.adm6 (Fm.D x i) (Fm.X x i) (Y.fl x h1 i) (Y.lo x h1 i) ∧
      sizeConstantAtParamsWeight.adm9 (Fm.D x i) (Fm.L x i) (Fm.X x i) (Y.fl x h1 i) (Y.lo x h1 i) Ca Aa Ra) :
    ∃ x0 : ℝ, ∀ x (h1 : Fm.x1 < x), x0 ≤ x → ∀ i : Fm.Ix x,
      sizeConstantAtParamsWeight.adm3 (Fm.D x i) (Fm.X x i) (Y.fl x h1 i) (Y.lo x h1 i) ∧
      sizeConstantAtParamsWeight.adm5 (Fm.D x i) (Fm.L x i) (Fm.X x i) (Y.fl x h1 i) (Y.lo x h1 i) Ca Aa Ra ∧
      sizeConstantAtParamsWeight.adm6 (Fm.D x i) (Fm.X x i) (Y.fl x h1 i) (Y.lo x h1 i) ∧
      sizeConstantAtParamsWeight.adm9 (Fm.D x i) (Fm.L x i) (Fm.X x i) (Y.fl x h1 i) (Y.lo x h1 i) Ca Aa Ra := by
  obtain ⟨x0, h0⟩ := lf
  refine ⟨x0, fun x h1 hx i => ?_⟩
  obtain ⟨h3, h5, h6, h9⟩ := h0 x h1 hx i
  exact ⟨h3, theta_field_admissible_of_jet (Fm.L x i) (Y.lo x h1 i) (T x h1 i) Ca Aa Ra hR hC hA
    (jet_family_of_crystal_parts Fm XF YF ka sa sb a lv x h1 i) h5, h6, h9⟩
end Formalism.MainNotions.DIV
