-- Prove2me | solution 1 for Formalism.L2.SG.FixedDecomposition.kppOffC_of_steps0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T20:51:59.431779+00:00
-- url     : https://prove2.me/submissions/f972319b-8a1e-4f20-9f4e-18e18b7a28a7

import Mathlib
import Definitions.hex_66.hex_7a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SchurNFCOf
import Definitions.hex_ad.hex_aa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NinfConjIff
import Definitions.hex_42.hex_3c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_KppOffCOfSteps
import Definitions.hex_a0.hex_a8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_HaarRelevantTerms
import Definitions.hex_c5.hex_b1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ShiftCore
import Definitions.hex_c5.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FixedDecomposition
import Theorems.hex_2c.hex_b6.Thm_Formalism_L2_SG_FixedDecomposition_OOt_eq_zero0
import Theorems.hex_0f.hex_b0.Thm_Formalism_L2_SG_KappaOffDiagonal_aTerm_eq_zero_of_OOt
import Theorems.hex_90.hex_31.Thm_Formalism_L2_SG_KappaOffDiagonal_words_differ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical InnerProductSpace
open MeasureTheory NumberField Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.Pf.UkEmb
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.FixedDecomposition
open PI.SchurPlaces PI.SchurPlaces.Geo Formalism.L2.SG.KappaOffDiagonal Formalism.L2.SG.TermOp.Vanish
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D}
namespace Formalism.L2.SG.FixedDecomposition
theorem _root_.solution (hFold : FoldOKC) (hFE : FundExistsC) (hOI : OOIntAllC) (hV : LemmaVC)
    (hCov : CovariantRepresentationZero) (hSch : SchurNFC) : Formalism.L2.SG.RowsConc.KppOffC := by
  intro Cg cb Cw cT CT C0
  refine ⟨0, 0, fun C' Cl _ _ D large₂ X Y u u' hH hT huu => ?_⟩
  obtain ⟨hL, -, -, -, hWd, -⟩ := hT
  have hF := hFE D X Y u u'
  have hI := hOI D X Y u u' (hFold D X Y u hL hWd) (hFold D X Y u' hL hWd) hF
  have hw := words_differ hH huu
  intro t ht
  obtain ⟨hG, -⟩ := ht
  have hG' : t.G = 0 := by
    by_contra hne
    have h1 : (Y.tO u u').G t = 1 := by
      show Gt t = 1
      unfold Gt; rw [if_neg hne]
    rw [h1] at hG; exact one_ne_zero hG
  show op (Y.cs u) (Y.cs u') (Y.FN u) (Y.FN u') t = 0
  unfold op
  by_cases hr : t.relevant
  · rw [aTerm_eq_zero_of_OOt _ _ _ _ t (OOt_eq_zero0 hCov hSch Y hw hF hI t hr hG'), map_zero]
  · rw [hV D X Y u u' hF hI t hr, map_zero]
end Formalism.L2.SG.FixedDecomposition
