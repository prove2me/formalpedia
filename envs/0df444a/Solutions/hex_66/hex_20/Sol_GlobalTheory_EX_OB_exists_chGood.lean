-- Prove2me | solution 1 for GlobalTheory.EX.OB.exists_chGood
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T07:54:21.042307+00:00
-- url     : https://prove2.me/submissions/739df660-4ee4-4287-9b80-68a8d3f6b35c

import Mathlib
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_9b.hex_3e.Def_Formalism_LocalToGlobal_GlobalTheory_IsResidueClassZero
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_9e.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DisjointExceptional
import Definitions.hex_ce.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ThinScalesIffHostBound
import Definitions.hex_20.hex_27.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LogCondLeThree
import Definitions.hex_17.hex_94.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_AuxiliaryPrimeMemAvoidedPrimes
import Definitions.hex_35.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DuStarPos
import Definitions.hex_f6.hex_70.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AssembleLattice
import Definitions.hex_dc.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsRanksRankValFrame
import Definitions.hex_85.hex_77.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsHcParamOfCode
import Definitions.hex_7f.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MPowFiveMulFMulLLe
import Definitions.hex_da.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KitExOfHostWeightObj
import Definitions.hex_06.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsWeightsInWindows
import Definitions.hex_d4.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_SetUnipotentTranslate
import Theorems.hex_4e.hex_02.Thm_GlobalTheory_EX_OB_RecEx_imp
import Theorems.hex_e4.hex_38.Thm_GlobalTheory_EX_OB_exists_chGoodW
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_c8.hex_f4.Thm_GlobalTheory_EX_DC_HostExQW_imp
import Theorems.hex_96.hex_b4.Thm_GlobalTheory_EX_DC_HostWW_imp
import Theorems.hex_88.hex_aa.Thm_GlobalTheory_EX_DC_ObjC_imp
import Theorems.hex_69.hex_e8.Thm_GlobalTheory_EX_HostExP_imp
import Theorems.hex_89.hex_29.Thm_GlobalTheory_EX_HostExW_imp
import Theorems.hex_f4.hex_52.Thm_GlobalTheory_EX_KitExW_imp
import Theorems.hex_fa.hex_81.Thm_GlobalTheory_EX_KitEx_imp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EX GlobalTheory.EX.OB
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.FrobeniusOrbits Formalism.L2.GlobalTheoryTheory GlobalTheory.EX GlobalTheory.Mem NumberField
namespace GlobalTheory.EX.OB
theorem _root_.solution (hH : DC.HostExQ) (eps : ℝ) (he : 0 < eps) (he1 : eps < 1 / 52) :
    ∃ CT2 C8 C5 c6 Cb : ℝ, 1 ≤ C8 ∧ 0 < C5 ∧ 0 < c6 ∧ 0 < Cb ∧ ∃ la : ℝ, 1 < la ∧ ∃ S : Scales la,
      ∀ C : FC, Std C → C.CT2 = CT2 → C.P.Cpde = C8 →
      ∀ cD ≥ (0 : ℝ), ∀ ch ≥ (402 : ℝ), ∃ x0 : ℝ, ∀ s : Scale, s.eps = eps → x0 ≤ s.x → S.Mem s → ∀ u0 : ℕ,
        ∃ (P : PreCh) (a b : P.R.A → ℤ) (c : P.Word → Fin (P.R.k - 2) → Bool),
          ChGood s C C5 c6 Cb cD ch P a b c ∧ P.H.u0 = P.R.ofNat u0 := by
  obtain ⟨la, hla, hH⟩ := hH
  obtain ⟨CT2, C8, C5, c6, Cb, h8, h5, h6, hb, S, h⟩ :=
    exists_chGoodW (Q := fun _ _ _ _ _ => True) (HostExW.imp hH fun _ _ _ _ _ h => ⟨h, trivial⟩) eps he he1
  refine ⟨CT2, C8, C5, c6, Cb, h8, h5, h6, hb, la, hla, S, fun C hC hT hP cD hcD ch hch => ?_⟩
  obtain ⟨x0, h⟩ := h C hC hT hP cD hcD ch hch
  refine ⟨x0, fun s hs hx hS u0 => ?_⟩
  obtain ⟨P, a, b, c, h1, h2, -⟩ := h s hs hx hS u0
  exact ⟨P, a, b, c, h1, h2⟩
end GlobalTheory.EX.OB
