-- Prove2me | solution 1 for GlobalTheory.EX.OB.exists_chGood_unb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:07:37.01823+00:00
-- url     : https://prove2.me/submissions/143bb65c-8ed5-4d87-b061-ce51a657dc9d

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
import Theorems.hex_66.hex_20.Thm_GlobalTheory_EX_OB_exists_chGood
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_8e.hex_39.Thm_GlobalTheory_EX_Scales_exists_mem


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
    ∃ CT2 C8 C5 c6 Cb : ℝ, 1 ≤ C8 ∧ 0 < C5 ∧ 0 < c6 ∧ 0 < Cb ∧ ∀ C : FC, Std C → C.CT2 = CT2 → C.P.Cpde = C8 →
      ∀ cD ≥ (0 : ℝ), ∀ ch ≥ (402 : ℝ), ∀ y : ℝ, ∃ s : Scale, s.eps = eps ∧ y ≤ s.x ∧ ∀ u0 : ℕ,
        ∃ (P : PreCh) (a b : P.R.A → ℤ) (c : P.Word → Fin (P.R.k - 2) → Bool),
          ChGood s C C5 c6 Cb cD ch P a b c ∧ P.H.u0 = P.R.ofNat u0 := by
  obtain ⟨CT2, C8, C5, c6, Cb, h8, h5, h6, hb, la, hla, S, h⟩ := exists_chGood hH eps he he1
  refine ⟨CT2, C8, C5, c6, Cb, h8, h5, h6, hb, fun C hC hT hP cD hcD ch hch y => ?_⟩
  obtain ⟨x0, h⟩ := h C hC hT hP cD hcD ch hch
  obtain ⟨s, hs, hx, hS⟩ := S.exists_mem hla.le he he1 (max x0 y)
  exact ⟨s, hs, le_of_max_le_right hx, h s hs (le_of_max_le_left hx) hS⟩
end GlobalTheory.EX.OB
