-- Prove2me | solution 1 for GlobalTheory.abs_lrd_sub_log_d_le_lrd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:36:45.63013+00:00
-- url     : https://prove2.me/submissions/fa95f5d8-a1c1-4510-ba80-c104c599117f

import Mathlib
import Definitions.hex_b4.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuadraticSubfieldRootDiscriminant
import Definitions.hex_46.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFlatSecRankZero
import Definitions.hex_cd.hex_b0.Def_Formalism_MeanHeightDescent_DivisionInequalityWithCovolume
import Definitions.hex_ba.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsLogRootDiscSubLogHostPrimeLe
import Theorems.hex_40.hex_1a.Thm_GlobalTheory_rootDiscr_le_of_intermediateField
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_28.hex_77.Thm_GlobalTheory_rootDiscr_and_different_quadField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions GlobalTheory.AllWt GlobalTheory.FlatLine
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E),
      |GlobalTheory.IndefiniteRowSideFullHecke.DifferentConjugateDefects.lrd E - Real.log H.d| ≤ GlobalTheory.IndefiniteRowSideFullHecke.DifferentConjugateDefects.lrd E := by
  intro E _ _ _ H
  have hK := (rootDiscr_and_different_quadField E H).1
  have hle := rootDiscr_le_of_intermediateField (GlobalTheory.IndefiniteRowSideFullHecke.AdelicDegreeTameRamification.quadField H)
  rw [hK] at hle
  have hd1 : (1 : ℝ) ≤ H.d := by exact_mod_cast H.d_prime.one_lt.le
  have hs : 0 < √(H.d : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hlog0 : 0 ≤ Real.log H.d := Real.log_nonneg hd1
  have hlogs : Real.log √(H.d : ℝ) = Real.log H.d / 2 := by
    rw [Real.log_sqrt (by linarith)]
  have h2 : Real.log H.d / 2 ≤ GlobalTheory.IndefiniteRowSideFullHecke.DifferentConjugateDefects.lrd E := by
    rw [← hlogs, GlobalTheory.IndefiniteRowSideFullHecke.DifferentConjugateDefects.lrd]
    exact Real.log_le_log hs hle
  rw [abs_le]
  constructor <;> linarith
end GlobalTheory
