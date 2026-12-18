-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.FX.xi_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T20:29:40.987483+00:00
-- url     : https://prove2.me/submissions/0873b5cb-439b-403d-8d02-94b3df04b9cf

import Definitions.hex_61.hex_23.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_StrictJoinCandidates_InertInSec
import Definitions.hex_b0.hex_40.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ShuffleChoices_ValEqCard
import Definitions.hex_e5.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryLevelSubgroupProperties
import Definitions.hex_11.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalAlgebraHolds
import Definitions.hex_73.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatchingTransferOf
import Definitions.hex_fd.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexNeZeroOfSubsetCpt
import Definitions.hex_57.hex_54.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_StrictJoinCandidates_IsHeckeFsum
import Theorems.hex_ac.hex_bc.Thm_PositivityTheory_Rg_BcB_F_FX_xn_lo
import Theorems.hex_fe.hex_12.Thm_PositivityTheory_Rg_BcB_F_FX_xn_hi
import Theorems.hex_14.hex_94.Thm_PositivityTheory_Rg_BcB_F_FX_xn_mid
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT PositivityTheory.Rg.BcB.F.F5 PositivityTheory.Rg.BcB.F.Tail PositivityTheory.Rg.Bc.ArchbcB.B
  PositivityTheory.Rg.BcB.F.Choice PositivityTheory.Rg.BcB.F.Eig
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.FX
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace PositivityTheory.Rg.BcB.F.FX
theorem _root_.solution (β : Fin (n / 2) → ℂˣ) (hm : ∀ i j : Fin (n / 2), i ≤ j → ‖(β j : ℂ)‖ ≤ ‖(β i : ℂ)‖)
    (hg : ∀ i, 1 ≤ ‖(β i : ℂ)‖) : N3.Mono (xiOf n β) := by
  intro i j hij
  have hij' : i.val ≤ j.val := hij
  have hi := i.isLt; have hj := j.isLt
  have hpos : ∀ k, 0 < ‖(β k : ℂ)‖ := fun k => lt_of_lt_of_le one_pos (hg k)
  by_cases h1 : i.val < n / 2
  · by_cases h3 : j.val < n / 2
    · rw [xn_lo β j h3, xn_lo β i h1]
      exact hm _ _ hij'
    · by_cases h4 : n - 1 - j.val < n / 2
      · rw [xn_hi β j h3 h4, xn_lo β i h1]
        exact le_trans (inv_le_one_of_one_le₀ (hg _)) (hg _)
      · rw [xn_mid β j h3 h4, xn_lo β i h1]
        exact hg _
  · have h3 : ¬ j.val < n / 2 := by omega
    by_cases h2 : n - 1 - i.val < n / 2
    · have h4 : n - 1 - j.val < n / 2 := by omega
      rw [xn_hi β j h3 h4, xn_hi β i h1 h2]
      exact inv_anti₀ (hpos _) (hm _ _ (show n - 1 - j.val ≤ n - 1 - i.val by omega))
    · rw [xn_mid β i h1 h2]
      by_cases h4 : n - 1 - j.val < n / 2
      · rw [xn_hi β j h3 h4]
        exact inv_le_one_of_one_le₀ (hg _)
      · rw [xn_mid β j h3 h4]
end PositivityTheory.Rg.BcB.F.FX
