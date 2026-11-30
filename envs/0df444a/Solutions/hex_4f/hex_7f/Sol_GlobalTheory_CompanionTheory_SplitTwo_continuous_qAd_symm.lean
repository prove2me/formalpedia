-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SplitTwo.continuous_qAd_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:15:20.189122+00:00
-- url     : https://prove2.me/submissions/2e80c0c4-6d72-4555-9022-e52ccf87b47c

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_47.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_T2SpaceFiniteAdeleRingCmField
import Theorems.hex_a3.hex_d7.Thm_GlobalTheory_CuspRep_continuous_infEq
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SplitTwo
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
variable (v₁ v₂ : InfinitePlace E)
variable {v₁ v₂}
namespace GlobalTheory.CompanionTheory.SplitTwo
theorem _root_.solution (h : v₁ ≠ v₂) : Continuous (qAd h).symm := by
  change Continuous fun p : (ℂ × ℂ) × Rest v₁ v₂ =>
    ((infEq E (glue v₁ v₂ p.1.1 p.1.2 p.2.1), p.2.2) : InfiniteAdeleRing E × Af E)
  refine ((continuous_infEq E).comp (continuous_pi fun w => ?_)).prodMk (continuous_snd.comp continuous_snd)
  unfold glue
  split_ifs with h₁ h₂
  · exact continuous_fst.comp continuous_fst
  · exact continuous_snd.comp continuous_fst
  · exact (continuous_apply _).comp (continuous_fst.comp continuous_snd)
end GlobalTheory.CompanionTheory.SplitTwo
