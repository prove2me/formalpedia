-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SplitTwo.continuous_qAd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:53:53.524279+00:00
-- url     : https://prove2.me/submissions/caa35669-bf13-4a07-bd79-5889cd2e187f

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_47.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_T2SpaceFiniteAdeleRingCmField
import Theorems.hex_4e.hex_91.Thm_GlobalTheory_CompanionTheory_SplitTwo_continuous_cV
import Theorems.hex_dd.hex_85.Thm_GlobalTheory_CompanionTheory_SplitTwo_continuous_pFin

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
theorem _root_.solution (h : v₁ ≠ v₂) : Continuous (qAd h) := by
  change Continuous fun x : Ad E => (((cV v₁ x, cV v₂ x), ((fun w : Oth v₁ v₂ => cV w.1 x), pFin E x)) : (ℂ × ℂ) × Rest v₁ v₂)
  have h₃ : Continuous fun x : Ad E => (fun w : Oth v₁ v₂ => cV w.1 x) :=
    continuous_pi fun w : Oth v₁ v₂ => continuous_cV w.1
  exact ((continuous_cV v₁).prodMk (continuous_cV v₂)).prodMk (h₃.prodMk continuous_pFin)
end GlobalTheory.CompanionTheory.SplitTwo
