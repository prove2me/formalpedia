-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SplitInf.thetaA_embInf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:56:13.330155+00:00
-- url     : https://prove2.me/submissions/0ae1d1a6-28d2-47d6-8d0a-27f73bc81522

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_d3.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousCornerGL
import Theorems.hex_82.hex_34.Thm_GlobalTheory_CompanionTheory_SplitInf_map_thetaR
import Theorems.hex_f4.hex_37.Thm_P2M_GlobalTheory_CompanionTheory_SplitInf_thetaR_one__b7178710290a
import Theorems.hex_b2.hex_12.Thm_P2M_GlobalTheory_CompanionTheory_SplitInf_ga_ext__22dcb43b5806
import Theorems.hex_ed.hex_83.Thm_GlobalTheory_CompanionTheory_SplitInf_cV_embInf
import Theorems.hex_8c.hex_59.Thm_GlobalTheory_CompanionTheory_SplitInf_pFin_embInf
import Theorems.hex_d7.hex_e3.Thm_GlobalTheory_CompanionTheory_SplitInf_cV_thetaA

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
open PositivityTheory.Rg.BcB PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SplitInf
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace GlobalTheory.CompanionTheory.SplitInf
theorem _root_.solution (v : InfinitePlace E) (y : GL (Fin n) ℂ) :
    thetaA E n (embInf n v y) = embInf n v (thetaR (starRingEnd ℂ) n y) := by
  classical
  refine ga_ext' (fun w => ?_) ?_
  · rw [cV_thetaA, cV_embInf, cV_embInf]
    by_cases h : w = v
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h, thetaR_one']
  · rw [pFin_embInf, map_thetaR (pFin E) (conjAd E) (conjFin (IsCMField.complexConj E).toRingEquiv) (fun _ => rfl),
      pFin_embInf, thetaR_one']
end GlobalTheory.CompanionTheory.SplitInf
