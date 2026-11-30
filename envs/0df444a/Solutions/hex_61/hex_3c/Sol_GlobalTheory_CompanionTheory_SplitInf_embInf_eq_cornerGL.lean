-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SplitInf.embInf_eq_cornerGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:20:41.668126+00:00
-- url     : https://prove2.me/submissions/ea0da6ea-583e-411e-86a0-77c3d6715d4a

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_d3.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousCornerGL
import Theorems.hex_b2.hex_12.Thm_P2M_GlobalTheory_CompanionTheory_SplitInf_ga_ext__22dcb43b5806
import Theorems.hex_63.hex_3a.Thm_GlobalTheory_CompanionTheory_SplitInf_cV_sV
import Theorems.hex_ed.hex_83.Thm_GlobalTheory_CompanionTheory_SplitInf_cV_embInf
import Theorems.hex_8c.hex_59.Thm_GlobalTheory_CompanionTheory_SplitInf_pFin_embInf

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
theorem _root_.solution (v : InfinitePlace E) (y : GL (Fin n) ℂ) : embInf n v y = cornerGL n (sV v) y := by
  classical
  refine ga_ext' (fun w => ?_) ?_
  · rw [cV_embInf]
    by_cases h : w = v
    · subst h
      rw [if_pos rfl, map_cornerGL_of_hom (sV w) (cV w) (RingHom.id ℂ) (fun x => by rw [cV_sV, Pi.single_eq_same]; rfl) y]
      ext i j
      rfl
    · rw [if_neg h, map_cornerGL_of_zero (sV v) (cV w) (fun x => by rw [cV_sV, Pi.single_eq_of_ne h]) y]
  · rw [pFin_embInf, map_cornerGL_of_zero (sV v) (pFin E) (fun x => rfl) y]
end GlobalTheory.CompanionTheory.SplitInf
