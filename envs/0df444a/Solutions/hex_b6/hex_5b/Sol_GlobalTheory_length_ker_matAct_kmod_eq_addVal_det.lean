-- Prove2me | solution 1 for GlobalTheory.length_ker_matAct_kmod_eq_addVal_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:30:34.79437+00:00
-- url     : https://prove2.me/submissions/e0beaf2d-58a8-4fa8-bdc3-9653bc5d2c22

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_e5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthCommensurableSpanSpanOfDetNeZero
import Definitions.hex_2f.hex_49.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthKerMatActKmodEqAddValDet
import Theorems.hex_e3.hex_21.Thm_GlobalTheory_nonempty_coker_equiv_ker_matAct
import Theorems.hex_7a.hex_4d.Thm_GlobalTheory_length_ker_matAct_eq_top
import Theorems.hex_5f.hex_c3.Thm_GlobalTheory_LengthCokernelInjective_length_coker
import Theorems.hex_96.hex_a9.Thm_GlobalTheory_RelativeLengthSpanDet_length_coker
import Theorems.hex_28.hex_20.Thm_GlobalTheory_SignedLengthLogDet_length_coker
import Theorems.hex_f4.hex_26.Thm_GlobalTheory_SignedLengthOrdFracDet_length_coker
import Theorems.hex_57.hex_ff.Thm_GlobalTheory_SignedLengthTower_length_coker


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Formalism.MainNotions.BlochKatoReduction Formalism.BasicNotions
namespace GlobalTheory
theorem _root_.solution :
    ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (a : ℕ)
      (Φ : Matrix (Fin a) (Fin a) O),
      Module.length O (LinearMap.ker (Formalism.MainNotions.BlochKatoReduction.matAct (M := Formalism.BasicNotions.KmodO O) Φ)) =
        IsDiscreteValuationRing.addVal O Φ.det := by
  intro O _ _ _ a Φ
  by_cases h : Φ.det = 0
  · rw [length_ker_matAct_eq_top Φ h, h, IsDiscreteValuationRing.addVal_zero]
  · obtain ⟨e⟩ := nonempty_coker_equiv_ker_matAct Φ h
    rw [← e.length_eq]
    exact RelativeLengthSpanDet.length_coker Φ
end GlobalTheory
