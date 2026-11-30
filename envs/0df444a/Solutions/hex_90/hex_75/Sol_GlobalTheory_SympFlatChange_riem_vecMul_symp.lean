-- Prove2me | solution 1 for GlobalTheory.SympFlatChange.riem_vecMul_symp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:22:33.030348+00:00
-- url     : https://prove2.me/submissions/0989accd-efb1-4f1a-8e70-e14d8f5d7101

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_38.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapSymplecticTransformStatement
import Definitions.hex_f3.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatCoordsSymplecticPullbackForm
import Theorems.hex_e9.hex_53.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SiegelReframe_riem_eq_J


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SympFlatChange
namespace GlobalTheory.SympFlatChange
theorem _root_.solution {g : ℕ} (γ : Sp g) (x y : Fl g) :
    riem (x ᵥ* γ.mat) (y ᵥ* γ.mat) = riem x y := by
  have hγ : γ.mat * J (Fin g) ℝ * γ.matᵀ = J (Fin g) ℝ := SymplecticGroup.mem_iff.1 γ.2
  rw [riem_eq_J, riem_eq_J, ← dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec,
    mulVec_mulVec, hγ]
end GlobalTheory.SympFlatChange
