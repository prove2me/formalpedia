-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PairMult.HCD.Red.congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T20:39:11.39468+00:00
-- url     : https://prove2.me/submissions/e0733842-6437-490f-85ab-068fc163170e

import Mathlib
import Definitions.hex_35.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InjectiveWedgeHighestCoefficient
import Definitions.hex_c7.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvaluationGenerator
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PairMult GlobalTheory.CompanionTheory.PairMult.HCD
open Formalism.REAL (GlRel)
open CompanionTheory.D.LK (Pos)
variable {n : ℕ}
variable {lev : Fin n → ℕ}
namespace GlobalTheory.CompanionTheory.PairMult.HCD
namespace Red
theorem _root_.solution {a a' : FreeAlgebra ℂ (Bool × Fin n × Fin n)} (h : Red lev a)
    (he : ∀ (V : Type) [AddCommGroup V] [Module ℂ V]
      (E1 E2 : Fin n → Fin n → Module.End ℂ V), PairRel E1 E2 → ev2 E1 E2 a' = ev2 E1 E2 a) :
    Red lev a' := by
  obtain ⟨u, hu, h⟩ := h
  exact ⟨u, hu, fun V _ _ E1 E2 hE => he V E1 E2 hE ▸ h V E1 E2 hE⟩
end Red
end GlobalTheory.CompanionTheory.PairMult.HCD
