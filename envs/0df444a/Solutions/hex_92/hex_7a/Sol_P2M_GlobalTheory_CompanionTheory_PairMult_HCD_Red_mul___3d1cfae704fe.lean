-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_PairMult_HCD_Red_mul___3d1cfae704fe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T08:07:17.322159+00:00
-- url     : https://prove2.me/submissions/2dd55b01-1c26-4c7f-804c-c1082d17cba1

import Mathlib
import Definitions.hex_35.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InjectiveWedgeHighestCoefficient
import Definitions.hex_c7.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvaluationGenerator
import Theorems.hex_b5.hex_a6.Thm_GlobalTheory_CompanionTheory_PairMult_HCD_JJ_mul
import Theorems.hex_02.hex_7c.Thm_GlobalTheory_CompanionTheory_PairMult_HCD_Low_red_mul
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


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
theorem _root_.solution (hm : Monotone lev) {a : FreeAlgebra ℂ (Bool × Fin n × Fin n)} (h : Red lev a)
    (p : Bool × Fin n × Fin n) : Red lev (a * FreeAlgebra.ι ℂ p) := by
  obtain ⟨u, hu, h⟩ := h
  obtain ⟨u', hu', h'⟩ := hu.red_mul hm p
  refine ⟨u', hu', fun V _ _ E1 E2 hE => ?_⟩
  have := (JJ (NV lev E1 E2)).add_mem (JJ_mul _ (h V E1 E2 hE) (ev2 E1 E2 (FreeAlgebra.ι ℂ p)))
    (h' V E1 E2 hE)
  rw [map_mul] at this ⊢
  convert this using 1
  rw [sub_mul]; abel
end Red
end GlobalTheory.CompanionTheory.PairMult.HCD
