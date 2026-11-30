-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConeHaar.Chol.lead_mul_invRoot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:35:05.960361+00:00
-- url     : https://prove2.me/submissions/ec814169-5bb7-440d-93f2-84bd174156c4

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_52.hex_41.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeMeas
import Definitions.hex_49.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothCholeskyFactor
import Theorems.hex_75.hex_d5.Thm_GlobalTheory_CompanionTheory_ConeHaar_Chol_lead_pos
import Theorems.hex_54.hex_5f.Thm_GlobalTheory_CompanionTheory_ConeHaar_Chol_lead_eq
import Theorems.hex_9e.hex_5b.Thm_GlobalTheory_CompanionTheory_ConeHaar_Chol_root_mul_invRoot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Topology Filter
open scoped ContDiff ENNReal ComplexOrder Pointwise
open PositivityTheory.RgTw (Mat G hb)
open PositivityTheory.RgBcC
open GlobalTheory.CompanionTheory.ConeHaar
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeHaar GlobalTheory.CompanionTheory.ConeHaar.Chol
variable {n m k : ℕ}
namespace GlobalTheory.CompanionTheory.ConeHaar.Chol
theorem _root_.solution {P : Mat (n + 1)} (hP : P.PosDef) :
    P 0 0 * ((invRoot P : ℂ) * (invRoot P : ℂ)) = 1 := by
  have h : (P 0 0).re * (invRoot P * invRoot P) = 1 := by
    have h1 := root_mul_invRoot hP
    have h2 := Real.mul_self_sqrt (lead_pos hP).le
    calc (P 0 0).re * (invRoot P * invRoot P)
        = (Real.sqrt (P 0 0).re * Real.sqrt (P 0 0).re) * (invRoot P * invRoot P) := by rw [h2]
      _ = (Real.sqrt (P 0 0).re * invRoot P) * (Real.sqrt (P 0 0).re * invRoot P) := by ring
      _ = 1 := by rw [h1]; ring
  rw [← lead_eq hP]
  exact_mod_cast h
end GlobalTheory.CompanionTheory.ConeHaar.Chol
