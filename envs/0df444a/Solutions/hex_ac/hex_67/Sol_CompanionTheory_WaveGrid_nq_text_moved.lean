-- Prove2me | solution 1 for CompanionTheory.WaveGrid.nq_text_moved
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T07:53:52.08431+00:00
-- url     : https://prove2.me/submissions/aee36e3c-273d-4102-a798-128c7f3afb93

import Definitions.hex_66.hex_cd.Def_Formalism_HermitianCurvature_LetterProductDoubleDegreeCount
import Definitions.hex_62.hex_f4.Def_Formalism_FormalDegreeBessel_StatementDS
import Definitions.hex_77.hex_f1.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_NqMovedExample
import Definitions.hex_7f.hex_93.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_PStarTie
import Theorems.hex_a0.hex_25.Thm_CompanionTheory_WaveGrid_movedData_of_hyp
import Theorems.hex_b7.hex_49.Thm_CompanionTheory_WaveGrid_nq_PStar
import Theorems.hex_fb.hex_60.Thm_CompanionTheory_WaveGrid_LamData_toPair
import Theorems.hex_bd.hex_c1.Thm_CompanionTheory_WaveGrid_MovedData_toPair


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.WaveGrid
open Formalism.FourierDecayAlt Finset GroundTheory.BlockD.FourierDecayAlt.WaveGridLiftGrid
namespace CompanionTheory.WaveGrid
theorem _root_.solution (P : M.Par) (hOK : P.OK) (l : ℕ) (hl1 : 1 ≤ l) (hlk : l ≤ P.k) (hk : 2 ≤ P.k)
    (lam : Fin (2 * P.r + P.k + 1) → ℝ) (c g b : ℝ) (h : HypLam P.k P.r lam c g b)
    (hu : HypType P.k P.r lam P.u b) (hmv : ∀ i, i ≠ l → P.u' i = P.u i) (hl : |P.u' l| ≤ b) (Y : Finset ℝ)
    (hY : ∀ y ∈ Y, I.OnCut P.u P.u' l y) : NQ P (PStar lam c) Y (nqΛ P b) :=
  nq_PStar P hOK l hl1 hlk hk lam c g b (movedData_of_hyp h hu hl1 hlk hmv hl).toPair Y hY
end CompanionTheory.WaveGrid
