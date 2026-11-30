-- Prove2me | solution 1 for CompanionTheory.WaveGrid.nq_PStar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T07:08:36.884941+00:00
-- url     : https://prove2.me/submissions/5830da7c-7eab-453a-85fc-c78296bc32f1

import Definitions.hex_66.hex_cd.Def_Formalism_HermitianCurvature_LetterProductDoubleDegreeCount
import Definitions.hex_62.hex_f4.Def_Formalism_FormalDegreeBessel_StatementDS
import Definitions.hex_77.hex_f1.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_NqMovedExample
import Definitions.hex_7f.hex_93.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_PStarTie
import Theorems.hex_0e.hex_c7.Thm_CompanionTheory_WaveGrid_Pst_lamN
import Theorems.hex_fe.hex_48.Thm_CompanionTheory_WaveGrid_nq_onCut_pair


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
    (lam : Fin (2 * P.r + P.k + 1) → ℝ) (c g b : ℝ) (hL : PairData P l (lamN lam) c g b) (Y : Finset ℝ)
    (hY : ∀ y ∈ Y, I.OnCut P.u P.u' l y) : NQ P (PStar lam c) Y (nqΛ P b) := by
  intro y hy
  have h := (nq_onCut_pair P hOK l hl1 hlk hk (lamN lam) c g b hL y (hY y hy)).2
  rw [Pst_lamN, Pst_lamN] at h
  have hb : 0 ≤ b := by linarith [hL.b_ge_three]
  have hTT : 0 < P.T * P.T' := mul_pos hOK.T_pos hOK.T'_pos
  rw [nqΛ, Real.sq_sqrt (by positivity)]
  exact h
end CompanionTheory.WaveGrid
