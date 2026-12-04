-- Prove2me | solution 1 for CompanionTheory.WaveGrid.grids_PStar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T16:51:10.966139+00:00
-- url     : https://prove2.me/submissions/6d96d3ea-e003-44ee-9944-b081bed3d462

import Definitions.hex_43.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ShiftAtRExistsEq
import Definitions.hex_b2.hex_ad.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_FourLeOfFive
import Definitions.hex_7f.hex_93.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_PStarTie
import Definitions.hex_1b.hex_d6.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_GridsText
import Theorems.hex_0e.hex_c7.Thm_CompanionTheory_WaveGrid_Pst_lamN
import Theorems.hex_10.hex_47.Thm_CompanionTheory_WaveGrid_grids_text
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.WaveGrid
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP2 Formalism.FourierDecayAlt.P.CutBPEq
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
namespace CompanionTheory.WaveGrid
theorem _root_.solution (p : KB.Pl P Wp Wq) (lam : Fin (2 * P.r + P.k + 1) → ℝ) (c g b : ℝ)
    (hL : PairData P p.l0 (lamN lam) c g b)
    (hlen : 15 * ((P.r : ℝ) + 1) * (2 * P.r + 1) ≤ |P.u p.l0 - P.u' p.l0|) :
    TBBx5.WaveGrid p (PStar lam c) (gridY P p.l0 (3 * (P.r + 1))) (gridΛ P b (3 * (P.r + 1))) 3 (3 * (P.r + 1)) ∧
      TBBx5.LiftGrid p (PStar lam c) (gridY P p.l0 (3 * (P.r + 1))) (gridΛ P b (3 * (P.r + 1))) 3
        (3 * (P.r + 1)) := by
  have e : GroundTheory.BlockD.FourierDecayAlt.WaveGridLiftGrid.Pst P.k P.r (lamN lam) c = PStar lam c :=
    funext fun y => Pst_lamN P.k P.r lam c y
  rw [← e]
  refine grids_text p 3 (3 * (P.r + 1)) (by omega) (lamN lam) c g b hL (le_trans (le_of_eq ?_) hlen)
  push_cast
  ring
end CompanionTheory.WaveGrid
