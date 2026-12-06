-- Prove2me | solution 1 for CompanionTheory.WaveGrid.MomL.meas_mnr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T02:54:15.454225+00:00
-- url     : https://prove2.me/submissions/84d2c99a-91c9-4968-a281-f8625deafb70

import Definitions.hex_29.hex_5a.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_BigCellDerivativeExpansionOfIsDSOfCoefOf
import Mathlib
import Definitions.hex_8a.hex_2c.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_ProductMoment
import Theorems.hex_e6.hex_7f.Thm_Formalism_FourierDecayAlt_P_PBJ_Dens_ptMatN_bigPt
import Theorems.hex_4b.hex_67.Thm_Formalism_FourierDecayAlt_P_PBM_hMat_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset CompanionTheory.WaveGrid.Ball
open scoped InnerProductSpace ENNReal
noncomputable section
open CompanionTheory CompanionTheory.WaveGrid CompanionTheory.WaveGrid.MomL
namespace CompanionTheory.WaveGrid.MomL
theorem _root_.solution {r j : ℕ} (hj : j ≤ r) : Measurable fun c : Fin (r + 1) → ℂ => mnr hj (TBB.bigPt r c) := by
  have e : (fun c : Fin (r + 1) → ℂ => mnr hj (TBB.bigPt r c)) =
      fun c => ∏ a : Fin (j + 1), c (Fin.castLE (by omega) a) := by
    funext c
    unfold mnr
    rw [show D.ptMatN (TBB.bigPt r c) (r + 1) = _ from Formalism.FourierDecayAlt.P.PBJ.Dens.ptMatN_bigPt c, Formalism.FourierDecayAlt.P.PBM.hMat_one,
      Matrix.submatrix_diagonal _ _ (Fin.castLE_injective _), Matrix.det_diagonal]
    rfl
  rw [e]
  exact Finset.measurable_prod _ fun a _ => measurable_pi_apply _
end CompanionTheory.WaveGrid.MomL
