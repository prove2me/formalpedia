-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBB.blockPSD_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:42:19.434689+00:00
-- url     : https://prove2.me/submissions/cd0d11dc-6f40-4ed1-88e7-338d0fdc794e

import Definitions.hex_c5.hex_7e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBBStmt
import Definitions.hex_4f.hex_94.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPIntegralOfPlaces
import Definitions.hex_08.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JointInstanceTheoremA
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_83.hex_1b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PeriodLatticeFactsSplitOfGeneral
import Definitions.hex_08.hex_0e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PoissonJointFirstReduction
import Definitions.hex_39.hex_88.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleWordMemBoundedLetterLists
import Theorems.hex_be.hex_13.Thm_Formalism_FourierDecayAlt_P_B1_decay
import Theorems.hex_bc.hex_ae.Thm_Formalism_FourierDecayAlt_P_Dx1_psd_pull
import Theorems.hex_67.hex_9c.Thm_Formalism_FourierDecayAlt_P_JCx1_decay_psd_pull
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBB
open Finset Filter Topology NumberField MeasureTheory
open scoped ComplexConjugate
noncomputable section
open Classical
namespace Formalism.FourierDecayAlt.P.PBB
theorem _root_.solution {α X : Type} [DecidableEq α] (Y : Finset X) (f : X → α) (a w b : α → α → ℂ)
    (h : KB.BlockPSD (Y.image f) (Y.image f) a w b) :
    KB.BlockPSD Y Y (fun p q => a (f p) (f q)) (fun p q => w (f p) (f q)) (fun p q => b (f p) (f q)) := by
  unfold KB.BlockPSD at h ⊢
  have := Formalism.FourierDecayAlt.P.JCx1.decay.psd_pull _ _ h (Y.disjSum Y) (Sum.map f f) (by
    intro x hx
    rcases x with p | p
    · rw [Finset.inl_mem_disjSum] at hx
      rw [Sum.map_inl, Finset.inl_mem_disjSum]
      exact Finset.mem_image_of_mem f hx
    · rw [Finset.inr_mem_disjSum] at hx
      rw [Sum.map_inr, Finset.inr_mem_disjSum]
      exact Finset.mem_image_of_mem f hx)
  refine (congrArg (TB.PSDOn (Y.disjSum Y)) ?_).mp this
  funext x y
  rcases x with p | p <;> rcases y with q | q <;> rfl
end Formalism.FourierDecayAlt.P.PBB
