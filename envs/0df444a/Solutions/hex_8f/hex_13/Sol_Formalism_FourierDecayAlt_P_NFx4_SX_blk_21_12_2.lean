-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.NFx4.SX.blk_21_12
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T05:11:47.990275+00:00
-- url     : https://prove2.me/submissions/184ca08c-13e5-4e84-a38a-d6a5d94d3684

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_6e.hex_0d.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_term_21_12

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4 Formalism.FourierDecayAlt.P.NFx4.SX
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.NF Formalism.REAL Formalism.QuantumDeterminants
noncomputable section
variable {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A]
variable {d : Q.NFData P A} (hd : Hyp d)
include hd
namespace Formalism.FourierDecayAlt.P.NFx4.SX
theorem _root_.solution (Y Y' : ℂ) (ρ : M.Ty P) :
    Pj d.κ ρ * (d.weightedSumBis Y * d.S12 Y') * Pj d.κ ρ = ∑ m ∈ Icc 1 (P.k - 1),
      (if h : ∃ τ, M.Up P m τ ρ then M.xEx P {m} h.choose Y * M.xEx P {m} h.choose Y' else 0) •
        (d.SS m * star (d.SS m) * Pj d.κ ρ) := by
  unfold Q.NFData.weightedSumBis Q.NFData.S12
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun i hi => term_21_12 hd Y Y' ρ i m hi hm]
  simp only [Finset.sum_ite_eq']
  exact Finset.sum_congr rfl fun m hm => if_pos hm
end Formalism.FourierDecayAlt.P.NFx4.SX
