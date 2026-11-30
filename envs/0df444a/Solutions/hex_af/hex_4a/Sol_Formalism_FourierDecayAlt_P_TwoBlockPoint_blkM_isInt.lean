-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.TwoBlockPoint.blkM_isInt
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T18:25:17.490533+00:00
-- url     : https://prove2.me/submissions/f04da7e5-73c1-4366-8e86-50d3dfd66fc1

import Definitions.hex_ae.hex_a9.Def_Formalism_HermitianCurvature_ThetaExistenceInductiveFromPieces
import Definitions.hex_38.hex_55.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FirstKernelExplicitFormula
import Definitions.hex_6b.hex_71.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModulusLocallyConstant
import Definitions.hex_eb.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoBlockPoint
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_d2.hex_92.Thm_Formalism_FourierDecayAlt_P_A5x8_sec_fib
import Theorems.hex_6f.hex_93.Thm_Formalism_FourierDecayAlt_P_A5x8_sec_gl_coe
import Theorems.hex_ba.hex_cd.Thm_Formalism_FourierDecayAlt_P_A5x8_sec_left_eq
import Theorems.hex_96.hex_ac.Thm_Formalism_FourierDecayAlt_P_A5x8_sec_m_ext
import Theorems.hex_ba.hex_c6.Thm_Formalism_FourierDecayAlt_P_A5x8_sec_mem_int
import Theorems.hex_9c.hex_14.Thm_Formalism_FourierDecayAlt_P_A5x8_sec_right_eq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val



set_option autoImplicit false
open Matrix Formalism.DoubleCosetMeasures Formalism.FourierDecayAlt.A5 Formalism.FourierDecayAlt.A6
open scoped ComplexConjugate
open Formalism.FourierDecayAlt.P.A5x8 (sec_m sec_m_ext sec_gl sec_gl_coe sec_fib sec_right_eq sec_left_eq sec_mem_int toCos)
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TwoBlockPoint
variable {K : Type} [CommRing K] {a s N : ℕ}
variable (hN : N = a + s) (A A' : Matrix (Fin a) (Fin a) K) (B B' : Matrix (Fin a) (Fin s) K)
    (C C' : Matrix (Fin s) (Fin a) K) (D D' : Matrix (Fin s) (Fin s) K)
namespace Formalism.FourierDecayAlt.P.TwoBlockPoint
theorem _root_.solution (R : Subring K) : IsInt R (blkM hN A B C D) ↔
      IsInt R A ∧ (∀ i j, B i j ∈ R) ∧ (∀ i j, C i j ∈ R) ∧ IsInt R D := by
  unfold IsInt
  constructor
  · intro h
    refine ⟨fun i j => ?_, fun i j => ?_, fun i j => ?_, fun i j => ?_⟩
    · simpa [blkM] using h (eN hN (Sum.inl i)) (eN hN (Sum.inl j))
    · simpa [blkM] using h (eN hN (Sum.inl i)) (eN hN (Sum.inr j))
    · simpa [blkM] using h (eN hN (Sum.inr i)) (eN hN (Sum.inl j))
    · simpa [blkM] using h (eN hN (Sum.inr i)) (eN hN (Sum.inr j))
  · rintro ⟨h1, h2, h3, h4⟩ x y
    obtain ⟨p, rfl⟩ := (eN hN).surjective x
    obtain ⟨q, rfl⟩ := (eN hN).surjective y
    rcases p with p | p <;> rcases q with q | q <;> simp [blkM, h1, h2, h3, h4]
end Formalism.FourierDecayAlt.P.TwoBlockPoint
