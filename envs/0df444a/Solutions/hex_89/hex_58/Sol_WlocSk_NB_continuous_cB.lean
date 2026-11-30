-- Prove2me | solution 1 for WlocSk.NB.continuous_cB
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T01:00:13.259347+00:00
-- url     : https://prove2.me/submissions/cd73fad1-a553-4975-990c-67af465e13b6

import Definitions.hex_f3.hex_98.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_DDMulApply
import Definitions.hex_3e.hex_b9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_NilpotentChartRightInverse
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open Matrix Formalism.QuantumDeterminants WlocSk WlocSk.NB

theorem aux_mk {k r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ) (B : Matrix (Fin r) (Fin (k + 1)) ℂ) (C : Matrix (Fin r) (Fin r) ℂ)
    (E : Matrix (Fin (k + 1)) (Fin r) ℂ) (F : Matrix (Fin r) (Fin r) ℂ) (p q : WlocSk.NB.Ix k r) :
    mkM A B C E F (WlocSk.NB.pos k r p) (WlocSk.NB.pos k r q) = WlocSk.NB.blk A B C E F p q := by
  have h : ∀ s, (WlocSk.NB.posE k r).symm (WlocSk.NB.pos k r s) = s := fun s => (WlocSk.NB.posE k r).symm_apply_apply s
  unfold WlocSk.NB.mkM
  rw [h, h]
theorem aux_ccA {k r : ℕ} : Continuous (cA (k := k) (r := r)) := by
  refine continuous_matrix (fun a b => ?_)
  unfold WlocSk.NB.cA
  split_ifs
  · exact continuous_apply _
  · exact continuous_const
  · exact continuous_const

theorem aux_ccB {k r : ℕ} : Continuous (cB (k := k) (r := r)) :=
  continuous_matrix (fun a j => continuous_apply _)

theorem aux_ccF {k r : ℕ} : Continuous (cF (k := k) (r := r)) := by
  unfold WlocSk.NB.cF
  exact (aux_ccA.matrix_adjugate).matrix_conjTranspose

theorem aux_ccE {k r : ℕ} : Continuous (cE (k := k) (r := r)) := by
  unfold WlocSk.NB.cE
  exact (continuous_const.matrix_mul ((aux_ccB.matrix_conjTranspose).matrix_mul aux_ccF)).neg
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants
noncomputable section
open WlocSk WlocSk.NB
variable {k r : ℕ}
theorem _root_.solution : Continuous (cB (k := k) (r := r))  := by
  exact aux_ccB

