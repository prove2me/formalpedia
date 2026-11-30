-- Prove2me | solution 1 for WlocSk.NB.mk_blocks
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T01:00:16.734821+00:00
-- url     : https://prove2.me/submissions/7b067938-246e-4d0a-ab2c-08800ed5188d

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
theorem _root_.solution {g : Mx k r} (hc : ColB g) : mkM (bA g) (bB g) (bC g) (bE g) (bF g) = g  := by
  have key : ∀ p q : WlocSk.NB.Ix k r, mkM (bA g) (bB g) (bC g) (bE g) (bF g) (WlocSk.NB.pos k r p) (WlocSk.NB.pos k r q)
      = g (WlocSk.NB.pos k r p) (WlocSk.NB.pos k r q) := by
    intro p q
    rw [aux_mk]
    rcases p with a | j | a <;> rcases q with b | c | b
    · rfl
    · rfl
    · rfl
    · exact (hc.wa j b).symm
    · exact (hc.ww j c).symm
    · rfl
    · exact (hc.sa a b).symm
    · exact (hc.sw a c).symm
    · rfl
  ext i j
  obtain ⟨p, rfl⟩ := (WlocSk.NB.posE k r).surjective i
  obtain ⟨q, rfl⟩ := (WlocSk.NB.posE k r).surjective j
  exact key p q

