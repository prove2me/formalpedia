-- Prove2me | solution 1 for GlobalTheory.HyperplaneLocBound.isOpen_offHyperplanes
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-24T00:54:42.664472+00:00
-- url     : https://prove2.me/submissions/17574527-366a-41af-8b99-da5647b1508c

import Mathlib
import Definitions.hex_dd.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocallyBoundedOffCoordinateHyperplanes

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Metric Filter Topology Set
open GlobalTheory GlobalTheory.HyperplaneLocBound
namespace GlobalTheory.HyperplaneLocBound
theorem _root_.solution (n a : ℕ) (ρ : ℝ) :
    IsOpen {z : Fin n → ℂ | z ∈ ball (0 : Fin n → ℂ) ρ ∧ ∀ k : Fin n, (k : ℕ) < a → z k ≠ 0} := by
  have : {z : Fin n → ℂ | z ∈ ball (0 : Fin n → ℂ) ρ ∧ ∀ k : Fin n, (k : ℕ) < a → z k ≠ 0} =
      ball 0 ρ ∩ ⋂ k ∈ (Finset.univ.filter fun k : Fin n => (k : ℕ) < a),
        (fun z : Fin n → ℂ => z k) ⁻¹' {0}ᶜ := by
    ext z; simp
  rw [this]
  exact isOpen_ball.inter (isOpen_biInter_finset fun k _ =>
    (continuous_apply k).isOpen_preimage _ isOpen_compl_singleton)
end GlobalTheory.HyperplaneLocBound
