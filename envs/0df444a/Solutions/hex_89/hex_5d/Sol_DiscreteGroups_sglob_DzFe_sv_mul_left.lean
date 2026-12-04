-- Prove2me | solution 1 for DiscreteGroups.sglob.DzFe.sv_mul_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T00:14:20.383397+00:00
-- url     : https://prove2.me/submissions/6ba9f503-4eb1-4cba-961b-1df73245bd0d

import Mathlib
import Definitions.hex_5d.hex_09.Def_Development_DiscreteGroups_GlobalIrreducibility_DzLcFin
import Definitions.hex_60.hex_79.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFeSv
import Theorems.hex_d3.hex_3d.Thm_DiscreteGroups_sglob_DzFe_rho_mul_inv_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open GlobalTheory.GLq Matrix
open scoped Classical
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzFe
variable {g : ℕ} [Fact g.Prime] {m : ℕ}
variable (ψ₀ : AddChar (ZMod g) Circle) (τ : FDRep ℂ (Gn g (m + 1)))
namespace DiscreteGroups.sglob.DzFe
theorem _root_.solution (a : Gn g (m + 1)) (x : Mt g (m + 1)) (v : τ) :
    sv ψ₀ τ ((a : Mt g (m + 1)) * x) v = τ.ρ a (sv ψ₀ τ x v) := by
  unfold sv
  rw [map_sum]
  refine Fintype.sum_equiv (Equiv.mulRight a) _ _ (fun y => ?_)
  have ht : trace ((a : Mt g (m + 1)) * x * (y : Mt g (m + 1))) =
      trace (x * ((y * a : Gn g (m + 1)) : Mt g (m + 1))) := by
    rw [Units.val_mul, ← Matrix.mul_assoc, Matrix.trace_mul_comm (x * (y : Mt g (m + 1))), ← Matrix.mul_assoc]
  rw [Equiv.coe_mulRight]
  beta_reduce
  rw [map_smul, _root_.mul_inv_rev, rho_mul_inv_apply, ht]
end DiscreteGroups.sglob.DzFe
