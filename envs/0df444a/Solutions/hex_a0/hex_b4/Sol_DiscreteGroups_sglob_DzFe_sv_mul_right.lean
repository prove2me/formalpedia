-- Prove2me | solution 1 for DiscreteGroups.sglob.DzFe.sv_mul_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:01:21.274211+00:00
-- url     : https://prove2.me/submissions/313da406-bcad-4f07-b03c-c24a8a092305

import Mathlib
import Definitions.hex_5d.hex_09.Def_Development_DiscreteGroups_GlobalIrreducibility_DzLcFin
import Definitions.hex_60.hex_79.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFeSv
import Theorems.hex_4d.hex_b6.Thm_DiscreteGroups_sglob_DzFe_rho_inv_mul_apply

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
theorem _root_.solution (x : Mt g (m + 1)) (a : Gn g (m + 1)) (v : τ) :
    sv ψ₀ τ (x * (a : Mt g (m + 1))) v = sv ψ₀ τ x (τ.ρ a v) := by
  unfold sv
  refine Fintype.sum_equiv (Equiv.mulLeft a) _ _ (fun y => ?_)
  rw [Equiv.coe_mulLeft]
  beta_reduce
  rw [Units.val_mul, ← Matrix.mul_assoc, _root_.mul_inv_rev, rho_inv_mul_apply]
end DiscreteGroups.sglob.DzFe
