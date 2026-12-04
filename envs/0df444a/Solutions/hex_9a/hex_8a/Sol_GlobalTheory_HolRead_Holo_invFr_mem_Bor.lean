-- Prove2me | solution 1 for GlobalTheory.HolRead.Holo.invFr_mem_Bor
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-04T03:08:24.8871+00:00
-- url     : https://prove2.me/submissions/67a9762d-5378-4eee-83bd-d986308af693

import Mathlib
import Definitions.hex_36.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothReal
import Definitions.hex_69.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramSchmidtFlagDomainOrthonormalFramesStatement
import Definitions.hex_47.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableOnFramesOfKilledNilpotentDerivativ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.HolRead Filter
open scoped Topology Classical
open GlobalTheory GlobalTheory.HolRead GlobalTheory.HolRead.Holo
variable {E : Type} [Field E] {Ψ : Finset (E →+* ℂ)} {r : ℕ}
theorem solution {b : Frame Ψ r} (hb : b ∈ Bor Ψ r) : invFr b ∈ Bor Ψ r := by
  intro τ
  obtain ⟨hd, ht⟩ := hb τ
  have hB : (mat b τ).BlockTriangular id := fun a c h => ht a c h
  haveI := (mat b τ).invertibleOfIsUnitDet (isUnit_iff_ne_zero.2 hd)
  have hBi := Matrix.blockTriangular_inv_of_blockTriangular hB
  refine ⟨?_, fun a c h => hBi h⟩
  show ((mat b τ)⁻¹).det ≠ 0
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  exact inv_ne_zero hd
