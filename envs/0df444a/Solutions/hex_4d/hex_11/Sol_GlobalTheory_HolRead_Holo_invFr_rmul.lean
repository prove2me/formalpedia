-- Prove2me | solution 1 for GlobalTheory.HolRead.Holo.invFr_rmul
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-04T03:05:22.650533+00:00
-- url     : https://prove2.me/submissions/62048a73-859d-4d56-ab8b-de8226c0c31e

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
theorem solution {x : Frame Ψ r} (hx : ∀ τ, (mat x τ).det ≠ 0) : rmul (invFr x) x = oneFr Ψ r := by
  funext τ
  show (mat (invFr x) τ * mat x τ : Matrix (Fin r) (Fin r) ℂ) = (1 : Matrix (Fin r) (Fin r) ℂ)
  exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (hx τ))
