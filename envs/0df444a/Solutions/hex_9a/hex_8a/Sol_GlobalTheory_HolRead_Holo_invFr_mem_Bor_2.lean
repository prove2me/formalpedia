-- Prove2me | solution 2 for GlobalTheory.HolRead.Holo.invFr_mem_Bor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:18:08.307486+00:00
-- url     : https://prove2.me/submissions/b8faabcb-8083-4e60-a8e2-39db8294c603

import Mathlib
import Definitions.hex_36.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothReal
import Definitions.hex_69.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramSchmidtFlagDomainOrthonormalFramesStatement
import Definitions.hex_47.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableOnFramesOfKilledNilpotentDerivativ
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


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
namespace GlobalTheory.HolRead.Holo
theorem _root_.solution {b : Frame Ψ r} (hb : b ∈ Bor Ψ r) : invFr b ∈ Bor Ψ r := by
  intro τ
  have hu : IsUnit (mat b τ).det := (hb τ).1.isUnit
  refine ⟨(Matrix.isUnit_nonsing_inv_det (mat b τ) hu).ne_zero, fun a c hca => ?_⟩
  letI := Matrix.invertibleOfIsUnitDet _ hu
  have hT : (mat b τ).BlockTriangular id := fun i j hij => (hb τ).2 i j hij
  exact Matrix.blockTriangular_inv_of_blockTriangular hT hca
end GlobalTheory.HolRead.Holo
