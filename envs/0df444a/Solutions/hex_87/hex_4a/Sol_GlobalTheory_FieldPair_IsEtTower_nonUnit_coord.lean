-- Prove2me | solution 1 for GlobalTheory.FieldPair.IsEtTower.nonUnit_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T13:07:44.878312+00:00
-- url     : https://prove2.me/submissions/d553ac67-3f4d-4c03-8f12-3fa6b87e4e7f

import Mathlib
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_bc.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DominatesIffIsLocalHom
import Theorems.hex_5e.hex_5f.Thm_GlobalTheory_FieldPair_nonUnit_coe_iff
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FieldPair
variable {k K L : Type} [Field k] [Field K] [Field L]
namespace GlobalTheory.FieldPair
namespace IsEtTower
theorem _root_.solution {cK : k →+* K} {R : Subring K} {cL : k →+* L} {T : Subring L}
    {r : ℕ} {ι : R →+* T} {ψ : T →+* R} {τ : Fin r → T} (h : IsEtTower cK R cL T ι ψ τ)
    (i : Fin r) : NonUnit T (τ i) := by
  rw [nonUnit_coe_iff]
  intro hu
  have := hu.map ψ
  rw [h.zero] at this
  exact not_isUnit_zero this
end IsEtTower
end GlobalTheory.FieldPair
