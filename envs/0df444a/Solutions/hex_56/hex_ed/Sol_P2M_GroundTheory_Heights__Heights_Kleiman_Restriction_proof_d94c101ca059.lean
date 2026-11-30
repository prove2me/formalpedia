-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_Restriction_proof_d94c101ca059
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T09:03:13.119877+00:00
-- url     : https://prove2.me/submissions/d4264256-47d3-465f-8b38-6de4766bcf12

import Mathlib
import Definitions.hex_17.hex_eb.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_RestrictionBundle
import Definitions.hex_7a.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PRestriction
import Theorems.hex_a3.hex_51.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_exists_restrictData_isVeryAmpleBy_3c9207662ab4
import Theorems.hex_19.hex_c9.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_algHom_ratio_self_39a1530ef58d
import Theorems.hex_5e.hex_c6.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_primeOf_le_primeOf_of_algHom_fbeaa6bb09ff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial
noncomputable section
universe u w
variable {k : Type u} [Field k] {Ω : Type w} [Field Ω] [Algebra k Ω] {K' : Type w} [Field K']
  [Algebra k K'] {N : ℕ} {x : Fin (N + 1) → Ω} {y : Fin (N + 1) → K'}
namespace GroundTheory.Heights₂.Heights.Kleiman
namespace Restriction
theorem _root_.solution : Restriction.Statement.{u, w} := by
  intro k _ Ω _ _ N x Nb r h hV pp _ _ _ j hj _ K' _ _ ψ _ hxy
  have hsp := primeOf_le_primeOf_of_algHom hj ψ
  have hyj : (fun i => ψ (ratio hj i)) j ≠ 0 := by
    show ψ (ratio hj j) ≠ 0
    rw [algHom_ratio_self]; exact one_ne_zero
  exact exists_restrictData_isVeryAmpleBy hsp hxy (singleChart hyj) Nb h hV
end Restriction
end GroundTheory.Heights₂.Heights.Kleiman
