-- Prove2me | solution 1 for DiscreteGroups.sglob.DzFp.permConj_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T05:50:12.904804+00:00
-- url     : https://prove2.me/submissions/270da8b3-60d4-4de3-8d20-36b74bbd4b1d

import Mathlib
import Definitions.hex_cf.hex_19.Def_Development_DiscreteGroups_GlobalIrreducibility_DzRedTil
import Definitions.hex_c4.hex_a7.Def_GroundTheory_AutomorphicForms_FiniteBruhat
import Definitions.hex_cf.hex_c5.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFpMat
import Theorems.hex_16.hex_61.Thm_GroundTheory_Automorphic_mul_permGL_apply
import Theorems.hex_11.hex_9e.Thm_GroundTheory_Automorphic_permGL_mul_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.SmGL GlobalTheory.Whittaker GlobalTheory.LocLanglands DiscreteGroups.sglob.DzRed
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzFp
variable {k : Type} [Field k]
namespace DiscreteGroups.sglob.DzFp
theorem _root_.solution {n : ℕ} (σ : Equiv.Perm (Fin n)) (M : GL (Fin n) k) (r c : Fin n) :
    (((GroundTheory.Automorphic.permGL k σ)⁻¹ * M * GroundTheory.Automorphic.permGL k σ : GL (Fin n) k) :
      Matrix (Fin n) (Fin n) k) r c = (M : Matrix (Fin n) (Fin n) k) (σ r) (σ c) := by
  rw [← map_inv, Units.val_mul, Units.val_mul, GroundTheory.Automorphic.mul_permGL_apply,
    GroundTheory.Automorphic.permGL_mul_apply, inv_inv]
end DiscreteGroups.sglob.DzFp
