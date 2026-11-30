-- Prove2me | solution 1 for DiscreteGroups.sglob.DzType.Kon.aC_mod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:22:21.299829+00:00
-- url     : https://prove2.me/submissions/96cea73a-2296-4797-900f-b0038216a21f

import Mathlib
import Definitions.hex_98.hex_f3.Def_Development_DiscreteGroups_GlobalIrreducibility_DzKFour
import Definitions.hex_d6.hex_cd.Def_Development_DiscreteGroups_GlobalIrreducibility_MassEqZeroOfNotPrimary
import Theorems.hex_ad.hex_d5.Thm_DiscreteGroups_sglob_DzType_Kon_theta_pow_N


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL
noncomputable section
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType DiscreteGroups.sglob.DzType.Kon
variable {F : Type} [Field F] [Finite F]
namespace DiscreteGroups.sglob.DzType.Kon
theorem _root_.solution {n : ℕ} (θ : AlgebraicClosure F →* ℂ) (h : AlgebraicClosure F → ℂ) (l : ℕ) :
    aC n θ h (l % (Nat.card F ^ n - 1)) = aC n θ h l := by
  unfold aC
  congr 1
  refine finsum_mem_congr rfl fun β hβ => ?_
  have e := theta_pow_N θ hβ
  conv_rhs => rw [← Nat.mod_add_div l (Nat.card F ^ n - 1), pow_add, pow_mul, e, one_pow, mul_one]
end DiscreteGroups.sglob.DzType.Kon
