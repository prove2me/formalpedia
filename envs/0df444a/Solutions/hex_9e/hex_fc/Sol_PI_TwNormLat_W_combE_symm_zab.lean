-- Prove2me | solution 1 for PI.TwNormLat.W.combE_symm_zab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-25T10:31:06.874885+00:00
-- url     : https://prove2.me/submissions/77b9c18d-4b72-46a2-b4b6-66d1a6e0a130

import Definitions.hex_aa.hex_1b.Def_Formalism_PeriodIntegrals_TwNormLat
import Definitions.hex_18.hex_77.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TwistedNormLattice_CombinationEquivInvMemUnipotentFlagGroup
import Theorems.hex_18.hex_bc.Thm_PI_TwNormLat_W_combE_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open PI PI.TwNormLat PI.TwNormLat.W
variable {K : Type} [Field K] {n : ℕ}
namespace PI.TwNormLat.W
theorem _root_.solution {b : Fin n → Fin n → K} (hb : UT b) (hd : ∀ l, b l l ≠ 0) (k0 : ℕ) (v : Fin n → K)
    (hv : Zab k0 v) : Zab k0 ((combE hb hd).symm v) := by
  have h := combE_apply hb hd ((combE hb hd).symm v)
  rw [LinearEquiv.apply_symm_apply] at h
  refine comb_reflect hb hd _ k0 ?_
  rw [← h]
  exact hv
end PI.TwNormLat.W
