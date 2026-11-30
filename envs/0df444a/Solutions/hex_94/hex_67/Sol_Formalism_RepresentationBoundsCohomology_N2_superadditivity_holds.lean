-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.N2.superadditivity_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T18:58:31.375518+00:00
-- url     : https://prove2.me/submissions/cd75a85e-18ab-488d-ad9e-c3073d4ff0fa

import Definitions.hex_6d.hex_fa.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_Statement
import Definitions.hex_ab.hex_37.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_ResidueQuotientHolds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.N2
namespace Formalism.RepresentationBoundsCohomology.N2
theorem _root_.solution : StatASuper := by
  unfold StatASuper
  intro ℓ _ r s
  unfold aH
  have hd : ℓ ^ (padicValNat ℓ r.factorial + padicValNat ℓ s.factorial) ∣ (r + s).factorial := by
    rw [pow_add]
    exact (Nat.mul_dvd_mul pow_padicValNat_dvd pow_padicValNat_dvd).trans
      (Nat.factorial_mul_factorial_dvd_factorial_add r s)
  have h := (padicValNat_dvd_iff_le (Nat.factorial_ne_zero _)).mp hd
  omega
end Formalism.RepresentationBoundsCohomology.N2
