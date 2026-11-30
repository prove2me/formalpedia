-- Prove2me | solution 1 for GlobalTheory.CongTorsion.eq_zero_of_forall_pow_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:58:34.10221+00:00
-- url     : https://prove2.me/submissions/47f063bc-f696-4e96-bfd2-2d2514037e8b

import Mathlib
import Definitions.hex_3a.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolyApproxZeroPadic
import Definitions.hex_1c.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PrincipalCongruencePrimePowTorsionFree

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Cong
open GlobalTheory GlobalTheory.CongTorsion
open Finset
variable {R : Type} [CommRing R] {a : ℕ}
namespace GlobalTheory.CongTorsion
theorem _root_.solution [IsDomain R] [IsDiscreteValuationRing R] {c b : R}
    (hc : ¬ IsUnit c) (h : ∀ N, c ^ N ∣ b) : b = 0 := by
  by_contra hb
  obtain ⟨n, hn⟩ := FiniteMultiplicity.of_not_isUnit hc hb
  exact hn (h _)
end GlobalTheory.CongTorsion
