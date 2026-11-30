-- Prove2me | solution 1 for Formalism.L2.G.Pend.ordP_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:40:29.209407+00:00
-- url     : https://prove2.me/submissions/5cf03553-5b6f-444a-b427-47da68ffa5a4

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_80.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_EdgePlane
import Definitions.hex_d1.hex_03.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DetOfColSpanEq
import Theorems.hex_fc.hex_7c.Thm_Formalism_L2_G_Pend_unit_mul_zpow_congr_zpow
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem
variable (W : Type) {Qq : Type} [CommRing W] [Field Qq] [Algebra W Qq]
variable {W}
namespace Formalism.L2.G.Pend
theorem _root_.solution [IsDomain W] [IsFractionRing W Qq] {p : ℕ} (hp : Irreducible (p : W)) (n : ℤ) (u : Wˣ) :
    ordP W p (algebraMap W Qq u * (p : Qq) ^ n) = n := by
  have hex : ∃ n' : ℤ, ∃ u' : Wˣ, algebraMap W Qq u * (p : Qq) ^ n = algebraMap W Qq u' * (p : Qq) ^ n' :=
    ⟨n, u, rfl⟩
  rw [ordP, dif_pos hex]
  obtain ⟨u', hu'⟩ := hex.choose_spec
  exact (unit_mul_zpow_congr_zpow hp hu').symm
end Formalism.L2.G.Pend
