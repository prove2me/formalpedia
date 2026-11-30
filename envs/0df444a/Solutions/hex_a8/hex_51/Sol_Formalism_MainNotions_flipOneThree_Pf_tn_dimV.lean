-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.tn_dimV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:14:23.956383+00:00
-- url     : https://prove2.me/submissions/ccf73d6e-a282-4ccc-8bfc-4822ab191abe

import Definitions.hex_fc.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FactorsLEOfIndex
import Definitions.hex_e3.hex_0e.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FinrankTensor
import Definitions.hex_dc.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_InvariantSectionsTransportGL
import Definitions.hex_0e.hex_12.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_Tensor
import Theorems.hex_0f.hex_db.Thm_Formalism_MainNotions_G_LatticeSystems_kp_lamAt_antitone
import Theorems.hex_e4.hex_63.Thm_Formalism_MainNotions_flipOneThree_Pf_finrank_tensor


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.LatticeSystems Formalism.GradedWeylDivisibility MvPolynomial
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution (Kf : Type) [Field Kf] {n' m : ℕ} (lam0 : Fin n' → Fin (m + 1) → ℤ) (hDom : IsDominant lam0) :
    dimV Kf lam0 = ∏ s, Module.finrank Kf (dualWeyl Kf (m + 1) (m + 1) (nuOf (lamAt lam0 s))) := by
  have hanti := kp_lamAt_antitone lam0 hDom
  unfold dimV Vsp
  have e : (fun s => if Antitone (lamAt lam0 s) then dualWeyl Kf (m + 1) (m + 1) (nuOf (lamAt lam0 s)) else ⊥) =
      fun s => dualWeyl Kf (m + 1) (m + 1) (nuOf (lamAt lam0 s)) := by
    funext s
    rw [if_pos (hanti s)]
  rw [e]
  exact finrank_tensor Kf (Fin n') (m + 1) (m + 1) _
end Formalism.MainNotions.flipOneThree.Pf
