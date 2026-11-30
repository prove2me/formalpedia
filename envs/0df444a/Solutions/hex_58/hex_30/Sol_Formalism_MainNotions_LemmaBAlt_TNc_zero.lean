-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.TNc_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T13:00:46.773887+00:00
-- url     : https://prove2.me/submissions/cf37a686-668d-4e6b-bbeb-953a11ecb5ae

import Definitions.hex_ca.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ColOKOfPath
import Definitions.hex_b5.hex_06.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_EqEmptyIffSplit
import Definitions.hex_94.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_WedgeSplitTan
import Theorems.hex_d0.hex_41.Thm_Formalism_MainNotions_LemmaBAlt_extOne_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
open B2
variable {N r K : ℕ} (R : Type) [CommRing R]
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution (mu : Fin (N + 1) → Fin (r + K) → ℤ) (c : ℤ) (J' : Finset (Fin K)) :
    TNc R mu c 0 J' = extOne J' :=
  extOne_map (rename (tanVar (r := r)) : MvPolynomial (Fin N × Fin K) R →ₐ[R] _).toRingHom J'
end Formalism.MainNotions.LemmaBAlt
