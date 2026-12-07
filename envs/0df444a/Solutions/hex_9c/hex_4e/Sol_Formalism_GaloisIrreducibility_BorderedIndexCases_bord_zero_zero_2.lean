-- Prove2me | solution 2 for Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:24:51.242258+00:00
-- url     : https://prove2.me/submissions/91506ce2-1805-4b23-b554-44d45fe5a0bc

import Definitions.hex_7d.hex_54.Def_Formalism_GaloisIrreducibility_Statement
import Definitions.hex_35.hex_46.Def_Formalism_GaloisIrreducibility_GaloisIrreducibilityProofs_OneNonUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.GaloisIrreducibility
open Matrix
open Formalism.GaloisIrreducibility.BorderedIndexCases
variable {R : Type} [CommRing R]
theorem solution {m : ℕ} (M : Matrix (Fin m) (Fin m) R) : bord M 0 0 = 1 := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
