-- Prove2me | solution 2 for Formalism.HC.D7.hcl_pow
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:24:58.484906+00:00
-- url     : https://prove2.me/submissions/41e214ba-7c1c-47f5-b257-8fecca995e9e

import Definitions.hex_55.hex_05.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_ArtinMapSecondEqJacobiSym
import Definitions.hex_c4.hex_d2.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_ArtinMapSecondEqJacobiSymOfModEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.HC Formalism.HC.D7
open Formalism.FrobeniusOrbits Formalism.TwoAdicCyclotomicDecomposition
theorem solution {e : ℕ} (v : (ZMod (2 ^ (e + 2)))ˣ) (k : ℕ) : hcl e (v ^ k) = hcl e v ^ k := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
