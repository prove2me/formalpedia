-- Prove2me | solution 2 for Formalism.ELL.WeierstrassChordSeries.coeff_lam
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:55:10.184482+00:00
-- url     : https://prove2.me/submissions/4ed45657-4106-44f2-9af1-0db337babbbc

import Definitions.hex_e6.hex_f7.Def_Formalism_EllipticTorsion_WChordSeries
import Definitions.hex_eb.hex_c2.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_WChord
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries
universe u
noncomputable section
open Formalism Formalism.ELL
open Formalism.ELL.WeierstrassChordSeries
variable {K : Type u} [Field K]
theorem solution (w : PowerSeries K) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (lam w) = coeff (e 0 + e 1 + 1) w := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
