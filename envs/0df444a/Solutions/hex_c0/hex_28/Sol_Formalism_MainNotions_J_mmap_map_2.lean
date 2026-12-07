-- Prove2me | solution 2 for Formalism.MainNotions.J.mmap_map
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:32:17.774472+00:00
-- url     : https://prove2.me/submissions/ebfdc52c-9669-47b2-a8d6-adb99a6ec979

import Definitions.hex_dd.hex_53.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSo
import Definitions.hex_a2.hex_35.Def_Formalism_SharpRestriction_GrowthBounds_KerTies
import Definitions.hex_07.hex_5c.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open MvPowerSeries Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.TaylorLogMetric
variable (p : ℕ) [Fact p.Prime]
theorem solution {ι A B C : Type} [CommRing A] [CommRing B] [CommRing C] (g : B →+* C) (f : A →+* B)
    (a : MvPowerSeries ι A) : map g (map f a) = map (g.comp f) a := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
