-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.HomD.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:00:06.637209+00:00
-- url     : https://prove2.me/submissions/fb41a1fd-13ed-4b31-804c-425ae75f766d

import Definitions.hex_0e.hex_b5.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ColumnKernelComponentsIntegral
import Definitions.hex_15.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LiftedColumnMultidegree
import Theorems.hex_39.hex_58.Thm_Formalism_MainNotions_LemmaBAlt_multideg_add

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
variable {R : Type*} [CommRing R] {N k : ℕ}
namespace Formalism.MainNotions.LemmaBAlt
namespace HomD
theorem _root_.solution {d d' : Fin N → ℕ} {F G : MvPolynomial (Fin N × Fin k) R} (hF : HomD d F) (hG : HomD d' G) :
    HomD (d + d') (F * G) := by
  intro m hm i
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul F G hm)
  rw [multideg_add, hF a ha i, hG b hb i, Pi.add_apply]
end HomD
end Formalism.MainNotions.LemmaBAlt
