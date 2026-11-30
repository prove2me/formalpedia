-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.flt_valS_mul_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:35:01.752227+00:00
-- url     : https://prove2.me/submissions/79a151be-64b4-41ed-97d9-e983cdfb9d11

import Definitions.hex_a4.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_CovariantDegrees
import Definitions.hex_c9.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DerivativeValuationBounds
import Theorems.hex_b3.hex_c4.Thm_Formalism_MainNotions_G_GLWeightTheory_flt_le_valS
import Theorems.hex_3f.hex_16.Thm_Formalism_MainNotions_G_GLWeightTheory_flt_withTop_add_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution {R : Type*} [CommRing R] {ι : Type*} {n : ℕ} [NeZero n] (LL : Letters ι) (S : Set ι)
    (F G : MvPolynomial (ι × Fin n) R) : valS LL S F + valS LL S G ≤ valS LL S (F * G) := by
  refine flt_withTop_add_le fun t u ht hu => ?_
  rw [flt_le_valS, _root_.map_mul]
  exact (laurentCoeffFiltration R n _ 1).mul_mem ((flt_le_valS LL S F t).1 ht) ((flt_le_valS LL S G u).1 hu)
end Formalism.MainNotions.G.GLWeightTheory
