-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.flt_op_valS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:58:22.786141+00:00
-- url     : https://prove2.me/submissions/430158a2-8547-4d1b-ba84-02691f890f4c

import Definitions.hex_a4.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_CovariantDegrees
import Definitions.hex_c9.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DerivativeValuationBounds
import Theorems.hex_b3.hex_c4.Thm_Formalism_MainNotions_G_GLWeightTheory_flt_le_valS
import Theorems.hex_b5.hex_55.Thm_Formalism_MainNotions_G_GLWeightTheory_flt_withTop_le
import Theorems.hex_00.hex_41.Thm_Formalism_MainNotions_G_GLWeightTheory_flt_op_mem_val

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
theorem _root_.solution {R : Type*} [CommRing R] {ι : Type} {n : ℕ} [NeZero n] (LL : Letters ι) (S : Set ι)
    (F : MvPolynomial (ι × Fin n) R) (al be : ι × Fin n →₀ ℕ) (N : ℕ)
    (hN : covDeg LL S al + vecDeg LL S be ≤ N) :
    valS LL S F ≤ valS LL S (monomial al 1 * divDer be F) + ((N : ℤ) : WithTop ℤ) := by
  refine flt_withTop_le fun t ht => ?_
  rw [flt_le_valS]
  exact flt_op_mem_val LL S ht al be N hN
end Formalism.MainNotions.G.GLWeightTheory
