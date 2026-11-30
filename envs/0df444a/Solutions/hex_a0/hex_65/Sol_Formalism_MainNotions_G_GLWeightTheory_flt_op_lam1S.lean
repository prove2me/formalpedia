-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.flt_op_lam1S
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:58:05.8973+00:00
-- url     : https://prove2.me/submissions/4a0a2b70-fea5-475e-87f7-3f0a3266a7a2

import Definitions.hex_a4.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_CovariantDegrees
import Definitions.hex_c9.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DerivativeValuationBounds
import Theorems.hex_7e.hex_db.Thm_Formalism_MainNotions_G_GLWeightTheory_flt_lam1S_le
import Theorems.hex_f6.hex_e8.Thm_Formalism_MainNotions_G_GLWeightTheory_flt_withBot_le
import Theorems.hex_66.hex_5b.Thm_Formalism_MainNotions_G_GLWeightTheory_flt_op_mem_lam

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
    (hN : vecDeg LL S al + covDeg LL S be ≤ N) :
    lam1S LL S (monomial al 1 * divDer be F) ≤ lam1S LL S F + ((N : ℤ) : WithBot ℤ) := by
  refine flt_withBot_le fun M hM => ?_
  rw [flt_lam1S_le]
  exact flt_op_mem_lam LL S hM al be N hN
end Formalism.MainNotions.G.GLWeightTheory
