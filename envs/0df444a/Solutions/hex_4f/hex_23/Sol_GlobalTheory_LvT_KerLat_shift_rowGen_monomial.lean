-- Prove2me | solution 1 for GlobalTheory.LvT.KerLat.shift_rowGen_monomial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T02:50:56.243939+00:00
-- url     : https://prove2.me/submissions/e0a414c3-0544-4e00-b962-e1201f7cf222

import Mathlib
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_4b.hex_e3.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LClosedeqLemmas
import Definitions.hex_6d.hex_13.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_NablaLTwist
import Definitions.hex_a6.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelPrimePowSmulMemValueLatticeErase
import Theorems.hex_0f.hex_38.Thm_GlobalTheory_LvT_KerLat_shift_mul
import Theorems.hex_16.hex_2d.Thm_GlobalTheory_LvT_KerLat_shift_pow
import Theorems.hex_92.hex_1f.Thm_GlobalTheory_LvT_KerLat_shift_prod
import Theorems.hex_07.hex_d0.Thm_GlobalTheory_LvT_KerLat_shift_algebraMap
import Theorems.hex_80.hex_7a.Thm_GlobalTheory_LvT_KerLat_shift_gen
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.KerLat
open MvPolynomial Formalism.GradedWeylDivisibility
namespace GlobalTheory.LvT.KerLat
theorem _root_.solution (R : Type) [CommRing R] {r n : ℕ} (a b : Fin r)
    (d : Fin r × Fin n →₀ ℕ) (c : R) :
    Shift (rowGen R a b (monomial d c)) (Finsupp.weight (rowZ r n) d) (Pi.single a 1 - Pi.single b 1) := by
  unfold rowGen
  rw [aeval_monomial, Finsupp.weight_apply, ← zero_add (Finsupp.sum d _)]
  refine shift_mul (shift_algebraMap c _) ?_
  unfold Finsupp.prod Finsupp.sum
  exact shift_prod _ _ _ _ fun v _ => shift_pow (shift_gen a b v) _
end GlobalTheory.LvT.KerLat
