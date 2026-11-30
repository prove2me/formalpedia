-- Prove2me | solution 1 for GlobalTheory.LvT.KerLat.mulVec_std
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:39:11.156843+00:00
-- url     : https://prove2.me/submissions/7f531af4-22f4-4736-8c4b-2f2510e4a5c4

import Mathlib
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_4b.hex_e3.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LClosedeqLemmas
import Definitions.hex_6d.hex_13.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_NablaLTwist
import Definitions.hex_a6.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelPrimePowSmulMemValueLatticeErase
import Theorems.hex_f9.hex_28.Thm_GlobalTheory_LvT_KerLat_mem_std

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
open Formalism.BasicNotions
variable {q : ℕ} {F : Type} [Field F] {Lc : LocF q F} {n : ℕ}
namespace GlobalTheory.LvT.KerLat
theorem _root_.solution (A : Matrix (Fin n) (Fin n) Lc.K) (hA : ∀ a b, A a b ∈ Lc.O) (x : Fin n → Lc.K)
    (hx : x ∈ Lc.std n) : A.mulVec x ∈ Lc.std n := by
  rw [mem_std] at hx ⊢
  intro a
  rw [Matrix.mulVec, dotProduct]
  exact sum_mem fun b _ => mul_mem (hA a b) (hx b)
end GlobalTheory.LvT.KerLat
