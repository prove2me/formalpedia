-- Prove2me | solution 1 for GlobalTheory.RootChernRules.ck_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:22:13.295948+00:00
-- url     : https://prove2.me/submissions/03b56a10-19d2-4941-9006-a728be38afc9

import Mathlib
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_41.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDividedDifference
import Theorems.hex_4a.hex_73.Thm_GlobalTheory_RootChernRules_exists_divided_difference

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.DV
open GlobalTheory GlobalTheory.RootChernRules
variable {Z : ITh}
namespace GlobalTheory.RootChernRules
theorem _root_.solution (hc : ∀ (E E' : Z.VDiv) (a : Z.Ch), Z.capDeg E (Z.cD E' * a) = Z.capDeg E' (Z.cD E * a))
    {r : ℕ} (P P' P'' : FPair Z r) (h1 : P'.x = P.x') (h2 : P''.x = P.x) (h3 : P''.x' = P'.x')
    (h4 : ∀ i, P''.Dv i = P.Dv i + P'.Dv i) (k : ℕ) (Q : Z.Ch) :
    ck P'' k Q = ck P k Q + ck P' k Q := by
  unfold ck
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hP := P.hx i
  have hP' := P'.hx i
  rw [h1] at hP'
  rw [h4, h2, h3, h1, map_add, LinearMap.add_apply]
  obtain ⟨H, e1, e2, -⟩ := exists_divided_difference k (Z.c1 (P.x i)) (Z.c1 (P.x' i)) (Z.c1 (P'.x' i))
  have f1 : Gk Z k (Z.c1 (P.x i)) (Z.c1 (P'.x' i)) * Q =
      Gk Z k (Z.c1 (P.x i)) (Z.c1 (P.x' i)) * Q - Z.cD (P'.Dv i) * (H * Q) := by
    unfold Gk
    linear_combination Q * e1 + H * Q * hP'
  have f2 : Gk Z k (Z.c1 (P.x i)) (Z.c1 (P'.x' i)) * Q =
      Gk Z k (Z.c1 (P.x' i)) (Z.c1 (P'.x' i)) * Q + Z.cD (P.Dv i) * (H * Q) := by
    unfold Gk
    linear_combination Q * e2 - H * Q * hP
  have g1 := congrArg (Z.capDeg (P.Dv i)) f1
  have g2 := congrArg (Z.capDeg (P'.Dv i)) f2
  rw [map_sub] at g1
  rw [map_add] at g2
  rw [g1, g2, hc (P.Dv i) (P'.Dv i)]
  ring
end GlobalTheory.RootChernRules
