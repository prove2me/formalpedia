-- Prove2me | solution 1 for ssc_ham_sparse_workflow
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:45:44.238293+00:00
-- url     : https://prove2.me/submissions/f3e6d40a-6121-406c-8d31-368e7bc3a661

import Definitions.hex_e1.hex_59.Def_SscTourSearch
import Theorems.hex_5f.hex_35.Thm_ssc_ham_quota_workflow

open Ssc Ssc.D1 Ssc.WordCode Ssc.WordCode.WordFunction Ssc.TapeTask Ssc.TourSearch
set_option maxHeartbeats 1200000
attribute [local irreducible] TourNative.chosen TourFields.width TourPlan.child TourNative.result

theorem solution :
    ∃P : Program,∃e c : ℕ,0<c ∧ ∀{n B R : ℕ} (E : Arcs (n+1)) (a : Bool),
      let N := n+1
      let ctx := TourPlan.env N (TourReach.word E)
      2≤B → ctx.length≤B → 0<R →
      (∀j<2^TourPlan.guessWidth ctx,∀t<2^quotaBits N,
        let k := TourNative.changeGuess (TourPlan.child ctx (outerWord ctx j)) (quotaWord N t)
        2^⌈(c:ℝ)*cspExponent (TourNative.chosen k).s⌉₊≤R) →
      Executes P e B (2^TourPlan.guessWidth ctx*(2^quotaBits N*R))
        (threeWords ctx [] [a]) (threeWords ctx [] [a || result ctx]) := by
  obtain ⟨Q,v,c,pos,inner⟩ := ssc_ham_quota_workflow
  let C := TourPlan.childCode (argument (0:Fin 3)) (argument 1)
  let V := TourCall.program TourPlan.child C Q
  obtain ⟨u,visit⟩ := TourCall.run TourPlan.child C Q v
  let W := TourPlan.widthCode (argument (0:Fin 3))
  obtain ⟨e,scan⟩ := TourCall.scan TourPlan.guessWidth W V u
  refine ⟨QuantifiedScan.program TourPlan.guessWidth W V,e,c,pos,?_⟩
  intro n B R E a N ctx big fit positive per
  apply scan ctx a (fun w=>TourNative.result (TourPlan.child ctx w)) big fit (Nat.mul_pos (Nat.two_pow_pos _) positive)
  intro H high width j small seed w
  have len : w.length=TourPlan.guessWidth ctx := ChunkChoice.width ..
  have fits := RecursiveDriver.fit3 (fit.trans high) (len.le.trans width) (show [seed].length≤H by simp;omega)
  apply visit ctx w seed _ (big.trans high) (Nat.mul_pos (Nat.two_pow_pos _) positive) fits
  intro A larger room
  have eq := bitsChild E w
  change TourNative.bits (TourPlan.child ctx w)=quotaBits N at eq
  have price (t : ℕ) (ht : t<2^TourNative.bits (TourPlan.child ctx w)) := per j small t (by rwa [eq] at ht)
  have seen := inner (TourPlan.child ctx w) seed (big.trans (high.trans larger)) room positive (by
    intro t ht
    simpa only [eq,quotaWord,outerWord] using price t ht)
  simpa only [eq] using seen
