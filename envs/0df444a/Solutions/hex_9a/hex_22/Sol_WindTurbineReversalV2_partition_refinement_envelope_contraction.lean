-- Prove2me | solution 1 for WindTurbineReversalV2.partition_refinement_envelope_contraction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:23:47.798554+00:00
-- url     : https://prove2.me/submissions/b396fb36-365a-405d-b326-e067da085a0c

import Definitions.hex_ba.hex_35.Def_WindTurbineReversalV2_8K2RSY
import Theorems.hex_50.hex_95.Thm_WindTurbineReversalV2_totW_concat
import Theorems.hex_ff.hex_f1.Thm_WindTurbineReversalV2_wSum_concat

open WindTurbineReversalV2

theorem solution (w1 v1 w2 v2 : Nat → Int) (D : Int → Int)
    (n1 n2 : Nat) (a c b loParent hiParent : Int)
    (hac : a ≤ c) (hcb : c ≤ b)
    (hw1 : ∀ i, i < n1 → 0 ≤ w1 i) (hw2 : ∀ i, i < n2 → 0 ≤ w2 i)
    (hs1 : ∀ i, i < n1 → a ≤ v1 i ∧ v1 i ≤ c)
    (hs2 : ∀ i, i < n2 → c ≤ v2 i ∧ v2 i ≤ b)
    (hparent : ∀ (w v : Nat → Int) (n : Nat),
      (∀ i, i < n → 0 ≤ w i) →
      (∀ i, i < n → a ≤ v i ∧ v i ≤ b) →
      totW w n = totW w1 n1 + totW w2 n2 →
      wSum w v n = wSum w1 v1 n1 + wSum w2 v2 n2 →
      loParent ≤ wSum w (fun i => D (v i)) n ∧ wSum w (fun i => D (v i)) n ≤ hiParent) :
    loParent ≤ wSum w1 (fun i => D (v1 i)) n1 + wSum w2 (fun i => D (v2 i)) n2 ∧
    wSum w1 (fun i => D (v1 i)) n1 + wSum w2 (fun i => D (v2 i)) n2 ≤ hiParent := by
  let wMix := concatSeq w1 w2 n1
  let vMix := concatSeq v1 v2 n1
  have hwMix : ∀ i, i < n1 + n2 → 0 ≤ wMix i := by
    intro i hi
    dsimp only [wMix, concatSeq]
    split
    · exact hw1 i (by omega)
    · exact hw2 (i - n1) (by omega)
  have hsMix : ∀ i, i < n1 + n2 → a ≤ vMix i ∧ vMix i ≤ b := by
    intro i hi
    dsimp only [vMix, concatSeq]
    split
    · have h := hs1 i (by omega); omega
    · have h := hs2 (i - n1) (by omega); omega
  have hW : totW wMix (n1 + n2) = totW w1 n1 + totW w2 n2 := totW_concat w1 w2 n1 n2
  have hM : wSum wMix vMix (n1 + n2) = wSum w1 v1 n1 + wSum w2 v2 n2 := wSum_concat w1 w2 v1 v2 n1 n2
  have hD : wSum wMix (fun i => D (vMix i)) (n1 + n2) =
      wSum w1 (fun i => D (v1 i)) n1 + wSum w2 (fun i => D (v2 i)) n2 := by
    have hfun : (fun i => D (vMix i)) = concatSeq (fun i => D (v1 i)) (fun i => D (v2 i)) n1 := by
      funext i
      dsimp only [vMix, concatSeq]
      split <;> rfl
    rw [hfun]
    exact wSum_concat w1 w2 (fun i => D (v1 i)) (fun i => D (v2 i)) n1 n2
  have hb := hparent wMix vMix (n1 + n2) hwMix hsMix hW hM
  rw [hD] at hb
  exact hb
