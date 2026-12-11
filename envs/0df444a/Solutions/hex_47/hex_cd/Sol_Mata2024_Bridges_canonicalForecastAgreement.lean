-- Prove2me | solution 1 for Mata2024.Bridges.canonicalForecastAgreement
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:56:29.421638+00:00
-- url     : https://prove2.me/submissions/4fce49fb-0938-4619-bd0f-017cf1ada3be

import Theorems.hex_03.hex_bd.Thm_Mata2024_Bridges_canonicalLegCashLeftPrefixAgreement
import Theorems.hex_84.hex_d2.Thm_Mata2024_Bridges_canonicalLegCashPrefix
import Theorems.hex_21.hex_07.Thm_Mata2024_Bridges_segmentCashRecursionCongruence
import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Definitions.hex_a4.hex_a3.Def_LeanLevy_Processes_Cadlag
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 850000

theorem solution (x : ℝ) (N : ℕ) (Y W : ℕ → ℝ≥0 → ℝ)
    (b b' J J' : ℕ → ℝ) (d d' : ℕ → ℝ≥0) (u u' : ℝ≥0)
    (hJ : ∀ j < N,J j = J' j) (hb : ∀ j ≤ N,b j = b' j)
    (hd : ∀ j < N,d j = d' j ∧ 0 < d j) (hu : u = u')
    (hY : ∀ j < N,Y j 0 = 0 ∧ IsCadlag (Y j) ∧
      (0 < b j ∨ b j = 0 ∧ LocallyBoundedVariationOn (Y j) univ))
    (hW : ∀ j < N,∀ s < d j,Y j s = W j s)
    (hWn : ∀ s ≤ u,Y N s = W N s) :
    let C₁ (p : ℝ≥0→ℝ) (a z : ℝ) (s : ℝ≥0) :=
      if 0 < a then Lst (fun t => if t < 0 then 0 else z+p t.toNNReal) a (s : ℝ)
      else (variationOnFromTo p univ 0 s+p s)/2+max z 0
    let C₂ (p : ℝ≥0→ℝ) (a z : ℝ) (s : ℝ≥0) :=
      if 0 < a then Rst (fun t => if t < 0 then 0 else z+p t.toNNReal) a (s : ℝ)
      else (variationOnFromTo p univ 0 s-p s)/2+max (-z) 0
    let l (j : ℕ) (z : ℝ) := leftLim (fun s : ℝ => C₁ (Y j) (b j) z s.toNNReal) (d j : ℝ)
    let r (j : ℕ) (z : ℝ) := leftLim (fun s : ℝ => C₂ (Y j) (b j) z s.toNNReal) (d j : ℝ)
    let q (j k : ℕ) := (((d' j : ℝ)-(1:ℝ)/((k : ℝ)+1)).toNNReal)
    let l' (j : ℕ) (z : ℝ) := if d' j = 0 then 0 else
      limUnder atTop (fun k => C₁ (W j) (b' j) z (q j k))
    let r' (j : ℕ) (z : ℝ) := if d' j = 0 then 0 else
      limUnder atTop (fun k => C₂ (W j) (b' j) z (q j k))
    let z : ℕ → ℝ := Nat.rec x (fun j y => y+J j-l j y+r j y)
    let z' : ℕ → ℝ := Nat.rec x (fun j y => y+J' j-l' j y+r' j y)
    ((∑ j ∈ Finset.range N,l j (z j))+C₁ (Y N) (b N) (z N) u =
      (∑ j ∈ Finset.range N,l' j (z' j))+C₁ (W N) (b' N) (z' N) u') ∧
    ((∑ j ∈ Finset.range N,r j (z j))+C₂ (Y N) (b N) (z N) u =
      (∑ j ∈ Finset.range N,r' j (z' j))+C₂ (W N) (b' N) (z' N) u') := by
  dsimp only
  let C₁ (p : ℝ≥0→ℝ) (a z : ℝ) (s : ℝ≥0) :=
    if 0 < a then Lst (fun t => if t < 0 then 0 else z+p t.toNNReal) a (s : ℝ)
    else (variationOnFromTo p univ 0 s+p s)/2+max z 0
  let C₂ (p : ℝ≥0→ℝ) (a z : ℝ) (s : ℝ≥0) :=
    if 0 < a then Rst (fun t => if t < 0 then 0 else z+p t.toNNReal) a (s : ℝ)
    else (variationOnFromTo p univ 0 s-p s)/2+max (-z) 0
  let l (j : ℕ) (z : ℝ) := leftLim (fun s : ℝ => C₁ (Y j) (b j) z s.toNNReal) (d j : ℝ)
  let r (j : ℕ) (z : ℝ) := leftLim (fun s : ℝ => C₂ (Y j) (b j) z s.toNNReal) (d j : ℝ)
  let q (j k : ℕ) := (((d' j : ℝ)-(1:ℝ)/((k : ℝ)+1)).toNNReal)
  let l' (j : ℕ) (z : ℝ) := if d' j = 0 then 0 else
    limUnder atTop (fun k => C₁ (W j) (b' j) z (q j k))
  let r' (j : ℕ) (z : ℝ) := if d' j = 0 then 0 else
    limUnder atTop (fun k => C₂ (W j) (b' j) z (q j k))
  have hcompleted (j : ℕ) (hj : j < N) (z : ℝ) : l j z = l' j z ∧ r j z = r' j z := by
    obtain ⟨h0,hc,hbv⟩ := hY j hj
    have H := Mata2024.Bridges.canonicalLegCashLeftPrefixAgreement (Y j) (W j) h0 hc (b j) z hbv
      (d j) (hd j hj).2 (hW j hj)
    have hpos : d' j ≠ 0 := ((hd j hj).1 ▸ (hd j hj).2).ne'
    exact ⟨by simpa only [l,l',q,if_neg hpos,← (hd j hj).1,← hb j hj.le,C₁] using H.1.symm,
      by simpa only [r,r',q,if_neg hpos,← (hd j hj).1,← hb j hj.le,C₂] using H.2.symm⟩
  have H (z : ℝ) : C₁ (Y N) (b N) z u = C₁ (W N) (b' N) z u' ∧
      C₂ (Y N) (b N) z u = C₂ (W N) (b' N) z u' := by
    rw [← hb N le_rfl,← hu]
    exact Mata2024.Bridges.canonicalLegCashPrefix (Y N) (W N) z (b N) u hWn
  exact Mata2024.Bridges.segmentCashRecursionCongruence x N J J' l r l' r' hJ
    (fun j hj z => (hcompleted j hj z).1) (fun j hj z => (hcompleted j hj z).2)
    _ _ _ _ (fun z => (H z).1) (fun z => (H z).2)
