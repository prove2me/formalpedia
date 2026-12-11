-- Prove2me | solution 1 for Mata2024.Bridges.switchActualForecastAgreement
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:56:38.018616+00:00
-- url     : https://prove2.me/submissions/6fe9ae5e-b04a-4da0-b19e-cd0588db1772

import Theorems.hex_aa.hex_8e.Thm_Mata2024_Bridges_switchObservableLegPrefix
import Theorems.hex_47.hex_cd.Thm_Mata2024_Bridges_canonicalForecastAgreement
import Theorems.hex_14.hex_d5.Thm_Mata2024_Bridges_switchDriverBoundedVariation
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E]
    [MeasurableSpace E] (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i : E) (x : ℝ) (t : ℝ≥0) (b : E → ℝ) (hb : Barriers S b)
    (Z B : ℝ≥0 → Ω → ℝ) (hZ : ∀ᵐ ω ∂S.Pmap i,∀ u,Z u ω = S.X u ω)
    (hB : ∀ᵐ ω ∂S.Pmap i,∀ u,B u ω = b (S.H u ω)) :
    ∀ᵐ ω ∂S.Pmap i,
      let ep (n : ℕ) := epoch S n ω
      let τ (n : ℕ) := min t (ep n)
      let T (n : ℕ) := τ (n+1)-τ n
      let a (n : ℕ) := b (S.state n ω)
      let a' (n : ℕ) := B (τ n) ω
      let N := segmentIndex S t ω
      let Y (n : ℕ) := S.driver (n,S.state n ω) ω
      let W (n : ℕ) (u : ℝ≥0) := Z (min t (τ n+u)) ω-Z (τ n) ω
      let J (n : ℕ) := Y n (S.hold n ω)+S.mark (n,S.state n ω,S.state (n+1) ω) ω
      let J' (n : ℕ) := Z (τ (n+1)) ω-Z (τ n) ω
      let C₁ (p : ℝ≥0→ℝ) (v z : ℝ) (s : ℝ≥0) :=
        if 0 < v then Lst (fun u => if u < 0 then 0 else z+p u.toNNReal) v (s : ℝ)
        else (variationOnFromTo p univ 0 s+p s)/2+max z 0
      let C₂ (p : ℝ≥0→ℝ) (v z : ℝ) (s : ℝ≥0) :=
        if 0 < v then Rst (fun u => if u < 0 then 0 else z+p u.toNNReal) v (s : ℝ)
        else (variationOnFromTo p univ 0 s-p s)/2+max (-z) 0
      let l (j : ℕ) (z : ℝ) := leftLim (fun s : ℝ => C₁ (Y j) (a j) z s.toNNReal) (S.hold j ω : ℝ)
      let r (j : ℕ) (z : ℝ) := leftLim (fun s : ℝ => C₂ (Y j) (a j) z s.toNNReal) (S.hold j ω : ℝ)
      let q (j k : ℕ) := (((T j : ℝ)-(1:ℝ)/((k : ℝ)+1)).toNNReal)
      let l' (j : ℕ) (z : ℝ) := if T j = 0 then 0 else
        limUnder atTop (fun k => C₁ (W j) (a' j) z (q j k))
      let r' (j : ℕ) (z : ℝ) := if T j = 0 then 0 else
        limUnder atTop (fun k => C₂ (W j) (a' j) z (q j k))
      let z : ℕ → ℝ := Nat.rec x (fun j y => y+J j-l j y+r j y)
      let z' : ℕ → ℝ := Nat.rec x (fun j y => y+J' j-l' j y+r' j y)
      ((∑ j ∈ Finset.range N,l j (z j))+C₁ (Y N) (a N) (z N) (t-ep N) =
        (∑ j ∈ Finset.range N,l' j (z' j))+C₁ (W N) (a' N) (z' N) (t-τ N)) ∧
      ((∑ j ∈ Finset.range N,r j (z j))+C₂ (Y N) (a N) (z N) (t-ep N) =
        (∑ j ∈ Finset.range N,r' j (z' j))+C₂ (W N) (a' N) (z' N) (t-τ N)) := by
  have H := hS
  obtain ⟨_,_,_,_,_,_,hPath,_,hCad,_,_,_,_⟩ := H
  have hVar :
      ∀ᵐ ω ∂S.Pmap i, ∀ n j, BV (S.single j) → LocallyBoundedVariationOn (S.driver (n,j) ω) univ := by
    refine ae_all_iff.mpr (fun n => ae_all_iff.mpr (fun j => ?_))
    by_cases h : BV (S.single j)
    · exact (Mata2024.Bridges.switchDriverBoundedVariation S hS i j n h).mono (fun _ hw _ => hw)
    · exact ae_of_all _ (fun _ hw => (h hw).elim)
  filter_upwards [hZ,hB,hVar,hCad i,hPath i,
    Mata2024.Bridges.switchObservableLegPrefix S hS i t b] with ω ho hB0 hV hC hp hf
  dsimp only
  let ep (n : ℕ) := epoch S n ω
  let τ (n : ℕ) := min t (ep n)
  let N := segmentIndex S t ω
  let Y (n : ℕ) := S.driver (n,S.state n ω) ω
  let W (n : ℕ) (u : ℝ≥0) := Z (min t (τ n+u)) ω-Z (τ n) ω
  let a (n : ℕ) := b (S.state n ω)
  let a' (n : ℕ) := B (τ n) ω
  let J (n : ℕ) := Y n (S.hold n ω)+S.mark (n,S.state n ω,S.state (n+1) ω) ω
  let J' (n : ℕ) := Z (τ (n+1)) ω-Z (τ n) ω
  let d (n : ℕ) := S.hold n ω
  let d' (n : ℕ) := τ (n+1)-τ n
  have hA (j : ℕ) (hj : j ≤ N) : a j = a' j := by
    change b (S.state j ω) = B (τ j) ω
    rw [hB0,(hf.1 j hj).2.1]
  have hJ (j : ℕ) (hj : j < N) : J j = J' j := by
    change J j = Z (τ (j+1)) ω-Z (τ j) ω
    rw [ho,ho]
    exact (hf.2.2 j hj).2.symm
  have hD (j : ℕ) (hj : j < N) : d j = d' j ∧ 0 < d j :=
    ⟨(hf.2.2 j hj).1.symm,(hp.2.1 j).1⟩
  have hY (j : ℕ) (_hj : j < N) : Y j 0 = 0 ∧ IsCadlag (Y j) ∧
      (0 < a j ∨ a j = 0 ∧ LocallyBoundedVariationOn (Y j) univ) := by
    refine ⟨(hC j (S.state j ω)).1,(hC j (S.state j ω)).2,?_⟩
    rcases hb (S.state j ω) with hh | ⟨hh,hBV⟩
    · exact Or.inl hh
    · exact Or.inr ⟨hh,hV j (S.state j ω) hBV⟩
  have hW (j : ℕ) (hj : j < N) (s : ℝ≥0) (hs : s < d j) : Y j s = W j s := by
    have H := (hf.2.2 j hj).1
    have hτ' : τ j ≤ τ (j+1) := min_le_min_left t (by
      change epoch S j ω ≤ epoch S (j+1) ω
      rw [show epoch S (j+1) ω = epoch S j ω+S.hold j ω by exact Finset.sum_range_succ _ _]
      exact le_self_add)
    have hBound : τ j+s ≤ t := calc
      _ ≤ τ j+d j := add_le_add_right hs.le _
      _ = τ (j+1) := by
        have hDc : d j = τ (j+1)-τ j := H.symm
        rw [hDc,add_comm,tsub_add_cancel_of_le hτ']
      _ ≤ t := min_le_left _ _
    change Y j s = Z (min t (τ j+s)) ω-Z (τ j) ω
    rw [ho,ho]
    exact ((hf.1 j hj.le).2.2 s hBound hs).symm
  have hu : t-ep N = t-τ N := congrArg (fun u : ℝ≥0 => t-u)
    (show ep N = τ N from (hf.1 N le_rfl).1.symm)
  have hWn (s : ℝ≥0) (hs : s ≤ t-ep N) : Y N s = W N s := by
    have hs' : s ≤ t-τ N := hu ▸ hs
    have H : τ N+s ≤ t := (add_le_add_right hs' _).trans_eq hf.2.1.2
    have hlt : s < S.hold N ω := hs'.trans_lt hf.2.1.1
    change Y N s = Z (min t (τ N+s)) ω-Z (τ N) ω
    rw [ho,ho]
    exact ((hf.1 N le_rfl).2.2 s H hlt).symm
  exact Mata2024.Bridges.canonicalForecastAgreement x N Y W a a' J J' d d'
    (t-ep N) (t-τ N) hJ hA hD hu hY hW hWn
