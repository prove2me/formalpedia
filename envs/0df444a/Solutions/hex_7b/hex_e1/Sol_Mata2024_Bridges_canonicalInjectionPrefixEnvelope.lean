-- Prove2me | solution 1 for Mata2024.Bridges.canonicalInjectionPrefixEnvelope
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:56:38.042525+00:00
-- url     : https://prove2.me/submissions/1a8ccd72-f326-4b68-b310-2f3675ce44fd

import Theorems.hex_74.hex_b6.Thm_Mata2024_Bridges_canonicalLegStieltjesPair
import Theorems.hex_b2.hex_c2.Thm_Mata2024_Bridges_canonicalResetDeficitBound
import Theorems.hex_ad.hex_b9.Thm_Mata2024_Bridges_canonicalLegInjectionUpperBound
import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Definitions.hex_a4.hex_a3.Def_LeanLevy_Processes_Cadlag
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped NNReal ENNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 950000

theorem solution (Y : ℕ→ℝ≥0→ℝ) (hy0 : ∀ n,Y n 0 = 0) (hy : ∀ n,IsCadlag (Y n))
    (a m : ℕ→ℝ) (x : ℝ) (h : ℕ→ℝ≥0) (hh : ∀ n,0 < h n)
    (ha : ∀ n,0 < a n ∨ a n=0 ∧ LocallyBoundedVariationOn (Y n) univ)
    (C B : ℕ→ℝ≥0∞) (hf : ∀ n,C n < ⊤)
    (hC : ∀ n s, s ≤ h n → ENNReal.ofReal (|Y n s|) ≤ C n)
    (hB : ∀ n, ENNReal.ofReal (if 0 < a n then
        Rst (fun t => if t < 0 then 0 else Y n t.toNNReal) (a n) (h n : ℝ)
      else (variationOnFromTo (Y n) univ 0 (h n)-Y n (h n))/2) ≤ B n) :
    let G (n : ℕ) (z : ℝ) (t : ℝ) := if t < 0 then 0 else z+Y n t.toNNReal
    let l (n : ℕ) (z : ℝ) (t : ℝ) := if 0 < a n then Lst (G n z) (a n) (t.toNNReal:ℝ)
      else (variationOnFromTo (Y n) univ 0 t.toNNReal+Y n t.toNNReal)/2+max z 0
    let r (n : ℕ) (z : ℝ) (t : ℝ) := if 0 < a n then Rst (G n z) (a n) (t.toNNReal:ℝ)
      else (variationOnFromTo (Y n) univ 0 t.toNNReal-Y n t.toNNReal)/2+max (-z) 0
    let z : ℕ→ℝ := Nat.rec (motive := fun _ => ℝ) x (fun j y => y+Y j (h j)+m j-leftLim (l j y) (h j : ℝ)+leftLim (r j y) (h j : ℝ))
    let J (j : ℕ) := Nat.casesOn (motive := fun _ => ℝ≥0∞) j (ENNReal.ofReal (max 0 (-x))) (fun j => 2*(C j+ENNReal.ofReal (|m j|)))
    ∀ n (u : ℝ≥0), u ≤ h n →
      ENNReal.ofReal ((∑ j ∈ Finset.range n,leftLim (r j (z j)) (h j : ℝ))+r n (z n) (u : ℝ))
        ≤ ∑ j ∈ Finset.range (n+1),(B j+J j) := by
  dsimp only
  let G (n : ℕ) (z : ℝ) (t : ℝ) := if t < 0 then 0 else z+Y n t.toNNReal
  let l (n : ℕ) (z : ℝ) (t : ℝ) := if 0 < a n then Lst (G n z) (a n) (t.toNNReal:ℝ)
    else (variationOnFromTo (Y n) univ 0 t.toNNReal+Y n t.toNNReal)/2+max z 0
  let r (n : ℕ) (z : ℝ) (t : ℝ) := if 0 < a n then Rst (G n z) (a n) (t.toNNReal:ℝ)
    else (variationOnFromTo (Y n) univ 0 t.toNNReal-Y n t.toNNReal)/2+max (-z) 0
  let z : ℕ→ℝ := Nat.rec (motive := fun _ => ℝ) x (fun j y => y+Y j (h j)+m j-leftLim (l j y) (h j : ℝ)+leftLim (r j y) (h j : ℝ))
  let J (j : ℕ) := Nat.casesOn (motive := fun _ => ℝ≥0∞) j (ENNReal.ofReal (max 0 (-x))) (fun j => 2*(C j+ENNReal.ofReal (|m j|)))
  have hJ (j : ℕ) : ENNReal.ofReal (max 0 (-(z j))) ≤ J j := by
    cases j with
    | zero => exact le_rfl
    | succ j =>
      exact Mata2024.Bridges.canonicalResetDeficitBound (Y j) (hy0 j) (hy j)
        (a j) (z j) (m j) (h j) (hh j) (ha j) (C j) (hf j) (hC j)
  have hR (j : ℕ) (u : ℝ≥0) (hU : u ≤ h j) :
      ENNReal.ofReal (r j (z j) (u : ℝ)) ≤ B j+J j := by
    have H := Mata2024.Bridges.canonicalLegInjectionUpperBound (Y j) (hy0 j) (hy j)
      (a j) (z j) u (h j) hU (ha j) (B j)
    have hB' := hB j
    have hX : ENNReal.ofReal (r j 0 (h j : ℝ)) ≤ B j := by
      simpa only [r,G,Real.toNNReal_coe,zero_add,neg_zero,max_self,add_zero] using hB'
    have hX' : ENNReal.ofReal (if 0 < a j then
        Rst (fun t => if t < 0 then 0 else (0:ℝ)+Y j t.toNNReal) (a j) (h j : ℝ)
        else (variationOnFromTo (Y j) univ 0 (h j)-Y j (h j))/2+max (-(0:ℝ)) 0) ≤ B j := by
      simpa only [zero_add,neg_zero,max_self,add_zero] using hB'
    have H' := H hX'
    have H'' : ENNReal.ofReal (r j (z j) (u : ℝ)) ≤ B j+ENNReal.ofReal (max 0 (-(z j))) := by
      simpa only [r,G,Real.toNNReal_coe] using H'
    exact H''.trans (add_le_add le_rfl (hJ j))
  have hPrev (j : ℕ) :
      0 ≤ leftLim (r j (z j)) (h j : ℝ) ∧
        ENNReal.ofReal (leftLim (r j (z j)) (h j : ℝ)) ≤ B j+J j := by
    obtain ⟨L,R,_,hneg,hLR,_,_,_,_⟩ :=
      Mata2024.Bridges.canonicalLegStieltjesPair (Y j) (hy0 j) (hy j) (a j) (z j) (ha j)
    have hc : ∀ᶠ u in 𝓝[<] (h j:ℝ), 0 ≤ u :=
      mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds (by exact_mod_cast hh j))
    have he : leftLim (r j (z j)) (h j:ℝ) = leftLim R (h j:ℝ) := by
      apply leftLim_eq_of_tendsto
      refine (R.mono.tendsto_leftLim (h j:ℝ)).congr' ?_
      filter_upwards [hc] with u hu
      have H := (hLR u.toNNReal).2
      rw [Real.coe_toNNReal _ hu] at H
      exact H
    rw [he]
    have hn : (-1:ℝ) < (h j:ℝ) := (by norm_num : (-1:ℝ)<0).trans_le (h j).coe_nonneg
    have h₀ := R.mono.le_leftLim hn
    rw [hneg _ (by norm_num)] at h₀
    refine ⟨h₀,?_⟩
    have H : R (h j : ℝ) = r j (z j) (h j : ℝ) := by
      simpa only [r,G,Real.toNNReal_coe] using (hLR (h j)).2
    exact (ENNReal.ofReal_le_ofReal ((R.mono.leftLim_le le_rfl).trans_eq H)).trans (hR j _ le_rfl)
  intro n u hu
  change ENNReal.ofReal ((∑ j ∈ Finset.range n,leftLim (r j (z j)) (h j : ℝ))+r n (z n) (u : ℝ))
    ≤ ∑ j ∈ Finset.range (n+1),(B j+J j)
  have hPos : 0 ≤ r n (z n) (u:ℝ) := by
    obtain ⟨L,R,_,hr,hLR,_,_,_,_⟩ :=
      Mata2024.Bridges.canonicalLegStieltjesPair (Y n) (hy0 n) (hy n) (a n) (z n) (ha n)
    have H := R.mono (show (-1:ℝ) ≤ (u:ℝ) from (by norm_num : (-1:ℝ)≤0).trans u.coe_nonneg)
    rw [hr (-1) (by norm_num),(hLR u).2] at H
    simpa only [r,G,Real.toNNReal_coe] using H
  rw [ENNReal.ofReal_add (Finset.sum_nonneg (fun j _ => (hPrev j).1)) hPos,
    ENNReal.ofReal_sum_of_nonneg (fun j _ => (hPrev j).1),Finset.sum_range_succ]
  exact add_le_add (Finset.sum_le_sum (fun j _ => (hPrev j).2)) (hR n u hu)
