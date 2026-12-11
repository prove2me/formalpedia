-- Prove2me | solution 1 for Mata2024.Bridges.constantBandCashBenchmark
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:56:55.315325+00:00
-- url     : https://prove2.me/submissions/b3a2bbc1-e286-4460-8363-5d2a26b6b6cf

import Theorems.hex_74.hex_b6.Thm_Mata2024_Bridges_canonicalLegStieltjesPair
import Theorems.hex_a1.hex_d5.Thm_Mata2024_Bridges_constantBandStieltjesInitialClip
import Theorems.hex_2b.hex_49.Thm_Mata2024_Bridges_constantBandMoveInitialAtoms
import Theorems.hex_4d.hex_9f.Thm_Mata2024_Bridges_constantBandInsideCashComparison
import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Definitions.hex_a4.hex_a3.Def_LeanLevy_Processes_Cadlag
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution (Y : ℝ≥0 → ℝ) (hy0 : Y 0 = 0) (hy : IsCadlag Y)
    (a x : ℝ) (ha : 0 < a) :
    let G (z : ℝ) (t : ℝ) := if t < 0 then 0 else z+Y t.toNNReal
    ∀ t : ℝ≥0,
      Lst (G x) a (t : ℝ) ≤ Lst (G a) a (t : ℝ)+max 0 (x-a) ∧
      Rst (G x) a (t : ℝ) ≤ Rst (G 0) a (t : ℝ)+max 0 (-x) := by
  dsimp only
  let G (z : ℝ) (t : ℝ) := if t < 0 then 0 else z+Y t.toNNReal
  let v := max 0 (min a x)
  let c := max 0 (x-a)
  let d := max 0 (-x)
  have hv : 0 ≤ v := le_max_left _ _
  have hva : v ≤ a := max_le ha.le (min_le_left _ _)
  have hc : 0 ≤ c := le_max_left _ _
  have hd : 0 ≤ d := le_max_left _ _
  have hcd : c = 0 ∨ d = 0 := by
    by_cases h : x ≤ a
    · exact Or.inl (max_eq_left (sub_nonpos.mpr h))
    · exact Or.inr (max_eq_left (by linarith [lt_of_not_ge h]))
  have hvc : 0 < c → v = a := by
    intro ht
    have H : ¬ x ≤ a := fun hh => ht.ne' (max_eq_left (sub_nonpos.mpr hh))
    simp [v,min_eq_left (lt_of_not_ge H).le,max_eq_right ha.le]
  have hvd : 0 < d → v = 0 := by
    intro ht
    have H : ¬ 0 ≤ x := fun hh => ht.ne' (max_eq_left (neg_nonpos.mpr hh))
    have hh := lt_of_not_ge H
    simp [v,min_eq_right (hh.le.trans ha.le),max_eq_left hh.le]
  have hvx : x = v+c-d := by
    dsimp [v,c,d]
    rcases le_or_gt x 0 with h | h
    · rw [min_eq_right (h.trans ha.le),max_eq_left h,max_eq_left (sub_nonpos.mpr (h.trans ha.le)),
        max_eq_right (neg_nonneg.mpr h)]
      ring
    · rcases le_or_gt x a with h₁ | h₁
      · rw [min_eq_right h₁,max_eq_right h.le,max_eq_left (sub_nonpos.mpr h₁),
          max_eq_left (neg_nonpos.mpr h.le)]
        ring
      · rw [min_eq_left h₁.le,max_eq_right ha.le,max_eq_right (sub_nonneg.mpr h₁.le),
          max_eq_left (neg_nonpos.mpr h.le)]
        ring
  obtain ⟨L,R,hL0,hR0,hLR,hBand,hLc,hRc,hS⟩ :=
    Mata2024.Bridges.canonicalLegStieltjesPair Y hy0 hy a v (Or.inl ha)
  obtain ⟨U,V,hU0,hV0,hUV,hBand',hUc,hVc,hS'⟩ :=
    Mata2024.Bridges.canonicalLegStieltjesPair Y hy0 hy a x (Or.inl ha)
  have h0 := Mata2024.Bridges.constantBandStieltjesInitialClip (G v) a L R hL0 hR0
    (hBand 0) hLc hRc hS
  have hLR0 : L 0 = 0 ∧ R 0 = 0 := by
    simpa [G,hy0,max_eq_left (sub_nonpos.mpr hva),max_eq_left (neg_nonpos.mpr hv)] using h0
  have hAtom (A : StieltjesFunction ℝ) (hA : ∀ t < 0, A t = 0) (h0 : A 0 = 0) :
      A.measure {0} = 0 := by
    have H : leftLim A 0 = 0 := by
      apply leftLim_eq_of_tendsto
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(self_mem_nhdsWithin : ∀ᶠ u in 𝓝[<] (0:ℝ), u ∈ Iio (0:ℝ))] with s hs
      exact (hA s hs).symm
    rw [A.measure_singleton,H,h0,sub_zero,ENNReal.ofReal_zero]
  have hG (t : ℝ) : G x t = G v t+(if t < 0 then 0 else c)-(if t < 0 then 0 else d) := by
    by_cases h : t < 0
    · simp [G,h]
    · simp only [G,if_neg h]
      linarith
  have he := Mata2024.Bridges.constantBandMoveInitialAtoms (G v) (G x) a c d hc hd hcd hG L R U V
    hL0 hR0 hU0 hV0 hBand hBand' hLc hRc hUc hVc hS hS'
    (fun hc' => ⟨by simp [G,hy0,hLR0.1,hLR0.2,hvc hc'],hAtom R hR0 hLR0.2⟩)
    (fun hd' => ⟨by simp [G,hy0,hLR0.1,hLR0.2,hvd hd'],hAtom L hL0 hLR0.1⟩)
  intro t
  have H := he (t : ℝ) t.coe_nonneg
  have Hl := (Mata2024.Bridges.constantBandInsideCashComparison Y hy0 hy a v a ha hv hva le_rfl t).1
  have Hr := (Mata2024.Bridges.constantBandInsideCashComparison Y hy0 hy a 0 v ha le_rfl hv hva t).2
  have hU := (hUV t).1.trans (if_pos ha)
  have hV := (hUV t).2.trans (if_pos ha)
  have hL := (hLR t).1.trans (if_pos ha)
  have hR := (hLR t).2.trans (if_pos ha)
  change Lst (G x) a (t : ℝ) ≤ Lst (G a) a (t : ℝ)+c ∧ Rst (G x) a (t : ℝ) ≤ Rst (G 0) a (t : ℝ)+d
  rw [← hU,← hV,H.1,H.2,hL,hR]
  exact ⟨add_le_add_left Hl _,add_le_add_left Hr _⟩
