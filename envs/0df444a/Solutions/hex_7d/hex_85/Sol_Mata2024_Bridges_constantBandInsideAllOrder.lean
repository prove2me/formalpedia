-- Prove2me | solution 1 for Mata2024.Bridges.constantBandInsideAllOrder
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:43:48.948698+00:00
-- url     : https://prove2.me/submissions/d8db7a45-fa05-4df5-b3ee-5d682a43b4be

import Theorems.hex_74.hex_b6.Thm_Mata2024_Bridges_canonicalLegStieltjesPair
import Theorems.hex_a1.hex_d5.Thm_Mata2024_Bridges_constantBandStieltjesInitialClip
import Theorems.hex_70.hex_17.Thm_Noba2021_Bridges_initialAtomPathHyp
import Theorems.hex_db.hex_bc.Thm_Noba2021_Bridges_orderedBandPathComparison
import Theorems.hex_7c.hex_86.Thm_Noba2021_Bridges_sameBandRegulatorIncrements
import Theorems.hex_ba.hex_48.Thm_Noba2021_Bridges_atomStieltjesBridge
import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Definitions.hex_a4.hex_a3.Def_LeanLevy_Processes_Cadlag
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution (Y : ℝ≥0 → ℝ) (hy0 : Y 0 = 0) (hy : IsCadlag Y)
    (a x y : ℝ) (ha : 0 < a) (hx : 0 ≤ x) (hxy : x ≤ y) (hyB : y ≤ a) :
    let G (z : ℝ) (t : ℝ) := if t < 0 then 0 else z+Y t.toNNReal
    ∀ t : ℝ≥0, Lst (G x) a (t : ℝ) ≤ Lst (G y) a (t : ℝ) ∧
      Rst (G y) a (t : ℝ) ≤ Rst (G x) a (t : ℝ) ∧
      x+Y t-Lst (G x) a (t : ℝ)+Rst (G x) a (t : ℝ) ≤
        y+Y t-Lst (G y) a (t : ℝ)+Rst (G y) a (t : ℝ) := by
  dsimp only
  let G (v : ℝ) (t : ℝ) := if t < 0 then 0 else v+Y t.toNNReal
  let g := G x
  let H := G y
  let e := y-x
  let W (t : ℝ) := g t+e
  have he : 0 ≤ e := sub_nonneg.mpr hxy
  have hEa : e ≤ a := by dsimp [e]; linarith
  obtain ⟨L,R,hL0,hR0,hLR,hG,hLG,hRG,hSg⟩ :=
    Mata2024.Bridges.canonicalLegStieltjesPair Y hy0 hy a x (Or.inl ha)
  obtain ⟨U,V,hU0,hV0,hUV,hH,hUH,hVH,hSh⟩ :=
    Mata2024.Bridges.canonicalLegStieltjesPair Y hy0 hy a y (Or.inl ha)
  have heq (t : ℝ) (ht : 0 ≤ t) : W t = H t := by
    simp only [W,g,H,G,not_lt.mpr ht,if_false,e]
    ring
  have hW (t : ℝ) : W t-U t+V t ∈ Icc 0 a := by
    by_cases ht : 0 ≤ t
    · rw [heq t ht]; exact hH t
    · have hlt : t < 0 := lt_of_not_ge ht
      simpa only [W,g,G,if_pos hlt,hU0 t hlt,hV0 t hlt,zero_add,sub_zero,add_zero] using
        (show e ∈ Icc 0 a from ⟨he,hEa⟩)
  have hUW : U.measure {t | W t-U t+V t < a} = 0 := by
    refine measure_mono_null (t := Iio 0 ∪ {t | H t-U t+V t < a}) ?_
      (measure_union_null (Noba2021.Bridges.atomStieltjesBridge U hU0).2 hUH)
    intro t ht
    by_cases h : t < 0
    · exact Or.inl h
    · exact Or.inr (by simpa only [Set.mem_setOf_eq,← heq t (le_of_not_gt h)] using ht)
  have hVW : V.measure {t | 0 < W t-U t+V t} = 0 := by
    refine measure_mono_null (t := Iio 0 ∪ {t | 0 < H t-U t+V t}) ?_
      (measure_union_null (Noba2021.Bridges.atomStieltjesBridge V hV0).2 hVH)
    intro t ht
    by_cases h : t < 0
    · exact Or.inl h
    · exact Or.inr (by simpa only [Set.mem_setOf_eq,← heq t (le_of_not_gt h)] using ht)
  have hne : (-1:ℝ) < 0 := by norm_num
  have hOrd (t : ℝ) (ht : 0 ≤ t) : g t-L t+R t ≤ W t-U t+V t :=
    Noba2021.Bridges.orderedBandPathComparison g e 0 a 0 a (-1) le_rfl le_rfl
      L R U V (by simp [hL0 _ hne,hR0 _ hne,hU0 _ hne,hV0 _ hne,he])
      hG hW hRG hUW t (hne.le.trans ht)
  have hpath := Noba2021.Bridges.initialAtomPathHyp Y hy x a ha
  have h0xy : L 0 = 0 ∧ R 0 = 0 := by
    have H := Mata2024.Bridges.constantBandStieltjesInitialClip g a L R hL0 hR0 (hG 0) hLG hRG hSg
    simpa [g,G,hy0,max_eq_left (sub_nonpos.mpr (hxy.trans hyB)),max_eq_left (neg_nonpos.mpr hx)] using H
  have h0uv : U 0 = 0 ∧ V 0 = 0 := by
    have HH := Mata2024.Bridges.constantBandStieltjesInitialClip H a U V hU0 hV0 (hH 0) hUH hVH hSh
    simpa [H,G,hy0,max_eq_left (sub_nonpos.mpr hyB),max_eq_left (neg_nonpos.mpr (hx.trans hxy))] using HH
  intro t
  have Hin := Noba2021.Bridges.sameBandRegulatorIncrements g W a e ha hpath.rc hpath.ll
    (fun _ _ => rfl) L R U V hG hW hLG hUW hRG hVW hOrd 0 (t : ℝ) le_rfl t.coe_nonneg
  have HH := Hin
  rw [h0xy.1,h0xy.2,h0uv.1,h0uv.2,sub_zero,sub_zero,sub_zero,sub_zero] at HH
  refine ⟨?_,?_,?_⟩
  · simpa only [G,← ((hLR t).1.trans (if_pos ha)),← ((hUV t).1.trans (if_pos ha))] using HH.1
  · simpa only [G,← ((hLR t).2.trans (if_pos ha)),← ((hUV t).2.trans (if_pos ha))] using HH.2
  · have Ht := hOrd (t:ℝ) t.coe_nonneg
    rw [heq (t:ℝ) t.coe_nonneg] at Ht
    simpa only [g,H,G,not_lt.mpr t.coe_nonneg,if_false,Real.toNNReal_coe,
      ← ((hLR t).1.trans (if_pos ha)),← ((hLR t).2.trans (if_pos ha)),
      ← ((hUV t).1.trans (if_pos ha)),← ((hUV t).2.trans (if_pos ha))] using Ht
