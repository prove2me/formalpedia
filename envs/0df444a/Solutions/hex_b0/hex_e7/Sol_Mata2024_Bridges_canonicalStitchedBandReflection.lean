-- Prove2me | solution 1 for Mata2024.Bridges.canonicalStitchedBandReflection
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:41:55.30861+00:00
-- url     : https://prove2.me/submissions/ca6dd24a-aa49-4fec-8b99-c838107b7cdf

import Theorems.hex_f3.hex_c5.Thm_Mata2024_Bridges_stitchedStieltjesRegulator
import Theorems.hex_f9.hex_59.Thm_Mata2024_Bridges_stieltjesTranslatedSegment
import Theorems.hex_5f.hex_13.Thm_Mata2024_Bridges_segmentedMeasureSingularity
import Theorems.hex_3f.hex_bf.Thm_Mata2024_Bridges_translatedSegmentContact
import Theorems.hex_bc.hex_38.Thm_Mata2024_Bridges_translateRestrictSingular
import Theorems.hex_f8.hex_21.Thm_Mata2024_Bridges_recursiveSegmentRegulatorBalance
import Mathlib
open MeasureTheory Set Filter Function
open scoped ENNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 1400000

theorem solution (X : ℝ → ℝ) (hXm : Measurable X) (x : ℝ)
    (τ : ℕ → ℝ) (hτ : StrictMono τ) (hτ₀ : τ 0 = 0)
    (N : ℝ → ℕ) (hNm : Measurable N) (hN : ∀ t ≥ 0, τ (N t) ≤ t ∧ t < τ (N t+1))
    (Y : ℕ → ℝ → ℝ) (mark b : ℕ → ℝ)
    (CL CR : ℕ → ℝ → ℝ → ℝ)
    (hX : ∀ t ≥ 0, X t =
      (∑ j ∈ Finset.range (N t),(Y j (τ (j+1)-τ j)+mark j))+Y (N t) (t-τ (N t)))
    (hLocal : ∀ n z, ∃ U V : StieltjesFunction ℝ,
      (∀ s < 0, U s = 0) ∧ (∀ s < 0, V s = 0) ∧
      (∀ s ≥ 0, U s = CL n z s ∧ V s = CR n z s) ∧
      (∀ s ≥ 0, z+Y n s-U s+V s ∈ Icc 0 (b n)) ∧
      U.measure {s | 0 ≤ s ∧ z+Y n s-U s+V s = b n}ᶜ = 0 ∧
      V.measure {s | 0 ≤ s ∧ z+Y n s-U s+V s = 0}ᶜ = 0 ∧ U.measure ⟂ₘ V.measure) :
    let d (n : ℕ) := τ (n+1)-τ n
    let l (n : ℕ) (z : ℝ) := leftLim (CL n z) (d n)
    let r (n : ℕ) (z : ℝ) := leftLim (CR n z) (d n)
    let z : ℕ → ℝ := Nat.rec x (fun n y => y+Y n (d n)+mark n-l n y+r n y)
    ∃ L R : StieltjesFunction ℝ,
      (∀ t < 0, L t = 0) ∧ (∀ t < 0, R t = 0) ∧
      (∀ t ≥ 0, x+X t-L t+R t ∈ Icc 0 (b (N t))) ∧
      L.measure {t | 0 ≤ t ∧ x+X t-L t+R t = b (N t)}ᶜ = 0 ∧
      R.measure {t | 0 ≤ t ∧ x+X t-L t+R t = 0}ᶜ = 0 ∧ L.measure ⟂ₘ R.measure ∧
      ∀ t ≥ 0, L t = (∑ j ∈ Finset.range (N t),l j (z j)) + CL (N t) (z (N t)) (t-τ (N t)) ∧
        R t = (∑ j ∈ Finset.range (N t),r j (z j)) + CR (N t) (z (N t)) (t-τ (N t)) := by
  classical
  dsimp only
  choose U V hU hV hUV hBand hLu hRu hSing using hLocal
  let d (n : ℕ) := τ (n+1)-τ n
  let l (n : ℕ) (z : ℝ) := leftLim (CL n z) (d n)
  let r (n : ℕ) (z : ℝ) := leftLim (CR n z) (d n)
  let z : ℕ → ℝ := Nat.rec x (fun n y => y+Y n (d n)+mark n-l n y+r n y)
  let A (n : ℕ) := U n (z n)
  let B (n : ℕ) := V n (z n)
  obtain ⟨L,hLn,hLm,hLe⟩ :=
    Mata2024.Bridges.stitchedStieltjesRegulator A (fun n => hU n (z n)) τ hτ hτ₀ N hN
  obtain ⟨R,hRn,hRm,hRe⟩ :=
    Mata2024.Bridges.stitchedStieltjesRegulator B (fun n => hV n (z n)) τ hτ hτ₀ N hN
  have hLeft (n : ℕ) :
      leftLim (A n) (d n) = l n (z n) ∧ leftLim (B n) (d n) = r n (z n) := by
    have H : 0 < d n := sub_pos.mpr (hτ (Nat.lt_succ_self n))
    have hPos : ∀ᶠ u in 𝓝[<] (d n), 0 ≤ u :=
      mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds H)
    constructor
    · symm
      apply leftLim_eq_of_tendsto
      refine ((A n).mono.tendsto_leftLim (d n)).congr' ?_
      filter_upwards [hPos] with s hs
      exact (hUV n (z n) s hs).1
    · symm
      apply leftLim_eq_of_tendsto
      refine ((B n).mono.tendsto_leftLim (d n)).congr' ?_
      filter_upwards [hPos] with s hs
      exact (hUV n (z n) s hs).2
  have hLe' (t : ℝ) (ht : 0 ≤ t) :
      L t = (∑ j ∈ Finset.range (N t),l j (z j)) + A (N t) (t-τ (N t)) := by
    refine (hLe t ht).trans ?_
    apply congrArg₂ (·+·) _ rfl
    exact Finset.sum_congr rfl (fun j _ => (hLeft j).1)
  have hRe' (t : ℝ) (ht : 0 ≤ t) :
      R t = (∑ j ∈ Finset.range (N t),r j (z j)) + B (N t) (t-τ (N t)) := by
    refine (hRe t ht).trans ?_
    apply congrArg₂ (·+·) _ rfl
    exact Finset.sum_congr rfl (fun j _ => (hLeft j).2)
  have hReserve (t : ℝ) (ht : 0 ≤ t) :
      x+X t-L t+R t =
        z (N t)+Y (N t) (t-τ (N t))-A (N t) (t-τ (N t))+B (N t) (t-τ (N t)) := by
    have H := Mata2024.Bridges.recursiveSegmentRegulatorBalance x (fun n => Y n (d n)) mark l r (N t)
    change z (N t) = x+(∑ j ∈ Finset.range (N t),(Y j (d j)+mark j)) -
      (∑ j ∈ Finset.range (N t),l j (z j))+
      (∑ j ∈ Finset.range (N t),r j (z j)) at H
    rw [hX t ht,hLe' t ht,hRe' t ht]
    linarith
  let K (f : ℝ→ℝ) := {t : ℝ | 0 ≤ t ∧ x+X t-L t+R t = f t}
  have hKm (f : ℝ→ℝ) (hf : Measurable f) : MeasurableSet (K f) := by
    exact measurableSet_Ici.inter (measurableSet_eq_fun
      (((measurable_const.add hXm).sub L.mono.measurable).add R.mono.measurable) hf)
  have he (n : ℕ) (s : ℝ) (hs : s ∈ Ico 0 (d n)) : N (τ n+s) = n := by
    have ha : 0 ≤ τ n := hτ₀ ▸ hτ.monotone (Nat.zero_le n)
    have hbs := hN (τ n+s) (add_nonneg ha hs.1)
    apply le_antisymm
    · by_contra! h
      have hh := (hτ.monotone (Nat.succ_le_iff.mpr h)).trans hbs.1
      linarith [hs.2]
    · by_contra! h
      have hh := hτ.monotone (Nat.succ_le_iff.mpr h)
      linarith [hs.1,hbs.2]
  have hC (n : ℕ) (s : ℝ) (hs : s ∈ Ico 0 (d n)) :
      x+X (τ n+s)-L (τ n+s)+R (τ n+s) = z n+Y n s-A n s+B n s := by
    have ha : 0 ≤ τ n := hτ₀ ▸ hτ.monotone (Nat.zero_le n)
    rw [hReserve _ (add_nonneg ha hs.1),he n s hs]
    have h : τ n+s-τ n = s := by ring
    rw [h]
  let μ (D : ℕ→StieltjesFunction ℝ) (j : ℕ) :=
    ((D j).measure.restrict (Iio (d j))).map (fun s => τ j+s)
  let I (j : ℕ) := Ico (τ j) (τ (j+1))
  have hDis (j k : ℕ) (hjk : j ≠ k) : Disjoint (I j) (I k) := by
    apply Set.disjoint_left.mpr
    intro t hj hk
    rcases lt_or_gt_of_ne hjk with h | h
    · exact hj.2.not_ge ((hτ.monotone (Nat.succ_le_iff.mpr h)).trans hk.1)
    · exact hk.2.not_ge ((hτ.monotone (Nat.succ_le_iff.mpr h)).trans hj.1)
  have hit (D : ℕ→StieltjesFunction ℝ) (hD : ∀ n t, t < 0 → D n t = 0) (n : ℕ) :
      μ D n (I n)ᶜ = 0 :=
    (Mata2024.Bridges.stieltjesTranslatedSegment (D n) (hD n) (τ n) (τ (n+1)) (hτ (Nat.lt_succ_self n))).1
  have hn (D : StieltjesFunction ℝ) (hD : ∀ t < 0, D t = 0) : D.measure (Iio 0) = 0 := by
    have ht : Tendsto D atBot (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_lt_atBot (0:ℝ)] with s hs
      exact (hD s hs).symm
    have hl : leftLim D 0 = 0 := by
      apply leftLim_eq_of_tendsto
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(self_mem_nhdsWithin : ∀ᶠ s in 𝓝[<] (0:ℝ), s ∈ Iio (0:ℝ))] with s hs
      exact (hD s hs).symm
    rw [D.measure_Iio ht,hl,sub_zero,ENNReal.ofReal_zero]
  have hL : Measure.sum (μ A) (K (b ∘ N))ᶜ = 0 := by
    have hm := hKm _ ((measurable_from_nat (f := b)).comp hNm)
    rw [Measure.sum_apply _ hm.compl]
    have hzero (n : ℕ) : μ A n (K (b ∘ N))ᶜ = 0 := by
      apply Mata2024.Bridges.translatedSegmentContact _ _ _ _ _ hm (hLu n (z n)) (hn _ (hU n (z n)))
      intro s hs hk
      refine ⟨add_nonneg (hτ₀ ▸ hτ.monotone (Nat.zero_le n)) hs.1,?_⟩
      rw [hC n s hs]
      simpa only [Function.comp_apply,he n s hs] using hk.2
    simp_rw [hzero,tsum_zero]
  have hR : Measure.sum (μ B) (K (fun _ => 0))ᶜ = 0 := by
    have hm := hKm (fun _ : ℝ => 0) measurable_const
    rw [Measure.sum_apply _ hm.compl]
    have hzero (n : ℕ) : μ B n (K (fun _ => 0))ᶜ = 0 := by
      apply Mata2024.Bridges.translatedSegmentContact _ _ _ _ _ hm (hRu n (z n)) (hn _ (hV n (z n)))
      intro s hs hk
      refine ⟨add_nonneg (hτ₀ ▸ hτ.monotone (Nat.zero_le n)) hs.1,?_⟩
      rw [hC n s hs]
      exact hk.2
    simp_rw [hzero,tsum_zero]
  refine ⟨L,R,hLn,hRn,?_,?_,?_,?_,?_⟩
  · intro t ht
    rw [hReserve t ht]
    exact hBand (N t) (z (N t)) _ (sub_nonneg.mpr (hN t ht).1)
  · exact hLm.symm ▸ hL
  · exact hRm.symm ▸ hR
  · rw [hLm,hRm]
    exact Mata2024.Bridges.segmentedMeasureSingularity I (fun _ => measurableSet_Ico) hDis
      (μ A) (μ B) (hit A (fun n => hU n (z n))) (hit B (fun n => hV n (z n)))
      (fun n => Mata2024.Bridges.translateRestrictSingular _ _ (hSing n (z n)) _ _)
  · intro t ht
    have hs : 0 ≤ t-τ (N t) := sub_nonneg.mpr (hN t ht).1
    have he := hUV (N t) (z (N t)) (t-τ (N t)) hs
    change L t = (∑ j ∈ Finset.range (N t),l j (z j)) + CL (N t) (z (N t)) (t-τ (N t)) ∧
      R t = (∑ j ∈ Finset.range (N t),r j (z j)) + CR (N t) (z (N t)) (t-τ (N t))
    rw [hLe' t ht,hRe' t ht]
    exact ⟨congrArg (fun q => _+q) he.1,congrArg (fun q => _+q) he.2⟩
