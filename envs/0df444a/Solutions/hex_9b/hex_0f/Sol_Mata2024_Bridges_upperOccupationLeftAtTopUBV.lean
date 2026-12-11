-- Prove2me | solution 1 for Mata2024.Bridges.upperOccupationLeftAtTopUBV
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:50:49.776957+00:00
-- url     : https://prove2.me/submissions/9c70a6ab-5e01-4822-898d-5be31e060edb

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Theorems.hex_00.hex_90.Thm_Mata2024_Bridges_upperOccupationMeasurableVersions
import Theorems.hex_56.hex_c6.Thm_Mata2024_Bridges_upperInteriorKillLeftLimit
import Theorems.hex_03.hex_1c.Thm_Mata2024_Bridges_ubvRunningSupPositive
import Theorems.hex_fa.hex_a3.Thm_Mata2024_Bridges_boundedProductKillConvergence
import Theorems.hex_ca.hex_53.Thm_Mata2024_Bridges_occupationProductRealBounded
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M) (hVb : ¬BV M)
    (b α C : ℝ) (hb : 0 < b) (hα : 0 < α) (hC : 0 ≤ C)
    (f : ℝ→ℝ) (hf : Measurable f) (hB : ∀ y, ‖f y‖ ≤ C) :
    (∀ weak : Bool,
      let L (x : ℝ) := occupation P α (upper M b x)
        (if weak then weakBelow (upper M b x) 0 else strictBelow (upper M b x) 0) f
      ContinuousWithinAt L (Iio b) b) := by
  classical
  intro weak
  dsimp only
  let L (x : ℝ) := occupation P α (upper M b x)
    (if weak then weakBelow (upper M b x) 0 else strictBelow (upper M b x) 0) f
  change Tendsto L (𝓝[<] b) (𝓝 (L b))
  apply tendsto_iff_seq_tendsto.mpr
  intro z hz
  have hZ : ∀ᶠ n in atTop, z n ∈ Ioo (0:ℝ) b :=
    hz.eventually (inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds hb)) self_mem_nhdsWithin)
  let x (n : ℕ) := if z n ∈ Ioo (0:ℝ) b then z n else b/2
  have hx (n : ℕ) : x n ∈ Ioo (0:ℝ) b := by
    unfold x
    split_ifs with h
    · exact h
    · exact ⟨by linarith,by linarith⟩
  have hEq : z =ᶠ[atTop] x := hZ.mono (fun n hn => (if_pos hn).symm)
  have hxT : Tendsto x atTop (𝓝 b) := (hz.mono_right nhdsWithin_le_nhds).congr' hEq
  suffices H : Tendsto (fun n => L (x n)) atTop (𝓝 (L b)) by
    exact H.congr' (hEq.symm.mono (fun n hn => congrArg L hn))
  let μ := P.prod (volume.restrict (Ici (0:ℝ)))
  obtain ⟨V,D,S,W,hmV,hmD,hV,hD,hA⟩ := Mata2024.Bridges.upperOccupationMeasurableVersions M hM b hb
  let Y (p : Ω×ℝ) := b-D p.2.toNNReal p.1
  let J (u : ℝ) (p : Ω×ℝ) := min (u+V p) (Y p)
  let Ck (u : ℝ) := if weak then W u else S u
  let Ak (u : ℝ) := if weak then weakBelow (upper M b u) 0 else strictBelow (upper M b u) 0
  have hmJ (u : ℝ) : Measurable (J u) := (measurable_const.add hmV).min (measurable_const.sub hmD)
  have hmC (u : ℝ) (hu : u∈Ioc 0 b) : Measurable (fun ω => (Ck u ω : ℝ≥0∞)) := by
    cases weak
    · exact (hA u hu).1
    · exact (hA u hu).2.1
  have hData (u : ℝ) (hu : u∈Ioc 0 b) :
      ∀ᵐ ω ∂P, (∀ t : ℝ, upper M b u t.toNNReal ω = J u (ω,t)) ∧ Ak u ω=Ck u ω := by
    filter_upwards [(hA u hu).2.2] with ω ho
    refine ⟨ho.1,?_⟩
    cases weak
    · exact ho.2.1
    · exact ho.2.2
  have hYle : ∀ᵐ p ∂μ, Y p ≤ b+V p := by
    have H := (Measure.quasiMeasurePreserving_fst (μ := P) (ν := volume.restrict (Ici (0:ℝ)))).ae
      ((hA b ⟨hb,le_rfl⟩).2.2.and hD)
    filter_upwards [H] with p hp
    have he := (hp.1.1 p.2).symm.trans (hp.2 p.2.toNNReal)
    change b-D p.2.toNNReal p.1 ≤ b+V (p.1,p.2)
    rw [← he]
    exact min_le_left _ _
  have hGt : ∀ᵐ p ∂μ,Y p < b+V p := by
    have H := (Measure.quasiMeasurePreserving_fst (μ := P) (ν := volume.restrict (Ici (0:ℝ)))).ae
      ((Mata2024.Bridges.ubvRunningSupPositive M hVb).and (hV.and hD))
    have ht : ∀ᵐ p ∂μ, 0<p.2 :=
      (Measure.quasiMeasurePreserving_snd (μ := P) (ν := volume.restrict (Ici (0:ℝ)))).ae
        (by rw [← restrict_Ioi_eq_restrict_Ici]; exact ae_restrict_mem measurableSet_Ioi)
    filter_upwards [H,ht] with p hp ht'
    have hS := hp.1 p.2.toNNReal (Real.toNNReal_pos.mpr ht')
    change b-D p.2.toNNReal p.1 < b+V (p.1,p.2)
    rw [← hp.2.2 p.2.toNNReal,hp.2.1 p.2]
    unfold upper Kyprianou.Ch03.reflectedSup
    rw [sub_self,max_eq_right hS.le]
    linarith
  have hVlim : ∀ᵐ p ∂μ,Tendsto (fun n => f (J (x n) p)) atTop (𝓝 (f (Y p))) := by
    filter_upwards [hGt] with p hp
    have H : ∀ᶠ n in atTop,Y p < x n+V p := (hxT.add_const (V p)).eventually (lt_mem_nhds hp)
    refine tendsto_const_nhds.congr' ?_
    exact H.mono (fun n hn => by change f (Y p)=f (min (x n+V p) (Y p)); rw [min_eq_right hn.le])
  have hLim : ∀ᵐ ω ∂P,
      Tendsto (fun n => (Ck (x n) ω : ℝ≥0∞)) atTop (𝓝 (Ck b ω : ℝ≥0∞)) ∧
        ∀ n, Ck (x n) ω ≤ Ck b ω := by
    have hN : ∀ᵐ ω ∂P, ∀ n, Ak (x n) ω=Ck (x n) ω := by
      rw [ae_all_iff]; intro n
      exact (hData (x n) ⟨(hx n).1,(hx n).2.le⟩).mono (fun _ h => h.2)
    filter_upwards [hN,hData b ⟨hb,le_rfl⟩,Mata2024.Bridges.upperInteriorKillLeftLimit M hM b hb x hx hxT]
      with ω hn h0 hd
    rw [← h0.2]
    simp_rw [← hn]
    cases weak
    · exact ⟨hd.1,hd.2.2.1⟩
    · exact ⟨hd.2.1,hd.2.2.2⟩
  have H := Mata2024.Bridges.boundedProductKillConvergence P α C hα hC Y (fun n => J (x n))
    (fun ω => (Ck b ω : ℝ≥0∞)) (fun n ω => (Ck (x n) ω : ℝ≥0∞)) hLim
    (fun n => hmC _ ⟨(hx n).1,(hx n).2.le⟩) (fun n => hmJ _) f hf hB hVlim
  have EQ (u : ℝ) (hu : u∈Ioc 0 b) := (Mata2024.Bridges.occupationProductRealBounded P α hα
    (upper M b u) (J u) (Ak u) (Ck u) f C hC hf hB (hmJ u) (hmC u hu) (hData u hu)).2.2.2
  let K (A : Ω→ℝ≥0∞) (B : Ω×ℝ→ℝ) (p : Ω×ℝ) :=
    if (p.2.toNNReal : ℝ≥0∞) < A p.1 then Real.exp (-α*p.2)*f (B p) else 0
  have E (u : ℝ) (hu : u∈Ioc 0 b) :
      L u = ∫ p, K (fun ω => (Ck u ω : ℝ≥0∞)) (J u) p ∂μ := by
    refine (EQ u hu).trans ?_
    apply integral_congr_ae
    apply Eventually.of_forall
    intro p
    have h : ((p.2.toNNReal : WithTop ℝ≥0) < Ck u p.1) ↔
        ((p.2.toNNReal : ℝ≥0∞) < (Ck u p.1 : ℝ≥0∞)) := Iff.rfl
    by_cases hz : (p.2.toNNReal : ℝ≥0∞) < (Ck u p.1 : ℝ≥0∞)
    · simp only [K,if_pos hz,if_pos (h.mpr hz)]
    · simp only [K,if_neg hz,if_neg (h.not.mpr hz)]
  have h0 : L b = ∫ p, K (fun ω => (Ck b ω : ℝ≥0∞)) Y p ∂μ := by
    rw [E b ⟨hb,le_rfl⟩]
    apply integral_congr_ae
    filter_upwards [hYle] with p hp
    by_cases hz : (p.2.toNNReal : ℝ≥0∞) < (Ck b p.1 : ℝ≥0∞)
    · simp only [K,J,min_eq_right hp,if_pos hz]
    · simp only [K,if_neg hz]
  rw [h0]
  exact H.congr (fun n => (E (x n) ⟨(hx n).1,(hx n).2.le⟩).symm)
