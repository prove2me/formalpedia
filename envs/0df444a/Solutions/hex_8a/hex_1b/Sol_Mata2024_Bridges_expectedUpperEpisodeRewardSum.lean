-- Prove2me | solution 1 for Mata2024.Bridges.expectedUpperEpisodeRewardSum
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T18:22:46.779088+00:00
-- url     : https://prove2.me/submissions/a7c691a5-1ad4-4207-9e95-78d102452270

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_6b.hex_fc.Thm_Mata2024_Bridges_exponentialUpperEpisodeIndicator
import Theorems.hex_69.hex_f3.Thm_Mata2024_Bridges_expectedDiscountedUpperEpisode
import Theorems.hex_f9.hex_03.Thm_Mata2024_Bridges_disjointEpisodeRewardSum
import Theorems.hex_37.hex_51.Thm_Mata2024_Bridges_exponentialProductOccupationAtRate
import Theorems.hex_32.hex_bf.Thm_Mata2024_Bridges_modelUpperEpisodeReserve
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false
noncomputable section
open scoped Classical

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (q a x : ℝ) (hq : 0<q) (ha : 0<a)
    (f : ℝ→ℝ) (hf : Measurable f) (C : ℝ) (hfC : ∀ y,0≤f y ∧ f y≤C)
    (U D : ℕ→Ω→WithTop ℝ≥0)
    (hS : ∀ n,IsStoppingTime F (U n) ∧ IsStoppingTime F (D n))
    (hInit : U 0=firstAbove (lower M x) a)
    (hClock : let A (p : ℝ≥0 → ℝ) := firstAbove (fun t (_ : Unit) => LevyExtrema.SBA.runSup p t-p t) a ()
      (∀ n, (∀ ω, U n ω=⊤ → D n ω=⊤) ∧ (∀ ω, D n ω=⊤ → U (n+1) ω=⊤) ∧
        (∀ᵐ ω ∂P, ∀ s : ℝ≥0, U n ω=(s:WithTop ℝ≥0) →
          let L : ℝ≥0∞ := A (fun u => M.X (s+u) ω-M.X s ω)
          (D n ω:ℝ≥0∞)=(s:ℝ≥0∞)+L) ∧
        (∀ᵐ ω ∂P, ∀ s : ℝ≥0, D n ω=(s:WithTop ℝ≥0) →
          let L : ℝ≥0∞ := A (fun u => -(M.X (s+u) ω-M.X s ω))
          (U (n+1) ω:ℝ≥0∞)=(s:ℝ≥0∞)+L)))
    (hSum : Summable (fun n => ∫ ω,disc q (U n ω) ∂P))
    (hAD : ∀ᵐ ω ∂P, (∀ n, U n ω ≤ D n ω ∧ D n ω ≤ U (n+1) ω) ∧
        ∀ t : ℝ≥0, ∃ N : ℕ, ∀ n ≥ N,
          (t:WithTop ℝ≥0) < U n ω ∧ (t:WithTop ℝ≥0) < D n ω)
    (Z : Ω×ℝ→ℝ) (hmZ : Measurable Z)
    (hZ : ∀ᵐ ω ∂P, ∀ t,Z (ω,t)=reserve M x (barrier M a x) t.toNNReal ω) :
    let S (n : ℕ) : Set (Ω×ℝ) := {z | U n z.1≤(z.2.toNNReal:WithTop ℝ≥0) ∧
      (z.2.toNNReal:WithTop ℝ≥0)<D n z.1}
    let δ (p : ℝ≥0→ℝ) := firstAbove (fun t (_ : Unit) => LevyExtrema.SBA.runSup p t-p t) a ()
    let g (p : ℝ≥0→ℝ) (u : ℝ≥0) := f (a-(LevyExtrema.SBA.runSup p u-p u))
    (∫ z,(⋃ n,S n).indicator (f ∘ Z) z ∂P.prod (expMeasure q)) =
      q*(∑' n,∫ ω,disc q (U n ω) ∂P)*
        (∫ ω,∫ t in Ici (0:ℝ), if (t.toNNReal:WithTop ℝ≥0)<δ (fun u => M.X u ω)
          then Real.exp (-q*t)*g (fun u => M.X u ω) t.toNNReal else 0 ∂volume ∂P) := by
  dsimp only
  letI : IsProbabilityMeasure (expMeasure q) := isProbabilityMeasure_expMeasure hq
  let μ := P.prod (expMeasure q)
  let π := barrier M a x
  let S (n : ℕ) : Set (Ω×ℝ) := {z | U n z.1≤(z.2.toNNReal:WithTop ℝ≥0) ∧
    (z.2.toNNReal:WithTop ℝ≥0)<D n z.1}
  let δ (p : ℝ≥0→ℝ) := firstAbove (fun t (_ : Unit) => LevyExtrema.SBA.runSup p t-p t) a ()
  let g (p : ℝ≥0→ℝ) (u : ℝ≥0) := f (a-(LevyExtrema.SBA.runSup p u-p u))
  let J := ∫ ω,∫ t in Ici (0:ℝ), if (t.toNNReal:WithTop ℝ≥0)<δ (fun u => M.X u ω)
    then Real.exp (-q*t)*g (fun u => M.X u ω) t.toNNReal else 0 ∂volume ∂P
  have hm (T : Ω→WithTop ℝ≥0) (hT : IsStoppingTime F T) :
      Measurable (fun ω => (T ω:ℝ≥0∞)) := hT.measurable.mono hT.measurableSpace_le le_rfl
  have hh := Mata2024.Bridges.exponentialUpperEpisodeIndicator P q hq U D
    (fun n => hm _ (hS n).1) (fun n => hm _ (hS n).2) hAD
  have hP := Mata2024.Bridges.modelUpperEpisodeReserve M a x ha U D hInit hClock
  have hC : 0≤C := (hfC 0).1.trans (hfC 0).2
  have hE (n : ℕ) : (∫ z,(S n).indicator (f ∘ Z) z ∂μ) =
      q*(∫ ω,disc q (U n ω) ∂P)*J := by
    let H := (S n).indicator (f ∘ Z)
    have hmH : Measurable H := (hf.comp hmZ).indicator (hh.1 n)
    have hI : Integrable H μ := Integrable.of_bound hmH.aestronglyMeasurable C (ae_of_all _ (fun z => by
      change ‖(S n).indicator (f ∘ Z) z‖ ≤ C
      by_cases hz : z∈S n
      · rw [indicator_of_mem hz,Function.comp_apply,Real.norm_of_nonneg (hfC (Z z)).1]
        exact (hfC (Z z)).2
      · rw [indicator_of_notMem hz,norm_zero]; exact hC))
    have hF : let δ (p : ℝ≥0→ℝ) :=
        firstAbove (fun t (_ : Unit) => LevyExtrema.SBA.runSup p t-p t) a ()
      ∀ᵐ ω ∂P, ∀ s : ℝ≥0, U n ω=(s:WithTop ℝ≥0) →
        let p (u : ℝ≥0) := M.X (s+u) ω-M.X s ω
        D n ω=(s:WithTop ℝ≥0)+δ p ∧
        ∀ u : ℝ≥0,(u:WithTop ℝ≥0)<δ p → reserve M x π (s+u) ω=a-(LevyExtrema.SBA.runSup p u-p u) := by
      dsimp only
      filter_upwards [(hClock n).2.2.1,hP] with ω ho hp
      intro s hs
      exact ⟨ho s hs,hp n s hs⟩
    have H₀ := Mata2024.Bridges.exponentialProductOccupationAtRate P q hq H hmH hI
    have H₁ := Mata2024.Bridges.expectedDiscountedUpperEpisode M q a hq f hf
      (reserve M x π) (U n) (D n) (hS n).1 hF
    rw [H₀, mul_assoc]
    congr 1
    rw [← H₁]
    apply integral_congr_ae
    filter_upwards [hZ] with ω hω
    apply setIntegral_congr_fun measurableSet_Ici
    intro t _
    dsimp only [H]
    by_cases h : (ω,t)∈S n
    · have h' : U n ω≤(t.toNNReal:WithTop ℝ≥0) ∧ (t.toNNReal:WithTop ℝ≥0)<D n ω := h
      rw [indicator_of_mem h,if_pos h',Function.comp_apply,hω t]
    · have h' : ¬(U n ω≤(t.toNNReal:WithTop ℝ≥0) ∧ (t.toNNReal:WithTop ℝ≥0)<D n ω) := h
      rw [indicator_of_notMem h,if_neg h',mul_zero]
  have hs : Summable (fun n => ∫ z,(S n).indicator (f ∘ Z) z ∂μ) := by
    simp_rw [hE]
    exact (hSum.mul_left q).mul_right J
  have H := Mata2024.Bridges.disjointEpisodeRewardSum μ (f ∘ Z) (hf.comp hmZ) C
    (fun z => hfC (Z z)) S hh.1 hh.2.2.2.2 hs
  rw [H]
  simp_rw [hE]
  rw [tsum_mul_right,tsum_mul_left]
