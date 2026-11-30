-- Prove2me | solution 1 for Kyprianou.Ch05.bivariateMarkedPoissonJumpHorizonV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T10:02:50.767846+00:00
-- url     : https://prove2.me/submissions/563798d0-c8f5-46c1-b43f-4fbe5cb1cef9

import Theorems.hex_7f.hex_a1.Thm_Kyprianou_Ch05_bivariateCrossingAmbientMeasurableV1
import Theorems.hex_da.hex_24.Thm_Kyprianou_Ch05_bivariateAtomCrossingReindexV1
import Theorems.hex_15.hex_a5.Thm_Kyprianou_Ch05_pointFamilyPairLIntegralV1
import Theorems.hex_29.hex_44.Thm_Kyprianou_Ch05_pointFamilyJointRestrictedIntegralMeasurableV1
import Theorems.hex_26.hex_25.Thm_Kyprianou_Ch05_nonnegativeKernelHorizonExhaustionV1
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_81.hex_35.Def_LeanLevy_RandomMeasure_PoissonFiltration
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Topology.Order.LeftRightLim
open MeasureTheory ProbabilityTheory Filter Set Complex Topology Kyprianou.Ch05
open scoped NNReal ENNReal Classical
set_option autoImplicit false

theorem solution
    {Λ : Type} [MeasurableSpace Λ] (Q : Measure Λ) [IsProbabilityMeasure Q]
    (Pi : Measure (ℝ × ℝ)) [SigmaFinite Pi]
    (K : ℕ → Λ → ℕ) (Z : ℕ → ℕ → Λ → ℝ × (ℝ × ℝ))
    (hd : IsPoissonPointFamily K Z ((volume : Measure ℝ).prod Pi) Q)
    (N : LevyStochCalc.Poisson.PoissonRandomMeasure.{0,0,0} Q Pi)
    (hN : ∀ w, N.N w = (poissonRandomMeasure K Z w).restrict (Ici (0 : ℝ) ×ˢ univ))
    (X Y V W : NNReal → Λ → ℝ)
    (hX : ∀ t, Measurable (X t)) (hY : ∀ t, Measurable (Y t))
    (hV : Measurable (Function.uncurry V)) (hW : Measurable (Function.uncurry W))
    (hL : ∀ᵐ w ∂Q, ∀ t, 0 < t →
      V t w = Function.leftLim (fun s => X s w) t ∧ W t w = Function.leftLim (fun s => Y s w) t)
    (hreg : ∀ᵐ w ∂Q, Monotone (fun t => X t w) ∧ Monotone (fun t => Y t w) ∧
      Y 0 w = 0 ∧ (∀ t, ContinuousWithinAt (fun s => X s w) (Ici t) t) ∧
      (∀ t, ContinuousWithinAt (fun s => Y s w) (Ici t) t))
    (hinj : ∀ᵐ w ∂Q, ∀ i j : ℕ × ℕ, i.2 < K i.1 w → j.2 < K j.1 w →
      (Z i.1 i.2 w).1 = (Z j.1 j.2 w).1 → i = j)
    (hmark : ∀ᵐ w ∂Q,
      (∀ i : ℕ × ℕ, i.2 < K i.1 w → 0 < (Z i.1 i.2 w).1 →
        let t := (Z i.1 i.2 w).1.toNNReal
        X t w - Function.leftLim (fun s => X s w) t = (Z i.1 i.2 w).2.1 ∧
        Y t w - Function.leftLim (fun s => Y s w) t = (Z i.1 i.2 w).2.2) ∧
      (∀ t : NNReal, 0 < t → 0 < Y t w - Function.leftLim (fun s => Y s w) t →
        ∃ i : ℕ × ℕ, i.2 < K i.1 w ∧ (Z i.1 i.2 w).1 = (t : ℝ)))
    (η x : ℝ) (T S B A : Set ℝ)
    (hT : MeasurableSet T) (hS : MeasurableSet S) (hB : MeasurableSet B) (hA : MeasurableSet A)
    (hBp : B ⊆ Icc (0 : ℝ) x)
    (H : (NNReal → ℝ × ℝ) → ENNReal) (hHmeas : Measurable H)
    (hH : ∀ f g : NNReal → ℝ, Monotone f → Monotone g → g 0 = 0 →
      (∀ t, ContinuousWithinAt f (Ici t) t) → (∀ t, ContinuousWithinAt g (Ici t) t) →
      H (fun t => (f t,g t)) = ∑' t : NNReal,
        if 0 < t ∧ g t > x ∧ Function.leftLim g t ∈ Icc (0 : ℝ) x ∧
          g t-x ∈ A ∧ x-Function.leftLim g t ∈ B ∧
          f t-Function.leftLim f t ∈ T ∧ Function.leftLim f t ∈ S
        then ENNReal.ofReal (Real.exp (-η*(t : ℝ))) else 0) :
    let psi := fun (s : ℝ) (z : ℝ × ℝ) (w : Λ) =>
      if 0 < s ∧ z.1 ∈ T ∧ V s.toNNReal w ∈ S ∧
        x-W s.toNNReal w ∈ B ∧ W s.toNNReal w+z.2-x ∈ A ∧
        W s.toNNReal w ≤ x ∧ x < W s.toNNReal w+z.2
      then ENNReal.ofReal (Real.exp (-η*s)) else 0
    Tendsto (fun n : ℕ => ∫⁻ w, ∫⁻ z in Icc (0 : ℝ) (n : ℝ) ×ˢ univ,
      psi z.1 z.2 w ∂(N.N w) ∂Q) atTop (nhds (∫⁻ f, H f ∂(Q.map (fun w t => (X t w,Y t w))))) := by
  classical
  dsimp only
  let psi := fun (s : ℝ) (z : ℝ × ℝ) (w : Λ) =>
    if 0 < s ∧ z.1 ∈ T ∧ V s.toNNReal w ∈ S ∧
      x-W s.toNNReal w ∈ B ∧ W s.toNNReal w+z.2-x ∈ A ∧
      W s.toNNReal w ≤ x ∧ x < W s.toNNReal w+z.2
    then ENNReal.ofReal (Real.exp (-η*s)) else 0
  let g (w : Λ) (z : ℝ × (ℝ × ℝ)) := psi z.1 z.2 w
  have hg : Measurable (Function.uncurry g) :=
    bivariateCrossingAmbientMeasurableV1 V W hV hW η x T S B A hT hS hB hA
  let R (n : ℕ) := Icc (0 : ℝ) (n : ℝ) ×ˢ (univ : Set (ℝ × ℝ))
  have hR (n : ℕ) : MeasurableSet (R n) := measurableSet_Icc.prod MeasurableSet.univ
  have hmono : Monotone R := fun i j hij => Set.prod_mono (Icc_subset_Icc_right (by exact_mod_cast hij)) le_rfl
  have hM (n : ℕ) : AEMeasurable (fun w => ∫⁻ z in R n, g w z ∂(N.N w)) Q := by
    have he (w : Λ) : (N.N w).restrict (R n) = (poissonRandomMeasure K Z w).restrict (R n) := by
      rw [hN,Measure.restrict_restrict_of_subset]
      exact Set.prod_mono Icc_subset_Ici_self le_rfl
    simp_rw [show ∀ w, (∫⁻ z in R n, g w z ∂(N.N w)) = ∫⁻ z in R n, g w z ∂(poissonRandomMeasure K Z w) from fun w => by rw [he w]]
    exact (pointFamilyJointRestrictedIntegralMeasurableV1 K Z hd.measurable_count hd.measurable_point _ hg _ (hR n)).aemeasurable
  have hh := nonnegativeKernelHorizonExhaustionV1 Q N.N g (fun w => hg.comp measurable_prodMk_left) R hR hmono hM
  have hu : (⋃ n, R n) = Ici (0 : ℝ) ×ˢ (univ : Set (ℝ × ℝ)) := by
    ext z
    constructor
    · intro hz
      obtain ⟨n,hn⟩ := mem_iUnion.mp hz
      exact ⟨hn.1.1,hn.2⟩
    · intro hz
      obtain ⟨n,hn⟩ := exists_nat_ge z.1
      exact mem_iUnion.mpr ⟨n,⟨hz.1,hn⟩,hz.2⟩
  rw [hu] at hh
  rw [lintegral_map hHmeas (measurable_pi_iff.mpr (fun t => (hX t).prodMk (hY t)))]
  convert hh using 2
  apply lintegral_congr_ae
  filter_upwards [hL,hreg,hinj,hmark] with w hl hr hi hm
  rw [hH _ _ hr.1 hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2]
  rw [hN,Measure.restrict_restrict_of_subset le_rfl]
  have hwhole : (∫⁻ z in Ici (0 : ℝ) ×ˢ (univ : Set (ℝ × ℝ)), g w z ∂(poissonRandomMeasure K Z w)) =
      ∫⁻ z, g w z ∂(poissonRandomMeasure K Z w) := by
    rw [← lintegral_indicator (measurableSet_Ici.prod MeasurableSet.univ)]
    apply lintegral_congr
    intro z
    by_cases hz : z ∈ Ici (0 : ℝ) ×ˢ (univ : Set (ℝ × ℝ))
    · exact Set.indicator_of_mem hz _
    · rw [Set.indicator_of_notMem hz]
      have hn : ¬ 0 < z.1 := fun hp => hz ⟨hp.le,mem_univ _⟩
      simp [g,psi,hn]
  rw [hwhole,pointFamilyPairLIntegralV1 K Z w (g w) (hg.comp (measurable_prodMk_left (x := w)))]
  rw [← bivariateAtomCrossingReindexV1 (fun i : ℕ × ℕ => i.2 < K i.1 w)
    (fun i => (Z i.1 i.2 w).1) (fun i => (Z i.1 i.2 w).2) (fun t => X t w) (fun t => Y t w)
    hr.2.1 hi hm.1 hm.2 η x T S B A hBp]
  apply tsum_congr
  intro i
  by_cases hk : i.2 < K i.1 w
  · by_cases hs : 0 < (Z i.1 i.2 w).1
    · simp only [hk,if_true,g,psi,(hl _ (Real.toNNReal_pos.mpr hs)).1,(hl _ (Real.toNNReal_pos.mpr hs)).2]
    · simp [hk,g,psi,hs]
  · simp [hk]
