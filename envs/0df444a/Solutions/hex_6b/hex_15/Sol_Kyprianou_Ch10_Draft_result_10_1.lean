-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.result_10_1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T02:17:22.509171+00:00
-- url     : https://prove2.me/submissions/9ad606d4-f049-4358-8c1a-cd5da4f34375

import Definitions.hex_30.hex_bb.Def_Kyprianou_Ch10_Core04
import Theorems.hex_d1.hex_28.Thm_Kyprianou_Ch10_Grey_actual_branching_laplace_cumulant
import Theorems.hex_7e.hex_9b.Thm_Kyprianou_Ch10_Grey_branching_cumulant_start
import Theorems.hex_35.hex_d9.Thm_Kyprianou_Ch10_Grey_branching_cumulant_composition
import Theorems.hex_1e.hex_8b.Thm_Kyprianou_Ch10_Grey_branching_cumulant_parameter_continuity
import Theorems.hex_d2.hex_d9.Thm_Kyprianou_Ch10_Grey_positive_semigroup_time_continuity
import Theorems.hex_bd.hex_e8.Thm_Kyprianou_Ch10_Grey_actual_cumulant_positive_finite_mass_all_times
import Theorems.hex_c3.hex_ca.Thm_Kyprianou_Ch10_Grey_actual_cumulant_positive_spatial_derivative_bound
import Theorems.hex_0f.hex_16.Thm_Kyprianou_Ch10_Grey_actual_cumulant_initial_generator
import Theorems.hex_16.hex_50.Thm_Kyprianou_Ch10_Grey_actual_branching_generator_compact_representation
import Theorems.hex_ba.hex_77.Thm_Kyprianou_Ch10_Grey_branching_triplet_from_compensated_compact_representation
import Theorems.hex_26.hex_18.Thm_Kyprianou_Ch10_Grey_branching_psi_continuous_convex
import Theorems.hex_dd.hex_3f.Thm_Kyprianou_Ch10_Grey_zero_parameter_time_evolution_from_continuous_generator
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory Set Filter
open Kyprianou.Ch10 Kyprianou.Ch10.Grey
open scoped NNReal ENNReal Topology
set_option autoImplicit false


private theorem chapter_ten_branching_mechanism_reviewed
    {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω) :
    theorem10_1_source_type Y := by
  intro hB hM hC
  let u := fun t q : Time => Real.toNNReal (-Real.log (laplace Y 1 t q).toReal)
  have hu : HasCumulant Y u := actual_branching_laplace_cumulant Y hB hM hC
  have hs := branching_cumulant_start Y hC u hu
  have hS (s t q : Time) : u (s+t) q = u s (u t q) :=
    branching_cumulant_composition Y hB hM u hu s t q
  have hSpace (t : Time) := branching_cumulant_parameter_continuity Y u hu t
  have hTime (q : Time) (hq : 0 < q) :
      Continuous (fun t : ℝ => (u t.toNNReal q : ℝ)) :=
    NNReal.continuous_coe.comp ((positive_semigroup_time_continuity
      u hs.1 hS (fun t => (hSpace t).2) (fun t q _ => (hSpace t).1.continuousAt)
      hs.2 q hq).comp continuous_real_toNNReal)
  have hMass := actual_cumulant_positive_finite_mass_all_times Y u hu hS hs.1 hs.2
  have hStrict (t : Time) : StrictMono (u t) := by
    have H := strictMonoOn_of_deriv_pos (convex_Ici (0:ℝ))
      (f := fun q : ℝ => (u t q.toNNReal : ℝ))
      (NNReal.continuous_coe.comp ((hSpace t).1.comp continuous_real_toNNReal)).continuousOn
      (fun q hq => by
        rw [interior_Ici] at hq
        obtain ⟨d,hd,hDer,_⟩ := actual_cumulant_positive_spatial_derivative_bound Y u hu t q hq (hMass t)
        rwa [hDer.deriv])
    intro a b hab
    have h := H (show (a:ℝ) ∈ Ici 0 from a.coe_nonneg)
      (show (b:ℝ) ∈ Ici 0 from b.coe_nonneg) (show (a:ℝ)<b from NNReal.coe_lt_coe.mpr hab)
    simp only [Real.toNNReal_coe] at h
    exact_mod_cast h
  obtain ⟨G,hG0,hGc,hInit,hODE⟩ := actual_cumulant_initial_generator Y u hu hMass
    hTime (fun t => (hSpace t).1) hStrict hS hs.1
  let ψ := fun x => -G x
  have hψ : ContinuousWithinAt ψ (Ioi 0) 0 := hGc.neg
  have hD (q : Time) : HasDerivWithinAt (fun h : ℝ => (u h.toNNReal q : ℝ))
      (-ψ q) (Ici 0) 0 := by
    simpa only [Real.toNNReal_coe, ψ, neg_neg] using hInit (q:ℝ) q.coe_nonneg
  obtain ⟨M,hInf,hRep⟩ := actual_branching_generator_compact_representation Y u hu ψ hs.1 hD hψ
  obtain ⟨T,hT⟩ := branching_triplet_from_compensated_compact_representation (M : Measure Mass)
    hInf (fun q => ψ q) (neg_nonpos.mpr hG0) hRep
  let F : ℝ → ℝ := fun z => -Mechanism.psi T z.toNNReal
  have hF : Continuous F :=
    ((Kyprianou.Ch10.Grey.branching_psi_continuous_convex T).2.1.comp continuous_real_toNNReal).neg
  have hf (z : ℝ) (hz : 0 ≤ z) : F z = G z := by
    change -Mechanism.psi T z.toNNReal = _
    rw [hT]
    simp only [ψ, Real.coe_toNNReal _ hz, neg_neg]
  let U := fun t q : ℝ => (u t.toNNReal q.toNNReal : ℝ)
  have hU0 : U 0 0 = 0 := by simp [U,hs.1]
  have hO (q : ℝ) (hq : 0 < q) (t : ℝ) (ht : 0 ≤ t) :
      HasDerivWithinAt (fun s => U s q) (F (U t q)) (Ici 0) t := by
    rw [hf _ (u _ _).coe_nonneg]
    exact hODE q hq t ht
  have hO0 : HasDerivWithinAt (fun t => U t 0) (F (U 0 0)) (Ici 0) 0 := by
    rw [hU0, hf 0 le_rfl]
    exact hInit 0 le_rfl
  have hZ t ht := zero_parameter_time_evolution_from_continuous_generator U F hF
    (fun s => (NNReal.continuous_coe.comp ((hSpace s.toNNReal).1.comp continuous_real_toNNReal)).continuousWithinAt)
    (fun s _ _ _ _ _ h => NNReal.coe_le_coe.mpr
      ((hStrict s.toNNReal).monotone (Real.toNNReal_mono h)))
    (fun s _ q _ => (u _ _).coe_nonneg)
    (fun q hq => hTime q.toNNReal (Real.toNNReal_pos.mpr hq)) hO0 hO t ht
  refine ⟨(fun t q => (u t.toNNReal q : ℝ)), T, ⟨?_,?_⟩, ?_⟩
  · intro q
    simp [hs.1]
  · intro t ht q
    refine ⟨(u _ _).coe_nonneg, ?_⟩
    by_cases hq : q = 0
    · subst q
      simpa only [U,F,Real.toNNReal_zero,Real.toNNReal_coe] using hZ t ht
    · have hq' : 0 < (q:ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hq)
      simpa only [U,F,Real.toNNReal_coe] using hO q hq' t ht
  · intro x t q
    simpa only [Real.toNNReal_coe] using hu x t q

theorem solution : Kyprianou.Ch10.StageD1Certificates.certTheorem10_1 := by
  intro Ω m
  letI : MeasurableSpace Ω := m
  intro Y
  exact chapter_ten_branching_mechanism_reviewed Y
