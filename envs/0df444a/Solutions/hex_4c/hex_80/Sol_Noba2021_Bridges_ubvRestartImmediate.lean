-- Prove2me | solution 1 for Noba2021.Bridges.ubvRestartImmediate
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T15:22:28.227385+00:00
-- url     : https://prove2.me/submissions/3a1a5f0f-2c66-45a6-9531-327f9e6df90d

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_26.hex_23.Thm_Kyprianou_Ch03_strongMarkovAtExtendedStoppingTime
import Theorems.hex_a5.hex_1b.Thm_Noba2021_Bridges_ubvStrictPassageZero
import Theorems.hex_2b.hex_82.Thm_Noba2021_Bridges_immediateSignedPathEvent
import Theorems.hex_1e.hex_17.Thm_Noba2021_Bridges_finiteStoppingEventMeasurable
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hB : ¬ BV M) (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime F τ)
    (s : Ω → ℝ≥0) (hs : ∀ ω, τ ω ≠ ⊤ → τ ω = (s ω:WithTop ℝ≥0)) :
    ∀ᵐ ω ∂P, τ ω ≠ ⊤ →
      let Y (u : ℝ≥0) (_ : Unit) := M.X (s ω+u) ω-M.X (s ω) ω
      firstAbove Y 0 () = 0 ∧ firstBelow Y 0 () = 0 := by
  obtain ⟨E,hEm,hE⟩ := Noba2021.Bridges.immediateSignedPathEvent
  let G (ω : Ω) (u : ℝ≥0) := M.X (s ω+u) ω-M.X (s ω) ω
  let X (ω : Ω) (u : ℝ≥0) := M.X u ω
  let S := {ω | τ ω ≠ ⊤}
  let μ := P.restrict S
  let I (_ : Ω) : ℝ := 0
  let J (ω : Ω) := (I ω,G ω)
  have hSm := Noba2021.Bridges.finiteStoppingEventMeasurable F τ hτ
  have hmX : Measurable X := measurable_pi_lambda _ (fun t => (M.adapted t).mono (F.le t) le_rfl)
  have hX : ∀ᵐ ω ∂P, X ω ∈ E := by
    filter_upwards [M.levy.cadlag_ae,Noba2021.Bridges.ubvStrictPassageZero M hB] with ω hω hEω
    exact (hE (X ω) (fun u => (hω u).1)).mpr hEω
  have hEzero : (P.map X) Eᶜ = 0 := by
    rw [Measure.map_apply hmX hEm.compl]
    apply measure_eq_zero_iff_ae_notMem.mpr
    exact hX.mono (fun _ hw hw' => hw' hw)
  have hLaw := Kyprianou.Ch03.strongMarkovAtExtendedStoppingTime P F M.X M.levy M.natural
    τ hτ s (fun ω hw => hs ω (bne_iff_ne.mp hw)) ∅ (fun t =>
      (@MeasurableSet.empty Ω (F t)).inter (hτ t))
  have hS : {ω | (τ ω != ⊤) = true} = S := by
    ext ω
    exact bne_iff_ne
  rw [hS] at hLaw
  simp only [Set.indicator_empty] at hLaw
  change μ.map J = (μ.map I).prod (P.map X) at hLaw
  have hG : ∀ᵐ ω ∂μ, G ω ∈ E := by
    by_cases hJ : AEMeasurable J μ
    · have hmeasure := congrArg (fun m : Measure (ℝ × (ℝ≥0 → ℝ)) => m (univ ×ˢ Eᶜ)) hLaw
      rw [Measure.map_apply_of_aemeasurable hJ (MeasurableSet.univ.prod hEm.compl),
        Measure.prod_prod,hEzero,mul_zero] at hmeasure
      exact (measure_eq_zero_iff_ae_notMem.mp hmeasure).mono (fun ω hw => by
        by_contra hn
        exact hw ⟨mem_univ _,hn⟩)
    · rw [Measure.map_of_not_aemeasurable hJ] at hLaw
      have hh := congrArg (fun m : Measure (ℝ × (ℝ≥0 → ℝ)) => m (univ ×ˢ univ)) hLaw
      have hI : μ.map I univ = μ univ := Measure.map_apply measurable_const MeasurableSet.univ
      have hXall : P.map X univ = 1 := by rw [Measure.map_apply hmX MeasurableSet.univ,preimage_univ,measure_univ]
      rw [Measure.coe_zero,Pi.zero_apply,Measure.prod_prod,hI,hXall,mul_one] at hh
      have hμ : μ = 0 := Measure.measure_univ_eq_zero.mp hh.symm
      simp [hμ]
  have hG' := (ae_restrict_iff' hSm).mp hG
  filter_upwards [hG',M.levy.cadlag_ae] with ω ho hω hf
  have hr (t : ℝ≥0) : ContinuousWithinAt (G ω) (Ici t) t := by
    have hc : ContinuousWithinAt (fun u : ℝ≥0 => s ω+u) (Ici t) t :=
      continuousWithinAt_const.add continuousWithinAt_id
    have hmap : MapsTo (fun u : ℝ≥0 => s ω+u) (Ici t) (Ici (s ω+t)) :=
      fun u hu => show s ω+t ≤ s ω+u from add_le_add le_rfl hu
    exact (((hω (s ω+t)).1).comp hc hmap).sub continuousWithinAt_const
  exact (hE (G ω) hr).mp (ho hf)
