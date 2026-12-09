-- Prove2me | solution 1 for Noba2021.Bridges.negativeReservePolicyShift
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T14:52:07.735427+00:00
-- url     : https://prove2.me/submissions/006bc154-132f-4df3-ac20-41b192831183

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_4d.hex_2c.Thm_Noba2021_Bridges_initialAtomDiscountShift
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (q x : ℝ) (hx : x ≤ 0) (π : Policy Ω) (hπ : Admissible M q x π) :
    ∃ ρ : Policy Ω, Admissible M q 0 ρ ∧ dividendNPV P q π = dividendNPV P q ρ ∧
      injectionNPV P q π = injectionNPV P q ρ + ENNReal.ofReal (-x) := by
  let ρ : Policy Ω := ⟨π.L, fun t ω => π.R t ω+x⟩
  have hR : ∀ᵐ ω ∂P, 0 ≤ ρ.R 0 ω := by
    filter_upwards [hπ.1.2.2,hπ.2.1] with ω ho hres
    have hh := hres 0
    simp only [reserve,M.levy.start_zero,add_zero] at hh
    change 0 ≤ π.R 0 ω+x
    linarith [ho.2.2.1]
  have hρ : IsPolicy (P:=P) (F:=F) ρ := by
    refine ⟨hπ.1.1,fun t => (hπ.1.2.1 t).add measurable_const,?_⟩
    filter_upwards [hπ.1.2.2,hR] with ω ho hh
    exact ⟨ho.1,fun _ _ h => add_le_add (ho.2.1 h) le_rfl,ho.2.2.1,hh,
      ho.2.2.2.2.1,fun t => (ho.2.2.2.2.2 t).add continuousWithinAt_const⟩
  have he : injectionNPV P q π = injectionNPV P q ρ + ENNReal.ofReal (-x) := by
    unfold injectionNPV
    calc
      _ = ∫⁻ ω, discountedIntegral q (fun t => ρ.R t ω)+ENNReal.ofReal (-x) ∂P := by
        apply lintegral_congr_ae
        filter_upwards [hρ.2.2] with ω ho
        have h := Noba2021.Bridges.initialAtomDiscountShift (fun t => ρ.R t ω)
          ho.2.1 ho.2.2.2.1 ho.2.2.2.2.2 q (-x) (neg_nonneg.mpr hx)
        have h' : (fun t => ρ.R t ω + -x) = fun t => π.R t ω := by
          funext t
          change π.R t ω+x+-x = π.R t ω
          ring
        rwa [h'] at h
      _ = _ := by rw [lintegral_add_right _ measurable_const,lintegral_const,measure_univ,mul_one]
  refine ⟨ρ,⟨hρ,?_,?_⟩,rfl,he⟩
  · filter_upwards [hπ.2.1] with ω ho
    intro t
    have H : reserve M 0 ρ t ω = reserve M x π t ω := by
      unfold reserve
      change 0+M.X t ω-π.L t ω+(π.R t ω+x) = x+M.X t ω-π.L t ω+π.R t ω
      ring
    rw [H]
    exact ho t
  · exact (le_self_add.trans_eq he.symm).trans_lt hπ.2.2
