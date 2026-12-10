-- Prove2me | solution 1 for Mata2024.Bridges.generatorPointPatch
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T19:12:20.292066+00:00
-- url     : https://prove2.me/submissions/4e0455f7-e488-4839-bb56-5cadff9ba12a

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution (f d e : ℝ→ℝ) (a : ℝ) (ha : 0≤a) (h₁ : Cline1 f d)
    (hTop : ∀ x>0,a≤x → d x=1) (hE : ∀ x>a,e x=0) :
    ∃ D E : ℝ→ℝ, Measurable D ∧ Cline1 f D ∧ (Cline2 f d e → Cline2 f D E) ∧
      (∀ x>0,D x=d x) ∧ (∀ x≠a,E x=e x) ∧ (∀ x≥a,D x=1 ∧ E x=0) := by
  let D (x : ℝ) := if 0<x then deriv f x else 1
  let E (x : ℝ) := if x=a then 0 else e x
  have hD (x : ℝ) (hx : 0<x) : D x=d x := (if_pos hx).trans (h₁.2.2.1 x hx).deriv
  have hDc : ContinuousOn D (Ioi 0) := h₁.2.1.congr (fun x hx => hD x hx)
  have hD' (x : ℝ) (hx : 0<x) : HasDerivAt f (D x) x := by rw [hD x hx]; exact h₁.2.2.1 x hx
  have hD1 : Cline1 f D := ⟨h₁.1,hDc,hD',h₁.2.2.2⟩
  have hNe (x : ℝ) (hx : x≠a) : E x=e x := if_neg hx
  have hAE : e =ᵐ[volume] E := by
    have H : ∀ᵐ x ∂(volume : Measure ℝ), x≠a := measure_eq_zero_iff_ae_notMem.mp (measure_singleton a)
    exact H.mono (fun x hx => (hNe x hx).symm)
  refine ⟨D,E,Measurable.ite (measurableSet_lt measurable_const measurable_id) (measurable_deriv f) measurable_const,
    hD1,?_,hD,hNe,?_⟩
  · intro h₂
    have hDen := h₂.2.2.2.1
    have hDen' : DensityOn D E (Ioi 0) := by
      refine ⟨Measurable.ite (measurableSet_singleton a) measurable_const hDen.1,?_,?_⟩
      · intro x hx
        obtain ⟨ε,C,hε,hB⟩ := hDen.2.1 x hx
        refine ⟨ε,max 0 C,hε,fun y hy => ?_⟩
        unfold E
        split_ifs
        · simpa only [abs_zero] using le_max_left (0:ℝ) C
        · exact (hB y hy).trans (le_max_right ..)
      · intro x hx y hy hxy
        have hI := hDen.2.2 x hx y hy hxy
        have ha' : e =ᵐ[volume.restrict (uIoc x y)] E := ae_restrict_le hAE
        refine ⟨hI.1.congr_ae ha',?_⟩
        rw [hD x hx,hD y hy,hI.2,intervalIntegral.integral_congr_ae_restrict ha']
    refine ⟨hD1,hDc,hD',hDen',?_⟩
    filter_upwards [h₂.2.2.2.2,(ae_restrict_le (measure_eq_zero_iff_ae_notMem.mp
      (measure_singleton a)) : ∀ᵐ x ∂volume.restrict (Ioi (0:ℝ)), x≠a),
      ae_restrict_mem measurableSet_Ioi] with x hx hne hPos
    refine hx.congr_of_eventuallyEq_of_mem ?_ hPos
    filter_upwards [nhdsWithin_le_nhds (isClosed_singleton.isOpen_compl.mem_nhds hne)] with y hy
    exact hNe y hy
  · intro x hx
    refine ⟨?_,?_⟩
    · by_cases hp : 0<x
      · exact (hD x hp).trans (hTop x hp hx)
      · exact if_neg hp
    · rcases hx.eq_or_lt with he|hl
      · subst x; exact if_pos rfl
      · exact (hNe x hl.ne').trans (hE x hl)
