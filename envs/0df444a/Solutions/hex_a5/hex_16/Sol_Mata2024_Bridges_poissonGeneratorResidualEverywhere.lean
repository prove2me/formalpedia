-- Prove2me | solution 1 for Mata2024.Bridges.poissonGeneratorResidualEverywhere
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T19:16:50.181526+00:00
-- url     : https://prove2.me/submissions/3fbd6553-8dba-44b7-831a-51f7870d2334

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_58.hex_ce.Thm_Mata2024_Bridges_mataClineToNoba
import Theorems.hex_78.hex_4d.Thm_Mata2024_Bridges_generatorContinuityFromUnitMoment
import Theorems.hex_b1.hex_8a.Thm_Mata2024_Bridges_densityReplaceInteriorAndBoundary
import Theorems.hex_6e.hex_7b.Thm_Noba2021_Bridges_bvGeneratorUncompensated
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M)
    (b α r : ℝ) (hb : 0 < b) (f d e w : ℝ→ℝ) (L : ℝ≥0) (hL : LipschitzWith L f)
    (hBig : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | 1≤|z|} M.ν)
    (hm : Measurable d) (h₁ : Cline1 f d) (h₂ : ¬ BV M → Cline2 f d e)
    (hw : ContinuousOn w (Ioi 0)) (he : ∀ x>b,e x=0)
    (hAE : ∀ᵐ x ∂volume.restrict (Ioo (0:ℝ) b), generator M f d e x-α*f x+r*w x=0) :
    ∃ E : ℝ→ℝ, (¬ BV M → Cline2 f d E) ∧ (∀ x>b,E x=0) ∧
      ∀ x∈Ioc 0 b, generator M f d E x-α*f x+r*w x=0 := by
  let N : Noba2021.Model P F :=
    ⟨M.X,M.γ,M.σ2,M.ν,M.levy,M.adapted,M.triplet,M.natural,M.rightContinuous⟩
  let J (x : ℝ) := ∫ z,jumpIntegrand f d x z ∂M.ν
  let G (x : ℝ) := generator M f d e x-α*f x+r*w x
  obtain ⟨hn₁,hn₂⟩ := Mata2024.Bridges.mataClineToNoba f d e hm h₁
  have hn₂' : ¬ Noba2021.BV N → Noba2021.Cline2 f d e := fun hb => hn₂ (h₂ hb)
  have hc := Mata2024.Bridges.generatorContinuityFromUnitMoment P F N hM.1 f d e hn₁ hn₂'
  have liftAE (hG : ContinuousOn G (Ioi 0)) : ∀ x∈Ioc 0 b,G x=0 := by
    have H := Measure.eqOn_open_of_ae_eq hAE isOpen_Ioo
      (hG.mono Ioo_subset_Ioi_self) continuousOn_const
    have hS : closure (Ioo (0:ℝ) b) = Icc 0 b := closure_Ioo hb.ne
    intro x hx
    by_cases h : x<b
    · exact H ⟨hx.1,h⟩
    have hx' : x=b := le_antisymm hx.2 (not_lt.mp h)
    subst x
    have HT : ContinuousWithinAt G (Ioo 0 b) b := (hG b hb).mono Ioo_subset_Ioi_self
    have HZ : ContinuousWithinAt (fun _ : ℝ => (0:ℝ)) (Ioo 0 b) b := continuousWithinAt_const
    have hb' : (b:ℝ)∈closure (Ioo 0 b) := by rw [hS]; exact ⟨hb.le,le_rfl⟩
    haveI : (𝓝[Ioo (0:ℝ) b] b).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hb'
    have hFilter : G =ᶠ[𝓝[Ioo (0:ℝ) b] b] (fun _ => 0) := (eventually_mem_nhdsWithin).mono H
    exact tendsto_nhds_unique HT (HZ.congr' hFilter.symm)
  by_cases hBV : BV M
  · have hJ : ContinuousOn (fun x => ∫ z, f (x+z)-f x ∂M.ν) (Ioi 0) := hc.1 hBV
    have H (x : ℝ) : G x = adjustedDrift M*d x+(∫ z, f (x+z)-f x ∂M.ν)-α*f x+r*w x := by
      have hh := Noba2021.Bridges.bvGeneratorUncompensated N hBV hBig f L hL d e x
      change generator M f d e x=adjustedDrift M*d x+_ at hh
      unfold G
      rw [hh]
    have hG : ContinuousOn G (Ioi 0) := by
      rw [show G = _ from funext H]
      exact (((h₁.2.1.const_mul _).add hJ).sub (h₁.1.continuousOn.const_mul α)).add (hw.const_mul r)
    exact ⟨e,h₂,he,liftAE hG⟩
  have hJ : ContinuousOn J (Ioi 0) := hc.2 hBV
  by_cases hσ : M.σ2=0
  · have hG : ContinuousOn G (Ioi 0) := by
      have H := (((h₁.2.1.const_mul M.γ).add hJ).sub
        (h₁.1.continuousOn.const_mul α)).add (hw.const_mul r)
      change ContinuousOn (fun x => M.γ*d x+J x-α*f x+r*w x) (Ioi 0) at H
      simpa only [G,generator,hσ,NNReal.coe_zero,zero_div,zero_mul,add_zero,J] using H
    exact ⟨e,h₂,he,liftAE hG⟩
  · let γ := (M.σ2:ℝ)/2
    have hγ : γ ≠ 0 := (by positivity : 0<γ).ne'
    let c (x : ℝ) := (α*f x-r*w x-M.γ*d x-J x)/γ
    have hc' : ContinuousOn c (Ioi 0) :=
      ((((h₁.1.continuousOn.const_mul α).sub (hw.const_mul r)).sub
        (h₁.2.1.const_mul M.γ)).sub hJ).div_const γ
    have heq : c =ᵐ[volume.restrict (Ioo (0:ℝ) b)] e := by
      filter_upwards [hAE] with x hx
      unfold c
      apply (div_eq_iff hγ).mpr
      change M.γ*d x+γ*e x+J x-α*f x+r*w x=0 at hx
      linarith
    have H := h₂ hBV
    obtain ⟨E,hE,hEC,hEi,hEe⟩ :=
      Mata2024.Bridges.densityReplaceInteriorAndBoundary d e c b hb H.2.2.2.1 H.2.2.2.2 hc' heq he
    refine ⟨E,fun _ => ⟨h₁,H.2.1,H.2.2.1,hE,hEC⟩,hEe,?_⟩
    intro x hx
    change M.γ*d x+γ*E x+J x-α*f x+r*w x=0
    rw [hEi x hx]
    unfold c
    field_simp [hγ] <;> ring
