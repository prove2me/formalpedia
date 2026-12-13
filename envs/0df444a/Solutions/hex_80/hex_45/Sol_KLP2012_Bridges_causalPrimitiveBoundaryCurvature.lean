-- Prove2me | solution 1 for KLP2012.Bridges.causalPrimitiveBoundaryCurvature
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T17:13:58.344071+00:00
-- url     : https://prove2.me/submissions/423da385-a76a-4612-b579-0191ca67135b

import Mathlib
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_9b.hex_d9.Thm_Noba2018_Periodic_Bridges_causalScaleConvolutionPositiveGenerator
import Theorems.hex_d7.hex_b2.Thm_Noba2018_Periodic_Bridges_causalConvolutionFirstDerivative
import Theorems.hex_eb.hex_0a.Thm_Noba2018_Periodic_Bridges_causalConvolutionSecondDerivative
import Theorems.hex_36.hex_73.Thm_Noba2018_Periodic_Bridges_scalePrimitiveCausal
import Theorems.hex_49.hex_d9.Thm_Noba2018_Periodic_Bridges_scalePrimitiveDerivatives
import Theorems.hex_ae.hex_18.Thm_Noba2018_Periodic_Bridges_scalePrimitiveLipschitzOnIic
import Theorems.hex_16.hex_5e.Thm_Noba2018_Periodic_Bridges_discountedGeneratorLinearCombinationLocalJets
open MeasureTheory Set Filter AvramDividend.Classical Noba2018.Periodic
open scoped NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution (V : ℝ → ℝ)
    (hV0 : ∀ t<0,V t=0) (hVp : ∀ t≥0,0≤V t)
    (hVcont : ContinuousOn V (Ici 0)) (hVmon : MonotoneOn V (Ici 0))
    (hVm : Measurable V)
    (ρ ρ' : ℝ → ℝ) (hρ : ∀ t≥0,HasDerivAt ρ (ρ' t) t)
    (hρ' : ContinuousOn ρ' (Ici 0)) :
    let C (x : ℝ) := ∫ u in Ioo (0:ℝ) x,ρ u*Wbar V (x-u)
    Tendsto (deriv (deriv C)) (𝓝[>] (0:ℝ)) (𝓝 (V 0*ρ 0)) := by
  dsimp only
  let C (a : ℝ → ℝ) (x : ℝ) := ∫ u in Ioo (0:ℝ) x,a u*Wbar V (x-u)
  obtain ⟨hMono,hVpos,hPrim,_⟩ := Bridges.scalePrimitiveCausal V hV0 hVp hVmon
  obtain ⟨hPC,hPD,_⟩ := Bridges.scalePrimitiveDerivatives V hV0 hVp hVcont hVmon
  have hP0 (t : ℝ) (ht : t≤0) : Wbar V t=0 := by
    rcases lt_or_eq_of_le ht with h|h
    · exact hPrim t h
    · subst t; simp [Wbar]
  have locInt (w w' : ℝ → ℝ) (hh : ∀ t ≥ 0,HasDerivAt w (w' t) t) (x : ℝ) :
      IntegrableOn w (Ioo (0:ℝ) x) := by
    have hh' : ContinuousOn w (Icc (0:ℝ) x) := fun t ht => (hh t ht.1).continuousAt.continuousWithinAt
    exact (hh'.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hD (w w' : ℝ → ℝ) (hh : ∀ t≥0, HasDerivAt w (w' t) t)
      (x : ℝ) (hx : 0<x) :
      HasDerivAt (C w) (∫ u in Ioo (0:ℝ) x,w u*V (x-u)) x :=
    Bridges.causalConvolutionFirstDerivative (Wbar V) V w hPC hVm hP0 hV0 hPD
      (x+1) x hx (by linarith) _ (Bridges.scalePrimitiveLipschitzOnIic V hMono hVpos (x+1))
      (locInt w w' hh (x+1))
  have hD2 (s : ℝ) (hs : 0<s) :
      HasDerivAt (deriv (C ρ)) (V s*ρ 0+(∫ z in (0:ℝ)..s,V z*ρ' (s-z))) s :=
    Bridges.causalConvolutionSecondDerivative (C ρ) V ρ ρ' hVcont hρ hρ' (hD ρ ρ' hρ) s hs
  have hC0 : Tendsto V (𝓝[>] (0:ℝ)) (𝓝 (V 0)) :=
    (hVcont 0 (mem_Ici.mpr le_rfl)).mono Ioi_subset_Ici_self
  have hJ : Tendsto (fun s=>∫ z in (0:ℝ)..s,V z*ρ' (s-z)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hVcont.mono (show Icc (0:ℝ) 1 ⊆ Ici 0 from fun _ h=>h.1))
    obtain ⟨N,hN⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hρ'.mono (show Icc (0:ℝ) 1 ⊆ Ici 0 from fun _ h=>h.1))
    let K : ℝ := max 0 M * max 0 N
    have hKb : Tendsto (fun s : ℝ=>K*s) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa only [id_eq,mul_zero] using (((continuous_id.tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))).const_mul K)
    apply squeeze_zero_norm' ?_ hKb
    · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)] with s hs hs1
      have hs0 : (0:ℝ) ≤ s := (mem_Ioi.mp hs).le
      have he := intervalIntegral.norm_integral_le_of_norm_le_const
        (a:=0) (b:=s) (C:=max 0 M * max 0 N) (f:=fun z=>V z*ρ' (s-z)) (by
          intro z hz
          rw [uIoc_of_le hs0] at hz
          have hzI : z∈Icc (0:ℝ) 1 := ⟨hz.1.le,hz.2.trans (mem_Iio.mp hs1).le⟩
          have hzI' : s-z∈Icc (0:ℝ) 1 := ⟨by linarith [hz.2],by linarith [hz.1,mem_Iio.mp hs1]⟩
          rw [norm_mul]
          exact mul_le_mul ((hM z hzI).trans (le_max_right _ _))
            ((hN (s-z) hzI').trans (le_max_right _ _)) (norm_nonneg _) (le_max_left _ _))
      simpa only [K,sub_zero,abs_of_nonneg hs0,mul_comm] using he
  have lim := (hC0.mul_const (ρ 0)).add hJ
  rw [add_zero] at lim
  refine lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (hD2 s hs).deriv.symm
