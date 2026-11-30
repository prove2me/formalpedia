-- Prove2me | solution 1 for LeblSCV.Bergman.bergmanKernel_holomorphic_conj_symm
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T09:32:40.924213+00:00
-- url     : https://prove2.me/submissions/eaf1a525-105d-41f8-be8b-52e725c09616

import Mathlib
import Definitions.hex_8a.hex_7d.Def_LeblSCV_Bergman_bergmanKernel
import Theorems.hex_31.hex_d5.Thm_LeblSCV_Bergman_reproducing_property

open MeasureTheory Metric Set Filter Topology
open scoped InnerProductSpace

namespace LeblSCV.Bergman.KernelSymm

open LeblSCV.Bergman

variable {n : ℕ} {U : Set (Fin n → ℂ)}

lemma holoRep_spec (F : bergmanSpace U) :
    DifferentiableOn ℂ (holoRep U F) U ∧
      ((F : Lp ℂ 2 (volume.restrict U)) : (Fin n → ℂ) → ℂ) =ᵐ[volume.restrict U] holoRep U F := by
  have h : ∃ g : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ g U ∧
      ((F : Lp ℂ 2 (volume.restrict U)) : (Fin n → ℂ) → ℂ) =ᵐ[volume.restrict U] g := F.2
  unfold holoRep
  rw [dif_pos h]
  exact h.choose_spec

lemma inner_eq_integral (F G : bergmanSpace U) :
    ⟪F, G⟫_ℂ = ∫ ζ in U, holoRep U G ζ * (starRingEnd ℂ) (holoRep U F ζ) := by
  rw [Submodule.coe_inner, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(holoRep_spec F).2, (holoRep_spec G).2] with ζ h1 h2
  rw [h1, h2, RCLike.inner_apply, mul_comm]

/-- The reproducing property (5.1) in inner-product form: `⟪k_z, f⟫ = f(z)`. -/
lemma inner_bergmanRepresenter (hU : IsOpen U) (hc : IsConnected U) {z : Fin n → ℂ}
    (hz : z ∈ U) (f : bergmanSpace U) : ⟪bergmanRepresenter U z, f⟫_ℂ = holoRep U f z := by
  rw [inner_eq_integral, (reproducing_property hU hc f hz).2]
  rfl

theorem bergmanKernel_conj_symm (hU : IsOpen U) (hc : IsConnected U) {z ζ : Fin n → ℂ}
    (hz : z ∈ U) (hζ : ζ ∈ U) :
    (starRingEnd ℂ) (bergmanKernel U z ζ) = bergmanKernel U ζ z := by
  unfold bergmanKernel
  rw [RCLike.conj_conj, ← inner_bergmanRepresenter hU hc hζ, ← inner_bergmanRepresenter hU hc hz]
  exact (inner_conj_symm (𝕜 := ℂ) (bergmanRepresenter U ζ) (bergmanRepresenter U z)).symm

theorem bergmanKernel_holomorphic_conj_symm' (hU_open : IsOpen U) (hc : IsConnected U) :
    (∀ ζ ∈ U, DifferentiableOn ℂ (fun z => bergmanKernel U z ζ) U) ∧
      (∀ z ∈ U, DifferentiableOn ℂ (fun ζ => (starRingEnd ℂ) (bergmanKernel U z ζ)) U) ∧
      (∀ z ∈ U, ∀ ζ ∈ U, (starRingEnd ℂ) (bergmanKernel U z ζ) = bergmanKernel U ζ z) := by
  refine ⟨fun ζ hζ => ?_, fun z hz => ?_,
    fun z hz ζ hζ => bergmanKernel_conj_symm hU_open hc hz hζ⟩
  · refine (holoRep_spec (bergmanRepresenter U ζ)).1.congr fun z hz => ?_
    rw [← bergmanKernel_conj_symm hU_open hc hζ hz]
    unfold bergmanKernel
    rw [RCLike.conj_conj]
  · refine (holoRep_spec (bergmanRepresenter U z)).1.congr fun ζ hζ => ?_
    unfold bergmanKernel
    rw [RCLike.conj_conj]

end LeblSCV.Bergman.KernelSymm

open MeasureTheory LeblSCV.Bergman

theorem solution {n : ℕ} {U : Set (Fin n → ℂ)} (hU_open : IsOpen U)
    (hU_conn : IsConnected U) :
    (∀ ζ ∈ U, DifferentiableOn ℂ (fun z => bergmanKernel U z ζ) U) ∧
      (∀ z ∈ U, DifferentiableOn ℂ (fun ζ => (starRingEnd ℂ) (bergmanKernel U z ζ)) U) ∧
      (∀ z ∈ U, ∀ ζ ∈ U, (starRingEnd ℂ) (bergmanKernel U z ζ) = bergmanKernel U ζ z) :=
  LeblSCV.Bergman.KernelSymm.bergmanKernel_holomorphic_conj_symm' hU_open hU_conn
