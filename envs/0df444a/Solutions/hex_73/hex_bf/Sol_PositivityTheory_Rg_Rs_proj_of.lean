-- Prove2me | solution 1 for PositivityTheory.Rg.Rs.proj_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:48:26.410671+00:00
-- url     : https://prove2.me/submissions/de935084-ce70-45ee-98f6-638748dd92b0

import Definitions.hex_71.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PProjA
import Definitions.hex_00.hex_e0.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_ProjOf
import Theorems.hex_e9.hex_ff.Thm_Formalism_FrobeniusOrbits_Cond_aut
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_6d.hex_00.Thm_PositivityTheory_Rg_Rs_ParabolicProjection_exists_slice_ne
import Theorems.hex_2b.hex_a5.Thm_PositivityTheory_Rg_Rs_ParabolicProjection_inj_of_irred
import Theorems.hex_5b.hex_b9.Thm_PositivityTheory_Rg_Rs_ParabolicProjection_isStable_tw
import Theorems.hex_c6.hex_14.Thm_PositivityTheory_Rg_Rs_ParabolicProjection_mulChi_absC_neg
import Theorems.hex_ae.hex_86.Thm_PositivityTheory_Rg_Rs_ParabolicProjection_step_left
import Theorems.hex_59.hex_f0.Thm_PositivityTheory_Rg_Rs_ParabolicProjection_step_right
import Theorems.hex_9a.hex_d6.Thm_PositivityTheory_Rg_Rs_ParabolicProjection_sum_left_ne
import Theorems.hex_af.hex_4c.Thm_PositivityTheory_Rg_Rs_ParabolicProjection_sum_mem_tens2
import Theorems.hex_7d.hex_91.Thm_PositivityTheory_Rg_Rs_ParabolicProjection_sum_right_ne
import Theorems.hex_31.hex_44.Thm_PositivityTheory_Rg_Rs_ParabolicProjection_tensor_pair_finite_sum
import Theorems.hex_8f.hex_db.Thm_PositivityTheory_Rg_Rs_ParabolicProjection_twMap_apply
import Theorems.hex_dc.hex_d6.Thm_PositivityTheory_Rg_Rs_ParabolicProjection_twMap_equiv
import Theorems.hex_62.hex_49.Thm_PositivityTheory_Rg_Rs_ParabolicProjection_twMap_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs
open ParabolicProjection
namespace PositivityTheory.Rg.Rs
theorem _root_.solution (hP : Pr) (hT : SliceTens) (hI : IndMap) : Proj := by
  intro E _ _ _ r s _ _ V hV c z₁ z₂ T hTs hL2
  have hmem := hT E r s V hV c z₁ z₂ T hTs hL2
  obtain ⟨φ₀, hφ₀V, hφ₀⟩ := hTs.ne
  obtain ⟨k₀, g₀, m₀, hm₀⟩ := exists_slice_ne hφ₀ (hTs.unipInv φ₀ hφ₀V)
  obtain ⟨n, ψ₁, ψ₂, h₁, h₂, hsum⟩ := tensor_pair_finite_sum ((hmem φ₀ hφ₀V).2 k₀ g₀)
  have hne : ∑ i, (ψ₁ i).1 m₀.1 * (ψ₂ i).1 m₀.2 ≠ 0 := (hsum m₀) ▸ hm₀
  obtain ⟨hst₁, hsep₁⟩ := hP E r
  obtain ⟨hst₂, hsep₂⟩ := hP E s

  obtain ⟨χ₁, hχ₁, hχ₁e⟩ : ∑ i, (ψ₂ i).1 m₀.2 • ψ₁ i ∈ tw (A2 E r) z₁ :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (h₁ i)
  have hχ₁0 : χ₁ ≠ 0 := fun h => sum_left_ne hne (by rw [← hχ₁e, h, map_zero])
  obtain ⟨V₁, p₁, hV₁, hp₁V, hp₁e, hp₁0⟩ := hsep₁ χ₁ hχ₁ hχ₁0
  have hf₁ : twMap r z₁ p₁ (∑ i, (ψ₂ i).1 m₀.2 • ψ₁ i) ≠ 0 := by
    rw [← hχ₁e]
    change twMap r z₁ p₁ (mulChi r (Model.absC E z₁) χ₁) ≠ 0
    rw [twMap_apply, mulChi_absC_neg, Ne, LinearEquiv.map_eq_zero_iff]
    exact hp₁0
  obtain ⟨b₁, hb₁⟩ := step_left (twMap r z₁ p₁) hf₁

  obtain ⟨χ₂, hχ₂, hχ₂e⟩ : ∑ i, (twMap r z₁ p₁ (ψ₁ i)).1 b₁ • ψ₂ i ∈ tw (A2 E s) z₂ :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (h₂ i)
  have hχ₂0 : χ₂ ≠ 0 := fun h => sum_right_ne hb₁ (by rw [← hχ₂e, h, map_zero])
  obtain ⟨V₂, p₂, hV₂, hp₂V, hp₂e, hp₂0⟩ := hsep₂ χ₂ hχ₂ hχ₂0
  have hf₂ : twMap s z₂ p₂ (∑ i, (twMap r z₁ p₁ (ψ₁ i)).1 b₁ • ψ₂ i) ≠ 0 := by
    rw [← hχ₂e]
    change twMap s z₂ p₂ (mulChi s (Model.absC E z₂) χ₂) ≠ 0
    rw [twMap_apply, mulChi_absC_neg, Ne, LinearEquiv.map_eq_zero_iff]
    exact hp₂0
  obtain ⟨b₂, hb₂⟩ := step_right (twMap s z₂ p₂) hf₂

  obtain ⟨T', hT'e, hT'u, hT's⟩ := hI E r s V (tw (A2 E r) z₁) (tw (A2 E s) z₂) T (twMap r z₁ p₁) (twMap s z₂ p₂)
    hV.stable hV.aut (isStable_tw hst₁ z₁) (isStable_tw hst₂ z₂) hTs.equiv hmem (twMap_equiv hst₁ hp₁e)
    (twMap_equiv hst₂ hp₂e)
  refine ⟨V₁, V₂, hV₁, hV₂, T', fun φ hφ => ⟨hT'u φ hφ, fun k g => ?_⟩, inj_of_irred hV hT'e ⟨φ₀, hφ₀V, fun h => ?_⟩, hT'e⟩
  · obtain ⟨n', ψ₁', ψ₂', h₁', h₂', hs'⟩ := tensor_pair_finite_sum ((hmem φ hφ).2 k g)
    have e := hT's φ hφ k g n' ψ₁' ψ₂' h₁' h₂' hs'
    rw [show (fun m : GA E r × GA E s => (T' φ).1 (lev (Ad E) r s m * (infGL E (r + s) (Unitary.toUnits k) *
      finGL E (r + s) g))) = fun m => ∑ i, (twMap r z₁ p₁ (ψ₁' i)).1 m.1 * (twMap s z₂ p₂ (ψ₂' i)).1 m.2 from funext e]
    exact sum_mem_tens2 (fun i => twMap_mem hp₁V _ (h₁' i)) (fun i => twMap_mem hp₂V _ (h₂' i))
  · have e := hT's φ₀ hφ₀V k₀ g₀ n ψ₁ ψ₂ h₁ h₂ hsum (b₁, b₂)
    rw [h] at e
    exact hb₂ e.symm
end PositivityTheory.Rg.Rs
