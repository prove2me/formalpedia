-- Prove2me | solution 1 for DecodablePOMDP.appendix_a9_decoder_lp
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:41:35.221864+00:00
-- url     : https://prove2.me/submissions/a788167d-4078-4f89-957a-c9ba897505f1

import Mathlib
import Definitions.hex_0d.hex_2f.Def_DecodablePOMDP_OptDecodability
import Definitions.hex_f9.hex_26.Def_DecodablePOMDP_IsDecodable

open CalibratedCE.Forecast DecodablePOMDP

theorem solution {S O : Type} [Fintype S] [Fintype O] [Nonempty S]
    (Kc : S → O → ℝ) (hK : ∀ s, IsDist (Kc s)) :
    (∃ Dstar : O → S → ℝ, (∀ y, IsDist (Dstar y)) ∧
      ⨅ s, ∑ y, Kc s y * Dstar y s = optDecodability Kc) ∧
    IsGreatest {r : ℝ | ∃ D : O → S → ℝ, (∀ y, IsDist (D y)) ∧ ∀ s, r ≤ ∑ y, Kc s y * D y s}
      (optDecodability Kc) ∧
    ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → (ChannelDecodable Kc ρ ↔ ρ ≤ optDecodability Kc) := by
  classical
  set 𝒟 : Set (O → S → ℝ) := {D | ∀ y, IsDist (D y)} with h𝒟
  set f : (O → S → ℝ) → ℝ := fun D => ⨅ s, ∑ y, Kc s y * D y s with hf
  have hfc : Continuous f := by
    have : f = fun D => Finset.univ.inf' Finset.univ_nonempty (fun s => ∑ y, Kc s y * D y s) := by
      funext D
      simp only [hf]
      rw [Finset.inf'_univ_eq_ciInf]
    rw [this]
    apply Continuous.finset_inf'_apply
    intro s _
    fun_prop
  have hsub : 𝒟 ⊆ Set.pi Set.univ (fun _ : O => Set.pi Set.univ (fun _ : S => Set.Icc (0:ℝ) 1)) := by
    intro D hD y _ s _
    refine ⟨(hD y).1 s, ?_⟩
    rw [← (hD y).2]
    exact Finset.single_le_sum (fun a _ => (hD y).1 a) (Finset.mem_univ s)
  have hclosed : IsClosed 𝒟 := by
    have : 𝒟 = (⋂ y, ⋂ s, {D : O → S → ℝ | 0 ≤ D y s}) ∩ ⋂ y, {D : O → S → ℝ | ∑ s, D y s = 1} := by
      ext D
      simp only [h𝒟, IsDist, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
      exact ⟨fun h => ⟨fun y => (h y).1, fun y => (h y).2⟩, fun h y => ⟨h.1 y, h.2 y⟩⟩
    rw [this]
    refine IsClosed.inter (isClosed_iInter fun y => isClosed_iInter fun s => ?_)
      (isClosed_iInter fun y => ?_)
    · exact isClosed_le continuous_const (by fun_prop)
    · exact isClosed_eq (by fun_prop) continuous_const
  have hcomp : IsCompact 𝒟 :=
    IsCompact.of_isClosed_subset
      (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc) hclosed hsub
  have hne : 𝒟.Nonempty := by
    obtain ⟨s0⟩ := ‹Nonempty S›
    refine ⟨fun _ s => if s = s0 then 1 else 0, fun y => ⟨fun s => ?_, ?_⟩⟩
    · show (0:ℝ) ≤ if s = s0 then 1 else 0
      split_ifs <;> norm_num
    · simp
  obtain ⟨Dstar, hDs, hmax⟩ := hcomp.exists_isMaxOn hne hfc.continuousOn
  have hbdd : BddAbove (Set.range fun D : {D : O → S → ℝ // ∀ y, IsDist (D y)} => f D.1) := by
    refine ⟨f Dstar, ?_⟩
    rintro _ ⟨D, rfl⟩
    exact hmax D.2
  have hopt : f Dstar = optDecodability Kc := by
    unfold optDecodability
    apply le_antisymm
    · exact le_ciSup hbdd ⟨Dstar, hDs⟩
    · haveI : Nonempty {D : O → S → ℝ // ∀ y, IsDist (D y)} := ⟨⟨Dstar, hDs⟩⟩
      exact ciSup_le fun D => hmax D.2
  have hle : ∀ D : O → S → ℝ, ∀ s, f D ≤ ∑ y, Kc s y * D y s := fun D s =>
    ciInf_le (Set.finite_range _).bddBelow s
  have hgreat : IsGreatest {r : ℝ | ∃ D : O → S → ℝ, (∀ y, IsDist (D y)) ∧
      ∀ s, r ≤ ∑ y, Kc s y * D y s} (optDecodability Kc) := by
    refine ⟨⟨Dstar, hDs, fun s => hopt ▸ hle Dstar s⟩, ?_⟩
    rintro r ⟨D, hD, hr⟩
    rw [← hopt]
    exact (le_ciInf hr).trans (hmax hD)
  refine ⟨⟨Dstar, hDs, hopt⟩, hgreat, fun ρ hρ hρ1 => ⟨?_, fun h => ?_⟩⟩
  · rintro ⟨_, _, D, hD, hr⟩
    exact hgreat.2 ⟨D, hD, hr⟩
  · exact ⟨hρ, hρ1, Dstar, hDs, fun s => h.trans (hopt ▸ hle Dstar s)⟩
