-- Prove2me | solution 1 for JointMixND.QuadOT.Supplement.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:21:52.09697+00:00
-- url     : https://prove2.me/submissions/0083a038-8c29-4652-b0de-c7caa8088ba2

import Mathlib
import Definitions.hex_77.hex_c7.Def_JointMixND_QuadOT_Basic
import Definitions.hex_2d.hex_30.Def_JointMixND_QuadOT_Supplement_Dependence

open MeasureTheory ProbabilityTheory

open JointMixND
open JointMixND.QuadOT
open JointMixND.QuadOT.Supplement

theorem solution {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n : ℕ} (X : Ω → Fin n → ℝ) (hX : Measurable X) (hfin : (Set.range X).Finite) :
    IsJointMix (μ.map X) ↔
      ∃ (m : ℕ) (c : Fin m → ℝ) (Y : Fin m → Ω → Fin n → ℝ),
        (∀ k, IsBinaryMultinomial μ (Y k)) ∧ X =ᵐ[μ] fun ω => ∑ k, c k • Y k ω := by
          classical
          have hmeas : ∀ c : ℝ, MeasurableSet {x : Fin n → ℝ | ∑ i, x i = c} := fun c =>
            measurableSet_eq_fun (Finset.measurable_sum _ (fun i _ => measurable_pi_apply i))
              measurable_const
          have hiff : ∀ c : ℝ, (∀ᵐ x ∂(μ.map X), ∑ i, x i = c) ↔ ∀ᵐ ω ∂μ, ∑ i, X ω i = c := fun c =>
            ae_map_iff hX.aemeasurable (hmeas c)
          constructor
          · rintro ⟨c, hc⟩
            rw [hiff c] at hc
            rcases Nat.eq_zero_or_pos n with hn | hn
            · subst hn
              refine ⟨0, Fin.elim0, Fin.elim0, fun k => k.elim0, ?_⟩
              filter_upwards with ω
              exact Subsingleton.elim _ _
            · let i0 : Fin n := ⟨0, hn⟩
              have hVfin : (⋃ i : Fin n, (fun x : Fin n → ℝ => x i) '' Set.range X).Finite :=
                Set.finite_iUnion (fun i => hfin.image _)
              let V : Finset ℝ := hVfin.toFinset
              have hV : ∀ ω i, X ω i ∈ V := by
                intro ω i
                rw [Set.Finite.mem_toFinset]
                exact Set.mem_iUnion.2 ⟨i, X ω, ⟨ω, rfl⟩, rfl⟩
              let ι := Option (Fin n × V)
              let c' : ι → ℝ := fun o => match o with
                | none => c - ∑ p : Fin n × V, (p.2 : ℝ)
                | some p => (p.2 : ℝ)
              let Z : ι → Ω → Fin n → ℝ := fun o ω => match o with
                | none => Pi.single i0 1
                | some p => if X ω p.1 = (p.2 : ℝ) then Pi.single p.1 1 else Pi.single i0 1
              have hbin : ∀ i : Fin n, (∀ j, (Pi.single i 1 : Fin n → ℝ) j = 0 ∨
                  (Pi.single i 1 : Fin n → ℝ) j = 1) ∧ ∑ j, (Pi.single i 1 : Fin n → ℝ) j = 1 := by
                intro i
                refine ⟨fun j => ?_, ?_⟩
                · by_cases h : j = i
                  · subst h; simp
                  · left; simp [h]
                · simp
              have hZ : ∀ o, IsBinaryMultinomial μ (Z o) := by
                intro o
                rcases o with _ | p
                · exact ⟨measurable_const, Filter.Eventually.of_forall fun ω => hbin i0⟩
                · refine ⟨?_, Filter.Eventually.of_forall fun ω => ?_⟩
                  · refine Measurable.ite ?_ measurable_const measurable_const
                    exact measurableSet_eq_fun ((measurable_pi_apply p.1).comp hX) measurable_const
                  · change (∀ i, (if X ω p.1 = (p.2 : ℝ) then Pi.single p.1 1 else Pi.single i0 1 :
                      Fin n → ℝ) i = 0 ∨ (if X ω p.1 = (p.2 : ℝ) then Pi.single p.1 1 else
                      Pi.single i0 1 : Fin n → ℝ) i = 1) ∧ ∑ i, (if X ω p.1 = (p.2 : ℝ) then
                      Pi.single p.1 1 else Pi.single i0 1 : Fin n → ℝ) i = 1
                    split_ifs
                    · exact hbin p.1
                    · exact hbin i0
              have hsum : ∀ ω, ∑ i, X ω i = c → X ω = ∑ o, c' o • Z o ω := by
                intro ω hω
                have key : ∀ i : Fin n, ∑ v : V, ((v : ℝ) • (if X ω i = (v : ℝ) then Pi.single i 1
                    else Pi.single i0 1 : Fin n → ℝ)) =
                    X ω i • ((Pi.single i 1 : Fin n → ℝ) - Pi.single i0 1) +
                      (∑ v : V, (v : ℝ)) • (Pi.single i0 1 : Fin n → ℝ) := by
                  intro i
                  have h1 : ∀ v : V, ((v : ℝ) • (if X ω i = (v : ℝ) then Pi.single i 1
                    else Pi.single i0 1 : Fin n → ℝ)) =
                    (if v = ⟨X ω i, hV ω i⟩ then X ω i • ((Pi.single i 1 : Fin n → ℝ) - Pi.single i0 1)
                      else 0) + (v : ℝ) • (Pi.single i0 1 : Fin n → ℝ) := by
                    intro v
                    by_cases h : X ω i = (v : ℝ)
                    · have h' : v = ⟨X ω i, hV ω i⟩ := Subtype.ext h.symm
                      rw [if_pos h, if_pos h', ← h, smul_sub, sub_add_cancel]
                    · have h' : ¬ v = ⟨X ω i, hV ω i⟩ := fun e => h (congrArg Subtype.val e).symm
                      rw [if_neg h, if_neg h', zero_add]
                  rw [Finset.sum_congr rfl (fun v _ => h1 v), Finset.sum_add_distrib, Finset.sum_smul]
                  simp
                rw [Fintype.sum_option]
                change X ω = (c - ∑ p : Fin n × V, (p.2 : ℝ)) • (Pi.single i0 1 : Fin n → ℝ) +
                  ∑ p : Fin n × V, (p.2 : ℝ) • (if X ω p.1 = (p.2 : ℝ) then Pi.single p.1 1
                    else Pi.single i0 1 : Fin n → ℝ)
                rw [Fintype.sum_prod_type, Fintype.sum_prod_type,
                  Finset.sum_congr rfl (fun i _ => key i), Finset.sum_add_distrib, ← Finset.sum_smul]
                simp only [smul_sub, Finset.sum_sub_distrib]
                rw [← Finset.sum_smul, hω]
                have hx : ∑ i, X ω i • (Pi.single i 1 : Fin n → ℝ) = X ω := by
                  ext j
                  simp [Finset.sum_apply, Pi.single_apply]
                rw [hx, sub_smul]
                abel
              let e := Fintype.equivFin ι
              refine ⟨Fintype.card ι, fun k => c' (e.symm k), fun k => Z (e.symm k),
                fun k => hZ _, ?_⟩
              filter_upwards [hc] with ω hω
              rw [hsum ω hω]
              exact (Equiv.sum_comp e.symm (fun o => c' o • Z o ω)).symm
          · rintro ⟨m, c, Y, hY, hXY⟩
            refine ⟨∑ k, c k, (hiff _).2 ?_⟩
            have hall : ∀ᵐ ω ∂μ, ∀ k, ∑ i, Y k ω i = 1 :=
              ae_all_iff.2 fun k => (hY k).2.mono fun ω h => h.2
            filter_upwards [hXY, hall] with ω h1 h2
            rw [h1]
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [← Finset.mul_sum, h2 k, mul_one]
