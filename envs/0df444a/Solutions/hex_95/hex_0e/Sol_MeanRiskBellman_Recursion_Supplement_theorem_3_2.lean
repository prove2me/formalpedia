-- Prove2me | solution 1 for MeanRiskBellman.Recursion.Supplement.theorem_3_2
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:32:30.627002+00:00
-- url     : https://prove2.me/submissions/e3518e72-7b49-4fc6-b3df-0f7b87f97fe5

import Mathlib
import Definitions.hex_ef.hex_af.Def_MeanRiskBellman_Recursion_Supplement_WeakMinimizer

open MeasureTheory

open MeanRiskBellman
open MeanRiskBellman.Recursion
open MeanRiskBellman.Recursion.Supplement

theorem solution {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] (M : Market Ω)
    (hM : M.Assumptions) : TimeConsistentWeak M := by
      classical
      have : IsProbabilityMeasure M.P := hM.space.isProb
      intro t ht v hv ψ hψ
      obtain ⟨hψf, hψmin⟩ := hψ
      have hT1 : t + 1 ≤ M.T - 1 := by omega
      have hTt : M.T - 1 ≠ t := by omega
      have aeall : ∀ p : Ω → Prop, MeasurableSet {ω | ¬ p ω} → (∀ᵐ ω ∂M.P, p ω) → ∀ ω, p ω := by
        intro p hmeas hae ω
        by_contra hω
        have h0 : M.P {ω | ¬ p ω} = 0 := by rwa [ae_iff] at hae
        have := hM.space.pos _ hmeas ⟨ω, hω⟩
        rw [h0] at this; exact lt_irrefl _ this
      have bdd : ∀ f : Ω → ℝ, ∃ C, ∀ ω, ‖f ω‖ ≤ C := fun f =>
        ⟨∑ ω, ‖f ω‖, fun ω => Finset.single_le_sum (f := fun ω => ‖f ω‖)
          (fun _ _ => norm_nonneg _) (Finset.mem_univ ω)⟩
      have memLp : ∀ f : Ω → ℝ, Measurable f → MemLp f ⊤ M.P := by
        intro f hf
        obtain ⟨C, hC⟩ := bdd f
        exact MemLp.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall hC)
      have integ : ∀ f : Ω → ℝ, Measurable f → Integrable f M.P :=
        fun f hf => (memLp f hf).integrable le_top
      have hle : ∀ s, M.ℱ s ≤ (inferInstance : MeasurableSpace Ω) := fun s => M.ℱ.le s
      have valMeas : ∀ s θ, s ≤ M.T → Measurable θ → Measurable (value M s θ) := by
        intro s θ hs hθ
        have hS : Measurable (M.S s) := ((hM.adapted s hs).mono (hle s)).measurable
        show Measurable fun ω => ∑ i, M.S s ω i * θ ω i
        exact Finset.measurable_sum _ fun i _ => (hS.eval).mul (hθ.eval)
      have hfeas : ψ ∈ feasible M (t+1) (value M (t+1) (ψ t)) :=
        ⟨(hψf.2.2 (t+1) le_rfl hT1).1.symm, (hψf.2.2 (t+1) le_rfl hT1).2,
          fun s hs1 hs2 => hψf.2.2 s (by omega) hs2⟩
      refine ⟨hfeas, ?_⟩
      intro r hr himg
      rw [image, if_pos ht] at himg
      obtain ⟨φ, hφf, hφeq⟩ := himg
      let φ' : ℕ → Ω → Fin M.d → ℝ := fun s => if s = t then ψ t else φ s
      have hφ'f : φ' ∈ feasible M t v := by
        refine ⟨by simp [φ', hψf.1], by simp [φ', hψf.2.1], ?_⟩
        intro s hs1 hs2
        have hst : s ≠ t := by omega
        by_cases hs : s = t + 1
        · subst hs
          simp only [φ', hst, if_false, Nat.add_sub_cancel, if_true]
          exact ⟨hφf.1.symm, hφf.2.1⟩
        · have hs' : s - 1 ≠ t := by omega
          simp only [φ', hst, hs', if_false]
          exact hφf.2.2 s (by omega) hs2
      have hVT : VT M φ' = VT M φ := by funext ω; simp [VT, φ', hTt]
      apply hψmin (Γ M t (VT M ψ) - Γ M t (VT M φ)) ?_
      · rw [image, if_pos (by omega)]
        exact ⟨φ', hφ'f, by show Γ M t (VT M φ') = _; rw [hVT]; simp⟩
      -- the main part
      set X := value M M.T (ψ (M.T - 1)) with hXdef
      set Y := value M M.T (φ (M.T - 1)) with hYdef
      have hX : Measurable X := valMeas _ _ le_rfl
        ((hM.Φ_meas (M.T-1) (by omega) _ (hψf.2.2 (M.T-1) (by omega) (le_refl _)).2).mono (hle _)).measurable
      have hφT : φ (M.T - 1) ∈ M.Φ (M.T - 1) := by
        by_cases h : M.T - 1 = t + 1
        · rw [h]; exact hφf.2.1
        · exact (hφf.2.2 (M.T-1) (by omega) (le_refl _)).2
      have hY : Measurable Y := valMeas _ _ le_rfl
        ((hM.Φ_meas (M.T-1) (by omega) _ hφT).mono (hle _)).measurable
      have h1 : ∀ ω, -(condExp (M.ℱ (t+1)) M.P Y) ω = -(condExp (M.ℱ (t+1)) M.P X) ω - (r ω).1 :=
        fun ω => congrArg Prod.fst (congrFun hφeq ω)
      have h2 : ∀ ω, M.ρ (t+1) Y ω = M.ρ (t+1) X ω - (r ω).2 :=
        fun ω => congrArg Prod.snd (congrFun hφeq ω)
      have hε : ∃ ε > (0:ℝ), ∀ ω, ε ≤ (r ω).1 ∧ ε ≤ (r ω).2 := by
        rcases isEmpty_or_nonempty Ω with h | h
        · exact ⟨1, one_pos, fun ω => (IsEmpty.false ω).elim⟩
        · obtain ⟨ω0, hω0⟩ := Finite.exists_min (fun ω => min (r ω).1 (r ω).2)
          exact ⟨min (r ω0).1 (r ω0).2, lt_min (hr.2 ω0).1 (hr.2 ω0).2,
            fun ω => ⟨(hω0 ω).trans (min_le_left _ _), (hω0 ω).trans (min_le_right _ _)⟩⟩
      obtain ⟨ε, hεpos, hεr⟩ := hε
      have hrm : Measurable[M.ℱ (t+1)] r := hr.1.measurable
      set R1 : Ω → ℝ := fun ω => (r ω).1 with hR1
      set R2 : Ω → ℝ := fun ω => (r ω).2 with hR2
      have hR1m : Measurable[M.ℱ (t+1)] R1 := hrm.fst
      have hR2m : Measurable[M.ℱ (t+1)] R2 := hrm.snd
      have hR1m' : Measurable R1 := hR1m.mono (hle _) le_rfl
      have hR2m' : Measurable R2 := hR2m.mono (hle _) le_rfl
      -- component 1
      have c1 : ∀ ω, condExp (M.ℱ t) M.P X ω + ε ≤ condExp (M.ℱ t) M.P Y ω := by
        have e1 : condExp (M.ℱ (t+1)) M.P Y = condExp (M.ℱ (t+1)) M.P X + R1 := by
          funext ω; have := h1 ω; simp only [Pi.add_apply, R1]; linarith
        have a1 : condExp (M.ℱ t) M.P (condExp (M.ℱ (t+1)) M.P Y) =ᵐ[M.P] condExp (M.ℱ t) M.P Y :=
          condExp_condExp_of_le (M.ℱ.mono (Nat.le_succ t)) (hle _)
        have a2 : condExp (M.ℱ t) M.P (condExp (M.ℱ (t+1)) M.P X) =ᵐ[M.P] condExp (M.ℱ t) M.P X :=
          condExp_condExp_of_le (M.ℱ.mono (Nat.le_succ t)) (hle _)
        have a3 : condExp (M.ℱ t) M.P (condExp (M.ℱ (t+1)) M.P X + R1) =ᵐ[M.P]
            condExp (M.ℱ t) M.P (condExp (M.ℱ (t+1)) M.P X) + condExp (M.ℱ t) M.P R1 :=
          condExp_add integrable_condExp (integ R1 hR1m') _
        have a4 : condExp (M.ℱ t) M.P (fun _ => ε) ≤ᵐ[M.P] condExp (M.ℱ t) M.P R1 :=
          condExp_mono (integrable_const ε) (integ R1 hR1m')
            (Filter.Eventually.of_forall fun ω => (hεr ω).1)
        rw [condExp_const (hle t)] at a4
        rw [e1] at a1
        apply aeall
        · exact (measurableSet_le ((stronglyMeasurable_condExp.mono (hle t)).measurable.add_const ε)
            (stronglyMeasurable_condExp.mono (hle t)).measurable).compl
        · filter_upwards [a1, a2, a3, a4] with ω b1 b2 b3 b4
          rw [← b1, b3, Pi.add_apply, b2]
          linarith
      -- component 2
      have hρ1 := hM.risk.risk (t+1) (by omega)
      have hρ0 := hM.risk.risk t (by omega)
      have c2 : ∀ ω, M.ρ t Y ω ≤ M.ρ t X ω - ε := by
        have htr := hρ1.translation X R2 (memLp X hX) (memLp R2 hR2m') hR2m.stronglyMeasurable
        have heq : M.ρ (t+1) (X + R2) = M.ρ (t+1) Y := by
          funext ω
          revert ω
          apply aeall
          · exact (measurableSet_eq_fun
              ((hρ1.stronglyMeasurable _ (memLp _ (hX.add hR2m'))).mono (hle _)).measurable
              ((hρ1.stronglyMeasurable _ (memLp _ hY)).mono (hle _)).measurable).compl
          · filter_upwards [htr] with ω h
            rw [h, Pi.sub_apply, h2 ω]
        have tc := hM.timeConsistent t (by omega) (X + R2) Y (hX.add hR2m') hY heq
        have mono := hρ0.monotone (X + fun _ => ε) (X + R2) (memLp _ (hX.add measurable_const))
          (memLp _ (hX.add hR2m')) (Filter.Eventually.of_forall fun ω => by
            simp only [Pi.add_apply]; linarith [(hεr ω).2])
        have tr0 := hρ0.translation X (fun _ => ε) (memLp X hX) (memLp _ measurable_const)
          stronglyMeasurable_const
        rw [tc] at mono
        apply aeall
        · exact (measurableSet_le
              ((hρ0.stronglyMeasurable _ (memLp _ hY)).mono (hle _)).measurable
              (((hρ0.stronglyMeasurable _ (memLp _ hX)).mono (hle _)).measurable.sub_const ε)).compl
        · filter_upwards [mono, tr0] with ω b1 b2
          rw [b2] at b1
          exact b1
      refine ⟨?_, fun ω => ⟨?_, ?_⟩⟩
      · have m1 : Measurable[M.ℱ t] (Γ M t (VT M ψ)) :=
          (stronglyMeasurable_condExp.measurable.neg).prodMk
            (hρ0.stronglyMeasurable X (memLp X hX)).measurable
        have m2 : Measurable[M.ℱ t] (Γ M t (VT M φ)) :=
          (stronglyMeasurable_condExp.measurable.neg).prodMk
            (hρ0.stronglyMeasurable Y (memLp Y hY)).measurable
        exact (m1.sub m2).stronglyMeasurable
      · show 0 < -(condExp (M.ℱ t) M.P X) ω - -(condExp (M.ℱ t) M.P Y) ω
        linarith [c1 ω]
      · show 0 < M.ρ t X ω - M.ρ t Y ω
        linarith [c2 ω]
