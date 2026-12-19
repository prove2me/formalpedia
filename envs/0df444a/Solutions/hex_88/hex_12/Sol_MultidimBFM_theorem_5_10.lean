-- Prove2me | solution 1 for MultidimBFM.theorem_5_10
-- status  : ACCEPTED   (disprove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T01:59:13.923439+00:00
-- url     : https://prove2.me/submissions/24cd073d-7f9d-42a5-97cc-6c2a4105488f

import Mathlib
import Definitions.hex_2e.hex_d0.Def_CompDesignBFM_IsXOS
import Definitions.hex_89.hex_f4.Def_MultidimBFM_OracleMechs
open MultidimBFM
open SantaClausNSW.MaxMin

theorem solution : ¬ ((∀ {n k : ℕ}, 0 < k → ∀ (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n)),
      IsCostClass owner C → ∀ (v : Finset (Fin n) → ℝ), IsValuation v → CompDesignBFM.IsXOS v →
      ∀ (B : ℝ), 0 < B →
      ∀ (m1sel : Fin k → ℝ → CostFn n → Finset (Fin n)), IsM1Sel owner C v B m1sel →
      ∀ (m2sel : Fin k → ℝ → CostFn n → Fin n), IsM2Sel owner C v m2sel →
      ∀ (i : Fin k) (Val : ℝ), 0 < Val →
      (mechM1 v B m1sel i Val).IsBF owner i (C i) B ∧
        (mechM2 owner v B m2sel i Val).IsBF owner i (C i) B ∧
        (∀ ci ∈ C i, Val ≤ optOf owner v B i ci → IsSuperadditive ci →
          Val / 8 ≤ v ((mechM1 v B m1sel i Val).alloc ci) ∨
            Val / 8 ≤ v ((mechM2 owner v B m2sel i Val).alloc ci)) ∧
        (∀ j : Bool, ∀ ci ∈ C i, (mechMj owner v B m1sel m2sel j i Val).flag ci = false →
          ∀ ci' ∈ C i, (mechMj owner v B m1sel m2sel j i Val).pay ci' -
            ci ((mechMj owner v B m1sel m2sel j i Val).alloc ci') ≤ 0)) ∧
    (∃ P₁ P₂ : Program, IsDeterministic P₁ ∧ IsDeterministic P₂ ∧ ∃ p : Polynomial ℕ,
      ∀ {n k : ℕ}, 0 < k → ∀ (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n)),
      IsCostClass owner C → ∀ (v : Finset (Fin n) → ℝ), IsValuation v → CompDesignBFM.IsXOS v →
      ∀ (B : ℚ), 0 < B →
      ∀ (orc : Profile n k → Oracle), IsCDemandOracleFamily owner C v orc →
      ∃ m1sel : Fin k → ℝ → CostFn n → Finset (Fin n), IsM1Sel owner C v (B : ℝ) m1sel ∧
      ∃ m2sel : Fin k → ℝ → CostFn n → Fin n, IsM2Sel owner C v m2sel ∧
        ∀ (i : Fin k) (Val : ℚ), 0 < Val → ∀ c, InClass C c → ∀ σ : ℕ, IsRatInstance σ v c →
          RealizesSingle P₁ (orc c) (singleInput owner σ B i Val)
              (p.eval (instSize σ (singleInput owner σ B i Val)))
              (mechM1 v (B : ℝ) m1sel i (Val : ℝ)) (c i) ∧
            RealizesSingle P₂ (orc c) (singleInput owner σ B i Val)
              (p.eval (instSize σ (singleInput owner σ B i Val)))
              (mechM2 owner v (B : ℝ) m2sel i (Val : ℝ)) (c i))) := by
  intro h
  obtain ⟨_, _, _, _, _, run⟩ := h.2
  let owner : Fin 0 → Fin 1 := Fin.elim0
  let C : Fin 1 → Set (CostFn 0) := fun _ => {fun _ => 0}
  let v : Finset (Fin 0) → ℝ := fun _ => 0
  have hC : IsCostClass owner C := by
    intro i f hf
    obtain rfl : f = (fun _ => 0) := hf
    exact ⟨fun _ => rfl, rfl, fun _ _ _ => le_rfl⟩
  have hv : IsValuation v := ⟨rfl, fun _ => le_rfl⟩
  have hx : CompDesignBFM.IsXOS v := by
    refine ⟨{fun _ => 0}, fun S => ⟨⟨fun _ => 0, by simp, by simp [v]⟩, ?_⟩⟩
    rintro _ ⟨f, hf, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_singleton] at hf
    simp [hf, v]
  let orc : Profile 0 1 → Oracle := fun _ qs =>
    if qs.head? = some 0 ∨ qs.head? = some 3 then [] else [0]
  have ho : IsCDemandOracleFamily owner C v orc := by
    refine ⟨⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩, ?_⟩
    intro c hc _
    have hc0 (i : Fin 1) : c i = (fun _ => 0) := hc i
    have hz (S : Finset (Fin 0)) : totalCost owner c S = 0 := by
      simp [totalCost, hc0]
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro κ A _
      exact ⟨∅, by simp [orc, encSet], Finset.empty_subset _, by simp [hz, v]⟩
    · intro S
      exact ⟨0, by simp [orc], by simp [v]⟩
    · intro i S
      exact ⟨0, by simp [orc], by simp [hc0]⟩
    · rintro κ V A _ ⟨T, _, ht⟩
      exact ⟨∅, by simp [orc, encSet], Finset.empty_subset _, ht, by simp [hz, v]⟩
  obtain ⟨_, _, m, _⟩ := run (by decide : 0 < 1) owner C hC v hv hx 1 one_pos orc ho
  exact Fin.elim0 (m 0 0 (fun _ => 0))
