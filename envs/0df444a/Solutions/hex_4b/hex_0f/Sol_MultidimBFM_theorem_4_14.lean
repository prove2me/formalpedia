-- Prove2me | solution 1 for MultidimBFM.theorem_4_14
-- status  : ACCEPTED   (disprove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T01:59:14.412503+00:00
-- url     : https://prove2.me/submissions/9d143d36-8df0-43b6-ab8c-616d03dd9daf

import Mathlib
import Definitions.hex_2e.hex_d0.Def_CompDesignBFM_IsXOS
import Definitions.hex_89.hex_f4.Def_MultidimBFM_OracleMechs
open MultidimBFM
open SantaClausNSW.MaxMin

theorem solution : ¬ ((∀ {n k : ℕ}, 0 < k → ∀ (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n)),
      IsCostClass owner C → (∀ i, ∀ ci ∈ C i, IsSuperadditive ci) →
      ∀ (v : Finset (Fin n) → ℝ), IsValuation v → CompDesignBFM.IsXOS v →
      ∀ (B : ℝ), 0 < B → NoOverbidding owner C B →
      ∀ (estar : Fin n), IsTopItem v estar →
      ∀ (sel : Split k → Profile n k → Finset (Fin n)), IsSuperUniBFSel owner C v B (2 / 5) estar sel →
      ∃ pay : Split k × Bool → Profile n k → Fin k → ℝ,
        (FinMixMech.ofRules (coinProb (14 / 15)) (superUniBFAlloc owner v B (2 / 5) sel estar)
            pay).IsUniversallyBF owner C B ∧
        ∀ c, InClass C c →
          optBench owner v B c / 100 ≤
            (FinMixMech.ofRules (coinProb (14 / 15)) (superUniBFAlloc owner v B (2 / 5) sel estar)
              pay).expValue v c) ∧
    (∃ P : Program, ∃ p : Polynomial ℕ,
      ∀ {n k : ℕ}, 0 < k → ∀ (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n)),
      IsCostClass owner C → (∀ i, ∀ ci ∈ C i, IsSuperadditive ci) →
      ∀ (v : Finset (Fin n) → ℝ), IsValuation v → CompDesignBFM.IsXOS v →
      ∀ (B : ℚ), 0 < B → NoOverbidding owner C (B : ℝ) →
      ∀ (orc : Profile n k → Oracle), IsCDemandOracleFamily owner C v orc →
      ∃ estar : Fin n, IsTopItem v estar ∧
      ∃ sel : Split k → Profile n k → Finset (Fin n),
        IsSuperUniBFSel owner C v (B : ℝ) (2 / 5) estar sel ∧
      ∃ pay : Split k × Bool → Profile n k → Fin k → ℝ,
        (FinMixMech.ofRules (coinProb (14 / 15)) (superUniBFAlloc owner v (B : ℝ) (2 / 5) sel estar)
            pay).IsUniversallyBF owner C (B : ℝ) ∧
        (∀ c, InClass C c →
          optBench owner v (B : ℝ) c / 100 ≤
            (FinMixMech.ofRules (coinProb (14 / 15))
              (superUniBFAlloc owner v (B : ℝ) (2 / 5) sel estar) pay).expValue v c) ∧
        ∀ c, InClass C c → ∀ σ : ℕ, IsRatInstance σ v c →
          RealizesMix P (orc c) (mechInput owner σ B) (p.eval (instSize σ (mechInput owner σ B)))
            (FinMixMech.ofRules (coinProb (14 / 15))
              (superUniBFAlloc owner v (B : ℝ) (2 / 5) sel estar) pay) c)) := by
  intro h
  obtain ⟨_, _, run⟩ := h.2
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
  have hs : ∀ i, ∀ f ∈ C i, IsSuperadditive f := by
    intro i f hf
    obtain rfl : f = (fun _ => 0) := hf
    simp [IsSuperadditive]
  have hn : NoOverbidding owner C (1 : ℚ) := fun _ _ _ e => Fin.elim0 e
  obtain ⟨e, _⟩ := run (by decide : 0 < 1) owner C hC hs v hv hx 1 one_pos hn orc ho
  exact Fin.elim0 e
