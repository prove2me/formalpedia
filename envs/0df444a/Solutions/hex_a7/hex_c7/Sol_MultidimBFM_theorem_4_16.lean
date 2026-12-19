-- Prove2me | solution 1 for MultidimBFM.theorem_4_16
-- status  : ACCEPTED   (disprove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T01:59:15.41005+00:00
-- url     : https://prove2.me/submissions/95717c18-85c2-40db-9c5d-e616ad940d70

import Mathlib
import Definitions.hex_89.hex_f4.Def_MultidimBFM_OracleMechs
open MultidimBFM
open SantaClausNSW.MaxMin

theorem solution : ¬ ((∀ {n k : ℕ}, 0 < k → ∀ (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n)),
      (∀ i, C i ⊆ additiveCostClass owner i) →
      ∀ (v : Finset (Fin n) → ℝ), IsValuation v → IsAdditive v →
      ∀ (B : ℝ), 0 < B → NoOverbidding owner C B →
      ∀ (estar : Fin n), IsTopItem v estar →
      ∀ (sel : Split k → Profile n k → Finset (Fin n)), IsAlg416Sel owner C v B (1 / 2) estar sel →
      ∃ pay : Split k × Bool → Profile n k → Fin k → ℝ,
        (FinMixMech.ofRules (coinProb (12 / 17)) (alg416Alloc v estar sel) pay).IsUniversallyBF
            owner C B ∧
        ∀ c, InClass C c →
          optBench owner v B c / 272 ≤
            (FinMixMech.ofRules (coinProb (12 / 17)) (alg416Alloc v estar sel) pay).expValue v c) ∧
    (∃ P : Program, ∃ p : Polynomial ℕ,
      ∀ {n k : ℕ}, 0 < k → ∀ (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n)),
      (∀ i, C i ⊆ additiveCostClass owner i) →
      ∀ (a : Fin n → ℚ), (∀ e, 0 ≤ a e) →
      ∀ (B : ℚ), 0 < B → NoOverbidding owner C (B : ℝ) →
      ∃ estar : Fin n, IsTopItem (addVal a) estar ∧
      ∃ sel : Split k → Profile n k → Finset (Fin n),
        IsAlg416Sel owner C (addVal a) (B : ℝ) (1 / 2) estar sel ∧
      ∃ pay : Split k × Bool → Profile n k → Fin k → ℝ,
        (FinMixMech.ofRules (coinProb (12 / 17)) (alg416Alloc (addVal a) estar sel)
            pay).IsUniversallyBF owner C (B : ℝ) ∧
        (∀ c, InClass C c →
          optBench owner (addVal a) (B : ℝ) c / 272 ≤
            (FinMixMech.ofRules (coinProb (12 / 17)) (alg416Alloc (addVal a) estar sel)
              pay).expValue (addVal a) c) ∧
        ∀ c, InClass C c → ∀ b : Fin n → ℚ, IsAddProfile owner b c →
          RealizesMix P noOracle (additiveInput owner B a b)
            (p.eval (listBits (additiveInput owner B a b)))
            (FinMixMech.ofRules (coinProb (12 / 17)) (alg416Alloc (addVal a) estar sel)
              pay) c)) := by
  intro h
  obtain ⟨_, _, run⟩ := h.2
  let owner : Fin 0 → Fin 1 := Fin.elim0
  let C := additiveCostClass owner
  have hn : NoOverbidding owner C (1 : ℚ) := fun _ _ _ e => Fin.elim0 e
  obtain ⟨e, _⟩ := run (by decide : 0 < 1) owner C (fun _ => Set.Subset.rfl)
    (fun _ => 0) (fun _ => le_rfl) 1 one_pos hn
  exact Fin.elim0 e
