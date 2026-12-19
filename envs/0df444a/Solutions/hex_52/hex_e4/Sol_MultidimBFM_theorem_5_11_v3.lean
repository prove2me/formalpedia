-- Prove2me | solution 1 for MultidimBFM.theorem_5_11_v3
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:08:52.065432+00:00
-- url     : https://prove2.me/submissions/8d41cad0-4414-4243-8851-487baebabe6f
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_2e.hex_d0.Def_CompDesignBFM_IsXOS
import Definitions.hex_89.hex_f4.Def_MultidimBFM_OracleMechs
import Theorems.hex_70.hex_15.Thm_MultidimBFM_theorem_5_11_v3_mech
import Theorems.hex_a5.hex_9a.Thm_MultidimBFM_theorem_5_11_v3_poly

open MultidimBFM SantaClausNSW.MaxMin in
theorem solution :
    (∀ γ : ℝ, 1 ≤ γ → ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ ∃ α : ℝ, 0 < α ∧
      ∀ {n k : ℕ}, 0 < k → ∀ (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n)),
      IsCostClass owner C → (∀ i, ∀ ci ∈ C i, IsSuperadditive ci) →
      ∀ (v : Finset (Fin n) → ℝ), IsValuation v → CompDesignBFM.IsXOS v → IsMonotone v →
      ∀ (B : ℝ), 0 < B →
      ∀ (sel : Split k → Profile n k → Finset (Fin n)), IsXOSGenSel owner C v B (1 / 2) sel →
      ∀ (apx : Fin k → CostFn n → ℝ), IsOptApprox owner C v B γ apx →
      ∀ (m1sel : Fin k → ℝ → CostFn n → Finset (Fin n)), IsM1Sel owner C v B m1sel →
      ∀ (m2sel : Fin k → ℝ → CostFn n → Fin n), IsM2Sel owner C v m2sel →
      ∃ pay : Split k × Bool × (Split k × Bool) → Profile n k → Fin k → ℝ,
        (FinMixMech.ofRules (xosGenCDemdProb p) (xosGenCDemdAlloc owner v B sel apx m1sel m2sel)
            pay).IsUniversallyBF owner C B ∧
        ∀ c, InClass C c →
          α * optBench owner v B c ≤
            (FinMixMech.ofRules (xosGenCDemdProb p) (xosGenCDemdAlloc owner v B sel apx m1sel m2sel)
              pay).expValue v c) ∧
    (∀ γ : ℝ, 2 < γ → ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ ∃ α : ℝ, 0 < α ∧
      ∃ P : Program, ∃ p' : Polynomial ℕ,
      ∀ {n k : ℕ}, 0 < n → 0 < k → ∀ (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n)),
      IsCostClass owner C → (∀ i, ∀ ci ∈ C i, IsSuperadditive ci) →
      ∀ (v : Finset (Fin n) → ℝ), IsValuation v → CompDesignBFM.IsXOS v → IsMonotone v →
      ∀ (B : ℚ), 0 < B →
      ∀ (orc : Profile n k → Oracle), IsCDemandOracleFamily owner C v orc →
      ∃ knap : Split k → Profile n k → ℝ, IsKnapApprox owner C v (B : ℝ) γ knap ∧
      ∃ sel : Split k → Profile n k → Finset (Fin n),
        IsXOSGenApxSel owner C v (B : ℝ) (1 / 2) knap sel ∧
      ∃ apx : Fin k → CostFn n → ℝ, IsOptApprox owner C v (B : ℝ) γ apx ∧
      ∃ m1sel : Fin k → ℝ → CostFn n → Finset (Fin n), IsM1Sel owner C v (B : ℝ) m1sel ∧
      ∃ m2sel : Fin k → ℝ → CostFn n → Fin n, IsM2Sel owner C v m2sel ∧
      ∃ pay : Split k × Bool × (Split k × Bool) → Profile n k → Fin k → ℝ,
        (FinMixMech.ofRules (xosGenCDemdProb p)
            (xosGenApxAlloc owner v (B : ℝ) knap sel apx m1sel m2sel) pay).IsUniversallyBF
            owner C (B : ℝ) ∧
        (∀ c, InClass C c →
          α * optBench owner v (B : ℝ) c ≤
            (FinMixMech.ofRules (xosGenCDemdProb p)
              (xosGenApxAlloc owner v (B : ℝ) knap sel apx m1sel m2sel) pay).expValue v c) ∧
        ∀ c, InClass C c → ∀ σ : ℕ, IsRatInstance σ v c →
          RealizesMix P (orc c) (mechInput owner σ B) (p'.eval (instSize σ (mechInput owner σ B)))
            (FinMixMech.ofRules (xosGenCDemdProb p)
              (xosGenApxAlloc owner v (B : ℝ) knap sel apx m1sel m2sel) pay) c) :=
  ⟨MultidimBFM.theorem_5_11_v3_mech, MultidimBFM.theorem_5_11_v3_poly⟩
