-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.regenerativeTailConditionalLawV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T00:45:18.846003+00:00
-- url     : https://prove2.me/submissions/907333fb-8ee6-4b62-ac5e-d3a76683b70b

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (life : Omega → WithTop NNReal)
    (term : Omega → Option ExcursionMarkV2)
    (config : Omega → Measure (NNReal × ExcursionMarkV2))
    (hReg : ∀ (s : NNReal) (A : Set (Measure (NNReal × ExcursionMarkV2))) (B : Set (WithTop NNReal × Option ExcursionMarkV2 × Measure (NNReal × ExcursionMarkV2))), MeasurableSet A → MeasurableSet B → P {w | (s : WithTop NNReal) < life w ∧ (config w).restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∈ A ∧ ((if life w = ⊤ then ⊤ else (((life w).untopD 0 - s : NNReal) : WithTop NNReal)), term w, ((config w).restrict {a : NNReal × ExcursionMarkV2 | s < a.1}).map (fun a => (a.1 - s, a.2))) ∈ B} = P {w | (s : WithTop NNReal) < life w ∧ (config w).restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∈ A} * P {w | (life w, term w, config w) ∈ B})
    (s : NNReal) (A : Set (Measure (NNReal × ExcursionMarkV2))) (B : Set (WithTop NNReal × Option ExcursionMarkV2 × Measure (NNReal × ExcursionMarkV2))) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hPos : P {w : Omega | (s : WithTop NNReal) < life w ∧ (config w).restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∈ A} ≠ 0) :
    P {w : Omega | (s : WithTop NNReal) < life w ∧ (config w).restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∈ A ∧ ((if life w = ⊤ then ⊤ else (((life w).untopD 0 - s : NNReal) : WithTop NNReal)), term w, ((config w).restrict {a : NNReal × ExcursionMarkV2 | s < a.1}).map (fun a => (a.1 - s, a.2))) ∈ B} / P {w : Omega | (s : WithTop NNReal) < life w ∧ (config w).restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∈ A} = P {w : Omega | (life w, term w, config w) ∈ B} := by
  have h := hReg s A B hA hB
  have htop : P {w : Omega | (s : WithTop NNReal) < life w ∧ (config w).restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∈ A} ≠ ⊤ :=
    (measure_lt_top _ _).ne
  rw [h, mul_div_assoc]
  exact ENNReal.mul_div_cancel hPos htop
