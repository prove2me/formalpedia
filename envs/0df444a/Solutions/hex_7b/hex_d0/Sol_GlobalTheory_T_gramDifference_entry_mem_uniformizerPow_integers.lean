-- Prove2me | solution 1 for GlobalTheory.T.gramDifference_entry_mem_uniformizerPow_integers
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:11:08.787003+00:00
-- url     : https://prove2.me/submissions/a59f5572-3bbb-433a-8197-c8bd87892046

import Mathlib
import Definitions.hex_35.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GramDifferenceEntryMemUniformizerPowIntegers
import Mathlib
import Definitions.hex_1e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SelfDualOne
import Definitions.hex_83.hex_93.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeModelVacuumTranslateClassesIndependent
import Definitions.hex_a0.hex_da.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_Gam0
import Definitions.hex_b2.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GramDifferenceEntryMemUniformizerPowIntegersStatement
import Theorems.hex_45.hex_12.Thm_GlobalTheory_Hk3_HoweG_gramDiff_entry_int
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
set_option maxHeartbeats 1000000
theorem solution : ∀ (L : Type) [Field L] [Valued L (WithZero (Multiplicative ℤ))] (ϖ : L) (σ : L →+* L) (n n' r : ℕ) (JT : GL (Fin n') L) (a : GL (Fin n) L)
  (x y : Matrix (Fin n') (Fin n) L) (M : Matrix (Fin n) (Fin r) L) (e : Fin r → ℕ),
  ϖ ∈ Formalism.UG.intL L → (∀ v : Fin n → L, (∀ i, v i ∈ Formalism.UG.intL L) →
    ((∃ u : Fin n → L, (∀ i, u i ∈ Formalism.UG.intL L) ∧ v = (a : Matrix (Fin n) (Fin n) L) *ᵥ u) ↔ ∀ i, (x *ᵥ v) i ∈ Formalism.UG.intL L)) → (∀ i k, M i k ∈ Formalism.UG.intL L) → (∀ i k, (((a⁻¹ : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) * M) i k * ϖ ^ e k ∈ Formalism.UG.intL L) → GlobalTheory.Hk3.HoweG.GramEq σ JT x y →
  ∀ j k, ((Formalism.UG.cT σ (y * M) * (JT : Matrix (Fin n') (Fin n') L) * (y * M)) - (Formalism.UG.cT σ (x * M) * (JT : Matrix (Fin n') (Fin n') L) * (x * M))) j k * ϖ ^ max (e j) (e k) ∈ Formalism.UG.intL L := by
  first | exact @GlobalTheory.Hk3.HoweG.gramDiff_entry_int | exact GlobalTheory.Hk3.HoweG.gramDiff_entry_int | (intros; apply GlobalTheory.Hk3.HoweG.gramDiff_entry_int <;> assumption)
