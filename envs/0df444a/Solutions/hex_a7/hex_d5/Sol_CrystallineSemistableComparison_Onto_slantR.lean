-- Prove2me | solution 1 for CrystallineSemistableComparison.Onto.slantR
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:55:26.953551+00:00
-- url     : https://prove2.me/submissions/5f68d320-2dd1-40f4-9bfa-b0d6879410d2

import Definitions.hex_3f.hex_46.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_TowerRallisLemma
import Definitions.hex_98.hex_91.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CupSurjectivity_OntoLA
import Definitions.hex_8e.hex_3b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CupSurjectivity_SumCoordBasisDual
import Definitions.hex_0a.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalProjectiveModel
import Definitions.hex_f1.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsPrimitiveCl
import Definitions.hex_f4.hex_20.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CupSurjectivity_ProperGenMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open Pb HT
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
theorem solution (hS : Slant) (K : Type) [Field K] [CharZero K] (X X' P : Scheme.{0}) (q : X ⟶ Spec (CommRingCat.of K))
    (q' : X' ⟶ Spec (CommRingCat.of K)) [IsProper q] [Smooth q] [IsProper q'] [Smooth q'] (p₁ : P ⟶ X) (p₂ : P ⟶ X')
    (hP : IsPullback p₁ p₂ q q') (pq : P ⟶ Spec (CommRingCat.of K)) (hp₁ : p₁ ≫ q = pq) (hp₂ : p₂ ≫ q' = pq)
    (a i a' j c n : ℕ) (ha : a + a' = c) (h : i + j = n) (φ : Module.Dual K (Hdg q a i)) :
    ∃ sl : Hdg pq c n →ₗ[K] Hdg q' a' j,
      (∀ u v, sl (cupH pq ha h (pullH p₁ hp₁ a i u) (pullH p₂ hp₂ a' j v)) = φ u • v) ∧
      ∀ (b i' b' j' : ℕ) (hb : b + b' = c) (h' : i' + j' = n), (b, i') ≠ (a, i) → ∀ (u : Hdg q b i') (v : Hdg q' b' j'),
        sl (cupH pq hb h' (pullH p₁ hp₁ b i' u) (pullH p₂ hp₂ b' j' v)) = 0 := by
  subst hp₁
  exact hS K X X' P q q' p₁ p₂ hP a i a' j c n ha h φ
