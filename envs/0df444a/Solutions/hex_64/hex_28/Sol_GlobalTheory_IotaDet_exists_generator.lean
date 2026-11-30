-- Prove2me | solution 1 for GlobalTheory.IotaDet.exists_generator
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:47:16.10242+00:00
-- url     : https://prove2.me/submissions/6008d6db-f98f-4204-92a6-0386202285bf

import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_c3.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FontaineAinfLocalDomainXiAdicOrderStatement
import Definitions.hex_14.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulMemRange
import Definitions.hex_9c.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharmatrixBlockDiagonal
import Definitions.hex_57.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TiltLatticeBoundSecond

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open WittVector Ideal Matrix GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps
open GlobalTheory GlobalTheory.IotaDet
attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra
namespace GlobalTheory.IotaDet
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (Λ : Type) [CommRing Λ] [IsDomain Λ] [IsDiscreteValuationRing Λ]
    [Algebra ℤ_[p] Λ] [Module.Finite ℤ_[p] Λ] [FaithfulSMul ℤ_[p] Λ],
    ∃ a : Λ, (∀ b : Λ, ∃ m : ℤ_[p], m ≠ 0 ∧ ∃ Q : Polynomial ℤ_[p], m • b = Polynomial.aeval a Q) ∧
      (minpoly ℤ_[p] a).natDegree = Module.finrank ℤ_[p] Λ := by
  intro p _ Λ _ _ _ _ _ _
  obtain ⟨α, hα⟩ := Field.exists_primitive_element (FractionRing ℤ_[p]) (FractionRing Λ)
  have halg : IsAlgebraic ℤ_[p] α :=
    (IsFractionRing.isAlgebraic_iff ℤ_[p] (FractionRing ℤ_[p]) _).2 (IsAlgebraic.of_finite _ α)
  obtain ⟨y, hy, hint⟩ := halg.exists_integral_multiple
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := Λ) (hint.tower_top (A := Λ))
  have hy' : algebraMap ℤ_[p] (FractionRing ℤ_[p]) y ≠ 0 := by simpa using hy
  have htop : IntermediateField.adjoin (FractionRing ℤ_[p]) {algebraMap Λ (FractionRing Λ) a} = ⊤ := by
    rw [eq_top_iff, ← hα, IntermediateField.adjoin_simple_le_iff]
    have : α = (algebraMap ℤ_[p] (FractionRing ℤ_[p]) y)⁻¹ • algebraMap Λ (FractionRing Λ) a := by
      rw [ha, ← algebraMap_smul (FractionRing ℤ_[p]) y α, smul_smul, inv_mul_cancel₀ hy', one_smul]
    rw [this]
    exact IntermediateField.smul_mem _ (IntermediateField.mem_adjoin_simple_self _ _)
  refine ⟨a, fun b => ?_, ?_⟩
  · have hb : algebraMap Λ (FractionRing Λ) b ∈
        Algebra.adjoin (FractionRing ℤ_[p]) {algebraMap Λ (FractionRing Λ) a} := by
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (IsAlgebraic.of_finite _ _), htop]
      trivial
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hb
    obtain ⟨q, hq⟩ := hb
    obtain ⟨m, hm, hmq⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ_[p]) q
    refine ⟨m, nonZeroDivisors.ne_zero hm, IsLocalization.integerNormalization (nonZeroDivisors ℤ_[p]) q, ?_⟩
    apply IsFractionRing.injective Λ (FractionRing Λ)
    rw [← Polynomial.aeval_algebraMap_apply, ← Polynomial.aeval_map_algebraMap (FractionRing ℤ_[p]), hmq,
      ← algebraMap_smul (FractionRing ℤ_[p]) m q, map_smul (Polynomial.aeval _), algebraMap_smul,
      Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, ← Algebra.smul_def]
    exact congrArg _ hq.symm
  · have e := (Field.primitive_element_iff_minpoly_natDegree_eq _ _).1 htop
    rw [minpoly.isIntegrallyClosed_eq_field_fractions (FractionRing ℤ_[p]) (FractionRing Λ)
      (IsIntegral.of_finite ℤ_[p] a), (minpoly.monic (IsIntegral.of_finite ℤ_[p] a)).natDegree_map] at e
    rw [e, IsFractionRing.finrank_eq ℤ_[p] (FractionRing ℤ_[p]) Λ (FractionRing Λ)]
end GlobalTheory.IotaDet
