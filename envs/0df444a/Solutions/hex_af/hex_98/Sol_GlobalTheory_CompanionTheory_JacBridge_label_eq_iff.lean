-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.JacBridge.label_eq_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:21:07.768863+00:00
-- url     : https://prove2.me/submissions/0805fb1e-745c-4e22-9454-0c3db8007b9c

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_26.hex_1e.Def_GroundTheory_AutomorphicForms_GeometricLemma
import Definitions.hex_57.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetModuleDeterminantTwist
import Theorems.hex_f1.hex_18.Thm_GroundTheory_Automorphic_Iwasawa_mem_blockUpper
import Theorems.hex_ec.hex_d2.Thm_GroundTheory_Automorphic_Measures_coe_parabolicCoord_symm_single
import Theorems.hex_7f.hex_c2.Thm_GroundTheory_Automorphic_Measures_modularCharacter_blockUpper
import Theorems.hex_77.hex_b4.Thm_GroundTheory_Automorphic_Measures_mul_single_mul_apply
import Theorems.hex_09.hex_78.Thm_GroundTheory_Automorphic_Parabolic_mem_unipotentRadical


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.JacBridge
open GlobalTheory.SmGL Matrix
open scoped Kronecker
open GroundTheory.Automorphic.Parabolic (levi jacquetRep JacquetModule sqrtModular invSqrtModular leviIncl unipotentRadical
  jacquetRep_mk mem_unipotentRadical)
open GroundTheory.Automorphic.Iwasawa (blockUpper mem_blockUpper)
open GroundTheory.Automorphic.Measures (adLie parabolicCoord ParabolicIndex coe_adLie coe_parabolicCoord_symm_single
  mul_single_mul_apply modularCharacter_blockUpper)
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {β' : Type} [Fintype β'] [LinearOrder β'] {m' : β' → Type} [∀ j, Fintype (m' j)]
  [∀ j, DecidableEq (m' j)] {N : ℕ}
namespace GlobalTheory.CompanionTheory.JacBridge
theorem _root_.solution {e' : (Σ j, m' j) ≃ Fin N} {γ : Fin N → ℕ}
    (hγ : ∀ x y, γ x < γ y ↔ blk e' x < blk e' y) (x y : Fin N) :
    γ x = γ y ↔ blk e' x = blk e' y := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have a1 : ¬ blk e' x < blk e' y := fun hl => by
      have := (hγ x y).mpr hl
      rw [h] at this
      exact lt_irrefl _ this
    have a2 : ¬ blk e' y < blk e' x := fun hl => by
      have := (hγ y x).mpr hl
      rw [h] at this
      exact lt_irrefl _ this
    exact le_antisymm (not_lt.mp a2) (not_lt.mp a1)
  · have a1 : ¬ γ x < γ y := fun hl => by
      have := (hγ x y).mp hl
      rw [h] at this
      exact lt_irrefl _ this
    have a2 : ¬ γ y < γ x := fun hl => by
      have := (hγ y x).mp hl
      rw [h] at this
      exact lt_irrefl _ this
    exact le_antisymm (not_lt.mp a2) (not_lt.mp a1)
end GlobalTheory.CompanionTheory.JacBridge
