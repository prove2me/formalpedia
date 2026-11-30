-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.JacBridge.det_adLie_levi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:20:00.982256+00:00
-- url     : https://prove2.me/submissions/98fb0f54-0bb2-43a6-8e85-42a60fce51b2

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_26.hex_1e.Def_GroundTheory_AutomorphicForms_GeometricLemma
import Definitions.hex_57.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetModuleDeterminantTwist
import Theorems.hex_7c.hex_82.Thm_GlobalTheory_CompanionTheory_JacBridge_prod_le_pairs
import Theorems.hex_99.hex_7b.Thm_GlobalTheory_CompanionTheory_JacBridge_det_adLie_eq
import Theorems.hex_c9.hex_39.Thm_GlobalTheory_CompanionTheory_JacBridge_adCoord_blockTriangular
import Theorems.hex_68.hex_28.Thm_GlobalTheory_CompanionTheory_JacBridge_block_det_of_le
import Theorems.hex_4f.hex_ed.Thm_GlobalTheory_CompanionTheory_JacBridge_block_det_of_not_le
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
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
variable {e' : (Σ j, m' j) ≃ Fin N} {γ : Fin N → ℕ}
  (hγ : ∀ x y, γ x < γ y ↔ blk e' x < blk e' y) (g : Levi k m') (p : blockUpper k N γ)
  (hp : (p : GL (Fin N) k) = leviEmb k e' g)
include hγ hp
namespace GlobalTheory.CompanionTheory.JacBridge
theorem _root_.solution :
    (LinearEquiv.det (adLie k N γ p) : kˣ) =
      ∏ a, GeneralLinearGroup.det (g a) ^ modExp m' a := by
  have key := prod_le_pairs (fun a => GeneralLinearGroup.det (g a)) (fun a => Fintype.card (m' a))
  apply Units.ext
  rw [det_adLie_eq, (adCoord_blockTriangular g p hp).det,
    Finset.prod_subset (Finset.subset_univ _) (fun x _ hx => ?hz)]
  case hz =>
    haveI : IsEmpty {s : ParabolicIndex N γ // parabolicBlockPair e' γ s = x} :=
      ⟨fun s => hx (Finset.mem_image.mpr ⟨s.1, Finset.mem_univ _, s.2⟩)⟩
    exact Matrix.det_isEmpty
  rw [← Equiv.prod_comp toLex, Fintype.prod_prod_type]
  change _ = ((∏ a, GeneralLinearGroup.det (g a) ^ ((∑ b with a < b, (Fintype.card (m' b) : ℤ)) -
    ∑ b with b < a, (Fintype.card (m' b) : ℤ)) : kˣ) : k)
  rw [← key, Units.coe_prod]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [Units.coe_prod]
  refine Finset.prod_congr rfl fun c _ => ?_
  by_cases hac : a ≤ c
  · rw [if_pos hac, block_det_of_le hγ g p hp hac, ← Matrix.GeneralLinearGroup.val_det_apply,
      ← Matrix.GeneralLinearGroup.val_det_apply, map_inv, Units.val_mul, Units.val_pow_eq_pow_val,
      Units.val_pow_eq_pow_val]
  · rw [if_neg hac, block_det_of_not_le hγ p hac, Units.val_one]
end GlobalTheory.CompanionTheory.JacBridge
