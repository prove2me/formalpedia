-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_RestTerms_SchSmallBlockProduct_proof_525164cf49e6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-25T09:33:16.264087+00:00
-- url     : https://prove2.me/submissions/bae7d3af-d86b-44f8-a4cf-865346555623

import Mathlib
import Definitions.hex_24.hex_43.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_Statements
import Definitions.hex_e6.hex_39.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_StatementsSchur
import Definitions.hex_34.hex_de.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_JacobiTrudi
import Definitions.hex_90.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_KernelsRest
import Definitions.hex_50.hex_f8.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_PSchSmallBlockProduct
import Theorems.hex_c3.hex_52.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_SchSmallBlockProduct_sum_fin_staircase_2e9ed8b6be52
import Theorems.hex_64.hex_8c.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_SchSmallBlockProduct_vandermondeOf_X_comp_ae80ada4396d
import Theorems.hex_8b.hex_fd.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_SchSmallBlockProduct_vandermondeOf_X_eq_alternant_004e7763e2b2
import Theorems.hex_65.hex_56.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_SchSmallBlockProduct_schur_mul_vandermondeOf_eq_alternant_11c3749a7242

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.RestTerms
open MvPolynomial Finset
noncomputable section
namespace GroundTheory.Heights₂.Heights.RestTerms
namespace SchSmallBlockProduct
theorem _root_.solution (h1 : SchAevalSignedRename.Statement)
    (h2 : SchAlternantHomogeneous.Statement) : SchSmallBlockProduct.Statement := by
  intro r a c lam
  set e : Fin r → ℕ := fun i => lam i + (r - 1 - (i : ℕ)) with he
  have hy : yRoot 1 r a c 0 = fun i => C c.sign * (X (yIndex 1 r a c 0 i) : RootRing 1 (r + a)) :=
    rfl
  have hz : zRoot 1 r a c 0 = fun i => (X (zIndex 1 r a c 0 i) : RootRing 1 (r + a)) := rfl

  have hVy : vandermondeOf (yRoot 1 r a c 0) =
      aeval (yRoot 1 r a c 0) (vandermondeOf (fun i : Fin r => (X i : MvPolynomial (Fin r) ℚ))) := by
    simp [vandermondeOf, map_prod, map_sub]

  have hdeg : ∑ i, e i = ∑ i, lam i + r * (r - 1) / 2 := by
    rw [he, Finset.sum_add_distrib, SchSmallBlockProduct.sum_fin_staircase]
  have hA : aeval (yRoot 1 r a c 0) (alternant e) =
      C (c.sign ^ (∑ i, lam i + r * (r - 1) / 2)) * rename (yIndex 1 r a c 0) (alternant e) := by
    rw [hy, ← hdeg]
    exact h1 (Fin r) (Fin 1 × Fin (r + a)) c.sign (yIndex 1 r a c 0) _ (alternant e) (h2 (Fin r) e)
  have hVz : vandermondeOf (zRoot 1 r a c 0) =
      rename (zIndex 1 r a c 0) (alternant fun j : Fin a => a - 1 - (j : ℕ)) := by
    rw [hz, SchSmallBlockProduct.vandermondeOf_X_comp, SchSmallBlockProduct.vandermondeOf_X_eq_alternant]
  have hplace_l : smallBlockPlace r a c ∘ Sum.inl = yIndex 1 r a c 0 := rfl
  have hplace_r : smallBlockPlace r a c ∘ Sum.inr = zIndex 1 r a c 0 := rfl
  rw [hVy, ← map_mul, SchSmallBlockProduct.schur_mul_vandermondeOf_eq_alternant, hA, hVz, map_mul, rename_rename,
    rename_rename, hplace_l, hplace_r, mul_assoc]
end SchSmallBlockProduct
end GroundTheory.Heights₂.Heights.RestTerms
