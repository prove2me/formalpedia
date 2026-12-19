-- Prove2me | solution 1 for CVQKD.Components.productColumnOperator_entry
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:34:20.612378+00:00
-- url     : https://prove2.me/submissions/ebd1330a-08c0-403a-8ae0-26d50a1bc521

import Definitions.hex_ae.hex_33.Def_CVQKD_Components_FiniteColumnProducts
import Definitions.hex_23.hex_58.Def_CVQKD_Components_FiniteCopyCoordinates
import Definitions.hex_7d.hex_b5.Def_CVQKD_Fock_FiniteOccupationProduct
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Theorems.hex_e0.hex_79.Thm_CVQKD_Components_occupationEntry_hasSum
import Theorems.hex_c5.hex_c8.Thm_CVQKD_Components_productColumnOperator_hasSum

noncomputable section

/-! Finite products of actual one-copy column series. Positive count integrals
provide genuine trace-norm convergence without trace-class completeness. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder Classical
open MeasureTheory
open CVQKD
open CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
variable {J : Type*} [Countable J]
open scoped CVQKD.Components.LocalInst_CVQKD_Components_FiniteColumnProducts

theorem solution (n : ℕ) (v : Fin n → J → CanonicalCopy 1)
    (T : Fin n → HermitianTC (CanonicalCopy 1))
    (hn : ∀ i, HasSum (fun k => ‖v i k‖ ^ 2) 1)
    (hs : ∀ i, HasSum (fun k => rankOneHermitian (v i k)) (T i))
    (a b : Occupation (ABModes n)) :
    operator (productColumnOperator n v) (occupationKet b) a =
      ∏ i, operator (T i) (occupationKet (copyOccupationCopies n b i)) (copyOccupationCopies n a i) := by
  have h := occupationEntry_hasSum (productColumnOperator_hasSum n v hn) a b
  have hi (i : Fin n) := occupationEntry_hasSum (hs i)
    (copyOccupationCopies n a i) (copyOccupationCopies n b i)
  have hp := finiteProduct_hasSum_complex n _ _ hi
  apply h.unique
  convert hp using 1
  ext k
  simp only [productEveColumn, copyProduct_apply, map_prod, Finset.prod_mul_distrib]
