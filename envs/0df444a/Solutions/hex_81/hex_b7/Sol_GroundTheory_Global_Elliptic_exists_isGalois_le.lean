-- Prove2me | solution 1 for GroundTheory.Global.Elliptic.exists_isGalois_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T16:20:37.694564+00:00
-- url     : https://prove2.me/submissions/8c9ca7de-6484-41d7-8fc7-dbf6e09b0795

import Mathlib
import Definitions.hex_d4.hex_29.Def_GroundTheory_GlobalFields_ComplexMultiplication_FrobeniusAtPrimes
import Definitions.hex_50.hex_1a.Def_GroundTheory_GlobalFields_ComplexMultiplication_HilbertClassFieldModels

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
noncomputable section
open NumberField Module WeierstrassCurve GroundTheory.Arith.Abelian IntermediateField Polynomial
open scoped nonZeroDivisors
namespace GroundTheory.Global.Elliptic
theorem _root_.solution {F Ω : Type*} [Field F] [CharZero F] [Field Ω] [IsAlgClosed Ω]
    [Algebra F Ω] (M : IntermediateField F Ω) [FiniteDimensional F M] :
    ∃ L : IntermediateField F Ω, M ≤ L ∧ FiniteDimensional F L ∧ IsGalois F L := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element F M
  have hM : M = F⟮(α : Ω)⟯ := by
    rw [← lift_adjoin_simple F M α, hα, lift_top (K := M)]
  have hint : IsIntegral F (α : Ω) := (Algebra.IsIntegral.isIntegral α).map M.val
  have hsplit : ((minpoly F (α : Ω)).map (algebraMap F Ω)).Splits := IsAlgClosed.splits _
  have := adjoin_rootSet_isSplittingField hsplit
  refine ⟨adjoin F ((minpoly F (α : Ω)).rootSet Ω), ?_,
    IsSplittingField.finiteDimensional _ (minpoly F (α : Ω)),
    IsGalois.of_separable_splitting_field (minpoly.irreducible hint).separable⟩
  exact hM.le.trans (adjoin_simple_le_iff.2
    (subset_adjoin F _ (mem_rootSet.2 ⟨minpoly.ne_zero hint, minpoly.aeval F _⟩)))
end GroundTheory.Global.Elliptic
