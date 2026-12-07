-- Prove2me | solution 1 for GlobalTheory.PrimeDivDim.succ_trdeg_le_ringKrullDim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T18:43:27.908142+00:00
-- url     : https://prove2.me/submissions/6dcf3370-bd65-41bc-9729-e4ef62c70283

import Mathlib
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_bb.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqMultiDiff
import Definitions.hex_31.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsClosedImmersionGenericPoint
import Definitions.hex_82.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RingKrullDimQuotientEqOfMemMinimalPrimes
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Definitions.hex_07.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SpanFinrankMaximalIdealLeNcardOfLeSupSq
import Definitions.hex_31.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RingKrullDimQuotientAddOneOfMemMinimalPrimesSup
import Definitions.hex_56.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KrullDimQuotientMinimalPrimeOverL
import Definitions.hex_fd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FiniteResidueFieldOfIsClosedOfLocallyOfFiniteTyp
import Definitions.hex_ee.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopologicalKrullDimEqSucc
import Definitions.hex_f6.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CodimOneIntegralSubschemeDim
import Theorems.hex_47.hex_2d.Thm_GlobalTheory_finite_field_of_finiteType_int
import Theorems.hex_aa.hex_63.Thm_GlobalTheory_ringKrullDim_quotient_eq_trdeg_of_mem_minimalPrimes_natPrime


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.Points GlobalTheory.FibreProj
open scoped TensorProduct
open GlobalTheory GlobalTheory.PrimeDivDim
namespace GlobalTheory.PrimeDivDim
theorem _root_.solution (B : Type) [CommRing B] [IsDomain B] [CharZero B]
    [inst : Algebra ℤ B] [Algebra.FiniteType ℤ B] {e : ℕ} (he : Algebra.trdeg ℤ B = e) :
    ((e + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim B := by
  obtain rfl : inst = Ring.toIntAlgebra B := Subsingleton.elim _ _
  obtain ⟨m, hm⟩ := Ideal.exists_maximal B
  have hft : Algebra.FiniteType ℤ (B ⧸ m) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℤ m) Ideal.Quotient.mk_surjective
  letI := Ideal.Quotient.field m
  have : @Algebra.FiniteType ℤ (B ⧸ m) _ _ (Ring.toIntAlgebra (B ⧸ m)) := by
    convert hft using 2 <;> first | rfl | exact Subsingleton.elim _ _
  have := finite_field_of_finiteType_int (B ⧸ m)
  obtain ⟨l, hl⟩ := CharP.exists (B ⧸ m)
  have hl0 : l ≠ 0 := CharP.char_ne_zero_of_finite (B ⧸ m) l
  have : Fact l.Prime := ⟨(CharP.char_is_prime_or_zero (B ⧸ m) l).resolve_right hl0⟩
  have hlm : (l : B) ∈ m := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact CharP.cast_eq_zero _ l
  obtain ⟨q', hq', -⟩ := Ideal.exists_minimalPrimes_le ((Ideal.span_singleton_le_iff_mem _).2 hlm)
  have := hq'.1.1
  have h1 := ringKrullDim_quotient_eq_trdeg_of_mem_minimalPrimes_natPrime B l q' hq' e he
  have hne : (l : B) ≠ 0 := Nat.cast_ne_zero.2 hl0
  have h2 := ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero hne)
  have h3 : ringKrullDim (B ⧸ q') ≤ ringKrullDim (B ⧸ Ideal.span {(l : B)}) :=
    ringKrullDim_le_of_surjective (Ideal.Quotient.factor hq'.1.2)
      (Ideal.Quotient.factor_surjective hq'.1.2)
  rw [h1] at h3
  calc ((e + 1 : ℕ) : WithBot ℕ∞) = (e : WithBot ℕ∞) + 1 := by push_cast; rfl
    _ ≤ ringKrullDim (B ⧸ Ideal.span {(l : B)}) + 1 := by gcongr
    _ ≤ _ := h2
end GlobalTheory.PrimeDivDim
