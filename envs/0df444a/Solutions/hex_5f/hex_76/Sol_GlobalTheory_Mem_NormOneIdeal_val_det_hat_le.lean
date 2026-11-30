-- Prove2me | solution 1 for GlobalTheory.Mem.NormOneIdeal.val_det_hat_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:59:26.742205+00:00
-- url     : https://prove2.me/submissions/1e7b1b7d-e958-4757-bd99-24a52a8f544e

import Mathlib
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_fd.hex_71.Def_Formalism_LocalToGlobal_HermitianColumns_HermCols
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_52.hex_59.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitary
import Definitions.hex_31.hex_87.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUniqueIdeleOfLinearEquivQuotientLocal
import Definitions.hex_ee.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemKDSupUnitIdlIff
import Definitions.hex_15.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrdFNonnegOfIsInteger
import Definitions.hex_b0.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrdSubDetSubSelfDual
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Definitions.hex_d6.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPowEqSpanNormOne
import Definitions.hex_b1.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanValuationLe
import Definitions.hex_e0.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RelDetAdelicOfPinned
import Theorems.hex_cc.hex_b8.Thm_GlobalTheory_Mem_NormOneIdeal_val_det_le
import Theorems.hex_0e.hex_69.Thm_GlobalTheory_Mem_NormOneIdeal_det_inclE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem.Chr
open GlobalTheory.Mem.Chr.IdlFact GlobalTheory.Mem.Chr.DetOrd WithZero
open scoped nonZeroDivisors TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.NormOneIdeal
open Formalism.L2.Herm Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {N : ℕ}
variable {Q : HeightOneSpectrum (𝓞 E)} {ν : Valuation (E ⊗[F] Af F) ℤᵐ⁰}
  (h1 : ∀ x : E, ν (inclE (F := F) (Af F) x) = Q.valuation E x) (h2 : ∀ y ∈ intAf F E, ν y ≤ 1)
include h1 h2
namespace GlobalTheory.Mem.NormOneIdeal
theorem _root_.solution {M : Submodule (𝓞 E) (Fin N → E)} (h : M.FG)
    (hs : Submodule.span E (M : Set (Fin N → E)) = ⊤) {y : Fin N → Fin N → E ⊗[F] Af F}
    (hy : ∀ i, y i ∈ hatL (F := F) M) : ν (Matrix.of y).det ≤ exp (-FractionalIdeal.count E Q (detFI M h)) := by
  choose n c m e using fun i => Submodule.mem_span_set'.1 (hy i)
  choose x hx ex using fun i k => (m i k).2
  have e1 : (Matrix.of y).det = Matrix.detRowAlternating.toMultilinearMap
      fun i => ∑ k, (c i k : E ⊗[F] Af F) • fun j => inclE (F := F) (Af F) (x i k j) := by
    show Matrix.detRowAlternating.toMultilinearMap y = _
    congr 1
    funext i
    rw [← e i]
    exact Finset.sum_congr rfl fun k _ => by rw [← ex i k]; rfl
  rw [e1, MultilinearMap.map_sum]
  refine ν.map_sum_le fun r _ => ?_
  rw [MultilinearMap.map_smul_univ, smul_eq_mul, map_mul]
  refine (mul_le_of_le_one_left' (h2 _ (prod_mem fun i _ => (c i (r i)).2))).trans ?_
  have e2 := det_inclE (F := F) fun i => x i (r i)
  have e3 := congrArg ν e2
  rw [h1] at e3
  exact e3.trans_le (val_det_le h hs Q fun i => hx i (r i))
end GlobalTheory.Mem.NormOneIdeal
