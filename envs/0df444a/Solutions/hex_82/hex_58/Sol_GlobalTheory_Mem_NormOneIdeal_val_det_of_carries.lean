-- Prove2me | solution 1 for GlobalTheory.Mem.NormOneIdeal.val_det_of_carries
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:23:43.937135+00:00
-- url     : https://prove2.me/submissions/71535aed-156b-4c6f-b9f6-98e7f047ea5f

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
import Theorems.hex_c8.hex_1d.Thm_GlobalTheory_Mem_NormOneIdeal_detFI_ne_zero
import Theorems.hex_21.hex_c2.Thm_GlobalTheory_Mem_NormOneIdeal_val_det_mul_le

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
theorem _root_.solution {M M' : Submodule (𝓞 E) (Fin N → E)} (h : M.FG)
    (hs : Submodule.span E (M : Set (Fin N → E)) = ⊤) (h' : M'.FG)
    (hs' : Submodule.span E (M' : Set (Fin N → E)) = ⊤) {g : GL (Fin N) (E ⊗[F] Af F)} (hg : Carries g M M') :
    ν (g : Matrix (Fin N) (Fin N) (E ⊗[F] Af F)).det =
      exp (-FractionalIdeal.count E Q (detFI M' h' * (detFI M h)⁻¹)) := by
  have a := val_det_mul_le h1 h2 h hs h' hs' (A := (g : Matrix (Fin N) (Fin N) (E ⊗[F] Af F))) fun v hv => (hg _).2 (by
    rwa [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec])
  have b := val_det_mul_le h1 h2 h' hs' h hs (A := ((g⁻¹ : GL (Fin N) (E ⊗[F] Af F)) : Matrix _ _ _))
    fun v hv => (hg _).1 hv
  have c : ν (g : Matrix (Fin N) (Fin N) (E ⊗[F] Af F)).det *
      ν ((g⁻¹ : GL (Fin N) (E ⊗[F] Af F)) : Matrix (Fin N) (Fin N) (E ⊗[F] Af F)).det = 1 := by
    rw [← map_mul, ← Matrix.det_mul, Units.mul_inv, Matrix.det_one, map_one]
  have a0 := left_ne_zero_of_mul_eq_one c
  have b0 := right_ne_zero_of_mul_eq_one c
  rw [← exp_log a0, ← exp_add, exp_le_exp] at a
  rw [← exp_log b0, ← exp_add, exp_le_exp] at b
  rw [← exp_log a0, ← exp_log b0, ← exp_add, ← exp_zero, exp_inj] at c
  rw [← exp_log a0, exp_inj, FractionalIdeal.count_mul E Q (detFI_ne_zero h' hs') (inv_ne_zero (detFI_ne_zero h hs)),
    FractionalIdeal.count_inv]
  omega
end GlobalTheory.Mem.NormOneIdeal
