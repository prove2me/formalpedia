-- Prove2me | solution 1 for GlobalTheory.KZ.GaussDom.redA_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:10:16.786596+00:00
-- url     : https://prove2.me/submissions/e159f79a-a099-407f-9a8c-fd3dbafbbbeb

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_e6.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_NormOrderPfA
import Definitions.hex_30.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsValuationSubringGaussModularFunction
import Theorems.hex_0f.hex_ef.Thm_GlobalTheory_KZ_GaussDom_redA_coeff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.GaussDom
variable {Ω : Type} [Field Ω] (V : ValuationSubring Ω)
variable {K : Type} [Field K] [Algebra Ω K] (e : K →ₐ[Ω] HahnSeries ℚ Ω)
namespace GlobalTheory.KZ.GaussDom
theorem _root_.solution (f : intA V e) : redA V e f = 0 ↔ ∀ r, (e f).coeff r ∈ V.nonunits := by
  rw [← HahnSeries.coeff_inj, funext_iff]
  refine forall_congr' fun r => ?_
  rw [redA_coeff, HahnSeries.coeff_zero, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff,
    ValuationSubring.mem_nonunits_iff]
end GlobalTheory.KZ.GaussDom
