-- Prove2me | solution 1 for GlobalTheory.PD.rA_isIntegrallyClosed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T21:34:51.819129+00:00
-- url     : https://prove2.me/submissions/a9e1b31c-5aff-4f6a-94c4-97aed4bc4222

import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_06.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteCoverRingLocalizationChart
import Definitions.hex_78.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardOpenCoordinateRingIsFractionRingIsNoetheStatement
import Definitions.hex_49.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemStandardOpenCoordinateRingIffLocalizationCharStatement
import Definitions.hex_e1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAffineOpenRingPolynomialEquivStatement
import Definitions.hex_ef.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryChartHodgeMatrix
import Theorems.hex_5a.hex_9b.Thm_GlobalTheory_PD_isLocalizationAway_of_le
import Theorems.hex_96.hex_17.Thm_GlobalTheory_PD_prod_ratio_ne_zero
import Theorems.hex_f8.hex_0d.Thm_GlobalTheory_PD_prod_ratio_mem
import Theorems.hex_b0.hex_75.Thm_GlobalTheory_PD_prod_ratio_inv_mem
import Theorems.hex_23.hex_a2.Thm_GlobalTheory_PD_rA_singleton_le
import Theorems.hex_7a.hex_be.Thm_GlobalTheory_T_mem_standardOpenCoordinateRing_iff_localization_chart
import Theorems.hex_f1.hex_96.Thm_GlobalTheory_T_standardAffineOpen_ring_polynomialEquiv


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
open GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
open GlobalTheory GlobalTheory.PD
variable {k : Type} [Field k] {F K : Type} [Field F] [Field K] [Algebra k F] [Algebra k K] [Algebra F K]
  [IsScalarTower k F K] {d : ℕ} {x : Fin (d + 1) → F}
namespace GlobalTheory.PD
theorem _root_.solution (h : IsPd k x) {I : Finset (Fin (d + 1))} {i : Fin (d + 1)} (hi : i ∈ I) :
    IsIntegrallyClosed (rA k x I) := by
  obtain ⟨e, -⟩ := GlobalTheory.T.standardAffineOpen_ring_polynomialEquiv k F d x h i
  haveI : IsIntegrallyClosed (rA k x {i}) := IsIntegrallyClosed.of_equiv e.toRingEquiv
  letI : Algebra (rA k x {i}) (rA k x I) := (Subalgebra.inclusion (rA_singleton_le hi)).toRingHom.toAlgebra
  haveI : IsLocalization.Away (⟨_, prod_ratio_mem I i⟩ : rA k x {i}) (rA k x I) :=
    isLocalizationAway_of_le (fun _ => rfl) _ (prod_ratio_ne_zero h I i) (prod_ratio_inv_mem I i)
      fun y hy => (GlobalTheory.T.mem_standardOpenCoordinateRing_iff_localization_chart k F d x h I i hi y).1 hy
  exact isIntegrallyClosed_of_isLocalization (rA k x I) (Submonoid.powers (⟨_, prod_ratio_mem I i⟩ : rA k x {i}))
    (powers_le_nonZeroDivisors_of_noZeroDivisors fun h0 => prod_ratio_ne_zero h I i (congrArg Subtype.val h0))
end GlobalTheory.PD
