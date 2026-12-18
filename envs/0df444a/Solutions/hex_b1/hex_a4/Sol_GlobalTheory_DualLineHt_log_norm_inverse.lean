-- Prove2me | solution 1 for GlobalTheory.DualLineHt.log_norm_inverse
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T06:47:15.899632+00:00
-- url     : https://prove2.me/submissions/542fce4b-fd8f-4f29-b8db-02c615177e12

import Mathlib
import Definitions.hex_05.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelSt
import Definitions.hex_8e.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ReferenceMetricMulDualEqOne
import Definitions.hex_d7.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicDivisorInducedNeg
import Definitions.hex_f8.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HtTrivAndNefIff
import Definitions.hex_c9.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightWeightRootChange
import Definitions.hex_62.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjInvGradedReferenceLines
import Definitions.hex_2c.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightAdditiveInSymbols
import Definitions.hex_5d.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFormulaRationalFunction
import Definitions.hex_fe.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalHeightSupportFinite
import Definitions.hex_ad.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualLineHeightNeg
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow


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
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4 GlobalTheory.Mean4O
open GlobalTheory GlobalTheory.DualLineHt
namespace GlobalTheory.DualLineHt
theorem _root_.solution {P1 P2 : ℝ} {V : ℂ} (k : P1 * P2 = 1) (hV : V ≠ 0) :
    Real.log (‖V⁻¹‖ ^ 2 * P2) / 2 = -(Real.log P1 / 2) - Real.log ‖V‖ := by
  have hP1 : P1 ≠ 0 := left_ne_zero_of_mul_eq_one k
  have hP2 : P2 = P1⁻¹ := eq_inv_of_mul_eq_one_right k
  have hn : ‖V‖ ≠ 0 := norm_ne_zero_iff.2 hV
  rw [hP2, Real.log_mul (pow_ne_zero _ (norm_ne_zero_iff.2 (inv_ne_zero hV))) (inv_ne_zero hP1), norm_inv, inv_pow, Real.log_inv, Real.log_inv, Real.log_pow]
  push_cast
  ring
end GlobalTheory.DualLineHt
