-- Prove2me | solution 1 for GlobalTheory.SecJet.Orders.topCoeff_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T08:48:49.339685+00:00
-- url     : https://prove2.me/submissions/be692952-f5a1-49df-941d-69eabb0336d5

import Mathlib
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_c1.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ValRConstHom
import Definitions.hex_80.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllSixAbelianSchemeLawsHold
import Definitions.hex_94.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentLinearCombinationIsTangent
import Definitions.hex_32.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetFiltrationSectionCombination
import Theorems.hex_ee.hex_5d.Thm_GlobalTheory_SecJet_Orders_topCoeff_mk
import Theorems.hex_79.hex_26.Thm_GlobalTheory_SecJet_Orders_coeff_top_of_mem
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.MBModel GlobalTheory.SecJet GlobalTheory.CovTop
noncomputable section
open GlobalTheory GlobalTheory.SecJet GlobalTheory.SecJet.Orders
open MvPolynomial
variable {R : Type} [CommRing R]
namespace GlobalTheory.SecJet.Orders
theorem _root_.solution {k i : ℕ} (h : k < i) (u z : EpsAlg R k) (hz : (lineMap 0 z).fst = 0) :
    topCoeff R k (u * z ^ i) = 0 := by
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective u
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [lineMap_mk, fst_aeval] at hz
  rw [← map_pow, ← map_mul, topCoeff_mk]
  exact coeff_top_of_mem h (Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow (mem_idealOfVars hz) i))
end GlobalTheory.SecJet.Orders
