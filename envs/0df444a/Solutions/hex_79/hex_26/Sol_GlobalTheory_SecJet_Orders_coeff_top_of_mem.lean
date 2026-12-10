-- Prove2me | solution 1 for GlobalTheory.SecJet.Orders.coeff_top_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T08:13:29.273482+00:00
-- url     : https://prove2.me/submissions/0c8aa93a-059c-4e0b-88c0-40c9a9559427

import Mathlib
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_c1.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ValRConstHom
import Definitions.hex_80.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllSixAbelianSchemeLawsHold
import Definitions.hex_94.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentLinearCombinationIsTangent
import Definitions.hex_32.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetFiltrationSectionCombination
import Theorems.hex_c7.hex_24.Thm_GlobalTheory_SecJet_Orders_degree_topMon
import Theorems.hex_b4.hex_ab.Thm_GlobalTheory_QCoh_mem_support_iff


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
theorem _root_.solution {k n : ℕ} (h : k < n) {p : MvPolynomial (Fin k) R} (hp : p ∈ idealOfVars (Fin k) R ^ n) :
    coeff (topMon k) p = 0 := by
  by_contra h0
  have := (mem_pow_idealOfVars_iff n p).1 hp _ (mem_support_iff.2 h0)
  rw [degree_topMon] at this
  omega
end GlobalTheory.SecJet.Orders
