-- Prove2me | solution 1 for GlobalTheory.JetIntegral.topCoeff_epsMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T04:47:54.541721+00:00
-- url     : https://prove2.me/submissions/d06fef57-9ac2-4ab7-b98c-3ec1c0dbe919

import Mathlib
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_35.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidModelSectionJetEvaluation
import Theorems.hex_bb.hex_ba.Thm_GlobalTheory_JetIntegral_topCoeff_mk
import Theorems.hex_be.hex_82.Thm_GlobalTheory_JetIntegral_epsMap_mk
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.MBModel GlobalTheory.SecJet GlobalTheory.CovTop
open GlobalTheory GlobalTheory.JetIntegral
open MvPolynomial
variable {R R' : Type} [CommRing R] [CommRing R']
namespace GlobalTheory.JetIntegral
theorem _root_.solution (f : R →+* R') {k : ℕ} (z : EpsAlg R k) :
    topCoeff R' k (epsMap f k z) = f (topCoeff R k z) := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [epsMap_mk, topCoeff_mk, topCoeff_mk, coeff_map]
end GlobalTheory.JetIntegral
