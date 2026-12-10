-- Prove2me | solution 1 for GlobalTheory.SecJet.topCoeff_scaleA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T08:14:09.171506+00:00
-- url     : https://prove2.me/submissions/2bcc53ca-100f-4c01-a91d-ca60683bb599

import Mathlib
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_07.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetValueTangentCombinationSmul
import Theorems.hex_08.hex_4e.Thm_GlobalTheory_SecJet_scaleA_mk
import Theorems.hex_17.hex_31.Thm_GlobalTheory_SecJet_topCoeff_mk
import Theorems.hex_50.hex_fa.Thm_GlobalTheory_SecJet_coeff_scalePoly
import Theorems.hex_25.hex_56.Thm_GlobalTheory_SecJet_sum_topMon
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
open GlobalTheory GlobalTheory.SecJet
variable {R : Type} [CommRing R]
namespace GlobalTheory.SecJet
theorem _root_.solution (a : R) (k : ℕ) (e : EpsAlg R k) : topCoeff R k (scaleA a k e) = a ^ k * topCoeff R k e := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective e
  rw [scaleA_mk, topCoeff_mk, topCoeff_mk, coeff_scalePoly, sum_topMon]
end GlobalTheory.SecJet
