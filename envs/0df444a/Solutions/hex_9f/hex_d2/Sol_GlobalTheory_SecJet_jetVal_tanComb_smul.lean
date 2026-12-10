-- Prove2me | solution 1 for GlobalTheory.SecJet.jetVal_tanComb_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T12:48:35.70828+00:00
-- url     : https://prove2.me/submissions/72884657-74f9-4282-bc24-ef1c62b035ef

import Mathlib
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_07.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetValueTangentCombinationSmul
import Theorems.hex_ba.hex_9b.Thm_GlobalTheory_SecJet_tanComb_smul
import Theorems.hex_97.hex_21.Thm_GlobalTheory_SecJet_epsPt_epsScale
import Theorems.hex_a1.hex_61.Thm_GlobalTheory_SecJet_valR_scaleO
import Theorems.hex_88.hex_36.Thm_GlobalTheory_SecJet_topCoeff_scaleA
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change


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
theorem _root_.solution : ∀ (R : Type) [CommRing R] (G : Over (Sp R)) [GrpObj G] (m : ℕ) (v : Fin m → (epsR R ⟶ G))
    (x : Fin m → R) (a : R) (k : ℕ) (U : G.left.Opens) (f : Γ(G.left, U)),
    jetVal (tanComb (a • x) v) k U f = a ^ k * jetVal (tanComb x v) k U f := by
  intro R _ G _ m v x a k U f
  rw [jetVal, jetVal, tanComb_smul, epsPt_epsScale]
  change topCoeff R k (valR (spMap ((scaleA a k : EpsAlg R k →ₐ[R] EpsAlg R k) : EpsAlg R k →+* EpsAlg R k) ≫
    (epsPt (tanComb x v) k).left) U f) = _
  rw [valR_scaleO, topCoeff_scaleA]
end GlobalTheory.SecJet
