-- Prove2me | solution 1 for GlobalTheory.T.tangent_combination_vector_over
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T06:08:41.069108+00:00
-- url     : https://prove2.me/submissions/8435a9c0-1562-4148-b6b7-5c2e739f8593

import Mathlib
import Definitions.hex_05.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentCombinationVectorOver
import Mathlib
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_ad.hex_15.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmCurveBaseChangeComp
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
import Definitions.hex_43.hex_97.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HolomorphicUniformizationTangentUnimodularRiemann
import Definitions.hex_0f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaUniformisationComplexAbelianVariety
import Definitions.hex_67.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentCombinationVectorOverStatement
import Theorems.hex_c1.hex_f7.Thm_GlobalTheory_SecJet_isVecOver_isDiff_tanComb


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] (P : Out.PolAV (Sp R)) (Q : Out.PolAV (Sp ℂ)) (σ : R →+* ℂ) (ψσ : Q.A.left ⟶ P.A.left) (m : ℕ) (v : Fin m → (epsR R ⟶ P.A)) (v₁ : Fin m → (epsR ℂ ⟶ Q.A)) (x : Fin m → R) (g : ℕ) (u : HolUnif Q.A Q.L g) (W : Fin m → Fin g → ℂ), GlobalTheory.IsPolFibre σ P Q ψσ → (∀ k, IsTangent (v k)) → (∀ k, GlobalTheory.IsVecOver σ ψσ (v k) (v₁ k)) → (∀ k, u.IsDiff (W k) (v₁ k)) → GlobalTheory.IsVecOver σ ψσ (GlobalTheory.SecJet.tanComb x v) (GlobalTheory.SecJet.tanComb (fun k => σ (x k)) v₁) ∧ u.IsDiff (∑ k, σ (x k) • W k) (GlobalTheory.SecJet.tanComb (fun k => σ (x k)) v₁) := by
  first | exact @GlobalTheory.SecJet.isVecOver_isDiff_tanComb | exact GlobalTheory.SecJet.isVecOver_isDiff_tanComb | (intros; apply GlobalTheory.SecJet.isVecOver_isDiff_tanComb <;> assumption)
end _root_.GlobalTheory.T
