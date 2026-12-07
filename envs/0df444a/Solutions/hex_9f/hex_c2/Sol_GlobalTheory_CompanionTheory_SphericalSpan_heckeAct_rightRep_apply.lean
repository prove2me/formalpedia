-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SphericalSpan.heckeAct_rightRep_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:46:04.372954+00:00
-- url     : https://prove2.me/submissions/a822f0c9-88a5-474e-8a1a-39c759fde403

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_09.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedWhittakerSphericalSpan

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open scoped NumberField.AdeleRing ValuativeRel
set_option maxSynthPendingDepth 1
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SphericalSpan
open GroundTheory.Automorphic.HeckeAlgebra GroundTheory.Automorphic.Spherical
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  (μ : Measure (GL (Fin n) F)) [μ.IsHaarMeasure]
namespace GlobalTheory.CompanionTheory.SphericalSpan
theorem _root_.solution {a : GL (Fin n) F → ℂ}
    (ha : a ∈ locallyConstantCompactSupport (GL (Fin n) F) ℂ ℂ) {f : GL (Fin n) F → ℂ}
    (hf : f ∈ smoothVectors (rightRep (GL (Fin n) F))) (g : GL (Fin n) F) :
    heckeAct μ (rightRep (GL (Fin n) F)) a f g = ∫ x, a x * f (g * x) ∂μ :=
  dual_heckeAct μ ha hf (LinearMap.proj g)
end GlobalTheory.CompanionTheory.SphericalSpan
