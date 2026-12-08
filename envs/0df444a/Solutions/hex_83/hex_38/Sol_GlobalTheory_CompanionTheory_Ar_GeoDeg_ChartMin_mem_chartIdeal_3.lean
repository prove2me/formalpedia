-- Prove2me | solution 3 for GlobalTheory.CompanionTheory.Ar.GeoDeg.ChartMin.mem_chartIdeal
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:10:12.782378+00:00
-- url     : https://prove2.me/submissions/24359e09-70d8-41ab-8472-acdc70379ba0

import Mathlib
import Definitions.hex_72.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeIsMaximalOfIsFractionRing
import Definitions.hex_35.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MultihomogPrimeMemDivisorSupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.FunctionField GroundTheory.Heights₂.Heights.Inter IsLocalRing GlobalTheory.CompanionTheory.Ar.GeoDeg
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.GeoDeg GlobalTheory.CompanionTheory.Ar.GeoDeg.ChartMin
open GroundTheory.Heights₂.Heights.Targets.CurveVerticalPointChart
variable {B : Type} [Fintype B] {J : B → Type} [∀ k, Fintype (J k)] {K : Type} [Field K]
theorem solution {w : (Σ k, J k) → K} {c : ∀ k, J k} {hc : ∀ k, w ⟨k, c k⟩ ≠ 0} {U : Ideal (MRing J)}
    {r : chartRingZ w c} : r ∈ chartIdeal w c hc U ↔ (r : K) ∈ chartPrime w c U := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold chartPrime; first | tauto | simp_all | grind | aesop)
