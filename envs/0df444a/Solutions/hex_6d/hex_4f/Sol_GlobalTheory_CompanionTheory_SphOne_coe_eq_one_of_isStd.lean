-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SphOne.coe_eq_one_of_isStd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:46:25.25651+00:00
-- url     : https://prove2.me/submissions/46d813ae-6424-4e9a-b942-7f003956a675

import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_89.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GlobalRankinSelbergBasicFacts
import Definitions.hex_e0.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SphericalFirst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SphOne
namespace GlobalTheory.CompanionTheory.SphOne
theorem _root_.solution {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {ψ : AddChar F Circle} (hψ : IsStd ψ) :
    ∀ x ∈ 𝒪[F], (Circle.coeHom.compAddChar ψ) x = 1 := by
  intro x hx
  have h := isTrivialOn_addCharConductor hψ.1 hψ.2.1
  rw [hψ.2.2] at h
  have h1 : ψ x = 1 := h x (mem_valBall_zero_iff.2 hx)
  show ((ψ x : Circle) : ℂ) = 1
  rw [h1, Circle.coe_one]
end GlobalTheory.CompanionTheory.SphOne
