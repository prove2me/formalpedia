-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinSelberg.LiftLevel.lift_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:32:52.228489+00:00
-- url     : https://prove2.me/submissions/e43f721f-d1db-4aee-8cd7-73fcf9a71830

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_cd.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftLevelCharacter
import Theorems.hex_5a.hex_e1.Thm_GlobalTheory_CompanionTheory_RankinSelberg_LiftLevel_mem_Gamma0Level_of_places
import Theorems.hex_17.hex_fa.Thm_GlobalTheory_CompanionTheory_RankinSelberg_LiftLevel_exists_finEmb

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
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt)
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinSelberg GlobalTheory.CompanionTheory.RankinSelberg.LiftLevel
namespace GlobalTheory.CompanionTheory.RankinSelberg.LiftLevel
theorem _root_.solution {k N : ℕ} [NeZero N] {f : UpperHalfPlane → ℂ} {ω : HeckeCharacter ℚ} {φ : G2 → ℂ}
    (hL : Lift k N f ω φ) {h : G2} (hinf : ∀ w, infAt w h = 1)
    (hint : ∀ v : Pl, finAt v h ∈ integralGL (Qv v) 2)
    (hlev : ∀ v : Pl, ((N : Qv v))⁻¹ * finAt v h 1 0 ∈ 𝒪[Qv v])
    (D : Afˣ) (hD : ∀ v, ord (lf v D : Qv v) = 0)
    (hD' : ∀ v, pOf v ∣ N → (lf v D : Qv v) = finAt v h 1 1) (g : G2) :
    φ (g * h) = (ω.toIdele (IdeleGroup.ofFinite D) : ℂ) * φ g := by
  obtain ⟨u, rfl, hu⟩ := exists_finEmb h hinf
  refine hL.level u (mem_Gamma0Level_of_places N u (fun v => ?_) fun v => ?_) D hD (fun v hv => ?_) g
  · rw [hu v]; exact hint v
  · rw [hu v]; exact hlev v
  · rw [hu v]; exact hD' v hv
end GlobalTheory.CompanionTheory.RankinSelberg.LiftLevel
