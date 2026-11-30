-- Prove2me | solution 1 for BaseChangeColon.projIdeal_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:08:32.217131+00:00
-- url     : https://prove2.me/submissions/03f6c04c-7c5f-40a3-ab60-2b4ac067625f

import Mathlib
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_8b.hex_7b.Def_Development_WeilBound_CoreStatements_IdealCycleValues_ProjIdealIndependentOfBasis
import Theorems.hex_c3.hex_cc.Thm_BaseChangeColon_projIdeal_eq_ker
import Theorems.hex_d0.hex_7a.Thm_BaseChangeColon_projCoord_change

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR GlobalTheory.CompanionTheory.Ar.Num
open BaseChangeColon
variable {F : Type} [Field F] {Ω : Type} [Field Ω] [Algebra F Ω] {K : Type} {ι : K → Type}
  {N M : ℕ} {E : Type} [AddCommGroup E] [Module Ω E]
namespace BaseChangeColon
theorem _root_.solution (y : (Σ k, ι k) → Ω) (w w' : Module.Basis (Fin N) Ω E)
    (φ : Fin M → Module.Dual Ω E) {Φ : Type} [Field Φ] [Algebra Ω Φ] (t : Fin N → Φ)
    (ht : AlgebraicIndependent Ω t) : projIdeal F y w φ t ≤ projIdeal F y w' φ t := by
  have e : projIdeal F y w' φ t =
      projIdeal F y w φ (fun i => ∑ j, t j * algebraMap Ω Φ (w.repr (w' j) i)) := by
    unfold projIdeal
    rw [projCoord_change]
  rw [e, projIdeal_eq_ker, projIdeal_eq_ker]
  intro f hf
  rw [RingHom.mem_ker, RingHom.comp_apply] at hf ⊢
  have h0 : polyCone F y w φ f = 0 :=
    MvPolynomial.map_injective
      ((aeval t : MvPolynomial (Fin N) Ω →ₐ[Ω] Φ) : MvPolynomial (Fin N) Ω →+* Φ) ht
      (by rw [hf, map_zero])
  rw [h0, map_zero]
end BaseChangeColon
