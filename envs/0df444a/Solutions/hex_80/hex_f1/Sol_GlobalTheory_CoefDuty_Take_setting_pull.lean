-- Prove2me | solution 1 for GlobalTheory.CoefDuty.Take.setting_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T02:45:58.039059+00:00
-- url     : https://prove2.me/submissions/ec19503f-ed0e-450b-bd00-197a8026de14

import Mathlib
import Definitions.hex_99.hex_56.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWildInertiaCyclotomicElement
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_88.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemisimpleOfInjective
import Definitions.hex_68.hex_ff.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverStd
import Definitions.hex_d2.hex_43.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LocalisationCoefficientExtensionIsWildInertiaCyc
import Definitions.hex_ca.hex_eb.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SSAscent
import Definitions.hex_33.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCoefRingTakenOfLocalisationCoefficientExte
import Theorems.hex_ca.hex_bb.Thm_GlobalTheory_CoefDuty_Take_pull_mem
import Theorems.hex_ab.hex_82.Thm_GlobalTheory_CoefDuty_Take_mapRep_comp
import Theorems.hex_56.hex_9e.Thm_GlobalTheory_CoefDuty_Take_overK_comp
import Theorems.hex_2f.hex_41.Thm_GlobalTheory_CoefDuty_Take_isSS_comp
import Theorems.hex_f8.hex_bb.Thm_GlobalTheory_CoefDuty_Take_absIrrDistinct_comp
import Theorems.hex_60.hex_5e.Thm_GlobalTheory_CoefDuty_Take_absIrrSub_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial GlobalTheory.EtaJoin GlobalTheory.CoefDuty
noncomputable section
open GlobalTheory GlobalTheory.CoefDuty GlobalTheory.CoefDuty.Take
open GlobalTheory.IndefiniteRowSideFullHecke.CongruenceModuleMatrices
variable {Γ₀ Γ₁ : Type} [Group Γ₀] [Group Γ₁] {X₀ X₁ : Type} {A : Type} [CommRing A] {n r t : ℕ}
variable (e : X₁ ≃ X₀) (γ : Γ₁ ≃* Γ₀)
variable [IsDomain A] [IsLocalRing A]
namespace GlobalTheory.CoefDuty.Take
theorem _root_.solution {T : Subalgebra A (X₀ → A)} {Z₀ : Finset X₀} {Z₁ : Finset X₁} (hZ : ∀ x ∈ Z₁, e x ∈ Z₀)
    {rep : X₀ → (Γ₀ →* GL (Fin n) A)} {ρ : X₀ → (Γ₀ →* GL (Fin r) A)} {χ : ℕ → (Γ₀ →* Aˣ)}
    (h : HidaSetting t T Z₀ rep ρ χ) :
    HidaSetting t (pullT e T) Z₁ (pullR e γ rep) (pullR e γ ρ) (fun c => (χ c).comp γ.toMonoidHom) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨((pull A e).subalgebraMap T).toRingEquiv.isLocalRing, fun x y hxy => ?_, fun x => ?_,
    fun g d => pull_mem e (h4 (γ g) d), fun x => ?_, fun x y g => h6 (e x) (e y) (γ g),
    fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨f, hf, hne⟩ := h2 (e x) (e y) (e.injective.ne hxy)
    exact ⟨_, pull_mem e hf, hne⟩
  · rw [pullR, overK_comp]
    exact isSS_comp γ (h3 (e x))
  · rw [pullR, overK_comp]
    exact absIrrDistinct_comp γ (h5 (e x))
  · obtain ⟨d, hd⟩ := h7 _ (hZ x hx)
    exact ⟨d, fun g => hd (γ g)⟩
  · rw [pullR, mapRep_comp]
    exact absIrrSub_comp γ (h8 _ (hZ x hx))
end GlobalTheory.CoefDuty.Take
