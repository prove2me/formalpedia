-- Prove2me | solution 1 for GlobalTheory.CoefDuty.Take.isChoice_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T02:36:02.289427+00:00
-- url     : https://prove2.me/submissions/88c43b34-d1ee-4845-a156-5497b37b3b8e

import Mathlib
import Definitions.hex_99.hex_56.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWildInertiaCyclotomicElement
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_88.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemisimpleOfInjective
import Definitions.hex_68.hex_ff.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverStd
import Definitions.hex_d2.hex_43.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LocalisationCoefficientExtensionIsWildInertiaCyc
import Definitions.hex_ca.hex_eb.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SSAscent
import Definitions.hex_33.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCoefRingTakenOfLocalisationCoefficientExte
import Theorems.hex_f1.hex_f8.Thm_GlobalTheory_CoefDuty_Take_inRing_pull
import Theorems.hex_b1.hex_7f.Thm_GlobalTheory_CoefDuty_Take_inCongruenceModule_pull_equivPoints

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
omit [IsLocalRing A]
namespace GlobalTheory.CoefDuty.Take
theorem _root_.solution {T : Subalgebra A (X₀ → A)}
    {rep : X₀ → (Γ₀ →* GL (Fin n) A)} {ρ : X₀ → (Γ₀ →* GL (Fin r) A)} {χ : ℕ → (Γ₀ →* Aˣ)} {π : X₁} {g : Γ₁} {L : ℕ}
    {eB e1 X0 : X₀ → Matrix (Fin n) (Fin n) A} (h : IsChoice t T rep ρ χ (e π) (γ g) L eB e1 X0) :
    IsChoice t (pullT e T) (pullR e γ rep) (pullR e γ ρ) (fun c => (χ c).comp γ.toMonoidHom) π g L
      (fun x => eB (e x)) (fun x => e1 (e x)) (fun x => X0 (e x)) := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, ⟨d, hd, hd'⟩, ⟨ϖ, s, hϖ, hs, hX⟩, h9⟩ := h
  refine ⟨⟨inRing_pull e γ h1, inRing_pull e γ h2, funext fun x => congrFun h3 (e x), funext fun x => congrFun h4 (e x),
    funext fun x => congrFun h5 (e x), funext fun x => congrFun h6 (e x)⟩, ⟨d, fun g => hd (γ g), hd'⟩,
    ⟨ϖ, fun x => s (e x), hϖ, inCongruenceModule_pull_equivPoints e γ hs, funext fun x => congrFun hX (e x)⟩, fun x => h9 (e x)⟩
end GlobalTheory.CoefDuty.Take
