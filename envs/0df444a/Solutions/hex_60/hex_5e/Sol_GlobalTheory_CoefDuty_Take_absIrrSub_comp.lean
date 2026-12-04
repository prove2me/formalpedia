-- Prove2me | solution 1 for GlobalTheory.CoefDuty.Take.absIrrSub_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T02:35:59.283229+00:00
-- url     : https://prove2.me/submissions/e25741b8-5f01-4b65-8aac-93f343142af4

import Mathlib
import Definitions.hex_99.hex_56.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWildInertiaCyclotomicElement
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_88.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemisimpleOfInjective
import Definitions.hex_68.hex_ff.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverStd
import Definitions.hex_d2.hex_43.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LocalisationCoefficientExtensionIsWildInertiaCyc
import Definitions.hex_ca.hex_eb.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SSAscent
import Definitions.hex_33.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCoefRingTakenOfLocalisationCoefficientExte
import Theorems.hex_ab.hex_82.Thm_GlobalTheory_CoefDuty_Take_mapRep_comp
import Theorems.hex_aa.hex_e5.Thm_GlobalTheory_CoefDuty_Take_isIrrSub_comp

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
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
namespace GlobalTheory.CoefDuty.Take
theorem _root_.solution {a : ℕ} {ρ : Γ₀ →* GL (Fin a) K} {W : Submodule K (Fin a → K)} (h : AbsIrrSub ρ W) :
    AbsIrrSub (ρ.comp γ.toMonoidHom) W := by
  unfold AbsIrrSub at h ⊢
  rw [mapRep_comp]
  exact isIrrSub_comp γ h
end GlobalTheory.CoefDuty.Take
