-- Prove2me | solution 1 for Gp91.GlobalTheory.besPhInt_bilin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T14:35:19.887515+00:00
-- url     : https://prove2.me/submissions/c007d923-df6d-4bf4-b67a-456f4fcefb6c

import Mathlib
import Definitions.hex_d0.hex_c0.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_Imports
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_6a.hex_ba.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_BesselFormalDegreeIdentityStatement
import Definitions.hex_ad.hex_69.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_BesselSubgroupParameterMeasurePreservingImports
import Definitions.hex_68.hex_01.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_BesselCharacterUnipotentRadicalPropertiesImports
import Definitions.hex_7e.hex_33.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_IsHaarOnIffGroupsUnitaryUnipotentImports
import Definitions.hex_c2.hex_ad.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_DiscreteSeriesUnitarySmoothBasic
import Definitions.hex_96.hex_7d.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_IsDSOfIsDG
import Definitions.hex_32.hex_c4.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_BesselFormalDegreePairing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace GlobalTheory
end GlobalTheory
open GlobalTheory
namespace Gp91
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
namespace GlobalTheory
private theorem hsInner_add_left_theta_bessel_isometries {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
    [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq] (A A' C : Wq →L[ℂ] Wp) :
    B.hsInner (A + A') C = B.hsInner A C + B.hsInner A' C := by
  unfold Formalism.FourierDecayAlt.B.hsInner
  rw [← inner_add_right]
  congr 1
private theorem hsInner_smul_lemma_2 {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
    [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq] (c : ℂ) (A C : Wq →L[ℂ] Wp) :
    B.hsInner (c • A) C = c * B.hsInner A C := by
  unfold Formalism.FourierDecayAlt.B.hsInner
  rw [← inner_smul_right]
  congr 1
end GlobalTheory
end Gp91
end

set_option autoImplicit false
open GlobalTheory
open Gp91
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open Gp91.GlobalTheory
namespace Gp91.GlobalTheory
theorem _root_.solution {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
    [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq] (X X' : Wq →L[ℂ] Wp) :
    ∃ T : (Wp →L[ℂ] Wp) →L[ℂ] (Wq →L[ℂ] Wq) →L[ℂ] ℂ, ∀ P Q, T P Q = B.hsInner (P.comp (X.comp Q)) X' := by
  let f : (Wp →L[ℂ] Wp) →ₗ[ℂ] (Wq →L[ℂ] Wq) →ₗ[ℂ] ℂ :=
    LinearMap.mk₂ ℂ (fun P Q => B.hsInner (P.comp (X.comp Q)) X')
      (fun P₁ P₂ Q => by rw [ContinuousLinearMap.add_comp, hsInner_add_left_theta_bessel_isometries])
      (fun c P Q => by rw [ContinuousLinearMap.smul_comp, hsInner_smul_lemma_2, smul_eq_mul])
      (fun P Q₁ Q₂ => by
        rw [ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_add, hsInner_add_left_theta_bessel_isometries])
      (fun c P Q => by
        rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_smul, hsInner_smul_lemma_2,
          smul_eq_mul])
  let g : (Wp →L[ℂ] Wp) →ₗ[ℂ] (Wq →L[ℂ] Wq) →L[ℂ] ℂ :=
    (LinearMap.toContinuousLinearMap : ((Wq →L[ℂ] Wq) →ₗ[ℂ] ℂ) ≃ₗ[ℂ] _).toLinearMap ∘ₗ f
  exact ⟨LinearMap.toContinuousLinearMap g, fun P Q => rfl⟩
end Gp91.GlobalTheory
