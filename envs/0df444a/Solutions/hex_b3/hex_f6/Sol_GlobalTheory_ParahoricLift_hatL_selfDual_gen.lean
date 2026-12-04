-- Prove2me | solution 1 for GlobalTheory.ParahoricLift.hatL_selfDual_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:44:30.726183+00:00
-- url     : https://prove2.me/submissions/cb8f463c-4f57-44c0-b54f-a1796f8de508

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_a4.hex_7f.Def_Formalism_LocalToGlobal_IndefiniteReal_OrthogonalComplementCharacterisation
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_a5.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAdelicUnitarySplitPlaceComponent
import Definitions.hex_bd.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemHyperspecialOfSplitPlaceStabilizer
import Definitions.hex_cf.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricLevelLiftsExist
import Theorems.hex_c9.hex_4a.Thm_GlobalTheory_ParahoricLift_hform_add_left
import Theorems.hex_1f.hex_5a.Thm_GlobalTheory_ParahoricLift_hform_zero_left
import Theorems.hex_2d.hex_df.Thm_GlobalTheory_ParahoricLift_swp_hermA
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_88.hex_39.Thm_GlobalTheory_AdLat_hat_selfDual
import Theorems.hex_ea.hex_29.Thm_GlobalTheory_LevSplit_latHat_iff
import Theorems.hex_53.hex_71.Thm_GlobalTheory_LevSplit_swp_bij
import Theorems.hex_a7.hex_ec.Thm_GlobalTheory_SplitStab_hform_smul_left


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR
open scoped TensorProduct InnerProductSpace Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ParahoricLift
open GlobalTheory.LevSplit
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
namespace GlobalTheory.ParahoricLift
theorem _root_.solution (c : E ≃ₐ[F] E) (σ : E →ₐ[F] E) (hσ : ∀ x, σ x = c x) (J : Matrix (Fin n) (Fin n) E)
    (Λ : Submodule (𝓞 E) (Fin n → E)) (hfg : Λ.FG) (hspan : Submodule.span E (Λ : Set (Fin n → E)) = ⊤)
    (hcc : ∀ x, c (c x) = x) (hG : ∀ a b, c (Jᵀ a b) = Jᵀ b a) (hdet : Jᵀ.det ≠ 0)
    (hL : ∀ v : Fin n → E, (∀ y ∈ Λ, (∑ a, ∑ b, v a * Jᵀ a b * c (y b)) ∈
      (1 : FractionalIdeal (nonZeroDivisors (𝓞 E)) E)) ↔ v ∈ Λ)
    (hint : ∀ s ∈ Formalism.L2.Herm.intAf F E, Formalism.UG.sigR σ (Formalism.L2.Herm.Af F) s ∈ Formalism.L2.Herm.intAf F E)
    (hI : ∀ z, z ∈ GlobalTheory.AdLat.hat1 F ((1 : FractionalIdeal (nonZeroDivisors (𝓞 E)) E) : Set E) ↔
      swp F E z ∈ Formalism.L2.Herm.intAf F E) : HatSelfDual σ J Λ := by
  intro y
  choose y' hy' using fun i => (swp_bij (F := F) (E := E)).2 (y i)
  obtain rfl : y = fun i => swp F E (y' i) := funext fun i => (hy' i).symm
  have key := GlobalTheory.AdLat.hat_selfDual F E n Λ c Jᵀ 1 hfg hspan hcc hG hdet one_ne_zero hL y'
  have k2 : (∀ x ∈ Λ, Formalism.UG.hform (Formalism.UG.sigR σ (Formalism.L2.Herm.Af F))
      (J.map (Formalism.UG.inclE (F := F) (Formalism.L2.Herm.Af F)))
        (fun i => Formalism.UG.inclE (F := F) (Formalism.L2.Herm.Af F) (x i)) (fun i => swp F E (y' i)) ∈
          Formalism.L2.Herm.intAf F E) ↔ (fun i => swp F E (y' i)) ∈ Formalism.L2.Herm.hatL (F := F) Λ := by
    refine Iff.trans ?_ (key.trans (latHat_iff Λ y'))
    refine forall₂_congr fun x _ => ?_
    rw [hI, swp_hermA c σ hσ]
  constructor
  · intro hy z hz
    refine Submodule.span_induction (p := fun z _ => Formalism.UG.hform (Formalism.UG.sigR σ (Formalism.L2.Herm.Af F))
        (J.map (Formalism.UG.inclE (F := F) (Formalism.L2.Herm.Af F))) z (fun i => swp F E (y' i)) ∈
          Formalism.L2.Herm.intAf F E) ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨x, hx, rfl⟩
      exact k2.2 hy x hx
    · rw [hform_zero_left]; exact zero_mem _
    · intro a b _ _ ha hb
      rw [hform_add_left]; exact add_mem ha hb
    · intro s a _ ha
      have := GlobalTheory.SplitStab.hform_smul_left (Formalism.UG.sigR σ (Formalism.L2.Herm.Af F))
        (J.map (Formalism.UG.inclE (F := F) (Formalism.L2.Herm.Af F))) s.1 a (fun i => swp F E (y' i))
      have e : s • a = fun i => s.1 * a i := rfl
      rw [e, this]
      exact mul_mem (hint _ s.2) ha
  · intro h
    exact k2.1 fun x hx => h _ (Submodule.subset_span ⟨x, hx, rfl⟩)
end GlobalTheory.ParahoricLift
