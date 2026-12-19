-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.R2.I.absM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T01:13:06.400737+00:00
-- url     : https://prove2.me/submissions/89c684d8-d8c8-485b-bd04-5d5a4d42b582

import Definitions.hex_e7.hex_dd.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_SpecialLinearCosets_GoodU
import Definitions.hex_47.hex_af.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_SpecialLinearCosets_ClosedEmbeddingVal
import Definitions.hex_11.hex_a8.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_SpecialLinearCosets_IndicatorMemSB
import Definitions.hex_d7.hex_d3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_SpecialLinearCosets_DetMulInv
import Definitions.hex_56.hex_9e.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_SpecialLinearCosets_IsClosedEmbeddingSlVal
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_93.hex_68.Thm_GlobalTheory_TracedComatrix_key
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_3f.hex_c1.Thm_UpperTheory_ConvolutionTheory_R2_I_absS
import Theorems.hex_75.hex_98.Thm_UpperTheory_ConvolutionTheory_R2_I_ext
import Theorems.hex_6a.hex_20.Thm_UpperTheory_ConvolutionTheory_R2_I_loc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published GroundTheory.Global GroundTheory.Automorphic.GJMatrix
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.R2.H UpperTheory.ConvolutionTheory.R2.I
open scoped Classical
namespace UpperTheory.ConvolutionTheory.R2.I
theorem _root_.solution :
    ∀ (F : Type) [Field F] [NumberField F] (v : P F) (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (GLv v) V), (∀ f, IsOpen {g | ρ g f = f}) →
      ∀ β : V →ₗ[ℂ] SB (M2 v) →ₗ[ℂ] ℂ,
      (∀ (g : SL v) f (a a' : SB (M2 v)), (∀ m, a'.1 m = a.1 (m * g.1)) → β (ρ (Matrix.SpecialLinearGroup.toGL g) f) a' = β f a) →
      (∀ f (s : Kv v) (a a' : SB (M2 v)), (∀ m, a'.1 m = ψl v (-(s * m.det)) * a.1 m) → β f a' = ψl v (-s) * β f a) →
      ∀ f (a : SB (M2 v)) (aa : GLv v → SB (M2 v)),
        (∀ x m, (aa x).1 m = a.1 ((x⁻¹).val * m * (dd x).val)) → (fun x => β (ρ (dd x) f) (aa x)) ∈ MC ρ := by
  intro F _ _ v V _ _ ρ hρ β hinv hψ f a aa haa
  have hsurj : Function.Surjective (resL v) := by
    intro c
    obtain ⟨b, hb⟩ := UpperTheory.ConvolutionTheory.R2.I.ext F v c
    exact ⟨b, Subtype.ext (funext hb)⟩
  obtain ⟨s, hs⟩ := (resL v).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hsurj)
  have hs' : ∀ c, resL v (s c) = c := fun c => LinearMap.congr_fun hs c
  have hdep : ∀ (h : V) (b : SB (M2 v)), β h (s (resL v b)) = β h b := by
    intro h b
    have hz : β h (s (resL v b) - b) = 0 := by
      refine UpperTheory.ConvolutionTheory.R2.I.loc F v (β h) (fun t a a' ha => hψ h t a a' ha) _ ?_
      intro m hm
      have h1 : (s (resL v b)).1 m = b.1 m :=
        congrArg (fun c : SB (SL v) => c.1 ⟨m, hm⟩) (hs' (resL v b))
      show (s (resL v b)).1 m - b.1 m = 0
      rw [h1, sub_self]
    rw [map_sub, sub_eq_zero] at hz
    exact hz
  have key := UpperTheory.ConvolutionTheory.R2.I.absS F v V ρ hρ (β.compl₂ s) ?_ f (resL v a)
    (fun x => resL v (aa x)) ?_
  · have hfun : (fun x => β (ρ (dd x) f) (aa x)) =
        fun x => (β.compl₂ s) (ρ (dd x) f) (resL v (aa x)) := by
      funext x
      rw [LinearMap.compl₂_apply, hdep]
    rw [hfun]
    exact key
  · intro g h c c' hc
    rw [LinearMap.compl₂_apply, LinearMap.compl₂_apply]
    have e : resL v (trM g (s c)) = c' := by
      apply Subtype.ext
      funext m
      have h1 : (s c).1 (m * g).1 = c.1 (m * g) :=
        congrArg (fun d : SB (SL v) => d.1 (m * g)) (hs' c)
      rw [hc m, ← h1]
      rfl
    rw [← e, hdep]
    exact hinv g h (s c) (trM g (s c)) (fun m => rfl)
  · intro x m m' hm
    show (aa x).1 m.1 = a.1 m'.1
    rw [haa, hm]
end UpperTheory.ConvolutionTheory.R2.I
