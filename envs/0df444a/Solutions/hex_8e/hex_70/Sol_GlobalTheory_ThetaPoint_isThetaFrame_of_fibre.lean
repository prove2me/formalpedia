-- Prove2me | solution 1 for GlobalTheory.ThetaPoint.isThetaFrame_of_fibre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:28:29.693829+00:00
-- url     : https://prove2.me/submissions/96d28e51-03ed-4ae5-8f45-6ff36f81c5f9

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_ef.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPolAVPullbackOfIsLocalRing
import Definitions.hex_15.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_UnitOnInjectiveOfCommRing
import Definitions.hex_12.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilIsGrpPullbackOfCommute
import Definitions.hex_98.hex_85.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueHalfChar
import Definitions.hex_09.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueThetaCharAtPoint
import Theorems.hex_70.hex_c5.Thm_GlobalTheory_ThetaPoint_top_le_pull_iff
import Theorems.hex_44.hex_48.Thm_P2M_GlobalTheory_ThetaPoint_valAt__pull_g_f477b3465bde
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_10.hex_f4.Thm_GlobalTheory_top_le_preimage_inf
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.ThetaPoint
open Matrix ReciprocityTheory.PTheta CanTh
variable {X Y : Scheme.{0}}
variable {g m : ℕ} {S : Scheme.{0}} {G : Over S} [GrpObj G] (L : RigLB G) (b₀ : Fin m → ℂ)
  (y : (Fin m → ℂ) → (Sp ℂ ⟶ S)) (e : (Fin m → ℂ) → (Fin g → ℂ) → (Sp ℂ ⟶ G.left))
  (θ : (Fin m → ℂ) → (Fin g → ℂ) → ℂ) (x : (Fin g → ℂ) → (Sp ℂ ⟶ pullback G.hom (y b₀)))
namespace GlobalTheory.ThetaPoint
theorem _root_.solution (h₁ : ∀ z, x z ≫ pullback.fst _ _ = e b₀ z) (h₂ : ∀ z, x z ≫ pullback.snd _ _ = 𝟙 _)
    {fr : (L.L.pull (pullback.fst G.hom (y b₀))).ι → (Fin g → ℂ) → ℂ} (hfr : IsHolFrame _ x fr)
    (hrig : ∀ j, ⊤ ≤ e b₀ 0 ⁻¹ᵁ L.L.U j → fr (fun _ => j) 0 =
      valAt' (y b₀) ((L.L.pull (eSec G)).U (fun _ => j)) (L.rig.s (fun _ => j)).val)
    (hs : IsSecFn _ x fr (θ b₀)) : IsThetaFrame L {b₀} y e θ := by
  have ch : ∀ j z, ⊤ ≤ e b₀ z ⁻¹ᵁ L.L.U j → ⊤ ≤ x z ⁻¹ᵁ (L.L.pull (pullback.fst G.hom (y b₀))).U (fun _ => j) :=
    fun j z hz => (top_le_pull_iff _ _ _ _).2 (by rwa [h₁])
  refine ⟨fun j bz => fr (fun _ => j) bz.2, fun j => ?_, ?_, ?_, ?_, ?_⟩
  · refine (hfr.1 fun _ => j).comp differentiable_snd.differentiableOn ?_
    rintro ⟨b, z⟩ ⟨rfl, hz⟩
    exact ch j z hz
  · rintro j b z rfl hz
    exact hfr.2.1 _ z (ch j z hz)
  · rintro j j' b z rfl hz
    obtain ⟨k, k'⟩ := (top_le_preimage_inf _ _ _).1 hz
    refine (hfr.2.2 _ (fun _ => j') z ((top_le_preimage_inf _ _ _).2 ⟨ch j z k, ch j' z k'⟩)).trans ?_
    rw [valAt'_pull_g _ _ _ _ _ (ch j z k) (ch j' z k'), h₁]
  · rintro j b rfl hz
    exact hrig j hz
  · rintro b rfl
    obtain ⟨s, hs⟩ := hs
    refine ⟨s, fun j z x' k₁ k₂ hz => ?_⟩
    obtain rfl : x' = x z := pullback.hom_ext (k₁.trans (h₁ z).symm) (k₂.trans (h₂ z).symm)
    exact hs _ z (ch j z hz)
end GlobalTheory.ThetaPoint
