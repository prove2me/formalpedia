-- Prove2me | solution 1 for GlobalTheory.SepPoints.meetsFibres_transl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T04:13:35.036081+00:00
-- url     : https://prove2.me/submissions/81fa8f9e-dd66-4d83-8adf-b30e06b996ca

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_09.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_SectionArithmetic
import Definitions.hex_46.hex_90.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIsoOfIsClosedImmersionOfThickenings
import Definitions.hex_87.hex_14.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueSecEqMulGen
import Definitions.hex_56.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfMemChart
import Definitions.hex_8f.hex_43.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfAssociated
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1.SectionArithmetic TopologicalSpace
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.SepPoints
variable {S : Scheme.{0}} {G : Over S} [GrpObj G] [IsCommMonObj G] {L : LB G.left}
variable {B : Over S} (θ : LB.Sec (LB.LinComb L (fun _ : Fin 1 => (snd B G).left) (fun _ => 1)))
namespace GlobalTheory.SepPoints
theorem _root_.solution {D : (B ⊗ G).left.Opens} (hD : MeetsFibres (fst B G).left D) {T : Over S}
    (v : T ⟶ B) (e : T ⟶ G) (f : G ⟶ G) [Surjective f.left] :
    MeetsFibres (fst T G).left
      ((lift (fst T G ≫ v) ((fst T G ≫ e) * (snd T G ≫ f))).left ⁻¹ᵁ D) := by
  intro p
  obtain ⟨d, hd, hdp⟩ := hD (v.left p)
  have pb : IsPullback (fst T G).left (v ▷ G).left v.left (fst B G).left := by
    refine (IsPullback.of_right (h₁₁ := (v ▷ G).left) (v₁₁ := pullback.fst T.hom G.hom)
      (h₂₁ := v.left) (v₁₂ := pullback.fst B.hom G.hom) ?_ (Over.whiskerRight_left_fst v)
      (IsPullback.of_hasPullback B.hom G.hom).flip).flip
    rw [Over.whiskerRight_left_snd, Over.w]
    exact (IsPullback.of_hasPullback T.hom G.hom).flip
  obtain ⟨z₁, hz₁, hz₁'⟩ := Scheme.exists_preimage_of_isPullback pb p d hdp.symm
  let τ : T ⊗ G ⟶ T ⊗ G := lift (fst T G) ((fst T G ≫ e⁻¹) * snd T G)
  obtain ⟨g, hg⟩ := f.left.surjective ((τ ≫ snd T G).left z₁)
  have pb' : IsPullback (snd T G).left (T ◁ f).left f.left (snd T G).left := by
    refine (IsPullback.of_right (h₁₁ := (T ◁ f).left) (v₁₁ := pullback.snd T.hom G.hom)
      (h₂₁ := f.left) (v₁₂ := pullback.snd T.hom G.hom) ?_ (Over.whiskerLeft_left_snd f)
      (IsPullback.of_hasPullback T.hom G.hom)).flip
    rw [Over.whiskerLeft_left_fst, Over.w]
    exact IsPullback.of_hasPullback T.hom G.hom
  obtain ⟨z, -, hz⟩ := Scheme.exists_preimage_of_isPullback pb' g (τ.left z₁) hg
  let σ : T ⊗ G ⟶ T ⊗ G := lift (fst T G) ((fst T G ≫ e) * snd T G)
  have h₁ : τ ≫ σ = 𝟙 _ := by
    ext
    · simp [τ, σ]
    · simp [τ, σ, MonObj.comp_mul, GrpObj.comp_inv]
  have h₂ : lift (fst T G ≫ v) ((fst T G ≫ e) * (snd T G ≫ f)) = T ◁ f ≫ σ ≫ v ▷ G := by
    ext
    · simp [σ]
    · simp [σ, MonObj.comp_mul]
  refine ⟨z, ?_, ?_⟩
  · rw [h₂]
    show (v ▷ G).left (σ.left ((T ◁ f).left z)) ∈ D
    rw [hz, show σ.left (τ.left z₁) = z₁ from congrArg (fun q => q.left z₁) h₁, hz₁']
    exact hd
  · have h₃ : (fst T G).left z = (fst T G).left ((T ◁ f).left z) :=
      congrArg (fun q => q.left z) (whiskerLeft_fst T f).symm
    have h₄ : (fst T G).left (τ.left z₁) = (fst T G).left z₁ :=
      congrArg (fun q : T ⊗ G ⟶ T => q.left z₁) (lift_fst _ _)
    rw [h₃, hz, h₄, hz₁]
end GlobalTheory.SepPoints
