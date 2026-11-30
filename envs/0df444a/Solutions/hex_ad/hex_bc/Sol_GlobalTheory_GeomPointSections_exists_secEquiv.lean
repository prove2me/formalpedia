-- Prove2me | solution 1 for GlobalTheory.GeomPointSections.exists_secEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T09:58:55.432216+00:00
-- url     : https://prove2.me/submissions/19456d3f-4d38-4926-8560-29143b1815c1

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_b7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecMInvariantEqBotOrUnivAtGeometricPoint
import Theorems.hex_ec.hex_fa.Thm_GlobalTheory_GeomPointSections_exists_sec_down
import Theorems.hex_4c.hex_ce.Thm_GlobalTheory_GeomPointSections_PullRel_unique_left
import Theorems.hex_9e.hex_ea.Thm_GlobalTheory_GeomPointSections_PullRel_unique_right
import Theorems.hex_c6.hex_6e.Thm_GlobalTheory_GeomPointSections_PullRel_add
import Theorems.hex_07.hex_92.Thm_GlobalTheory_GeomPointSections_PullRel_smul
import Theorems.hex_99.hex_f7.Thm_GlobalTheory_GeomPointSections_exists_pullRel_up
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor TopologicalSpace
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.GeomPointSections
variable {S S' : Scheme.{0}} {A : Over S} {A' : Over S'} [GrpObj A] [GrpObj A'] {L : LB A.left} {L' : LB A'.left}
  {g : A'.left ⟶ A.left} {w : LB.Iso L' (L.pull g)} {T : Over S} {T' : Over S'}
  {h : (T' ⊗ A').left ⟶ (T ⊗ A).left} {k : (T ⊗ A).left ⟶ (T' ⊗ A').left}
namespace GlobalTheory.GeomPointSections
theorem _root_.solution (hw : PGen w) (hL : L.IsLB) (hL' : L'.IsLB) (hk : k ≫ h = 𝟙 _) (hk' : h ≫ k = 𝟙 _)
    (hs : (snd T' A').left ≫ g = h ≫ (snd T A).left) (σ : Γ(T'.left, ⊤) → Γ(T.left, ⊤))
    (hσ : ∀ c, h.appTop.hom ((fst T A).left.appTop.hom (σ c)) = (fst T' A').left.appTop.hom c) (n : ℤ) :
    ∃ E : SecM A' L' n T' ≃+ SecM A L n T, (∀ c x, E (c • x) = σ c • E x) ∧
      ∀ x, PullRel w (fun _ : Fin 1 => (snd T' A').left) (fun _ => (snd T A).left) (fun _ => n) h (E x).1 x.1 := by
  have up : ∀ x : SecM A' L' n T', ∃ y : SecM A L n T,
      PullRel w (fun _ : Fin 1 => (snd T' A').left) (fun _ => (snd T A).left) (fun _ => n) h y.1 x.1 := fun x => by
    obtain ⟨s, hs⟩ := exists_pullRel_up hw hL hL' (φ' := fun _ : Fin 1 => (snd T' A').left)
      (φ := fun _ => (snd T A).left) (ε := fun _ => n) hk hk' (fun _ => hs) (SecM.toSec A' x)
    exact ⟨SecM.ofSec A s, hs⟩
  choose E hE using up
  have hadd : ∀ x y, E (x + y) = E x + E y := fun x y =>
    Subtype.ext ((hE (x + y)).unique_left hL' hk ((hE x).add (hE y)))
  have hbij : Function.Bijective (AddMonoidHom.mk' E hadd) := by
    refine ⟨fun x y e => Subtype.ext ((hE x).unique_right hL ?_), fun y => ?_⟩
    · have e' : E x = E y := e
      rw [e']; exact hE y
    · obtain ⟨s, hs⟩ := exists_sec_down hw hL hL' (φ' := fun _ : Fin 1 => (snd T' A').left)
        (φ := fun _ => (snd T A).left) (ε := fun _ => n) h (fun _ => hs) (SecM.toSec A y)
      exact ⟨SecM.ofSec A' s, Subtype.ext ((hE _).unique_left hL' hk hs)⟩
  exact ⟨AddEquiv.ofBijective _ hbij, fun c x =>
    Subtype.ext ((hE (c • x)).unique_left hL' hk ((hE x).smul _ _ (hσ c))), hE⟩
end GlobalTheory.GeomPointSections
