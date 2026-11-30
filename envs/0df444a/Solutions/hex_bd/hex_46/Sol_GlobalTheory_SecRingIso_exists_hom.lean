-- Prove2me | solution 1 for GlobalTheory.SecRingIso.exists_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T16:22:17.226577+00:00
-- url     : https://prove2.me/submissions/0e3e6563-dd52-4888-bb21-0978053fb8d1

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_f6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SecExtendOfNonzeroLocus
import Definitions.hex_aa.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfSectionRingEquiv
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_6a.hex_c1.Thm_GlobalTheory_SecRingIso_Corresp_of_local
import Theorems.hex_13.hex_a5.Thm_GlobalTheory_SecRingIso_Corresp_unique
import Theorems.hex_74.hex_bd.Thm_GlobalTheory_SecRingIso_FnCorresp_unique
import Theorems.hex_26.hex_fd.Thm_GlobalTheory_SecRingIso_exists_local_hom
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.SecRingIso
open ReciprocityTheory.ChartRestriction.G.Geo.Tor LBGerm TopologicalSpace
variable {X X' Y Z : Scheme.{0}} {L : LB X} {L' : LB X'} {n m k : ℕ}
variable {θ : ∀ n : ℕ, 1 ≤ n → (H0 L' n ≃ H0 L n)} {φ φ₁ φ₂ : Z ⟶ X} {ψ : Z ⟶ X'}
variable {hn : 1 ≤ n} {s : H0 L' n}
namespace GlobalTheory.SecRingIso
theorem _root_.solution [CompactSpace X] [QuasiSeparatedSpace X] (hL : L.IsLB) (hM : PresMul θ)
    (hA : PresAdd θ) (hn : 1 ≤ n) {κ : Type} (s : κ → H0 L' n) (hc' : ⨆ i, nonzeroLocus (s i) = ⊤)
    (hc : ⨆ i, nonzeroLocus (θ n hn (s i)) = ⊤) (hs : ∀ i, IsAffineOpen (nonzeroLocus (θ n hn (s i)))) :
    ∃ Φ : X' ⟶ X, Corresp θ Φ (𝟙 X') := by
  choose φ hφ using fun i => exists_local_hom hL hM hA hn (s i) (hs i)
  let 𝒰 := X'.openCoverOfIsOpenCover (fun i => nonzeroLocus (s i)) hc'
  have hcomp : ∀ i j : κ, pullback.fst (nonzeroLocus (s i)).ι (nonzeroLocus (s j)).ι ≫ φ i =
      pullback.snd _ _ ≫ φ j := fun i j =>
    ((hφ i).comp _).unique hL (by rw [pullback.condition]; exact (hφ j).comp _) hn _ hc hs
  have hΦ : ∀ i : κ, (nonzeroLocus (s i)).ι ≫ 𝒰.glueMorphisms φ hcomp = φ i := fun i => 𝒰.ι_glueMorphisms φ hcomp i
  refine ⟨𝒰.glueMorphisms φ hcomp, Corresp.of_local fun x => ?_⟩
  obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hc'.ge (Set.mem_univ x))
  exact ⟨_, hi, by rw [hΦ, Category.comp_id]; exact hφ i⟩
end GlobalTheory.SecRingIso
