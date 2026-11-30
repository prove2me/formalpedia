-- Prove2me | solution 1 for GlobalTheory.FramePull.basis_down
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T15:33:07.542581+00:00
-- url     : https://prove2.me/submissions/fb139c5d-c7d8-4c66-a4bc-dca3a0d1e0e8

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LinearIndependentOfIsExtension
import Definitions.hex_b1.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SectionFramesMoveToCoverAndRingExtension
import Theorems.hex_c6.hex_e3.Thm_GlobalTheory_FramePull_lin_iff
import Theorems.hex_be.hex_ef.Thm_GlobalTheory_FramePull_exists_thr_up
import Theorems.hex_24.hex_69.Thm_GlobalTheory_FramePull_lin_at_iff
import Theorems.hex_e1.hex_1c.Thm_GlobalTheory_FramePull_prod_ext
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.LN
noncomputable section
open GlobalTheory GlobalTheory.FramePull
open GlobalTheory.ConstFam
variable {S Z : Scheme.{0}} {G₀ : Over S} {G : Over Z} {L₀ : LB G₀.left} {L : LB G.left} {F : G.left ⟶ G₀.left}
  {π : Z ⟶ S} {N : ℕ}
variable {w : LB.Iso L (L₀.pull F)}
namespace GlobalTheory.FramePull
theorem _root_.solution (hF : IsPullback F G.hom G₀.hom π) (hw : w.IsGen) (hL₀ : L₀.IsLB) (hL : L.IsLB) {V : Scheme.{0}}
    (χ : V ⟶ Z) {Φ : (Over.mk χ ⊗ G).left ⟶ (Over.mk (χ ≫ π) ⊗ G₀).left}
    (a₁ : Φ ≫ (fst (Over.mk (χ ≫ π)) G₀).left = (fst (Over.mk χ) G).left)
    (a₂ : Φ ≫ (snd (Over.mk (χ ≫ π)) G₀).left = (snd (Over.mk χ) G).left ≫ F) {n : ℕ}
    {b : Fin n → LB.Sec (LPow G L (N : ℤ) (Over.mk χ))} {b₀ : Fin n → LB.Sec (LPow G₀ L₀ (N : ℤ) (Over.mk (χ ≫ π)))}
    (hb : ∀ i, TransportedAlt w Φ (b i) (b₀ i)) (H : BasisAlong G₀ L₀ N (𝟙 _) b₀) : BasisAlong G L N (𝟙 _) b := by
  have w₀ : (snd (Over.mk (χ ≫ π)) G₀).left ≫ G₀.hom = ((fst (Over.mk (χ ≫ π)) G₀).left ≫ χ) ≫ π := by
    rw [Category.assoc]; exact pullback.condition.symm
  obtain ⟨Ψ, c₁, c₂⟩ : ∃ Ψ : (Over.mk (χ ≫ π) ⊗ G₀).left ⟶ (Over.mk χ ⊗ G).left,
      Ψ ≫ (fst (Over.mk χ) G).left = (fst (Over.mk (χ ≫ π)) G₀).left ∧
      Ψ ≫ (snd (Over.mk χ) G).left = hF.lift _ _ w₀ :=
    ⟨pullback.lift (fst (Over.mk (χ ≫ π)) G₀).left (hF.lift _ _ w₀) (hF.lift_snd _ _ w₀).symm,
      pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  have c₃ : Ψ ≫ (snd (Over.mk χ) G).left ≫ F = (snd (Over.mk (χ ≫ π)) G₀).left := by
    rw [reassoc_of% c₂, hF.lift_fst]
  have i₁ : Ψ ≫ Φ = 𝟙 _ := prod_ext (by rw [Category.assoc, a₁, c₁, Category.id_comp])
    (by rw [Category.assoc, a₂, c₃, Category.id_comp])
  have i₂ : Φ ≫ Ψ = 𝟙 _ := prod_ext (by rw [Category.assoc, c₁, a₁, Category.id_comp]) (by
    rw [Category.id_comp]
    apply hF.hom_ext
    · rw [Category.assoc, Category.assoc, c₃, a₂]
    · rw [Category.assoc, Category.assoc, reassoc_of% c₂, hF.lift_snd, reassoc_of% a₁]
      exact pullback.condition)
  have hc : Φ ≫ (𝟙 (Over.mk (χ ≫ π)) ▷ G₀).left = (𝟙 (Over.mk χ) ▷ G).left ≫ Φ := by
    rw [id_whiskerRight, id_whiskerRight, Over.id_left, Over.id_left, Category.comp_id, Category.id_comp]
  intro s
  obtain ⟨s₀, hs⟩ := exists_thr_up hw hL₀ hL c₃ i₂ s
  refine (existsUnique_congr fun c => ?_).1 (H s₀)
  rw [lin_iff, lin_iff]
  constructor
  · intro H W r z J hJ
    obtain ⟨J₀, hJ₀⟩ := exists_good' hL₀ z
    have := H W (r ≫ Φ) z J₀ hJ₀
    rw [Category.assoc r Φ (fst (Over.mk (χ ≫ π)) G₀).left, a₁] at this
    exact (lin_at_iff hc hb hs r z hJ₀ hJ _).1 this
  · intro H W r z J₀ hJ₀
    obtain ⟨J, hJ⟩ := exists_good' hL z
    have := (lin_at_iff hc hb hs (r ≫ Ψ) z hJ₀ hJ _).2 (H W (r ≫ Ψ) z J hJ)
    rw [Category.assoc r Ψ Φ, i₁, Category.comp_id, Category.assoc r Ψ, c₁] at this
    exact this
end GlobalTheory.FramePull
