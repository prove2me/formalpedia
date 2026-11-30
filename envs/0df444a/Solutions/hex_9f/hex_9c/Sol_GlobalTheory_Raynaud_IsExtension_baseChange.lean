-- Prove2me | solution 1 for GlobalTheory.Raynaud.IsExtension.baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:17:47.846299+00:00
-- url     : https://prove2.me/submissions/1bead664-6168-4dc4-8323-a2ef75933f54

import Mathlib
import Definitions.hex_a8.hex_c9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ConstGen
import Definitions.hex_ed.hex_be.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThickTransComp
import Definitions.hex_b5.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SABBaseChangeSt
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_30.hex_65.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ESecCompOfIsGrpPullback
import Definitions.hex_28.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LocallyOfFinitePresentationDiagMap
import Definitions.hex_15.hex_fd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsAdditiveOfUniversal_4912411629687fdc
import Definitions.hex_3c.hex_04.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HenselianLocalRingOfIsAdicComplete_9ef685ba288a59a1
import Theorems.hex_99.hex_68.Thm_GlobalTheory_Raynaud_IsFormalIso_baseChange
import Theorems.hex_51.hex_20.Thm_GlobalTheory_UU_exists_tq_baseChange
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Raynaud
variable {R : Type} [CommRing R] (I : Ideal R)
variable {I}
namespace GlobalTheory.Raynaud
namespace IsExtension
theorem _root_.solution {G Gt : Over (Sp R)} [GrpObj G] [GrpObj Gt]
    {ψ : ∀ e : ℕ, (thickObj R I e G).left ⟶ Gt.left} (h : IsExtension I G Gt ψ)
    {R' : Type} [CommRing R'] {I' : Ideal R'} (φ : R →+* R') (hI : I ≤ I'.comap φ)
    {G' : Over (Sp R')} [GrpObj G'] {F : G'.left ⟶ G.left} (hF : IsGrpPullback G' G (spMap φ) F) :
    ∃ ψ', IsExtension I' G' ((Over.pullback (spMap φ)).obj Gt) ψ' ∧
      ∀ e (u : (thickObj R' I' e G').left ⟶ (thickObj R I e G).left),
        u ≫ pullback.fst G.hom (thick R I e) = pullback.fst G'.hom (thick R' I' e) ≫ F →
          ψ' e ≫ pullback.fst Gt.hom (spMap φ) = u ≫ ψ e := by
  obtain ⟨h₁, ⟨X, _, h₂, h₃, ⟨Q⟩⟩, h₄⟩ := h
  have hFt := isGrpPullback_pullback Gt (spMap φ)
  obtain ⟨ψ', h₅, h₆⟩ := h₄.baseChange φ hI hF hFt
  obtain ⟨Q', -⟩ := UU.exists_tq_baseChange _ _ _ X _ _ _ hFt Q
  exact ⟨ψ', ⟨IsSemiAbelian.pullback _ Gt h₁, ⟨X, inferInstance, h₂, h₃, ⟨Q'⟩⟩, h₅⟩, h₆⟩
end IsExtension
end GlobalTheory.Raynaud
