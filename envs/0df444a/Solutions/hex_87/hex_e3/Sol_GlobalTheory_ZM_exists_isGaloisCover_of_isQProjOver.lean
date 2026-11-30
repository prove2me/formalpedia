-- Prove2me | solution 1 for GlobalTheory.ZM.exists_isGaloisCover_of_isQProjOver
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:48:24.846262+00:00
-- url     : https://prove2.me/submissions/21609366-df9b-482f-91a9-7d55fbf519df

import Mathlib
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_53.hex_9d.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_ExistsIsAffineOpenOfFiniteOpensProj
import Definitions.hex_af.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsGaloisCoverOfIsQProjOver
import Theorems.hex_f0.hex_4a.Thm_GlobalTheory_ZM_isSeparated_finiteType_of_isQProjOver
import Theorems.hex_2a.hex_8a.Thm_GlobalTheory_FiniteSubsetsInAffineOpens_of_isQProjOver
import Theorems.hex_ea.hex_eb.Thm_GlobalTheory_IsAffineQuotient_isSeparated
import Theorems.hex_dd.hex_7b.Thm_GlobalTheory_IsAffineQuotient_locallyOfFiniteType
import Theorems.hex_c3.hex_20.Thm_GlobalTheory_IsAffineQuotient_quasiCompact
import Theorems.hex_8b.hex_c6.Thm_GlobalTheory_IsFreeAction_of_isAlgClosed
import Theorems.hex_00.hex_bb.Thm_GlobalTheory_OrbitsInAffineOpens_of_isQProjOver
import Theorems.hex_2c.hex_60.Thm_P2M_GlobalTheory_finiteQuotientOver_comp___f6c10e03c4c2
import Theorems.hex_da.hex_7f.Thm_P2M_GlobalTheory_finiteQuotient_comp___eq_iff_3e1c95e91d57
import Theorems.hex_01.hex_55.Thm_P2M_GlobalTheory_finiteQuotient_isFinite___of_isFreeAction_68826d8f8c25


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
open GlobalTheory GlobalTheory.ZM
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open scoped CategoryTheory.Obj TensorProduct
namespace GlobalTheory.ZM
namespace _root_.GlobalTheory.ZM
theorem _root_.solution :
    ∀ (K : Type) [Field K] (X : Scheme.{0}) (s : X ⟶ _root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.Sp K) (Ga : Type) [Group Ga] [Finite Ga] (ρ : Ga → (X ⟶ X)), _root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsQProjOver s → ρ 1 = 𝟙 X → (∀ a c, ρ (a * c) = ρ a ≫ ρ c) → (∀ a, ρ a ≫ s = s) → (∀ (k : Type) [Field k] [IsAlgClosed k] (y : _root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.Sp k ⟶ X) (a : Ga), y ≫ ρ a = y → a = 1) → ∃ (Y : Scheme.{0}) (π : X ⟶ Y) (sY : Y ⟶ _root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.Sp K), π ≫ sY = s ∧ _root_.GlobalTheory.ZM.IsGaloisCover Ga ρ π ∧ IsSeparated sY ∧ LocallyOfFiniteType sY ∧ QuasiCompact sY := by
  intro K _ X s Ga _ _ ρ hq h1 hm hs hfree
  set τ := _root_.GlobalTheory.ZM.autOfRightAction ρ h1 hm with hτ
  haveI : _root_.GlobalTheory.OrbitsInAffineOpens τ := _root_.GlobalTheory.OrbitsInAffineOpens.of_isQProjOver hq τ
  have hτg : ∀ g : Ga, (τ g).hom = ρ g⁻¹ := fun _ ↦ rfl
  have hτs : ∀ g : Ga, (τ g).hom ≫ s = s := fun g ↦ hs g⁻¹
  have hfreeτ : _root_.GlobalTheory.IsFreeAction τ := by
    refine _root_.GlobalTheory.IsFreeAction.of_isAlgClosed.{0} (fun k _ _ x g hx ↦ ?_)
    exact inv_eq_one.mp (hfree k x g⁻¹ hx)
  set π := _root_.GlobalTheory.finiteQuotient.π τ with hπ
  have hπs : π ≫ _root_.GlobalTheory.finiteQuotient.desc τ s hτs = s :=
    _root_.GlobalTheory.finiteQuotient.π_desc τ s hτs
  have hQ := _root_.GlobalTheory.finiteQuotient.isAffineQuotient τ
  obtain ⟨hsep, hlft, hqc⟩ := _root_.GlobalTheory.ZM.isSeparated_finiteType_of_isQProjOver hq
  refine ⟨_, π, _root_.GlobalTheory.finiteQuotient.desc τ s hτs, hπs, ?_, ?_, ?_, ?_⟩
  · refine ⟨inferInstance, h1, hm, fun a ↦ ?_,
      _root_.GlobalTheory.finiteQuotient.isFinite_π_of_isFreeAction hfreeτ,
      _root_.GlobalTheory.finiteQuotient.etale_π hfreeτ, hQ.surjective, ?_⟩
    · have := _root_.GlobalTheory.finiteQuotient.comp_π τ a⁻¹
      rwa [hτg, inv_inv] at this
    · intro k _ _ y y' hyy
      obtain ⟨g, hg⟩ :=
        (_root_.GlobalTheory.finiteQuotient.comp_π_eq_iff τ y y').mp hyy
      refine ⟨g⁻¹, hg, fun b hb ↦ ?_⟩
      have key : y ≫ ρ (b * g) = y := by
        rw [hm, ← Category.assoc, hb, ← hg, hτg, Category.assoc, ← hm, inv_mul_cancel, h1, Category.comp_id]
      exact eq_inv_of_mul_eq_one_left (hfree k y _ key)
  · haveI : IsSeparated (π ≫ _root_.GlobalTheory.finiteQuotient.desc τ s hτs) := by
      rw [hπs]; exact hsep
    exact hQ.isSeparated _
  · haveI : LocallyOfFiniteType (π ≫ _root_.GlobalTheory.finiteQuotient.desc τ s hτs) := by
      rw [hπs]; exact hlft
    haveI : IsLocallyNoetherian (_root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.Sp K) :=
      inferInstanceAs (IsLocallyNoetherian (Spec (CommRingCat.of K)))
    exact hQ.locallyOfFiniteType _
  · haveI : QuasiCompact (π ≫ _root_.GlobalTheory.finiteQuotient.desc τ s hτs) := by
      rw [hπs]; exact hqc
    exact hQ.quasiCompact _
end _root_.GlobalTheory.ZM
end GlobalTheory.ZM
