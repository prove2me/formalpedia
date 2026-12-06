-- Prove2me | solution 1 for GlobalTheory.LevelGroup.exists_group_action
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:52:25.038274+00:00
-- url     : https://prove2.me/submissions/1ff8f514-5d7a-4871-84eb-2bb9be2c96c8

import Mathlib
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_55.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjIsAbelianSchemeDimRigidifiedSym
import Definitions.hex_12.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_NsmulMemSmulTop
import Definitions.hex_91.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFormEqOne
import Definitions.hex_ab.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsObjTwistBySimilitude
import Definitions.hex_b3.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TateIsoDifferBySimilitude
import Definitions.hex_36.hex_49.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsReducedIsNormalSchemeIsLocallyNoetherianOfSmoo
import Definitions.hex_3e.hex_82.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ModuliRepOfBase
import Definitions.hex_e1.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CompEqIdOfTwists
import Definitions.hex_63.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelMapFibreSimplyTransitive
import Definitions.hex_a3.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjPull
import Definitions.hex_b8.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjRigidClosed
import Definitions.hex_9c.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsTwistOfLowers
import Theorems.hex_e0.hex_59.Thm_GlobalTheory_LevelGroup_Grp_finite
import Theorems.hex_7c.hex_8c.Thm_GlobalTheory_LevelGroup_Twist_eq_id_of_fixed
import Theorems.hex_1b.hex_3f.Thm_GlobalTheory_LevelGroup_Twist_lowers
import Theorems.hex_cb.hex_95.Thm_GlobalTheory_LevelGroup_exists_twist_of_lowers
import Theorems.hex_77.hex_78.Thm_GlobalTheory_Moduli_LevelAction_exists_comp_sabMap
import Theorems.hex_42.hex_6c.Thm_GlobalTheory_isReduced_isNormalScheme_isLocallyNoetherian_of_smooth_over_field
import Theorems.hex_6d.hex_fa.Thm_GlobalTheory_obj_rigid_closed
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
namespace GlobalTheory.LevelGroup
open GlobalTheory.LevelFibre GlobalTheory.Moduli.LevelAction
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
section Action
variable {l l₂ : Level H} (Xo : Moduli D l₂) (jK : KA l →+* KA l₂)
end Action
end GlobalTheory.LevelGroup
end
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
namespace GlobalTheory.LevelGroup
open GlobalTheory.LevelFibre GlobalTheory.Moduli.LevelAction
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
section Field
end Field
end GlobalTheory.LevelGroup
end
end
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
noncomputable section
open GlobalTheory GlobalTheory.LevelGroup
open GlobalTheory.LevelFibre GlobalTheory.Moduli.LevelAction
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
theorem solution : Out.Laws → Out.Laws2 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l l₂ : Level H) (Xo₂ : Moduli D l₂) (jK : KA l →+* KA l₂), 1 ≤ D.p + D.q → l.Dvd l₂ → (∀ x, ((jK x : KA l₂) : ℂ) = ((x : KA l) : ℂ)) → ∃ (Ga : Type) (_ : Group Ga) (_ : Finite Ga) (ρ : Ga → (Xo₂.X ⟶ Xo₂.X)) (ν : ∀ a, SABMap Xo₂.univ.t Xo₂.univ.t (ρ a)), ρ 1 = 𝟙 _ ∧ (∀ a c, ρ (a * c) = ρ a ≫ ρ c) ∧ (ν 1).φ = 𝟙 _ ∧ (∀ a c, (ν (a * c)).φ = (ν a).φ ≫ (ν c).φ) ∧ (∀ a, ρ a ≫ Xo₂.s ≫ spMap jK = Xo₂.s ≫ spMap jK) ∧ (∀ a, Lowers l Xo₂.univ (fun x => Xo₂.univ.eta x ^ (l₂.M / l.M)) (fun x => Xo₂.univ.etaA x ^ (l₂.A / l.A)) (ρ a) (ν a).φ) ∧ (∀ (k : Type) [Field k] [IsAlgClosed k] (y : Sp k ⟶ Xo₂.X) (a : Ga), y ≫ ρ a = y → a = 1) ∧ ∀ (K : Type) [Field K] [IsAlgClosed K] (y y' : Sp K ⟶ Xo₂.X) (t : SAB H (Sp K)) (mu : SABMap t Xo₂.univ.t y) (mu' : SABMap t Xo₂.univ.t y') (eM eA : D.La → (𝟙_ (Over (Sp K)) ⟶ t.G)), y ≫ Xo₂.s ≫ spMap jK = y' ≫ Xo₂.s ≫ spMap jK → Lowers l Xo₂.univ eM eA y mu.φ → Lowers l Xo₂.univ eM eA y' mu'.φ → ∃ a, y ≫ ρ a = y' := by
  intro hL _ E _ _ _ H D l l₂ Xo jK hpq hd hj
  have hν : ∀ a : Grp Xo jK, ∃ ν : SABMap Xo.univ.t Xo.univ.t a.1,
      Lowers l Xo.univ (fun x => Xo.univ.eta x ^ (l₂.M / l.M)) (fun x => Xo.univ.etaA x ^ (l₂.A / l.A)) a.1 ν.φ :=
    fun a => by
      obtain ⟨g, σ, h⟩ := a.2
      obtain ⟨ν, b, c⟩ := h.map
      exact ⟨ν, h.lowers ν b c⟩
  choose ν hν using hν
  have rig : ∀ (f : Xo.X ⟶ Xo.X) (m m' : SABMap Xo.univ.t Xo.univ.t f),
      (∀ x, (Xo.univ.eta x ^ (l₂.M / l.M)).left ≫ m.φ = (Xo.univ.eta x ^ (l₂.M / l.M)).left ≫ m'.φ) → m.φ = m'.φ :=
    fun f m m' h => obj_rigid_closed hL E H D l _ _ _ _ _ _ _ _ (lowUniv Xo hd hj) (lowUniv Xo hd hj) f
      (Or.inl (reduced Xo)) m m' fun x => ⟨_, h x, rfl⟩
  refine ⟨Grp Xo jK, Grp.group hpq hj, Grp.finite hpq hj, fun a => a.1, ν, rfl, fun _ _ => rfl, ?_, fun a c => ?_,
    fun a => ?_, hν, fun k _ _ y a hy => ?_, fun K _ _ y y' t mu mu' eM eA hs hl hl' => ?_⟩
  · exact rig (𝟙 _) (ν 1) (ObjLower.sabId _) fun x =>
      ((hν 1).1 x).trans ((Category.id_comp _).trans (Category.comp_id _).symm)
  · obtain ⟨n, hn⟩ := exists_comp_sabMap (ν a) (ν c) rfl
    refine (rig (a.1 ≫ c.1) (ν (a * c)) n fun x => ((hν (a * c)).1 x).trans ?_).trans hn
    have h₁ := (hν a).1 x
    have h₂ := (hν c).1 x
    simp only at h₁ h₂
    rw [hn, ← Category.assoc, h₁, Category.assoc, h₂, ← Category.assoc]
    rfl
  · obtain ⟨g, σ, h⟩ := a.2
    rw [← Category.assoc, h.comm, Category.assoc, spMap_comp', h.fix]
  · obtain ⟨g, σ, h⟩ := a.2
    exact Subtype.ext (h.eq_id_of_fixed hL hpq hd hj y hy)
  · obtain ⟨g, σ, f, h, e⟩ := exists_twist_of_lowers hL hpq hd hj y y' t mu mu' eM eA hs hl hl'
    exact ⟨⟨f, g, σ, h⟩, e⟩
