-- Prove2me | solution 1 for GlobalTheory.SectionBaseChange.existsUnique_of_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T08:18:53.88983+00:00
-- url     : https://prove2.me/submissions/03488906-7261-4798-a411-ba54a7e663c7

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_5b.hex_a2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_FlagBasis
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_86.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_EigLatBasis
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_ac.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_Biextensions_CubicalExtendsSt
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_59.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_AppCompatGeneric
import Definitions.hex_6e.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MemNonzeroLocusOfPull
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
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.SectionBaseChange
open TopologicalSpace ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.H1
variable {X X' Z : Scheme.{0}}
namespace GlobalTheory.SectionBaseChange
theorem _root_.solution {S : Scheme.{0}} (Rel : ∀ U : S.Opens, Γ(S, U) → Prop) (small : S.Opens → Prop)
    (cov : ∀ (x : S) (W : S.Opens), x ∈ W → ∃ U, U ≤ W ∧ x ∈ U ∧ small U)
    (hres : ∀ (U W : S.Opens) (h : U ≤ W) (a : Γ(S, W)), Rel W a → Rel U (resG S h a))
    (hloc : ∀ a : Γ(S, ⊤), (∀ x : S, ∃ U, x ∈ U ∧ Rel U (resG S le_top a)) → Rel ⊤ a)
    (hu : ∀ U, small U → ∃! a, Rel U a) : ∃! a, Rel ⊤ a := by
  have eq : ∀ (W W' : S.Opens) (a : Γ(S, W)) (a' : Γ(S, W')), Rel W a → Rel W' a' → ∀ x ∈ W ⊓ W',
      gs (𝟙 S) x W a = gs (𝟙 S) x W' a' := fun W W' a a' h h' x hx => by
    obtain ⟨U, le, hxU, hU⟩ := cov x _ hx
    have e := (hu U hU).unique (hres U W (le.trans inf_le_left) a h) (hres U W' (le.trans inf_le_right) a' h')
    exact (gs_res (𝟙 S) x _ hxU a).symm.trans ((congrArg (gs (𝟙 S) x U) e).trans (gs_res (𝟙 S) x _ hxU a'))
  choose U _ hxU hU using fun x : S => cov x ⊤ trivial
  choose a ha _ using fun x => hu (U x) (hU x)
  obtain ⟨g, hg, -⟩ := S.sheaf.existsUnique_gluing' U ⊤ (fun i => homOfLE le_top)
    (fun x _ => Opens.mem_iSup.2 ⟨x, hxU x⟩) a (fun i j => fn_ext (V := U i ⊓ U j) fun y hy =>
      (gs_res (𝟙 S) y inf_le_left hy _).trans ((eq _ _ _ _ (ha i) (ha j) y hy).trans
        (gs_res (𝟙 S) y inf_le_right hy _).symm))
  have hg' : Rel ⊤ g := hloc g fun x => ⟨U x, hxU x, (congrArg (Rel (U x)) (hg x)).mpr (ha x)⟩
  exact ⟨g, hg', fun g' h' => fn_ext fun x _ => eq _ _ _ _ h' hg' x ⟨trivial, trivial⟩⟩
end GlobalTheory.SectionBaseChange
