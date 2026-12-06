-- Prove2me | solution 1 for GlobalTheory.T.levelAut_acts_on_raised_model
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:14:56.520397+00:00
-- url     : https://prove2.me/submissions/39b33975-b7a5-467a-bae4-0a2f5f216f37

import Mathlib
import Definitions.hex_7b.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelAutActsOnRaisedModel
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_92.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AuxiliaryInertOddPrime
import Definitions.hex_c4.hex_6b.Def_Development_AbelianVarietyTheory_Statements_HeckeInFamilies_GenericMemChart
import Definitions.hex_e1.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelAutActsOnRaisedModelStatement
import Definitions.hex_ab.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsObjTwistBySimilitude
import Theorems.hex_22.hex_83.Thm_GlobalTheory_LevActs_eta_nsmul
import Theorems.hex_65.hex_52.Thm_GlobalTheory_LevActs_eta_zero
import Theorems.hex_04.hex_d6.Thm_GlobalTheory_LevActs_exists_aut
import Theorems.hex_7c.hex_94.Thm_GlobalTheory_LevActs_extendsAut_of_isEmpty
import Theorems.hex_22.hex_0c.Thm_GlobalTheory_LevActs_extendsAut_up
import Theorems.hex_08.hex_c9.Thm_GlobalTheory_LevActs_isReduced_XF
import Theorems.hex_b3.hex_46.Thm_GlobalTheory_LevActs_map_unique
import Theorems.hex_44.hex_61.Thm_GlobalTheory_LevActs_mem_of_eta_eq_one
import Theorems.hex_5d.hex_d7.Thm_GlobalTheory_LevActs_mono_spMap
import Theorems.hex_ca.hex_c1.Thm_GlobalTheory_Models_Cpt_openImmersion_comp_structure_eq_generic
import Theorems.hex_2d.hex_a3.Thm_GlobalTheory_ObjMaps_exists_sab_comp
import Theorems.hex_c6.hex_b9.Thm_GlobalTheory_SimMb_exists_left_inv
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models
namespace GlobalTheory.LevActs
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {D : Datum H}
theorem levelActs_of_raises : Out.Laws → Out.Laws2 → Out.Laws3 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (Xo : ∀ l : Level H, Moduli D l) (n N : ℕ) (T : Top Xo n N), 1 ≤ D.p + D.q → ∀ (l₀ : Level H) (B : BaseModel T l₀) (l : Level H) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model (Xo l) c β), l₀.Dvd l → IsDedFrac β → Raises B Y → Y.LevelActs := by
  intro hL _ _ E _ _ _ H D Xo n N T hD l₀ B l c O _ β Y hl hβ hR r ν gM gA hr hM _
  obtain ⟨b, r', ν', -, hlev, ⟨a⟩⟩ := hR
  change (ofModel Y).ExtendsAut r ν
  rcases isEmpty_or_nonempty ((Xo l).XF c) with _ | _
  · exact extendsAut_of_isEmpty _ r ν
  have hinj : ∀ x, gM x ∈ l.Mb • (⊤ : Submodule (𝓞 E) D.La) → x ∈ l.Mb • (⊤ : Submodule (𝓞 E) D.La) := by
    intro x hx
    refine mem_of_eta_eq_one Y.oF (Over.OverMorphism.ext ?_)
    rw [← cancel_epi r.hom, ← hM x, ← eta_zero Y.oF, ← hM 0, map_zero, eta_zero, Y.oF.eta_ker _ hx]
  obtain ⟨h, hh⟩ := SimMb.exists_left_inv D l gM hinj
  have hinj₀ : ∀ x, gM x ∈ l₀.Mb • (⊤ : Submodule (𝓞 E) D.La) → x ∈ l₀.Mb • (⊤ : Submodule (𝓞 E) D.La) := by
    intro x hx
    simpa using sub_mem (LevelTwist.map_mem_smul_top h _ hx) (Submodule.smul_mono hl.2.1 le_rfl (hh x))
  obtain ⟨e, ν₀, he, hν₀⟩ := exists_aut hL hD B.A_one (Xo l₀) gM hinj₀
  obtain ⟨n₁, hn₁⟩ := ObjMaps.exists_sab_comp ν' ν
  obtain ⟨n₂, hn₂⟩ := ObjMaps.exists_sab_comp ν₀ ν'
  have hs : (r.hom ≫ r') ≫ (Xo l₀).s = (r' ≫ e.hom) ≫ (Xo l₀).s := by
    have := mono_spMap B.A_one B.β B.β_inc
    have h₁ : (r' ≫ (Xo l₀).s) ≫ spMap B.β = pullback.snd _ _ ≫ spMap β ≫ spMap b := by
      rw [Category.assoc, ← Cpt.openImmersion_comp_structure_eq_generic B.C, ← Category.assoc, ← a.j_comm, Category.assoc, a.π_over,
        ← Category.assoc, Cpt.openImmersion_comp_structure_eq_generic, Category.assoc]
    rw [Category.assoc, Category.assoc, he, ← cancel_mono (spMap B.β), Category.assoc, h₁, ← Category.assoc, hr]
  obtain ⟨k₁, k₂⟩ := map_unique hL B.A_one (Xo l₀) (isReduced_XF _ c) n₁ n₂ hs fun x =>
    ⟨Y.oF.eta (gM x) ^ (l.M / l₀.M), by
      rw [hn₁, ← Category.assoc, ← eta_nsmul, ← map_nsmul, hM, eta_nsmul, Category.assoc, hlev.1, Category.assoc],
      by rw [hn₂, ← Category.assoc, hlev.1, Category.assoc, hν₀, Category.assoc]⟩
  exact extendsAut_up a hβ r ν e ν₀ hr k₁ (hn₁.symm.trans (k₂.trans hn₂)) (B.acts e ν₀ gM he hν₀)
end GlobalTheory.LevActs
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
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models
set_option maxHeartbeats 1000000
theorem solution : Out.Laws → Out.Laws2 → Out.Laws3 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (Xo : ∀ l : Level H, Moduli D l) (n N : ℕ) (T : Top Xo n N), 1 ≤ D.p + D.q → ∀ (l₀ : Level H) (B : BaseModel T l₀) (l : Level H) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model (Xo l) c β), l₀.Dvd l → IsDedFrac β → Raises B Y → Y.LevelActs := by
  first | exact @GlobalTheory.LevActs.levelActs_of_raises | exact GlobalTheory.LevActs.levelActs_of_raises | (intros; apply GlobalTheory.LevActs.levelActs_of_raises <;> assumption)
