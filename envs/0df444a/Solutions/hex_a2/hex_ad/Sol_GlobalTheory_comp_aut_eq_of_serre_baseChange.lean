-- Prove2me | solution 1 for GlobalTheory.comp_aut_eq_of_serre_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T09:02:16.758797+00:00
-- url     : https://prove2.me/submissions/42fa43d7-e6d7-4a59-8cf1-d2080911ccb4

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_ad.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_GenMove
import Definitions.hex_7a.hex_13.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SurjectiveAppOfIsAbelianScheme
import Definitions.hex_4d.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CompAutEqOfSerreBaseChange
import Theorems.hex_da.hex_62.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_cancel
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_d9.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gen_chartPull
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_bf.hex_56.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isMonHom_of_mul
import Theorems.hex_0b.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_H1_exists_gen_move
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution (hB : PolBaseChangeSt) {S S' : Scheme.{0}} (f : S' ⟶ S)
    (P : PolAV S) (M : ℕ)
    (hS' : ∀ (P : PolAV S') (σ : P.A ≅ P.A), IsMonHom σ.hom →
      (∃ c : LB.Gen (LB.LinComb P.L (K := Fin 2) ![σ.hom.left, 𝟙 P.A.left] ![1, -1]), c.IsGen) →
      (∀ (T : Over S') (x : T ⟶ P.A), x ^ M = 1 → x ≫ σ.hom = x) → σ.hom = 𝟙 P.A)
    (σ : P.A ≅ P.A) (hσ : IsMonHom σ.hom) (V : S.Opens) (hV : ∀ y, f y ∈ V)
    (c : LB.Gen ((LB.LinComb P.L (K := Fin 2) ![σ.hom.left, 𝟙 P.A.left] ![1, -1]).pull
      (P.A.hom ⁻¹ᵁ V).ι)) (hc : c.IsGen)
    (hfix : ∀ (T : Over S) (x : T ⟶ P.A), x ^ M = 1 → x ≫ σ.hom = x) :
    ∃ (X : Scheme.{0}) (g : X ⟶ P.A.left) (q : X ⟶ S'), IsPullback g q P.A.hom f ∧
      g ≫ σ.hom.left = g := by
  obtain ⟨P', g, hg, -, pm, hw⟩ := hB S S' f P
  have inj : ∀ {T : Over S'} {x y : T ⟶ P'.A}, toBase hg.w x = toBase hg.w y → x = y :=
    fun {T x y} h => Over.OverMorphism.ext
      (hg.hom_ext (congrArg (fun q => q.left) h) (by rw [Over.w, Over.w]))
  let act : (P.A ⟶ P.A) → (P'.A ⟶ P'.A) := fun a => Over.homMk (hg.lift (g ≫ a.left) P'.A.hom
    (by rw [Category.assoc, Over.w, hg.w])) (hg.lift_snd _ _ _)
  have ha : ∀ a, (act a).left ≫ g = g ≫ a.left := fun a => hg.lift_fst _ _ _
  have pa : ∀ {T : Over S'} (x : T ⟶ P'.A) a, toBase hg.w (x ≫ act a) = toBase hg.w x ≫ a :=
    fun x a => Over.OverMorphism.ext (by
      show (x.left ≫ _) ≫ _ = (x.left ≫ _) ≫ _
      rw [Category.assoc, ha, Category.assoc])
  have cancel : ∀ a b : P.A ⟶ P.A, a ≫ b = 𝟙 _ → act a ≫ act b = 𝟙 _ := fun a b e => inj (by
    rw [pa, ← Category.id_comp (act a), pa, Category.assoc, e, Category.comp_id])
  let σ' : P'.A ≅ P'.A := ⟨act σ.hom, act σ.inv, cancel _ _ σ.hom_inv_id, cancel _ _ σ.inv_hom_id⟩
  obtain ⟨w, gw'⟩ := LBIso.symm (A := P.L.pull g) (B := P'.L) hw
  have key : σ'.hom = 𝟙 P'.A := by
    refine hS' P' σ' (isMonHom_of_mul _ fun T x y => inj ?_) ?_ fun T x hx => inj ?_
    · rw [pm]
      show toBase hg.w ((x * y) ≫ act σ.hom) =
        toBase hg.w (x ≫ act σ.hom) * toBase hg.w (y ≫ act σ.hom)
      rw [pa, pa, pa, pm, MonObj.mul_comp]
    · obtain ⟨n, hn⟩ : ∃ n : P'.A.left ⟶ (P.A.hom ⁻¹ᵁ V).toScheme, n ≫ (P.A.hom ⁻¹ᵁ V).ι = g :=
        ⟨IsOpenImmersion.lift _ g (by
          rintro _ ⟨y, rfl⟩
          rw [Scheme.Opens.range_ι]
          exact (congrArg (fun q => q y ∈ V) hg.w).mpr (hV _)), IsOpenImmersion.lift_fac _ _ _⟩
      obtain ⟨c₁, h₁⟩ := gen_chartPull (chartPullIn P.L _ _ _) c hc
      obtain ⟨a, h₂, -⟩ := H1.exists_gen_move P.isLB P'.isLB w ((isGen_iff w).1 gw') (K := Fin 2) _
        ![σ'.hom.left, 𝟙 P'.A.left] _ n (fun k => by
          rw [← Category.assoc, hn]
          fin_cases k
          · exact ha σ.hom
          · exact (Category.id_comp _).trans (Category.comp_id _).symm) c₁ h₁
      exact ⟨a, h₂⟩
    · let ρ : (T ⟶ P'.A) →* (Over.mk (T.hom ≫ f) ⟶ P.A) := MonoidHom.mk' (toBase hg.w) (pm T)
      have h₁ : toBase hg.w x ^ M = 1 := (map_pow ρ x M).symm.trans (by rw [hx, map_one])
      exact (pa x σ.hom).trans (hfix _ _ h₁)
  refine ⟨_, g, _, hg, (ha σ.hom).symm.trans ?_⟩
  show σ'.hom.left ≫ g = g
  rw [key, Over.id_left, Category.id_comp]
end GlobalTheory
