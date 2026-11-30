-- Prove2me | solution 1 for GlobalTheory.exists_affine_lieBasis_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T03:32:43.361927+00:00
-- url     : https://prove2.me/submissions/7826438b-fe04-4221-a3b1-b68e506a0ab6

import Mathlib
import Definitions.hex_3b.hex_b9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasisBaseChange
import Definitions.hex_5b.hex_a2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_FlagBasis
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_d0.hex_48.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsAffineLieBasisBaseChange
import Theorems.hex_b9.hex_67.Thm_GlobalTheory_LieChart_univChart_of_chart
import Theorems.hex_09.hex_c2.Thm_GlobalTheory_LieChart_univChart_baseChange_of_chart
import Theorems.hex_fb.hex_c5.Thm_GlobalTheory_LieChart_exists_isStandardSmooth_section
import Theorems.hex_4c.hex_4f.Thm_GlobalTheory_LieChart_exists_chart_pullback
import Theorems.hex_26.hex_c6.Thm_ReciprocityTheory_ChartRestriction_G_Chart_basis_of_chart
import Theorems.hex_14.hex_20.Thm_ReciprocityTheory_ChartRestriction_G_Chart_isLieBasis_iso
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_77.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_grpPullback_iso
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
open GlobalTheory
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G.Geo.Tor MonObj
open scoped CategoryTheory.Obj
namespace GlobalTheory
theorem _root_.solution (X : Scheme.{0}) (G : Over X) [GrpObj G] [Smooth G.hom] (x : X)
    (W : X.Opens) (hx : x ∈ W) :
    ∃ (U : X.Opens) (hU : IsAffineOpen U), x ∈ U ∧ U ≤ W ∧
      ∃ (n : ℕ) (v₀ : Fin n → (Sp (DualNumber Γ(X, U)) ⟶ G.left)),
        ∀ (R' : Type) [CommRing R'] (f : Γ(X, U) →+* R') (G' : Over (Sp R')) [GrpObj G'] (φ : G'.left ⟶ G.left),
          IsGrpPullback G' G (spMap f ≫ hU.fromSpec) φ →
            ∃ v' : Fin n → (epsR R' ⟶ G'),
              (∀ j, (v' j).left ≫ φ = spMap (ReciprocityTheory.ChartRestriction.G.Chart.dualMapR f) ≫ v₀ j) ∧ IsLieBasis v' := by
  obtain ⟨U, hU, V, hV, e, hxU, hUW, hs, h⟩ :=
    LieChart.exists_isStandardSmooth_section G.hom (η[G]).left (Over.w η[G]) x W hx
  let i : Spec (CommRingCat.of Γ(X, U)) ⟶ X := hU.fromSpec
  let G₀ : Over (Spec (CommRingCat.of Γ(X, U))) := (Over.pullback i).obj G
  have hφ₀ : IsGrpPullback G₀ G i (pullback.fst G.hom i) := isGrpPullback_pullback G i
  obtain ⟨C, hC⟩ := LieChart.exists_chart_pullback G hU hV e hs h G₀ _ hφ₀
  obtain ⟨n, y, hy⟩ := LieChart.univChart_of_chart G₀ C hC
  refine ⟨U, hU, hxU, hUW, n,
    fun j => (ReciprocityTheory.ChartRestriction.G.Chart.tvec (x := y) (Pi.single j 1)).left ≫ pullback.fst G.hom i, ?_⟩
  intro R' _ f G' _ φ hφ
  let _ := f.toAlgebra
  obtain ⟨y', hy', e'⟩ := LieChart.univChart_baseChange_of_chart (R' := R') G₀ C n y hy
  obtain ⟨a, ha, haφ⟩ := grpPullback_iso hφ
    ((isGrpPullback_pullback G₀ (ReciprocityTheory.ChartRestriction.G.Chart.fB Γ(X, U) R')).comp hφ₀)
  refine ⟨fun j => ReciprocityTheory.ChartRestriction.G.Chart.tvec (x := y') (Pi.single j 1) ≫ a.inv, fun j => ?_, ?_⟩
  · have s : (algebraMap Γ(X, U) R' ∘ Pi.single j (1 : Γ(X, U)) : Fin n → R') = Pi.single j 1 := by
      funext i; by_cases hij : i = j <;> simp [hij, Pi.single_apply]
    have := e' (Pi.single j 1)
    rw [s] at this
    rw [← haφ, ← Category.assoc, ← Over.comp_left, Category.assoc, a.inv_hom_id, Category.comp_id,
      ← Category.assoc, this, Category.assoc]
  · refine ReciprocityTheory.ChartRestriction.G.Chart.isLieBasis_iso a ?_
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact ReciprocityTheory.ChartRestriction.G.Chart.basis_of_chart hy'
end GlobalTheory
