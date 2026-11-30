-- Prove2me | solution 1 for PositivityTheory.Xgf.hodge_gram_invariant_pullback
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:51:05.792+00:00
-- url     : https://prove2.me/submissions/c0176009-b1a8-4c7f-90a6-bc9f8e7ce562

import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_c6.hex_ff.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_GGramPush
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_ca.hex_11.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_chartPull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_77.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_grpPullback_iso
import Theorems.hex_58.hex_e5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_of_iso
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB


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
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder CategoryTheory.Obj
open PositivityTheory PositivityTheory.Xgf
open PositivityTheory.Xgf.ChartPullbackComposition
namespace PositivityTheory.Xgf
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (S S' : Scheme.{0}) (t : SAB H S) (t' : SAB H S') (f : S' ⟶ S) (m : SABMap t' t f) (x' : Sp ℂ ⟶ S') (x : Sp ℂ ⟶ S) (n : ℕ) (v' : Fin n → (epsAt x' ⟶ t'.G)) (v : Fin n → (epsAt x ⟶ t.G)) (Γ : Matrix (Fin n) (Fin n) ℂ), x = x' ≫ f → (∀ k, (v k).left = (v' k).left ≫ m.φ) → (IsHodgeGram t'.G t'.PP.L x' v' Γ ↔ IsHodgeGram t.G t.PP.L x v Γ) := by
  intro E _ _ _ H S S' t t' f m x' x n v' v Γ hx hv
  obtain ⟨w₀, hw₀, -⟩ := m.lin
  have hL : LBIso t'.PP.L (t.PP.L.pull m.φ) := ⟨w₀, hw₀⟩

  have hpull : ∀ {Z : Scheme.{0}} (ψ' : Z ⟶ t'.G.left), LBIso (t'.PP.L.pull ψ') (t.PP.L.pull (ψ' ≫ m.φ)) :=
    fun ψ' => LBIso.chartPull (chartPullPull t'.PP.L ψ' ψ' rfl) (chartPullComp t.PP.L m.φ ψ') hL
  constructor
  · rintro ⟨Q, ψ', v₁, u, Hm, χ, W, hPB, hLB, hAH, hv₁, hΓ⟩
    refine ⟨Q, ψ' ≫ m.φ, v₁, u, Hm, χ, W, (hPB.comp m.cart).congr hx.symm rfl, ?_, hAH, fun i => ⟨?_, (hv₁ i).2⟩, hΓ⟩
    · exact LBIso.trans (pull_isLB t.PP.isLB _) (pull_isLB t'.PP.isLB _) Q.isLB (LBIso.symm (hpull ψ')) hLB
    · rw [← Category.assoc, (hv₁ i).1, hv i]
  · rintro ⟨Q, ψ, v₁, u, Hm, χ, W, hPB, hLB, hAH, hv₁, hΓ⟩
    have hP := ((isGrpPullback_pullback t'.G x').comp m.cart).congr hx.symm rfl
    obtain ⟨e, he, heψ⟩ := grpPullback_iso hPB hP
    have hψ' : IsGrpPullback Q.A t'.G x' (e.hom.left ≫ pullback.fst t'.G.hom x') :=
      ((isGrpPullback_of_iso e).comp (isGrpPullback_pullback t'.G x')).congr (Category.id_comp x') rfl
    have hcomp : (e.hom.left ≫ pullback.fst t'.G.hom x') ≫ m.φ = ψ := by
      rw [Category.assoc]; exact heψ
    refine ⟨Q, e.hom.left ≫ pullback.fst t'.G.hom x', v₁, u, Hm, χ, W, hψ', ?_, hAH, fun i => ⟨?_, (hv₁ i).2⟩, hΓ⟩
    · refine LBIso.trans (pull_isLB t'.PP.isLB _) (pull_isLB t.PP.isLB _) Q.isLB (hpull _) ?_
      rw [hcomp]
      exact hLB
    · apply m.cart.1.hom_ext
      · rw [Category.assoc, hcomp, (hv₁ i).1, hv i]
      · rw [Category.assoc, hψ'.1.w, ← Category.assoc, Over.w, Over.w]
        rfl
end PositivityTheory.Xgf
