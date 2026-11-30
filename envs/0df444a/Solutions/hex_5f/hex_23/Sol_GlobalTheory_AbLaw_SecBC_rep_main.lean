-- Prove2me | solution 1 for GlobalTheory.AbLaw.SecBC.rep_main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:08:46.157802+00:00
-- url     : https://prove2.me/submissions/f270ed71-b842-4cca-93ee-7d4dd4efcbe3

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_60.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecBaseChangeOfPerf
import Theorems.hex_f9.hex_83.Thm_GlobalTheory_AbLaw_SecBC_gs_sum
import Theorems.hex_29.hex_92.Thm_GlobalTheory_AbLaw_SecBC_sec_ext
import Theorems.hex_25.hex_16.Thm_GlobalTheory_AbLaw_SecBC_gs_secChart
import Theorems.hex_59.hex_60.Thm_GlobalTheory_AbLaw_SecBC_Rep_sec_eq
import Theorems.hex_97.hex_c4.Thm_ReciprocityTheory_ChartRestriction_G_DVR_SectionScalarValuation_gs_sum
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_01.hex_d8.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_iso_linComb
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_52.hex_8d.Thm_ReciprocityTheory_ChartRestriction_G_H1_gs_sum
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (gs gm gs_eq gs_res gs_pull gs_mul gs_unit fn_ext sec_trans ChartPull chartPullSame
  gm_pull_g gm_linComb mem_pull LBIso iso_linComb isGen_iff)
noncomputable section
open GlobalTheory GlobalTheory.AbLaw GlobalTheory.AbLaw.SecBC
variable {X X' Y Z : Scheme.{0}}
variable (L : LB Y) {K : Type} [Fintype K] (φ : K → (X ⟶ Y)) (ε : K → ℤ) (π : X' ⟶ X) (ψ : K → (X' ⟶ Y))
  (e : ∀ k, ψ k = π ≫ φ k)
variable {L φ ε} {R : Type} [CommRing R] {f : X ⟶ Spec (CommRingCat.of R)} (F : Perf f (LB.LinComb L φ ε))
  {R' : Type} [CommRing R']
variable {F π ψ}
include e
namespace GlobalTheory.AbLaw.SecBC
theorem _root_.solution (g : R →+* R') (f' : X' ⟶ Spec (CommRingCat.of R'))
    (H : IsPullback π f' f (Spec.map (CommRingCat.ofHom g))) (c : R' →+* Γ(X', ⊤))
    (hc : ∀ x, c x = f'.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of R')).inv.hom x)) :
    (∀ v, (F.D₀.map g).mulVec v = 0 → ∃ s : LB.Sec (LB.LinComb L ψ ε), Rep π ψ F c v s.f) ∧
    (∀ s : LB.Sec (LB.LinComb L ψ ε), ∃ v, (F.D₀.map g).mulVec v = 0 ∧ Rep π ψ F c v s.f) ∧
    (∀ v v' (s : LB.Sec (LB.LinComb L ψ ε)), (F.D₀.map g).mulVec v = 0 → (F.D₀.map g).mulVec v' = 0 →
      Rep π ψ F c v s.f → Rep π ψ F c v' s.f → v = v') := by
  obtain ⟨E, hE⟩ := F.sec R' g X' π f' H
  have key : ∀ v, Rep π ψ F c v.1 (secChart (chartIn L φ ε π ψ e) (E v)).f := by
    intro v Z r z i hi
    have hm : r z ∈ LB.wchart L ψ (F.ch i) := (mem_wchart_iff L φ π ψ e _ _).2 (F.le i hi)
    have hW : r z ∈ π ⁻¹ᵁ F.W i := hi
    refine (gs_secChart (chartIn L φ ε π ψ e) (E v) r z (F.ch i) hm).trans ?_
    have := congrArg (gs r z (π ⁻¹ᵁ F.W i)) (hE v i)
    rw [gs_res r z _ hW, gs_sum r z _ hW] at this
    rw [Category.comp_id]
    refine this.trans (Finset.sum_congr rfl fun k _ => ?_)
    rw [gs_mul r z _ hW, gs_pull r π z _ hi, hc]
    exact congrArg (· * _) (gs_res r z le_top hW _)
  have io : ∀ s : LB.Sec (LB.LinComb L ψ ε), secChart (chartIn L φ ε π ψ e) (secChart (chartOut L φ ε π ψ e) s) = s :=
    fun s => sec_ext fun j => fn_ext fun y hy => by
      refine (gs_secChart (chartIn L φ ε π ψ e) _ (𝟙 X') y j hy).trans ?_
      rw [Category.comp_id]
      refine (gs_secChart (chartOut L φ ε π ψ e) _ (𝟙 X') y _ ((chartIn L φ ε π ψ e).le j hy)).trans ?_
      rw [Category.comp_id]
      rfl
  have oi : ∀ s, secChart (chartOut L φ ε π ψ e) (secChart (chartIn L φ ε π ψ e) s) = s :=
    fun s => sec_ext fun j => fn_ext fun y hy => by
      refine (gs_secChart (chartOut L φ ε π ψ e) _ (𝟙 X') y j hy).trans ?_
      rw [Category.comp_id]
      refine (gs_secChart (chartIn L φ ε π ψ e) _ (𝟙 X') y _ ((chartOut L φ ε π ψ e).le j hy)).trans ?_
      rw [Category.comp_id]
      rfl
  refine ⟨fun v hv => ⟨_, key ⟨v, hv⟩⟩, fun s => ?_, fun v v' s hv hv' h h' => ?_⟩
  · obtain ⟨v, hv⟩ := E.surjective (secChart (chartOut L φ ε π ψ e) s)
    refine ⟨v.1, v.2, ?_⟩
    have := key v
    rwa [hv, io] at this
  · have := ((key ⟨v, hv⟩).sec_eq e h).trans ((key ⟨v', hv'⟩).sec_eq e h').symm
    have := congrArg (secChart (chartOut L φ ε π ψ e)) this
    rw [oi, oi] at this
    exact congrArg Subtype.val (E.injective this)
end GlobalTheory.AbLaw.SecBC
