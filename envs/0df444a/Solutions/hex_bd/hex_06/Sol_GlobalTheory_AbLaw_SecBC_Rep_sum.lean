-- Prove2me | solution 1 for GlobalTheory.AbLaw.SecBC.Rep.sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:10:04.280652+00:00
-- url     : https://prove2.me/submissions/5699f487-aa52-4ba3-a328-5992972fe15e

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_60.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecBaseChangeOfPerf
import Theorems.hex_f9.hex_83.Thm_GlobalTheory_AbLaw_SecBC_gs_sum
import Theorems.hex_97.hex_c4.Thm_ReciprocityTheory_ChartRestriction_G_DVR_SectionScalarValuation_gs_sum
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
namespace Rep
theorem _root_.solution {c : R' →+* Γ(X', ⊤)} {I : Type} [Fintype I] {w : I → Fin F.a → R'}
    {b : I → ∀ j, Γ(X', LB.wchart L ψ j)} (h : ∀ l, Rep π ψ F c (w l) (b l)) (a : I → R') :
    Rep π ψ F c (fun k => ∑ l, w l k * a l) (fun j => ∑ l, rs X' le_top (c (a l)) * b l j) := by
  intro Z r z i hi
  have hm : r z ∈ LB.wchart L ψ (F.ch i) := (mem_wchart_iff L φ π ψ e _ _).2 (F.le i hi)
  have ht : r z ∈ (⊤ : X'.Opens) := trivial
  rw [gs_sum r z _ hm]
  simp only [map_sum, map_mul, gs_sum r z _ ht, gs_mul r z _ ht, gs_mul r z _ hm, gs_res r z le_top hm,
    fun l => h l Z r z i hi, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
end Rep
end GlobalTheory.AbLaw.SecBC
