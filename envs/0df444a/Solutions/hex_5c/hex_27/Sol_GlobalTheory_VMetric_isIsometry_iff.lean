-- Prove2me | solution 1 for GlobalTheory.VMetric.isIsometry_iff
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:08:01.475311+00:00
-- url     : https://prove2.me/submissions/b16156c2-2795-4093-9767-32a071f83cad

import Mathlib
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefFibOfIsNef
import Definitions.hex_80.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExtFormAdjEqNegSecondForm
import Definitions.hex_2b.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernIntegralEqDegree
import Theorems.hex_20.hex_74.Thm_GlobalTheory_Met_ext_form
import Theorems.hex_8d.hex_42.Thm_GlobalTheory_Met_form_map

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
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Points GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame
open GlobalTheory.LB (resG_resG resG_self toMod)
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM)
open GlobalTheory.QCoh (pullbackSections)
open scoped ContDiff ComplexOrder
open GlobalTheory
variable {k : Type} [CommRing k] {X Y : Scheme.{0}} {p : X ⟶ Sp k} {σ σ' : k →+* ℂ}
open GlobalTheory.VMetric
variable {E E' E₁ E₂ : X.Modules} {r r₁ r₂ : ℕ} (h : VMetric p E r)
theorem solution {h' : VMetric p E' r} {φ : E ≅ E'} : h.IsIsometry h' φ ↔ h' = h.map φ := by
  refine ⟨fun H => VMetric.ext (funext fun σ => Met.ext_form fun V s t y hy => ?_), ?_⟩
  · obtain ⟨s, rfl⟩ : ∃ s', φ.hom.app V s' = s := ⟨φ.inv.app V s, congr(($(φ.inv_hom_id)).app V s)⟩
    obtain ⟨t, rfl⟩ : ∃ t', φ.hom.app V t' = t := ⟨φ.inv.app V t, congr(($(φ.inv_hom_id)).app V t)⟩
    exact (H σ V s t y hy).trans ((h.met σ).form_map φ s t hy).symm
  · rintro rfl σ V s t y hy
    exact (h.met σ).form_map φ s t hy
