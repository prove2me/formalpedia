-- Prove2me | solution 1 for GlobalTheory.isDiff_sum_smul_of_isLieComb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T03:28:27.476514+00:00
-- url     : https://prove2.me/submissions/386fd5c6-85bf-410f-9a14-2d28912bf072

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_fd.hex_e9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_ChartLawPf
import Definitions.hex_6e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TangentBijectionOfValues
import Definitions.hex_85.hex_43.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsDiffSumSmulOfIsLieComb
import Theorems.hex_68.hex_03.Thm_GlobalTheory_DiffLin_snd_dualLift_sum
import Theorems.hex_5d.hex_c9.Thm_GlobalTheory_DiffLin_top_le_preimage_of_dualLift
import Theorems.hex_31.hex_39.Thm_GlobalTheory_DiffLin_evalPt_of_eq
import Theorems.hex_36.hex_b7.Thm_ReciprocityTheory_ChartRestriction_G_Chart_isLieComb_iff
import Theorems.hex_6e.hex_f7.Thm_ReciprocityTheory_ChartRestriction_G_Chart_isTan_iff
import Theorems.hex_c1.hex_a3.Thm_ReciprocityTheory_ChartRestriction_G_Chart_prodPts_tan
import Theorems.hex_66.hex_2a.Thm_ReciprocityTheory_ChartRestriction_G_Chart_tcoord_spec
import Theorems.hex_e3.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Chart_univChartLoc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory
open GlobalTheory.TangentOrigin DiffLin
namespace GlobalTheory
theorem _root_.solution :
    ∀ (A : Over (Sp ℂ)) [GrpObj A], IsAbelianScheme A → ∀ (L : LB A.left) (g n : ℕ) (u : HolUnif A L g)
    (v : Fin n → (epsR ℂ ⟶ A)) (W : Fin n → Fin g → ℂ) (c : Fin n → ℂ) (w : epsR ℂ ⟶ A),
    (∀ i, IsTangent (v i)) → (∀ i, u.IsDiff (W i) (v i)) → IsLieComb c v w → u.IsDiff (∑ i, c i • W i) w := by
  intro A _ hA L g n u v W c w hv hd hc U h f
  have : Smooth A.hom := hA.smooth
  obtain ⟨m, x, hx⟩ := Chart.univChartLoc A
  have htan : ∀ i, Chart.IsTan (v i) := fun i => (Chart.isTan_iff _).mpr (hv i)
  obtain ⟨hw, e⟩ := Chart.prodPts_tan hx c v htan
  have ew : w.left = spMap (Chart.dualLift (∑ i, c i • Chart.tcoord hx (v i) (htan i)) :
      Chart.JetR ℂ (Fin m) 1 →+* DualNumber ℂ) ≫ (x 1).left := by
    rw [← e, (Chart.isLieComb_iff c v w).1 hc]
    exact congrArg CommaMorphism.left (Chart.tcoord_spec hx _ hw)
  have ev : ∀ i, (v i).left = spMap (Chart.dualLift (Chart.tcoord hx (v i) (htan i)) :
      Chart.JetR ℂ (Fin m) 1 →+* DualNumber ℂ) ≫ (x 1).left := fun i =>
    congrArg CommaMorphism.left (Chart.tcoord_spec hx _ (htan i))
  have hU : ⊤ ≤ (x 1).left ⁻¹ᵁ U := top_le_preimage_of_dualLift _ U _ (ew ▸ h)
  obtain ⟨h', e'⟩ := evalPt_of_eq (x 1).left U hU _ w.left ew f
  change (evalPt (R := DualNumber ℂ) w.left U h' f).snd = _
  rw [e', snd_dualLift_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨hi, ei⟩ := evalPt_of_eq (x 1).left U hU _ (v i).left (ev i) f
  rw [← ei, map_smul, smul_eq_mul]
  exact congrArg (c i * ·) (hd i U hi f)
end GlobalTheory
