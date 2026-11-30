-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Chart.chartLawLoc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T03:31:48.214236+00:00
-- url     : https://prove2.me/submissions/5e79c361-2a27-4a05-b275-97b33e25288e

import Definitions.hex_5c.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_ChartLaw
import Definitions.hex_fd.hex_e9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_ChartLawPf
import Theorems.hex_06.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_Chart_jetAug_eq_comp
import Theorems.hex_e5.hex_75.Thm_ReciprocityTheory_ChartRestriction_G_Chart_aug_iff
import Theorems.hex_d2.hex_e9.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Chart_comp_one__39cc6a6ed057
import Theorems.hex_18.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Chart_algOverHom_eq
import Theorems.hex_b0.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Chart_dualLift_comp_jetSub
import Theorems.hex_36.hex_b7.Thm_ReciprocityTheory_ChartRestriction_G_Chart_isLieComb_iff
import Theorems.hex_9c.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Chart_isTan_dualLift
import Theorems.hex_6e.hex_f7.Thm_ReciprocityTheory_ChartRestriction_G_Chart_isTan_iff
import Theorems.hex_15.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_isUnivChart_sub
import Theorems.hex_ea.hex_40.Thm_ReciprocityTheory_ChartRestriction_G_Chart_ker_jetAug_pow
import Theorems.hex_c1.hex_a3.Thm_ReciprocityTheory_ChartRestriction_G_Chart_prodPts_tan
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_cd.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_Chart_tan_ext
import Theorems.hex_82.hex_ca.Thm_ReciprocityTheory_ChartRestriction_G_Chart_tcoord_congr
import Theorems.hex_6e.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Chart_tcoord_eq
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
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp epsR epsScaleR IsTangent IsLieComb IsLieBasis)
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Chart
attribute [local instance] Over.cartesianMonoidalCategory
variable {R : Type} [CommRing R]
variable {G : Over (Spec (CommRingCat.of R))} [GrpObj G]
namespace ReciprocityTheory.ChartRestriction.G.Chart
theorem _root_.solution : ChartLawLocSt := by
  intro R _ _ G _ _ hsm d v hv
  haveI := hsm
  obtain ⟨n, x, hx⟩ := univChartLoc G
  have htan : ∀ i, IsTan (v i) := fun i => (isTan_iff _).mpr (hv.1 i)
  let M : Fin d → Fin n → R := fun i => tcoord hx (v i) (htan i)
  let L : (Fin d → R) →ₗ[R] (Fin n → R) := Fintype.linearCombination R M
  have hL : ∀ c, L c = ∑ i, c i • M i := fun c => Fintype.linearCombination_apply R M c
  have hprod : ∀ c, ∃ h : IsTan (prodPts c v), tcoord hx _ h = L c := fun c => by
    obtain ⟨h, e⟩ := prodPts_tan hx c v htan
    exact ⟨h, e.trans (hL c).symm⟩
  have hbij : Function.Bijective L := by
    constructor
    · intro c c' hcc
      obtain ⟨h, e⟩ := hprod c
      obtain ⟨h', e'⟩ := hprod c'
      have hw : prodPts c v = prodPts c' v := tan_ext hx h h' (by rw [e, e', hcc])
      have ht : IsTangent (prodPts c v) := (isTan_iff _).mp h
      exact (hv.2 _ ht).unique ((isLieComb_iff c v _).mpr rfl) ((isLieComb_iff c' v _).mpr hw)
    · intro t
      have hw := isTan_dualLift hx t
      obtain ⟨c, hc, -⟩ := hv.2 _ ((isTan_iff _).mp hw)
      refine ⟨c, ?_⟩
      obtain ⟨h, e⟩ := hprod c
      rw [← e, ← tcoord_congr hx ((isLieComb_iff c v _).mp hc) hw h, tcoord_eq hx _ hw t rfl]
  let Le := LinearEquiv.ofBijective L hbij
  have hx' := isUnivChart_sub hx Le
  refine ⟨fun m => spMap (jetSub Le.toLinearMap m) ≫ x m, hx'.1, hx'.2.1, ?_, ?_⟩
  · intro j
    refine ⟨dualLift (Pi.single j 1), by rw [dualLift_zR, Pi.single_eq_same], fun i hij => ?_, ?_⟩
    · rw [dualLift_zR, Pi.single_eq_of_ne hij, TrivSqZeroExt.inr_zero]
    · rw [algOverHom_eq, ← Category.assoc, spMap_comp, dualLift_comp_jetSub]
      have : Le.toLinearMap (Pi.single j 1) = M j := by
        show L (Pi.single j 1) = M j
        rw [hL]
        simp [Pi.single_apply]
      rw [this]
      exact (tcoord_spec hx (v j) (htan j)).symm
  · intro κ m y hy
    have hy' : spMap (jetAug R κ m) ≫ y = 1 := by
      rw [jetAug_eq_comp, ← spMap_comp, Category.assoc]
      rw [algOverHom_eq] at hy
      rw [hy]
      exact comp_one' _
    obtain ⟨ψ, ⟨h1, h2⟩, hu⟩ := hx'.2.2 (JetR R κ m) (jetAug R κ m) m (ker_jetAug_pow κ m) y hy'
    refine ⟨ψ, ⟨(aug_iff ψ).mp h1, h2⟩, ?_⟩
    rintro ψ₂ ⟨h3, h4⟩
    exact hu ψ₂ ⟨(aug_iff ψ₂).mpr h3, h4⟩
end ReciprocityTheory.ChartRestriction.G.Chart
