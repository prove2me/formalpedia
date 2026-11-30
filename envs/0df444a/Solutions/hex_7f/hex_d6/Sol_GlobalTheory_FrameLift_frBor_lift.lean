-- Prove2me | solution 1 for GlobalTheory.FrameLift.frBor_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:47:19.506312+00:00
-- url     : https://prove2.me/submissions/f97fe060-b771-4dfc-ad91-9e7c85d68f82

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_80.hex_d5.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsLevMove
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_a9.hex_40.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndBC
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_ef.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsoEqOfMapsAlongSection
import Definitions.hex_22.hex_29.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsLocallyNoetherian
import Definitions.hex_cf.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FramedPointsLiftToLevelCover
import Theorems.hex_ae.hex_84.Thm_GlobalTheory_FrameLift_pt_eq
import Theorems.hex_59.hex_df.Thm_GlobalTheory_FrameLift_pull_scal_iff
import Theorems.hex_76.hex_06.Thm_GlobalTheory_FrameLift_exists_pm
import Theorems.hex_5d.hex_37.Thm_GlobalTheory_FrameLift_pm_ext
import Theorems.hex_ac.hex_19.Thm_GlobalTheory_FrameLift_pm_cond
import Theorems.hex_54.hex_9f.Thm_GlobalTheory_FrameLift_comb_iff
import Theorems.hex_97.hex_59.Thm_GlobalTheory_FrameLift_frOver_iff
import Theorems.hex_72.hex_6c.Thm_GlobalTheory_rigidified_iso_unique
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_e8.hex_0e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pt_eq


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.FrameLift
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l l₂ : Level H}
  {Xo : Moduli Dw l} {Xo₂ : Moduli Dw l₂} {r : Xo₂.X ⟶ Xo.X} (m : SABMap Xo₂.univ.t Xo.univ.t r)
  {S : Type} [CommRing S] {x₂ : Sp S ⟶ Xo₂.X} {x : Sp S ⟶ Xo.X}
variable {c : Coeff l} {n : ℕ} (d : DeltaDat Xo c n)
namespace GlobalTheory.FrameLift
theorem _root_.solution (hG : GlobalFnsSt) [Algebra c.F S] [Algebra d.c₂.F S] {t : Ix Dw → Sˣ} {y y' : FrPt Xo c S}
    {y₂ y₂' : FrPt d.Xo₂ d.c₂ S} (h : FrOver d y₂ y) (h' : FrOver d y₂' y') (ex : y₂'.x = y₂.x) (hb : FrBor t y y') :
    FrBor t y₂ y₂' := by
  obtain ⟨e, hu, w, p, hw, p₁, p₂, H⟩ := (frOver_iff d _ _).1 h
  obtain ⟨e', hu', w', p', hw', p₁', p₂', H'⟩ := (frOver_iff d _ _).1 h'
  obtain rfl : w = w' := rigidified_iso_unique hG (UnivPol.pol d.Xo₂) Xo.univ.t.PP.isLB d.m.φ w w' hw.1 hw'.1 _ _
    hw.2 hw'.2
  obtain ⟨-, au, a, a₁, a₂, ha⟩ := hb
  obtain ⟨b, b₁, b₂⟩ := exists_pm (G := d.Xo₂.univ.t.G) (x := y₂.x) (fst (Over.mk y₂'.x) d.Xo₂.univ.t.G).left
    (snd (Over.mk y₂'.x) d.Xo₂.univ.t.G).left (by rw [← ex]; exact pm_cond _)
  have sq : p' ≫ a = b ≫ p := by
    refine pm_ext ?_ ?_
    · rw [Category.assoc, a₁, p₁', Category.assoc, p₁, ← Category.assoc, b₁]
    · rw [Category.assoc, a₂, p₂', Category.assoc, p₂, b₂]
  refine ⟨ex, fun τ i => ?_, b, b₁, b₂, ?_⟩
  · obtain ⟨cf, c₁, c₂, hcf⟩ := au τ i
    refine ⟨cf, c₁, c₂, (comb_iff d.m e (fun j => (y₂.tan τ j).1) cf (ex ▸ (y₂'.tan τ i).1)).2 ?_⟩
    rw [funext (hu τ), hu']
    exact hcf
  · refine (pull_scal_iff b₁ (fst (Over.mk y₂.x) d.Xo₂.univ.t.G).left (toΓ S (t none)) y₂.s y₂'.s).2
      fun Z r z j hj => ?_
    obtain ⟨i, hi⟩ := exists_chart Xo.univ.t.PP.isLB (d.m.φ ((snd (Over.mk y₂'.x) d.Xo₂.univ.t.G).left (r z)))
    have k₁ := (pull_scal_iff a₁ (fst (Over.mk y.x) Xo.univ.t.G).left (toΓ S (t none)) y.s y'.s).1 ha Z (r ≫ p') z i
      ((congrArg (· ∈ Xo.univ.t.PP.L.U i) (pt_eq p₁' (r z))).mpr hi)
    have k₂ := H' Z r z i j hi hj
    have k₃ := H Z (r ≫ b) z i j ((congrArg (fun t => d.m.φ t ∈ Xo.univ.t.PP.L.U i) (pt_eq b₁ (r z))).mpr hi)
      ((congrArg (· ∈ d.Xo₂.univ.t.PP.L.U j) (pt_eq b₁ (r z))).mpr hj)
    rw [Category.assoc r p' a, sq, ← Category.assoc r b p, Category.assoc (r ≫ b) p, p₂, k₂, k₃,
      Category.assoc r b (snd (Over.mk y₂.x) d.Xo₂.univ.t.G).left, b₁, mul_left_comm] at k₁
    exact (Units.mul_right_inj _).1 k₁
end GlobalTheory.FrameLift
