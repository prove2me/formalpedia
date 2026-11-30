-- Prove2me | solution 1 for GlobalTheory.FrameLift.frOver_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:26:28.295802+00:00
-- url     : https://prove2.me/submissions/2f5c55d6-6f48-4d4c-818e-914cb941bf9d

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
import Theorems.hex_a5.hex_e9.Thm_GlobalTheory_FrameLift_sv_of_pull
import Theorems.hex_5d.hex_37.Thm_GlobalTheory_FrameLift_pm_ext
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_FrameLift_exists_pm_iso
import Theorems.hex_97.hex_59.Thm_GlobalTheory_FrameLift_frOver_iff
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
theorem _root_.solution [Algebra c.F S] [Algebra d.c₂.F S] {T : Type} [CommRing T] [Algebra c.F T] [Algebra d.c₂.F T]
    {ψ : S →ₐ[c.F] T} {ψ₂ : S →ₐ[d.c₂.F] T} (hψ : ψ₂.toRingHom = ψ.toRingHom) {y : FrPt Xo c S}
    {y₂ : FrPt d.Xo₂ d.c₂ S} {z : FrPt Xo c T} {z₂ : FrPt d.Xo₂ d.c₂ T} (h : FrOver d y₂ y) (hz : FrMap ψ y z)
    (hz₂ : FrMap ψ₂ y₂ z₂) : FrOver d z₂ z := by
  obtain ⟨e, hu, w, p, hw, p₁, p₂, H⟩ := (frOver_iff d _ _).1 h
  obtain ⟨a₀, au, a, a₁, a₂, ha⟩ := hz
  obtain ⟨b₀, bu, b, b₁, b₂, hb⟩ := hz₂
  rw [hψ] at b₀ bu b₂
  have e' : z₂.x ≫ d.r = z.x := by rw [b₀, a₀, Category.assoc, e]
  obtain ⟨p', -, p₁', p₂', -⟩ := exists_pm_iso d.m e'
  have sq : p' ≫ a = b ≫ p := by
    refine pm_ext ?_ ?_
    · rw [Category.assoc, a₁, p₁', Category.assoc, p₁, ← Category.assoc, b₁]
    · rw [Category.assoc, a₂, ← Category.assoc, p₂', Category.assoc, p₂, b₂]
  refine (frOver_iff d _ _).2 ⟨e', fun τ i => by rw [bu, au, Category.assoc, hu], w, p', hw, p₁', p₂',
    fun Z r z' i j hi hj => ?_⟩
  have k₁ := sv_of_pull a₁ ha (r ≫ p') z' i ((congrArg (· ∈ Xo.univ.t.PP.L.U i) (pt_eq p₁' (r z'))).mpr hi)
  have k₂ := sv_of_pull b₁ hb r z' j hj
  have k₃ := H Z (r ≫ b) z' i j ((congrArg (fun t => d.m.φ t ∈ Xo.univ.t.PP.L.U i) (pt_eq b₁ (r z'))).mpr hi)
    ((congrArg (· ∈ d.Xo₂.univ.t.PP.L.U j) (pt_eq b₁ (r z'))).mpr hj)
  rw [Category.assoc, sq] at k₁
  rw [Category.assoc, Category.assoc, b₁] at k₃
  exact k₁.trans (k₃.trans (congrArg _ k₂.symm))
end GlobalTheory.FrameLift
