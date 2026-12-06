-- Prove2me | solution 2 for GlobalTheory.RatCurve.exists_rational_curve
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T22:22:42.31358+00:00
-- url     : https://prove2.me/submissions/5430f7c4-b476-4b6c-b996-07dc4c36102b

import Mathlib
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_ad.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_InfiniteTorsionOrCocharacterOfArcAtInfinity
import Definitions.hex_20.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsProperOfPowerSeriesArcsOverAlgClosed
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_57.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonconstantRationalCurveNonproperGroup
import Theorems.hex_01.hex_c3.Thm_GlobalTheory_SS_ArcInf_exists_rational_family
import Theorems.hex_b4.hex_0a.Thm_GlobalTheory_RatCurve_curve_of_family
import Theorems.hex_3c.hex_ed.Thm_GlobalTheory_ArcProper_isProper_of_arcs
import Theorems.hex_26.hex_82.Thm_GlobalTheory_isIntegral_of_smooth_of_geometricallyConnected


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj Pointwise
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.Published GlobalTheory.Published.AbVarRed IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.RatCurve
open GlobalTheory.SS GlobalTheory.SS.ArcInf
namespace GlobalTheory.RatCurve
theorem _root_.solution : ∀ (k : Type) [Field k] [IsAlgClosed k] (G : Over (Sp k)) [GrpObj G],
    GlobalTheory.SS.SmConn G → ¬ IsProper G.hom → ∃ (P : Polynomial k) (_ : P ≠ 0) (u : Sp (Localization.Away P) ⟶ G.left)
      (a b : Localization.Away P →ₐ[k] k), u ≫ G.hom = spMap (algebraMap k (Localization.Away P)) ∧
      spMap a.toRingHom ≫ u ≠ spMap b.toRingHom ≫ u := by
  intro k _ _ G _ hG hnp
  have : Smooth G.hom := hG.2.1
  have : GeometricallyConnected G.hom := hG.2.2.2.2
  have : IsIntegral G.left := GlobalTheory.isIntegral_of_smooth_of_geometricallyConnected G.hom
  have harc : ∃ a : Sp (FractionRing (PowerSeries k)) ⟶ G.left,
      a ≫ G.hom = spMap (algebraMap k (FractionRing (PowerSeries k))) ∧
      ¬ ∃ b : Sp (PowerSeries k) ⟶ G.left, spMap (algebraMap (PowerSeries k) (FractionRing (PowerSeries k))) ≫ b = a := by
    by_contra hno
    refine hnp (GlobalTheory.ArcProper.isProper_of_arcs k G hG.2.2.1 inferInstance hG.2.2.2.1 fun a ha => ?_)
    by_contra hb
    exact hno ⟨a, ha, hb⟩
  obtain ⟨a, ha, hna⟩ := harc
  obtain ⟨A, _, _, j, ε, r, f, Pd, P, ψ, t₁, t₂, hc, hPd, hψ, h₁, h₂, hne⟩ :=
    exists_rational_family hG (Over.homMk a ha) (by
      rintro ⟨b, hb⟩
      exact hna ⟨b.left, congrArg (fun x => x.left) hb⟩)
  exact curve_of_family hc hPd P ψ hψ h₁ h₂ hne
end GlobalTheory.RatCurve
