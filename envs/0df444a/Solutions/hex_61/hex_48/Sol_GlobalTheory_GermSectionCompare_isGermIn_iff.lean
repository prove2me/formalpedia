-- Prove2me | solution 1 for GlobalTheory.GermSectionCompare.isGermIn_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:21:08.534088+00:00
-- url     : https://prove2.me/submissions/b3165875-6445-440d-9118-abbcb5190389

import Mathlib
import Definitions.hex_18.hex_ed.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_PrimitiveGermFrames
import Definitions.hex_46.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsChartIff
import Definitions.hex_79.hex_e1.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermDJet
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_c6.hex_4e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBCorr
import Definitions.hex_9d.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsGermGIffExistsFrame
import Theorems.hex_0a.hex_82.Thm_GlobalTheory_GermSectionCompare_corr_pow
import Theorems.hex_c9.hex_11.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermFun_gen_eq_of_corr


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
open GlobalTheory GlobalTheory.GermSectionCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.IndefiniteRowSideFullHecke.JetChartLaws GlobalTheory.IndefiniteRowSideFullHecke.RigidAdjointFrameLaws GlobalTheory.IndefiniteRowSideFullHecke.PrimitiveGermFrames Formalism.MainNotions.ModuliIntegralCharts.H1.GermD
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X₀ : Scheme.{0}} (t : SAB H X₀)
variable {S : Type} [CommRing S] (x : Sp S ⟶ X₀) {d : ℕ}
variable {t x}
variable {j : JetPts t.G x d} (act : 𝓞 E → Germ.Pt S 1 d) (e : FrameFam t.G x t.PP.L j) (w : PrimIso t)
namespace GlobalTheory.GermSectionCompare
theorem _root_.solution (eL : FrameL t.G x t.PP.L j)
    (h : ∀ m, LB.Gen.Corr t.PP.L _ _ _ _ (eL m)
      (eLG t x d (chartEquiv t x j) act (frameEquiv t x j e) (primEquiv t w) m))
    (k : ℕ) (F : LB.Sec (Out.LPow t.G t.PP.L k (Over.mk x))) (f : Germ.PS S 1 d) :
    IsGermIn eL (k : ℤ) F f ↔
      IsGermG t x d (chartEquiv t x j) act (frameEquiv t x j e) (primEquiv t w) k F f := by
  have hL := t.PP.isLB
  have hc : ∀ m, LB.Gen.Corr t.PP.L _ _ _ _ (Out.powFrame t.G t.PP.L (jPt t.G x j 1 m 0) (eL m) (k : ℤ))
      (genPowG t _ _ (eLG t x d (chartEquiv t x j) act (frameEquiv t x j e) (primEquiv t w) m) k) := fun m =>
    corr_pow t hL _ _ k (h m)
  constructor
  · intro hh m
    obtain ⟨F', h1, h2⟩ := hh m
    refine ⟨F', Out.powFrame t.G t.PP.L (jPt t.G x j 1 m 0) (eL m) (k : ℤ), ?_, ?_, ?_⟩
    · exact h1
    · exact hc m
    · exact h2
  · intro hh m
    obtain ⟨F', τ, h1, h2, h3⟩ := hh m
    have hτ := Formalism.MainNotions.ModuliIntegralCharts.H1.GermFun.gen_eq_of_corr _ hL _ _ _ _ _ _ _ h2 (hc m)
    rw [hτ] at h3
    refine ⟨F', ?_, ?_⟩
    · exact h1
    · exact h3
end GlobalTheory.GermSectionCompare
