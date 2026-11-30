-- Prove2me | solution 1 for GlobalTheory.ThetaValueIdentityCompare.second_of_inputs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:32:02.565003+00:00
-- url     : https://prove2.me/submissions/7a6bf022-0701-41c0-8646-81811291d3b2

import Mathlib
import Definitions.hex_e3.hex_83.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HarmonicValueSplitOfExtension
import Definitions.hex_bb.hex_8b.Def_Development_AbelianVarietyTheory_BlockTheory_GoodPlaces_ThetaValueRamifiedExtension
import Definitions.hex_28.hex_35.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FirstFormIffSecondForm
import Theorems.hex_87.hex_d3.Thm_GlobalTheory_ThetaValueIdentityCompare_overLa_iff
import Theorems.hex_ba.hex_84.Thm_GlobalTheory_ThetaValueIdentityCompare_isBaseChange_iff
import Theorems.hex_c1.hex_47.Thm_GlobalTheory_ThetaValueIdentityCompare_firstForm_iff_secondForm
import Theorems.hex_b8.hex_a9.Thm_GlobalTheory_ThetaValueIdentityCompare_second_iff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_2b.hex_bd.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_nab_zCast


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
open GlobalTheory GlobalTheory.ThetaValueIdentityCompare
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Pj
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections
open GlobalTheory.IndefiniteRowSideFullHecke.ThetaValueRamifiedExtension
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.ThetaValueIdentityCompare
theorem _root_.solution (hFin : ThValFinExtSplitSt) (hCI : Formalism.MainNotions.ModuliIntegralCharts.H1.ChartIndepSt2) (hG : GermChartSplitFibre) :
    ThetaValueIdentity := by
  refine second_iff.2 ((firstForm_iff_secondForm _).1 ?_)
  intro D T h j hj _ nab hnab w x P hP f hf Tc io yI e la ho hy hM
  obtain ⟨Tc', iT, e', he', hval, yI', hy', hsplit, hrest⟩ :=
    hFin D T h j hj nab ⟨inferInstance, hnab⟩ w x P hP f hf Tc io yI hy
  letI := io.toAlgebra
  letI := (iT.comp io).toAlgebra
  obtain ⟨φ, F, hφ, hmap, hV, hth⟩ := hrest
  have ho' : OverLa la Tc'.V (iT.comp io) (e' * e) := (overLa_iff ho hy iT _).2 ⟨e', ⟨he', hval⟩, rfl⟩
  obtain ⟨C₀, hgerm₀, hval₀⟩ := hnab.2 Tc'.Fr yI'.1
  obtain ⟨C, g, hgG, hgI⟩ := hG D T h j hj hnab.1 Tc' (iT.comp io) yI' (e' * e) la ho' hy' hM hsplit x F hV
  choose g₀ hg₀ using fun b => hgerm₀ (T.Q.l.M ^ 2) (zCast (T.Q.Xo j).univ.t.G (natCast_sq T.Q.l.M) (F b))
  have hci := hCI D.host.E T.Q.H (T.Q.Dw j) T.Q.l (T.Q.Xo j) T.Q.c hnab.1 Tc'.Fr yI'.1 C₀ C.ch (T.Q.l.M ^ 2) w.n
    (fun b => zCast (T.Q.Xo j).univ.t.G (natCast_sq T.Q.l.M) (F b)) g₀ g hg₀ hgG (wtA w) P hP
  have hte : thExpr (T.Q.Xo j) T.Q.c nab yI'.1 P F =
      algebraMap T.Q.c.F Tc'.Fr (((T.Q.l.M : T.Q.c.F) ^ P.totalDegree)⁻¹) *
        Formalism.MainNotions.ModuliIntegralCharts.H1.chartVal C₀ (T.Q.l.M ^ 2) g₀ P := by
    unfold thExpr Formalism.MainNotions.ModuliIntegralCharts.H1.chartVal
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun b _ => ?_
    exact (nab_zCast nab yI'.1 (natCast_sq T.Q.l.M) (F b) (colOf m b)).trans (hval₀ _ _ _ (hg₀ b) _)
  refine ⟨Tc', iT, e' * e, yI', ho', hy', ⟨(isBaseChange_iff iT yI yI').2 ⟨φ, hφ, hmap⟩, hsplit⟩, C, F, g, hV, hgG,
    hgI, ?_⟩
  rw [hth, hte, hci]
  refine congrArg _ ?_
  unfold Formalism.MainNotions.ModuliIntegralCharts.H1.chartVal
  rw [MvPolynomial.support_map_of_injective P (iT.comp io).injective]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.coeff_map]
  rfl
end GlobalTheory.ThetaValueIdentityCompare
