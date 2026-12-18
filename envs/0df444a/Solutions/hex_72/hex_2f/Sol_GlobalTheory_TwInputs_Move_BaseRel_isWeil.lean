-- Prove2me | solution 1 for GlobalTheory.TwInputs.Move.BaseRel.isWeil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T06:23:25.5486+00:00
-- url     : https://prove2.me/submissions/c22835fe-d2e9-4bcb-aa6d-9da6dfb6e354

import Mathlib
import Definitions.hex_75.hex_19.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SameSetup
import Definitions.hex_78.hex_73.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsClassSystem
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries GlobalTheory.SeriesTie GlobalTheory.TwInputs GlobalTheory.TwInputs.Move
open Formalism.MainNotions.IntegralHeckeForms (TwOK ClsQ HkIdx V0 Fm0 FullRk SgJ BasisOf)
open Formalism.L2.Host (embLL0 CharFrame)
open GlobalTheory.TwSys GlobalTheory.TwAll GlobalTheory.SupLaw GlobalTheory.LiftLeaf
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TwInputs GlobalTheory.TwInputs.Move
variable {D D' : D7}
namespace GlobalTheory.TwInputs.Move
namespace BaseRel
theorem _root_.solution (h : SameGeo D D') {S T : HSp D} {S' T' : HSp D'} (hS : HEq S S') (hT : HEq T T') {B : Base S T}
    {B' : Base S' T'} (r : BaseRel B B') {ν : (AE D)ˣ →* Circle} {ν' : (AE D')ˣ →* Circle} (hν : HEq ν ν')
    {ω : PairRep S T} {ω' : PairRep S' T'} (hω : HEq ω ω') (g : B.IsWeil ν ω) : B'.IsWeil ν' ω' := by
  ((
    obtain ⟨a1_mx, a2_mx, a3_mx, a4_mx, a5_mx, a6_mx, a7_mx⟩ := h
    cases D with | mk R_mx host_mx sp_mx vol_mx volp_mx what₂_mx eTau_mx hc_mx => ?_
    cases D' with | mk R'_mx host'_mx sp'_mx vol'_mx volp'_mx rows'_mx eTau'_mx hc'_mx => ?_
    dsimp only at a1_mx a2_mx a3_mx a4_mx a5_mx a6_mx a7_mx
    subst a1_mx; subst a2_mx; subst a3_mx
    cases what₂_mx; cases rows'_mx
    dsimp only at a4_mx a5_mx a6_mx a7_mx
    subst a4_mx; subst a5_mx; subst a6_mx; subst a7_mx))
  subst hS; subst hT
  ((
    obtain ⟨hr_mx, ⟨_, _, _, _, _, _, _, _, _, _⟩, ⟨_, _, _⟩, ⟨_, _, _⟩, ⟨_, _, _, _, _, _⟩, _, _⟩ := B
    obtain ⟨hr'_mx, ⟨_, _, _, _, _, _, _, _, _, _⟩, ⟨_, _, _⟩, ⟨_, _, _⟩, ⟨_, _, _, _, _, _⟩, _, _⟩ := B'
    obtain ⟨⟨f1_mx, f2_mx, f3_mx, f4_mx, f5_mx, f6_mx, f7_mx, f8_mx, f9_mx, f10_mx⟩, ⟨g1_mx, g2_mx, g3_mx⟩, ⟨d1_mx, d2_mx, d3_mx⟩, ⟨w1_mx, w2_mx, w3_mx, w4_mx, w5_mx, w6_mx⟩, m1_mx, m2_mx⟩ := r
    dsimp only at f1_mx f2_mx f3_mx f4_mx f5_mx f6_mx f7_mx f8_mx f9_mx f10_mx g1_mx g2_mx g3_mx d1_mx d2_mx d3_mx w1_mx w2_mx w3_mx w4_mx w5_mx w6_mx m1_mx m2_mx
    subst f1_mx f2_mx f3_mx f4_mx f5_mx f6_mx f7_mx f8_mx f9_mx f10_mx g1_mx g2_mx g3_mx d1_mx d2_mx d3_mx w1_mx w2_mx w3_mx w4_mx w5_mx w6_mx m1_mx m2_mx))
  subst hν; subst hω
  refine ⟨g.1, g.2, g.3, g.4, g.5, fun p f a => ?_, fun x y w f a => g.7 x y w f ⟨a.1, a.2, a.3, a.4⟩,
    fun x hx y hy f a => g.8 x hx y hy f ⟨a.1, a.2, a.3, a.4⟩, fun f a => g.9 f ⟨a.1, a.2, a.3, a.4⟩,
    fun μ F h1 h2 p f a => g.10 μ F h1 h2 p f ⟨a.1, a.2, a.3, a.4⟩, fun e he x y h1 h2 z w h3 h4 => ?_⟩
  · have b := g.6 p f ⟨a.1, a.2, a.3, a.4⟩
    exact ⟨b.1, b.2, b.3, b.4⟩
  · obtain ⟨r, hr, h5⟩ := g.11 e he x y h1 h2 z w h3 h4
    exact ⟨r, hr, fun l h6 f a => h5 l (fun u hu f a => h6 u hu f ⟨a.1, a.2, a.3, a.4⟩) f ⟨a.1, a.2, a.3, a.4⟩⟩
end BaseRel
end GlobalTheory.TwInputs.Move
