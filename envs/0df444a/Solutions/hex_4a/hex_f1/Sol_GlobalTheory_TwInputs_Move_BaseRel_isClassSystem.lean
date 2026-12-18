-- Prove2me | solution 1 for GlobalTheory.TwInputs.Move.BaseRel.isClassSystem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T06:23:22.404988+00:00
-- url     : https://prove2.me/submissions/7657eb38-77ea-4b56-b770-d49a71f1cfd3

import Mathlib
import Definitions.hex_75.hex_19.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SameSetup
import Definitions.hex_78.hex_73.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsClassSystem
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases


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
    {B' : Base S' T'} (r : BaseRel B B') {t : Twist D Circle} {t' : Twist D' Circle} (ht : TwistRel t t') {I I' : Type} (hI : I = I')
    {y : I → GA D S} {y' : I' → GA D' S'} (hy : HEq y y') (g : IsClassSystem S (B.levJ t) y) :
    IsClassSystem S' (B'.levJ t') y' := by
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
  obtain ⟨Q, chi, res⟩ := t
  obtain ⟨Q', chi', res'⟩ := t'
  obtain ⟨r1, r2, r3⟩ := ht
  cases r1; cases r2; cases r3
  subst hI; subst hy
  exact ⟨g.1, g.2, g.3⟩
end BaseRel
end GlobalTheory.TwInputs.Move
