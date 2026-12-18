-- Prove2me | solution 1 for GlobalTheory.TwInputs.Move.BaseRel.good
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T06:25:06.918983+00:00
-- url     : https://prove2.me/submissions/726680ff-661b-4c6f-b62c-44e6a30c34f9

import Mathlib
import Definitions.hex_75.hex_19.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SameSetup
import Definitions.hex_78.hex_73.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsClassSystem
import Theorems.hex_f6.hex_ee.Thm_GlobalTheory_TwInputs_Move_TwistRel_good
import Theorems.hex_99.hex_05.Thm_Formalism_BasicNotions_D7_NuFull_good
import Theorems.hex_23.hex_42.Thm_Formalism_BasicNotions_D7_RRFull_good
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_9c.hex_ba.Thm_Formalism_HC_Der_eta
import Theorems.hex_54.hex_a6.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_Iso_good
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_61.hex_a1.Thm_GlobalTheory_RealWeil_Sm_good
import Theorems.hex_0a.hex_02.Thm_GlobalTheory_SepPoints_MeetsFibres_inf
import Theorems.hex_73.hex_9d.Thm_GlobalTheory_TwistChoice_SameExport_good
import Theorems.hex_75.hex_af.Thm_UpperTheory_MUQ_even
import Theorems.hex_28.hex_be.Thm_UpperTheory_MU_even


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
    {B' : Base S' T'} (r : BaseRel B B') (g : B.Good) : B'.Good := by
  have gd := r.de.good h g.de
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
  have v := g.frame.vac.2
  refine ⟨g.even, g.odd, ⟨g.frame.1, g.frame.2, g.frame.3, g.frame.4, g.frame.5, g.frame.6, g.frame.7, g.frame.8, g.frame.vac.1, ?_⟩,
    gd, ⟨g.places.1, g.places.2, g.places.3⟩, ⟨g.wt.1, g.wt.2⟩, g.sig, g.sigOK, g.eta, g.hecke, g.real, g.unram, g.tame, g.inf⟩
  exact ⟨v.1, ⟨v.2.1, v.2.2, v.2.3, v.2.4⟩, v.3, v.4, v.5⟩
end BaseRel
end GlobalTheory.TwInputs.Move
