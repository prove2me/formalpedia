-- Prove2me | solution 1 for GlobalTheory.TwInputs.Move.SameGeo.chrEq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T06:23:29.297622+00:00
-- url     : https://prove2.me/submissions/59492a3b-b9ee-45dd-8127-3691bb1c6916

import Mathlib
import Definitions.hex_75.hex_19.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SameSetup
import Definitions.hex_78.hex_73.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsClassSystem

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
namespace SameGeo
theorem _root_.solution (h : SameGeo D D') {c : (AE D)ˣ →* Circle} {c' : (AE D')ˣ →* Circle} (hc : HEq c c')
    {χ : Formalism.L2.Host.HChar D.host.E} {χ' : Formalism.L2.Host.HChar D'.host.E} (hχ : HEq χ χ') (g : ChrEq c χ) : ChrEq c' χ' := by
  ((
    obtain ⟨a1_mx, a2_mx, a3_mx, a4_mx, a5_mx, a6_mx, a7_mx⟩ := h
    cases D with | mk R_mx host_mx sp_mx vol_mx volp_mx what₂_mx eTau_mx hc_mx => ?_
    cases D' with | mk R'_mx host'_mx sp'_mx vol'_mx volp'_mx rows'_mx eTau'_mx hc'_mx => ?_
    dsimp only at a1_mx a2_mx a3_mx a4_mx a5_mx a6_mx a7_mx
    subst a1_mx; subst a2_mx; subst a3_mx
    cases what₂_mx; cases rows'_mx
    dsimp only at a4_mx a5_mx a6_mx a7_mx
    subst a4_mx; subst a5_mx; subst a6_mx; subst a7_mx))
  subst hc; subst hχ
  exact g
end SameGeo
end GlobalTheory.TwInputs.Move
