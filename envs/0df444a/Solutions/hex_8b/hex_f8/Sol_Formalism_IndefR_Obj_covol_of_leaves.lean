-- Prove2me | solution 1 for Formalism.IndefR.Obj.covol_of_leaves
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:17:32.415818+00:00
-- url     : https://prove2.me/submissions/d7bf0e89-f758-43a5-90c6-08b1bda215ff

import Definitions.hex_ea.hex_c0.Def_Formalism_LocalToGlobal_IndefiniteReal_LeafObjects_MirabolicInclusion
import Definitions.hex_ab.hex_0f.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_SlopeBoundSingleLiftOfDefinitions
import Definitions.hex_1c.hex_93.Def_Formalism_LocalToGlobal_IndefiniteReal_LeafObjects_LatticeFramesAtBaseLevel
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_d1.hex_38.Thm_Formalism_L2_Indef_Tree_slope_bound_of_conditions


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Obj
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.DivisionValues Formalism.IndefR.Links Formalism.IndefR.Arith
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
attribute [instance] SlopeArithmeticParameters.fι SlopeArithmeticParameters.nι
variable (R : RealDat D A Ks) (F : Face D A) (I : OnIn R) (J : SlopeArithmeticParameters R) (hd : NeZero D.host.d)
namespace Formalism.IndefR.Obj
theorem _root_.solution (Ca Cb Cf Cc C1 Cm Cn : ℝ) (hCa : 0 ≤ Ca) (hCb : 0 ≤ Cb) (hCf : 0 ≤ Cf) (hCc : 0 ≤ Cc)
    (hC1 : 0 ≤ C1) (hCm : 0 ≤ Cm) (C CH : ℝ) (hC : C = slopeBoundConstant Ca Cb Cf Cc C1 Cm)
    (hL : SlopeBoundConditions R F I J hd Ca Cb Cf Cc C1 Cm Cn) (hD : 0 < (Sb R F).D) (hdW : ∀ j, (Sb R F).dW j = (Sb R F).D)
    (hF : (Sb R F).Frames) (hT : ScaleTies (F.fc (R.toCx F).zs).Z (slopeParameters R F I J hd) (liftSlopeData R F I J hd)) :
    R.LCovol F C CH := by
  subst hC
  exact slope_bound_of_conditions Ca Cb Cf Cc C1 Cm Cn hCa hCb hCf hCc hC1 hCm (Sb R F) (F.fc (R.toCx F).zs).Z CH
    (slopeParameters R F I J hd) (liftSlopeData R F I J hd) (latticeFramesAtBaseLevel R F J) hL.kl hL.cn hL.fe hL.diff hL.norm hL.page hL.fac hL.degFlat
    hL.exportL hL.cut hL.shareBad hL.badRows hL.muN hL.lam hL.record hL.note2 hL.measure hL.def0 hL.root hL.flat hL.deg
    hL.rho hL.share hL.small hL.means hL.hs hL.sum hL.i13 hL.eps hL.descent hL.ph hL.gmin hL.compParams hD hdW hF hT
end Formalism.IndefR.Obj
