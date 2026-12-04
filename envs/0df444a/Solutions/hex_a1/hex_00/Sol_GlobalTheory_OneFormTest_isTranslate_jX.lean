-- Prove2me | solution 1 for GlobalTheory.OneFormTest.isTranslate_jX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:28:49.588183+00:00
-- url     : https://prove2.me/submissions/4a6ef430-5479-4603-8279-ab123ec4e312

import Mathlib
import Definitions.hex_04.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemRangeToF
import Definitions.hex_a6.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassPresExtMemExtBijIsom
import Definitions.hex_90.hex_ff.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TranslateRepresentations
import Definitions.hex_51.hex_68.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_DownUpLambdaOperators
import Definitions.hex_97.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalOfRowTestOfScalar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Module NumberField
open scoped InnerProductSpace Matrix
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx Formalism.BasicNotions Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult
open GlobalTheory GlobalTheory.OneFormTest
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A)
namespace GlobalTheory.OneFormTest
theorem _root_.solution (hred : R.grp_red_R) (hj : R.models_jX) (t : T) (g : G) (x : (A.MtildeCSD t).Forms) :
    GlobalTheory.IndefiniteRowSideFullHecke.TranslateRepresentations.IsTranslate D.sp.X' R.βX (R.datXt t) (R.eG g) ((R.HX t).e (R.jX t x))
      ((R.HX t).e (R.jX t (A.leftGroupActionRight t g x))) := by
  have e1 := hj t x
  have e2 := hj t (A.leftGroupActionRight t g x)
  unfold GlobalTheory.IndefiniteRowSideFullHecke.TranslateRepresentations.IsTranslate
  refine ⟨?_, fun κ hκ h => ?_⟩
  · obtain ⟨q, hq⟩ := (R.B.R t).act_tie.red_surj g
    exact ⟨q, (hred t q).symm.trans (congrArg R.eG hq)⟩
  · have h1 : (R.B.R t).act_tie.red κ = g := R.eG.injective ((hred t κ).trans hκ)
    have h2 := ((e2.trans ((R.B.R t).act_tie.act_eq g κ h1 x)).trans
      (congrArg (Bridge.g0Act (levEnv D.sp.X' R.βX (R.datXt t)).ch κ) e1.symm))
    exact congrFun h2 h
end GlobalTheory.OneFormTest
