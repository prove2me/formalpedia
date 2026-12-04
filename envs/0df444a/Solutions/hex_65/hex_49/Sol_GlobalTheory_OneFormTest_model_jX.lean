-- Prove2me | solution 1 for GlobalTheory.OneFormTest.model_jX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T11:19:42.971958+00:00
-- url     : https://prove2.me/submissions/f9d5e7a7-8384-4fe3-8b1e-ba760b0f850b

import Mathlib
import Definitions.hex_04.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemRangeToF
import Definitions.hex_a6.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassPresExtMemExtBijIsom
import Definitions.hex_90.hex_ff.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TranslateRepresentations
import Definitions.hex_51.hex_68.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_DownUpLambdaOperators
import Definitions.hex_97.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalOfRowTestOfScalar
import Theorems.hex_85.hex_82.Thm_GlobalTheory_OneFormTest_model_of_pres
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range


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
theorem _root_.solution (hH : R.models_HX) (hj : R.models_jX) (t : T) :
    (∀ x y : (A.MtildeCSD t).Forms, ⟪R.jX t x, R.jX t y⟫_ℂ = D.what₂.embLL ((A.MtildeCSD t).csum x.1 y.1)) ∧
      Function.Injective (R.jX t) ∧ Submodule.span ℂ (Set.range (R.jX t)) = ⊤ :=
  model_of_pres (S := A.MtildeCSD t) (R.B.R t).pres (R.HX t) (hH t) (R.jX t) (hj t)
end GlobalTheory.OneFormTest
