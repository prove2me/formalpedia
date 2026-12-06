-- Prove2me | solution 2 for GlobalTheory.OneFormTest.principal_of_rowTest_of_scalar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:55:07.641669+00:00
-- url     : https://prove2.me/submissions/db2fd810-780d-4995-bcfc-8d029d08ec35

import Mathlib
import Definitions.hex_04.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemRangeToF
import Definitions.hex_a6.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassPresExtMemExtBijIsom
import Definitions.hex_90.hex_ff.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TranslateRepresentations
import Definitions.hex_51.hex_68.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_DownUpLambdaOperators
import Definitions.hex_97.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalOfRowTestOfScalar
import Theorems.hex_33.hex_80.Thm_GlobalTheory_OneFormTest_th_surjective
import Theorems.hex_ca.hex_c4.Thm_GlobalTheory_OneFormTest_principal_of_rowTest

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
theorem _root_.solution {s : ℕ} (hOk : A.fam.Ok s) (hC : R.Char F) (hG : GlobalTheory.IndefiniteRowSideFullHecke.TranslateRepresentations.GEquiv R)
    (hT : GlobalTheory.IndefiniteRowSideFullHecke.RationalRowTestKernel.RowTestAt R F) (hB : GlobalTheory.IndefiniteRowSideFullHecke.DownUpLambdaOperators.Concl R) (hS : PartsSpan R) :
    (∀ t, Function.Bijective ((R.toCx (GlobalTheory.OneForm.principalFace F)).iC (GlobalTheory.OneForm.principalFace F).cr false t)) ∧
      (R.toCx (GlobalTheory.OneForm.principalFace F)).RATmu (GlobalTheory.OneForm.principalFace F).cr false :=
  principal_of_rowTest R F hOk hC hG hT (th_surjective R hB hS)
end GlobalTheory.OneFormTest
