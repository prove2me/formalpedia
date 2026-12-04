-- Prove2me | solution 1 for GlobalTheory.OneForm.ratMu_principal_of_whittaker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T07:18:07.743482+00:00
-- url     : https://prove2.me/submissions/b5db4acb-2aeb-4825-a4d3-e0a5a165a675

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_bc.hex_9c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspidalInducedCharacter
import Definitions.hex_22.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalIdempotentCharacters
import Definitions.hex_20.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneVectorOfMultiplicityOne
import Theorems.hex_37.hex_fb.Thm_GlobalTheory_OneForm_ratMu_principal
import Theorems.hex_87.hex_06.Thm_GlobalTheory_OneForm_oneVector_of_whittaker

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
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx
open GlobalTheory GlobalTheory.OneForm
open Formalism.BasicNotions Formalism.IndefR.Links
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
namespace GlobalTheory.OneForm
theorem _root_.solution {s : ℕ} (hOk : A.fam.Ok s) (R : RealDat D A Ks) (F : Face D A)
    (hW : GlobalTheory.IndefiniteRowSideFullHecke.CuspidalInducedCharacter.OneWhittakerVector) (hlev : R.grp_levels F) (hind : GoodInduced R)
    (heq : ThetaEquivariant (R.toCx F) (R.gEx F))
    (h2 : (R.toCx F).H2 F.cr false) (h2' : (R.toCx (principalFace F)).H2 (principalFace F).cr false)
    (hr : (R.toCx F).RATmu F.cr false) :
    (R.toCx (principalFace F)).RATmu (principalFace F).cr false :=
  ratMu_principal hOk R F (oneVector_of_whittaker R F hW hlev hind) heq h2 h2' hr
end GlobalTheory.OneForm
