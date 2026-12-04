-- Prove2me | solution 1 for GlobalTheory.Mem.LiftForms.inner_jV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:27:49.595508+00:00
-- url     : https://prove2.me/submissions/735d2a91-9c90-401a-b286-c7e3f643128e

import Mathlib
import Definitions.hex_5e.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanRangeMulVec
import Definitions.hex_e2.hex_62.Def_Formalism_LocalToGlobal_Divisibility_RowSideTie
import Definitions.hex_f6.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMtTieCoord
import Theorems.hex_eb.hex_ff.Thm_GlobalTheory_classPres_extMem_extBij_isom


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.DivisionValues
open scoped InnerProductSpace Matrix
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.LiftForms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
variable {R : RealDat D A Ks} {F : Face D A}
namespace GlobalTheory.Mem.LiftForms
theorem _root_.solution (hC : R.Char F) (i : Fin D.R.m) (t : T) (f g : (A.MtCSD i t).Forms) :
    inner ℂ (R.jV i t f) (R.jV i t g) = D.what₂.embLL ((A.MtCSD i t).csum f g) := by
  refine ((hC.models.HV i t).2.2 _ _).trans ?_
  refine (congrArg₂ _ (hC.models.jV i t f) (hC.models.jV i t g)).trans ?_
  exact (GlobalTheory.classPres_extMem_extBij_isom _ _ _ _ _ _ _ _ _ _ (R.B.L i t).pres).2.2 f g
end GlobalTheory.Mem.LiftForms
