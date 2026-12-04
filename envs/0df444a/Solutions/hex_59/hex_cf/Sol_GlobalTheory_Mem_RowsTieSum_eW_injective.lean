-- Prove2me | solution 1 for GlobalTheory.Mem.RowsTieSum.eW_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T12:49:36.251006+00:00
-- url     : https://prove2.me/submissions/91b447ef-91fa-4cb7-abe6-e0b4a5214335

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_b8.hex_67.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PlaceCharacterEqReferenceIff
import Theorems.hex_aa.hex_e3.Thm_GlobalTheory_Mem_injective_of_norm_sq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.Mem
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
open GlobalTheory.Mem.RowsTieSum
variable {R : RealDat D A Ks} {F : Face D A} {X0 : BaseLevelRowSide D} (Y : RowsTieSum R F X0)
namespace GlobalTheory.Mem.RowsTieSum
theorem _root_.solution (i : Fin D.R.m) : Function.Injective (Y.eW i) := injective_of_norm_sq _ (Y.eW_norm i)
end GlobalTheory.Mem.RowsTieSum
