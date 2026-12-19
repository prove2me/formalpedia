-- Prove2me | solution 1 for GlobalTheory.Mem.R3.LiftCopy.holdsL_of_copy
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T00:30:09.530767+00:00
-- url     : https://prove2.me/submissions/058b21f4-5317-4415-b210-d4216431c846

import Mathlib
import Definitions.hex_ab.hex_5f.Def_P2M_NonzeroPlacesLifts_435d0cd3ea15
import Definitions.hex_2a.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CopyLIntegral
import Definitions.hex_c4.hex_74.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HoldsLOfCopy
import Theorems.hex_84.hex_f8.Thm_GlobalTheory_Mem_R3_LiftCopy_holdsL_back

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links
open Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Lev Formalism.L2.Pj Formalism.L2.Host
open GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Tr GlobalTheory.Mem.R3.Rw GlobalTheory.Mem.R3.DatCopy
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.LiftCopy
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {B : Base} {C : Cols B} {a : Late B C} (b : Late B C) {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type}
variable {Ks : Type} [Field Ks] [NumberField Ks] [iK : Algebra Ks a.D.what₂.LL]
variable {px : PreX B.toPre} {I : ColIn B px} {hX : B.fields.Ok} {Tw : Top.TwDat B} {Wt : Set B.places.Pl}
  (s : SameGrp a b) {z : Dat a.st I hX Tw Wt}
namespace GlobalTheory.Mem.R3.LiftCopy
theorem _root_.solution (h : HoldsL (copy b s z).R (copy b s z).F) : HoldsL z.R z.F := holdsL_back b (iK := z.alg) ((by with_unfolding_all exact (h :)))
end GlobalTheory.Mem.R3.LiftCopy
