-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.TC.ChTw.Match.LocForm.pullV_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:17:14.046211+00:00
-- url     : https://prove2.me/submissions/dcf406bc-4c06-4cd1-a560-550788247cc0

import Mathlib
import Definitions.hex_a3.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalCondMoveDecoratedLattice
import Definitions.hex_fc.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResidueEqZeroIff
import Definitions.hex_b7.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StepZeroTwistReferenceTupleEqId
import Definitions.hex_3d.hex_0d.Def_Formalism_LocalToGlobal_Columns_AdelicLemmas
import Definitions.hex_29.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalMoveClassRepIffLocalConditions

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.TC.ChTw GlobalTheory.Mem.Col2.TC.ChTw.Match Matrix
open scoped TensorProduct
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.TC.ChTw GlobalTheory.Mem.Col2.TC.ChTw.Match GlobalTheory.Mem.Col2.TC.ChTw.Match.LocForm
open GlobalTheory.Mem.Col2.LevRead
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [StarRing E]
  {n : ℕ}
namespace GlobalTheory.Mem.Col2.TC.ChTw.Match.LocForm
theorem _root_.solution {g : GL (Fin n) (AfE F E)} {N : Submodule (𝓞 E) (Sp E n)}
    (hg : Formalism.L2.Herm.Carries g (Formalism.L2.Col.stdLat E n) N) {x : Sp E n} (hx : x ∈ N) (i : Fin n) :
    Col2.pullV g x i ∈ RInt F E := by
  have h1 : (fun i => Formalism.UG.inclE (F := F) (FiniteAdeleRing (𝓞 F) F) (x i)) ∈ Formalism.L2.Herm.hatL (F := F) N :=
    Submodule.subset_span ⟨x, hx, rfl⟩
  exact (mem_latS_std _).1 ((hg _).1 h1) i
end GlobalTheory.Mem.Col2.TC.ChTw.Match.LocForm
