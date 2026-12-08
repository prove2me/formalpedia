-- Prove2me | solution 1 for GlobalTheory.Mem.Df.Model.cx_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T01:40:35.368435+00:00
-- url     : https://prove2.me/submissions/1d9026ff-9b46-4301-a20b-76721ffcea99

import Mathlib
import Definitions.hex_69.hex_87.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SameForm
import Definitions.hex_93.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsOkPins
import Definitions.hex_40.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteDetermining
import Definitions.hex_a8.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResCharConj
import Definitions.hex_2e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevOkTwists
import Definitions.hex_9b.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNonnegShaOK
import Definitions.hex_8b.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyNStageProvisional
import Definitions.hex_78.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPrimeWindow
import Definitions.hex_53.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteBaseDataAdmissible
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Definitions.hex_bb.hex_e4.Def_Formalism_LocalToGlobal_Columns_RowFormsNZ
import Definitions.hex_f0.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NontrivialReferenceForms
import Theorems.hex_33.hex_0a.Thm_GlobalTheory_Mem_Df_Model_basis_cx
import Theorems.hex_56.hex_9c.Thm_Formalism_L2_Col_MtildeH_good
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_cb.hex_a8.Thm_GlobalTheory_Mem_Col2_toMtilde_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.RowsRestModel
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Df GlobalTheory.Mem.Df.Model
attribute [local instance] GlobalTheory.Mem.Col2.starE
variable {B : Base} {X : PreX B.toPre} (I : TC B X) (l : I.Laws) (hX : B.fields.Ok)
set_option maxHeartbeats 1000000
namespace GlobalTheory.Mem.Df.Model
theorem _root_.solution (a : I.ι) : ∃ j : (MtHL I hX a).V →ₛₗ[B.embLL] MtCx I a, (∀ x, j x = toCx I hX a x) ∧ Function.Injective j ∧
    (MtHL I hX a).Good ∧ LinearIndependent ℂ (fun i => j ((MtHL I hX a).b i)) ∧
    Submodule.span ℂ (Set.range fun i => j ((MtHL I hX a).b i)) = ⊤ := by
  have h1 := basis_cx (X := B.fields) (Pr := B.primes X) B.wts I.Ch hX I.sel (I.tup a) I.Ps B.embLL
  have h2 := toMtilde_injective (X := B.fields) (Pr := B.primes X) B.wts I.Ch I.sel (I.tup a) I.Ps B.embLL
  have h3 := MtildeH_good (X := B.fields) (Pr := B.primes X) B.wts I.Ch hX I.sel (I.tup a) I.Ps
  exact ⟨toMtP (X := B.fields) (Pr := B.primes X) B.wts I.Ch I.sel (I.tup a) I.Ps B.embLL, fun _ => rfl, h2, h3, h1⟩
end GlobalTheory.Mem.Df.Model
