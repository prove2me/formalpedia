-- Prove2me | solution 1 for GlobalTheory.Mem.DivInhab.ramEmb_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T03:25:33.671619+00:00
-- url     : https://prove2.me/submissions/f5a29fc2-ed4b-41dc-bc9c-2d36effdd983

import Mathlib
import Definitions.hex_0b.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NuInRange
import Definitions.hex_4d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoordMapBasisFun
import Definitions.hex_22.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeEmbeddingMemUnitGroup
import Theorems.hex_a9.hex_11.Thm_GlobalTheory_Mem_DivInhab_map_eq_sum
import Theorems.hex_54.hex_d5.Thm_GlobalTheory_Mem_DivInhab_linearIndependent_map
import Theorems.hex_9b.hex_e7.Thm_GlobalTheory_Mem_DivInhab_mem_span_ker
import Theorems.hex_58.hex_ec.Thm_GlobalTheory_Mem_DivInhab_Nm_rat
import Theorems.hex_7d.hex_5e.Thm_GlobalTheory_Mem_DivInhab_lattice_embedding_mem_unit_group
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField Matrix
open scoped ComplexOrder
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.DivInhab
variable {R : Ranks} {LL : Type} [Field LL] [NumberField LL] [StarRing LL] {embLL : LL →+* ℂ}
  {Pl : Rows.Places LL} {Tau : Type} [Fintype Tau] {hc : Tau → HCParam R}
  {C : ColumnChain R Tau hc} {A : ColumnsAtT R C} {P : PeriodMap R C}
  (M : MemberForms LL embLL Pl Tau hc C A P)
namespace GlobalTheory.Mem.DivInhab
theorem _root_.solution {κ : Type} [Fintype κ] (c : Module.Basis κ LL M.ramSub) :
    LinearIndependent ℂ (fun i => ramEmb M (c i)) ∧ Submodule.span ℂ (Set.range fun i => ramEmb M (c i)) = ⊤ := by
  refine ⟨LinearIndependent.of_comp A.Mram.subtype ?_, ?_⟩
  · exact linearIndependent_map (M.emb 0) (M.lat 0).b (M.emb_basis 0).1
      (c.linearIndependent.map' M.ramSub.subtype M.ramSub.ker_subtype)
  · apply Submodule.map_injective_of_injective A.Mram.injective_subtype
    rw [Submodule.map_subtype_top]
    refine le_antisymm (Submodule.map_subtype_le _ _) fun φ hφ => ?_
    have h1 : φ ∈ Submodule.span ℂ (Set.range fun i => M.emb 0 ((M.lat 0).b i)) := by
      rw [(M.emb_basis 0).2, M.Fi_zero]; exact hφ.1
    have h2 := mem_span_ker (M.emb 0) (M.lat 0).b (M.emb_basis 0).1 A.Nm (Nm_rat M) h1
      (fun v => (Submodule.mem_iInf _).1 hφ.2 v)
    refine Submodule.span_le.2 ?_ h2
    rintro _ ⟨x, hx, rfl⟩
    have hx' : x ∈ M.ramSub := ⟨lattice_embedding_mem_unit_group M x, (Submodule.mem_iInf _).2 hx⟩
    refine ⟨ramEmb M ⟨x, hx'⟩, ?_, rfl⟩
    rw [map_eq_sum (ramEmb M) c]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
end GlobalTheory.Mem.DivInhab
