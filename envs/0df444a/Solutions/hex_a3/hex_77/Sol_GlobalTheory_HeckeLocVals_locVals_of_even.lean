-- Prove2me | solution 1 for GlobalTheory.HeckeLocVals.locVals_of_even
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:17:31.68707+00:00
-- url     : https://prove2.me/submissions/c09c36eb-7957-44d1-be16-cde947891789

import Mathlib
import Definitions.hex_f1.hex_87.Def_Formalism_LocalToGlobal_UnitaryNorms_CharExVal
import Definitions.hex_b7.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterFiniteIdeleValueMemField
import Definitions.hex_7f.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryRationalInfTypeSubgroupAndInfTypeUnique
import Definitions.hex_62.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInterOfSubfield
import Theorems.hex_cd.hex_c0.Thm_GlobalTheory_HeckeLocVals_inf_mem_of_even
import Theorems.hex_a7.hex_05.Thm_GlobalTheory_HeckeLocVals_exists_inter_of_subfield
import Theorems.hex_ca.hex_7c.Thm_GlobalTheory_HeckeLocVals_algType_of_even
import Theorems.hex_9c.hex_df.Thm_Formalism_L2_Host_CharEx_algValsFin
import Theorems.hex_e0.hex_6f.Thm_GlobalTheory_HeckeValField_loc_mem
import Theorems.hex_5f.hex_f5.Thm_GlobalTheory_HeckeValField_mem_unitsIn
import Theorems.hex_fe.hex_3a.Thm_GlobalTheory_Mem_Fld_valueField_le_iff
import Theorems.hex_cb.hex_aa.Thm_algValsFin


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host
open GlobalTheory GlobalTheory.HeckeLocVals
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.HeckeLocVals
theorem _root_.solution {I : Type} [Fintype I] {φ : I → E →+* ℂ} {c : I → ℤ} {χ : HChar E}
    (h : χ.HasInf φ (fun i => 2 * c i)) :
    ∃ M : IntermediateField ℚ ℂ, FiniteDimensional ℚ M ∧ ∀ v x, ((χ.loc v x : ℂˣ) : ℂ) ∈ M := by
  obtain ⟨m, hm⟩ := algType_of_even h
  obtain ⟨C, hC, hv⟩ := CharEx.algValsFin E χ 0 m hm
  obtain ⟨C', hC', hCC⟩ := exists_inter_of_subfield C
  refine ⟨C' ⊔ embField E, inferInstance, fun v x => ?_⟩
  have hle : GlobalTheory.Mem.Fld.valueField χ 0 ≤ C' ⊔ embField E := by
    rw [GlobalTheory.Mem.Fld.valueField_le_iff]
    intro w hw
    obtain ⟨y, hy⟩ := hv w hw
    exact ⟨⟨y, le_sup_left (a := C') (hCC y.2)⟩, hy⟩
  exact GlobalTheory.HeckeValField.mem_unitsIn.1
    (GlobalTheory.HeckeValField.loc_mem χ hle (fun k => le_sup_right (a := C') (inf_mem_of_even h k)) v x)
end GlobalTheory.HeckeLocVals
