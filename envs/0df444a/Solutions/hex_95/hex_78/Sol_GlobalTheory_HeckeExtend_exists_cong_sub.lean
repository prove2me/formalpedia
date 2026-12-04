-- Prove2me | solution 1 for GlobalTheory.HeckeExtend.exists_cong_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:17:31.283439+00:00
-- url     : https://prove2.me/submissions/93cae079-e525-49f9-9fb9-78da6c8fa9dc

import Mathlib
import Definitions.hex_05.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntFOneMul
import Definitions.hex_a8.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsOpenKerFinIdele
import Definitions.hex_90.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCongruenceKernelIdeleCharacterTrivialAtInf
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_2d.hex_4b.Thm_GlobalTheory_AdLat_OpenLat_exists_nsmul_adele
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_ed.hex_4f.Thm_GlobalTheory_SplitHecke_IntM_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix Topology
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF GlobalTheory.HeckeExtend
noncomputable section
open GlobalTheory GlobalTheory.HeckeExtend
variable (F : Type) [Field F] [NumberField F]
namespace GlobalTheory.HeckeExtend
theorem _root_.solution (K : Set (Af F)ˣ) (hK : K ∈ 𝓝 1) : ∃ M : ℕ, 0 < M ∧ ∀ u : (Af F)ˣ,
    (∃ c : Af F, (∀ v, c v ∈ v.adicCompletionIntegers F) ∧ (u : Af F) - 1 = M • c) →
    (∃ c : Af F, (∀ v, c v ∈ v.adicCompletionIntegers F) ∧ ((u⁻¹ : (Af F)ˣ) : Af F) - 1 = M • c) → u ∈ K := by
  rw [Units.isInducing_embedProduct.nhds_eq_comap, Filter.mem_comap] at hK
  obtain ⟨T, hT, hTK⟩ := hK
  obtain ⟨T1, hT1, T2, hT2, hTT⟩ := mem_nhds_prod_iff.1 hT
  have hf : Continuous fun b : Af F => 1 + b := continuous_const.add continuous_id
  have h1 : (fun b : Af F => 1 + b) ⁻¹' T1 ∈ 𝓝 0 :=
    hf.continuousAt.preimage_mem_nhds (by rw [add_zero]; exact hT1)
  have h2 : (fun b : Af F => MulOpposite.op (1 + b)) ⁻¹' T2 ∈ 𝓝 0 :=
    (MulOpposite.continuous_op.comp hf).continuousAt.preimage_mem_nhds
      (by rw [Function.comp_apply, add_zero]; exact hT2)
  obtain ⟨N, hN, hNW⟩ := GlobalTheory.AdLat.OpenLat.exists_nsmul_adele F _ (Filter.inter_mem h1 h2)
  refine ⟨N, hN, fun u ⟨a, ha, e⟩ ⟨b, hb, e'⟩ => hTK (hTT ⟨?_, ?_⟩)⟩
  · change (u : Af F) ∈ T1
    rw [eq_add_of_sub_eq' e]; exact (hNW a ha).1
  · change MulOpposite.op ((u⁻¹ : (Af F)ˣ) : Af F) ∈ T2
    rw [eq_add_of_sub_eq' e']; exact (hNW b hb).2
end GlobalTheory.HeckeExtend
