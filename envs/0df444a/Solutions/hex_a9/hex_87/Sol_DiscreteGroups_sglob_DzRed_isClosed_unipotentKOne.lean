-- Prove2me | solution 1 for DiscreteGroups.sglob.DzRed.isClosed_unipotentKOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T02:52:53.154033+00:00
-- url     : https://prove2.me/submissions/691e1e63-cc1e-4da1-a3c4-45ba76e72076

import Mathlib
import Definitions.hex_3c.hex_81.Def_Development_DiscreteGroups_GlobalIrreducibility_DzIsoKO
import Definitions.hex_fa.hex_be.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ValuationDetOfMemKO
import Definitions.hex_11.hex_38.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasExponentZeroIff_7c7b69a025385da3
import Definitions.hex_16.hex_11.Def_Development_DiscreteGroups_GlobalIrreducibility_DzRedInt
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_ec.hex_83.Thm_Formalism_L2_NC_HC_At_mul
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_26.hex_69.Thm_GlobalTheory_GLp_ParInd_InQ_mul
import Theorems.hex_4b.hex_08.Thm_GlobalTheory_HeckeGal_IsLAdicOf_mul
import Theorems.hex_ba.hex_de.Thm_GlobalTheory_LocGL_IsTameLift_mul
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_52.hex_44.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_mul
import Theorems.hex_61.hex_23.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_mul
import Theorems.hex_f8.hex_ed.Thm_GlobalTheory_Mem_Chr_HChar_ResEta_mul
import Theorems.hex_89.hex_51.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_mul
import Theorems.hex_ee.hex_fe.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_mul
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_StepData_IntM_mul
import Theorems.hex_d2.hex_9a.Thm_GlobalTheory_StepData_isOpen_KOne
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel GlobalTheory.GLp GlobalTheory.GLq GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocLanglands
open scoped Pointwise
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzRed
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
local notation "NK₁[" k ", " m "]" =>
  ((unipB k (Fin m) : Set (GL (Fin m) k)) * (KOne k (Fin m) : Set (GL (Fin m) k)))
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {m : ℕ}
namespace DiscreteGroups.sglob.DzRed
theorem _root_.solution : IsClosed NK₁[k, m] := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  rw [Set.mem_compl_iff] at hx
  have hU : IsOpen ((fun y : GL (Fin m) k => x⁻¹ * y) ⁻¹' (KOne k (Fin m) : Set (GL (Fin m) k))) :=
    (GlobalTheory.StepData.isOpen_KOne (k := k) (n := Fin m)).preimage (continuous_const.mul continuous_id)
  have hx1 : x ∈ (fun y : GL (Fin m) k => x⁻¹ * y) ⁻¹' (KOne k (Fin m) : Set (GL (Fin m) k)) := by
    show x⁻¹ * x ∈ KOne k (Fin m)
    rw [inv_mul_cancel]
    exact (KOne k (Fin m)).one_mem
  refine Filter.mem_of_superset (hU.mem_nhds hx1) ?_
  intro y hy
  rw [Set.mem_compl_iff]
  intro hyS
  have hy' : x⁻¹ * y ∈ KOne k (Fin m) := hy
  obtain ⟨a, ha, b, hb, e⟩ := Set.mem_mul.1 hyS
  apply hx
  refine Set.mem_mul.2 ⟨a, ha, b * (x⁻¹ * y)⁻¹, (KOne k (Fin m)).mul_mem hb ((KOne k (Fin m)).inv_mem hy'), ?_⟩
  rw [← mul_assoc, e, mul_inv_rev, inv_inv, mul_inv_cancel_left]
end DiscreteGroups.sglob.DzRed
