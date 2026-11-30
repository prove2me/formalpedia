-- Prove2me | solution 1 for GlobalTheory.QSA.Grp.closure_normOneProducts_subgroup_properties
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T03:55:46.261652+00:00
-- url     : https://prove2.me/submissions/8d5617ce-48c5-47ae-9939-19b39c852fb5

import Mathlib
import Definitions.hex_a3.hex_60.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OneMemH0WeightZero
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_48.hex_43.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms
import Definitions.hex_13.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosureNormOneProductsSubgroupProperties
import Theorems.hex_33.hex_22.Thm_GlobalTheory_QSA_Grp_cont_mul
import Theorems.hex_2f.hex_52.Thm_GlobalTheory_QSA_Grp_cont_star
import Theorems.hex_3d.hex_a4.Thm_GlobalTheory_QSA_Grp_cont_nrm
import Theorems.hex_c6.hex_00.Thm_GlobalTheory_QSA_Grp_cont_conj
import Theorems.hex_ba.hex_ba.Thm_GlobalTheory_QSA_Grp_nrm_of_mem
import Theorems.hex_20.hex_a8.Thm_GlobalTheory_QSA_Grp_mul_mem
import Theorems.hex_ef.hex_95.Thm_GlobalTheory_QSA_Grp_star_mem
import Theorems.hex_e8.hex_9b.Thm_GlobalTheory_QSA_Grp_conj_mem
import Theorems.hex_78.hex_32.Thm_GlobalTheory_QSA_Grp_t2Space_adeleRing_numberField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.QSA GlobalTheory.Published
open Matrix
open scoped Quaternion Topology TensorProduct
open GlobalTheory GlobalTheory.QSA GlobalTheory.QSA.Grp
namespace GlobalTheory.QSA.Grp
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (a b : F) (ε : AF F), ε * ε = ε →
    (∀ x ∈ closure (H0 (a := a) (b := b) ε), ∀ y ∈ closure (H0 (a := a) (b := b) ε),
      x * y ∈ closure (H0 (a := a) (b := b) ε)) ∧
    (∀ x ∈ closure (H0 (a := a) (b := b) ε), star x ∈ closure (H0 (a := a) (b := b) ε)) ∧
    (∀ δ δ' : ℍ[F, a, b], δ * δ' = 1 → ∀ x ∈ closure (H0 (a := a) (b := b) ε),
      rat δ * x * rat δ' ∈ closure (H0 (a := a) (b := b) ε)) ∧
    (∀ x ∈ closure (H0 (a := a) (b := b) ε), nrm x = 1) := by
  intro F _ _ a b ε _
  haveI := t2Space_adeleRing_numberField F
  refine ⟨fun x hx y hy => ?_, fun x hx => ?_, fun δ δ' hδ x hx => ?_, fun x hx => ?_⟩
  · exact map_mem_closure₂ cont_mul hx hy fun u hu v hv => mul_mem hu hv
  · exact map_mem_closure cont_star hx fun u hu => star_mem hu
  · have hc : Continuous fun y : DA F a b => rat δ * y * rat δ' := cont_conj (rat δ) (rat δ')
    have hm : Set.MapsTo (fun y : DA F a b => rat δ * y * rat δ') (H0 ε) (H0 ε) :=
      fun u hu => conj_mem hδ hu
    have key := map_mem_closure (x := x) hc hx hm
    exact key
  · have hcl : IsClosed {y : DA F a b | nrm y = 1} := isClosed_eq cont_nrm continuous_const
    exact closure_minimal (fun y hy => nrm_of_mem hy) hcl hx
end GlobalTheory.QSA.Grp
