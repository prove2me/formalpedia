-- Prove2me | solution 1 for GlobalTheory.WeilDeligne.exists_proj_of_iSupIndep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:26:07.566551+00:00
-- url     : https://prove2.me/submissions/3913bd10-ebb1-4d86-9a9f-c27363e2c9fa

import Mathlib
import Definitions.hex_84.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MonodromyZeroOfWeilDeligneRepClassIff
import Definitions.hex_51.hex_13.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPurePairIffMonodromyFiltration

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Module GlobalTheory.WeilDeligne
open GlobalTheory GlobalTheory.WeilDeligne
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {U : ℤ → Submodule K V}
  {N : End K V}
namespace GlobalTheory.WeilDeligne
theorem _root_.solution (hi : iSupIndep U) (ht : ⨆ i, U i = ⊤) :
    ∃ p : ℤ → End K V, (∀ d v, p d v ∈ U d) ∧ (∀ d, ∀ v ∈ U d, p d v = v) ∧
      (∀ d e, e ≠ d → ∀ v ∈ U e, p d v = 0) ∧
      ∀ (S : Submodule K V) (v : V), (∀ d, p d v ∈ S) → v ∈ S := by
  classical
  let := (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hi ht).chooseDecomposition
  refine ⟨fun d => (U d).subtype ∘ₗ DirectSum.component K ℤ (fun i => U i) d ∘ₗ
    (DirectSum.decomposeLinearEquiv U).toLinearMap, fun d v => Subtype.coe_prop _,
    fun d v hv => DirectSum.decompose_of_mem_same U hv,
    fun d e hed v hv => DirectSum.decompose_of_mem_ne U hv hed, fun S v hv => ?_⟩
  rw [← DirectSum.sum_support_decompose U v]
  exact S.sum_mem fun d _ => hv d
end GlobalTheory.WeilDeligne
