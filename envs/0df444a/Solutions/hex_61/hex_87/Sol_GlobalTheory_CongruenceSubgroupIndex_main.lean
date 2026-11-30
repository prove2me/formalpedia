-- Prove2me | solution 1 for GlobalTheory.CongruenceSubgroupIndex.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:58:53.982315+00:00
-- url     : https://prove2.me/submissions/aed285fb-3e8c-4715-8ed3-81ff2a998ae2

import Mathlib
import Definitions.hex_71.hex_bd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ChevalleyUnits_44a913e24a17d21a
import Definitions.hex_bb.hex_07.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StandardCosocleGL_b40d423be58a90da
import Definitions.hex_e9.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteIndexZpowersSupCongruence
import Theorems.hex_17.hex_ce.Thm_GlobalTheory_CongruenceSubgroupIndex_isOpen_congruence_subgroup
import Theorems.hex_e8.hex_e3.Thm_GlobalTheory_CongruenceSubgroupIndex_finiteIndex_zpowers_sup_congruence

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel
open GlobalTheory GlobalTheory.CongruenceSubgroupIndex
namespace GlobalTheory.CongruenceSubgroupIndex
theorem _root_.solution : ∃ f0 : {K : Type} → [inst : Field K] → [inst_1 : ValuativeRel K] →
      (γ : ValuativeRel.ValueGroupWithZero K) → γ ≤ (1 : ValuativeRel.ValueGroupWithZero K) →
      γ ≠ (0 : ValuativeRel.ValueGroupWithZero K) → Subgroup Kˣ,
    (∀ {K : Type} [inst : Field K] [inst_1 : ValuativeRel K] [inst_2 : TopologicalSpace K]
      [IsNonarchimedeanLocalField K] (γ : ValuativeRel.ValueGroupWithZero K)
      (hγ : γ ≤ (1 : ValuativeRel.ValueGroupWithZero K))
      (h0 : γ ≠ (0 : ValuativeRel.ValueGroupWithZero K)), IsOpen (↑(f0 γ hγ h0) : Set Kˣ)) ∧
    (∀ {K : Type} [inst : Field K] [inst_1 : ValuativeRel K] [inst_2 : TopologicalSpace K]
      [inst_3 : IsNonarchimedeanLocalField K] (γ : ValuativeRel.ValueGroupWithZero K)
      (hγ : γ ≤ (1 : ValuativeRel.ValueGroupWithZero K))
      (h0 : γ ≠ (0 : ValuativeRel.ValueGroupWithZero K)) {x : Kˣ}, GlobalTheory.SmGL.ord K x = (1 : ℤ) →
      Subgroup.FiniteIndex (Subgroup.zpowers x ⊔ f0 γ hγ h0)) :=
  ⟨@f0, fun γ hγ h0 => isOpen_congruence_subgroup γ hγ h0,
    fun γ hγ h0 _ hx => finiteIndex_zpowers_sup_congruence γ hγ h0 hx⟩
end GlobalTheory.CongruenceSubgroupIndex
