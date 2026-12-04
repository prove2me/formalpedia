-- Prove2me | solution 1 for GroundTheory.Global.CyclotomicSymbol.exists_cycSymbol_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T08:36:19.33173+00:00
-- url     : https://prove2.me/submissions/f30aac5f-d96a-4f60-84d0-489f52131114

import Mathlib
import Definitions.hex_87.hex_11.Def_GroundTheory_GlobalFields_NormResidueSymbol_CyclotomicCompositum
import Definitions.hex_75.hex_83.Def_GroundTheory_GlobalFields_IdeleGroups_NormOneCompact
import Definitions.hex_85.hex_5e.Def_GroundTheory_GlobalFields_CyclotomicCharacters_Degree
import Definitions.hex_33.hex_15.Def_GroundTheory_GlobalFields_NormResidueSymbol_RationalContinuous
import Definitions.hex_23.hex_d9.Def_GroundTheory_GlobalFields_NormResidueSymbol_CyclotomicImage
import Theorems.hex_05.hex_d3.Thm_GroundTheory_Global_CyclotomicSymbol_AgreesOn_of_mul
import Theorems.hex_8b.hex_05.Thm_GroundTheory_Global_CyclotomicSymbol_cycRestrict_eq_of_forall_agreesOn
import Theorems.hex_1d.hex_7a.Thm_GroundTheory_Global_CyclotomicSymbol_layerSymbol_mk
import Theorems.hex_10.hex_bc.Thm_GroundTheory_Global_CyclotomicSymbol_continuous_layerSymbol
import Theorems.hex_dc.hex_0e.Thm_GroundTheory_Global_CyclotomicSymbol_agreesOn_cycSymbol_iff
import Theorems.hex_5f.hex_33.Thm_GroundTheory_Global_CyclotomicSymbol_exists_infiniteEmbedding_ideleModule_eq
import Theorems.hex_41.hex_e3.Thm_GroundTheory_Global_CyclotomicSymbol_ideleSymbol_infiniteEmbedding_eq_one
import Theorems.hex_24.hex_78.Thm_GroundTheory_Global_CyclotomicSymbol_ideleSymbol_ideleNorm_eq_one
import Theorems.hex_b0.hex_b8.Thm_GroundTheory_Global_CyclotomicSymbol_exists_ideleSymbol_eq_restrictNormal
import Theorems.hex_e4.hex_d2.Thm_GroundTheory_Global_IdeleClassGroup_continuous_ideleModule
import Theorems.hex_b7.hex_a6.Thm_GroundTheory_Global_IdeleClassGroup_ideleModule_mk
import Theorems.hex_90.hex_56.Thm_GroundTheory_Global_IdeleGroup_continuous_ideleModule
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.IdeleClassGroup.ideleModule_mk



set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IntermediateField IdeleGroup
open scoped GroundTheory.LocalField.Abstract
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.Global.CyclotomicSymbol
open FiniteSubfield RationalSymbol _root_.GroundTheory.Global.Cyclotomic
variable (K : FiniteSubfield)
namespace GroundTheory.Global.CyclotomicSymbol
theorem _root_.solution {g : ℚ̄ ≃ₐ[ℚ] ℚ̄} (hg : g ∈ K.1.fixingSubgroup) :
    ∃ c : IdeleClassGroup K.1, cycSymbol K c = cycRestrict g := by
  let s : ℕ+ → Set (IdeleClassGroup K.1) := fun m ↦
    (IdeleClassGroup.normOneSubgroup K.1 : Set (IdeleClassGroup K.1)) ∩
      layerSymbol K m ⁻¹' {g.restrictNormal (rootsOfUnityField m)}
  have hone : IsClosed (IdeleClassGroup.normOneSubgroup K.1 : Set (IdeleClassGroup K.1)) :=
    isClosed_singleton.preimage (IdeleClassGroup.continuous_ideleModule K.1)
  have hcl : ∀ m, IsClosed (s m) := fun m ↦
    hone.inter (isClosed_singleton.preimage (continuous_layerSymbol K m))
  have hco : ∀ m, IsCompact (s m) := fun m ↦
    (IdeleClassGroup.isCompact_normOneSubgroup K.1).inter_right
      (isClosed_singleton.preimage (continuous_layerSymbol K m))
  have hne : ∀ m, (s m).Nonempty := fun m ↦ by
    obtain ⟨x, hx⟩ := exists_ideleSymbol_eq_restrictNormal K (layer m) hg
    obtain ⟨w, z, hmod, hpos⟩ := exists_infiniteEmbedding_ideleModule_eq (F := K.1)
      (IdeleGroup.ideleModule K.1 x)
    have he : ideleSymbol ℚ (rootsOfUnityField m) (ideleNorm ℚ K.1 (infiniteEmbedding w z)) = 1 :=
      ideleSymbol_ideleNorm_eq_one K (layer m) (ideleSymbol_infiniteEmbedding_eq_one _ w z hpos)
    refine ⟨IdeleClassGroup.mk K.1 (x * (infiniteEmbedding w z)⁻¹), ?_, ?_⟩
    · change IdeleClassGroup.ideleModule K.1 (IdeleClassGroup.mk K.1 _) = 1
      rw [IdeleClassGroup.ideleModule_mk, map_mul, map_inv, hmod, mul_inv_cancel]
    · change layerSymbol K m _ = _
      rw [layerSymbol_mk, map_mul, map_inv, map_mul, map_inv, he, inv_one, mul_one]
      exact hx
  have hdir : Directed (· ⊇ ·) s := fun m n ↦ by
    refine ⟨m * n, fun c hc ↦ ⟨hc.1, ?_⟩, fun c hc ↦ ⟨hc.1, ?_⟩⟩
    · have h := (agreesOn_cycSymbol_iff K _ g c).2 (Set.mem_singleton_iff.1 hc.2).symm
      exact Set.mem_singleton_iff.2 ((agreesOn_cycSymbol_iff K m g c).1 h.of_mul).symm
    · have h := (agreesOn_cycSymbol_iff K _ g c).2 (Set.mem_singleton_iff.1 hc.2).symm
      rw [mul_comm] at h
      exact Set.mem_singleton_iff.2 ((agreesOn_cycSymbol_iff K n g c).1 h.of_mul).symm
  obtain ⟨c, hc⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed s hdir hne
    hco hcl
  rw [Set.mem_iInter] at hc
  exact ⟨c, (cycRestrict_eq_of_forall_agreesOn fun m ↦
    (agreesOn_cycSymbol_iff K m g c).2 (Set.mem_singleton_iff.1 (hc m).2).symm).symm⟩
end GroundTheory.Global.CyclotomicSymbol
