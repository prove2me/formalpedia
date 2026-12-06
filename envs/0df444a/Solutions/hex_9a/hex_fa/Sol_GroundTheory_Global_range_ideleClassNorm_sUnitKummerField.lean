-- Prove2me | solution 1 for GroundTheory.Global.range_ideleClassNorm_sUnitKummerField
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:33:24.456269+00:00
-- url     : https://prove2.me/submissions/cec892b3-33b0-4f22-a3ba-9089fecc5202

import Mathlib
import Definitions.hex_66.hex_5d.Def_GroundTheory_GlobalFields_KummerTheory_Degree
import Definitions.hex_c5.hex_72.Def_GroundTheory_GlobalFields_KummerTheory_Unramified
import Definitions.hex_b4.hex_af.Def_GroundTheory_GlobalFields_NormResidueSymbol_RestrictNormalInfiniteLocalSymbol
import Definitions.hex_5d.hex_d6.Def_GroundTheory_GlobalFields_GlobalReciprocity_General
import Definitions.hex_4b.hex_b5.Def_GroundTheory_GlobalFields_PowerSubgroupIndex_Existence
import Definitions.hex_02.hex_cc.Def_GroundTheory_GlobalFields_ExistenceTheorem_KummerNorm
import Theorems.hex_55.hex_46.Thm_GroundTheory_Global_finrank_sUnitKummerField
import Theorems.hex_93.hex_4a.Thm_GroundTheory_Global_map_powerSubgroup_le_range_ideleClassNorm
import Theorems.hex_e4.hex_f3.Thm_GroundTheory_Global_FirstInequality_index_map_powerSubgroup
import Theorems.hex_98.hex_22.Thm_GroundTheory_Global_index_map_powerSubgroup
import Theorems.hex_c8.hex_5b.Thm_GroundTheory_Global_index_range_ideleClassNorm_eq_finrank_of_isMulCommutative
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IdeleGroup IntermediateField
  GroundTheory.ProfCoh SemiLocal
noncomputable section
universe u
attribute [local instance] galCommGroup
variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] [HasEnoughRootsOfUnity K n]
  {S : Set (HeightOneSpectrum (𝓞 K))} [Finite S]
namespace GroundTheory.Global
theorem _root_.solution (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : ∀ v : HeightOneSpectrum (𝓞 K), (n : 𝓞 K) ∈ v.asIdeal → v ∈ S)
    (hJ : (diagonal K).range ⊔ sIdeles (S : Set (HeightOneSpectrum (𝓞 K))) = ⊤) :
    (ideleClassNorm K (sUnitKummerField K n (S : Set (HeightOneSpectrum (𝓞 K))))).range =
      (powerSubgroup n (S : Set (HeightOneSpectrum (𝓞 K))) ∅).map (IdeleClassGroup.mk K) := by
  have hle := map_powerSubgroup_le_range_ideleClassNorm (n := n)
    (S := (S : Set (HeightOneSpectrum (𝓞 K)))) fun v hv ↦ Finset.mem_coe.2 (hS v hv)
  have h1 : (ideleClassNorm K (sUnitKummerField K n (S : Set (HeightOneSpectrum (𝓞 K))))).range.index =
      n ^ (S.card + Fintype.card (InfinitePlace K)) := by
    rw [index_range_ideleClassNorm_eq_finrank_of_isMulCommutative, finrank_sUnitKummerField,
      Nat.card_coe_set_eq, Set.ncard_coe_finset, add_comm]
  have h2 := index_map_powerSubgroup (n := n) S hS hJ
  have hrel := Subgroup.relIndex_mul_index hle
  rw [h1, h2] at hrel
  have hone : ((powerSubgroup n (S : Set (HeightOneSpectrum (𝓞 K))) ∅).map
      (IdeleClassGroup.mk K)).relIndex
      (ideleClassNorm K (sUnitKummerField K n (S : Set (HeightOneSpectrum (𝓞 K))))).range = 1 :=
    Nat.eq_of_mul_eq_mul_right (pow_pos (NeZero.pos n) _) (by rw [hrel, one_mul])
  exact le_antisymm (Subgroup.relIndex_eq_one.1 hone) hle
end GroundTheory.Global
