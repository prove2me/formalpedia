-- Prove2me | solution 1 for GroundTheory.LocalField.exists_integerToCompleted_eq_of_iterate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:14:37.548303+00:00
-- url     : https://prove2.me/submissions/812865b9-8f0e-441e-bac2-523b0a550c3e

import Mathlib
import Definitions.hex_ff.hex_35.Def_GroundTheory_LocalFields_LubinTateReciprocity_TwistedPoint
import Definitions.hex_82.hex_ae.Def_GroundTheory_LocalFields_CompletedUnramified
import Definitions.hex_94.hex_bb.Def_GroundTheory_LocalFields_LubinTateTower
import Definitions.hex_40.hex_6f.Def_GroundTheory_LocalFields_UnramifiedExistence
import Definitions.hex_96.hex_ae.Def_GroundTheory_PowerSubgroups_CountableNeighbourhoods_DescentPowerSubgroups
import Definitions.hex_3b.hex_bf.Def_GroundTheory_LocalFields_LubinTateReciprocity_Descent
import Theorems.hex_bf.hex_ab.Thm_GroundTheory_LocalField_completedFrobenius_iterate_integerToCompleted
import Theorems.hex_be.hex_49.Thm_GroundTheory_LocalField_residue_completedFrobenius_iterate
import Theorems.hex_a7.hex_f9.Thm_GroundTheory_LocalField_FormalGroup_Hom_one_apply
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_f8.hex_4e.Thm_GroundTheory_LocalField_IsUnramifiedSubextension_ramificationIndex_eq_one
import Theorems.hex_1c.hex_64.Thm_GroundTheory_LocalField_card_residueField_of_unramified
import Theorems.hex_d9.hex_5d.Thm_GroundTheory_LocalField_integerToCompleted_apply
import Theorems.hex_d4.hex_23.Thm_GroundTheory_LocalField_isAdicComplete_integer
import Theorems.hex_13.hex_32.Thm_GroundTheory_LocalField_orderOf_frobenius
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.integerToCompleted_apply



set_option autoImplicit false
noncomputable section
open PowerSeries IsLocalRing ValuativeRel GroundTheory.LocalField.FormalGroup
open scoped Topology
open GroundTheory GroundTheory.LocalField
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [Algebra.IsAlgebraic K Ω] [HasUnramifiedRoots K Ω]
  [IsGalois K Ω]
namespace GroundTheory.LocalField
theorem _root_.solution {L : IntermediateField K Ω}
    (hL : IsUnramifiedSubextension L) {b : CompletedUnramifiedIntegers K Ω}
    (hb : (completedFrobenius K Ω)^[Module.finrank K L] b = b) :
    ∃ c : 𝒪[L], integerToCompleted K Ω hL.le_maximalUnramifiedExtension c = b := by
  have := hL.1
  have h := hL.ramificationIndex_eq_one
  have := isAdicComplete_integer L
  set ι := integerToCompleted K Ω hL.le_maximalUnramifiedExtension with hι
  let _ : Algebra 𝒪[L] (CompletedUnramifiedIntegers K Ω) := ι.toRingHom.toAlgebra
  have hιa : ∀ c : 𝒪[L], algebraMap 𝒪[L] (CompletedUnramifiedIntegers K Ω) c = ι c := fun _ => rfl
  set N := Module.finrank K L with hN
  have hfrobN : frobenius K L h ^ N = 1 := by
    rw [hN, ← orderOf_frobenius K L h]
    exact pow_orderOf_eq_one _
  let T : CompletedUnramifiedIntegers K Ω →+* CompletedUnramifiedIntegers K Ω :=
    (completedFrobenius K Ω).toAlgHom.toRingHom ^ N
  have hT : ∀ x, T x = (completedFrobenius K Ω)^[N] x := fun x => by
    rw [RingHom.coe_pow]
    rfl
  have hTc : ∀ c : 𝒪[L], T (algebraMap 𝒪[L] (CompletedUnramifiedIntegers K Ω) c) =
      algebraMap 𝒪[L] (CompletedUnramifiedIntegers K Ω) c := fun c => by
    rw [hT, hιa, hι, completedFrobenius_iterate_integerToCompleted hL, hfrobN, map_one,
      AlgEquiv.one_apply]
  let σN : CompletedUnramifiedIntegers K Ω →ₐ[𝒪[L]] CompletedUnramifiedIntegers K Ω :=
    { toRingHom := T, commutes' := hTc }
  have hσN : ∀ x, σN x = (completedFrobenius K Ω)^[N] x := hT
  have hres : ∀ x, residue _ (σN x) = residue _ x ^ Nat.card (ResidueField 𝒪[L]) := fun x => by
    rw [hσN, residue_completedFrobenius_iterate, card_residueField_of_unramified K L h]
  have hunrL : (maximalIdeal 𝒪[L]).map (algebraMap 𝒪[L] (CompletedUnramifiedIntegers K Ω)) =
      maximalIdeal (CompletedUnramifiedIntegers K Ω) := by
    refine le_antisymm (Ideal.map_le_iff_le_comap.mpr fun x hx => ?_) ?_
    · rw [Ideal.mem_comap, hιa, hι, integerToCompleted_apply, mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      exact (mem_maximalIdeal x).mp hx (isUnit_of_map_unit _ _ (isUnit_of_map_unit _ _ hu))
    · rw [← map_maximalIdeal_completedUnramifiedIntegers K Ω]
      have hcomp : algebraMap 𝒪[K] (CompletedUnramifiedIntegers K Ω) =
          (algebraMap 𝒪[L] (CompletedUnramifiedIntegers K Ω)).comp (algebraMap 𝒪[K] 𝒪[L]) :=
        (ι.comp_algebraMap).symm
      rw [hcomp, ← Ideal.map_map]
      exact Ideal.map_mono (Ideal.map_le_iff_le_comap.mpr fun x hx =>
        map_nonunit (algebraMap 𝒪[K] 𝒪[L]) x hx)
  obtain ⟨c, hc⟩ := (mem_range_algebraMap_iff_fixed hunrL σN hres b).mpr (by rw [hσN]; exact hb)
  exact ⟨c, hc⟩
end GroundTheory.LocalField
