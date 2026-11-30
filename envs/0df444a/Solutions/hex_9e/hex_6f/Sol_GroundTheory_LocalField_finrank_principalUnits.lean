-- Prove2me | solution 1 for GroundTheory.LocalField.finrank_principalUnits
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T08:01:18.992544+00:00
-- url     : https://prove2.me/submissions/1b1958e9-3714-4639-98a3-d87dc943b11f

import Mathlib
import Definitions.hex_34.hex_09.Def_GroundTheory_LocalFields_PadicLogLinear
import Definitions.hex_41.hex_30.Def_GroundTheory_LocalFields_Integers
import Definitions.hex_b9.hex_4f.Def_GroundTheory_LocalFields_PrincipalUnitsRank
import Theorems.hex_00.hex_a2.Thm_GroundTheory_LocalField_PadicRank_rank_valBallSubmodule
import Theorems.hex_72.hex_f7.Thm_GroundTheory_LocalField_PadicRank_range_padicLogLinear_le
import Theorems.hex_63.hex_6a.Thm_GroundTheory_LocalField_PadicRank_valBallSubmodule_le_range
import Theorems.hex_ea.hex_db.Thm_GroundTheory_LocalField_PadicRank_nsmul_eq_zero_of_padicLog_eq_zero
import Theorems.hex_18.hex_64.Thm_GroundTheory_LocalField_natCast_smul
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply



set_option autoImplicit false
open GroundTheory GroundTheory.LocalField
open ValuativeRel IsLocalRing Topology Filter
open scoped WithZero
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
open PadicRank
attribute [local instance] algebraK algebraInteger
namespace GroundTheory.LocalField
theorem _root_.solution (p : ℕ) [Fact p.Prime] [CharP 𝓀[K] p] [CharZero K] :
    Module.finrank ℤ_[p] (Additive (unitFiltrationUnits K 1)) =
      (letI := (CharZero.padicHom K p).toAlgebra; Module.finrank ℚ_[p] K) := by
  set d := (letI := (CharZero.padicHom K p).toAlgebra; Module.finrank ℚ_[p] K)
  have hker : Module.rank ℤ_[p] (LinearMap.ker (padicLogLinear K p)) = 0 := by
    refine (rank_eq_zero_iff (R := ℤ_[p]) (M := LinearMap.ker (padicLogLinear K p))).mpr
      fun x ↦ ?_
    refine ⟨((p ^ absRamificationIndex K : ℕ) : ℤ_[p]), ?_, ?_⟩
    · exact_mod_cast pow_ne_zero _ (Fact.out : p.Prime).ne_zero
    · apply Subtype.ext
      rw [Submodule.coe_smul, natCast_smul, Submodule.coe_zero]
      exact nsmul_eq_zero_of_padicLog_eq_zero p (LinearMap.mem_ker.mp x.2)
  have hrange : Module.rank ℤ_[p] (LinearMap.range (padicLogLinear K p)) = d := by
    refine le_antisymm ?_ ?_
    · rw [← rank_valBallSubmodule (K := K) p (absRamificationIndex K + 1 -
        absRamificationIndex K * absRamificationIndex K)]
      exact Submodule.rank_mono (range_padicLogLinear_le p)
    · rw [← rank_valBallSubmodule (K := K) p ((absRamificationIndex K + 1 : ℕ) : ℤ)]
      exact Submodule.rank_mono (valBallSubmodule_le_range p)
  have h := (padicLogLinear K p).rank_range_add_rank_ker
  rw [hker, hrange, add_zero] at h
  rw [Module.finrank, ← h]
  simp
end GroundTheory.LocalField
