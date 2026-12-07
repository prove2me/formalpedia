-- Prove2me | solution 1 for GroundTheory.ProfCoh.isUnramifiedOutside_of_range_ideleClassNorm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:21:39.270378+00:00
-- url     : https://prove2.me/submissions/1127e81a-47c5-475f-bb10-62d017882b14

import Mathlib
import Definitions.hex_9e.hex_c1.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_ClassFieldGSDefs
import Definitions.hex_d1.hex_6a.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_IsUnramifiedOutsideIffLeMaxUnramifiedOutside
import Definitions.hex_63.hex_53.Def_GroundTheory_GlobalFields_ClassFieldConsequences_Conductor
import Definitions.hex_3b.hex_9e.Def_GroundTheory_GlobalFields_ClassFieldConsequences_RayClassField
import Definitions.hex_b4.hex_40.Def_GroundTheory_GlobalFields_KummerTheory_LocalIndexAtPlace
import Definitions.hex_f0.hex_89.Def_GroundTheory_GlobalFields_KummerTheory_Splitting
import Definitions.hex_7a.hex_0d.Def_GroundTheory_GlobalFields_IdeleGroups_LocalConditionIndex
import Definitions.hex_19.hex_c7.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_ClassFieldGSUnram
import Theorems.hex_95.hex_b4.Thm_GroundTheory_ProfCoh_isUnramifiedOutside_of_ramificationIdx_eq_one
import Theorems.hex_b1.hex_fe.Thm_GroundTheory_ProfCoh_exists_modulus_map_congruenceSubgroup_le
import Theorems.hex_66.hex_a3.Thm_GroundTheory_Global_Modulus_dvd_iff
import Theorems.hex_97.hex_7f.Thm_GroundTheory_Global_Modulus_exponent_conductor
import Theorems.hex_67.hex_bc.Thm_GroundTheory_Global_Modulus_ideal_dvd_ideal_iff
import Theorems.hex_d3.hex_65.Thm_GroundTheory_Global_Modulus_map_congruenceSubgroup_le_range_ideleClassNorm_iff
import Theorems.hex_d7.hex_99.Thm_GroundTheory_Global_localConductorExponent_eq_zero_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open NumberField IsDedekindDomain GroundTheory.Global GroundTheory.Global.IdeleGroup GroundTheory.Global.SemiLocal Function
noncomputable section
variable {K : Type*} [Field K] [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K)))
variable {S}
namespace GroundTheory.ProfCoh
theorem _root_.solution {Ω : Type*} [Field Ω] [Algebra K Ω] (hS : S.Finite)
    {n : ℕ} (hn : n ≠ 0) (E : IntermediateField K Ω) [FiniteDimensional K E] [IsAbelianGalois K E]
    (hpow : ∀ c : IdeleClassGroup K, c ^ n ∈ (ideleClassNorm K E).range)
    (hU : ∀ x ∈ unitsOutsidePos S, IdeleClassGroup.mk K x ∈ (ideleClassNorm K E).range) :
    IsUnramifiedOutside S E := by
  obtain ⟨𝔪, h0, hle⟩ := exists_modulus_map_congruenceSubgroup_le hS hn _ hpow hU
  have hdvd := (Modulus.map_congruenceSubgroup_le_range_ideleClassNorm_iff (L := E) 𝔪).1 hle
  have hexp := (Modulus.ideal_dvd_ideal_iff.1 (Modulus.dvd_iff.1 hdvd).1)
  refine isUnramifiedOutside_of_ramificationIdx_eq_one S fun v hv w ↦ ?_
  have h1 : (Modulus.conductor K E).exponent v = 0 := by
    have := hexp v
    rw [h0 v hv] at this
    omega
  rw [Modulus.exponent_conductor] at h1
  exact (localConductorExponent_eq_zero_iff E v w.1).1 h1
end GroundTheory.ProfCoh
