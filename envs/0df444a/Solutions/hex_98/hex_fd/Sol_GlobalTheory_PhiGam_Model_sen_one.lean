-- Prove2me | solution 1 for GlobalTheory.PhiGam.Model.sen_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:04:52.441073+00:00
-- url     : https://prove2.me/submissions/e2de489f-4fc7-4a61-beef-0f7c478d9d06

import Mathlib
import Definitions.hex_5d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesOneAddConstMulXMulInv
import Definitions.hex_5a.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LatticeMembershipByPowerSeries
import Theorems.hex_37.hex_e5.Thm_GlobalTheory_PhiGam_Model_sh_lat
import Theorems.hex_d3.hex_47.Thm_GlobalTheory_PhiGam_Model_decomp
import Theorems.hex_f7.hex_51.Thm_GlobalTheory_PhiGam_Model_heckeAlgebra_mapsTo_localisationLatticeSpan
import Theorems.hex_66.hex_18.Thm_GlobalTheory_PhiGam_Model_vinv_mem
import Theorems.hex_63.hex_76.Thm_GlobalTheory_PhiGam_Model_coeff_decomp
import Theorems.hex_2c.hex_21.Thm_GlobalTheory_PhiGam_Model_steps

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PhiGam GlobalTheory.PhiGam.Model
open scoped LaurentSeries PowerSeries
open GlobalTheory.PhiGam
variable {k : Type} [Field k]
namespace GlobalTheory.PhiGam.Model
theorem _root_.solution : sen (lin (gA k)) (lat k (-1)) 1 = 1 := by
  have key : ∀ S : Submodule k k⸨X⸩, (∀ c : k, c • (vv k)⁻¹ ∈ S) → (∀ y ∈ S, y ∈ lat k (-1)) →
      Module.finrank k (↥S ⧸ ((lat k 0).restrictScalars k).submoduleOf S) = 1 := by
    intro S h1 h2
    let φ : S →ₗ[k] k :=
      { toFun := fun y => (y : k⸨X⸩).coeff (-1)
        map_add' := fun y z => by simp [HahnSeries.coeff_add]
        map_smul' := fun c y => by simp [HahnSeries.coeff_smul] }
    have hφ : Function.Surjective φ := fun c => ⟨⟨_, h1 c⟩, by
      show (c • (vv k)⁻¹ : k⸨X⸩).coeff (-1) = c
      simpa using coeff_decomp (k := k) c 0⟩
    have hker : LinearMap.ker φ = ((lat k 0).restrictScalars k).submoduleOf S := by
      ext ⟨y, hy⟩
      rw [LinearMap.mem_ker, Submodule.submoduleOf, Submodule.mem_comap, Submodule.coe_subtype,
        Submodule.restrictScalars_mem]
      change y.coeff (-1) = 0 ↔ y ∈ lat k 0
      obtain ⟨c, b, rfl⟩ := decomp (h2 _ hy)
      rw [coeff_decomp]
      constructor
      · intro hc
        rw [hc, zero_smul, zero_add]
        exact heckeAlgebra_mapsTo_localisationLatticeSpan.mpr ⟨b, rfl⟩
      · intro h
        obtain ⟨a, ha⟩ := heckeAlgebra_mapsTo_localisationLatticeSpan.mp h
        have h3 := congrArg (fun z : k⸨X⸩ => z.coeff (-1)) ha
        simp only [coeff_decomp] at h3
        rw [← h3, PowerSeries.coeff_coe]
        simp
    rw [← hker, (φ.quotKerEquivOfSurjective hφ).finrank_eq, Module.finrank_self]
  have hQ : sh 1 (lat k (-1)) = lat k 0 := by rw [sh_lat]; norm_num
  unfold sen qmult gmult
  rw [hQ]
  apply key
  · intro c
    refine Submodule.mem_inf.mpr ⟨Submodule.smul_of_tower_mem _ c vinv_mem, ?_⟩
    refine Submodule.mem_iSup_of_mem 1 ?_
    obtain ⟨b', hb'⟩ := steps (k := k) 1 1 c 0
    rw [Submodule.mem_comap, Submodule.restrictScalars_mem]
    have e : c • (vv k)⁻¹ = c • (vv k)⁻¹ + ((0 : k⟦X⟧) : k⸨X⸩) := by simp
    rw [e, hb', sub_self, zero_pow one_ne_zero, zero_mul, zero_smul, zero_add]
    exact heckeAlgebra_mapsTo_localisationLatticeSpan.mpr ⟨b', rfl⟩
  · intro y hy
    exact (Submodule.mem_inf.mp hy).1
end GlobalTheory.PhiGam.Model
