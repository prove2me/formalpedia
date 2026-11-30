-- Prove2me | solution 1 for GlobalTheory.PhiGam.Model.sen_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:04:52.440748+00:00
-- url     : https://prove2.me/submissions/8638879f-d7e6-4601-9823-144b5f435d55

import Mathlib
import Definitions.hex_5d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesOneAddConstMulXMulInv
import Definitions.hex_5a.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LatticeMembershipByPowerSeries
import Theorems.hex_37.hex_e5.Thm_GlobalTheory_PhiGam_Model_sh_lat
import Theorems.hex_10.hex_98.Thm_GlobalTheory_PhiGam_Model_nab_coe
import Theorems.hex_d3.hex_47.Thm_GlobalTheory_PhiGam_Model_decomp
import Theorems.hex_f7.hex_51.Thm_GlobalTheory_PhiGam_Model_heckeAlgebra_mapsTo_localisationLatticeSpan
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
theorem _root_.solution {x : k} (hx : x ≠ 1) : sen (lin (gA k)) (lat k (-1)) x = 0 := by
  have key0 : ∀ (S : Submodule k k⸨X⸩) (P : Submodule k S), P = ⊤ → Module.finrank k (↥S ⧸ P) = 0 := by
    rintro S P rfl
    have : Subsingleton (↥S ⧸ (⊤ : Submodule k S)) := Submodule.Quotient.subsingleton_iff.mpr rfl
    exact Module.finrank_zero_of_subsingleton
  have hQ : sh 1 (lat k (-1)) = lat k 0 := by rw [sh_lat]; norm_num
  unfold sen qmult gmult
  rw [hQ]
  have hst : ∀ z ∈ lat k 0,
      (nab (lin (gA k)) - algebraMap k (Module.End k k⸨X⸩) x) z ∈ lat k 0 := by
    intro z hz
    obtain ⟨a, rfl⟩ := heckeAlgebra_mapsTo_localisationLatticeSpan.mp hz
    obtain ⟨b₁, hb₁⟩ := nab_coe (k := k) a
    rw [LinearMap.sub_apply, Module.algebraMap_end_apply, hb₁]
    exact Submodule.sub_mem _ (heckeAlgebra_mapsTo_localisationLatticeSpan.mpr ⟨b₁, rfl⟩) (Submodule.smul_of_tower_mem _ x hz)
  have hmono : Monotone fun m : ℕ => ((lat k 0).restrictScalars k).comap
      ((nab (lin (gA k)) - algebraMap k (Module.End k k⸨X⸩) x) ^ m) := by
    refine monotone_nat_of_le_succ fun m y hy => ?_
    rw [Submodule.mem_comap, Submodule.restrictScalars_mem] at hy ⊢
    rw [pow_succ', Module.End.mul_apply]
    exact hst _ hy
  apply key0
  rw [eq_top_iff]
  rintro ⟨y, hy⟩ -
  rw [Submodule.submoduleOf, Submodule.mem_comap, Submodule.coe_subtype, Submodule.restrictScalars_mem]
  obtain ⟨hy1, hy2⟩ := Submodule.mem_inf.mp hy
  obtain ⟨m, hm⟩ := (Submodule.mem_iSup_of_directed _ hmono.directed_le).mp hy2
  rw [Submodule.mem_comap, Submodule.restrictScalars_mem] at hm
  obtain ⟨c, b, rfl⟩ := decomp hy1
  obtain ⟨b', hb'⟩ := steps (k := k) x m c b
  rw [hb'] at hm
  obtain ⟨a, ha⟩ := heckeAlgebra_mapsTo_localisationLatticeSpan.mp hm
  have h3 := congrArg (fun z : k⸨X⸩ => z.coeff (-1)) ha
  simp only [coeff_decomp] at h3
  have h4 : (1 - x) ^ m * c = 0 := by rw [← h3, PowerSeries.coeff_coe]; simp
  have hc : c = 0 := (mul_eq_zero.mp h4).resolve_left (pow_ne_zero m (sub_ne_zero.mpr (Ne.symm hx)))
  change c • (vv k)⁻¹ + (b : k⸨X⸩) ∈ lat k 0
  rw [hc, zero_smul, zero_add]
  exact heckeAlgebra_mapsTo_localisationLatticeSpan.mpr ⟨b, rfl⟩
end GlobalTheory.PhiGam.Model
