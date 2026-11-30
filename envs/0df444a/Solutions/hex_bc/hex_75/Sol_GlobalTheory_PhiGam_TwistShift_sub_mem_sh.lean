-- Prove2me | solution 1 for GlobalTheory.PhiGam.TwistShift.sub_mem_sh
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:46:06.216467+00:00
-- url     : https://prove2.me/submissions/ef2f9340-ea32-4638-b338-c38044257e17

import Mathlib
import Definitions.hex_5d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesOneAddConstMulXMulInv
import Definitions.hex_18.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SubIdBijOfContracting
import Definitions.hex_fb.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZpowSmulMem
import Theorems.hex_ea.hex_d4.Thm_GlobalTheory_PhiGam_TwistShift_zpow_one_add
import Theorems.hex_38.hex_b2.Thm_GlobalTheory_PhiGam_TwistShift_coe_smul_mem
import Theorems.hex_50.hex_62.Thm_GlobalTheory_PhiGam_TwistShift_zpow_smul_mem
import Theorems.hex_b9.hex_51.Thm_GlobalTheory_PhiGam_mem_sh_iff_exists


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PhiGam GlobalTheory.PhiGam.TwistShift
open GlobalTheory.PhiGam
open scoped LaurentSeries PowerSeries
variable {k : Type} [Field k]
variable {V : Type} [AddCommGroup V] [Module k⸨X⸩ V] [Module k⟦X⟧ V] [IsScalarTower k⟦X⟧ k⸨X⸩ V]
variable [Module k V]
namespace GlobalTheory.PhiGam.TwistShift
theorem _root_.solution {σ : k⸨X⸩ →ₐ[k] k⸨X⸩} {g : V →ₗ[k] V} (hg : Semi σ g)
    (hv : ∃ c : k⟦X⟧, σ (vv k) = vv k * (1 + (c : k⸨X⸩) * vv k ^ 2)) {N : Submodule k⟦X⟧ V}
    (hN : ∀ x ∈ N, g x - x ∈ sh 2 N) {s : ℤ} {y : V} (hy : y ∈ sh s N) : g y - y ∈ sh (s + 2) N := by
  obtain ⟨c, hc⟩ := hv
  obtain ⟨d, hd⟩ := zpow_one_add c s
  obtain ⟨x, hx, rfl⟩ := mem_sh_iff_exists.1 hy
  have h1 : g (vv k ^ s • x) - vv k ^ s • x =
      ((1 + d * PowerSeries.X ^ 2 : k⟦X⟧) : k⸨X⸩) • vv k ^ s • (g x - x) +
        (d : k⸨X⸩) • vv k ^ (2 : ℤ) • vv k ^ s • x := by
    rw [hg, map_zpow₀, hc, mul_zpow, hd, zpow_ofNat]
    simp only [map_mul, map_add, map_one, map_pow, ← vv_eq_coe_X, smul_sub, smul_smul]
    rw [sub_eq_iff_eq_add, mul_comm (vv k ^ s), add_assoc, ← add_smul,
      add_mul _ _ (vv k ^ s), one_mul, mul_assoc, add_comm (_ * _) (vv k ^ s), sub_add_cancel]
  rw [h1]
  exact Submodule.add_mem _ (coe_smul_mem _ (zpow_smul_mem s rfl (hN x hx)))
    (coe_smul_mem _ (zpow_smul_mem 2 (add_comm _ _) hy))
end GlobalTheory.PhiGam.TwistShift
