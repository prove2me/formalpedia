-- Prove2me | solution 1 for GlobalTheory.PhiGam.Window.sh_succ_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:25:23.061814+00:00
-- url     : https://prove2.me/submissions/f842cd56-a862-4915-8add-88eef5d537a6

import Mathlib
import Definitions.hex_5d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesOneAddConstMulXMulInv
import Definitions.hex_e2.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NabBijectiveWindow
import Theorems.hex_69.hex_25.Thm_GlobalTheory_PhiGam_Window_vv_ne_zero
import Theorems.hex_e5.hex_cb.Thm_GlobalTheory_PhiGam_Window_mem_sh_iff
import Theorems.hex_69.hex_c8.Thm_GlobalTheory_PhiGam_Window_v_smul_mem
import Theorems.hex_da.hex_a2.Thm_GlobalTheory_PhiGam_vv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PhiGam GlobalTheory.PhiGam.Window
open GlobalTheory.PhiGam
open scoped LaurentSeries PowerSeries
variable {k : Type} [Field k]
variable {V : Type} [AddCommGroup V] [Module k⸨X⸩ V] [Module k⟦X⟧ V] [Module k V]
  [IsScalarTower k⟦X⟧ k⸨X⸩ V] [IsScalarTower k k⸨X⸩ V] [IsScalarTower k k⟦X⟧ V]
namespace GlobalTheory.PhiGam.Window
theorem _root_.solution (a : ℤ) (N : Submodule k⟦X⟧ V) : sh (a + 1) N ≤ sh a N := by
  rintro _ ⟨n, hn, rfl⟩
  refine mem_sh_iff.mpr ⟨vv k • n, v_smul_mem hn, ?_⟩
  show _ = vv k ^ (a + 1) • n
  rw [smul_smul, zpow_add_one₀ vv_ne_zero]
end GlobalTheory.PhiGam.Window
