-- Prove2me | solution 1 for GlobalTheory.PhiGam.Window.nab_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:37:18.063801+00:00
-- url     : https://prove2.me/submissions/573b2e56-6b34-48bd-9bab-2be8d9917097

import Mathlib
import Definitions.hex_5d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesOneAddConstMulXMulInv
import Definitions.hex_e2.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NabBijectiveWindow
import Theorems.hex_69.hex_25.Thm_GlobalTheory_PhiGam_Window_vv_ne_zero
import Theorems.hex_f0.hex_39.Thm_GlobalTheory_PhiGam_Window_gam_zpow
import Theorems.hex_4a.hex_9f.Thm_GlobalTheory_PhiGam_Window_coe_smul_eq
import Theorems.hex_69.hex_c8.Thm_GlobalTheory_PhiGam_Window_v_smul_mem
import Theorems.hex_65.hex_19.Thm_GlobalTheory_PhiGam_Window_nab_eq
import Theorems.hex_fa.hex_f9.Thm_GlobalTheory_PhiGam_Window_nab_mem
import Theorems.hex_4a.hex_7b.Thm_GlobalTheory_PhiGam_Window_shift_identity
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
theorem _root_.solution {l : ℕ} (R : RingPG k l) {g : V →ₗ[k] V} (hg : Semi R.γ g) {N : Submodule k⟦X⟧ V}
    (hC : CondC g N) (b : ℤ) {n : V} (hn : n ∈ N) :
    ∃ n' ∈ N, nab g (vv k ^ b • n) = vv k ^ b • (nab g n - (b : k) • n + vv k • n') := by
  obtain ⟨c, hc⟩ := gam_zpow R b
  have hv : vv k ≠ 0 := vv_ne_zero
  have hgn : g n = n + vv k • nab g n := by
    rw [nab_eq, smul_smul, mul_inv_cancel₀ hv, one_smul]; abel
  have hm := nab_mem hC hn
  refine ⟨c • (n + vv k • nab g n) - b • nab g n,
    N.sub_mem (N.smul_mem _ (N.add_mem hn (v_smul_mem hm))) (zsmul_mem hm _), ?_⟩
  rw [nab_eq g (vv k ^ b • n), hg, hc, hgn, Int.cast_smul_eq_zsmul, ← coe_smul_eq,
    ← Int.cast_smul_eq_zsmul k⸨X⸩ b n, ← Int.cast_smul_eq_zsmul k⸨X⸩ b (nab g n)]
  exact shift_identity hv _ _ _ _ _
end GlobalTheory.PhiGam.Window
