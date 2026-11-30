-- Prove2me | solution 1 for GlobalTheory.PhiGam.Window.graded
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:04:48.758778+00:00
-- url     : https://prove2.me/submissions/8ba6f079-0fd2-4ecb-9f74-1aefcbda8594

import Mathlib
import Definitions.hex_5d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesOneAddConstMulXMulInv
import Definitions.hex_e2.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NabBijectiveWindow
import Theorems.hex_1d.hex_95.Thm_GlobalTheory_PhiGam_Window_bij_of_gmult_zero
import Theorems.hex_69.hex_25.Thm_GlobalTheory_PhiGam_Window_vv_ne_zero
import Theorems.hex_e5.hex_cb.Thm_GlobalTheory_PhiGam_Window_mem_sh_iff
import Theorems.hex_fa.hex_f9.Thm_GlobalTheory_PhiGam_Window_nab_mem
import Theorems.hex_9f.hex_4d.Thm_GlobalTheory_PhiGam_Window_nab_shift
import Theorems.hex_43.hex_de.Thm_GlobalTheory_PhiGam_Window_nab_mem_sh
import Theorems.hex_a7.hex_21.Thm_GlobalTheory_PhiGam_Window_finite_quot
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
    (hN : N.FG) (hC : CondC g N) (b : ℤ) (h : sen g N (b : k) = 0) :
    (∀ x ∈ sh b N, nab g x ∈ sh (b + 1) N → x ∈ sh (b + 1) N) ∧
      ∀ y ∈ sh b N, ∃ x ∈ sh b N, y - nab g x ∈ sh (b + 1) N := by
  haveI := finite_quot hN
  obtain ⟨h1, h2⟩ := bij_of_gmult_zero (nab g) (N.restrictScalars k) ((sh 1 N).restrictScalars k)
    (fun p hp => nab_mem hC hp) (fun p hp => nab_mem_sh R hg hC 1 hp) (b : k) h
  have hv : vv k ≠ 0 := vv_ne_zero
  constructor
  · intro x hx hx'
    obtain ⟨n, hn, rfl⟩ := mem_sh_iff.mp hx
    obtain ⟨n', hn', e⟩ := nab_shift R hg hC b hn
    obtain ⟨t, ht, e'⟩ := mem_sh_iff.mp hx'
    rw [e, zpow_add_one₀ hv, mul_smul] at e'
    have e2 := smul_right_injective V (zpow_ne_zero b hv) e'
    have : n ∈ sh 1 N := h1 n hn (mem_sh_iff.mpr ⟨t - n', N.sub_mem ht hn', by
      rw [zpow_one, smul_sub, e2]; abel⟩)
    obtain ⟨r, hr, rfl⟩ := mem_sh_iff.mp this
    exact mem_sh_iff.mpr ⟨r, hr, by rw [zpow_add₀ hv, mul_smul]⟩
  · intro y hy
    obtain ⟨n, hn, rfl⟩ := mem_sh_iff.mp hy
    obtain ⟨p, hp, hq⟩ := h2 n hn
    obtain ⟨r, hr, e'⟩ := mem_sh_iff.mp hq
    obtain ⟨n', hn', e⟩ := nab_shift R hg hC b hp
    refine ⟨vv k ^ b • p, mem_sh_iff.mpr ⟨p, hp, rfl⟩, mem_sh_iff.mpr ⟨r - n', N.sub_mem hr hn', ?_⟩⟩
    rw [zpow_one] at e'
    rw [e, zpow_add_one₀ hv, mul_smul, ← smul_sub, smul_sub (vv k), e']
    congr 1; abel
end GlobalTheory.PhiGam.Window
