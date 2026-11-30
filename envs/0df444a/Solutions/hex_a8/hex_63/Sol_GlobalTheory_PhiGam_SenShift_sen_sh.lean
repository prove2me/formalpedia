-- Prove2me | solution 1 for GlobalTheory.PhiGam.SenShift.sen_sh
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:00:20.497811+00:00
-- url     : https://prove2.me/submissions/e6f7da28-bafd-4770-86d9-c4edf7c1191f

import Mathlib
import Definitions.hex_5d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesOneAddConstMulXMulInv
import Definitions.hex_e2.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NabBijectiveWindow
import Definitions.hex_19.hex_97.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SenMultiplicityShiftLatticeVariablePow
import Theorems.hex_86.hex_4d.Thm_GlobalTheory_PhiGam_SenShift_gmult_transport
import Theorems.hex_fa.hex_f9.Thm_GlobalTheory_PhiGam_Window_nab_mem
import Theorems.hex_43.hex_de.Thm_GlobalTheory_PhiGam_Window_nab_mem_sh
import Theorems.hex_9f.hex_4d.Thm_GlobalTheory_PhiGam_Window_nab_shift
import Theorems.hex_69.hex_25.Thm_GlobalTheory_PhiGam_Window_vv_ne_zero
import Theorems.hex_b9.hex_51.Thm_GlobalTheory_PhiGam_mem_sh_iff_exists
import Theorems.hex_d5.hex_8a.Thm_GlobalTheory_PhiGam_mem_sh_iff_smul_mem
import Theorems.hex_8c.hex_ab.Thm_GlobalTheory_PhiGam_sh_sh_eq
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
open GlobalTheory GlobalTheory.PhiGam GlobalTheory.PhiGam.SenShift
open GlobalTheory.PhiGam
open scoped LaurentSeries PowerSeries
namespace GlobalTheory.PhiGam.SenShift
theorem _root_.solution : ∀ {k : Type} [Field k] {l : ℕ} [Fact l.Prime] [CharP k l] (R : RingPG k l) {V : Type} [AddCommGroup V] [Module k⸨X⸩ V] [Module k⟦X⟧ V] [Module k V] [IsScalarTower k⟦X⟧ k⸨X⸩ V] [IsScalarTower k k⸨X⸩ V] [IsScalarTower k k⟦X⟧ V] [FiniteDimensional k⸨X⸩ V] (g : V →ₗ[k] V), Semi R.γ g → ∀ N : Submodule k⟦X⟧ V, IsLat N → CondC g N → ∀ (a : ℤ) (x : k), sen g (sh a N) x = sen g N (x + a) := by
  intro k _ l _ _ R V _ _ _ _ _ _ _ _ g hg N _ hC a x
  have hv : vv k ≠ 0 := vv_ne_zero k
  let e : V ≃ₗ[k] V :=
    (LinearEquiv.smulOfNeZero k⸨X⸩ V (vv k ^ a) (zpow_ne_zero a hv)).restrictScalars k
  have he : ∀ u, e u = vv k ^ a • u := fun u => rfl
  have hmem : ∀ (M : Submodule k⟦X⟧ V) (u : V), e u ∈ sh a M ↔ u ∈ M := fun M u => by
    rw [he, mem_sh_iff_smul_mem, smul_smul, ← zpow_add₀ hv, neg_add_cancel, zpow_zero, one_smul]
  have hsh : sh 1 (sh a N) = sh a (sh 1 N) := by rw [sh_sh_eq, sh_sh_eq, add_comm]
  unfold sen qmult
  refine gmult_transport (nab g) (nab g) _ _ _ _ e x (x + a) (fun u => hmem N u) (fun u => ?_)
    (fun p hp => Window.nab_mem hC hp) (fun p hp => Window.nab_mem_sh R hg hC 1 hp) (fun p hp => ?_)
    (fun p hp => ?_)
  · rw [hsh]; exact hmem _ u
  · rw [sh_sh_eq] at hp ⊢
    exact Window.nab_mem_sh R hg hC _ hp
  · obtain ⟨n', hn', h⟩ := Window.nab_shift R hg hC a hp
    rw [← he, ← he] at h
    rw [hsh, h, ← map_smul, ← map_sub, ← map_sub]
    refine (hmem _ _).2 (mem_sh_iff_exists.2 ⟨n', hn', ?_⟩)
    rw [zpow_one, add_smul]
    abel
end GlobalTheory.PhiGam.SenShift
