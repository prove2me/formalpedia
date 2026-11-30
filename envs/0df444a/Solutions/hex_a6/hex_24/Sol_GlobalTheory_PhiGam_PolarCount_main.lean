-- Prove2me | solution 1 for GlobalTheory.PhiGam.PolarCount.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:55:04.100919+00:00
-- url     : https://prove2.me/submissions/2f04c96b-e3dc-469b-977d-675621d8d014

import Mathlib
import Definitions.hex_5d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesOneAddConstMulXMulInv
import Definitions.hex_45.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GammaConditionShiftAndDivVariableMemStatement
import Definitions.hex_95.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GenEigenMultiplicityLaurentShiftEqSumSenStatement
import Definitions.hex_e2.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NabBijectiveWindow
import Definitions.hex_7d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PolarPartFinrankAddSenWeightsLeRank
import Theorems.hex_9a.hex_c3.Thm_GlobalTheory_PhiGam_PolarCount_count
import Theorems.hex_05.hex_9c.Thm_GlobalTheory_PhiGam_PolarCount_vv_ne
import Theorems.hex_47.hex_a5.Thm_GlobalTheory_PhiGam_PolarCount_mem_sh
import Theorems.hex_83.hex_80.Thm_GlobalTheory_PhiGam_PolarCount_smul_mem_sh
import Theorems.hex_a6.hex_21.Thm_GlobalTheory_PhiGam_PolarCount_sh_zero
import Theorems.hex_94.hex_95.Thm_GlobalTheory_PhiGam_PolarCount_sh_sh
import Theorems.hex_a7.hex_42.Thm_GlobalTheory_PhiGam_PolarCount_sh_mono
import Theorems.hex_1f.hex_49.Thm_GlobalTheory_PhiGam_PolarCount_sh_anti
import Theorems.hex_7e.hex_2e.Thm_GlobalTheory_PhiGam_PolarCount_nab_apply
import Theorems.hex_fa.hex_bf.Thm_GlobalTheory_PhiGam_PolarCount_span_le
import Theorems.hex_75.hex_f5.Thm_GlobalTheory_PhiGam_PolarCount_fin_quot
import Theorems.hex_e6.hex_87.Thm_GlobalTheory_PhiGam_PolarCount_gens
import Theorems.hex_7e.hex_a3.Thm_GlobalTheory_PhiGam_PolarCount_phi_sh
import Theorems.hex_5a.hex_f3.Thm_GlobalTheory_PhiGam_PolarCount_psi_mem
import Theorems.hex_c0.hex_d5.Thm_GlobalTheory_PhiGam_Window_nab_bijective_window
import Theorems.hex_81.hex_0b.Thm_GlobalTheory_T_gammaCondition_shift_and_divVariable_mem
import Theorems.hex_1a.hex_a5.Thm_GlobalTheory_T_genEigenMultiplicity_laurentShift_eq_sum_sen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PhiGam GlobalTheory.PhiGam.PolarCount
open scoped LaurentSeries PowerSeries
open GlobalTheory.PhiGam Module
variable {k : Type} [Field k] {V : Type} [AddCommGroup V] [Module k⸨X⸩ V] [Module k⟦X⟧ V] [Module k V]
  [IsScalarTower k⟦X⟧ k⸨X⸩ V] [IsScalarTower k k⸨X⸩ V] [IsScalarTower k k⟦X⟧ V]
namespace GlobalTheory.PhiGam.PolarCount
theorem _root_.solution : ∀ {k : Type} [Field k] {l : ℕ} [Fact l.Prime] [CharP k l] (R : RingPG k l) {n : ℕ} [NeZero n] {V : Type} [AddCommGroup V] [Module k⸨X⸩ V] [Module k⟦X⟧ V] [Module k V] [IsScalarTower k⟦X⟧ k⸨X⸩ V] [IsScalarTower k k⸨X⸩ V] [IsScalarTower k k⟦X⟧ V] [FiniteDimensional k⸨X⸩ V] (D : ModPG R n V), ∀ (ψ : ZMod n → V →ₗ[k] V) (ψ0 : k⸨X⸩ →ₗ[k] k⸨X⸩), (∀ i a x, ψ i (a • D.φ i x) = ψ0 a • x) → (∀ a b, ψ0 (R.φ a * b) = a * ψ0 b) → ψ0 1 = 1 → (∀ i x, ψ i (D.γ i x) = D.γ (i - 1) (ψ i x)) → (∀ a : ℤ, 2 - (l : ℤ) ≤ a → a ≤ 1 → ψ0 '' {x | ∃ b : k⟦X⟧, x = vv k ^ a * (b : k⸨X⸩)} = Set.range (fun b : k⟦X⟧ => (b : k⸨X⸩))) → ∀ (i : ZMod n) (N₀ N : Submodule k⟦X⟧ V) (ws s : ℕ) (w : ℤ), IsLat N₀ → IsLat N → CondC (D.γ (i - 1)) N₀ → CondC (D.γ i) N → 1 ≤ ws → ws + 7 ≤ l → sh ws N ≤ pull (D.φ i) N₀ → pull (D.φ i) N₀ ≤ sh (-w) N → (ws : ℤ) + 2 ≤ l * (s + 3) - w → (∀ a : ℕ, a ≤ s + 1 → sen (D.γ (i - 1)) N₀ (a : k) = 0) → (∀ y ∈ sh (1 - ws) (pull (D.φ i) N₀), ψ i y = 0 → ∃ x ∈ sh (-ws) (pull (D.φ i) N₀), ψ i x = 0 ∧ D.γ i x - x = y) → (∀ x ∈ N, (∃ m : ℕ, ((nab (D.γ i)) ^ m) x ∈ sh (ws + 1) N) → nab (D.γ i) x ∈ sh (ws + 1) N) → ∀ Z : Submodule k V, (∀ x ∈ Z, x ∈ sh (-ws) (pull (D.φ i) N₀) ∧ D.γ i x - x ∈ sh (ws + 2) N) → Module.finrank k (↥Z ⧸ (N.restrictScalars k).submoduleOf Z) + ∑ a ∈ Finset.range (ws + 1), sen (D.γ i) N (a : k) ≤ Module.finrank k⸨X⸩ V := by
  intro k _ l _ _ R n _ V _ _ _ _ _ _ _ _ D ψ ψ0 hψ _ hψ1 _ hP i N₀ N ws s w hN₀ hN hC₀ hC hws hl hb ha hd hs
    hPSI he Z hZ
  have hv : vv k ≠ 0 := vv_ne
  have hr := GlobalTheory.T.genEigenMultiplicity_laurentShift_eq_sum_sen R (D.γ i) (D.γ_semi i) N hN hC 0 (ws + 1) 0
  simp only [zero_add, Int.cast_natCast, sh_zero] at hr
  rw [← hr, Nat.cast_succ]
  obtain ⟨r, e, hre, hspan⟩ := gens N₀ hN₀.1
  set M := pull (D.φ i) N₀ with hM
  let A : V →ₗ[k] V := ((vv k ^ (-1 : ℤ) • (LinearMap.id : V →ₗ[k⸨X⸩] V)).restrictScalars k) ∘ₗ D.φ i
  have hA : ∀ x, A x = vv k ^ (-1 : ℤ) • D.φ i x := fun _ => rfl
  have : FiniteDimensional k (Submodule.span k (Set.range e)) :=
    FiniteDimensional.span_of_finite k (Set.finite_range e)
  have hS : finrank k ((Submodule.span k (Set.range e)).map A) ≤ finrank k⸨X⸩ V := by
    refine (Submodule.finrank_map_le _ _).trans (le_trans ?_ hre)
    exact (finrank_range_le_card (R := k) e).trans (by simp)
  obtain ⟨S', hS', hF'⟩ := fin_quot N hN.1 (min (-w + -ws) (ws + 1)) (ws + 1 - min (-w + -ws) (ws + 1)).toNat
  rw [Int.toNat_of_nonneg (by omega), add_sub_cancel] at hF'
  have hNF : N ≤ sh (-ws) M := by
    have := sh_mono (-ws) hb
    rwa [sh_sh, add_neg_cancel, sh_zero] at this
  have hMF : M ≤ sh (-ws) M := by
    have := sh_anti (show (-ws : ℤ) ≤ 0 by omega) M
    rwa [sh_zero] at this
  refine le_trans (count (nab (D.γ i)) ((sh (-ws) M).restrictScalars k) ((sh (ws + 1) N).restrictScalars k)
    (N.restrictScalars k) Z ((Submodule.span k (Set.range e)).map A) S' ?_ hNF ?_ ?_ ?_ he ?_) hS
  · have := sh_anti (show (0 : ℤ) ≤ ws + 1 by omega) N
    rwa [sh_zero] at this
  · intro x hx
    exact (GlobalTheory.T.gammaCondition_shift_and_divVariable_mem R (D.γ i) (D.γ_semi i) N hC (ws + 1)).2 x hx
  · refine le_trans ?_ hF'
    intro x hx
    have := sh_mono (-ws) ha hx
    rw [sh_sh] at this
    exact sh_anti (min_le_left _ _) N this
  · intro x hx
    have h1 : vv k ^ (1 : ℤ) • x ∈ sh (1 - ws) M := by
      have := smul_mem_sh 1 hx
      rwa [neg_add_eq_sub] at this
    have hy : ψ i (vv k ^ (1 : ℤ) • x) ∈ N₀ := by
      refine psi_mem (D.φ i) (ψ i) ψ0 (hψ i) (1 - ws) (fun b => ?_) N₀ h1
      have : ψ0 (vv k ^ (1 - ws : ℤ) * (b : k⸨X⸩)) ∈ Set.range (fun b : k⟦X⟧ => (b : k⸨X⸩)) := by
        rw [← hP (1 - ws) (by omega) (by omega)]
        exact ⟨_, ⟨b, rfl⟩, rfl⟩
      exact this
    set y := ψ i (vv k ^ (1 : ℤ) • x) with hydef
    have hφM : ∀ z ∈ N₀, D.φ i z ∈ M := fun z hz => Submodule.subset_span ⟨z, hz, rfl⟩
    have hM1 : M ≤ sh (1 - ws) M := by
      have := sh_anti (show (1 - ws : ℤ) ≤ 0 by omega) M
      rwa [sh_zero] at this
    obtain ⟨x', hx', -, hx'e⟩ := hPSI (vv k ^ (1 : ℤ) • x - D.φ i y) (Submodule.sub_mem _ h1 (hM1 (hφM y hy)))
      (by
        have := hψ i 1 y
        rw [one_smul, hψ1, one_smul] at this
        rw [map_sub, this, sub_self])
    obtain ⟨y1, hy1, y2, hy2, hy12⟩ := Submodule.mem_sup.1 (span_le e N₀ hspan hy)
    obtain ⟨y3, hy3, rfl⟩ := mem_sh.1 hy2
    obtain ⟨z, hz, hz'⟩ := (GlobalTheory.PhiGam.Window.nab_bijective_window R (D.γ (i - 1)) (D.γ_semi _) N₀ hN₀ hC₀ 0 (s + 2) (fun j hj => by
      simpa using hs j (by omega))).2 y3 (by rwa [sh_zero])
    rw [sh_zero] at hz
    have hz2 : vv k ^ (1 : ℤ) • (y3 - nab (D.γ (i - 1)) z) ∈ sh ((s + 3 : ℕ) : ℤ) N₀ := by
      have := smul_mem_sh 1 hz'
      convert this using 2
      push_cast; ring
    have hz3 := smul_mem_sh (-1) (sh_mono _ ha (phi_sh R (D.φ i) (D.φ_semi i) N₀ _ hz2))
    rw [sh_sh] at hz3
    have hz4 := sh_anti (a := (ws : ℤ) + 1) (by push_cast; omega) N hz3
    have hvv : ∀ u : V, vv k ^ (1 : ℤ) • vv k ^ (-1 : ℤ) • u = u := fun u => by
      rw [smul_smul, ← zpow_add₀ hv]; simp
    have hvv' : ∀ u : V, vv k ^ (-1 : ℤ) • vv k ^ (1 : ℤ) • u = u := fun u => by
      rw [smul_smul, ← zpow_add₀ hv]; simp
    have key : x = A y1 + nab (D.γ i) (x' + D.φ i z) +
        vv k ^ (-1 : ℤ) • D.φ i (vv k ^ (1 : ℤ) • (y3 - nab (D.γ (i - 1)) z)) := by
      rw [hA, map_add, nab_apply, nab_apply, nab_apply, hx'e, ← hy12, smul_sub (vv k ^ (1 : ℤ)), hvv,
        ← D.comm, map_sub, map_sub, map_add, ← smul_add, ← smul_add, ← smul_add]
      rw [← hvv' x, hvv]
      congr 1
      abel
    rw [key]
    exact Submodule.add_mem_sup (Submodule.add_mem_sup ⟨y1, hy1, rfl⟩
      ⟨x' + D.φ i z, Submodule.add_mem _ hx' (hMF (hφM z hz)), rfl⟩) hz4
  · intro x hx
    refine ⟨(hZ x hx).1, ?_⟩
    have := smul_mem_sh (-1) (hZ x hx).2
    rw [nab_apply]
    show _ ∈ sh (ws + 1) N
    convert this using 2
    ring
end GlobalTheory.PhiGam.PolarCount
