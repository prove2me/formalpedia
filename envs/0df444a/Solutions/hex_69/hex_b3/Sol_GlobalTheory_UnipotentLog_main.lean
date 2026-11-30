-- Prove2me | solution 1 for GlobalTheory.UnipotentLog.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T17:13:01.424304+00:00
-- url     : https://prove2.me/submissions/be05d757-570a-427e-a64e-c1d235abeb60

import Mathlib
import Definitions.hex_22.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NilpotentExpInjectiveCommutingStatement
import Definitions.hex_bc.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NilpotentExpLogSeriesStatement
import Definitions.hex_ce.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NilpotentMatrixPowDimEqZeroStatement
import Definitions.hex_d0.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentPolynomialInLog
import Theorems.hex_f5.hex_0a.Thm_GlobalTheory_UnipotentLog_commute_lg
import Theorems.hex_06.hex_b0.Thm_GlobalTheory_UnipotentLog_isNilpotent_lg
import Theorems.hex_fb.hex_b7.Thm_GlobalTheory_UnipotentLog_continuous_lg
import Theorems.hex_5b.hex_94.Thm_GlobalTheory_UnipotentLog_lg_zero
import Theorems.hex_75.hex_0e.Thm_GlobalTheory_UnipotentLog_exp_lg
import Theorems.hex_9f.hex_07.Thm_GlobalTheory_T_nilpotent_exp_injective_commuting
import Theorems.hex_4c.hex_b3.Thm_GlobalTheory_T_nilpotent_matrix_pow_dim_eq_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.UnipotentLog
namespace GlobalTheory.UnipotentLog
theorem _root_.solution : ∀ (G : Type) [CommGroup G] [TopologicalSpace G] (H : Set G) (L : G → ℂ), (∀ φ : G → ℂ, Continuous φ → (∀ s t, φ (s * t) = φ s + φ t) → (∀ γ ∈ H, φ γ = 0) → ∃ A : ℂ, ∀ t, φ t = A * L t) → ∀ (d : ℕ) (u : G →* Matrix (Fin d) (Fin d) ℂ), (∀ s, IsNilpotent (u s - 1)) → (∀ γ ∈ H, u γ = 1) → (∀ i j, Continuous fun s => u s i j) → ∃ (K : ℕ) (M : ℕ → Matrix (Fin d) (Fin d) ℂ), ∀ s, u s = ∑ k ∈ Finset.range K, L s ^ k • M k := by
  intro G _ _ H L hL d u hn hH hc
  set N : G → Matrix (Fin d) (Fin d) ℂ := fun s => lg d (u s - 1) with hN
  have hexp : ∀ s, IsNilpotent.exp (N s) = u s := fun s => by
    rw [hN]; simp only; rw [exp_lg (hn s)]; abel
  have hnil : ∀ s, IsNilpotent (N s) := fun s => isNilpotent_lg (hn s)
  have hcomm : ∀ s t, Commute (N s) (N t) := fun s t => by
    have h : Commute (u s) (u t) := (Commute.all s t).map u
    exact commute_lg ((h.sub_left (Commute.one_left _)).sub_right (Commute.one_right _))
  have hadd : ∀ s t, N (s * t) = N s + N t := fun s t => by
    refine GlobalTheory.T.nilpotent_exp_injective_commuting _ _ _ ((hcomm _ _).add_right (hcomm _ _)) (hnil _)
      ((hcomm s t).isNilpotent_add (hnil s) (hnil t)) ?_
    rw [IsNilpotent.exp_add_of_commute (hcomm s t) (hnil s) (hnil t), hexp, hexp, hexp, map_mul]
  have hu : Continuous fun s => u s := continuous_matrix hc
  have hNc : Continuous N := (continuous_lg d).comp (hu.sub continuous_const)
  have hent : ∀ i j, ∃ A : ℂ, ∀ t, N t i j = A * L t := fun i j =>
    hL (fun t => N t i j) (hNc.matrix_elem i j) (fun s t => by simp [hadd])
      (fun γ hγ => by simp [hN, hH γ hγ, lg_zero])
  choose A hA using hent
  have hNs : ∀ s, N s = L s • Matrix.of A := fun s => by
    ext i j
    simp [hA, mul_comm]
  refine ⟨d, fun k => (k.factorial : ℚ)⁻¹ • (Matrix.of A) ^ k, fun s => ?_⟩
  rw [← hexp, IsNilpotent.exp_eq_sum (GlobalTheory.T.nilpotent_matrix_pow_dim_eq_zero d _ (hnil s)), hNs]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_pow, smul_comm]
end GlobalTheory.UnipotentLog
