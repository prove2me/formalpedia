-- Prove2me | solution 1 for MetricSelfDualCompletion.Completion.Host.dual_good_FQspan_realizer
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:31:54.961417+00:00
-- url     : https://prove2.me/submissions/4109cce0-cbe5-469c-acf3-eaaf7da7332b

import Mathlib
import Definitions.hex_1c.hex_7a.Def_OAIThreeMachineSched01
import Definitions.hex_d3.hex_b8.Def_MetricSelfDualCompletion_Completion_Encoding
import Definitions.hex_d5.hex_c9.Def_MetricSelfDualCompletion_Completion_Host_FieldCodes
import Definitions.hex_dc.hex_12.Def_MetricSelfDualCompletion_Completion_Host_AGRows
import Theorems.hex_1b.hex_a0.Thm_MetricSelfDualCompletion_Completion_Host_AG_ag_rows_dual_good
import Theorems.hex_01.hex_33.Thm_MetricSelfDualCompletion_Completion_Host_AG_ag_rows_realizer
open OAI.ThreeMachine.StackCompiler QEC.Coding MetricSelfDualCompletion.Completion MetricSelfDualCompletion.Completion.Host
lemma glue_hamming_comp {K : Type} [Field K] [DecidableEq K] {α β : Type} [Fintype α] [Fintype β]
    (e : α ≃ β) (y : β → K) : hammingNorm (y ∘ e) = hammingNorm y := by
  unfold hammingNorm
  exact Finset.card_equiv e (by intro i; simp)
lemma glue_bounds (Δ : ℕ) (hΔ : 1 ≤ Δ) :
    (Δ : ℝ) ≤ (1 / 5 : ℝ) * ((240 * 16 ^ MetricSelfDualCompletion.Completion.Host.AG.levelOf Δ : ℕ) : ℝ) ∧
      (((240 * 16 ^ MetricSelfDualCompletion.Completion.Host.AG.levelOf Δ : ℕ) : ℝ)) ≤ 3840 * Δ := by
  unfold MetricSelfDualCompletion.Completion.Host.AG.levelOf
  have h1 : Δ < 16 ^ (Nat.log 16 Δ + 1) := Nat.lt_pow_succ_log_self (by norm_num) Δ
  have h2 : 16 ^ Nat.log 16 Δ ≤ Δ := Nat.pow_log_le_self 16 (by omega)
  constructor
  · have : (Δ : ℝ) ≤ ((16 ^ (Nat.log 16 Δ + 1) : ℕ) : ℝ) := by exact_mod_cast h1.le
    push_cast at this ⊢
    nlinarith [pow_pos (show (0:ℝ) < 16 by norm_num) (Nat.log 16 Δ + 1)]
  · have : ((16 ^ Nat.log 16 Δ : ℕ) : ℝ) ≤ Δ := by exact_mod_cast h2
    push_cast at this ⊢
    rw [pow_succ]
    nlinarith
theorem solution :
    ∃ (r : ℕ) (K : Type) (_ : Field K) (_ : Fintype K) (_ : DecidableEq K)
      (_ : Module (ZMod 2) K) (e : K ≃ₗ[ZMod 2] (Fin r → ZMod 2)),
    ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧
    ∃ (F : List Bool → List Bool) (R : Realizer F),
      (∃ C d : ℕ, ∀ xs, volume (F xs) + R.time xs ≤ C * (volume xs + 1) ^ d) ∧
      ∀ Δ : ℕ, 1 ≤ Δ →
        ∃ (n : ℕ) (D : Submodule K (Fin n → K)),
          (Δ : ℝ) ≤ δ * n ∧ (n : ℝ) ≤ c * Δ ∧
          HasMinDistK D (δ * n) ∧ HasMinDistK (codeDualK D) (δ * n) ∧
          ∃ (k : ℕ) (B : Fin k → Fin n → K),
            Submodule.span K (Set.range B) = D ∧
            F (encNat Δ) = encMatrix (flatK e B) := by
  obtain ⟨F, R, hpoly, hF⟩ := MetricSelfDualCompletion.Completion.Host.AG.ag_rows_realizer
  refine ⟨8, F256, inferInstance, inferInstance, inferInstance, inferInstance, f256Coordinates,
    1 / 5, 3840, by norm_num, by norm_num, F, R, hpoly, ?_⟩
  intro Δ hΔ
  obtain ⟨e, k, ρ, hρ, hFe⟩ := hF Δ
  have hb := glue_bounds Δ hΔ
  have hh1 : 1 ≤ MetricSelfDualCompletion.Completion.Host.AG.levelOf Δ := by
    simp [MetricSelfDualCompletion.Completion.Host.AG.levelOf]
  revert e ρ hρ hFe hb hh1
  generalize MetricSelfDualCompletion.Completion.Host.AG.levelOf Δ = h
  intro e ρ hρ hFe hb hh1
  obtain ⟨-, hd, hdd⟩ := MetricSelfDualCompletion.Completion.Host.AG.ag_rows_dual_good h hh1
  let L : (MetricSelfDualCompletion.Completion.Host.AG.Pt h → F256) →ₗ[F256]
      (Fin (240 * 16 ^ h) → F256) := LinearMap.funLeft F256 F256 e
  let C := MetricSelfDualCompletion.Completion.Host.AG.agCode h
  refine ⟨240 * 16 ^ h, C.map L, hb.1, hb.2, ?_, ?_, k,
    fun a c => MetricSelfDualCompletion.Completion.Host.AG.agRow h (ρ a) (e c), ?_, hFe⟩
  · intro x hx hx0
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hx
    have hy0 : y ≠ 0 := by
      rintro rfl; exact hx0 (map_zero L)
    have := hd y hy hy0
    have hw : hammingNorm (L y) = hammingNorm y := glue_hamming_comp e y
    rw [hw]
    convert this using 3
  · intro x hx hx0
    have hy : x ∘ e.symm ∈ codeDualK C := by
      intro c hc
      have := hx (L c) (Submodule.mem_map_of_mem hc)
      rw [dotProduct_comp_equiv_symm]
      exact this
    have hy0 : x ∘ e.symm ≠ 0 := by
      intro h0; apply hx0; funext i
      have := congrFun h0 (e i); simpa using this
    have := hdd _ hy hy0
    have hw : hammingNorm (x ∘ e.symm) = hammingNorm x := glue_hamming_comp e.symm x
    rw [← hw]
    convert this using 3
  · have : Set.range (fun a c => MetricSelfDualCompletion.Completion.Host.AG.agRow h (ρ a) (e c))
        = L '' Set.range (MetricSelfDualCompletion.Completion.Host.AG.agRow h) := by
      ext v; constructor
      · rintro ⟨a, rfl⟩; exact ⟨_, ⟨ρ a, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
        obtain ⟨a, ha⟩ := hρ t
        exact ⟨a, by rw [← ha]; rfl⟩
    rw [this, Submodule.span_image]
    rfl
