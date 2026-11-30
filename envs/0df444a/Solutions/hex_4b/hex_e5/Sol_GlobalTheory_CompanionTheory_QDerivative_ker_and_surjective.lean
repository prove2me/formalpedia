-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.QDerivative.ker_and_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:49:11.01723+00:00
-- url     : https://prove2.me/submissions/16d3eb43-9046-4d2c-b861-42d8d31cfc1f

import Mathlib
import Definitions.hex_83.hex_d6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_SubThickRees
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_ea.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConnectionOnDividedPowerBasis
import Theorems.hex_ca.hex_a6.Thm_GlobalTheory_CompanionTheory_QDerivative_shift_e
import Theorems.hex_c3.hex_45.Thm_GlobalTheory_CompanionTheory_QDerivative_raise_e
import Theorems.hex_98.hex_32.Thm_GlobalTheory_CompanionTheory_QDerivative_pow_sub_mem
import Theorems.hex_59.hex_d7.Thm_GlobalTheory_CompanionTheory_QDerivative_exists_nilpotent_ideal
import Theorems.hex_ed.hex_75.Thm_GlobalTheory_CompanionTheory_QDerivative_nilpotent_of_pow_mem
import Theorems.hex_6b.hex_9c.Thm_GlobalTheory_CompanionTheory_QDerivative_sub_raise_mem
import Theorems.hex_61.hex_80.Thm_GlobalTheory_CompanionTheory_QDerivative_raise_pow_mem
import Theorems.hex_b3.hex_dd.Thm_GlobalTheory_CompanionTheory_QDerivative_mul_shift_mem_grade
import Theorems.hex_f5.hex_bd.Thm_GlobalTheory_CompanionTheory_QDerivative_shift_mem_grade
import Theorems.hex_fc.hex_0f.Thm_GlobalTheory_CompanionTheory_QDerivative_exists_eq_add_shift
import Theorems.hex_0a.hex_bb.Thm_GlobalTheory_DeRham_IsLieImage_sub_mem
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul


attribute [local simp] GlobalTheory.CompanionTheory.QDerivative.shift_e
attribute [local simp] GlobalTheory.CompanionTheory.QDerivative.raise_e

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Polynomial DividedPowers GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.QDerivative
variable {B M : Type} [CommRing B] [AddCommGroup M] [Module B M]
namespace GlobalTheory.CompanionTheory.QDerivative
theorem _root_.solution : ∀ {B M : Type} [CommRing B] [AddCommGroup M] [Module B M] (e : Module.Basis ℕ B M) (I : ℕ → Ideal B) (p : ℕ) (q : B) (ν : ℕ → B) (D : M →ₗ[B] M), p ≠ 0 → IsNilpotent (p : B) → IsNilpotent (q - 1) → (∀ a c, I a * I c ≤ I (a + c)) → (∀ a c, a ≤ c → I c ≤ I a) → ν 1 = 1 → (∀ m, ν (m + 1) ∈ I m) → (∀ m, 2 ≤ m → IsNilpotent (ν m)) → (∃ N, ∀ m, N ≤ m → ν m = 0) → (∀ k, D (e k) = (∑ i ∈ Finset.range k, q ^ i) • e k + ∑ m ∈ Finset.range k, (ν (m + 1) * q ^ (k - (m + 1))) • e (k - (m + 1))) → (∀ z, D z = 0 → ∃ c : B, z = c • e 0) ∧ ∀ (r : ℕ) (z : M), (∀ k, e.repr z k ∈ I (r - k)) → ∃ y, (∀ k, e.repr y k ∈ I (r + 1 - k)) ∧ D y = z := by
  intro B M _ _ _ e I p q ν D hp0 hpn hqn hmul hanti hν1 hνI hνn hνN hD
  obtain ⟨J, hJ, hpJ, hqJ, hνJ⟩ := exists_nilpotent_ideal (p : B) q ν hpn hqn hνn hνN
  have hstable : ∀ y ∈ J • (⊤ : Submodule B M), (D * shift e - 1) y ∈ J • (⊤ : Submodule B M) := by
    intro y hy
    refine Submodule.smul_induction_on hy ?_ ?_
    · intro r hr n _
      rw [map_smul]
      exact Submodule.smul_mem_smul hr trivial
    · intro x y hx hy
      rw [map_add]
      exact Submodule.add_mem _ hx hy
  have hVp : ∀ z, ((D * shift e - 1) ^ p) z ∈ J • (⊤ : Submodule B M) := by
    intro z
    have h1 := pow_sub_mem _ (D * shift e - 1) (raise e) hstable
      (sub_raise_mem e J q ν D hqJ hνJ hν1 hD) p z
    have h2 := raise_pow_mem e J p hp0 hpJ z
    have h3 := Submodule.add_mem _ h1 h2
    simpa using h3
  have hV : IsNilpotent (D * shift e - 1 : Module.End B M) :=
    (nilpotent_of_pow_mem J hJ _ hVp).of_pow
  have hW : IsNilpotent (1 - D * shift e : Module.End B M) := by
    rw [← neg_sub]
    exact hV.neg
  obtain ⟨n, hn⟩ := hW
  set T : Module.End B M := D * shift e with hTdef
  set Wm : Module.End B M := 1 - T with hWm
  have h1W : 1 - Wm = T := by simp [hWm]
  set R : Module.End B M := ∑ i ∈ Finset.range n, Wm ^ i with hR
  have hTR : T * R = 1 := by
    have := mul_neg_geom_sum Wm n
    rwa [h1W, hn, sub_zero] at this
  have hRT : R * T = 1 := by
    have := geom_sum_mul_neg Wm n
    rwa [h1W, hn, sub_zero] at this
  constructor
  · intro z hz
    obtain ⟨c, z', rfl⟩ := exists_eq_add_shift e z
    have hD0 : D (e 0) = 0 := by simpa using hD 0
    have hTz : T z' = 0 := by
      have : D (c • e 0 + shift e z') = T z' := by
        simp [hTdef, Module.End.mul_apply, hD0]
      rwa [this] at hz
    have hz' : z' = 0 := by
      have : (R * T) z' = z' := by rw [hRT]; rfl
      rw [← this, Module.End.mul_apply, hTz, map_zero]
    exact ⟨c, by simp [hz']⟩
  · intro r z hz
    have hTG : ∀ y ∈ grade e I r, T y ∈ grade e I r :=
      mul_shift_mem_grade e I q ν D hmul hanti hνI hD r
    have hWG : ∀ y ∈ grade e I r, Wm y ∈ grade e I r := by
      intro y hy
      simpa [hWm] using Submodule.sub_mem _ hy (hTG y hy)
    have hpow : ∀ i, ∀ y ∈ grade e I r, (Wm ^ i) y ∈ grade e I r := by
      intro i
      induction i with
      | zero => intro y hy; simpa using hy
      | succ i ih =>
        intro y hy
        rw [pow_succ', Module.End.mul_apply]
        exact hWG _ (ih y hy)
    have hRG : R z ∈ grade e I r := by
      rw [hR, LinearMap.sum_apply]
      exact Submodule.sum_mem _ fun i _ => hpow i z hz
    refine ⟨shift e (R z), shift_mem_grade e I r _ hRG, ?_⟩
    have : (T * R) z = z := by rw [hTR]; rfl
    simpa [hTdef, Module.End.mul_apply] using this
end GlobalTheory.CompanionTheory.QDerivative
