-- Prove2me | solution 1 for GlobalTheory.PhiGam.Close.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:38:56.696118+00:00
-- url     : https://prove2.me/submissions/62898c3a-b358-4b3e-8591-4fd00ad07482

import Mathlib
import Definitions.hex_5d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesOneAddConstMulXMulInv
import Definitions.hex_00.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CloseVectorNeZero
import Theorems.hex_3e.hex_50.Thm_GlobalTheory_PhiGam_Close_mem_sh_of
import Theorems.hex_8c.hex_87.Thm_GlobalTheory_PhiGam_Close_sh_le
import Theorems.hex_da.hex_be.Thm_GlobalTheory_PhiGam_Close_sh_zero
import Theorems.hex_57.hex_86.Thm_GlobalTheory_PhiGam_Close_pow_smul_mem
import Theorems.hex_10.hex_13.Thm_GlobalTheory_PhiGam_Close_key
import Theorems.hex_01.hex_8e.Thm_GlobalTheory_PhiGam_Close_exists_pow
import Theorems.hex_e1.hex_8c.Thm_GlobalTheory_PhiGam_Close_le_sg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PhiGam
open scoped LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.PhiGam GlobalTheory.PhiGam.Close
variable {k : Type} [Field k]
variable {V : Type} [AddCommGroup V] [Module k⸨X⸩ V] [Module k⟦X⟧ V] [Module k V]
  [IsScalarTower k⟦X⟧ k⸨X⸩ V]
namespace GlobalTheory.PhiGam.Close
theorem _root_.solution : ∀ {k : Type} [Field k] {l : ℕ} [Fact l.Prime] [CharP k l] (R : RingPG k l) {n : ℕ} [NeZero n] {V : Type} [AddCommGroup V] [Module k⸨X⸩ V] [Module k⟦X⟧ V] [Module k V] [IsScalarTower k⟦X⟧ k⸨X⸩ V] [IsScalarTower k k⸨X⸩ V] [IsScalarTower k k⟦X⟧ V] [FiniteDimensional k⸨X⸩ V] (D : ModPG R n V), ∀ (h : ZMod n → ℕ) (N₁ N₂ : ZMod n → Submodule k⟦X⟧ V), (∀ i, IsLat (N₁ i)) → (∀ i, IsLat (N₂ i)) → CondAB D.φ (fun _ => 0) (fun i => h i) N₁ → CondAB D.φ (fun _ => 0) (fun i => h i) N₂ → ∀ i, sh (sg l h i) (N₁ i) ≤ N₂ i := by
  intro k _ l hl _ R n _ V _ _ _ _ _ _ _ _ D h N₁ N₂ h₁ h₂ c₁ c₂ i
  classical
  have hex : ∀ i, ∃ a : ℕ, ∀ x ∈ N₁ i, vv k ^ a • x ∈ N₂ i := fun i => exists_pow (h₁ i).1 (h₂ i).2
  have hrec : ∀ i, Nat.find (hex (i - 1)) ≤ (Nat.find (hex i) + h i) / l := by
    intro i
    refine Nat.find_min' _ fun x hx => ?_
    refine key hl.out.pos R (D.φ i) (D.φ_semi i) (D.etale i) _ (h₂ _) _ x ?_
    have e1 : D.φ i x ∈ N₁ i := by
      have := (c₁ i).1 (Submodule.subset_span ⟨x, hx, rfl⟩)
      rwa [sh_zero] at this
    have e2 := (c₂ i).2 (mem_sh_of (h i) _ (Nat.find_spec (hex i) _ e1))
    rwa [← mul_smul, ← pow_add, add_comm] at e2
  have hle := le_sg hl.out.one_lt h (fun i => Nat.find (hex i)) (fun i => by
    have := hrec (i + 1)
    simp only [add_sub_cancel_right] at this
    exact (Nat.mul_le_mul_left l this).trans (Nat.mul_div_le _ _)) i
  exact sh_le fun x hx => pow_smul_mem hle (Nat.find_spec (hex i) x hx)
end GlobalTheory.PhiGam.Close
