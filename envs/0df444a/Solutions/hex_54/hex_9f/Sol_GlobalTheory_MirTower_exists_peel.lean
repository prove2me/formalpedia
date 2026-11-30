-- Prove2me | solution 1 for GlobalTheory.MirTower.exists_peel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:57:49.407522+00:00
-- url     : https://prove2.me/submissions/effa8823-6476-44fb-bcf6-9098427aabcb

import Mathlib
import Definitions.hex_14.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WhittakerLawUpperTriangularUnipotentAdelic
import Definitions.hex_6c.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEqColGenMulBlkU
import Theorems.hex_c8.hex_fd.Thm_GlobalTheory_MirTower_blkU_mem_mirU
import Theorems.hex_ec.hex_cd.Thm_GlobalTheory_CuspGeneric_posM_block_entry
import Theorems.hex_b3.hex_87.Thm_GlobalTheory_CuspGeneric_posM_col_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.CuspRep GlobalTheory.CuspGeneric
open GlobalTheory GlobalTheory.MirTower
variable {R : Type} [CommRing R] {a : ℕ}
namespace GlobalTheory.MirTower
theorem _root_.solution {m n : ℕ} (hmn : m ≤ n) {g : GL (Fin a) R} (hg : g ∈ mirU R a m) :
    ∃ u ∈ colGen R a n, ∃ g₀ ∈ mirU R a m, g = u * g₀ ∧
      (∀ i k : Fin a, n ≤ (k : ℕ) → g₀.val i k = (1 : Matrix (Fin a) (Fin a) R) i k) ∧
      ∀ i k : Fin a, (k : ℕ) < n → g₀.val i k = g.val i k := by
  by_cases hna : a ≤ n
  · exact ⟨1, one_mem _, g, hg, (one_mul g).symm, fun i k hk => absurd k.2 (by omega), fun _ _ _ => rfl⟩
  replace hna : n ≤ a := by omega
  induction hna using Nat.decreasingInduction with
  | self => exact ⟨1, one_mem _, g, hg, (one_mul g).symm, fun i k hk => absurd k.2 (by omega), fun _ _ _ => rfl⟩
  | of_succ n hn ih =>
    obtain ⟨u, hu, g₁, hg₁, rfl, h1, h2⟩ := ih (by omega)
    let y : UnipotentBlockColumnIndex a n n → R := fun t => g₁.val t.1.1 t.1.2
    have hrow : ∀ k : Fin a, (k : ℕ) = n → ∀ j, g₁.val k j = (1 : Matrix (Fin a) (Fin a) R) k j := by
      intro k hk j
      by_cases hj : j ≤ k
      · exact hg₁ k j (by omega) hj
      · exact h1 k j (by have : ¬ (j : ℕ) ≤ k := hj; omega)
    have hval : ∀ i j, ((blkU y)⁻¹ * g₁).val i j = g₁.val i j -
        if h : (i : ℕ) < n ∧ n ≤ (j : ℕ) ∧ (j : ℕ) ≤ n then y ⟨(i, j), h⟩ else 0 := by
      intro i j
      have e : ((blkU y)⁻¹ * g₁).val = (1 - posM Subtype.val y) * g₁.val := rfl
      rw [e, sub_mul, one_mul, posM_col_mul y _ hrow, Matrix.sub_apply, posM_block_entry]
    refine ⟨u * blkU y, mul_mem (Subgroup.closure_mono ?_ hu) (Subgroup.subset_closure ⟨n, le_rfl, y, rfl⟩),
      (blkU y)⁻¹ * g₁, mul_mem (inv_mem (blkU_mem_mirU m y)) hg₁, by group, fun i k hk => ?_, fun i k hk => ?_⟩
    · rintro _ ⟨k, hk, z, rfl⟩
      exact ⟨k, by omega, z, rfl⟩
    · rw [hval]
      split_ifs with h
      · rw [Matrix.one_apply_ne (fun e => by rw [e] at h; omega)]
        exact sub_self _
      · rw [sub_zero]
        by_cases hkn : n + 1 ≤ (k : ℕ)
        · exact h1 i k hkn
        · exact hg₁ i k (by omega) (by change (k : ℕ) ≤ i; omega)
    · rw [hval, dif_neg (by omega), sub_zero, h2 i k (by omega)]
end GlobalTheory.MirTower
