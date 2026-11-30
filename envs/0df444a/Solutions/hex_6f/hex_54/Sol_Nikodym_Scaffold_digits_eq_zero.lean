-- Prove2me | solution 1 for Nikodym.Scaffold.digits_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:02:55.236179+00:00
-- url     : https://prove2.me/submissions/88f2c9c9-aab7-4bd2-9517-3e49bf04528a

import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold
import Definitions.hex_a0.hex_e8.Def_Nikodym_Construction_Digits
import Theorems.hex_06.hex_34.Thm_Nikodym_Scaffold_D_zero
import Theorems.hex_ec.hex_82.Thm_Nikodym_Scaffold_D_succ
import Theorems.hex_cd.hex_fc.Thm_Nikodym_Scaffold_D_cons_zero
import Theorems.hex_03.hex_3d.Thm_Nikodym_Scaffold_D_cons_succ
import Theorems.hex_61.hex_5b.Thm_Nikodym_Scaffold_coe_boxFinset
import Theorems.hex_18.hex_10.Thm_Nikodym_Scaffold_emb_apply
import Theorems.hex_71.hex_f6.Thm_Nikodym_Scaffold_mem_box
import Theorems.hex_79.hex_b8.Thm_Nikodym_Scaffold_mem_boxFinset
import Theorems.hex_6f.hex_1b.Thm_Nikodym_Scaffold_neg_mem_box_iff
import Theorems.hex_22.hex_51.Thm_Nikodym_Scaffold_norm_emb_le
import Theorems.hex_83.hex_cf.Thm_Nikodym_Scaffold_norm_emb_natCast_mul
import Theorems.hex_21.hex_ee.Thm_Nikodym_Scaffold_one_le_norm_emb
attribute [local simp] Nikodym.Scaffold.coe_boxFinset
attribute [local simp] Nikodym.Scaffold.emb_apply
attribute [local simp] Nikodym.Scaffold.mem_box
attribute [local simp] Nikodym.Scaffold.mem_boxFinset
attribute [local simp] Nikodym.Scaffold.neg_mem_box_iff


attribute [local simp] Nikodym.Scaffold.D_zero
attribute [local simp] Nikodym.Scaffold.D_cons_zero
attribute [local simp] Nikodym.Scaffold.D_cons_succ

set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
namespace Nikodym.Scaffold
theorem _root_.solution (h : Scaffold b σ φ K₀ K₁) {θ : ℝ}
    (hθ : θ * Real.sqrt (Fintype.card ι) < 1) {k : ℕ} (Q : Fin k → ℕ) (hQ : ∀ i, 1 ≤ Q i)
    (β : Fin k → R) (hβ : ∀ i, β i ∈ box σ (θ * Q i))
    (hsum : ∑ i, (D Q i : R) * β i = 0) : β = 0 := by
  induction k with
  | zero => funext i; exact i.elim0
  | succ k ih =>
    -- split off the head term
    rw [Fin.sum_univ_succ, D_zero, Nat.cast_one, one_mul] at hsum
    simp only [D_succ, Nat.cast_mul, mul_assoc, ← Finset.mul_sum] at hsum
    set S : R := ∑ i : Fin k, (D (Fin.tail Q) i : R) * β i.succ with hS
    have hβ0 : β 0 = (Q 0 : R) * (-S) := by rw [mul_neg, eq_neg_iff_add_eq_zero]; exact hsum
    -- the head coefficient forces `S = 0`
    have hS0 : S = 0 := by
      by_contra hne
      have h1 : 1 ≤ ‖emb σ (-S)‖ := h.one_le_norm_emb (neg_ne_zero.mpr hne)
      have hQ0 : (1 : ℝ) ≤ Q 0 := by exact_mod_cast hQ 0
      have hle : ‖emb σ (β 0)‖ ≤ Real.sqrt (Fintype.card ι) * (θ * Q 0) := norm_emb_le (hβ 0)
      rw [hβ0, norm_emb_natCast_mul] at hle
      have hsq : 0 ≤ Real.sqrt (Fintype.card ι) := Real.sqrt_nonneg _
      nlinarith
    have hβ0' : β 0 = 0 := by rw [hβ0, hS0, neg_zero, mul_zero]
    -- the tail vanishes by the induction hypothesis
    have htail : Fin.tail β = 0 :=
      ih (Fin.tail Q) (fun i ↦ hQ i.succ) (Fin.tail β) (fun i ↦ hβ i.succ) hS0
    funext i
    induction i using Fin.cases with
    | zero => exact hβ0'
    | succ j => exact congrFun htail j
end Nikodym.Scaffold
