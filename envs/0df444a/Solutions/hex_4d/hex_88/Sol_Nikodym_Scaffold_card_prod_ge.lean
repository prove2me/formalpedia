-- Prove2me | solution 1 for Nikodym.Scaffold.card_prod_ge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:11:29.382079+00:00
-- url     : https://prove2.me/submissions/73666d08-05a6-4176-9ef8-ee3faa056d40

import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
import Definitions.hex_19.hex_35.Def_Nikodym_Construction_Tangent
import Definitions.hex_8a.hex_88.Def_Nikodym_Construction_Count
import Theorems.hex_4f.hex_5f.Thm_P2M_Nikodym_Scaffold_rho_pos__69af7f89fa90
import Theorems.hex_33.hex_c6.Thm_Nikodym_Scaffold_gamma_pos
import Theorems.hex_7d.hex_ac.Thm_Nikodym_Scaffold_energyConst_pos
import Theorems.hex_c9.hex_ae.Thm_Nikodym_Scaffold_traceConst_pos
import Theorems.hex_56.hex_e5.Thm_Nikodym_Scaffold_E01const_pos
import Theorems.hex_76.hex_03.Thm_Nikodym_Scaffold_card_energyFiber_ge
import Theorems.hex_ff.hex_f1.Thm_Nikodym_Scaffold_card_traceFiber_ge
import Theorems.hex_be.hex_7e.Thm_Nikodym_Params_D_one
import Theorems.hex_bf.hex_02.Thm_Nikodym_Params_D_zero
import Theorems.hex_b1.hex_d7.Thm_Nikodym_Params_one_le_q_of_threshold
import Theorems.hex_03.hex_3d.Thm_Nikodym_Scaffold_D_cons_succ
import Theorems.hex_cd.hex_fc.Thm_Nikodym_Scaffold_D_cons_zero
import Theorems.hex_06.hex_34.Thm_Nikodym_Scaffold_D_zero
import Theorems.hex_61.hex_5b.Thm_Nikodym_Scaffold_coe_boxFinset
import Theorems.hex_d8.hex_b1.Thm_Nikodym_Scaffold_dir_castSucc
import Theorems.hex_06.hex_04.Thm_Nikodym_Scaffold_dir_last
import Theorems.hex_18.hex_10.Thm_Nikodym_Scaffold_emb_apply
import Theorems.hex_71.hex_f6.Thm_Nikodym_Scaffold_mem_box
import Theorems.hex_79.hex_b8.Thm_Nikodym_Scaffold_mem_boxFinset
import Theorems.hex_6f.hex_1b.Thm_Nikodym_Scaffold_neg_mem_box_iff
import Theorems.hex_b9.hex_83.Thm_Nikodym_Scaffold_ptFamily_castSucc
import Theorems.hex_12.hex_2b.Thm_Nikodym_Scaffold_ptFamily_last
import Theorems.hex_c3.hex_e0.Thm_Nikodym_Scaffold_pt_castSucc
import Theorems.hex_59.hex_b5.Thm_Nikodym_Scaffold_pt_last
import Theorems.hex_88.hex_a6.Thm_Nikodym_Scaffold_radix_apply
attribute [local simp] Nikodym.Params.D_one
attribute [local simp] Nikodym.Params.D_zero
attribute [local simp] Nikodym.Scaffold.D_cons_succ
attribute [local simp] Nikodym.Scaffold.D_cons_zero
attribute [local simp] Nikodym.Scaffold.D_zero
attribute [local simp] Nikodym.Scaffold.coe_boxFinset
attribute [local simp] Nikodym.Scaffold.dir_castSucc
attribute [local simp] Nikodym.Scaffold.dir_last
attribute [local simp] Nikodym.Scaffold.emb_apply
attribute [local simp] Nikodym.Scaffold.mem_box
attribute [local simp] Nikodym.Scaffold.mem_boxFinset
attribute [local simp] Nikodym.Scaffold.neg_mem_box_iff
attribute [local simp] Nikodym.Scaffold.ptFamily_castSucc
attribute [local simp] Nikodym.Scaffold.ptFamily_last
attribute [local simp] Nikodym.Scaffold.pt_castSucc
attribute [local simp] Nikodym.Scaffold.pt_last
attribute [local simp] Nikodym.Scaffold.radix_apply



set_option autoImplicit true
open Finset Real
open Nikodym
open Nikodym.Scaffold
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
variable {n q k : ℕ} {ρ γ : ℝ}
namespace Nikodym.Scaffold
theorem _root_.solution (S : Scaffold b σ φ K₀ K₁) (hK₀ : 0 < K₀) (hcard : Fintype.card ι = n)
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hq : 2 ^ (n * 2 ^ k) ≤ q) {A : Finset R}
    (hA : (gamma * Params.M n q / (Fintype.card ι * K₀)) ^ Fintype.card ι /
      ((2 * Fintype.card ι + 1) * (gamma * Params.M n q)) ≤ (A.card : ℝ))
    {B : Finset (Fin k → R)}
    (hB : ((digitSpace S n q k (rho n k)).card : ℝ) /
      (2 ^ k * ∏ i : Fin k, (Params.D n q (i.val + 2) : ℝ) ^ 2) ≤ B.card) :
    E01const n k K₀ * (q : ℝ) ^ ((k + 1 : ℝ) - (2 : ℝ)⁻¹ ^ k - 3 * (k + 1) / n) ≤
      (A.card : ℝ) ^ k * B.card := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.succ_le_iff.mp hn)
  have hq1 : 1 ≤ q := Params.one_le_q_of_threshold (h := k + 1) hq
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.2 (Nat.succ_le_iff.mp hq1)
  have hq1' : (1 : ℝ) ≤ q := Nat.one_le_cast.2 hq1
  have hA' := card_traceFiber_ge hK₀ hcard hn hk hq gamma_pos hA
  have hB' := card_energyFiber_ge S hK₀ hcard hn hk hq (rho_pos' hn k).le hB
  have hcA : 0 < traceConst n K₀ := traceConst_pos hK₀ hn
  have hcB : 0 < energyConst n k K₀ := energyConst_pos (k := k) hK₀ hn
  -- rewrite the two bounds with the named constants
  have hA'' : traceConst n K₀ * (q : ℝ) ^ (1 - 1 / (n : ℝ)) ≤ (A.card : ℝ) := hA'
  have hB'' : energyConst n k K₀ * (q : ℝ) ^ (1 - (2 : ℝ)⁻¹ ^ k - 2 * k / n) ≤ (B.card : ℝ) := by
    simpa only [energyConst, digitConst] using hB'
  -- the exponent bookkeeping
  have hexp : (k + 1 : ℝ) - (2 : ℝ)⁻¹ ^ k - 3 * (k + 1) / n ≤
      (1 - 1 / (n : ℝ)) * k + (1 - (2 : ℝ)⁻¹ ^ k - 2 * k / n) := by
    have : 3 * (k : ℝ) / n ≤ 3 * (k + 1) / n := by
      gcongr
      linarith
    have h3 : (1 - 1 / (n : ℝ)) * k + (1 - (2 : ℝ)⁻¹ ^ k - 2 * k / n) =
        (k + 1 : ℝ) - (2 : ℝ)⁻¹ ^ k - 3 * k / n := by ring
    linarith
  calc E01const n k K₀ * (q : ℝ) ^ ((k + 1 : ℝ) - (2 : ℝ)⁻¹ ^ k - 3 * (k + 1) / n)
      ≤ E01const n k K₀ *
          (q : ℝ) ^ ((1 - 1 / (n : ℝ)) * k + (1 - (2 : ℝ)⁻¹ ^ k - 2 * k / n)) :=
        mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hq1' hexp)
          (E01const_pos hK₀ hn).le
    _ = (traceConst n K₀ * (q : ℝ) ^ (1 - 1 / (n : ℝ))) ^ k *
          (energyConst n k K₀ * (q : ℝ) ^ (1 - (2 : ℝ)⁻¹ ^ k - 2 * k / n)) := by
        rw [rpow_add hq0, rpow_mul hq0.le, rpow_natCast, E01const, mul_pow]
        ring
    _ ≤ (A.card : ℝ) ^ k * B.card :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) hA'' k) hB'' (by positivity)
          (by positivity)
end Nikodym.Scaffold
