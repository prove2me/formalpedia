-- Prove2me | solution 1 for Nikodym.Scaffold.trace_sq_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:18:06.637234+00:00
-- url     : https://prove2.me/submissions/3105b523-2238-47aa-b934-82e80e5e092c

import Definitions.hex_a0.hex_e8.Def_Nikodym_Construction_Digits
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
import Theorems.hex_88.hex_a6.Thm_Nikodym_Scaffold_radix_apply
import Theorems.hex_be.hex_7e.Thm_Nikodym_Params_D_one
import Theorems.hex_bf.hex_02.Thm_Nikodym_Params_D_zero
import Theorems.hex_03.hex_3d.Thm_Nikodym_Scaffold_D_cons_succ
import Theorems.hex_cd.hex_fc.Thm_Nikodym_Scaffold_D_cons_zero
import Theorems.hex_06.hex_34.Thm_Nikodym_Scaffold_D_zero
import Theorems.hex_61.hex_5b.Thm_Nikodym_Scaffold_coe_boxFinset
import Theorems.hex_18.hex_10.Thm_Nikodym_Scaffold_emb_apply
import Theorems.hex_71.hex_f6.Thm_Nikodym_Scaffold_mem_box
import Theorems.hex_79.hex_b8.Thm_Nikodym_Scaffold_mem_boxFinset
import Theorems.hex_6f.hex_1b.Thm_Nikodym_Scaffold_neg_mem_box_iff
attribute [local simp] Nikodym.Params.D_one
attribute [local simp] Nikodym.Params.D_zero
attribute [local simp] Nikodym.Scaffold.D_cons_succ
attribute [local simp] Nikodym.Scaffold.D_cons_zero
attribute [local simp] Nikodym.Scaffold.D_zero
attribute [local simp] Nikodym.Scaffold.coe_boxFinset
attribute [local simp] Nikodym.Scaffold.emb_apply
attribute [local simp] Nikodym.Scaffold.mem_box
attribute [local simp] Nikodym.Scaffold.mem_boxFinset
attribute [local simp] Nikodym.Scaffold.neg_mem_box_iff


attribute [local simp] Nikodym.Scaffold.radix_apply

set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
variable {n q k : ℕ} {ρ : ℝ}
namespace Nikodym.Scaffold
theorem _root_.solution {x : R} {T : ℝ} (hx : ∀ i, |σ i x| ≤ T) :
    trace σ (x ^ 2) ≤ Fintype.card ι * T ^ 2 := by
  unfold trace
  calc ∑ i, σ i (x ^ 2) = ∑ i, (σ i x) ^ 2 := by simp [map_pow]
    _ ≤ ∑ _i : ι, T ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hx i) 2
    _ = Fintype.card ι * T ^ 2 := by simp
end Nikodym.Scaffold
