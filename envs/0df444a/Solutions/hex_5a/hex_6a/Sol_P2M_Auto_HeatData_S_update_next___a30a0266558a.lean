-- Prove2me | solution 1 for P2M_Auto_HeatData_S_update_next___a30a0266558a
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T19:15:09.230132+00:00
-- url     : https://prove2.me/submissions/b7c4fe4c-b306-40f6-8db8-f295babb710c

module
public import Mathlib
public import Definitions.hex_68.hex_93.Def_Triangular_Defs
public import Definitions.hex_f5.hex_87.Def_Triangular_Auto_TriangularHT
public import Theorems.hex_9e.hex_65.Thm_Auto_HeatData_S_eq_wGram
public import Theorems.hex_a8.hex_29.Thm_Auto_HeatData_fin3_ne_succ
public import Theorems.hex_5c.hex_6b.Thm_Auto_HeatData_fin3_succ_ne_pred
public import Theorems.hex_23.hex_23.Thm_P2M_Auto_HeatData_w_update_ne___7eef3067864c
public import Theorems.hex_c8.hex_96.Thm_P2M_Auto_HeatData_w_update_self___e5e807597e26
public import Theorems.hex_59.hex_60.Thm_P2M_Auto_HeatData_Bnext_update___37794f5ef3ab
public import Theorems.hex_b2.hex_23.Thm_P2M_Auto_HeatData_Bprev_update___c335d4919a13

set_option autoImplicit true
@[expose] public section
public section
public section
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder ENNReal NNReal
open Matrix MeasureTheory Filter Topology
public section
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder ENNReal NNReal
open Matrix MeasureTheory Filter Topology Real
open Auto
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
open Auto.HeatData
variable (Hd : HeatData ι) (p σ : Fin 3 → ℝ)
namespace Auto.HeatData
theorem _root_.solution (hh : 0 ≤ Hd.h) (hσ : ∀ k, 0 < σ k) (v : Fin 3) {τ : ℝ} (hτ : 0 < τ) :
    Hd.S p (Function.update σ (v + 1) τ) v = wGram (Hd.Bprev p σ v) (Hd.w p σ (v - 1)) + wGram
      (Hd.Bnext p σ v) (gweight Hd.u Hd.h τ (p (v + 1))) := by
  rw [S_eq_wGram Hd p _ hh (by simpa using hτ) (by
      rw [Function.update_of_ne (fin3_succ_ne_pred v).symm]; exact hσ _),
    Bnext_update_σ Hd p σ (fin3_ne_succ v).symm,
    Bprev_update_σ Hd p σ (fin3_ne_succ v).symm, w_update_self_σ,
    w_update_ne_σ Hd p σ (fin3_succ_ne_pred v).symm, add_comm]
end Auto.HeatData
