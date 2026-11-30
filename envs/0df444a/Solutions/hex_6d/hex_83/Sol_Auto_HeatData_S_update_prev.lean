-- Prove2me | solution 1 for Auto.HeatData.S_update_prev
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T19:15:36.670515+00:00
-- url     : https://prove2.me/submissions/9428df4f-4cf7-45cf-b62a-7c949b85e3ee

module
public import Mathlib
public import Definitions.hex_68.hex_93.Def_Triangular_Defs
public import Definitions.hex_f5.hex_87.Def_Triangular_Auto_TriangularHT
public import Theorems.hex_9e.hex_65.Thm_Auto_HeatData_S_eq_wGram
public import Theorems.hex_86.hex_7c.Thm_Auto_HeatData_fin3_ne_pred
public import Theorems.hex_5c.hex_6b.Thm_Auto_HeatData_fin3_succ_ne_pred
public import Theorems.hex_5b.hex_4c.Thm_Auto_HeatData_w_update_ne
public import Theorems.hex_39.hex_8e.Thm_Auto_HeatData_w_update_self
public import Theorems.hex_01.hex_3a.Thm_Auto_HeatData_Bnext_update
public import Theorems.hex_5a.hex_29.Thm_Auto_HeatData_Bprev_update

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
theorem _root_.solution (hh : 0 ≤ Hd.h) (hσ : ∀ k, 0 < σ k) (v : Fin 3) (q : ℝ) :
    Hd.S (Function.update p (v - 1) q) σ v = wGram (Hd.Bnext p σ v) (Hd.w p σ (v + 1)) + wGram
      (Hd.Bprev p σ v) (gweight Hd.u Hd.h (σ (v - 1)) q) := by
  rw [S_eq_wGram Hd _ σ hh (hσ _) (hσ _), Bnext_update Hd p σ (fin3_ne_pred v).symm,
    Bprev_update Hd p σ (fin3_ne_pred v).symm, w_update_self,
    w_update_ne Hd p σ (fin3_succ_ne_pred v)]
end Auto.HeatData
