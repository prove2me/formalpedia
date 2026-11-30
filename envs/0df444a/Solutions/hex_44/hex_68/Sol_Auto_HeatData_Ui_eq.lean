-- Prove2me | solution 1 for Auto.HeatData.Ui_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T19:16:55.096988+00:00
-- url     : https://prove2.me/submissions/6f1ab791-c11c-45dc-8cc7-58992767d647

module
public import Mathlib
public import Definitions.hex_68.hex_93.Def_Triangular_Defs
public import Definitions.hex_f5.hex_87.Def_Triangular_Auto_TriangularHT
public import Theorems.hex_da.hex_71.Thm_Auto_HeatData_rdiag_conjTranspose
public import Theorems.hex_74.hex_e2.Thm_Auto_HeatData_R_eq
public import Theorems.hex_44.hex_79.Thm_Auto_HeatData_sqw_N_sqw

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
theorem _root_.solution (hh : 0 < Hd.h) {v : Fin 3} (hσ : 0 < σ v) :
    Hd.Ui p σ v = (Hd.R p σ v)ᴴ * Hd.N p σ v * Hd.R p σ v := by
  rw [R_eq, Ui, wGram, Brow, ← Hd.sqw_N_sqw p σ hh hσ]
  simp only [Matrix.conjTranspose_mul, rdiag_conjTranspose, Matrix.mul_assoc]
end Auto.HeatData
