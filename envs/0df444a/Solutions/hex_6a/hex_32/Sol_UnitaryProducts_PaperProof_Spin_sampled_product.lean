-- Prove2me | solution 1 for UnitaryProducts.PaperProof.Spin.sampled_product
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:24:01.202961+00:00
-- url     : https://prove2.me/submissions/5cf4ec7a-ff1d-4492-aede-f6f5afb70e84

module
public import Definitions.hex_fd.hex_bb.Def_UnitaryProducts_PaperProof_UnitExamples
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
public import Definitions.hex_7b.hex_fe.Def_UnitaryProducts_PaperProof_OddResonance
public import Definitions.hex_a4.hex_ff.Def_UnitaryProducts_PaperProof_PrecessingSpin
public import Theorems.hex_d8.hex_f4.Thm_UnitaryProducts_PaperProof_Spin_evol_family
public import Theorems.hex_13.hex_71.Thm_UnitaryProducts_evol_add
public import Theorems.hex_3a.hex_90.Thm_UnitaryProducts_evol_zero
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Real Set Matrix Filter MeasureTheory Asymptotics
open UnitaryProducts UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof UnitaryProducts.PaperProof.Spin
attribute [local instance] matrixCStarAlgebra
namespace UnitaryProducts.PaperProof.Spin
theorem _root_.solution (ω θ : ℝ) (T n : ℕ) :
    pieceProduct (fun _ ↦ 1) (fun j ↦ family ω θ ((j : ℝ) / T)) n =
      evol Z (n * (θ / (2 * T))) *
        (evol Z (-(θ / (2 * T))) * evol X (ω / 2)) ^ n := by
  induction n with
  | zero => simp [pieceProduct, evol_zero]
  | succ n ih =>
    have hang : θ * ((n : ℝ) / T) / 2 = n * (θ / (2 * T)) := by ring
    have hcancel : evol Z (-(n * (θ / (2 * T)))) *
        evol Z (n * (θ / (2 * T))) = 1 := by
      rw [← evol_add, neg_add_cancel, evol_zero]
    have hjoin : evol Z ((n + 1 : ℕ) * (θ / (2 * T))) * evol Z (-(θ / (2 * T))) =
        evol Z (n * (θ / (2 * T))) := by
      rw [← evol_add]
      congr 1
      push_cast
      ring
    rw [pieceProduct, evol_family, one_mul, hang, ih, pow_succ']
    simp only [mul_assoc]
    rw [← mul_assoc (evol Z (-(n * (θ / (2 * T))))), hcancel, one_mul]
    rw [← mul_assoc (evol Z ((n + 1 : ℕ) * (θ / (2 * T)))), hjoin]
end UnitaryProducts.PaperProof.Spin
