-- Prove2me | solution 1 for UnitaryProducts.PaperProof.Spin.unit_product_closed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:26:37.461162+00:00
-- url     : https://prove2.me/submissions/feebed96-669d-4c3b-9a86-1020a912fc48

module
public import Definitions.hex_fd.hex_bb.Def_UnitaryProducts_PaperProof_UnitExamples
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
public import Definitions.hex_7b.hex_fe.Def_UnitaryProducts_PaperProof_OddResonance
public import Definitions.hex_a4.hex_ff.Def_UnitaryProducts_PaperProof_PrecessingSpin
public import Theorems.hex_6a.hex_32.Thm_UnitaryProducts_PaperProof_Spin_sampled_product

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
theorem _root_.solution (ω θ : ℝ) {T : ℕ} (hT : 0 < T) :
    (unitProduct (family ω θ) T).1 = evol Z (θ / 2) *
      (evol Z (-(θ / (2 * T))) * evol X (ω / 2)) ^ T := by
  rw [unitProduct, sampled_product]
  have htr : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  field_simp
end UnitaryProducts.PaperProof.Spin
