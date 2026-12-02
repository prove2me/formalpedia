-- Prove2me | solution 1 for UnitaryProducts.PaperProof.Spin.familySlope_supNorm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:47:59.148758+00:00
-- url     : https://prove2.me/submissions/422d81bd-16f8-410d-95a6-d39b6ea8c452

module
public import Definitions.hex_fd.hex_bb.Def_UnitaryProducts_PaperProof_UnitExamples
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
public import Definitions.hex_7b.hex_fe.Def_UnitaryProducts_PaperProof_OddResonance
public import Definitions.hex_a4.hex_ff.Def_UnitaryProducts_PaperProof_PrecessingSpin
public import Theorems.hex_76.hex_ac.Thm_UnitaryProducts_PaperProof_Spin_familySlope_norm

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
theorem _root_.solution {ω : ℝ} (hω : 0 ≤ ω) (θ : ℝ) :
    unitSupNorm (familySlope ω θ) = ω * |θ| / 2 := by
  unfold unitSupNorm
  have he : (fun s ↦ ‖familySlope ω θ s‖) '' Icc (0 : ℝ) 1 = {ω * |θ| / 2} := by
    ext r
    constructor
    · rintro ⟨s, _, rfl⟩
      exact familySlope_norm hω θ s
    · intro hr
      have hr' : r = ω * |θ| / 2 := hr
      exact ⟨0, by constructor <;> norm_num, (familySlope_norm hω θ 0).trans hr'.symm⟩
  rw [he, csSup_singleton]
end UnitaryProducts.PaperProof.Spin
