-- Prove2me | solution 1 for UnitaryProducts.PaperProof.jumpSegment_second_derivWithin
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:15:15.646414+00:00
-- url     : https://prove2.me/submissions/c7dd54cb-3759-49f1-82c5-230957a01db9

module
public import Definitions.hex_44.hex_06.Def_UnitaryProducts_PaperProof_UnifiedJumpsSupport
public import Definitions.hex_4d.hex_bf.Def_UnitaryProducts_PaperProof_AffineJumps
public import Theorems.hex_0e.hex_aa.Thm_UnitaryProducts_PaperProof_jumpSegment_derivWithin
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Real Complex Set Filter MeasureTheory
open scoped Topology BigOperators Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
local notation "J" => Icc (0 : ℝ) 1
set_option maxHeartbeats 800000
namespace UnitaryProducts.PaperProof
theorem _root_.solution (A B : 𝕄) {s : ℝ} (hs : s ∈ J) :
    derivWithin (derivWithin (jumpSegment A B) J) J s = 0 := by
  rw [derivWithin_congr (fun t ht ↦ jumpSegment_derivWithin A B ht)
    (jumpSegment_derivWithin A B hs)]
  simp
end UnitaryProducts.PaperProof
