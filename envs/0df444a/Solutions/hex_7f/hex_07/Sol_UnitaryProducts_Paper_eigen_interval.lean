-- Prove2me | solution 1 for UnitaryProducts.Paper.eigen_interval
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:21:16.682163+00:00
-- url     : https://prove2.me/submissions/5a231446-7de1-458a-aef0-490155b89dff

module
public import Definitions.hex_4d.hex_03.Def_UnitaryProducts_Corrector_PeriodicFrameDecomposition
public import Definitions.hex_e0.hex_4f.Def_UnitaryProducts_Corrector_ScalarEntrySolutions
public import Definitions.hex_70.hex_0d.Def_UnitaryProducts_Spectral_GapDistance
public import Mathlib.NumberTheory.ZetaValues
public import Definitions.hex_df.hex_78.Def_UnitaryProducts_Corrector_PeriodicCharacterization

set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Dressed
noncomputable section
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
open UnitaryProducts UnitaryProducts.Paper
namespace UnitaryProducts.Paper
theorem _root_.solution {h : 𝕄} (hh : h.IsHermitian) {w : ℝ}
    (hw : ∀ p q, |hh.eigenvalues p - hh.eigenvalues q| ≤ w) :
    ∀ i, hh.eigenvalues i ∈ Icc (sInf (Set.range hh.eigenvalues))
      (sInf (Set.range hh.eigenvalues) + w) := by
  intro i
  obtain ⟨q, hq⟩ := (show (Set.range hh.eigenvalues).Nonempty from ⟨_, i, rfl⟩).csInf_mem
    (Set.finite_range hh.eigenvalues)
  have hlow := ciInf_le (Set.finite_range hh.eigenvalues).bddBelow i
  change sInf (Set.range hh.eigenvalues) ≤ hh.eigenvalues i at hlow
  have hupp := (abs_le.mp (hw i q)).2
  rw [hq] at hupp
  exact ⟨hlow, sub_le_iff_le_add.mp hupp |>.trans_eq (add_comm _ _)⟩
end UnitaryProducts.Paper
