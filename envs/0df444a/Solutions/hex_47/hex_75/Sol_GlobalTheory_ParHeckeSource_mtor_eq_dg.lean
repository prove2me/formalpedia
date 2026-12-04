-- Prove2me | solution 1 for GlobalTheory.ParHeckeSource.mtor_eq_dg
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T14:08:18.725524+00:00
-- url     : https://prove2.me/submissions/b16ec98e-5841-46b8-8b1a-136e56826d96

import Mathlib
import Definitions.hex_90.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCoType
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_f1.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricDatumEigenvectorTwoBlockParahoric
import Definitions.hex_c5.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LowerDiagonalBlockAsGLMemIntegralGeneralLinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound GlobalTheory.ParHecke
noncomputable section
open GlobalTheory GlobalTheory.ParHeckeSource
variable {k : Type} [Field k] [ValuativeRel k]
variable [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {A D : Type} [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]
theorem solution (ϖ : kˣ) (e : D → ℤ) : mtor (A := A) ϖ e = dg A (torusElt k D ϖ e) := by
  have hD : ∀ {n : Type} [Fintype n] [DecidableEq n] (t : n → kˣ) (i j : n),
      ((diagT k n t : GL n k) : Matrix n n k) i j = if i = j then (t i : k) else 0 := by
    intro n _ _ t i j
    simp only [diagT, leviEmb, leviTorus, MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.coe_mk, Equiv.coe_fn_mk, MonoidHom.coe_toHomUnits, MonoidHom.coe_mk, OneHom.coe_mk,
      Matrix.reindex_apply, Matrix.submatrix_apply]
    simp only [Matrix.blockDiagonal'_apply]
    by_cases h : i = j
    · subst h; simp [points, Matrix.GeneralLinearGroup.scalar]
    · have : ((points n).symm i).1 ≠ ((points n).symm j).1 := by simpa [points] using h
      simp [this, h]
  ext i j
  show ((torusElt k (A ⊕ D) ϖ (Sum.elim 0 e) : GL (A ⊕ D) k) : Matrix (A ⊕ D) (A ⊕ D) k) i j =
    (Matrix.fromBlocks 1 0 0 ((torusElt k D ϖ e : GL D k) : Matrix D D k)) i j
  simp only [torusElt]
  rcases i with i | i <;> rcases j with j | j <;>
    simp [hD, Matrix.fromBlocks, Matrix.one_apply]
