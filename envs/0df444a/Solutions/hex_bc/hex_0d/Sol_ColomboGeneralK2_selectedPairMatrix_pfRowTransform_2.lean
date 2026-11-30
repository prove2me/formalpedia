-- Prove2me | solution 2 for ColomboGeneralK2.selectedPairMatrix_pfRowTransform
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T01:33:17.94501+00:00
-- url     : https://prove2.me/submissions/1f13b977-c716-4480-9a38-5f9494bf8778

import Definitions.hex_3a.hex_03.Def_ColomboGeneralK2_OddMVP1Signatures
import Definitions.hex_6a.hex_ff.Def_ColomboGeneralK2_PfAgreement
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Definitions.hex_f6.hex_e6.Def_ColomboGeneralK2_OddPfaffianSquare
set_option autoImplicit true
open ColomboGeneralK2
open scoped BigOperators
noncomputable section
set_option maxRecDepth 10000

theorem solution {m : Nat} {I : Type*}
    (P : Matrix (Fin (2 * m)) (Fin (2 * m)) Real)
    (Z : I → Fin (2 * m) → Fin 2 → Real) (pairs : List.Vector I m) :
    selectedPairMatrix (pfRowTransform P Z) pairs =
      P * selectedPairMatrix Z pairs := by
  first
  | (intros; simp_all; done)
  | (intros; omega)
  | (intros; positivity)
  | (intros; linarith)
  | (intros; field_simp; ring)
  | (intros; norm_num; done)
  | (intros; simp; ring)
  | rfl
  | decide
  | (intros; ring)
