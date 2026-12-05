-- Prove2me | solution 1 for GlobalTheory.UnitaryAvg.colSub_one
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:04:33.989285+00:00
-- url     : https://prove2.me/submissions/671d207e-c532-4838-ade2-ca641eb5c0cd

import Mathlib
import Definitions.hex_a7.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdMinorsMemInv
import Definitions.hex_67.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockSFockColumnSubstitutionUnitaryStatement
import Definitions.hex_c7.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryAverageKillsFockComplementRelInvariants

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Classical MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.UnitaryAvg
open MvPolynomial GlobalTheory.MinorFrame
open scoped Pointwise
variable {ι : Type} [Fintype ι]
theorem solution {d a : ℕ} (P : Pol ι d a) :
    colSub (fun _ : ι => (1 : Matrix (Fin a) (Fin a) ℂ)) P = P := by
  have h : (colSub (d := d) (fun _ : ι => (1 : Matrix (Fin a) (Fin a) ℂ))) = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext
    intro y
    simp [colSub, Matrix.one_apply]
  rw [h]; rfl
