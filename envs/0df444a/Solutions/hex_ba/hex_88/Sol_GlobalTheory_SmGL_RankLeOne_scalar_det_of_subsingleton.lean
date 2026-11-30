-- Prove2me | solution 1 for GlobalTheory.SmGL.RankLeOne.scalar_det_of_subsingleton
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:24:46.477138+00:00
-- url     : https://prove2.me/submissions/07b12b53-f61e-4d11-ac4f-1d4ab0665383

import Mathlib
import Definitions.hex_e8.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InstAddCommGroupTwo
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapIntertwiningMapBijectiveOfIsSmooth
import Definitions.hex_c8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEquivDetCharacterOfIrreducibleRankLeOne
import Theorems.hex_1c.hex_80.Thm_PI_CharIdemW_scalar


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SmGL.Exponents ValuativeRel
open GlobalTheory GlobalTheory.SmGL GlobalTheory.SmGL.RankLeOne
namespace GlobalTheory.SmGL.RankLeOne
theorem _root_.solution {k : Type} [CommRing k] {c : Type} [Fintype c] [DecidableEq c] [Subsingleton c]
    (g : GL c k) : Matrix.GeneralLinearGroup.scalar c (Matrix.GeneralLinearGroup.det g) = g := by
  ext i j
  obtain rfl : i = j := Subsingleton.elim i j
  haveI : Unique c := uniqueOfSubsingleton i
  rw [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.diagonal_apply_eq,
    Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_unique, Subsingleton.elim default i]
end GlobalTheory.SmGL.RankLeOne
