-- Prove2me | solution 1 for GlobalTheory.CellDec.Unimod.fil_nsmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:02:08.819312+00:00
-- url     : https://prove2.me/submissions/1a96f236-054a-472f-a4df-5faebb3bd4c3

import Mathlib
import Definitions.hex_3d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicUnitriangularMulMemUnipotentTimesIntegral
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_9f.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HaarMeasureInverseInvariant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.UG GlobalTheory.CuspRep MeasureTheory
open scoped ENNReal NNReal
noncomputable section
open GlobalTheory GlobalTheory.CellDec GlobalTheory.CellDec.Unimod
variable {R : Type} [CommRing R] {n : ℕ}
namespace GlobalTheory.CellDec.Unimod
theorem _root_.solution {k : ℕ} {X : Matrix (Fin n) (Fin n) R} (hX : Fil k X) (m : ℕ) : Fil k (m • X) :=
  fun i j h => by rw [Matrix.smul_apply, hX i j h, smul_zero]
end GlobalTheory.CellDec.Unimod
