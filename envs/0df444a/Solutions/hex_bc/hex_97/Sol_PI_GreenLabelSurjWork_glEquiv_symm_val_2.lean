-- Prove2me | solution 2 for PI.GreenLabelSurjWork.glEquiv_symm_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:51:12.35984+00:00
-- url     : https://prove2.me/submissions/839032dc-3ddb-4762-849b-9fa288cf2b37

import Mathlib
import Definitions.hex_40.hex_69.Def_Formalism_PadicSubsetSums_CentralIdempotents_IsConstituent
import Definitions.hex_8c.hex_ef.Def_Formalism_PadicSubsetSums_CentralIdempotents_GaloisConjCentralIdempotent
import Definitions.hex_7f.hex_34.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GreenLabelSurjective_Transp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial CategoryTheory Formalism.IrreducibleCountingLemmas.TYPES
open PI PI.GreenLabelSurjWork
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
theorem solution (e : ι ≃ κ) (g : GL κ K) :
    (((glEquiv K e).symm g : GL ι K) : Matrix ι ι K) = Matrix.reindex e.symm e.symm (g : Matrix κ κ K) := by 
  rfl
