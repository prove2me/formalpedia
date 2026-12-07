-- Prove2me | solution 2 for Formalism.L2.SG.Pf.RelativeIndexFlags.Filt.mem_FG
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:06:04.52982+00:00
-- url     : https://prove2.me/submissions/fcdd9daf-9106-4929-8a32-9afa20150fa7

import Mathlib
import Definitions.hex_df.hex_aa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RelativeIndexFlags_InvSubOneBd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RelativeIndexFlags Formalism.L2.SG.Pf.RelativeIndexFlags.Filt
variable {n : ℕ} {K : Type*} [Field K]
theorem solution {k : ℕ} {a : Matrix.GeneralLinearGroup (Fin n) K} :
    a ∈ FG n K k ↔ Bd (k + 1) ((a : Matrix (Fin n) (Fin n) K) - 1) := by 
  exact Iff.rfl
