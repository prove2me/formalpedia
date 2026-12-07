-- Prove2me | solution 2 for GlobalTheory.T.eisenstein_far_estimate
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:42:19.308499+00:00
-- url     : https://prove2.me/submissions/6907e661-1096-4ab3-86c7-672a93ae5d8c

import Mathlib
import Definitions.hex_c2.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinFarEstimate
import Definitions.hex_42.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_IwasawaUnipotent_IwaU
import Definitions.hex_ea.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinFarEstimateStatement
import Theorems.hex_31.hex_c5.Thm_GlobalTheory_CompanionTheory_FarSeries_eFar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.Rg.SwEis
set_option maxHeartbeats 1000000
theorem _root_.solution : EFar := by
  first
  | exact GlobalTheory.CompanionTheory.FarSeries.eFar
  | (intros; exact GlobalTheory.CompanionTheory.FarSeries.eFar)
  | (apply GlobalTheory.CompanionTheory.FarSeries.eFar <;> first | assumption | infer_instance)
