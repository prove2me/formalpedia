-- Prove2me | solution 3 for Formalism.MainNotions.Inhab.dlogL_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:41:33.737084+00:00
-- url     : https://prove2.me/submissions/d6e0ea5e-3aa3-4d27-9939-7f614c2cb960

import Definitions.hex_1a.hex_c9.Def_Formalism_SharpRestriction_InertJacobiLevels_SizeDataAt
import Definitions.hex_64.hex_62.Def_Formalism_SharpRestriction_InertJacobiLevels_GenSplit
import Definitions.hex_49.hex_26.Def_Formalism_SharpRestriction_InertJacobiLevels_PrimeSupply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.TwoAdicCyclotomicDecomposition NumberField
theorem solution (D : D7) : dlogL D 1 = dlogQ D.host.d D.host.hyp.2.1 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold dlogL; try unfold dlogQ; try unfold D.host.d; first | rfl | simp_all | ring | omega | grind | aesop)
