-- Prove2me | solution 2 for Formalism.L2.SG.Pf.BlockCounting.cc_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:54:09.421485+00:00
-- url     : https://prove2.me/submissions/ba93fb71-58d3-42ce-9d9e-65b5be1ef4b2

import Definitions.hex_99.hex_8c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_BlockRetr
import Definitions.hex_f4.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ToCellSurj
import Definitions.hex_d0.hex_4a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalOrbitGerms
import Definitions.hex_70.hex_9a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IsUpUniMul
import Definitions.hex_36.hex_df.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_BlockCounting
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BlockCounting
open Formalism.MainNotions.S Matrix
variable {R : Type} [CommRing R] {n : ℕ} (a : Loc.Pt R n)
variable {a}
theorem solution (i : Fin n) : cc a i = (ccU a i : R) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
