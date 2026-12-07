-- Prove2me | solution 2 for UpperTheory.V.Ws.sp_adj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:04:08.461361+00:00
-- url     : https://prove2.me/submissions/bc308ff0-1f44-462d-a812-29d8745e3dde

import Definitions.hex_6b.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_NearSplit
import Definitions.hex_70.hex_64.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_SgnMulSelf
import Definitions.hex_f8.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_LMemMax
import Definitions.hex_b6.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_FlagsAndDiagonals_WMConjDiagonal
import Theorems.hex_66.hex_e1.Thm_UpperTheory_V_Ws_adj_adj
import Theorems.hex_29.hex_3c.Thm_GlobalTheory_AutFunCompare_adj_adj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws
open UpperTheory UpperTheory.V UpperTheory.V.Ws
variable {R R' : Type} [CommRing R] [CommRing R']
namespace UpperTheory.V.Ws
theorem _root_.solution {g : M4 R} (h : IsGSp 1 g) : IsGSp 1 (adj g) := by
  rw [IsGSp, adj_adj, sp_mul_adj h, one_smul]
end UpperTheory.V.Ws
