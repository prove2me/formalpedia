-- Prove2me | solution 1 for GroundTheory.Global.omegaAt_eq_homConst_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:52:28.156982+00:00
-- url     : https://prove2.me/submissions/71f5fbb6-bd41-4b8f-98bd-0c4ac2fd5889

import Mathlib
import Definitions.hex_dd.hex_80.Def_GroundTheory_GlobalFields_ComplexMultiplication_Differential
import Definitions.hex_10.hex_83.Def_GroundTheory_GlobalFields_ComplexMultiplication_DifferentialSeparable
import Definitions.hex_5a.hex_17.Def_GroundTheory_GlobalFields_ComplexMultiplication_DifferentialConstant
import Theorems.hex_aa.hex_04.Thm_GroundTheory_Global_algebraMap_homConst
import Theorems.hex_05.hex_57.Thm_GroundTheory_Global_homCoeff_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open Polynomial KaehlerDifferential GroundTheory.Arith.Abelian IntermediateField
open WeierstrassCurve.Affine (Point equation_iff)
universe u
variable {F : Type u} [Field F]
variable [IsAlgClosed F] [DecidableEq F] {E E' : WeierstrassCurve F} [E.IsElliptic] [E'.IsElliptic]
namespace GroundTheory.Global
theorem _root_.solution (Q : isogHom E E') :
    omegaAt E' Q.1 = homConst E E' Q • invariantDifferential E := by
  rw [← homCoeff_smul, ← algebraMap_homConst, algebraMap_smul]
end GroundTheory.Global
