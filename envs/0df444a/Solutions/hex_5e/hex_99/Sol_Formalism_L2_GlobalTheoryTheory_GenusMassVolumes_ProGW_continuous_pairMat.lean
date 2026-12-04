-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.ProGW.continuous_pairMat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:57:07.926918+00:00
-- url     : https://prove2.me/submissions/906cddd6-4b88-4bb4-a559-98d35b91d339

import Mathlib
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_39.hex_3d.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SplitUnitaryGroupIso
import Definitions.hex_ef.hex_96.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Transport
import Definitions.hex_10.hex_e4.Def_Formalism_LocalToGlobal_GroupLattices_TrivialTransfer_ProGTransfer
import Definitions.hex_64.hex_6c.Def_Formalism_LocalToGlobal_GroupLattices_TrivialTransfer_OneAddPowOfSq
import Definitions.hex_ec.hex_b4.Def_Formalism_LocalToGlobal_GroupLattices_TrivialTransfer_SmallOrderPrimeLogSumBound
import Definitions.hex_ea.hex_09.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_GramDetIsUnit
import Definitions.hex_15.hex_77.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_Statement
import Definitions.hex_03.hex_29.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_LevelsProGOfSplitAlgebra
import Theorems.hex_c7.hex_eb.Thm_Formalism_L2_G_Triv_SmallOrderPrimeLogSumBound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Topology Filter
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.ProGW
open Formalism.UG.P
open Formalism.UG.P
variable {R : Type} [CommRing R] {n : Type} [Fintype n] [DecidableEq n]
namespace Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.ProGW
theorem _root_.solution [TopologicalSpace R] {X : Type} [TopologicalSpace X] {A B : X → Matrix n n R}
    (hA : Continuous A) (hB : Continuous B) : Continuous fun x => pairMat (A x) (B x) := by
  unfold pairMat
  exact continuous_matrix fun i j => (hA.matrix_elem i j).prodMk (hB.matrix_elem i j)
end Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.ProGW
