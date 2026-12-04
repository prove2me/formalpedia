-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.frames_of_classes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:59:36.714021+00:00
-- url     : https://prove2.me/submissions/45e38b13-5b88-41d9-8d24-20c137e4847a

import Definitions.hex_f0.hex_62.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PFrSep
import Definitions.hex_67.hex_cc.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PFrGen
import Definitions.hex_b2.hex_55.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTieAll
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_49.hex_7e.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PFrames
import Theorems.hex_bc.hex_4d.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_M_ne_zero
import Theorems.hex_d6.hex_64.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_framesP_of_gen
import Theorems.hex_54.hex_08.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_Fr_genMod
import Theorems.hex_45.hex_34.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_Fr_isLat_crd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.L2.GlobalTheoryTheory.Comp
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Fr
open Formalism.L2.Herm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution {D : D7} (X : FullTied D) (u : D.what₂.Word) : FramesP X u :=
  framesP_of_gen X u (genMod _ (M_ne_zero D u) _ (Fr.isLat_crd _ _ D.sp.X'.standardTuple_isLattice).1)
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
