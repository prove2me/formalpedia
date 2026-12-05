-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.packet_family
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:49:48.410602+00:00
-- url     : https://prove2.me/submissions/e0be6458-25db-4d5d-96e4-7b67addbbd96

import Definitions.hex_f4.hex_cb.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PacketOfFrameDegree
import Definitions.hex_27.hex_e9.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PTenFrames
import Definitions.hex_92.hex_93.Def_Formalism_LocalToGlobal_Columns_BrpStarLatLattice
import Definitions.hex_db.hex_c0.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_ClassMapArchimedean
import Theorems.hex_1f.hex_1c.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_packet_of_third_proposition
import Theorems.hex_07.hex_20.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_third_link_family
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain MvPolynomial
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.HN Formalism.MainNotions.flipTwoThree Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.L2.Col Formalism.BasicNotions.SkeletonIndexLemmas
open Formalism.LFunctionChainParameters.slopeLatticeData (FinPl)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {u : D.what₂.Word} (CV : ColVal D u)
theorem solution : KudlaFamilyOfMinkowskiTransference := by
  exact packet_of_third_proposition third_link_family
