-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.IAT.mem_Bw_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:39:51.046195+00:00
-- url     : https://prove2.me/submissions/e00288bc-3530-4ab2-a9bc-ddf7af12fd04

import Definitions.hex_b9.hex_b0.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegralityOfRationalityLocal
import Definitions.hex_de.hex_d2.Def_Formalism_LocalToGlobal_GroupLattices_Joint0
import Definitions.hex_f5.hex_f9.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_CharacterFiniteLevelZeroOfForms
import Definitions.hex_63.hex_12.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocInd
import Definitions.hex_21.hex_26.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiamondPreservesRationalFormZero
import Definitions.hex_03.hex_e2.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_CongruenceNoKernelOfHeckeRamified
import Definitions.hex_d1.hex_b0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_Development
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.IAT
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases NumberField Classical IsDedekindDomain
variable {D : D7} {u : D.what₂.Word}
namespace PI.UnitaryGroupMassFormula.IAT
theorem _root_.solution (T : Forms0 D u) {w : D.what₂.places.Pl} (hw : OverT D u w) (hs : (D.fm u).seenP w = true)
    (v : (D.mem u).A.vT) (x : Vl D u 0) : x ∈ (D.fm u).Bw 0 w v ↔ ValuesIntegralNeighbourBases T w v ((D.fm u).emb 0 x) :=
  T.bw0 w hw hs v x
end PI.UnitaryGroupMassFormula.IAT
