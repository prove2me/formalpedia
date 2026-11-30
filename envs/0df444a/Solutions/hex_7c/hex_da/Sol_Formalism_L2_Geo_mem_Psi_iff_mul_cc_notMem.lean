-- Prove2me | solution 1 for Formalism.L2.Geo.mem_Psi_iff_mul_cc_notMem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T03:33:16.716188+00:00
-- url     : https://prove2.me/submissions/d5573b13-dcaa-4227-a4ba-24494018ec9d

import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Theorems.hex_39.hex_42.Thm_Formalism_FrobeniusOrbits_mem_Psi_iff
import Theorems.hex_c0.hex_ae.Thm_Formalism_HC_Frame_mem_Psi_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.FrobeniusOrbits
open Formalism Formalism.L2 Formalism.L2.Geo
namespace Formalism.L2.Geo
theorem _root_.solution {φ : Formalism.HC.Frame} (g : φ.GG) :
    g ∈ φ.Psi ↔ g * φ.cc ∉ φ.Psi := by
  rw [Formalism.HC.Frame.mem_Psi_iff, Formalism.HC.Frame.mem_Psi_iff]
  show g.1.2 = 1 ↔ ¬ g.1.2 * (-1) = 1
  rcases Int.units_eq_one_or g.1.2 with h | h <;> rw [h] <;> decide
end Formalism.L2.Geo
