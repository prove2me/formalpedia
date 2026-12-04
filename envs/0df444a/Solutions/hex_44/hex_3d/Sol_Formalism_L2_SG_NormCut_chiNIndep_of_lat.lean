-- Prove2me | solution 1 for Formalism.L2.SG.NormCut.chiNIndep_of_lat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:43:13.172143+00:00
-- url     : https://prove2.me/submissions/7a896bc7-747a-4636-b23b-324ad668bdbe

import Mathlib
import Definitions.hex_ff.hex_d7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermOpStmt
import Definitions.hex_d6.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ChiNCut
import Theorems.hex_99.hex_67.Thm_Formalism_L2_SG_NormCut_chiNIndep_of
import Theorems.hex_0e.hex_64.Thm_Formalism_L2_SG_NormCut_column_fixed_holds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Matrix Formalism.L2.SG.TermOp Formalism.L2.SG.HidaSetting
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NormCut
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D} {u u' : D.what₂.Word}
  {F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)} {F0' : FlagG (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)}
  {what₂ rows' : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
namespace Formalism.L2.SG.NormCut
theorem _root_.solution (cs : ColSys X u what₂) (cs' : ColSys X u' rows') (hB : ChiNBi X) (hL : ColLatK cs)
    (hL' : ColLatK cs') : ChiNIndep F0 F0' cs cs' :=
  chiNIndep_of cs cs' hB hL hL' (column_fixed_holds X u) (column_fixed_holds X u')
end Formalism.L2.SG.NormCut
