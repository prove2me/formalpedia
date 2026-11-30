-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.residue_bound_of_admitted
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:32:56.093471+00:00
-- url     : https://prove2.me/submissions/dd53edf3-c6d7-4956-968b-096222c9f7ba

import Definitions.hex_c0.hex_f4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnTwoPowMul
import Definitions.hex_ff.hex_dc.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_DedekindResidueLeOfAdmitted
import Definitions.hex_f3.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CNDAll
import Definitions.hex_e3.hex_42.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_NearCountOfLayers
import Definitions.hex_b1.hex_f5.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_TheoremCountStatementOfGeometry
import Theorems.hex_9c.hex_90.Thm_Formalism_MainNotions_LeviCoordinates_dedekind_residue_le_of_admitted
import Theorems.hex_8f.hex_59.Thm_Formalism_MainNotions_LeviCoordinates_qt_finrank
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution (D : Formalism.BasicNotions.D7) (Cres : ℝ) (h : adm7 D Cres) (X : CData) : cn_ResBound X Cres := by
  have h1 := dedekind_residue_le_of_admitted D Cres h X.I.E X.I.cm.cmUnram
  have h2 := qt_finrank X.I.E X.I.cm.cmUnram
  have h3 : Module.finrank ℚ X.I.F * Module.finrank X.I.F X.I.E = Module.finrank ℚ X.I.E :=
    Module.finrank_mul_finrank ℚ X.I.F X.I.E
  rw [X.I.cm.deg2] at h3
  have h4 : Formalism.HermitianLatticesTheory.fDeg X.I.E = X.I.f := by
    unfold AutInst.f
    omega
  rw [h4] at h1
  exact h1
end Formalism.MainNotions.LeviCoordinates
