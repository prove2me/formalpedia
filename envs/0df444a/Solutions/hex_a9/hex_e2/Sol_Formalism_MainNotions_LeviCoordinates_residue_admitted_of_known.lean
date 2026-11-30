-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.residue_admitted_of_known
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:31:32.225046+00:00
-- url     : https://prove2.me/submissions/770a8ee9-0ab5-4ba6-ae57-ac4d46657a95

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_42.hex_aa.Def_Formalism_FlagUnipotentLattices_HalfDifferenceL1Bound
import Definitions.hex_c3.hex_cd.Def_Formalism_FlagUnipotentLattices_CoveringRadius2
import Definitions.hex_ff.hex_dc.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_DedekindResidueLeOfAdmitted
import Theorems.hex_8f.hex_59.Thm_Formalism_MainNotions_LeviCoordinates_qt_finrank
import Theorems.hex_6a.hex_f6.Thm_Formalism_MainNotions_LeviCoordinates_qt_bound_eq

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
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution (hQ : Formalism.HermitianLatticeCounting.S7.DedekindZetaResidueBound) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ D : Formalism.BasicNotions.D7, adm7 D C := by
  obtain ⟨C, hC, h⟩ := hQ
  refine ⟨C, hC, fun D E _ _ _ hE => ⟨dedekindZeta_residue E, tendsto_sub_one_mul_dedekindZeta_nhdsGT E, ?_⟩⟩
  rw [abs_of_pos (dedekindZeta_residue_pos E), ← qt_bound_eq E hE C]
  refine h E ?_
  rw [qt_finrank E hE]
  have : 0 < Formalism.HermitianLatticesTheory.fDeg E := Fintype.card_pos
  omega
end Formalism.MainNotions.LeviCoordinates
