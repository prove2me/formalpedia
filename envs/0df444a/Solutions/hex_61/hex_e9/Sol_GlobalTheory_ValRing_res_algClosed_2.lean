-- Prove2me | solution 2 for GlobalTheory.ValRing.res_algClosed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T16:35:55.430889+00:00
-- url     : https://prove2.me/submissions/6a82199e-5f79-400c-bcfc-c76a8420f0af

import Mathlib
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_1b.hex_40.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsAlgClosedResidueField
import Definitions.hex_47.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ClosedBallValuationSubringToSubring
import Definitions.hex_d2.hex_71.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ValuationRingModel
import Theorems.hex_d7.hex_d2.Thm_GlobalTheory_AlgClosedResidueField_isAlgClosed_residueField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal GlobalTheory.StringRepresentationDecomposition
noncomputable section
open Matrix
open GlobalTheory GlobalTheory.ValRing
variable {K : Type} [Field K] (O : ValuationSubring K)
namespace GlobalTheory.ValRing
theorem _root_.solution [IsAlgClosed K] : IsAlgClosed (IsLocalRing.ResidueField O) := by
  exact _root_.GlobalTheory.AlgClosedResidueField.isAlgClosed_residueField O
end GlobalTheory.ValRing
