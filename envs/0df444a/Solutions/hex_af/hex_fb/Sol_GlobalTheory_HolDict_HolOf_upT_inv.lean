-- Prove2me | solution 1 for GlobalTheory.HolDict.HolOf.upT_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T07:13:08.227724+00:00
-- url     : https://prove2.me/submissions/0beb83c3-59ad-44e5-ad72-ea7767e521a3

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_6d.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusLawOfKilled
import Definitions.hex_f9.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothGramSchmidtIndefiniteHermitianFrames
import Definitions.hex_48.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NegativeFrameDomainProductOpenPreconnectedStable
import Definitions.hex_a4.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagOfUpTOfPreserves
import Definitions.hex_d3.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjInvol
import Definitions.hex_8a.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicTypeOfSmoothBorelKilled
import Theorems.hex_fc.hex_1b.Thm_GlobalTheory_HolDict_HolOf_upT_tri
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.HolDict GlobalTheory.HolDict.HolOf
open TorusLaw
variable {n : ℕ}
namespace GlobalTheory.HolDict.HolOf
theorem _root_.solution {b : Mt n} (hb : UpT b) : UpT b⁻¹ := by
  refine ⟨(isUnit_nonsing_inv_det _ hb.1.isUnit).ne_zero, fun _ _ h => ?_⟩
  letI := invertibleOfIsUnitDet b hb.1.isUnit
  exact blockTriangular_inv_of_blockTriangular (upT_tri hb) h
end GlobalTheory.HolDict.HolOf
