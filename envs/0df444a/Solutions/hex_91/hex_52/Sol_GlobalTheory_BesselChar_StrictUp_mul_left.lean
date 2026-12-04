-- Prove2me | solution 1 for GlobalTheory.BesselChar.StrictUp.mul_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T08:04:55.703488+00:00
-- url     : https://prove2.me/submissions/d13651dd-4122-40d4-92d8-e0b9ab02bfc9

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_36.hex_30.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_EmbRelExistsUnique
import Definitions.hex_c7.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BesselCharacterGenericCharacterLaws

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.BesselChar
variable {R : Type} [CommRing R] {n ρ : ℕ}
namespace GlobalTheory.BesselChar
namespace StrictUp
theorem _root_.solution {U T : Matrix (Fin ρ) (Fin ρ) R} (hU : U.BlockTriangular id) (hT : StrictUp T) :
    StrictUp (U * T) := by
  intro j i hij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rcases lt_or_ge k j with h | h
  · rw [hU (show id k < id j from h), zero_mul]
  · rw [hT k i (hij.trans h), mul_zero]
end StrictUp
end GlobalTheory.BesselChar
