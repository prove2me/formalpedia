-- Prove2me | solution 1 for UpperTheory.GalN.TempAt.part
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T12:37:44.386012+00:00
-- url     : https://prove2.me/submissions/f43f5bb5-1d5c-4449-950a-9d11bc73110f

import Definitions.hex_9d.hex_ae.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_AllCuspidalOpenBound
import Definitions.hex_24.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SegmentEigenvalueSumFormula
import Definitions.hex_54.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeightRegularOfExt
import Definitions.hex_86.hex_8b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_RankOneOfLong

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.GalN
open GlobalTheory
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Formalism.MainNotions.N Formalism.MainNotions.SumRepresentations Formalism.MainNotions.SumRepresentations.At
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} {N : NData R H what₂} {A : NAut N}
namespace UpperTheory.GalN
namespace TempAt
theorem _root_.solution {a : ℕ} {π : A.CG a} {w : PlE H} (h : TempAt N A π w) (hu : A.unr (A.locG π w)) :
    ∀ α ∈ A.frobEig (A.locG π w), OpenB (normV w) α ∧ (a = 1 → ‖α‖ = 1) :=
  fun α hα => ⟨h.2 hu α hα, fun e => (A.tempered_unr _ hu).1 (h.1 e) α hα⟩
end TempAt
end UpperTheory.GalN
