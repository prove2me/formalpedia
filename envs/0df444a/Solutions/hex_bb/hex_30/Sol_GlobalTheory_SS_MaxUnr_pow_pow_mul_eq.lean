-- Prove2me | solution 1 for GlobalTheory.SS.MaxUnr.pow_pow_mul_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T11:15:27.587313+00:00
-- url     : https://prove2.me/submissions/d42d9459-65fe-4a7a-9ec6-78ab2cff842a

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_26.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PlOrdSomeOfAssociated
import Definitions.hex_44.hex_76.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_SemistableFin
import Definitions.hex_6b.hex_39.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFiniteEtaleLocalSurjectiveOfIsSeparable
import Definitions.hex_e8.hex_08.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteAlgebrasOverHenselianAndComplete
import Definitions.hex_0f.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_CompositumFiniteNormalIsPGroup
import Definitions.hex_20.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_KummerTwistRelationAndFixedField
import Definitions.hex_67.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsArithFrobeniusAbsGalois
import Definitions.hex_9e.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GaloisOfPrimePowerDegree
import Definitions.hex_5e.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsMaxUnramifiedFrobeniusTame

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.SS GlobalTheory.SS.MaxUnr
open IsLocalRing Polynomial
namespace GlobalTheory.SS.MaxUnr
theorem _root_.solution {M : Type*} [Monoid M] {q f : ℕ} {x : M} (h : x ^ q ^ f = x) (g : ℕ) :
    x ^ q ^ (f * g) = x := by
  induction g with
  | zero => simp
  | succ g ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, h]
end GlobalTheory.SS.MaxUnr
