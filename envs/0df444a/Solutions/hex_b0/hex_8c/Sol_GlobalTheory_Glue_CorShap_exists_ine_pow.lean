-- Prove2me | solution 1 for GlobalTheory.Glue.CorShap.exists_ine_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:38:29.578188+00:00
-- url     : https://prove2.me/submissions/9b2a7958-32b9-4fc2-88ec-9511a4ef5186

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_c8.hex_23.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsOfEmbedding
import Definitions.hex_56.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexStabilizer
import Definitions.hex_8e.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueNormalizedCyclotomicTrace
import Definitions.hex_24.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SubOneMulSumEq
import Definitions.hex_d8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowPrimeStep
import Definitions.hex_64.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CorestrictionCyclotomicShapiroNormalisedTrace
import Theorems.hex_d5.hex_38.Thm_GlobalTheory_Glue_IsNTr_isPrimitiveRoot_zt
import Theorems.hex_92.hex_70.Thm_GlobalTheory_InertiaPowers_cycMod_Ine_surjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
open GlobalTheory GlobalTheory.Glue GlobalTheory.Glue.CorShap
open ReciprocityTheory.Gal Pointwise
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω]
namespace GlobalTheory.Glue.CorShap
theorem _root_.solution [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (p : ℕ) [Fact p.Prime] (A : ValuationSubring Ω)
    (hp : ((p : ℕ) : Ω) ∈ A.nonunits) (L : ℕ) (u : (ZMod (p ^ L))ˣ) :
    ∃ s ∈ Ine (F := ℚ) A, s (zt ε p L) = zt ε p L ^ (u : ZMod (p ^ L)).val := by
  obtain ⟨⟨s, hs⟩, h⟩ := GlobalTheory.InertiaPowers.cycMod_Ine_surjective p Ω A (A.mem_nonunits_iff.1 hp) L u
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed ℚ
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap ℚ Ω).injective
  have : NeZero ((p : ℕ) : Ω) := ⟨Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero⟩
  refine ⟨s, hs, ?_⟩
  rw [← h]
  exact cyclotomicCharacter.spec (L := Ω) p (MulSemiringAction.toRingAut (Formalism.ConjugateSelfDual.G ℚ Ω) Ω s) _
    (IsNTr.isPrimitiveRoot_zt ε p L).pow_eq_one
end GlobalTheory.Glue.CorShap
