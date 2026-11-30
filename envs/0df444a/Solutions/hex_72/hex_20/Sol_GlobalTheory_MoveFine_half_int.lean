-- Prove2me | solution 1 for GlobalTheory.MoveFine.half_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-25T08:13:33.217001+00:00
-- url     : https://prove2.me/submissions/5692dbeb-06ab-4360-ae13-b5636790caf8

import Mathlib
import Definitions.hex_12.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FractionFieldToGenericStalkAlgebraMapEq
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHermND
import Definitions.hex_00.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ComplementReferenceCompactSubgroup
import Definitions.hex_c5.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_Cint
import Definitions.hex_cf.hex_db.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NoLeak
import Definitions.hex_bb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsPrincipalIdealRingOfHenselian
import Definitions.hex_d1.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BasisOfIsCompl
import Definitions.hex_5b.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianDoubleCosetTermBasicFactsStatement
import Definitions.hex_14.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermExponentsNonnegAndDefectGroupBoundStatement
import Definitions.hex_40.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EichlerLatticeLocallyConstantDataStatement
import Definitions.hex_50.hex_37.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFineSubgroupMovesAtLattice
import Theorems.hex_32.hex_5f.Thm_GlobalTheory_MoveFine_algO
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S.Loc GlobalTheory.HL GlobalTheory.IdxInt MeasureTheory
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.MoveFine
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E]
variable {L : LocE F E} {r k : ℕ} (S : Frames L r k)
variable [IsNonarchimedeanLocalField F] [CharZero F]
namespace GlobalTheory.MoveFine
theorem _root_.solution : ∃ v : ℕ, algebraMap F E S.ϖ ^ v * algebraMap F E 2⁻¹ ∈ L.O := by
  have h2 : (2 : 𝒪[F]) ≠ 0 := by
    intro h
    have := congrArg (fun c : 𝒪[F] => (c : F)) h
    push_cast at this
    exact two_ne_zero this
  obtain ⟨v, u, e⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible h2 S.ϖ_irr
  refine ⟨v, ?_⟩
  have h3 : (S.ϖ : F) ^ v * 2⁻¹ = ((u⁻¹ : (𝒪[F])ˣ) : 𝒪[F]) := by
    have h4 : (u⁻¹ : (𝒪[F])ˣ) * (2 : 𝒪[F]) = S.ϖ ^ v := by rw [e]; simp
    have := congrArg (fun c : 𝒪[F] => (c : F)) h4
    push_cast at this
    rw [← this]
    exact mul_inv_cancel_right₀ two_ne_zero _
  rw [← map_pow, ← map_mul, h3]
  exact algO S _
end GlobalTheory.MoveFine
