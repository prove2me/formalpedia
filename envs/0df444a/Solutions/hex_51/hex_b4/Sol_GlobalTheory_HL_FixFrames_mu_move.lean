-- Prove2me | solution 1 for GlobalTheory.HL.FixFrames.mu_move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T16:57:43.684732+00:00
-- url     : https://prove2.me/submissions/13e68cae-f301-4748-9858-8932cbc6b975

import Mathlib
import Definitions.hex_12.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FractionFieldToGenericStalkAlgebraMapEq
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHermND
import Definitions.hex_00.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ComplementReferenceCompactSubgroup
import Definitions.hex_bf.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormAdditiveCharacterTypePrimeEqOne
import Definitions.hex_f3.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianFramesStabilizerActsOnTerms
import Definitions.hex_e7.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermInvariantsIndependentOfWitnessesStatement
import Definitions.hex_dd.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianFramesStabilizerActsOnTermsStatement
import Definitions.hex_e0.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CommonStabilizerStabilizersCommensurableVolumeStatement
import Definitions.hex_5b.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianDoubleCosetTermBasicFactsStatement
import Definitions.hex_13.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFrameUnipotentExchangingDualIsotropicStatement
import Definitions.hex_bf.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianFramesComplementUnitaryNormalisesStabil
import Theorems.hex_a9.hex_25.Thm_GlobalTheory_HL_FixFrames_fix
import Theorems.hex_7f.hex_25.Thm_GlobalTheory_HL_FixFrames_f_mem
import Theorems.hex_f4.hex_d3.Thm_P2M_GlobalTheory_HL_FixFrames_f__mem_c4d0478f0216
import Theorems.hex_87.hex_7e.Thm_GlobalTheory_HL_FixFrames_conj_stab
import Theorems.hex_95.hex_4f.Thm_GlobalTheory_HL_FixFrames_conj_St
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4e.hex_4f.Thm_GlobalTheory_FrameAct_smul_span
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S.Loc GlobalTheory.HL
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.HL GlobalTheory.HL.FixFrames
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E]
variable {L : LocE F E} {r k : ℕ} (S : Frames L r k)
namespace GlobalTheory.HL.FixFrames
theorem _root_.solution {h : S.GLV} (hh : h ∈ S.H0) (Λ : Submodule L.O S.V) : S.mu (h • Λ) = S.mu Λ := by
  have hfixf : ∀ a, h (S.f a) = S.f a := fun a => fix S hh (f_mem S a)
  have hfixf' : ∀ a, h (S.f' a) = S.f' a := fun a => fix S hh (f'_mem S a)
  have sf : h • Submodule.span L.O (Set.range S.f) = Submodule.span L.O (Set.range S.f) := by
    rw [GlobalTheory.FrameAct.smul_span, ← Set.range_comp]
    congr 2
    funext a
    exact hfixf a
  have sf' : h • Submodule.span L.O (Set.range S.f') = Submodule.span L.O (Set.range S.f') := by
    rw [GlobalTheory.FrameAct.smul_span, ← Set.range_comp]
    congr 2
    funext a
    exact hfixf' a
  have e1 : (S.St ⊓ MulAction.stabilizer S.GLV Λ).map (MulAut.conj h).toMonoidHom =
      S.St ⊓ MulAction.stabilizer S.GLV (h • Λ) := by
    ext x
    rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply, Subgroup.mem_inf, Subgroup.mem_inf, conj_St S hh,
      conj_stab]
  have e0 : S.K0.map (MulAut.conj h).toMonoidHom = S.K0 := by
    ext x
    unfold Frames.K0
    rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply]
    simp only [Subgroup.mem_inf, conj_St S hh, conj_stab, sf, sf']
  have inj : Function.Injective (MulAut.conj h).toMonoidHom := (MulAut.conj h).injective
  unfold Frames.mu invVol
  rw [← e1, ← e0, Subgroup.relIndex_map_map_of_injective _ _ inj,
    Subgroup.relIndex_map_map_of_injective _ _ inj, e0]
end GlobalTheory.HL.FixFrames
