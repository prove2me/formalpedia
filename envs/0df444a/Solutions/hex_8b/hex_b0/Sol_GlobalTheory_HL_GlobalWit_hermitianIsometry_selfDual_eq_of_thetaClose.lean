-- Prove2me | solution 1 for GlobalTheory.HL.GlobalWit.hermitianIsometry_selfDual_eq_of_thetaClose
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T15:37:23.124612+00:00
-- url     : https://prove2.me/submissions/15c6059b-7d0e-40fe-96e8-c70a3cd9e71b

import Mathlib
import Definitions.hex_12.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FractionFieldToGenericStalkAlgebraMapEq
import Definitions.hex_6e.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PsiEDef
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHermND
import Definitions.hex_00.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ComplementReferenceCompactSubgroup
import Definitions.hex_e7.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GFrames
import Definitions.hex_8f.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemPerpSpan
import Definitions.hex_40.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianDoubleCosetTermBasicFacts
import Definitions.hex_9c.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermInvariantsIndependentOfWitnesses
import Definitions.hex_54.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalExtend
import Definitions.hex_1a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NumberFieldLatticeDeterminedByLocalLatticesStatement
import Definitions.hex_13.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StrongApproximationUnipotentStatement
import Definitions.hex_32.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoordinateLatticeUniqueTermAlmostAllPlacesStatement
import Definitions.hex_2f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlobalHermitianFramesRationalWitnessesPhase
import Theorems.hex_ba.hex_eb.Thm_GlobalTheory_HL_GlobalWit_inTh_mem
import Theorems.hex_1c.hex_12.Thm_GlobalTheory_HL_GlobalWit_symm_mem_of_maps
import Theorems.hex_61.hex_c0.Thm_GlobalTheory_HL_ComplAct_mem_smul
import Theorems.hex_83.hex_e8.Thm_GlobalTheory_HL_TermBasic_mem_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open ValuativeRel Formalism.MainNotions.S.Loc GlobalTheory.HL NumberField IsDedekindDomain
open scoped Pointwise ENNReal Classical
namespace GlobalTheory.HL.GlobalWit
section Local
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] {L : LocE F E} {r k : ℕ}
private lemma hf_apply_apply_of_mem_isomG (S : Frames L r k) {u : S.GLV} (hu : u ∈ isomG L S.Hm) (x y : S.V) :
    hf L S.Hm (u x) (u y) = hf L S.Hm x y := hu x y
private lemma mem_isomG_of_hf_apply_apply (S : Frames L r k) {u : S.GLV}
    (hu : ∀ x y, hf L S.Hm (u x) (u y) = hf L S.Hm x y) : u ∈ isomG L S.Hm := hu
variable [IsNonarchimedeanLocalField F] [CharZero F]
end Local
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {sig : E →ₐ[F] E}
end GlobalTheory.HL.GlobalWit
end
end

set_option autoImplicit false
noncomputable section
open ValuativeRel Formalism.MainNotions.S.Loc GlobalTheory.HL NumberField IsDedekindDomain
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.HL GlobalTheory.HL.GlobalWit
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] {L : LocE F E} {r k : ℕ}
namespace GlobalTheory.HL.GlobalWit
theorem _root_.solution (S : Frames L r k) {Λ I : Submodule L.O S.V} (hsd : IsSD L S.Hm Λ) {m w : S.GLV}
    (hm : m ∈ isomG L S.Hm) (hw : w ∈ isomG L S.Hm) (hI : Λ = m • I)
    (h1 : ∀ x ∈ Λ, S.InTh Λ (m (w.symm x) - x)) :
    Λ = w • I ∧ ∀ x ∈ I, S.InTh Λ (m x - w x) := by
  have hu : (w.symm.trans m) ∈ isomG L S.Hm := mem_isomG_of_hf_apply_apply S fun x y => by
    have h2 := hf_apply_apply_of_mem_isomG S hw (w.symm x) (w.symm y)
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at h2
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, hf_apply_apply_of_mem_isomG S hm, h2]
  have hmaps : ∀ x ∈ Λ, (w.symm.trans m) x ∈ Λ := fun x hx => by
    have e : (w.symm.trans m) x = (m (w.symm x) - x) + x := by
      rw [LinearEquiv.trans_apply, sub_add_cancel]
    rw [e]
    exact Λ.add_mem (inTh_mem S (h1 x hx)) hx
  have hback := symm_mem_of_maps S hsd _ hu hmaps
  have hA : Λ = w • I := by
    ext x
    rw [GlobalTheory.HL.TermBasic.mem_smul S w I x]
    constructor
    · intro hx
      have hux := hmaps x hx
      rw [hI, GlobalTheory.HL.TermBasic.mem_smul S m I] at hux
      obtain ⟨z, hz, hzx⟩ := hux
      rw [LinearEquiv.trans_apply] at hzx
      refine ⟨w.symm x, ?_, w.apply_symm_apply x⟩
      rwa [← m.injective hzx]
    · rintro ⟨z, hz, rfl⟩
      have hmz : m z ∈ Λ := by
        rw [hI, GlobalTheory.HL.TermBasic.mem_smul S m I]
        exact ⟨z, hz, rfl⟩
      have h3 := hback (m z) hmz
      rwa [LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm, LinearEquiv.symm_apply_apply] at h3
  refine ⟨hA, fun x hx => ?_⟩
  have hwx : w x ∈ Λ := by
    rw [hA, GlobalTheory.HL.TermBasic.mem_smul S w I]
    exact ⟨x, hx, rfl⟩
  have h4 := h1 (w x) hwx
  rwa [LinearEquiv.symm_apply_apply] at h4
end GlobalTheory.HL.GlobalWit
