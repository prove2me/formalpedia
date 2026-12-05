-- Prove2me | solution 1 for GlobalTheory.SphTheta.IntTranslate.exists_min_of_preorder
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:50:20.109127+00:00
-- url     : https://prove2.me/submissions/44b98982-8824-4cbd-9daf-2d70e93d825d

import Mathlib
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPairingSingleNe
import Definitions.hex_29.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSymmetricElementaryDivisorsUnitary
import Definitions.hex_f2.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SumDiagOrderEqOfIntegralTranslateIndicatorRelati
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.UG GlobalTheory.Hk3 GlobalTheory.FinWeil GlobalTheory.SphTheta ValuativeRel Classical
open GlobalTheory.LFun (HasSatU IsSatVecU heckeVec)
open GlobalTheory.LGrp (bcParam extProd)
open GlobalTheory.WeilM (UG IsQuad Darboux symp sbClass SB IsWeilB IsWeilPair TestClass schr dbl diagCols)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalThetaInertPlace (str chi IsUnramAdd)
open scoped TensorProduct
open GlobalTheory GlobalTheory.SphTheta GlobalTheory.SphTheta.IntTranslate
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {m : ℕ}
theorem solution {κ : Type} (R : κ → κ → Prop) (hR : ∀ x, R x x)
    (ht : ∀ x y z, R x y → R y z → R x z) :
    ∀ s : Finset κ, s.Nonempty → ∃ k ∈ s, ∀ l ∈ s, R l k → R k l := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro h
    simp at h
  | @insert a s ha ih =>
    intro _
    rcases s.eq_empty_or_nonempty with hs | hs
    · subst hs
      refine ⟨a, by simp, fun l hl _ => ?_⟩
      simp at hl
      subst hl
      exact hR _
    · obtain ⟨k, hk, hmin⟩ := ih hs
      by_cases hak : R a k ∧ ¬ R k a
      · refine ⟨a, Finset.mem_insert_self a s, fun l hl hla => ?_⟩
        rw [Finset.mem_insert] at hl
        rcases hl with rfl | hl
        · exact hR _
        · exact ht _ _ _ hak.1 (hmin l hl (ht _ _ _ hla hak.1))
      · refine ⟨k, Finset.mem_insert_of_mem hk, fun l hl hlk => ?_⟩
        rw [Finset.mem_insert] at hl
        rcases hl with rfl | hl
        · by_contra hc
          exact hak ⟨hlk, hc⟩
        · exact hmin l hl hlk
