-- Prove2me | solution 1 for GlobalTheory.St.G.SecondFactor.reversed_relation_mod
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:11:00.685238+00:00
-- url     : https://prove2.me/submissions/a4fc2673-7b2f-401b-aa62-123b7f72acbb

import Mathlib
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_a0.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SplitPlaceLatticeComponents
import Definitions.hex_4b.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralExtensionFiniteAdelesBasicProperties
import Definitions.hex_9e.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FirstComponentsBasisLocalLatticeSplitStatement
import Definitions.hex_6a.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLocalLevelUnitriangularIffStatement
import Definitions.hex_27.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InvUpperUnitriangularSuperdiagNegStatement
import Definitions.hex_68.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalFrameSecondFactorReversedDualBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
open GlobalTheory GlobalTheory.St GlobalTheory.St.G
open GlobalTheory.St.G.SecondFactor
theorem solution : ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (n g : ℕ) (A M R : Matrix (Fin n) (Fin n) (v.adicCompletion F)), (∀ a b, A a b ∈ v.adicCompletionIntegers F) → (∀ a b, M a b ∈ v.adicCompletionIntegers F) → Aᵀ * R * M = R → (∀ i j, ∃ s ∈ v.adicCompletionIntegers F, R i j - (if i = Fin.rev j then 1 else 0) = (g : v.adicCompletion F) * s) → IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) = Ideal.span {((g : ℕ) : v.adicCompletionIntegers F)} → ∀ x y : Fin n, ∑ l : Fin n, redM F v A (Fin.rev l) x * redM F v M l y = if x = Fin.rev y then 1 else 0 := by
  intro F _ _ v n g A M R hA hM hrel hRent hg x y
  choose s hs hs2 using hRent
  let φ : v.adicCompletionIntegers F →+* v.adicCompletion F := algebraMap _ _
  let ρ : v.adicCompletionIntegers F →+* kv F v := IsLocalRing.residue _
  let Ao : Fin n → Fin n → v.adicCompletionIntegers F := fun a c => ⟨A a c, hA a c⟩
  let Mo : Fin n → Fin n → v.adicCompletionIntegers F := fun a c => ⟨M a c, hM a c⟩
  let So : Fin n → Fin n → v.adicCompletionIntegers F := fun a c => ⟨s a c, hs a c⟩
  let Ro : Fin n → Fin n → v.adicCompletionIntegers F := fun i j => (if i = Fin.rev j then 1 else 0) + (g : v.adicCompletionIntegers F) * So i j
  have hφA : ∀ a c, φ (Ao a c) = A a c := fun _ _ => rfl
  have hφM : ∀ a c, φ (Mo a c) = M a c := fun _ _ => rfl
  have hφS : ∀ a c, φ (So a c) = s a c := fun _ _ => rfl
  have hφR : ∀ i j, φ (Ro i j) = R i j := by
    intro i j
    have := hs2 i j
    have e : R i j = (if i = Fin.rev j then 1 else 0) + (g : v.adicCompletion F) * s i j := by
      rw [← this]; ring
    rw [e]
    simp only [Ro, map_add, map_mul, map_natCast, hφS]
    congr 1
    split_ifs <;> simp
  have hinj : Function.Injective φ := Subtype.val_injective
  have hE : ∑ l, (∑ p, Ao p x * Ro p l) * Mo l y = Ro x y := by
    apply hinj
    have := congrFun (congrFun hrel x) y
    simp only [Matrix.mul_apply, Matrix.transpose_apply] at this
    simp only [map_sum, map_mul, hφA, hφM, hφR]
    exact this
  have hg0 : ρ (g : v.adicCompletionIntegers F) = 0 := by
    refine (IsLocalRing.residue_eq_zero_iff _).2 ?_
    rw [hg]
    exact Ideal.mem_span_singleton_self _
  have hρR : ∀ i j, ρ (Ro i j) = if i = Fin.rev j then 1 else 0 := by
    intro i j
    simp only [Ro, map_add, map_mul, hg0, zero_mul, add_zero]
    split_ifs <;> simp
  have hρA : ∀ a c, ρ (Ao a c) = redM F v A a c := fun a c => (show redM F v A a c = ρ (Ao a c) from dif_pos (hA a c)).symm
  have hρM : ∀ a c, ρ (Mo a c) = redM F v M a c := fun a c => (show redM F v M a c = ρ (Mo a c) from dif_pos (hM a c)).symm
  have h := congrArg ρ hE
  simp only [map_sum, map_mul, hρR, hρA, hρM] at h
  rw [← h]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp
