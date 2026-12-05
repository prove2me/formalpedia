-- Prove2me | solution 1 for GlobalTheory.WachPlace.glue_orbits
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:08:32.592774+00:00
-- url     : https://prove2.me/submissions/b37e6e55-0f17-4d47-b6be-a8551a4b45d5

import Mathlib
import Definitions.hex_a7.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankOfMulEqOne
import Definitions.hex_b3.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalGapNonemptyAndRecordNonempty
import Definitions.hex_7c.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsHwFonCmpTies
import Definitions.hex_3c.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WachRingFactsUnramifiedLevelOneStatement
import Definitions.hex_97.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInvariantWachModuleBasisOfNonnegJumpsStatement
import Definitions.hex_cd.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusMatrixCofactorEqQPowFrameStatement
import Definitions.hex_18.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusMatrixFrameAtPrimitiveRootFactorStatement
import Definitions.hex_e4.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWachModuleMapMatrixReductionCommStatement
import Definitions.hex_1c.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WachModuleMapMatrixCompMulStatement
import Definitions.hex_32.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankReducedLetterMatrixEqRankModMaximalStatement
import Definitions.hex_be.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsContinuousCrystallineMatrixRepOfIntertwinesDetStatement
import Definitions.hex_ff.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatGoodOfBlockExtensionTwistStatement
import Definitions.hex_88.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnramifiedLocalSituationOfEmbeddingStatement
import Definitions.hex_a5.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSlotsGlobal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.CohomologicalDescent Formalism.CohomologicalDescent.HeightDescentMinors Formalism.CohomologicalDescent.FrobeniusPeriodChange IsLocalRing GlobalTheory.WachPlace
open GlobalTheory GlobalTheory.WachPlace
theorem solution {ι X : Type} (σ : Equiv.Perm ι) (Rel : ι → X → X → Prop)
    (h : ∀ i₀, ∃ (ι' : Type) (σ' : Equiv.Perm ι') (κ : ι' → ι) (x : ι' → X), Function.Injective κ ∧
      (∀ j, κ (σ' j) = σ (κ j)) ∧ i₀ ∈ Set.range κ ∧ ∀ j, Rel (κ j) (x j) (x (σ' j))) :
    ∃ x : ι → X, ∀ i, Rel i (x i) (x (σ i)) := by
  classical
  choose ι' σ' κ x hκ hcomm hmem hrel using h
  by_cases hne : Nonempty X
  · obtain ⟨x₀⟩ := hne
    obtain ⟨r, hr, hrσ⟩ : ∃ r : ι → ι, (∀ i, σ.SameCycle (r i) i) ∧ ∀ i, r (σ i) = r i :=
      ⟨fun i => (Quotient.mk'' i : Quotient (Equiv.Perm.SameCycle.setoid σ)).out,
        fun i => by exact Quotient.mk_out' (s₁ := Equiv.Perm.SameCycle.setoid σ) i,
        fun i => congrArg Quotient.out
          (Quotient.sound' (Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl σ i)))⟩
    have hpow : ∀ k (m : ℤ) j, (σ ^ m) (κ k j) = κ k ((σ' k ^ m) j) := by
      intro k m
      induction m using Int.induction_on with
      | zero => intro j; simp
      | succ m ih =>
        intro j
        rw [zpow_add_one, zpow_add_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← hcomm, ih]
      | pred m ih =>
        intro j
        rw [zpow_sub_one, zpow_sub_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← ih]
        congr 1
        rw [Equiv.Perm.inv_eq_iff_eq, ← hcomm, ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
    have hin : ∀ i, ∃ j, κ (r i) j = i := fun i => by
      obtain ⟨m, hm⟩ := hr i
      obtain ⟨j₀, hj₀⟩ := hmem (r i)
      exact ⟨(σ' (r i) ^ m) j₀, by rw [← hpow, hj₀, hm]⟩
    refine ⟨fun i => Function.extend (κ (r i)) (x (r i)) (fun _ => x₀) i, fun i => ?_⟩
    obtain ⟨j, hj⟩ := hin i
    have e1 := (hκ (r i)).extend_apply (x (r i)) (fun _ => x₀) j
    have e2 := (hκ (r i)).extend_apply (x (r i)) (fun _ => x₀) (σ' (r i) j)
    rw [hj] at e1
    rw [hcomm, hj] at e2
    have h3 := hrel (r i) j
    rw [hj] at h3
    show Rel i (Function.extend (κ (r i)) (x (r i)) (fun _ => x₀) i)
      (Function.extend (κ (r (σ i))) (x (r (σ i))) (fun _ => x₀) (σ i))
    rw [hrσ i, e1, e2]
    exact h3
  · have hι : IsEmpty ι := ⟨fun i => by obtain ⟨j, -⟩ := hmem i; exact hne ⟨x i j⟩⟩
    exact ⟨fun i => (hι.false i).elim, fun i => (hι.false i).elim⟩
