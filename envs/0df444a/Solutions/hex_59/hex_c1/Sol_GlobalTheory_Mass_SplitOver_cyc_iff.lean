-- Prove2me | solution 1 for GlobalTheory.Mass.SplitOver.cyc_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T07:58:47.073752+00:00
-- url     : https://prove2.me/submissions/3b78cf38-4eb3-4f5b-8676-d73668f55c93

import Mathlib
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_81.hex_54.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLatticeDiscriminantOrderNeZeroUnimodula
import Definitions.hex_86.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnimodularOverlatticeCyclicSplitDiscrimina

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.Mass Formalism.HermitianLatticesTheory
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.Mass GlobalTheory.Mass.SplitOver
namespace GlobalTheory.Mass.SplitOver
theorem _root_.solution {R W : Type*} [CommRing R] [AddCommGroup W] [Module R W] (A B : Submodule R W) (I : Ideal R) :
    Nonempty ((↥A ⧸ B.comap A.subtype) ≃ₗ[R] (R ⧸ I)) ↔
      ∃ x ∈ A, (∀ y ∈ A, ∃ r : R, y - r • x ∈ B) ∧ ∀ r : R, r • x ∈ B ↔ r ∈ I := by
  constructor
  · rintro ⟨e⟩
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (e.symm (Submodule.Quotient.mk 1))
    have key : ∀ r : R, e (Submodule.Quotient.mk (r • x)) = Submodule.Quotient.mk r := by
      intro r
      rw [Submodule.Quotient.mk_smul, map_smul, hx, e.apply_symm_apply, ← Submodule.Quotient.mk_smul,
        smul_eq_mul, mul_one]
    refine ⟨x, x.2, fun y hy => ?_, fun r => ?_⟩
    · obtain ⟨r, hr⟩ := Submodule.Quotient.mk_surjective I (e (Submodule.Quotient.mk ⟨y, hy⟩))
      rw [← key, e.injective.eq_iff, eq_comm, Submodule.Quotient.eq] at hr
      exact ⟨r, hr⟩
    · rw [← Submodule.Quotient.mk_eq_zero I, ← key, EmbeddingLike.map_eq_zero_iff,
        Submodule.Quotient.mk_eq_zero]
      rfl
  · rintro ⟨x, hx, h1, h2⟩
    let f : R →ₗ[R] (↥A ⧸ B.comap A.subtype) :=
      (B.comap A.subtype).mkQ ∘ₗ LinearMap.toSpanSingleton R A ⟨x, hx⟩
    have hk : I = LinearMap.ker f := by
      ext r
      rw [← h2, LinearMap.mem_ker]
      exact (Submodule.Quotient.mk_eq_zero (B.comap A.subtype) (x := r • (⟨x, hx⟩ : A))).symm
    have hsurj : Function.Surjective f := by
      intro z
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      obtain ⟨r, hr⟩ := h1 y y.2
      refine ⟨r, Eq.symm ?_⟩
      exact (Submodule.Quotient.eq (B.comap A.subtype) (x := y) (y := r • (⟨x, hx⟩ : A))).2 hr
    exact ⟨((Submodule.quotEquivOfEq _ _ hk).trans (f.quotKerEquivOfSurjective hsurj)).symm⟩
end GlobalTheory.Mass.SplitOver
