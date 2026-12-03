-- Prove2me | solution 1 for GlobalTheory.pic_cech_descent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T19:47:26.096829+00:00
-- url     : https://prove2.me/submissions/b9b21c8d-b546-4719-9a84-ccd372642677

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_c8.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlgebraMapEqOfFaithfullyFlatIncludeLeftEqIStatement
import Definitions.hex_ae.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopMulDescendedSubmoduleOfUnitCocycleEqTopStatement
import Definitions.hex_d7.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitDescentCocycleDescendedSubmoduleEqStatement
import Definitions.hex_fc.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PicFaithfullyFlatDescentUnitCocycles
import Theorems.hex_16.hex_81.Thm_GlobalTheory_PicCech_uCoc_mul
import Theorems.hex_c1.hex_c7.Thm_GlobalTheory_PicCech_descMod_eq_span_iff
import Theorems.hex_83.hex_34.Thm_GlobalTheory_PicCech_descMod_mul
import Theorems.hex_39.hex_df.Thm_GlobalTheory_PicCech_exists_descMod_eq
import Theorems.hex_ca.hex_39.Thm_GlobalTheory_PicCech_uCoc_map
import Theorems.hex_49.hex_82.Thm_GlobalTheory_PicCech_nonempty_descMod_equiv
import Theorems.hex_84.hex_45.Thm_P2M_GlobalTheory_PicCech___eq_775a7289f6b4
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex Simplicial TensorProduct GlobalTheory.EtC
noncomputable section
open GlobalTheory.PicCech
namespace GlobalTheory
theorem _root_.solution : ∀ (A : Type) [CommRing A], ∃ δ : ∀ (B : Type) [CommRing B] [Algebra A B], (B ⊗[A] B)ˣ → CommRing.Pic A, ∀ (B : Type) [CommRing B] [Algebra A B] [Module.FaithfullyFlat A B], (∀ u v, UCoc A B u → UCoc A B v → δ B (u * v) = δ B u * δ B v) ∧ (∀ u, UCoc A B u → (δ B u = 1 ↔ ∃ w : Bˣ, (u : B ⊗[A] B) * (Algebra.TensorProduct.includeRight : B →ₐ[A] B ⊗[A] B) w = (Algebra.TensorProduct.includeLeft : B →ₐ[A] B ⊗[A] B) w)) ∧ (∀ c : CommRing.Pic A, CommRing.Pic.mapAlgebra A B c = 1 → ∃ u, UCoc A B u ∧ δ B u = c) ∧ (∀ u, UCoc A B u → ∃ _ : Module.Invertible A (descMod A B u), CommRing.Pic.mk A (descMod A B u) = δ B u) ∧ ∀ (B' : Type) [CommRing B'] [Algebra A B'] [Module.FaithfullyFlat A B'] (φ : B →ₐ[A] B') (u : (B ⊗[A] B)ˣ) (u' : (B' ⊗[A] B')ˣ), UCoc A B u → (u' : B' ⊗[A] B') = Algebra.TensorProduct.map φ φ (u : B ⊗[A] B) → δ B' u' = δ B u := by
  intro A _
  refine ⟨fun B _ _ u => δ A B u, fun B _ _ _ => ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro u v hu hv
    have huv : UCoc A B (u * v) := uCoc_mul hu hv
    dsimp only
    rw [δ_eq hu, δ_eq hv, δ_eq huv, ← map_mul]
    congr 1
    exact Units.ext (descMod_mul hu hv)
  · intro u hu
    dsimp only
    rw [δ_eq hu, ← MonoidHom.mem_ker, Submodule.ker_unitsToPic, ← descMod_eq_span_iff hu]
    constructor
    · rintro ⟨x, hx⟩; exact ⟨x, congrArg Units.val hx⟩
    · rintro ⟨x, hx⟩; exact ⟨x, Units.ext hx⟩
  · intro c hc
    obtain ⟨I, rfl⟩ : c ∈ (Submodule.unitsToPic A B).range := by
      rw [Submodule.range_unitsToPic]; exact hc
    obtain ⟨u, hu, hI⟩ := exists_descMod_eq I
    refine ⟨u, hu, ?_⟩
    dsimp only
    rw [δ_eq hu]; congr 1; exact Units.ext hI
  · intro u hu
    refine ⟨inferInstanceAs (Module.Invertible A ((isUnit_descMod hu).unit : Submodule A B)), ?_⟩
    dsimp only
    rw [δ_eq hu, Submodule.unitsToPic_apply]; rfl
  · intro B' _ _ _ φ u u' hu hu'
    have hu'' : u' = Units.map (Algebra.TensorProduct.map φ φ).toMonoidHom u := Units.ext hu'
    subst hu''
    dsimp only
    rw [δ_eq hu, δ_eq (uCoc_map φ hu), Submodule.unitsToPic_apply, Submodule.unitsToPic_apply,
      CommRing.Pic.mk_eq_mk_iff]
    exact (nonempty_descMod_equiv φ hu).map LinearEquiv.symm
end GlobalTheory
