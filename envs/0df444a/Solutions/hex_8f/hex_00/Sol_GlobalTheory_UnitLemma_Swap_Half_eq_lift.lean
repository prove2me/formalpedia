-- Prove2me | solution 1 for GlobalTheory.UnitLemma.Swap.Half.eq_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T06:08:45.399033+00:00
-- url     : https://prove2.me/submissions/1e446f16-378a-4a3d-9382-028232155c0e

import Mathlib
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_e7.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ValIrreducible
import Definitions.hex_e6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLocalRingOfIdem
import Definitions.hex_14.hex_53.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DualLattice
import Definitions.hex_21.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeightedCountStableLatticesProductDescentGLStatement
import Definitions.hex_11.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeCountAndGramDetSignNormClassStatement
import Definitions.hex_5a.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EtaGramDetEqOneOfSelfDualLatticeStatement
import Definitions.hex_a3.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvolutiveAlgebraProductIdentity
import Theorems.hex_7c.hex_af.Thm_GlobalTheory_UnitLemma_Swap_stable_adjoin
import Theorems.hex_82.hex_1e.Thm_GlobalTheory_UnitLemma_Swap_conj_mem
import Theorems.hex_64.hex_d8.Thm_GlobalTheory_UnitLemma_Swap_mem_range_iff
import Theorems.hex_0f.hex_af.Thm_GlobalTheory_UnitLemma_Swap_Half_map_sigma
import Theorems.hex_75.hex_17.Thm_GlobalTheory_UnitLemma_Swap_Half_map_e
import Theorems.hex_28.hex_78.Thm_GlobalTheory_UnitLemma_Swap_Half_herm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.mvEvalAdic_C
attribute [local simp] GlobalTheory.mvEvalAdic_X
attribute [local simp] GlobalTheory.mvEvalAdic_coe
attribute [local simp] GlobalTheory.pderivEval_X


section
noncomputable section
namespace GlobalTheory.UnitLemma.Swap
open GlobalTheory.UnitLemma GlobalTheory.UnitLemma.Orbit Polynomial
section Gen
variable {E : Type} [Field E] {C : Type} [CommRing C] [Algebra E C] [Module.Finite E C]
end Gen
section Orb
variable {O : Type} [CommRing O] {A A' : Type} [CommRing A] [Algebra O A] [CommRing A'] [Algebra O A']
end Orb
variable {K : UQ}
section Half
variable {C : Type} [CommRing C] [Algebra K.E C] [Algebra K.O C] [IsScalarTower K.O K.E C] [Module.Finite K.E C]
namespace Half
variable {B : InvAlg K} {e : B.A} {π : B.A →ₐ[K.E] C}
end Half
namespace Half
variable {B : InvAlg K} {e : B.A} {π : B.A →ₐ[K.E] C}
private theorem mem_lift_iff' {y : B.A} {M : Submodule K.O C} :
    y ∈ lift π M ↔ π y ∈ M ∧ π (B.σ y) ∈ dual M := Iff.rfl
private theorem mem_dual_iff_inertia_eigenvalues {x : C} {M : Submodule K.O C} :
    x ∈ dual M ↔ ∀ y ∈ M, Algebra.trace K.E C (x * y) ∈ (algebraMap K.O K.E).range := by
  simp only [dual, LinearMap.BilinForm.mem_dualSubmodule, Algebra.traceForm_apply, Submodule.mem_one,
    RingHom.mem_range]
end Half
end Half
end GlobalTheory.UnitLemma.Swap
end
end

set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnitLemma GlobalTheory.UnitLemma.Swap
open GlobalTheory.UnitLemma GlobalTheory.UnitLemma.Orbit Polynomial
variable {K : UQ}
variable {C : Type} [CommRing C] [Algebra K.E C] [Algebra K.O C] [IsScalarTower K.O K.E C] [Module.Finite K.E C]
open GlobalTheory.UnitLemma.Swap.Half
variable {B : InvAlg K} {e : B.A} {π : B.A →ₐ[K.E] C}
namespace GlobalTheory.UnitLemma.Swap.Half
theorem _root_.solution (h : Half B e π) (he : e ∈ Algebra.adjoin K.O ({B.g} : Set B.A)) {L : Submodule K.O B.A}
    (hL : L ∈ B.X 1) : L = lift π (img π L) := by
  obtain ⟨_, hg, hsd⟩ := hL
  have heL : ∀ y ∈ L, e * y ∈ L := stable_adjoin (AlgHom.id K.O B.A) B.g L hg he

  have fwd : ∀ y ∈ L, π (B.σ y) ∈ dual (img π L) := by
    intro y hy
    rw [mem_dual_iff_inertia_eigenvalues]
    rintro _ ⟨w, hw, rfl⟩
    have h1 := (hsd (e * w)).1 (heL w hw) y hy
    rw [h.herm] at h1
    have h0 : π (B.σ (e * w)) = 0 := by rw [map_mul, map_mul, h.map_sigma, zero_mul]
    have h2 : π (e * w) = π w := by rw [map_mul, h.map_e, one_mul]
    rw [h0, h2] at h1
    simpa [Algebra.traceForm_apply] using h1
  ext y
  constructor
  · intro hy
    exact mem_lift_iff'.2 ⟨⟨y, hy, rfl⟩, fwd y hy⟩
  · intro hy
    obtain ⟨hy1, hy2⟩ := mem_lift_iff'.1 hy
    rw [hsd y]
    intro z hz
    rw [h.herm]
    refine add_mem ?_ ?_
    · have h3 := mem_dual_iff_inertia_eigenvalues.1 (fwd z hz) (π y) hy1
      simpa [Algebra.traceForm_apply] using h3
    · rw [conj_mem, ← mem_range_iff]
      have h3 := mem_dual_iff_inertia_eigenvalues.1 hy2 (π z) ⟨z, hz, rfl⟩
      simpa [Algebra.traceForm_apply] using h3
end GlobalTheory.UnitLemma.Swap.Half
