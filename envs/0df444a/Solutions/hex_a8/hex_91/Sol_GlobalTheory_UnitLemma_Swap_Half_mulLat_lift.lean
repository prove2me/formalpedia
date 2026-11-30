-- Prove2me | solution 1 for GlobalTheory.UnitLemma.Swap.Half.mulLat_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T06:08:58.108357+00:00
-- url     : https://prove2.me/submissions/bb8b5db2-7b37-401e-90b9-449bb27e8456

import Mathlib
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_e7.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ValIrreducible
import Definitions.hex_e6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLocalRingOfIdem
import Definitions.hex_14.hex_53.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DualLattice
import Definitions.hex_21.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeightedCountStableLatticesProductDescentGLStatement
import Definitions.hex_11.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeCountAndGramDetSignNormClassStatement
import Definitions.hex_5a.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EtaGramDetEqOneOfSelfDualLatticeStatement
import Definitions.hex_a3.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvolutiveAlgebraProductIdentity
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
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
theorem _root_.solution (t : B.T) (M : Submodule K.O C) :
    mulLat K.O ((t : B.Aˣ) : B.A) (lift π M) =
      lift π (mulLat K.O ((Units.map (π : B.A →* C) t : Cˣ) : C) M) := by
  set u : B.A := ((t : B.Aˣ) : B.A) with hu
  have ht : u * B.σ u = 1 := t.2
  have hU : ((Units.map (π : B.A →* C) t : Cˣ) : C) = π u := rfl
  have hπ : π (B.σ u) * π u = 1 := by rw [← map_mul, mul_comm, ht, map_one]
  rw [hU]
  ext y
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨hw1, hw2⟩ := mem_lift_iff'.1 hw
    refine mem_lift_iff'.2 ⟨⟨π w, hw1, (map_mul π u w).symm⟩, ?_⟩
    rw [mem_dual_iff_inertia_eigenvalues]
    rintro _ ⟨m, hm, rfl⟩
    have h1 := mem_dual_iff_inertia_eigenvalues.1 hw2 m hm
    have : π (B.σ ((LinearMap.mulLeft K.O u) w)) * (LinearMap.mulLeft K.O (π u)) m = π (B.σ w) * m := by
      simp only [LinearMap.mulLeft_apply, map_mul]
      calc π (B.σ u) * π (B.σ w) * (π u * m) = (π (B.σ u) * π u) * (π (B.σ w) * m) := by ring
        _ = π (B.σ w) * m := by rw [hπ, one_mul]
    rw [this]; exact h1
  · intro hy
    obtain ⟨⟨m, hm, hmy⟩, hy2⟩ := mem_lift_iff'.1 hy
    refine ⟨B.σ u * y, mem_lift_iff'.2 ⟨?_, ?_⟩, ?_⟩
    · have : π (B.σ u * y) = m := by
        rw [map_mul, ← hmy, LinearMap.mulLeft_apply, ← mul_assoc, hπ, one_mul]
      rw [this]; exact hm
    · rw [mem_dual_iff_inertia_eigenvalues]
      intro m' hm'
      have h1 := mem_dual_iff_inertia_eigenvalues.1 hy2 (π u * m') ⟨m', hm', rfl⟩
      have : π (B.σ (B.σ u * y)) * m' = π (B.σ y) * (π u * m') := by
        rw [map_mul, B.σ_σ, map_mul]; ring
      rw [this]; exact h1
    · show u * (B.σ u * y) = y
      rw [← mul_assoc, ht, one_mul]
end GlobalTheory.UnitLemma.Swap.Half
