-- Prove2me | solution 1 for GlobalTheory.SplitIndexLocal.relIndex_eq_mul_of
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:45:54.323016+00:00
-- url     : https://prove2.me/submissions/be22d747-9e2d-40c8-85c2-59f4a13be3fd

import Mathlib
import Definitions.hex_b1.hex_75.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdjFormula
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_25.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemHyperspecialIffGIntOfSuppAtSplit
import Definitions.hex_89.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GramMulInv
import Definitions.hex_39.hex_34.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeIndexSplitPlaceEqProductLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.NTheta IsDedekindDomain NumberField Matrix GlobalTheory.SplitHecke GlobalTheory.RawLift
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SplitIndexLocal
theorem solution {G Q₁ Q₂ : Type} [AddCommGroup G] [AddCommGroup Q₁] [AddCommGroup Q₂]
    (H K : AddSubgroup G) (S₁ T₁ : AddSubgroup Q₁) (S₂ T₂ : AddSubgroup Q₂) (φ₁ : G →+ Q₁) (φ₂ : G →+ Q₂)
    (hT : ∀ y ∈ K, φ₁ y ∈ T₁ ∧ φ₂ y ∈ T₂) (hs : ∀ a ∈ T₁, ∀ b ∈ T₂, ∃ y ∈ K, φ₁ y = a ∧ φ₂ y = b)
    (hH : ∀ y ∈ K, y ∈ H ↔ φ₁ y ∈ S₁ ∧ φ₂ y ∈ S₂) :
    H.relIndex K = S₁.relIndex T₁ * S₂.relIndex T₂ := by
  let ψ : K →+ T₁ × T₂ :=
    { toFun := fun y => (⟨φ₁ y, (hT y y.2).1⟩, ⟨φ₂ y, (hT y y.2).2⟩)
      map_zero' := by ext <;> simp
      map_add' := by intros; ext <;> simp }
  have hψ : Function.Surjective ψ := by
    rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    obtain ⟨y, hy, h1, h2⟩ := hs a ha b hb
    exact ⟨⟨y, hy⟩, by ext <;> simp [ψ, h1, h2]⟩
  have e : H.addSubgroupOf K = ((S₁.addSubgroupOf T₁).prod (S₂.addSubgroupOf T₂)).comap ψ := by
    ext ⟨y, hy⟩
    simp only [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf, hH y hy]
    exact Iff.rfl
  unfold AddSubgroup.relIndex
  rw [e, AddSubgroup.index_comap_of_surjective _ hψ, AddSubgroup.index_prod]
