-- Prove2me | solution 1 for GlobalTheory.ThLift.hilbert_ninety
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:17:55.552887+00:00
-- url     : https://prove2.me/submissions/ecdb2dc9-eeb5-444d-b992-30bee9088694

import Mathlib
import Definitions.hex_6c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsRootOfIsAlgClosed
import Definitions.hex_ea.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EeProd
import Definitions.hex_d8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerUnitClassModPrimePowProperties
import Definitions.hex_54.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsInvariantLift
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub



set_option autoImplicit false
noncomputable section
open GlobalTheory.KZ GlobalTheory.CyclotomicQExpansion GlobalTheory.Glue
open scoped MatrixGroups
open GlobalTheory GlobalTheory.ThLift
namespace GlobalTheory.ThLift
theorem _root_.solution : ∀ (Ω K Γ : Type) [Field Ω] [Field K] [Algebra Ω K] [Group Γ] (ρ : Γ →* (K ≃ₐ[Ω] K)) (Δ : Subgroup Γ) [Δ.FiniteIndex] (c : Γ → K), (∀ γ, c γ ≠ 0) → (∀ γ γ', c (γ * γ') = ρ γ (c γ') * c γ) → (∀ γ, (∀ x : K, (∀ δ ∈ Δ, ρ δ x = x) → ρ γ x = x) → c γ = 1) → ∃ y : K, y ≠ 0 ∧ ∀ γ, c γ * ρ γ y = y := by
  intro Ω K Γ _ _ _ _ ρ Δ _ c c0 cm c1
  classical
  let L : Submonoid K :=
    { carrier := {x | ∀ δ ∈ Δ, ρ δ x = x}
      mul_mem' := fun {a b} ha hb δ hδ => by rw [map_mul, ha δ hδ, hb δ hδ]
      one_mem' := fun δ _ => map_one _ }
  let D : Subgroup Γ :=
    { carrier := {γ | ∀ x ∈ L, ρ γ x = x}
      mul_mem' := fun {a b} ha hb x hx => by rw [map_mul, AlgEquiv.mul_apply, hb x hx, ha x hx]
      one_mem' := fun x _ => by rw [map_one, AlgEquiv.one_apply]
      inv_mem' := fun {a} ha x hx => by
        conv_lhs => rw [← ha x hx]
        rw [← AlgEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one, AlgEquiv.one_apply] }
  have hΔD : Δ ≤ D := fun δ hδ x hx => hx δ hδ
  haveI : D.FiniteIndex := Subgroup.finiteIndex_of_le hΔD
  haveI : Fintype (Γ ⧸ D) := Fintype.ofFinite _
  let χ : Γ → (L →* K) := fun γ => ((ρ γ : K ≃ₐ[Ω] K) : K →* K).comp L.subtype
  have hinj : Function.Injective (fun q : Γ ⧸ D => χ q.out) := by
    intro q q' h
    rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q', QuotientGroup.eq]
    intro x hx
    have e : ρ q.out x = ρ q'.out x := DFunLike.congr_fun h ⟨x, hx⟩
    rw [map_mul, AlgEquiv.mul_apply, ← e, ← AlgEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one, AlgEquiv.one_apply]
  have hli := (linearIndependent_monoidHom L K).comp _ hinj
  obtain ⟨x, hx⟩ : ∃ x : L, ∑ q : Γ ⧸ D, c q.out * ρ q.out x ≠ 0 := by
    by_contra hx
    push_neg at hx
    have := Fintype.linearIndependent_iff.1 hli (fun q => c q.out)
      (by funext x; simpa [Finset.sum_apply, χ] using hx x) ((1 : Γ) : Γ ⧸ D)
    exact c0 _ this
  refine ⟨_, hx, fun γ => ?_⟩
  have F : ∀ g g' : Γ, (g : Γ ⧸ D) = g' → c g' * ρ g' x = c g * ρ g x := by
    intro g g' h
    rw [QuotientGroup.eq] at h
    have e : g' = g * (g⁻¹ * g') := by group
    rw [e, cm, c1 _ h, map_one, one_mul, map_mul, AlgEquiv.mul_apply, h _ x.2]
  rw [map_sum, Finset.mul_sum]
  refine Fintype.sum_equiv (MulAction.toPerm γ) _ _ fun q => ?_
  rw [MulAction.toPerm_apply, F (γ * q.out) (γ • q).out
    (by rw [QuotientGroup.out_eq']; exact MulAction.Quotient.coe_smul_out D γ q), cm, map_mul, map_mul,
    AlgEquiv.mul_apply]
  ring
end GlobalTheory.ThLift
