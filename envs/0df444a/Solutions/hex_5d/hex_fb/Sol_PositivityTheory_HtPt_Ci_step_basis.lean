-- Prove2me | solution 1 for PositivityTheory.HtPt.Ci.step_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:46:19.39266+00:00
-- url     : https://prove2.me/submissions/5852ca31-5ca7-46b6-8462-b3bdd494e788

import Mathlib
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_b1.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_BundleDegreeEqSumValuationsStatement
import Definitions.hex_0d.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SubAndQuotientBundlesStatement
import Definitions.hex_aa.hex_be.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CiGrAlg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Crv
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ci
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] {n : ℕ}
namespace PositivityTheory.HtPt.Ci
theorem _root_.solution (β : Module.Basis (Fin n) K V) {s : ℕ} (hs : s ≤ n) {W : Submodule K V}
    (hW : W = Submodule.span K (β '' {k | (k : ℕ) < s})) :
    ∃ γ : Module.Basis (Fin s) K W, (∀ k, (γ k : V) = β (Fin.castLE hs k)) ∧
      (∀ (x : W) k, β.repr x (Fin.castLE hs k) = γ.repr x k) ∧
      ∀ (x : W) (l : Fin n), s ≤ l → β.repr x l = 0 := by
  subst hW
  have hmem : ∀ k : Fin s, β (Fin.castLE hs k) ∈ Submodule.span K (β '' {k | (k : ℕ) < s}) :=
    fun k => Submodule.subset_span ⟨Fin.castLE hs k, by simp, rfl⟩
  let f : Fin s → Submodule.span K (β '' {k | (k : ℕ) < s}) := fun k => ⟨β (Fin.castLE hs k), hmem k⟩
  have hli : LinearIndependent K f := by
    apply LinearIndependent.of_comp (Submodule.span K (β '' {k | (k : ℕ) < s})).subtype
    exact β.linearIndependent.comp _ (Fin.castLE_injective hs)
  have hsp : ⊤ ≤ Submodule.span K (Set.range f) := by
    rw [← Submodule.span_span_coe_preimage (R := K) (s := β '' {k | (k : ℕ) < s})]
    apply Submodule.span_mono
    intro y hy
    obtain ⟨k, hk, hky⟩ := hy
    refine ⟨⟨k, hk⟩, Subtype.ext ?_⟩
    show β (Fin.castLE hs ⟨k, hk⟩) = y
    exact hky
  let γ := Module.Basis.mk hli hsp
  have hγ : ∀ k, (γ k : V) = β (Fin.castLE hs k) := fun k => by simp [γ, f]
  have key : ∀ (x : Submodule.span K (β '' {k | (k : ℕ) < s})) (l : Fin n),
      β.repr x l = ∑ k, γ.repr x k * (if Fin.castLE hs k = l then 1 else 0) := by
    intro x l
    conv_lhs => rw [← γ.sum_repr x]
    simp only [Submodule.coe_sum, Submodule.coe_smul, hγ, map_sum, map_smul, Finsupp.coe_finset_sum,
      Finset.sum_apply, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
  refine ⟨γ, hγ, fun x k => ?_, fun x l hl => ?_⟩
  · rw [key, Finset.sum_eq_single k]
    · simp
    · intro j _ hj
      simp [(Fin.castLE_injective hs).ne hj]
    · simp
  · rw [key]
    apply Finset.sum_eq_zero
    intro k _
    have : Fin.castLE hs k ≠ l := by
      intro h
      rw [← h] at hl
      simp at hl
      omega
    simp [this]
end PositivityTheory.HtPt.Ci
