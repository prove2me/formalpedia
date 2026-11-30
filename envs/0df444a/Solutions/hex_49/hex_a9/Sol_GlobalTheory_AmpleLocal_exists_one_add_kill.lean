-- Prove2me | solution 1 for GlobalTheory.AmpleLocal.exists_one_add_kill
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T08:24:02.415947+00:00
-- url     : https://prove2.me/submissions/ba399b0e-34e3-427a-8fb6-84919768c547

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsOneAddKill
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open GlobalTheory GlobalTheory.AmpleLocal
variable {Z : Scheme.{0}}
namespace GlobalTheory.AmpleLocal
theorem _root_.solution {B : Type} [CommRing B] {T : Type} [Finite T] (u : T → B) (K : Ideal B)
    (h : ∀ t, ∃ e : ℕ, u t ^ e ∈ K ⊔ Ideal.span (Set.range u) ^ (e + 1)) :
    ∃ c, c - 1 ∈ Ideal.span (Set.range u) ∧ ∃ d : ℕ, ∀ t, c * u t ^ d ∈ K := by
  classical
  set I := Ideal.span (Set.range u) with hI
  have step : ∀ J ≤ I, ∀ J' ≤ I, ∀ d k m : ℕ, J ^ d ≤ K ⊔ I ^ (d + 1) → d ≤ k → J ^ k * J' ^ m ≤ K ⊔ I ^ (k + m + 1) := by
    intro J hJ J' hJ' d k m hd hk
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hk
    calc J ^ (d + c) * J' ^ m = J ^ d * (J ^ c * J' ^ m) := by ring
      _ ≤ (K ⊔ I ^ (d + 1)) * (I ^ c * I ^ m) :=
        Ideal.mul_mono hd (Ideal.mul_mono (Ideal.pow_right_mono hJ _) (Ideal.pow_right_mono hJ' _))
      _ ≤ _ := by
        rw [Ideal.sup_mul]
        exact sup_le_sup Ideal.mul_le_left (le_of_eq (by ring))
  have key : ∀ s : Finset T, ∃ d : ℕ, Ideal.span (u '' s) ^ d ≤ K ⊔ I ^ (d + 1) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1, by simp⟩
    | insert t s _ ih =>
      obtain ⟨d, hd⟩ := ih
      obtain ⟨e, he⟩ := h t
      have h₁ : Ideal.span {u t} ≤ I := Ideal.span_mono (by simp)
      have h₂ : Ideal.span (u '' s) ≤ I := Ideal.span_mono (Set.image_subset_range _ _)
      refine ⟨e + d, ?_⟩
      rw [Finset.coe_insert, Set.image_insert_eq, Ideal.span_insert, ← Ideal.add_eq_sup, add_pow,
        Ideal.sum_eq_sup, Finset.sup_le_iff]
      intro k hk
      have hk' : k ≤ e + d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      refine Ideal.mul_le_left.trans ?_
      by_cases hke : e ≤ k
      · have := step _ h₁ _ h₂ e k (e + d - k) (by
          rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem]; exact he) hke
        rwa [Nat.add_sub_cancel' hk'] at this
      · have := step _ h₂ _ h₁ d (e + d - k) k hd (by omega)
        rwa [Nat.sub_add_cancel hk', mul_comm] at this
  have := Fintype.ofFinite T
  obtain ⟨d, hd⟩ := key Finset.univ
  rw [Finset.coe_univ, Set.image_univ, ← hI] at hd
  obtain ⟨c, hc, hle⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup (I := I) (N := K) (N' := I ^ d)
    (P := I ^ d) (Submodule.FG.pow (Submodule.fg_span (Set.finite_range u)) d) le_rfl (by
      rw [Ideal.smul_eq_mul, ← pow_succ']; exact hd)
  exact ⟨c, hc, d, fun t => hle (Submodule.smul_mem_pointwise_smul _ c _
    (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self t)) d))⟩
end GlobalTheory.AmpleLocal
