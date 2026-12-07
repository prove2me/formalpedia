-- Prove2me | solution 1 for ZKSheafPCP.theorem_5_7
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T20:49:14.845458+00:00
-- url     : https://prove2.me/submissions/30e45722-445b-4de7-a5aa-a0fc679973a3

import Mathlib
import Definitions.hex_7d.hex_48.Def_ZKSheafPCP_TestTree

set_option autoImplicit false

open Classical

namespace ZK57
open ZKSheafPCP

variable {F D : Type} [Field F] [Fintype D]

lemma dist_mem (ρ : Finset D) (f : D → F) (C : Submodule F (D → F)) (c : D → F) (hc : c ∈ C) :
    LocalCodes.distTo ρ f C ≤ ((ρ.filter fun x => f x ≠ c x).card : ℝ) / ρ.card := by
  refine csInf_le ⟨0, ?_⟩ ⟨c, hc, rfl⟩
  rintro r ⟨c', _, rfl⟩
  positivity

lemma dist_nonneg (ρ : Finset D) (f : D → F) (C : Submodule F (D → F)) :
    0 ≤ LocalCodes.distTo ρ f C := by
  refine le_csInf ⟨_, 0, C.zero_mem, rfl⟩ ?_
  rintro r ⟨c', _, rfl⟩
  positivity

lemma dist_le_one (ρ : Finset D) (f : D → F) (C : Submodule F (D → F)) :
    LocalCodes.distTo ρ f C ≤ 1 := by
  refine (dist_mem ρ f C 0 C.zero_mem).trans ?_
  rcases Nat.eq_zero_or_pos ρ.card with h | h
  · simp [h]
  · rw [div_le_one (by exact_mod_cast h)]
    exact_mod_cast Finset.card_filter_le _ _

lemma dist_zero (ρ : Finset D) (f : D → F) (C : Submodule F (D → F)) (hf : restr ρ f ∈ C) :
    LocalCodes.distTo ρ f C = 0 := by
  refine le_antisymm ((dist_mem ρ f C _ hf).trans (le_of_eq ?_)) (dist_nonneg ρ f C)
  have : (ρ.filter fun x => f x ≠ restr ρ f x) = ∅ := by
    rw [Finset.filter_eq_empty_iff]; intro x hx; simp [restr, hx]
  simp [this]

lemma om_le_one {α : Type} (p : PMF α) (s : Set α) : p.toOuterMeasure s ≤ 1 := by
  calc p.toOuterMeasure s ≤ p.toOuterMeasure Set.univ := p.toOuterMeasure.mono (Set.subset_univ _)
    _ = 1 := (PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _)

lemma reject_le_one (𝓕 : LocalCodes F D) (t : TestTree D) (f : D → F) : rejectProb 𝓕 t f ≤ 1 := by
  unfold rejectProb
  have := om_le_one t.leafLaw {ρ | restr ρ f ∉ 𝓕.code ρ}
  have hne : t.leafLaw.toOuterMeasure {ρ | restr ρ f ∉ 𝓕.code ρ} ≠ ⊤ := ne_top_of_le_ne_top (by simp) this
  calc _ ≤ (1 : ENNReal).toReal := (ENNReal.toReal_le_toReal hne (by simp)).2 this
    _ = 1 := by simp

lemma reject_node (𝓕 : LocalCodes F D) (ρ : Finset D) (S : Finset (Finset D)) (μ : PMF (Finset D))
    (child : Finset D → TestTree D) (hμ : ∀ τ ∈ μ.support, τ ∈ S) (f : D → F) :
    rejectProb 𝓕 (.node ρ S μ child) f = ∑ τ ∈ S, (μ τ).toReal * rejectProb 𝓕 (child τ) f := by
  unfold rejectProb
  simp only [TestTree.leafLaw]
  rw [PMF.toOuterMeasure_bind_apply, tsum_eq_sum (s := S)]
  · rw [ENNReal.toReal_sum]
    · refine Finset.sum_congr rfl fun τ _ => ?_
      rw [ENNReal.toReal_mul]
    · intro τ _
      exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
        (ne_top_of_le_ne_top (by simp) (om_le_one _ _))
  · intro τ hτ
    have : μ τ = 0 := by
      by_contra h
      exact hτ (hμ τ ((PMF.mem_support_iff _ _).2 h))
    rw [this, zero_mul]

lemma reject_leaf (𝓕 : LocalCodes F D) (ρ : Finset D) (f : D → F) :
    rejectProb 𝓕 (.leaf ρ) f = if restr ρ f ∈ 𝓕.code ρ then 0 else 1 := by
  unfold rejectProb
  simp only [TestTree.leafLaw, PMF.toOuterMeasure_pure_apply, Set.mem_setOf_eq]
  split_ifs <;> simp

/-- Soundness of the tree test, in the form `Δ(f|_root, F_root) ≤ rej · c^d`. -/
theorem sound (𝓕 : LocalCodes F D) (PP : CodedSpace D) (c : ℕ) (f : D → F) :
    ∀ (t : TestTree D) (d : ℕ), IsTree 𝓕 PP c t → t.HasDepth d →
      LocalCodes.distTo t.root f (𝓕.code t.root) ≤ rejectProb 𝓕 t f * (c : ℝ) ^ d
  | .leaf ρ, d, _, hd => by
    simp only [TestTree.HasDepth] at hd
    subst hd
    simp only [TestTree.root, pow_zero, mul_one, reject_leaf]
    split_ifs with h
    · rw [dist_zero ρ f _ h]
    · exact dist_le_one _ _ _
  | .node ρ S μ child, d, ht, hd => by
    obtain ⟨d', rfl, hd'⟩ := hd
    obtain ⟨_, hcov, hsub⟩ := ht
    obtain ⟨_, _, hμ, htest⟩ := hcov
    have ih : ∀ τ ∈ S, LocalCodes.distTo τ f (𝓕.code τ) ≤ rejectProb 𝓕 (child τ) f * (c : ℝ) ^ d' := by
      intro τ hτ
      have := sound 𝓕 PP c f (child τ) d' (hsub τ hτ).2 (hd' τ hτ)
      rwa [(hsub τ hτ).1] at this
    simp only [TestTree.root]
    rw [reject_node 𝓕 ρ S μ child hμ f]
    set r := ∑ τ ∈ S, (μ τ).toReal * rejectProb 𝓕 (child τ) f with hr
    have hr0 : 0 ≤ r := Finset.sum_nonneg fun τ _ =>
      mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    have hr1 : r ≤ 1 := by
      calc r ≤ ∑ τ ∈ S, (μ τ).toReal := Finset.sum_le_sum fun τ _ =>
            mul_le_of_le_one_right ENNReal.toReal_nonneg (reject_le_one _ _ _)
        _ ≤ ∑' τ, (μ τ).toReal := by
            exact Summable.sum_le_tsum S (fun τ _ => ENNReal.toReal_nonneg)
              (ENNReal.summable_toReal (PMF.tsum_coe_ne_top μ))
        _ = 1 := by rw [← ENNReal.tsum_toReal_eq (fun a => PMF.apply_ne_top μ a), PMF.tsum_coe]; simp
    set δ := r * (c : ℝ) ^ d' with hδ
    have havg : ∑ τ ∈ S, (μ τ).toReal * LocalCodes.distTo τ f (𝓕.code τ) ≤ δ := by
      rw [hδ, hr, Finset.sum_mul]
      refine Finset.sum_le_sum fun τ hτ => ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (ih τ hτ) ENNReal.toReal_nonneg
    have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
    rw [pow_succ, ← mul_assoc, ← hδ]
    rcases lt_trichotomy δ 0 with hneg | hzero | hpos
    · exact absurd hneg (not_lt.2 (mul_nonneg hr0 (pow_nonneg hc0 _)))
    · -- δ = 0: Δ ≤ c·η for every η ∈ (0, 1]
      rw [hzero, zero_mul]
      refine le_of_forall_pos_le_add fun η hη => ?_
      rw [zero_add]
      rcases Nat.eq_zero_or_pos c with hc | hc
      · have := htest f 1 one_pos le_rfl (havg.trans (by rw [hzero]; exact zero_le_one))
        rw [hc] at this; simp at this; linarith
      · have hcpos : (0 : ℝ) < c := by exact_mod_cast hc
        set η' := min (η / c) 1
        have hη' : 0 < η' := lt_min (div_pos hη hcpos) one_pos
        have := htest f η' hη' (min_le_right _ _) (havg.trans (by rw [hzero]; exact hη'.le))
        calc _ ≤ (c : ℝ) * η' := this
          _ ≤ c * (η / c) := mul_le_mul_of_nonneg_left (min_le_left _ _) hc0
          _ = η := by field_simp
    · by_cases h1 : δ ≤ 1
      · rw [mul_comm]; exact htest f δ hpos h1 havg
      · -- δ > 1 forces `c ≥ 1`
        push Not at h1
        have hc1 : (1 : ℝ) ≤ c := by
          rcases Nat.eq_zero_or_pos c with hc | hc
          · exfalso
            rcases Nat.eq_zero_or_pos d' with hd0 | hd0
            · rw [hδ, hd0, pow_zero, mul_one] at h1; linarith
            · rw [hδ, hc, Nat.cast_zero, zero_pow hd0.ne', mul_zero] at h1; linarith
          · exact_mod_cast hc
        calc _ ≤ 1 := dist_le_one _ _ _
          _ ≤ δ := h1.le
          _ ≤ δ * c := le_mul_of_one_le_right hpos.le hc1

lemma leaves_mem (𝓕 : LocalCodes F D) (PP : CodedSpace D) (c : ℕ) :
    ∀ (t : TestTree D), IsTree 𝓕 PP c t → ∀ ρ ∈ t.leafLaw.support, ρ ∈ PP.P ∧ ρ.card ≤ t.queries
  | .leaf ρ, ht, σ, hσ => by
    simp only [TestTree.leafLaw, PMF.support_pure, Set.mem_singleton_iff] at hσ
    subst hσ
    exact ⟨ht, le_rfl⟩
  | .node ρ S μ child, ht, σ, hσ => by
    obtain ⟨_, hcov, hsub⟩ := ht
    obtain ⟨_, _, hμ, _⟩ := hcov
    simp only [TestTree.leafLaw, PMF.mem_support_bind_iff] at hσ
    obtain ⟨τ, hτ, hστ⟩ := hσ
    have hτS := hμ τ hτ
    obtain ⟨h1, h2⟩ := leaves_mem 𝓕 PP c (child τ) (hsub τ hτS).2 σ hστ
    refine ⟨h1, h2.trans ?_⟩
    simp only [TestTree.queries]
    exact Finset.le_sup (f := fun τ => (child τ).queries) hτS

end ZK57

open ZKSheafPCP in
theorem solution {F D : Type} [Field F] [Fintype D] (PP : CodedSpace D) (𝓕 : LocalCodes F D) (h𝓕 : 𝓕.IsSheaf PP)
    (c d : ℕ) (t : TestTree D) (ht : IsTree 𝓕 PP c t) (hd : t.HasDepth d) :
    (∀ f ∈ 𝓕.sections PP.P, rejectProb 𝓕 t f = 0) ∧
    (∀ (f : D → F) (ϵ : ℝ), 0 < ϵ → rejectProb 𝓕 t f ≤ ϵ →
      LocalCodes.distTo t.root f (𝓕.code t.root) ≤ ϵ * (c : ℝ) ^ d) ∧
    (∀ ρ ∈ t.leafLaw.support, ρ.card ≤ t.queries) := by
  refine ⟨fun f hf => ?_, fun f ϵ _ hrej => ?_, fun ρ hρ => (ZK57.leaves_mem 𝓕 PP c t ht ρ hρ).2⟩
  · unfold rejectProb
    rw [(PMF.toOuterMeasure_apply_eq_zero_iff _ _).2, ENNReal.toReal_zero]
    rw [Set.disjoint_left]
    intro ρ hρ hbad
    exact hbad (hf.2 ρ (ZK57.leaves_mem 𝓕 PP c t ht ρ hρ).1)
  · refine (ZK57.sound 𝓕 PP c f t d ht hd).trans ?_
    exact mul_le_mul_of_nonneg_right hrej (pow_nonneg (Nat.cast_nonneg c) d)
