-- Prove2me | solution 1 for MajorityDepthThree.Exact.minimal_extension_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T21:05:36.952236+00:00
-- url     : https://prove2.me/submissions/4c3b6b22-f702-4da6-83b2-7887052d76dc

import Definitions.hex_12.hex_08.Def_MajorityDepthThree_Exact_Restrictions
import Definitions.hex_b4.hex_cd.Def_MajorityDepthThree_Exact_Circuits

set_option autoImplicit false

namespace MajorityDepthThree.Exact.LPAux

open MajorityDepthThree.Exact

variable {α : Type} [DecidableEq α]

/-- satisfying sets of `F[T=1]` on `V \ T`. -/
noncomputable def SatT (V : Finset α) (F : CNF α) (T : Finset α) : Finset (Finset α) := by
  classical exact (V \ T).powerset.filter (fun W => ∀ c ∈ F, c.Holds (W ∪ T))

noncomputable def MinT (V : Finset α) (F : CNF α) (T : Finset α) : Finset (Finset α) := by
  classical exact (SatT V F T).filter (fun W => ∀ W' ∈ SatT V F T, W' ⊆ W → W' = W)

theorem LP_mem_SatT {V : Finset α} {F : CNF α} {T W : Finset α} :
    W ∈ SatT V F T ↔ W ⊆ V \ T ∧ ∀ c ∈ F, c.Holds (W ∪ T) := by
  unfold SatT; simp

theorem LP_mem_MinT {V : Finset α} {F : CNF α} {T W : Finset α} :
    W ∈ MinT V F T ↔ (W ⊆ V \ T ∧ ∀ c ∈ F, c.Holds (W ∪ T)) ∧
      ∀ W', (W' ⊆ V \ T ∧ ∀ c ∈ F, c.Holds (W' ∪ T)) → W' ⊆ W → W' = W := by
  unfold MinT; simp only [Finset.mem_filter, LP_mem_SatT]

theorem LP_erase_mem (V : Finset α) (F : CNF α) (T W : Finset α) (x : α)
    (hW : W ∈ MinT V F T) (hx : x ∈ W) : W.erase x ∈ MinT V F (insert x T) := by
  rw [LP_mem_MinT] at hW ⊢
  obtain ⟨⟨hWV, hWs⟩, hWm⟩ := hW
  have hxT : x ∉ T := by
    intro h; have := hWV hx; simp [h] at this
  have hun : W.erase x ∪ insert x T = W ∪ T := by
    ext y; simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert]
    constructor
    · rintro (⟨_, h⟩ | rfl | h)
      · exact Or.inl h
      · exact Or.inl hx
      · exact Or.inr h
    · rintro (h | h)
      · by_cases hy : y = x
        · exact Or.inr (Or.inl hy)
        · exact Or.inl ⟨hy, h⟩
      · exact Or.inr (Or.inr h)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro y hy
    rw [Finset.mem_erase] at hy
    have := hWV hy.2
    simp only [Finset.mem_sdiff, Finset.mem_insert] at this ⊢
    exact ⟨this.1, fun h => h.elim hy.1 this.2⟩
  · rw [hun]; exact hWs
  · rintro W' ⟨hW'V, hW's⟩ hsub
    have h1 : insert x W' ⊆ V \ T := by
      intro y hy
      rw [Finset.mem_insert] at hy
      rcases hy with rfl | hy
      · exact hWV hx
      · have := hW'V hy
        simp only [Finset.mem_sdiff, Finset.mem_insert] at this ⊢
        exact ⟨this.1, fun h => this.2 (Or.inr h)⟩
    have h2 : ∀ c ∈ F, c.Holds (insert x W' ∪ T) := by
      intro c hc
      have := hW's c hc
      have he : W' ∪ insert x T = insert x W' ∪ T := by
        ext y; simp [Finset.mem_union, Finset.mem_insert]
      rw [he] at this; exact this
    have h3 : insert x W' ⊆ W := by
      intro y hy
      rw [Finset.mem_insert] at hy
      rcases hy with rfl | hy
      · exact hx
      · exact (Finset.mem_erase.mp (hsub hy)).2
    have := hWm (insert x W') ⟨h1, h2⟩ h3
    have hxW' : x ∉ W' := by
      intro h; have := hW'V h; simp at this
    rw [← this, Finset.erase_insert hxW']

theorem LP_star (V : Finset α) (F : CNF α) (hv : ValidCNF V F) :
    ∀ n : ℕ, ∀ T : Finset α, (V \ T).card = n →
      (∀ c ∈ F, Disjoint c.1 T → c.1.card ≤ 2) →
      ∑ W ∈ MinT V F T, (1 / 2 : ℝ) ^ W.card ≤ 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro T hn hP
  by_cases h0 : ∀ c ∈ F, c.Holds T
  · -- empty set satisfies
    have hsub : MinT V F T ⊆ {∅} := by
      intro W hW
      rw [LP_mem_MinT] at hW
      have hE : (∅ : Finset α) ∈ SatT V F T := by
        rw [LP_mem_SatT, Finset.empty_union]
        exact ⟨Finset.empty_subset _, h0⟩
      have := hW.2 ∅ (LP_mem_SatT.mp hE) (Finset.empty_subset _)
      simp [← this]
    calc ∑ W ∈ MinT V F T, (1 / 2 : ℝ) ^ W.card ≤ ∑ W ∈ ({∅} : Finset (Finset α)), (1 / 2 : ℝ) ^ W.card :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = 1 := by simp
  · push Not at h0
    obtain ⟨c, hc, hcT⟩ := h0
    simp only [Clause.Holds, not_or, Finset.not_nonempty_iff_eq_empty] at hcT
    obtain ⟨hcT1, hcT2⟩ := hcT
    have hc2 : c.2 ⊆ T := Finset.sdiff_eq_empty_iff_subset.mp hcT2
    have hdisj : Disjoint c.1 T := by
      rw [Finset.disjoint_left]; intro x hx hxT
      have : x ∈ T ∩ c.1 := Finset.mem_inter.mpr ⟨hxT, hx⟩
      rw [hcT1] at this; simp at this
    have hcard : c.1.card ≤ 2 := hP c hc hdisj
    -- every minimal set meets c.1
    have hmeet : ∀ W ∈ MinT V F T, 1 ≤ (c.1.filter (fun x => x ∈ W)).card := by
      intro W hW
      rw [LP_mem_MinT] at hW
      have := hW.1.2 c hc
      rcases this with h | h
      · obtain ⟨x, hx⟩ := h
        rw [Finset.mem_inter, Finset.mem_union] at hx
        rcases hx.1 with hxW | hxT
        · exact Finset.one_le_card.mpr ⟨x, Finset.mem_filter.mpr ⟨hx.2, hxW⟩⟩
        · exact absurd (Finset.disjoint_left.mp hdisj hx.2 hxT) (by simp)
      · obtain ⟨x, hx⟩ := h
        rw [Finset.mem_sdiff, Finset.mem_union] at hx
        exact absurd (Or.inr (hc2 hx.1)) hx.2
    have key : ∀ x ∈ c.1, ∑ W ∈ (MinT V F T).filter (fun W => x ∈ W), (1 / 2 : ℝ) ^ W.card ≤ 1 / 2 := by
      intro x hx
      have hxV : x ∈ V := (hv c hc).1 hx
      have hxT : x ∉ T := Finset.disjoint_left.mp hdisj hx
      have hlt : (V \ insert x T).card < n := by
        rw [← hn]
        apply Finset.card_lt_card
        refine ⟨?_, ?_⟩
        · intro y hy; simp only [Finset.mem_sdiff, Finset.mem_insert, not_or] at hy ⊢
          exact ⟨hy.1, hy.2.2⟩
        · intro h
          have := h (Finset.mem_sdiff.mpr ⟨hxV, hxT⟩)
          simp at this
      have hP' : ∀ c ∈ F, Disjoint c.1 (insert x T) → c.1.card ≤ 2 := by
        intro c' hc' hd
        exact hP c' hc' (Finset.disjoint_of_subset_right (Finset.subset_insert _ _) hd)
      have hih := ih _ hlt (insert x T) rfl hP'
      calc ∑ W ∈ (MinT V F T).filter (fun W => x ∈ W), (1 / 2 : ℝ) ^ W.card
          = ∑ W ∈ (MinT V F T).filter (fun W => x ∈ W), (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (W.erase x).card := by
            apply Finset.sum_congr rfl
            intro W hW
            have hxW := (Finset.mem_filter.mp hW).2
            rw [← pow_succ', Finset.card_erase_add_one hxW]
        _ = (1 / 2 : ℝ) * ∑ W ∈ ((MinT V F T).filter (fun W => x ∈ W)).image (fun W => W.erase x),
              (1 / 2 : ℝ) ^ W.card := by
            rw [← Finset.mul_sum, Finset.sum_image]
            intro W₁ h₁ W₂ h₂ he
            have hx1 := (Finset.mem_filter.mp h₁).2
            have hx2 := (Finset.mem_filter.mp h₂).2
            simp only at he
            rw [← Finset.insert_erase hx1, ← Finset.insert_erase hx2, he]
        _ ≤ (1 / 2 : ℝ) * ∑ W ∈ MinT V F (insert x T), (1 / 2 : ℝ) ^ W.card := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
            intro W' hW'
            obtain ⟨W, hW, rfl⟩ := Finset.mem_image.mp hW'
            have := Finset.mem_filter.mp hW
            exact LP_erase_mem V F T W x this.1 this.2
        _ ≤ 1 / 2 := by linarith
    calc ∑ W ∈ MinT V F T, (1 / 2 : ℝ) ^ W.card
        ≤ ∑ W ∈ MinT V F T, ∑ x ∈ c.1.filter (fun x => x ∈ W), (1 / 2 : ℝ) ^ W.card := by
          apply Finset.sum_le_sum
          intro W hW
          rw [Finset.sum_const, nsmul_eq_mul]
          have h1 : (1 : ℝ) ≤ ((c.1.filter (fun x => x ∈ W)).card : ℝ) := by
            exact_mod_cast hmeet W hW
          have h2 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ W.card := by positivity
          nlinarith
      _ = ∑ x ∈ c.1, ∑ W ∈ (MinT V F T).filter (fun W => x ∈ W), (1 / 2 : ℝ) ^ W.card := by
          rw [Finset.sum_comm' (t' := c.1) (s' := fun x => (MinT V F T).filter (fun W => x ∈ W))]
          intro W x
          simp only [Finset.mem_filter]
          tauto
      _ ≤ ∑ x ∈ c.1, (1 / 2 : ℝ) := Finset.sum_le_sum key
      _ ≤ 1 := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have : (c.1.card : ℝ) ≤ 2 := by exact_mod_cast hcard
          linarith

end MajorityDepthThree.Exact.LPAux

open MajorityDepthThree.Exact MajorityDepthThree.Exact.LPAux

theorem solution {α : Type} [DecidableEq α] (V : Finset α)
    (F : CNF α) (t : ℕ) (hv : ValidCNF V F) (hw : Width 3 F)
    (ht : Threshold V F t) (T : Finset α) (hT : T ∈ transversals V (positivePart F)) :
    (∑ U ∈ (minimalSets V F).filter (fun U => T ⊆ U),
      (2 : ℝ) ^ (-(U \ T).card : ℤ)) ≤ 1 := by
  classical
  simp only [transversals, positivePart, Finset.mem_filter, Finset.mem_powerset] at hT
  obtain ⟨hTV, hTH⟩ := hT
  have hP : ∀ c ∈ F, Disjoint c.1 T → c.1.card ≤ 2 := by
    intro c hc hd
    by_cases h2 : c.2 = ∅
    · have := hTH c ⟨hc, h2⟩
      rcases this with h | h
      · obtain ⟨x, hx⟩ := h
        rw [Finset.mem_inter] at hx
        exact absurd (Finset.disjoint_left.mp hd hx.2 hx.1) (by simp)
      · rw [h2] at h; simp at h
    · have hw' := hw c hc
      unfold Clause.width at hw'
      have : 1 ≤ c.2.card := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr h2)
      omega
  have hstar := LP_star V F hv _ T rfl hP
  refine le_trans ?_ hstar
  calc (∑ U ∈ (minimalSets V F).filter (fun U => T ⊆ U), (2 : ℝ) ^ (-(U \ T).card : ℤ))
      = ∑ U ∈ (minimalSets V F).filter (fun U => T ⊆ U), (1 / 2 : ℝ) ^ (U \ T).card := by
        apply Finset.sum_congr rfl; intro U _
        rw [zpow_neg, zpow_natCast, one_div, inv_pow]
    _ = ∑ W ∈ ((minimalSets V F).filter (fun U => T ⊆ U)).image (fun U => U \ T),
          (1 / 2 : ℝ) ^ W.card := by
        rw [Finset.sum_image]
        intro U₁ h₁ U₂ h₂ he
        have a1 := (Finset.mem_filter.mp h₁).2
        have a2 := (Finset.mem_filter.mp h₂).2
        simp only at he
        rw [← Finset.sdiff_union_of_subset a1, ← Finset.sdiff_union_of_subset a2, he]
    _ ≤ ∑ W ∈ MinT V F T, (1 / 2 : ℝ) ^ W.card := by
        apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
        intro W hW
        obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hW
        obtain ⟨hUm, hTU⟩ := Finset.mem_filter.mp hU
        simp only [minimalSets, transversals, Finset.mem_filter, Finset.mem_powerset] at hUm
        obtain ⟨⟨hUV, hUs⟩, hUmin⟩ := hUm
        rw [LP_mem_MinT]
        have hrec : U \ T ∪ T = U := Finset.sdiff_union_of_subset hTU
        refine ⟨⟨Finset.sdiff_subset_sdiff hUV le_rfl, by rw [hrec]; exact hUs⟩, ?_⟩
        rintro W' ⟨hW'V, hW's⟩ hsub
        have hW'T : W' ∪ T ⊆ U := Finset.union_subset (hsub.trans Finset.sdiff_subset) hTU
        have := hUmin (W' ∪ T) ⟨Finset.union_subset (hW'V.trans Finset.sdiff_subset) hTV, hW's⟩ hW'T
        have hd : Disjoint W' T := Finset.disjoint_of_subset_left hW'V Finset.sdiff_disjoint
        rw [← this, Finset.union_sdiff_right, Finset.sdiff_eq_self_of_disjoint hd]
