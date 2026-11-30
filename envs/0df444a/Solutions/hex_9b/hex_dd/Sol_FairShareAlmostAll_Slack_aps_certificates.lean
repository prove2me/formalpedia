-- Prove2me | solution 1 for FairShareAlmostAll.Slack.aps_certificates
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T09:48:40.284921+00:00
-- url     : https://prove2.me/submissions/b99685cd-d9c5-41ea-b155-a2c2a2a29894

import Mathlib
import Definitions.hex_5f.hex_5f.Def_AnyPriceShare_Bidding_Basic
import Definitions.hex_87.hex_4d.Def_FairShareAlmostAll_Slack_FiniteAllocation
import Definitions.hex_89.hex_1e.Def_FairShareAlmostAll_Slack_Instance
import Theorems.hex_50.hex_b4.Thm_AnyPriceShare_Bidding_proposition_3_2

open FairShareAlmostAll.Slack AnyPriceShare.Bidding

namespace FSAA_CERT

def DualSet {m : ℕ} (β : ℝ) (w : Finset (Fin m) → ℝ) : Set ℝ :=
  {z : ℝ | ∃ lam : Finset (Fin m) → ℝ,
    (∑ T ∈ (Finset.univ : Finset (Fin m)).powerset, lam T = 1) ∧
    (∀ T ∈ (Finset.univ : Finset (Fin m)).powerset, 0 ≤ lam T) ∧
    (∀ T ∈ (Finset.univ : Finset (Fin m)).powerset, w T < z → lam T = 0) ∧
    (∀ j ∈ (Finset.univ : Finset (Fin m)),
      ∑ T ∈ (Finset.univ : Finset (Fin m)).powerset with j ∈ T, lam T ≤ β)}

lemma dual_eq {m : ℕ} (β : ℝ) (w : Finset (Fin m) → ℝ) :
    anyPriceDual β w Finset.univ = sSup (DualSet β w) := rfl

lemma exists_pos {m : ℕ} (lam : Finset (Fin m) → ℝ)
    (h1 : ∑ T ∈ (Finset.univ : Finset (Fin m)).powerset, lam T = 1) :
    ∃ T, 0 < lam T ∧ True := by
  by_contra hc
  push Not at hc
  have : ∑ T ∈ (Finset.univ : Finset (Fin m)).powerset, lam T ≤ 0 :=
    Finset.sum_nonpos (fun T _ => by
      by_contra h; exact hc T (lt_of_not_ge h))
  linarith

/-- Every feasible value is dominated by a feasible value of the form `w T`. -/
lemma dominated {m : ℕ} (β : ℝ) (w : Finset (Fin m) → ℝ) (z : ℝ) (hz : z ∈ DualSet β w) :
    ∃ T : Finset (Fin m), w T ∈ DualSet β w ∧ z ≤ w T := by
  classical
  obtain ⟨lam, h1, h2, h3, h4⟩ := hz
  let F := (Finset.univ.filter (fun T : Finset (Fin m) => 0 < lam T))
  obtain ⟨T0, hT0, -⟩ := exists_pos lam h1
  have hF : F.Nonempty := ⟨T0, by simp [F, hT0]⟩
  obtain ⟨T, hTF, hTmin⟩ := F.exists_min_image w hF
  have hTpos : 0 < lam T := by simpa [F] using hTF
  refine ⟨T, ⟨lam, h1, h2, ?_, h4⟩, ?_⟩
  · intro T' hT' hlt
    by_contra hne
    have hpos : 0 < lam T' := lt_of_le_of_ne (h2 T' hT') (Ne.symm hne)
    have := hTmin T' (by simp [F, hpos])
    linarith
  · by_contra hlt
    push Not at hlt
    have := h3 T (by simp) hlt
    linarith

lemma bdd {m : ℕ} (β : ℝ) (w : Finset (Fin m) → ℝ) (hmono : Monotone w) :
    BddAbove (DualSet β w) := by
  refine ⟨w Finset.univ, fun z hz => ?_⟩
  obtain ⟨T, -, hT⟩ := dominated β w z hz
  exact le_trans hT (hmono (Finset.subset_univ T))

lemma attained {m : ℕ} (β : ℝ) (hβ : 0 ≤ β) (w : Finset (Fin m) → ℝ) (hnorm : w ∅ = 0) :
    sSup (DualSet β w) ∈ DualSet β w := by
  classical
  let V := (Finset.univ : Finset (Finset (Fin m))).filter (fun T => w T ∈ DualSet β w)
  have h0 : (0 : ℝ) ∈ DualSet β w := by
    refine ⟨fun T => if T = ∅ then 1 else 0, ?_, ?_, ?_, ?_⟩
    · simp
    · intro T _; dsimp only; split_ifs <;> norm_num
    · intro T _ hT
      dsimp only
      split_ifs with h
      · subst h; rw [hnorm] at hT; exact absurd hT (lt_irrefl 0)
      · rfl
    · intro j _
      rw [Finset.sum_eq_zero]
      · exact hβ
      · intro T hT
        simp only [Finset.mem_filter] at hT
        split_ifs with h
        · subst h; simp at hT
        · rfl
  have hV : V.Nonempty := by
    obtain ⟨T, hT, -⟩ := dominated β w 0 h0
    exact ⟨T, by simp [V, hT]⟩
  obtain ⟨T, hTV, hTmax⟩ := V.exists_max_image w hV
  have hTD : w T ∈ DualSet β w := by simpa [V] using hTV
  have hub : ∀ z ∈ DualSet β w, z ≤ w T := by
    intro z hz
    obtain ⟨T', hT', hz'⟩ := dominated β w z hz
    exact le_trans hz' (hTmax T' (by simp [V, hT']))
  have hle : sSup (DualSet β w) ≤ w T := csSup_le ⟨0, h0⟩ hub
  have hge : w T ≤ sSup (DualSet β w) := le_csSup ⟨w T, hub⟩ hTD
  rw [le_antisymm hle hge]
  exact hTD

end FSAA_CERT

open FSAA_CERT in
theorem solution {n m : ℕ} (X : Instance n m) (hn : 2 ≤ n)
    (hW : totalEntitlement X ≤ 1) (i : Fin n) (t : ℝ) (ht : 0 ≤ t) :
    t ≤ target X i ↔ ∃ D : FiniteLaw (Finset (Fin m)),
      certificate (X.value i) (X.entitlement i) t D := by
  classical
  set w := addVal (X.value i) with hw
  set β := X.entitlement i with hβdef
  have hβ : 0 < β := X.entitlement_pos i
  have hmono : Monotone w := by
    intro P Q hPQ
    exact Finset.sum_le_sum_of_subset_of_nonneg hPQ (fun g _ _ => X.value_nonneg i g)
  have hnorm : w ∅ = 0 := by simp [hw, addVal]
  have htarget : target X i = sSup (DualSet β w) := by
    unfold target
    rw [← AnyPriceShare.Bidding.proposition_3_2 w hmono hnorm β hβ Finset.univ]
    rfl
  have hprob : ∀ (lam : Finset (Fin m) → ℝ) (g : Fin m),
      (∑ T ∈ (Finset.univ : Finset (Fin m)).powerset with g ∈ T, lam T) =
        ∑ a, if g ∈ a then lam a else 0 := by
    intro lam g
    rw [Finset.powerset_univ, Finset.sum_filter]
  rw [htarget]
  constructor
  · intro hts
    obtain ⟨lam, h1, h2, h3, h4⟩ := attained β hβ.le w hnorm
    rw [Finset.powerset_univ] at h1 h2 h3
    refine ⟨⟨lam, fun a => h2 a (Finset.mem_univ a), h1⟩, ?_, ?_⟩
    · intro P hP
      by_contra hlt
      push Not at hlt
      have := h3 P (Finset.mem_univ P) (lt_of_lt_of_le hlt hts)
      simp only at hP
      linarith
    · intro g
      unfold probability
      have := h4 g (Finset.mem_univ g)
      rw [hprob] at this
      refine le_of_eq_of_le ?_ this
      apply Finset.sum_congr rfl; intro a _; congr 1
  · rintro ⟨D, hDv, hDp⟩
    apply le_csSup (bdd β w hmono)
    refine ⟨D.weight, ?_, ?_, ?_, ?_⟩
    · rw [Finset.powerset_univ]; exact D.total
    · intro T _; exact D.nonneg T
    · intro T _ hT
      by_contra hne
      have hpos : 0 < D.weight T := lt_of_le_of_ne (D.nonneg T) (Ne.symm hne)
      have := hDv T hpos
      linarith
    · intro g _
      rw [hprob]
      have := hDp g
      unfold probability at this
      refine le_of_eq_of_le ?_ this
      apply Finset.sum_congr rfl; intro a _; congr 1
