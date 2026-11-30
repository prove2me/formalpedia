-- Prove2me | solution 1 for GirthBethe.Sharp.matching_entropy_girth_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:26:28.464616+00:00
-- url     : https://prove2.me/submissions/56ea5efc-55f4-4d72-a9d2-eb5a3f18cfe7

import Mathlib
import Definitions.hex_93.hex_6b.Def_GirthBethe_Sharp_MatchingLaw
import Theorems.hex_96.hex_3e.Thm_GirthBethe_Sharp_averaged_good_vertex

open Finset GirthBethe.Sharp

namespace GBx_INF2

variable {L R : Type*} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]

lemma law_apply {Ω α : Type*} [Fintype Ω] [DecidableEq α] (P : Ω → ℝ) (U : Ω → α) (a : α) :
    law P U a = ∑ ω, if U ω = a then P ω else 0 := by
  unfold law
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun ω _ => by congr 1

lemma law_nonneg {Ω α : Type*} [Fintype Ω] [DecidableEq α] (P : Ω → ℝ) (hP : ∀ ω, 0 ≤ P ω)
    (U : Ω → α) (a : α) : 0 ≤ law P U a := by
  rw [law_apply]
  exact Finset.sum_nonneg fun ω _ => by split_ifs <;> simp [hP]

/-- if `X_u = w0` almost surely, then every matching with `σ u ≠ w0` has mass zero -/
lemma zero_of_det {E : Finset (L × R)} (μ : PerfMatching E → ℝ)
    (hμ : μ ∈ stdSimplex ℝ (PerfMatching E)) (u : L) (w0 : R)
    (h1 : law μ (matchX u) w0 = 1) (σ : PerfMatching E) (hσ : σ.1 u ≠ w0) : μ σ = 0 := by
  rw [law_apply] at h1
  have h2 : ∑ τ, (if τ.1 u = w0 then 0 else μ τ) = 0 := by
    have : ∑ τ, (if τ.1 u = w0 then 0 else μ τ) =
        ∑ τ, μ τ - ∑ τ, (if matchX u τ = w0 then μ τ else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun τ _ => ?_
      by_cases h : τ.1 u = w0 <;> simp [matchX, h]
    rw [this, h1, hμ.2, sub_self]
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun τ _ => by
    split_ifs
    · exact le_rfl
    · exact hμ.1 τ)).1 h2 σ (Finset.mem_univ _)
  simpa [hσ] using this

lemma point_mass {E : Finset (L × R)} (μ : PerfMatching E → ℝ)
    (hμ : μ ∈ stdSimplex ℝ (PerfMatching E)) (hall : ∀ u, ∃ w, law μ (matchX u) w = 1) :
    ∃ σ0, μ σ0 = 1 ∧ ∀ σ, σ ≠ σ0 → μ σ = 0 := by
  choose wf hwf using hall
  obtain ⟨σ0, -, hσ0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := univ) (f := μ)
    (by rw [hμ.2]; norm_num)
  have hval : ∀ σ, μ σ ≠ 0 → ∀ u, σ.1 u = wf u := by
    intro σ hσ u
    by_contra h
    exact hσ (zero_of_det μ hμ u (wf u) (hwf u) σ h)
  have hz : ∀ σ, σ ≠ σ0 → μ σ = 0 := by
    intro σ hne
    by_contra hσ
    apply hne
    apply Subtype.ext
    apply Equiv.ext
    intro u
    rw [hval σ hσ u, hval σ0 hσ0 u]
  refine ⟨σ0, ?_, hz⟩
  have := hμ.2
  rw [Finset.sum_eq_single σ0 (fun σ _ h => hz σ h) (by simp)] at this
  exact this

lemma ar_zero_of_01 {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ι → ℝ)
    (h01 : ∀ i, q i = 0 ∨ q i = 1) (huniq : ∀ i j, q i = 1 → q j = 1 → i = j) :
    anariRezaei q = 0 := by
  have hc : compEntropy q = 0 := by
    unfold compEntropy
    refine Finset.sum_eq_zero fun i _ => ?_
    rcases h01 i with h | h <;> simp [h]
  unfold anariRezaei
  rw [hc]
  have : ∀ π : Fin (Fintype.card ι) ≃ ι, ∀ t, q (π t) * Real.log (suffixMass q π t) = 0 := by
    intro π t
    rcases h01 (π t) with h | h
    · simp [h]
    · have hs : suffixMass q π t = 1 := by
        unfold suffixMass
        rw [Finset.sum_eq_single_of_mem t (by simp)]
        · exact h
        · intro r _ hr
          rcases h01 (π r) with h' | h'
          · exact h'
          · exact absurd (π.injective (huniq _ _ h' h)) hr
      simp [hs]
  simp [this]

lemma negMulLog_01 (x : ℝ) (h : x = 0 ∨ x = 1) : Real.negMulLog x = 0 := by
  rcases h with h | h <;> simp [h]

/-- the base case: a point mass has `H(μ) = 0 ≤ Φ(p) = 0` -/
lemma base_case (g : ℕ) {E : Finset (L × R)} (μ : PerfMatching E → ℝ)
    (hμ : μ ∈ stdSimplex ℝ (PerfMatching E)) (hall : ∀ u, ∃ w, law μ (matchX u) w = 1) :
    shannon μ ≤ phi g E (edgeMarg μ) := by
  obtain ⟨σ0, h1, hz⟩ := point_mass μ hμ hall
  have hμ01 : ∀ σ, μ σ = 0 ∨ μ σ = 1 := by
    intro σ
    by_cases h : σ = σ0
    · right; rw [h, h1]
    · left; exact hz σ h
  have hS : shannon μ = 0 := by
    unfold shannon FuchsThesis.Types.entropy
    exact Finset.sum_eq_zero fun σ _ => negMulLog_01 _ (hμ01 σ)
  have hp : ∀ e : Edge E, edgeMarg μ e = if σ0.1 e.1.1 = e.1.2 then 1 else 0 := by
    intro e
    unfold edgeMarg
    rw [law_apply, Finset.sum_eq_single σ0 (fun σ _ h => by simp [hz σ h]) (by simp)]
    simp [edgeInd, h1]
  have hp01 : ∀ e : Edge E, edgeMarg μ e = 0 ∨ edgeMarg μ e = 1 := by
    intro e; rw [hp e]; split_ifs <;> simp
  have hB : betheEntropy E (edgeMarg μ) = 0 := by
    unfold betheEntropy
    refine Finset.sum_eq_zero fun e _ => ?_
    rcases hp01 e with h | h <;> simp [h]
  have hF : ∀ v, anariRezaei (localVec (edgeMarg μ) v) = 0 := by
    intro v
    refine ar_zero_of_01 _ (fun e => hp01 e.1) ?_
    intro e e' he he'
    simp only [localVec] at he he'
    have ha : σ0.1 e.1.1.1 = e.1.1.2 := by
      by_contra h; rw [hp, if_neg h] at he; norm_num at he
    have hb : σ0.1 e'.1.1.1 = e'.1.1.2 := by
      by_contra h; rw [hp, if_neg h] at he'; norm_num at he'
    have hie := e.2
    have hie' := e'.2
    apply Subtype.ext; apply Subtype.ext
    rcases v with u | w
    · change e.1.1.1 = u at hie
      change e'.1.1.1 = u at hie'
      apply Prod.ext (hie.trans hie'.symm)
      rw [← ha, ← hb, hie, hie']
    · change e.1.1.2 = w at hie
      change e'.1.1.2 = w at hie'
      have h12 : e.1.1.1 = e'.1.1.1 := σ0.1.injective (by rw [ha, hb, hie, hie'])
      exact Prod.ext h12 (hie.trans hie'.symm)
  unfold phi
  rw [hS, hB, Finset.sum_eq_zero fun v _ => hF v]
  simp

/-- the set of vertices `u` whose partner `X_u` is not almost surely constant -/
noncomputable def ndSet {E : Finset (L × R)} (μ : PerfMatching E → ℝ) : Finset L :=
  univ.filter fun u => ¬ ∃ w, law μ (matchX u) w = 1

/-- gap vanishes at a deterministic vertex -/
lemma gap_det (g : ℕ) {E : Finset (L × R)} (μ : PerfMatching E → ℝ)
    (hμ : μ ∈ stdSimplex ℝ (PerfMatching E)) (u : L) (w0 : R) (h1 : law μ (matchX u) w0 = 1) :
    gap g μ u = 0 := by
  have hz := zero_of_det μ hμ u w0 h1
  have hoff : ∀ w, w ≠ w0 → law μ (matchX u) w = 0 := by
    intro w hw
    rw [law_apply]
    refine Finset.sum_eq_zero fun σ _ => ?_
    split_ifs with h
    · exact hz σ (by simp only [matchX] at h; rw [h]; exact hw)
    · rfl
  have hS : shannon (law μ (matchX u)) = 0 := by
    unfold shannon FuchsThesis.Types.entropy
    refine Finset.sum_eq_zero fun w _ => negMulLog_01 _ ?_
    by_cases hw : w = w0
    · right; rw [hw, h1]
    · left; exact hoff w hw
  have hc : condMarg μ u w0 = edgeMarg μ := by
    funext e
    unfold condMarg edgeMarg condLaw
    rw [if_neg (by rw [h1]; norm_num), h1, div_one, law_apply, Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases hσ : σ.1 u = w0
    · split_ifs <;> simp_all [matchX]
    · rw [hz σ hσ]; split_ifs <;> rfl
  unfold gap
  rw [hS, Finset.sum_eq_single w0 (fun w _ hw => by rw [hoff w hw, zero_mul]) (by simp), h1, hc]
  ring

/-- the conditioned law `μ(· | X_u = w)` -/
noncomputable def condMu {E : Finset (L × R)} (μ : PerfMatching E → ℝ) (u : L) (w : R) :
    PerfMatching E → ℝ :=
  fun σ => if σ.1 u = w then μ σ / law μ (matchX u) w else 0

lemma condMu_sum {E : Finset (L × R)} (μ : PerfMatching E → ℝ) (u : L) (w : R)
    (hP : law μ (matchX u) w ≠ 0) : ∑ σ, condMu μ u w σ = 1 := by
  have : ∑ σ, condMu μ u w σ = (∑ σ, if matchX u σ = w then μ σ else 0) / law μ (matchX u) w := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun σ _ => ?_
    unfold condMu matchX; split_ifs <;> simp
  rw [this, ← law_apply, div_self hP]

lemma condMu_simplex {E : Finset (L × R)} (μ : PerfMatching E → ℝ)
    (hμ : μ ∈ stdSimplex ℝ (PerfMatching E)) (u : L) (w : R)
    (hP : law μ (matchX u) w ≠ 0) : condMu μ u w ∈ stdSimplex ℝ (PerfMatching E) := by
  refine ⟨fun σ => ?_, condMu_sum μ u w hP⟩
  unfold condMu
  split_ifs
  · exact div_nonneg (hμ.1 σ) (law_nonneg μ hμ.1 _ _)
  · exact le_rfl

lemma condMu_edgeMarg {E : Finset (L × R)} (μ : PerfMatching E → ℝ) (u : L) (w : R)
    (hP : law μ (matchX u) w ≠ 0) : edgeMarg (condMu μ u w) = condMarg μ u w := by
  funext e
  unfold edgeMarg condMarg condLaw
  rw [if_neg hP, law_apply, Finset.sum_filter, Finset.sum_div]
  refine Finset.sum_congr rfl fun σ _ => ?_
  unfold condMu
  by_cases h1 : edgeInd e σ = true <;> by_cases h2 : σ.1 u = w <;> simp_all [matchX]

lemma ndSet_condMu {E : Finset (L × R)} (μ : PerfMatching E → ℝ)
    (hμ : μ ∈ stdSimplex ℝ (PerfMatching E)) (u : L) (w : R)
    (hP : law μ (matchX u) w ≠ 0) (hu : u ∈ ndSet μ) :
    ndSet (condMu μ u w) ⊂ ndSet μ := by
  have hdet : ∀ u' w', law μ (matchX u') w' = 1 → law (condMu μ u w) (matchX u') w' = 1 := by
    intro u' w' h1
    rw [law_apply, ← condMu_sum μ u w hP]
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases h : σ.1 u' = w'
    · simp [matchX, h]
    · have := zero_of_det μ hμ u' w' h1 σ h
      simp [matchX, h, condMu, this]
  have hsub : ndSet (condMu μ u w) ⊆ ndSet μ := by
    intro x hx
    simp only [ndSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rintro ⟨w', hw'⟩
    exact hx ⟨w', hdet x w' hw'⟩
  refine Finset.ssubset_iff_subset_ne.2 ⟨hsub, fun heq => ?_⟩
  rw [← heq] at hu
  simp only [ndSet, Finset.mem_filter, Finset.mem_univ, true_and] at hu
  apply hu
  refine ⟨w, ?_⟩
  rw [law_apply, ← condMu_sum μ u w hP]
  refine Finset.sum_congr rfl fun σ _ => ?_
  unfold condMu matchX
  split_ifs <;> simp

/-- chain rule `H(μ) = H(X_u) + ∑_w P(X_u = w) H(μ | X_u = w)` -/
lemma chain_rule {E : Finset (L × R)} (μ : PerfMatching E → ℝ)
    (hμ : μ ∈ stdSimplex ℝ (PerfMatching E)) (u : L) :
    shannon μ = shannon (law μ (matchX u)) +
      ∑ w, law μ (matchX u) w * shannon (condMu μ u w) := by
  unfold shannon FuchsThesis.Types.entropy
  rw [← Finset.sum_add_distrib]
  have hfib : ∑ σ, Real.negMulLog (μ σ) =
      ∑ w, ∑ σ, if σ.1 u = w then Real.negMulLog (μ σ) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_ite_eq]; simp
  rw [hfib]
  refine Finset.sum_congr rfl fun w _ => ?_
  set P := law μ (matchX u) w with hPdef
  have hPs : P = ∑ σ, if σ.1 u = w then μ σ else 0 := by rw [hPdef, law_apply]; rfl
  by_cases hP : P = 0
  · have hz : ∀ σ, σ.1 u = w → μ σ = 0 := by
      intro σ hσ
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun τ _ => by
        split_ifs
        · exact hμ.1 τ
        · exact le_rfl)).1 (hPs ▸ hP) σ (Finset.mem_univ _)
      simpa [hσ] using this
    rw [hP]
    simp only [Real.negMulLog_zero, zero_mul, add_zero]
    refine Finset.sum_eq_zero fun σ _ => ?_
    split_ifs with h
    · rw [hz σ h, Real.negMulLog_zero]
    · rfl
  · have hterm : ∀ σ, (if σ.1 u = w then Real.negMulLog (μ σ) else 0) =
        (if σ.1 u = w then μ σ else 0) / P * Real.negMulLog P +
          P * Real.negMulLog (condMu μ u w σ) := by
      intro σ
      unfold condMu
      rw [← hPdef]
      split_ifs with h
      · have : μ σ = P * (μ σ / P) := by field_simp
        conv_lhs => rw [this]
        rw [Real.negMulLog_mul]
      · simp
    rw [Finset.sum_congr rfl fun σ _ => hterm σ, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.sum_div, ← hPs, div_self hP, one_mul, Finset.mul_sum]

lemma main_ineq (g : ℕ) (E : Finset (L × R)) (hg : Even g) (hg4 : 4 ≤ g)
    (hgirth : (g : ℕ∞) ≤ (toGraph E).egirth) :
    ∀ n, ∀ μ : PerfMatching E → ℝ, μ ∈ stdSimplex ℝ (PerfMatching E) →
      (ndSet μ).card = n → shannon μ ≤ phi g E (edgeMarg μ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro μ hμ hn
  by_cases hemp : ndSet μ = ∅
  · apply base_case g μ hμ
    intro u
    by_contra h
    have : u ∈ ndSet μ := by
      simp only [ndSet, Finset.mem_filter, Finset.mem_univ, true_and]; exact h
    rw [hemp] at this; simp at this
  · obtain ⟨u0, hu0⟩ := Finset.nonempty_iff_ne_empty.2 hemp
    have hcard : 1 ≤ Fintype.card L := Fintype.card_pos_iff.2 ⟨u0⟩
    have hsum := (averaged_good_vertex E g hg hg4 hgirth hcard μ hμ).1
    have hsplit := Finset.sum_filter_add_sum_filter_not univ
      (fun u => ¬ ∃ w, law μ (matchX u) w = 1) (gap g μ)
    have hzero : ∑ u ∈ univ.filter (fun u => ¬ ¬ ∃ w, law μ (matchX u) w = 1), gap g μ u = 0 := by
      refine Finset.sum_eq_zero fun u hu => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hu
      obtain ⟨w0, hw0⟩ := hu
      exact gap_det g μ hμ u w0 hw0
    have hnd : ∑ u ∈ ndSet μ, (0 : ℝ) ≤ ∑ u ∈ ndSet μ, gap g μ u := by
      simp only [Finset.sum_const_zero]
      unfold ndSet
      linarith
    obtain ⟨u, hu, hgap⟩ := Finset.exists_le_of_sum_le ⟨u0, hu0⟩ hnd
    rw [chain_rule μ hμ u]
    have hterm : ∀ w, law μ (matchX u) w * shannon (condMu μ u w) ≤
        law μ (matchX u) w * phi g E (condMarg μ u w) := by
      intro w
      by_cases hP : law μ (matchX u) w = 0
      · simp [hP]
      · apply mul_le_mul_of_nonneg_left _ (law_nonneg μ hμ.1 _ _)
        rw [← condMu_edgeMarg μ u w hP]
        exact ih _ (hn ▸ Finset.card_lt_card (ndSet_condMu μ hμ u w hP hu)) _
          (condMu_simplex μ hμ u w hP) rfl
    have := Finset.sum_le_sum fun w (_ : w ∈ univ) => hterm w
    unfold gap at hgap
    linarith

end GBx_INF2

open GBx_INF2 in
theorem solution {L R : Type*} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    (E : Finset (L × R))
    (g : ℕ) (hg : Even g) (hg4 : 4 ≤ g) (hgirth : (g : ℕ∞) ≤ (toGraph E).egirth)
    (μ : PerfMatching E → ℝ) (hμ : μ ∈ stdSimplex ℝ (PerfMatching E)) :
    shannon μ ≤ phi g E (edgeMarg μ) ∧
      shannon μ - betheEntropy E (edgeMarg μ) ≤
        (2 / (g : ℝ)) * ∑ v : L ⊕ R, anariRezaei (localVec (edgeMarg μ) v) := by
  have h := main_ineq g E hg hg4 hgirth _ μ hμ rfl
  refine ⟨h, ?_⟩
  unfold phi at h
  linarith
