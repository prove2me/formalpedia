-- Prove2me | solution 1 for SelDisclosure.finTL_reward
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:16:48.433252+00:00
-- url     : https://prove2.me/submissions/73282587-dddf-430c-961f-2cfcc6d4f443

import Mathlib
import Definitions.hex_9e.hex_6a.Def_SelDisclosure_IsTruthLeaning

open Filter Topology

namespace TLR
open SelDisclosure

variable {J : ℕ} {D : Type*} [Fintype D] [DecidableEq D]

lemma finWeight_nonneg (G : Game J D) {N : ℕ} {GN : ℕ → ℝ} (hGN : IsDataCountLaw N GN)
    (c : D → ℕ) (j : Fin J) : 0 ≤ finWeight G GN c j := by
  unfold finWeight
  have := hGN.1 (∑ d, c d)
  have := G.prior_nonneg j
  have : 0 ≤ ∏ d, G.f j d ^ c d := Finset.prod_nonneg fun d _ => pow_nonneg (G.f_nonneg j d) _
  positivity

lemma finPrior_nonneg (G : Game J D) {N : ℕ} {GN : ℕ → ℝ} (hGN : IsDataCountLaw N GN)
    (c : D → ℕ) : 0 ≤ finPrior G GN c :=
  Finset.sum_nonneg fun j _ => finWeight_nonneg G hGN c j

lemma finWeight_eq_zero (G : Game J D) {N : ℕ} {GN : ℕ → ℝ} (hGN : IsDataCountLaw N GN)
    {c : D → ℕ} (hq : finPrior G GN c = 0) (j : Fin J) : finWeight G GN c j = 0 :=
  (Finset.sum_eq_zero_iff_of_nonneg fun j _ => finWeight_nonneg G hGN c j).mp hq j
    (Finset.mem_univ j)

lemma mem_iff {N : ℕ} (hN : 1 ≤ N) (s c : D → ℕ) :
    (∀ d, (c d : ℝ) / N ≤ (s d : ℝ) / N) ↔ c ≤ s := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  constructor
  · intro h d
    have := h d
    rw [div_le_div_iff_of_pos_right hN'] at this
    exact_mod_cast this
  · intro h d
    rw [div_le_div_iff_of_pos_right hN']
    exact_mod_cast h d

lemma le_finTypeOutcome (G : Game J D) {N : ℕ} (hN : 1 ≤ N) (β : (D → ℕ) → Fin J → ℝ)
    {s c : D → ℕ} (hc : c ∈ countTypes D N) (hcs : c ≤ s) :
    postMean G β c ≤ finTypeOutcome G N β s := by
  unfold finTypeOutcome finOutcome
  apply le_csSup
  · apply Set.Finite.bddAbove
    apply Set.Finite.image
    exact (countTypes D N).finite_toSet.subset fun c hc => hc.1
  · exact ⟨c, ⟨hc, (mem_iff hN s c).mpr hcs⟩, rfl⟩

lemma finTypeOutcome_le (G : Game J D) {N : ℕ} (hN : 1 ≤ N) (β : (D → ℕ) → Fin J → ℝ)
    {s : D → ℕ} (hs : s ∈ countTypes D N) {a : ℝ}
    (h : ∀ c ∈ countTypes D N, c ≤ s → postMean G β c ≤ a) :
    finTypeOutcome G N β s ≤ a := by
  unfold finTypeOutcome finOutcome
  refine csSup_le ⟨_, s, ⟨hs, (mem_iff hN s s).mpr le_rfl⟩, rfl⟩ ?_
  rintro _ ⟨c, ⟨hc, hcs⟩, rfl⟩
  exact h c hc ((mem_iff hN s c).mp hcs)

lemma strat_le_one {N : ℕ} {σ : (D → ℕ) → (D → ℕ) → ℝ} (hσ : IsFinStrategy N σ)
    {c : D → ℕ} (hc : c ∈ countTypes D N) {m : D → ℕ} (hm : m ∈ countTypes D N) :
    σ c m ≤ 1 := by
  rw [← (hσ c hc).2.2]
  exact Finset.single_le_sum (fun m _ => (hσ c hc).1 m) hm

/-- HKP (13)–(14): a type that does not report its full dataset with probability one has
the message of its full dataset interpreted as coming from itself. -/
lemma off_belief (G : Game J D) {N : ℕ} {GN : ℕ → ℝ}
    {σ : (D → ℕ) → (D → ℕ) → ℝ} {β : (D → ℕ) → Fin J → ℝ} (hTL : IsTruthLeaning G N GN σ β)
    {s : D → ℕ} (hs : s ∈ countTypes D N) (hq : 0 < finPrior G GN s) (h1 : σ s s < 1)
    (j : Fin J) : β s j = finWeight G GN s j / finPrior G GN s := by
  obtain ⟨hPBE, ε, κ, σs, βs, hε, hκ, -, -, hpert, hσc, hβc⟩ := hTL
  have hstr := hPBE.1
  -- a message `r ≠ s` used by `s`
  obtain ⟨r, hr, hrs, hpos⟩ : ∃ r ∈ countTypes D N, r ≠ s ∧ 0 < σ s r := by
    by_contra hc
    push Not at hc
    have hsum := (hstr s hs).2.2
    rw [← Finset.add_sum_erase _ _ hs] at hsum
    have : ∑ m ∈ (countTypes D N).erase s, σ s m ≤ 0 :=
      Finset.sum_nonpos fun m hm => hc m (Finset.mem_of_mem_erase hm) (Finset.ne_of_mem_erase hm)
    linarith
  have hev : ∀ᶠ n in atTop, 0 < σs n s r := (hσc s hs r hr).eventually (lt_mem_nhds hpos)
  have hβ : ∀ᶠ n in atTop, βs n s j = finWeight G GN s j / finPrior G GN s := by
    filter_upwards [hev] with n hn
    obtain ⟨hstrat, -, hbayes, sn, hsn, hdec, hopt⟩ := hpert n
    have hrs_le : r ≤ s := (hstrat s hs).2.1 r hn.ne'
    have hsnr : sn s r ≠ 0 := by
      intro h0
      have := hdec s hs r
      rw [if_neg hrs, h0] at this
      simp at this; linarith
    have hopt_s := hopt s hs r hsnr s le_rfl
    rw [if_pos rfl, if_neg hrs] at hopt_s
    have hzero : ∀ t ∈ countTypes D N, t ≠ s → σs n t s = 0 := by
      intro t ht hts
      by_contra h0
      have hst : s ≤ t := (hstrat t ht).2.1 s h0
      have hsnt : sn t s ≠ 0 := by
        intro h0'
        apply h0
        rw [hdec t ht s, if_neg (Ne.symm hts), h0']; ring
      have hrt : r ≠ t := by
        rintro rfl
        exact hts (le_antisymm hst hrs_le).symm
      have := hopt t ht s hsnt r (hrs_le.trans hst)
      rw [if_neg hrt, if_neg (Ne.symm hts)] at this
      linarith [hε n s]
    have hss : 0 < σs n s s := by
      rw [hdec s hs s, if_pos rfl]
      have := (hsn s hs).1 s
      have := hκ n s
      nlinarith
    have hsum1 : ∑ c ∈ countTypes D N, finPrior G GN c * σs n c s =
        finPrior G GN s * σs n s s :=
      Finset.sum_eq_single_of_mem s hs fun t ht hts => by rw [hzero t ht hts, mul_zero]
    have hsum2 : ∑ c ∈ countTypes D N, finWeight G GN c j * σs n c s =
        finWeight G GN s j * σs n s s :=
      Finset.sum_eq_single_of_mem s hs fun t ht hts => by rw [hzero t ht hts, mul_zero]
    have hb := hbayes s hs (by rw [hsum1]; positivity) j
    rw [hsum1, hsum2] at hb
    field_simp
    nlinarith [hb]
  exact tendsto_nhds_unique (hβc s hs j) (tendsto_const_nhds.congr' (hβ.mono fun _ h => h.symm))

end TLR

open SelDisclosure in
/-- HKP Proposition 2, eq. (6), in `𝒢_N`. -/
theorem solution {J : ℕ} {D : Type*} [Fintype D] [DecidableEq D] (G : Game J D) (N : ℕ)
    (hN : 1 ≤ N) (GN : ℕ → ℝ) (hGN : IsDataCountLaw N GN)
    (σ : (D → ℕ) → (D → ℕ) → ℝ) (β : (D → ℕ) → Fin J → ℝ)
    (hTL : IsTruthLeaning G N GN σ β) (s : D → ℕ) (hs : s ∈ countTypes D N)
    (hq : 0 < finPrior G GN s) :
    postMean G β s = min (finTypeOutcome G N β s)
      ((∑ j, finWeight G GN s j * G.θ j) / finPrior G GN s) := by
  have hPBE := hTL.1
  have hstr := hPBE.1
  -- reward at a message of a non-truthful type
  have hoff : ∀ c ∈ countTypes D N, 0 < finPrior G GN c → σ c c < 1 →
      postMean G β c * finPrior G GN c = ∑ j, finWeight G GN c j * G.θ j := by
    intro c hc hqc h1
    unfold postMean
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [TLR.off_belief G hTL hc hqc h1 j]
    field_simp
  by_cases h1 : σ s s < 1
  · have hv : postMean G β s = (∑ j, finWeight G GN s j * G.θ j) / finPrior G GN s := by
      rw [← hoff s hs hq h1]; field_simp
    rw [hv, min_eq_right]
    rw [← hv]
    exact TLR.le_finTypeOutcome G hN β hs le_rfl
  · have hss : σ s s = 1 := le_antisymm (TLR.strat_le_one hstr hs hs) (not_lt.mp h1)
    have hopt := hPBE.2.2.2 s hs s (by rw [hss]; norm_num)
    have hU : finTypeOutcome G N β s = postMean G β s :=
      le_antisymm (TLR.finTypeOutcome_le G hN β hs fun c _ hcs => hopt c hcs)
        (TLR.le_finTypeOutcome G hN β hs le_rfl)
    rw [hU, min_eq_left]
    -- Bayes' rule at the message `s`
    set T := ∑ c ∈ countTypes D N, finPrior G GN c * σ c s with hT
    have hTs : T = finPrior G GN s + ∑ c ∈ (countTypes D N).erase s, finPrior G GN c * σ c s := by
      rw [hT, ← Finset.add_sum_erase _ _ hs, hss, mul_one]
    have hrest : 0 ≤ ∑ c ∈ (countTypes D N).erase s, finPrior G GN c * σ c s :=
      Finset.sum_nonneg fun c hc => mul_nonneg (TLR.finPrior_nonneg G hGN c)
        ((hstr c (Finset.mem_of_mem_erase hc)).1 s)
    have hTpos : 0 < T := by rw [hTs]; linarith
    have hb := hPBE.2.2.1 s hs hTpos
    -- `V(s) · T = ∑_c σ(c,s) ∑_j w_j(c) θ_j`
    have hVT : postMean G β s * T =
        ∑ c ∈ countTypes D N, σ c s * ∑ j, finWeight G GN c j * G.θ j := by
      unfold postMean
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_right_comm, hb j, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => by ring
    -- each pretender `c ≠ s` has value at most `V(s)`
    have hpre : ∀ c ∈ (countTypes D N).erase s, σ c s * ∑ j, finWeight G GN c j * G.θ j ≤
        finPrior G GN c * σ c s * postMean G β s := by
      intro c hc
      have hc' := Finset.mem_of_mem_erase hc
      have hcs := Finset.ne_of_mem_erase hc
      rcases ((hstr c hc').1 s).eq_or_lt with h0 | h0
      · rw [← h0]; simp
      · rcases (TLR.finPrior_nonneg G hGN c).eq_or_lt with hq0 | hq0
        · have : ∀ j, finWeight G GN c j = 0 := TLR.finWeight_eq_zero G hGN hq0.symm
          simp [this, ← hq0]
        · have hcc : σ c c < 1 := by
            have h2 := (hstr c hc').2.2
            rw [← Finset.add_sum_erase _ _ hc'] at h2
            have := Finset.single_le_sum (f := fun m => σ c m)
              (fun m hm => (hstr c hc').1 m) (Finset.mem_erase.mpr ⟨Ne.symm hcs, hs⟩)
            linarith
          rw [← hoff c hc' hq0 hcc]
          have hle := hPBE.2.2.2 c hc' s h0.ne' c le_rfl
          have : 0 ≤ finPrior G GN c * σ c s := mul_nonneg hq0.le h0.le
          nlinarith
    have hsplit := hVT
    rw [← Finset.add_sum_erase _ _ hs, hss, one_mul] at hsplit
    have hle := Finset.sum_le_sum hpre
    rw [← Finset.sum_mul] at hle
    rw [le_div_iff₀ hq]
    rw [hTs] at hsplit
    nlinarith
