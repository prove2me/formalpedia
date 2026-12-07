-- Prove2me | solution 1 for SampleMechDesign.Supplement.theorem_A_13
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:32:22.935019+00:00
-- url     : https://prove2.me/submissions/d90a872d-9596-4ba4-9ff8-bab7d94b3232

import Mathlib
import Definitions.hex_d5.hex_cf.Def_SampleMechDesign_IsDelineable
import Definitions.hex_1c.hex_da.Def_SampleMechDesign_Supplement_multiLotteryProfit

open SampleMechDesign
open SampleMechDesign.Supplement

/-- **Theorem A.13.** Balcan, Sandholm, Vitercik, arXiv:1705.00243v6, p.31. For `n` unit-demand
or additive buyers who choose simultaneously from one anonymous length-`ℓ` lottery menu (`n` units
of each item, at most one unit per buyer), the class `M′` of functions
`profit′_M(v, z) = ∑_j p_{v_j} − c(Q)` is `(ℓ (m + 1), n((ℓ + 1)² + m ℓ))`-delineable.

**Formalization Note.** Delineability is the published corrected Definition 3.5. The statement
is made for every parameter set `P ⊆ ℝ^{ℓ(m+1)}`, which contains both the additive set
(`φ^(j) ∈ [0, 1]^m`) and the unit-demand set (`∑_i φ^(j)[i] ≤ 1`): the buyers' utilities have the
same linear form in both cases (p.31). It holds for every cost `c` of the profile of bundles and
every tie-breaking rule of each buyer; the draws `z_j` range over `ℝ^m`. -/
theorem solution {n ℓ m : ℕ} (P : Set (Fin (ℓ * (m + 1)) → ℝ)) (c : Bundles n m → ℝ)
    (tb : Fin n → (Fin m → ℝ) → Finset (Fin (ℓ + 1)) → Fin (ℓ + 1)) (htb : ∀ j, IsChoice (tb j)) :
    SampleMechDesign.IsDelineable (ℓ * (m + 1)) (n * ((ℓ + 1) ^ 2 + m * ℓ)) P
      (multiLotteryProfit c tb) := by
        intro x
        let φv : Fin (ℓ+1) → Fin m → Fin (ℓ * (m + 1)) → ℝ := fun k i =>
          Fin.cases 0 (fun t => Pi.single (finProdFinEquiv (t, i.castSucc)) 1) k
        let pv : Fin (ℓ+1) → Fin (ℓ * (m + 1)) → ℝ := fun k =>
          Fin.cases 0 (fun t => Pi.single (finProdFinEquiv (t, Fin.last m)) 1) k
        have hφ : ∀ p k i, lotteryPhi p k i = φv k i ⬝ᵥ p := by
          intro p k i
          cases k using Fin.cases with
          | zero => simp [lotteryPhi, φv]
          | succ t => simp [lotteryPhi, φv, single_dotProduct]
        have hpr : ∀ p k, lotteryPrice p k = pv k ⬝ᵥ p := by
          intro p k
          cases k using Fin.cases with
          | zero => simp [lotteryPrice, pv]
          | succ t => simp [lotteryPrice, pv, single_dotProduct]
        let U : Fin n → Fin (ℓ+1) → Fin (ℓ * (m + 1)) → ℝ := fun j k =>
          ∑ i, x.1 j i • φv k i - pv k
        have hU : ∀ j p k, lotteryUtility (x.1 j) p k = U j k ⬝ᵥ p := by
          intro j p k
          simp only [lotteryUtility, U, sub_dotProduct, sum_dotProduct, smul_dotProduct, hφ, hpr,
            smul_eq_mul]
        let g : Fin n × ((Fin (ℓ+1) × Fin (ℓ+1)) ⊕ (Fin ℓ × Fin m)) → (Fin (ℓ * (m + 1)) → ℝ) × ℝ :=
          fun q => Sum.elim (fun kk => (U q.1 kk.1 - U q.1 kk.2, 0))
            (fun ti => (φv ti.1.succ ti.2, x.2 q.1 ti.2)) q.2
        let H := (Finset.univ.image g).filter (fun h => h.1 ≠ 0)
        have key : ∀ a b c d : ℝ, SignType.sign (a - b) = SignType.sign (c - d) → (b < a ↔ d < c) := by
          intro a b c d h
          rw [← sub_pos, ← sign_eq_one_iff, h, sign_eq_one_iff, sub_pos]
        refine ⟨H, ?_, ?_, ?_⟩
        · calc H.card ≤ (Finset.univ.image g).card := Finset.card_filter_le _ _
            _ ≤ (Finset.univ : Finset (Fin n × ((Fin (ℓ+1) × Fin (ℓ+1)) ⊕ (Fin ℓ × Fin m)))).card :=
                Finset.card_image_le
            _ = n * ((ℓ + 1) ^ 2 + m * ℓ) := by
                simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]; ring
        · intro h hh
          exact (Finset.mem_filter.1 hh).2
        · intro σ
          by_cases hex : ∃ p0 ∈ P, ∀ h ∈ H, SignType.sign (h.1 ⬝ᵥ p0 - h.2) = σ h
          swap
          · exact ⟨0, 0, fun p hp hs => absurd ⟨p, hp, hs⟩ hex⟩
          obtain ⟨p0, hp0, hs0⟩ := hex
          have hsame : ∀ p, (∀ h ∈ H, SignType.sign (h.1 ⬝ᵥ p - h.2) = σ h) → ∀ q,
              SignType.sign ((g q).1 ⬝ᵥ p - (g q).2) = SignType.sign ((g q).1 ⬝ᵥ p0 - (g q).2) := by
            intro p hs q
            by_cases h0 : (g q).1 = 0
            · rw [h0]; simp
            · have hm : g q ∈ H := Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), h0⟩
              rw [hs _ hm, hs0 _ hm]
          have hchoice : ∀ p, (∀ h ∈ H, SignType.sign (h.1 ⬝ᵥ p - h.2) = σ h) → ∀ j,
              lotteryChoice (tb j) (x.1 j) p = lotteryChoice (tb j) (x.1 j) p0 := by
            intro p hs j
            unfold lotteryChoice
            congr 1
            ext k
            simp only [lotteryDemand, Finset.mem_filter, Finset.mem_univ, true_and, hU]
            apply forall_congr'
            intro k'
            have := hsame p hs (j, Sum.inl (k', k))
            simp only [g, Sum.elim_inl, sub_dotProduct, sub_zero] at this
            rw [← not_lt, ← not_lt, key _ _ _ _ this]
          have hbundle : ∀ p, (∀ h ∈ H, SignType.sign (h.1 ⬝ᵥ p - h.2) = σ h) → ∀ j,
              lotteryBundle (tb j) (x.1 j) (x.2 j) p = lotteryBundle (tb j) (x.1 j) (x.2 j) p0 := by
            intro p hs j
            unfold lotteryBundle
            rw [hchoice p hs j]
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            generalize lotteryChoice (tb j) (x.1 j) p0 = k
            cases k using Fin.cases with
            | zero => simp [lotteryPhi]
            | succ t =>
              rw [hφ, hφ]
              have := hsame p hs (j, Sum.inr (t, i))
              simp only [g, Sum.elim_inr] at this
              exact key _ _ _ _ this
          refine ⟨∑ j, pv (lotteryChoice (tb j) (x.1 j) p0),
            -c (fun j => lotteryBundle (tb j) (x.1 j) (x.2 j) p0), ?_⟩
          intro p hp hs
          unfold multiLotteryProfit
          simp only [hchoice p hs, hbundle p hs, sum_dotProduct, hpr]
          ring
