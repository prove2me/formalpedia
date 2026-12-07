-- Prove2me | solution 1 for SampleMechDesign.Supplement.lemma_3_21
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:32:16.34849+00:00
-- url     : https://prove2.me/submissions/03ea1121-5911-46a5-abea-b29d0512da51

import Mathlib
import Definitions.hex_d5.hex_cf.Def_SampleMechDesign_IsDelineable
import Definitions.hex_45.hex_80.Def_SampleMechDesign_Supplement_Alloc
import Definitions.hex_3e.hex_08.Def_SampleMechDesign_Supplement_lotteryProfit

open SampleMechDesign
open SampleMechDesign.Supplement

/-- **Lemma 3.21.** Balcan, Sandholm, Vitercik, arXiv:1705.00243v6, p.14. The class `M′` of
Section 3.4.4 (functions `profit′_M(v, z) = p_v − c(∑_{j : z[j] < φ_v[j]} e_j)` of length-`ℓ`
lottery menus) is `(ℓ (m + 1), (ℓ + 1)² + m ℓ)`-delineable for a single additive buyer.

**Formalization Note.** Delineability is the published corrected Definition 3.5
(`SampleMechDesign.IsDelineable`: affine on every cell of an arrangement of at most `t`
hyperplanes, faces included). The statement holds for every bundle cost `c` and every
tie-breaking rule `tb` among the buyer's utility-maximizing entries; points `(v, z)` range over
`ℝ^m × ℝ^m`, which contains the paper's `z ∈ [0, 1]^m`. The statement is made for every
parameter set `P ⊆ ℝ^{ℓ(m+1)}`: the paper's menus are subsets of `ℝ^m × ℝ` (p.14), and
`P = lotteryParams ℓ m` (every `φ^(j) ∈ [0, 1]^m`, the probabilities of a lottery) and `P = ℝ^{ℓ(m+1)}`
are both instances. -/
theorem solution {ℓ m : ℕ} (P : Set (Fin (ℓ * (m + 1)) → ℝ)) (c : Finset (Fin m) → ℝ)
    (tb : (Fin m → ℝ) → Finset (Fin (ℓ + 1)) → Fin (ℓ + 1)) (htb : IsChoice tb) :
    SampleMechDesign.IsDelineable (ℓ * (m + 1)) ((ℓ + 1) ^ 2 + m * ℓ) P
      (lotteryProfit c tb) := by
        classical
        -- linear representation
        have rep : ∀ f : (Fin (ℓ * (m + 1)) → ℝ) → ℝ,
            (∀ p p' (r : ℝ), f (p + r • p') = f p + r * f p') →
            ∀ p, f p = (fun q => f (fun j => if q = j then 1 else 0)) ⬝ᵥ p := by
          intro f hf p
          have h0 : f 0 = 0 := by
            have := hf 0 0 1
            simp only [smul_zero, add_zero, one_mul] at this
            linarith
          let L : (Fin (ℓ * (m + 1)) → ℝ) →ₗ[ℝ] ℝ :=
            { toFun := f
              map_add' := fun x y => by simpa using hf x y 1
              map_smul' := fun r x => by
                have := hf 0 x r
                simp only [zero_add] at this
                rw [this, h0]; simp }
          have := L.pi_apply_eq_sum_univ p
          change L p = _
          rw [this]
          simp only [dotProduct, smul_eq_mul]
          refine Finset.sum_congr rfl (fun q _ => ?_)
          rw [mul_comm]; rfl
        intro x
        obtain ⟨v, z⟩ := x
        have linU : ∀ (k : Fin (ℓ + 1)) (p p' : Fin (ℓ * (m + 1)) → ℝ) (r : ℝ),
            lotteryUtility v (p + r • p') k = lotteryUtility v p k + r * lotteryUtility v p' k := by
          intro k p p' r
          cases k using Fin.cases with
          | zero => simp [lotteryUtility, lotteryPhi, lotteryPrice]
          | succ j =>
            simp only [lotteryUtility, lotteryPhi, lotteryPrice, Fin.cases_succ, Pi.add_apply,
              Pi.smul_apply, smul_eq_mul]
            rw [show (∑ x, v x * (p (finProdFinEquiv (j, x.castSucc)) +
                r * p' (finProdFinEquiv (j, x.castSucc)))) = ∑ x, v x * p (finProdFinEquiv (j, x.castSucc))
                + r * ∑ x, v x * p' (finProdFinEquiv (j, x.castSucc)) from by
              rw [Finset.mul_sum, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl (fun i _ => by ring)]
            ring
        have linPr : ∀ (k : Fin (ℓ + 1)) (p p' : Fin (ℓ * (m + 1)) → ℝ) (r : ℝ),
            lotteryPrice (p + r • p') k = lotteryPrice p k + r * lotteryPrice p' k := by
          intro k p p' r
          cases k using Fin.cases with
          | zero => simp [lotteryPrice]
          | succ j => simp [lotteryPrice]
        -- witness point
        let pst : Fin (ℓ * (m + 1)) → ℝ := fun q =>
          if (finProdFinEquiv.symm q).2 = Fin.last m then -(((finProdFinEquiv.symm q).1 : ℕ) + 1 : ℝ)
          else 0
        have upst : ∀ k : Fin (ℓ + 1), lotteryUtility v pst k = ((k : ℕ) : ℝ) := by
          intro k
          cases k using Fin.cases with
          | zero => simp [lotteryUtility, lotteryPhi, lotteryPrice]
          | succ j =>
            simp only [lotteryUtility, lotteryPhi, lotteryPrice, Fin.cases_succ, pst,
              Equiv.symm_apply_apply, Fin.castSucc_ne_last, if_false, if_true, mul_zero,
              Finset.sum_const_zero]
            simp
        let E : Fin (ℓ * (m + 1)) → Fin (ℓ * (m + 1)) → ℝ := fun q j => if q = j then 1 else 0
        let hyp : Fin (ℓ + 1) × Fin (ℓ + 1) → (Fin (ℓ * (m + 1)) → ℝ) × ℝ := fun kk =>
          (fun q => lotteryUtility v (E q) kk.1 - lotteryUtility v (E q) kk.2, 0)
        have hypRep : ∀ kk p, (hyp kk).1 ⬝ᵥ p - (hyp kk).2 =
            lotteryUtility v p kk.1 - lotteryUtility v p kk.2 := by
          intro kk p
          have := rep (fun p => lotteryUtility v p kk.1 - lotteryUtility v p kk.2)
            (fun p p' r => by rw [linU, linU]; ring) p
          rw [this]
          simp [hyp, E]
        let bnd : Fin ℓ × Fin m → (Fin (ℓ * (m + 1)) → ℝ) × ℝ := fun ji =>
          (Pi.single (finProdFinEquiv (ji.1, ji.2.castSucc)) 1, z ji.2)
        have bndRep : ∀ ji p, (bnd ji).1 ⬝ᵥ p - (bnd ji).2 =
            p (finProdFinEquiv (ji.1, ji.2.castSucc)) - z ji.2 := by
          intro ji p
          simp [bnd, single_dotProduct]
        let H := ((Finset.univ.filter (fun kk : Fin (ℓ + 1) × Fin (ℓ + 1) => kk.1 ≠ kk.2)).image hyp) ∪
          ((Finset.univ : Finset (Fin ℓ × Fin m)).image bnd)
        refine ⟨H, ?_, ?_, ?_⟩
        · refine (Finset.card_union_le _ _).trans (add_le_add ?_ ?_)
          · exact Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (by simp [sq]))
          · exact Finset.card_image_le.trans (by simp [mul_comm])
        · intro h hh
          rcases Finset.mem_union.1 hh with h1 | h1
          · obtain ⟨kk, hkk, rfl⟩ := Finset.mem_image.1 h1
            have hne : kk.1 ≠ kk.2 := (Finset.mem_filter.1 hkk).2
            intro h0
            have := hypRep kk pst
            rw [h0, zero_dotProduct, upst, upst] at this
            apply hne
            apply Fin.ext
            have : ((kk.1 : ℕ) : ℝ) = ((kk.2 : ℕ) : ℝ) := by simp [hyp] at this; linarith
            exact_mod_cast this
          · obtain ⟨ji, _, rfl⟩ := Finset.mem_image.1 h1
            simp [bnd]
        · intro σ
          by_cases hex : ∃ p0 ∈ P, ∀ h ∈ H, SignType.sign (h.1 ⬝ᵥ p0 - h.2) = σ h
          · obtain ⟨p0, -, hp0⟩ := hex
            obtain ⟨k, hk⟩ : ∃ k, lotteryChoice tb v p0 = k := ⟨_, rfl⟩
            have aPr := rep (fun p => lotteryPrice p k) (linPr k)
            refine ⟨fun q => lotteryPrice (fun j => if q = j then 1 else 0) k,
              -c (lotteryBundle tb v z p0), ?_⟩
            intro p _ hp
            have hs : ∀ h ∈ H, SignType.sign (h.1 ⬝ᵥ p - h.2) = SignType.sign (h.1 ⬝ᵥ p0 - h.2) :=
              fun h hh => (hp h hh).trans (hp0 h hh).symm
            have hD : lotteryDemand v p = lotteryDemand v p0 := by
              ext k1
              simp only [lotteryDemand, Finset.mem_filter, Finset.mem_univ, true_and]
              apply forall_congr'
              intro k'
              by_cases hkk : k1 = k'
              · subst hkk; simp
              · have hm : hyp (k1, k') ∈ H :=
                  Finset.mem_union_left _ (Finset.mem_image.2 ⟨(k1, k'), by simp [hkk], rfl⟩)
                have := hs _ hm
                rw [hypRep, hypRep] at this
                dsimp only at this
                have e : ∀ x y : ℝ, y ≤ x ↔ SignType.sign (x - y) ≠ -1 := fun x y => by
                  rw [Ne, sign_eq_neg_one_iff, not_lt, sub_nonneg]
                rw [e, e, this]
            have hC : lotteryChoice tb v p = k := by
              rw [← hk]; simp only [lotteryChoice, hD]
            have hB : lotteryBundle tb v z p = lotteryBundle tb v z p0 := by
              simp only [lotteryBundle, hC, hk]
              ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              cases k using Fin.cases with
              | zero => simp [lotteryPhi]
              | succ j =>
                simp only [lotteryPhi, Fin.cases_succ]
                have hm : bnd (j, i) ∈ H :=
                  Finset.mem_union_right _ (Finset.mem_image.2 ⟨(j, i), Finset.mem_univ _, rfl⟩)
                have := hs _ hm
                rw [bndRep, bndRep] at this
                dsimp only at this
                have e : ∀ x y : ℝ, y < x ↔ SignType.sign (x - y) = 1 := fun x y => by
                  rw [sign_eq_one_iff, sub_pos]
                rw [e, e, this]
            simp only [lotteryProfit]
            rw [hC, hB, aPr p]
            ring
          · exact ⟨0, 0, fun p hp hcell => absurd ⟨p, hp, hcell⟩ hex⟩
