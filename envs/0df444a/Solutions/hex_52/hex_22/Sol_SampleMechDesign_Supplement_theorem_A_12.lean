-- Prove2me | solution 1 for SampleMechDesign.Supplement.theorem_A_12
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:32:09.358705+00:00
-- url     : https://prove2.me/submissions/30a6ea0f-2594-4746-8620-329c0552e7bf

import Mathlib
import Definitions.hex_d5.hex_cf.Def_SampleMechDesign_IsDelineable
import Definitions.hex_45.hex_80.Def_SampleMechDesign_Supplement_Alloc
import Definitions.hex_f5.hex_58.Def_SampleMechDesign_Supplement_unitDemandLotteryParams

open SampleMechDesign
open SampleMechDesign.Supplement

/-- **Theorem A.12.** Balcan, Sandholm, Vitercik, arXiv:1705.00243v6, p.31. The class `M′` of
Section 3.4.4 (functions `profit′_M(v, z) = p_v − c(∑_{j : z[j] < φ_v[j]} e_j)` of length-`ℓ`
lottery menus) is `(ℓ (m + 1), (ℓ + 1)² + m ℓ)`-delineable, over the parameter set of a
unit-demand buyer: `φ^(j) ∈ [0, 1]^m` and `∑_i φ^(j)[i] ≤ 1`.

**Formalization Note.** Delineability is the published corrected Definition 3.5
(`SampleMechDesign.IsDelineable`: affine on every cell of an arrangement of at most `t`
hyperplanes, faces included). The statement holds for every bundle cost `c` and every
tie-breaking rule `tb` among the buyer's utility-maximizing entries; points `(v, z)` range over
`ℝ^m × ℝ^m`, which contains the paper's `z ∈ [0, 1]^m`. -/
theorem solution {ℓ m : ℕ} (c : Finset (Fin m) → ℝ)
    (tb : (Fin m → ℝ) → Finset (Fin (ℓ + 1)) → Fin (ℓ + 1)) (htb : IsChoice tb) :
    SampleMechDesign.IsDelineable (ℓ * (m + 1)) ((ℓ + 1) ^ 2 + m * ℓ) (unitDemandLotteryParams ℓ m)
      (lotteryProfit c tb) := by
        classical
        intro x
        obtain ⟨v, z⟩ := x
        let phiVec : Fin (ℓ + 1) → Fin m → (Fin (ℓ * (m + 1)) → ℝ) := fun k i =>
          Fin.cases 0 (fun j : Fin ℓ => Pi.single (finProdFinEquiv (j, i.castSucc)) 1) k
        let priceVec : Fin (ℓ + 1) → (Fin (ℓ * (m + 1)) → ℝ) := fun k =>
          Fin.cases 0 (fun j : Fin ℓ => Pi.single (finProdFinEquiv (j, Fin.last m)) 1) k
        have hphi : ∀ k i p, phiVec k i ⬝ᵥ p = lotteryPhi p k i := by
          intro k i p
          cases k using Fin.cases with
          | zero => simp [phiVec, lotteryPhi]
          | succ j => simp [phiVec, lotteryPhi, single_dotProduct]
        have hprice : ∀ k p, priceVec k ⬝ᵥ p = lotteryPrice p k := by
          intro k p
          cases k using Fin.cases with
          | zero => simp [priceVec, lotteryPrice]
          | succ j => simp [priceVec, lotteryPrice, single_dotProduct]
        let utilVec : Fin (ℓ + 1) → (Fin (ℓ * (m + 1)) → ℝ) := fun k =>
          ∑ i, v i • phiVec k i - priceVec k
        have hutil : ∀ k p, utilVec k ⬝ᵥ p = lotteryUtility v p k := by
          intro k p
          simp only [utilVec, lotteryUtility, sub_dotProduct, sum_dotProduct, smul_dotProduct, hphi,
            hprice, smul_eq_mul]
        let H1 : Finset ((Fin (ℓ * (m + 1)) → ℝ) × ℝ) :=
          Finset.univ.image (fun kk : Fin (ℓ + 1) × Fin (ℓ + 1) => (utilVec kk.1 - utilVec kk.2, 0))
        let H2 : Finset ((Fin (ℓ * (m + 1)) → ℝ) × ℝ) :=
          Finset.univ.image (fun ji : Fin ℓ × Fin m => (phiVec ji.1.succ ji.2, z ji.2))
        refine ⟨(H1 ∪ H2).filter (fun h => h.1 ≠ 0), ?_, ?_, ?_⟩
        · calc ((H1 ∪ H2).filter (fun h => h.1 ≠ 0)).card ≤ (H1 ∪ H2).card := Finset.card_filter_le _ _
            _ ≤ H1.card + H2.card := Finset.card_union_le _ _
            _ ≤ (ℓ + 1) ^ 2 + m * ℓ := by
              apply add_le_add
              · refine (Finset.card_image_le).trans ?_
                simp [sq]
              · refine (Finset.card_image_le).trans ?_
                simp [mul_comm]
        · intro h hh
          exact (Finset.mem_filter.mp hh).2
        · intro σ
          by_cases hex : ∃ p0 ∈ unitDemandLotteryParams ℓ m,
              ∀ h ∈ (H1 ∪ H2).filter (fun h => h.1 ≠ 0), SignType.sign (h.1 ⬝ᵥ p0 - h.2) = σ h
          · obtain ⟨p0, -, hp0⟩ := hex
            refine ⟨priceVec (lotteryChoice tb v p0), -c (lotteryBundle tb v z p0), ?_⟩
            intro p _ hp
            have hsame : ∀ h ∈ H1 ∪ H2,
                SignType.sign (h.1 ⬝ᵥ p - h.2) = SignType.sign (h.1 ⬝ᵥ p0 - h.2) := by
              intro h hh
              by_cases h0 : h.1 = 0
              · simp [h0]
              · have hm : h ∈ (H1 ∪ H2).filter (fun h => h.1 ≠ 0) := Finset.mem_filter.mpr ⟨hh, h0⟩
                rw [hp h hm, hp0 h hm]
            have hle : ∀ k k', lotteryUtility v p k' ≤ lotteryUtility v p k ↔
                lotteryUtility v p0 k' ≤ lotteryUtility v p0 k := by
              intro k k'
              have hm : (utilVec k' - utilVec k, (0:ℝ)) ∈ H1 ∪ H2 :=
                Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(k', k), Finset.mem_univ _, rfl⟩)
              have := hsame _ hm
              simp only [sub_dotProduct, hutil, sub_zero] at this
              rw [← not_lt, ← not_lt, ← sub_pos, ← sign_eq_one_iff, this, sign_eq_one_iff, sub_pos]
            have hdem : lotteryDemand v p = lotteryDemand v p0 := by
              ext k
              simp only [lotteryDemand, Finset.mem_filter, Finset.mem_univ, true_and]
              exact forall_congr' (fun k' => hle k k')
            have hch : lotteryChoice tb v p = lotteryChoice tb v p0 := by
              simp only [lotteryChoice, hdem]
            have hbun : lotteryBundle tb v z p = lotteryBundle tb v z p0 := by
              ext i
              simp only [lotteryBundle, Finset.mem_filter, Finset.mem_univ, true_and, hch]
              generalize lotteryChoice tb v p0 = k0
              cases k0 using Fin.cases with
              | zero => simp [lotteryPhi]
              | succ j =>
                have hm : (phiVec j.succ i, z i) ∈ H1 ∪ H2 :=
                  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(j, i), Finset.mem_univ _, rfl⟩)
                have := hsame _ hm
                simp only [hphi] at this
                rw [← sub_pos, ← sign_eq_one_iff, this, sign_eq_one_iff, sub_pos]
            simp only [lotteryProfit, hch, hbun, hprice]
            ring
          · refine ⟨0, 0, ?_⟩
            intro p hpP hp
            exact absurd ⟨p, hpP, hp⟩ hex
