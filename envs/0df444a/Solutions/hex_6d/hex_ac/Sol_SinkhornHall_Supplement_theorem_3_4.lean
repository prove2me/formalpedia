-- Prove2me | solution 1 for SinkhornHall.Supplement.theorem_3_4
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:04:10.532589+00:00
-- url     : https://prove2.me/submissions/3095883c-9d15-43f4-ac21-9f42ac08b10b

import Mathlib
import Definitions.hex_14.hex_24.Def_SinkhornHall_Model
import Definitions.hex_db.hex_e9.Def_SinkhornHall_Analysis
import Definitions.hex_b8.hex_23.Def_SinkhornHall_Supplement_KL
import Definitions.hex_bd.hex_f7.Def_SinkhornHall_Supplement_Extreme

open Finset Filter Topology

open SinkhornHall
open SinkhornHall.Supplement

/-- **Theorem 3.4 (the marginal of the Sinkhorn limit).**
Hayashi–Hirai–Sakabe, arXiv:2204.07425v2, Theorem 3.4, p.13: "ρ* = p* (= N*1)", where `N*` is the
Sinkhorn limit (Theorem 2.10), `p* := N*1` (p.9) and `ρ*_i := (C_κ/R_κ) r_i` for `i ∈ I_κ` (3.7),
built from the extreme stable sets ordered as on p.12.

Setting of §2 and §3 (pp.4–5, p.8, p.10): `A` is a nonnegative `n × m` matrix with neither zero
rows nor zero columns, `r`, `c` are positive vectors, `R := Σ r_i`, `C := Σ c_j`; `R = C` is not
assumed. `S` is the family of stable sets of `G(A)`.

**Formalization Note.** The conclusion has two parts: the extreme stable sets admit the ordering of
p.12 (an `ExtremeChain` exists), and for every such ordering and every limit `N*` of `N_k`, the
row sums of `N*` are `ρ*`. The row set is nonempty (the paper's `[n]` for a positive integer
`n`, p.4). -/
theorem solution {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι]
    (A : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (hrow : ∀ i, ∃ j, 0 < A i j) (hcol : ∀ j, ∃ i, 0 < A i j) (hr : ∀ i, 0 < r i)
    (hc : ∀ j, 0 < c j) :
    Nonempty (ExtremeChain A r c) ∧
      ∀ (ch : ExtremeChain A r c) (Nstar : Matrix ι κ ℝ),
        Tendsto (sinkhornN A r c) atTop (𝓝 Nstar) →
          (fun i => ∑ j, Nstar i j) = ch.rhoStar := by
            have pieceA : ∀ (Nstar : Matrix ι κ ℝ), Tendsto (sinkhornN A r c) atTop (𝓝 Nstar) →
              ∃ (w : ι → ℝ) (v : κ → ℝ),
                (∀ i j, 0 ≤ Nstar i j) ∧ (∀ i j, ¬ 0 < A i j → Nstar i j = 0) ∧
                (∀ j, ∑ i, Nstar i j = c j) ∧ (∀ i, ∑ j, Nstar i j = w i * r i) ∧
                (∀ i, 0 < w i) ∧ (∀ i j, 0 < A i j → v j ≤ w i) ∧ (∀ i j, 0 < Nstar i j → v j = w i) := by
              intro Nstar hlim
              classical
              obtain ⟨j0, -⟩ := hrow (Classical.arbitrary ι)
              have : Nonempty κ := ⟨j0⟩
              let S : Matrix ι κ ℝ → Prop := fun B =>
                ∀ i j, (0 < A i j → 0 < B i j) ∧ (¬ 0 < A i j → B i j = 0)
              have S_nonneg : ∀ B, S B → ∀ i j, 0 ≤ B i j := by
                intro B hB i j
                by_cases h : 0 < A i j
                · exact ((hB i j).1 h).le
                · exact ((hB i j).2 h).ge
              have S_row : ∀ B, S B → ∀ i, 0 < ∑ j, B i j := by
                intro B hB i
                obtain ⟨j, hj⟩ := hrow i
                exact lt_of_lt_of_le ((hB i j).1 hj)
                  (Finset.single_le_sum (fun j _ => S_nonneg B hB i j) (Finset.mem_univ j))
              have S_col : ∀ B, S B → ∀ j, 0 < ∑ i, B i j := by
                intro B hB j
                obtain ⟨i, hi⟩ := hcol j
                exact lt_of_lt_of_le ((hB i j).1 hi)
                  (Finset.single_le_sum (fun i _ => S_nonneg B hB i j) (Finset.mem_univ i))
              have S_rowN : ∀ B, S B → S (rowNormMat r B) := by
                intro B hB i j
                have hp := S_row B hB i
                constructor
                · intro h; exact mul_pos (div_pos (hr i) hp) ((hB i j).1 h)
                · intro h; simp [rowNormMat, (hB i j).2 h]
              have S_colN : ∀ B, S B → S (colNormMat c B) := by
                intro B hB i j
                have hq := S_col B hB j
                constructor
                · intro h; exact mul_pos (div_pos (hc j) hq) ((hB i j).1 h)
                · intro h; simp [colNormMat, (hB i j).2 h]
              have SA : S A := by
                intro i j
                exact ⟨id, fun h => le_antisymm (not_lt.1 h) (hA i j)⟩
              have h0 : sinkhornN A r c 0 = colNormMat c A := rfl
              have hsucc : ∀ k, sinkhornN A r c (k+1) = colNormMat c (rowNormMat r (sinkhornN A r c k)) :=
                fun k => rfl
              have hS : ∀ k, S (sinkhornN A r c k) := by
                intro k
                induction k with
                | zero => rw [h0]; exact S_colN A SA
                | succ k ih => rw [hsucc]; exact S_colN _ (S_rowN _ ih)
              have colsum_colN : ∀ B, S B → ∀ j, ∑ i, colNormMat c B i j = c j := by
                intro B hB j
                have hq := S_col B hB j
                simp only [colNormMat]
                rw [← Finset.mul_sum]
                field_simp
              have hcolsum : ∀ k j, ∑ i, sinkhornN A r c k i j = c j := by
                intro k j
                cases k with
                | zero => rw [h0]; exact colsum_colN A SA j
                | succ k => rw [hsucc]; exact colsum_colN _ (S_rowN _ (hS k)) j
              have hNnn : ∀ k i j, 0 ≤ sinkhornN A r c k i j := fun k => S_nonneg _ (hS k)
              set R := ∑ i, r i with hR
              set C := ∑ j, c j with hC
              have hRpos : 0 < R := Finset.sum_pos (fun i _ => hr i) Finset.univ_nonempty
              have hCpos : 0 < C := Finset.sum_pos (fun j _ => hc j) Finset.univ_nonempty
              have hNle : ∀ k i j, sinkhornN A r c k i j ≤ c j := by
                intro k i j
                rw [← hcolsum k j]
                exact Finset.single_le_sum (fun i _ => hNnn k i j) (Finset.mem_univ i)
              have hple : ∀ k i, ∑ j, sinkhornN A r c k i j ≤ C :=
                fun k i => Finset.sum_le_sum (fun j _ => hNle k i j)
              have hppos : ∀ k i, 0 < ∑ j, sinkhornN A r c k i j := fun k => S_row _ (hS k)
              have hMrow : ∀ k i, ∑ j, rowNormMat r (sinkhornN A r c k) i j = r i := by
                intro k i
                simp only [rowNormMat]; rw [← Finset.mul_sum]; field_simp [(hppos k i).ne']
              have hMnn : ∀ k i j, 0 ≤ rowNormMat r (sinkhornN A r c k) i j :=
                fun k => S_nonneg _ (S_rowN _ (hS k))
              have hMle : ∀ k i j, rowNormMat r (sinkhornN A r c k) i j ≤ r i := by
                intro k i j; rw [← hMrow k i]
                exact Finset.single_le_sum (fun j _ => hMnn k i j) (Finset.mem_univ j)
              have hqle : ∀ k j, ∑ i, rowNormMat r (sinkhornN A r c k) i j ≤ R :=
                fun k j => Finset.sum_le_sum (fun i _ => hMle k i j)
              have hqpos : ∀ k j, 0 < ∑ i, rowNormMat r (sinkhornN A r c k) i j :=
                fun k => S_col _ (S_rowN _ (hS k))
              set cmin := Finset.univ.inf' Finset.univ_nonempty c with hcmin
              set rmin := Finset.univ.inf' Finset.univ_nonempty r with hrmin
              have hcmin_le : ∀ j, cmin ≤ c j := fun j => Finset.inf'_le _ (Finset.mem_univ j)
              have hrmin_le : ∀ i, rmin ≤ r i := fun i => Finset.inf'_le _ (Finset.mem_univ i)
              have hcmin_pos : 0 < cmin := by
                obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty c
                rw [hcmin, hj]; exact hc j
              have hrmin_pos : 0 < rmin := by
                obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty r
                rw [hrmin, hi]; exact hr i
              have hplow : ∀ k i, cmin / R * r i ≤ ∑ j, sinkhornN A r c (k+1) i j := by
                intro k i
                rw [← hMrow k i, Finset.mul_sum, hsucc]
                apply Finset.sum_le_sum
                intro j _
                simp only [colNormMat]
                apply mul_le_mul_of_nonneg_right _ (hMnn k i j)
                exact div_le_div₀ (hc j).le (hcmin_le j) (hqpos k j) (hqle k j)
              have hqlow : ∀ k j, rmin / C * c j ≤ ∑ i, rowNormMat r (sinkhornN A r c k) i j := by
                intro k j
                rw [← hcolsum k j, Finset.mul_sum]
                apply Finset.sum_le_sum
                intro i _
                simp only [rowNormMat]
                apply mul_le_mul_of_nonneg_right _ (hNnn k i j)
                exact div_le_div₀ (hr i).le (hrmin_le i) (hppos k i) (hple k i)
              have hE : ∀ i j, Tendsto (fun k => sinkhornN A r c k i j) atTop (𝓝 (Nstar i j)) := by
                intro i j
                exact tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hlim i) j
              set P : ι → ℝ := fun i => ∑ j, Nstar i j with hPdef
              have hP : ∀ i, Tendsto (fun k => ∑ j, sinkhornN A r c k i j) atTop (𝓝 (P i)) :=
                fun i => tendsto_finsetSum _ (fun j _ => hE i j)
              have hPlow : ∀ i, cmin / R * r i ≤ P i := fun i =>
                ge_of_tendsto' ((hP i).comp (tendsto_add_atTop_nat 1)) (fun k => hplow k i)
              have hPpos : ∀ i, 0 < P i := fun i =>
                lt_of_lt_of_le (by have := hr i; positivity) (hPlow i)
              have hMlim : ∀ i j, Tendsto (fun k => rowNormMat r (sinkhornN A r c k) i j) atTop
                  (𝓝 (r i / P i * Nstar i j)) :=
                fun i j => ((tendsto_const_nhds.div (hP i) (hPpos i).ne').mul (hE i j))
              set Q : κ → ℝ := fun j => ∑ i, r i / P i * Nstar i j with hQdef
              have hQ : ∀ j, Tendsto (fun k => ∑ i, rowNormMat r (sinkhornN A r c k) i j) atTop (𝓝 (Q j)) :=
                fun j => tendsto_finsetSum _ (fun i _ => hMlim i j)
              have hQpos : ∀ j, 0 < Q j := fun j =>
                lt_of_lt_of_le (by have := hc j; positivity) (ge_of_tendsto' (hQ j) (fun k => hqlow k j))
              have hstep : ∀ k i j, sinkhornN A r c (k+1) i j =
                  ((c j / ∑ i', rowNormMat r (sinkhornN A r c k) i' j) *
                    (r i / ∑ j', sinkhornN A r c k i j')) * sinkhornN A r c k i j := by
                intro k i j
                rw [hsucc]
                simp only [colNormMat]
                conv_lhs => rw [show rowNormMat r (sinkhornN A r c k) i j =
                  (r i / ∑ j', sinkhornN A r c k i j') * sinkhornN A r c k i j from rfl]
                ring
              have hlam : ∀ i j, Tendsto (fun k => (c j / ∑ i', rowNormMat r (sinkhornN A r c k) i' j) *
                    (r i / ∑ j', sinkhornN A r c k i j')) atTop (𝓝 (c j / Q j * (r i / P i))) :=
                fun i j => (tendsto_const_nhds.div (hQ j) (hQpos j).ne').mul
                  (tendsto_const_nhds.div (hP i) (hPpos i).ne')
              have key : ∀ i j, 0 < Nstar i j → c j / Q j * (r i / P i) = 1 := by
                intro i j h
                have h1 : Tendsto (fun k => sinkhornN A r c (k+1) i j) atTop (𝓝 (Nstar i j)) :=
                  (hE i j).comp (tendsto_add_atTop_nat 1)
                have h2 : Tendsto (fun k => sinkhornN A r c (k+1) i j) atTop
                    (𝓝 (c j / Q j * (r i / P i) * Nstar i j)) := by
                  have : (fun k => sinkhornN A r c (k+1) i j) = fun k =>
                      ((c j / ∑ i', rowNormMat r (sinkhornN A r c k) i' j) *
                        (r i / ∑ j', sinkhornN A r c k i j')) * sinkhornN A r c k i j :=
                    funext fun k => hstep k i j
                  rw [this]
                  exact (hlam i j).mul (hE i j)
                have := tendsto_nhds_unique h1 h2
                exact (mul_eq_right₀ h.ne').1 this.symm
              refine ⟨fun i => P i / r i, fun j => c j / Q j, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · intro i j
                exact ge_of_tendsto' (hE i j) (fun k => hNnn k i j)
              · intro i j h
                have hf : (fun k => sinkhornN A r c k i j) = fun _ => 0 :=
                  funext fun k => ((hS k) i j).2 h
                have h2 := hE i j
                rw [hf] at h2
                exact tendsto_nhds_unique h2 tendsto_const_nhds
              · intro j
                have h2 : Tendsto (fun k => ∑ i, sinkhornN A r c k i j) atTop (𝓝 (∑ i, Nstar i j)) :=
                  tendsto_finsetSum _ (fun i _ => hE i j)
                have hf : (fun k => ∑ i, sinkhornN A r c k i j) = fun _ => c j :=
                  funext fun k => hcolsum k j
                rw [hf] at h2
                exact tendsto_nhds_unique h2 tendsto_const_nhds
              · intro i
                show P i = P i / r i * r i
                rw [div_mul_cancel₀ _ (hr i).ne']
              · intro i
                exact div_pos (hPpos i) (hr i)
              · intro i j hij
                by_contra hlt
                push_neg at hlt
                have hL1 : 1 < c j / Q j * (r i / P i) := by
                  have : c j / Q j * (r i / P i) = (c j / Q j) / (P i / r i) := by
                    have := (hr i).ne'; have := (hPpos i).ne'; field_simp
                  rw [this]
                  exact (one_lt_div (div_pos (hPpos i) (hr i))).2 hlt
                obtain ⟨K, hK⟩ := eventually_atTop.1 ((hlam i j).eventually (lt_mem_nhds hL1))
                have mono : ∀ k, K ≤ k → sinkhornN A r c K i j ≤ sinkhornN A r c k i j := by
                  intro k hk
                  induction k, hk using Nat.le_induction with
                  | base => exact le_rfl
                  | succ k hk ih =>
                    rw [hstep k i j]
                    exact ih.trans (le_mul_of_one_le_left (hNnn k i j) (hK k hk).le)
                have hpos : 0 < Nstar i j :=
                  lt_of_lt_of_le ((hS K i j).1 hij) (ge_of_tendsto (hE i j)
                    (eventually_atTop.2 ⟨K, fun k hk => mono k hk⟩))
                have := key i j hpos
                linarith
              · intro i j h
                have h1 := key i j h
                rw [div_mul_div_comm, div_eq_one_iff_eq (mul_pos (hQpos j) (hPpos i)).ne'] at h1
                show c j / Q j = P i / r i
                rw [div_eq_div_iff (hQpos j).ne' (hr i).ne']
                linear_combination h1
            have pieceB : ∃ (N : Matrix ι κ ℝ) (w : ι → ℝ) (v : κ → ℝ),
                (∀ i j, 0 ≤ N i j) ∧ (∀ i j, ¬ 0 < A i j → N i j = 0) ∧
                (∀ j, ∑ i, N i j = c j) ∧ (∀ i, ∑ j, N i j = w i * r i) ∧
                (∀ i, 0 < w i) ∧ (∀ i j, 0 < A i j → v j ≤ w i) ∧ (∀ i j, 0 < N i j → v j = w i) := by
              classical
              let S : Set (Matrix ι κ ℝ) := {N | (∀ i j, 0 ≤ N i j) ∧ (∀ i j, ¬ 0 < A i j → N i j = 0) ∧
                ∀ j, ∑ i, N i j = c j}
              have hSsub : S ⊆ Set.pi Set.univ (fun _ : ι => Set.pi Set.univ (fun j : κ => Set.Icc 0 (c j))) := by
                intro N hN i _ j _
                refine ⟨hN.1 i j, ?_⟩
                rw [← hN.2.2 j]
                exact Finset.single_le_sum (f := fun i' => N i' j) (fun i' _ => hN.1 i' j) (Finset.mem_univ i)
              have hScl : IsClosed S := by
                have e1 : IsClosed {N : Matrix ι κ ℝ | ∀ i j, 0 ≤ N i j} := by
                  simp only [Set.setOf_forall]
                  exact isClosed_iInter fun i => isClosed_iInter fun j =>
                    isClosed_le continuous_const ((continuous_apply j).comp (continuous_apply i))
                have e2 : IsClosed {N : Matrix ι κ ℝ | ∀ i j, ¬ 0 < A i j → N i j = 0} := by
                  simp only [Set.setOf_forall]
                  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
                    isClosed_eq ((continuous_apply j).comp (continuous_apply i)) continuous_const
                have e3 : IsClosed {N : Matrix ι κ ℝ | ∀ j, ∑ i, N i j = c j} := by
                  simp only [Set.setOf_forall]
                  exact isClosed_iInter fun j =>
                    isClosed_eq (continuous_finset_sum _ fun i _ => (continuous_apply j).comp (continuous_apply i))
                      continuous_const
                have : S = {N : Matrix ι κ ℝ | ∀ i j, 0 ≤ N i j} ∩
                    ({N : Matrix ι κ ℝ | ∀ i j, ¬ 0 < A i j → N i j = 0} ∩
                      {N : Matrix ι κ ℝ | ∀ j, ∑ i, N i j = c j}) := rfl
                rw [this]; exact e1.inter (e2.inter e3)
              have hScpt : IsCompact S :=
                IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ => isCompact_univ_pi fun j => isCompact_Icc)
                  hScl hSsub
              have hcolpos : ∀ j, 0 < ∑ i, A i j := by
                intro j
                obtain ⟨i, hi⟩ := hcol j
                exact lt_of_lt_of_le hi (Finset.single_le_sum (f := fun i' => A i' j) (fun i' _ => hA i' j)
                  (Finset.mem_univ i))
              have hSne : S.Nonempty := by
                refine ⟨fun i j => c j / (∑ i', A i' j) * A i j, ?_, ?_, ?_⟩
                · intro i j
                  exact mul_nonneg (div_nonneg (hc j).le (hcolpos j).le) (hA i j)
                · intro i j h
                  have : A i j = 0 := le_antisymm (not_lt.mp h) (hA i j)
                  simp [this]
                · intro j
                  rw [← Finset.mul_sum]
                  field_simp [(hcolpos j).ne']
              let Φ : Matrix ι κ ℝ → ℝ := fun N => ∑ i, (∑ j, N i j) ^ 2 / r i
              have hΦc : Continuous Φ := by
                apply continuous_finset_sum
                intro i _
                exact ((continuous_finset_sum _ fun j _ =>
                  (continuous_apply j).comp (continuous_apply i)).pow 2).div_const _
              obtain ⟨N, hNS, hNmin⟩ := hScpt.exists_isMinOn hSne hΦc.continuousOn
              obtain ⟨hN0, hNA, hNc⟩ := hNS
              let w : ι → ℝ := fun i => (∑ j, N i j) / r i
              have hNr : ∀ i, ∑ j, N i j = w i * r i := by
                intro i; simp only [w]; field_simp [(hr i).ne']
              have hne : ∀ j, (univ.filter (fun i => 0 < A i j)).Nonempty := by
                intro j; obtain ⟨i, hi⟩ := hcol j; exact ⟨i, by simp [hi]⟩
              let v : κ → ℝ := fun j => (univ.filter (fun i => 0 < A i j)).inf' (hne j) w
              have hv1 : ∀ i j, 0 < A i j → v j ≤ w i := by
                intro i j h
                exact Finset.inf'_le _ (by simp [h])
              -- key perturbation lemma
              have hpert : ∀ i i' j, 0 < N i j → 0 < A i' j → w i ≤ w i' := by
                intro i i' j hij hi'j
                by_contra hlt
                push_neg at hlt
                have hii : i ≠ i' := by intro h; subst h; exact lt_irrefl _ hlt
                set K : ℝ := 1 / r i + 1 / r i' with hK
                have hKpos : 0 < K := by
                  have := hr i; have := hr i'; positivity
                set ε : ℝ := min (N i j) ((w i - w i') / K) with hε
                have hεpos : 0 < ε := lt_min hij (div_pos (by linarith) hKpos)
                have hεle1 : ε ≤ N i j := min_le_left _ _
                have hεle2 : ε * K ≤ w i - w i' := by
                  have := min_le_right (N i j) ((w i - w i') / K)
                  rw [← hε] at this
                  calc ε * K ≤ (w i - w i') / K * K := mul_le_mul_of_nonneg_right this hKpos.le
                    _ = w i - w i' := by field_simp
                let N' : Matrix ι κ ℝ := fun a b => N a b + (if b = j then (if a = i' then ε else 0) else 0)
                  - (if b = j then (if a = i then ε else 0) else 0)
                have hN'S : N' ∈ S := by
                  refine ⟨?_, ?_, ?_⟩
                  · intro a b
                    simp only [N']
                    by_cases hb : b = j
                    · subst hb
                      by_cases ha : a = i
                      · subst ha; simp [hii]; linarith
                      · simp [ha]; split_ifs <;> linarith [hN0 a b]
                    · simp [hb, hN0 a b]
                  · intro a b hab
                    simp only [N']
                    by_cases hb : b = j
                    · subst hb
                      have ha1 : a ≠ i' := by rintro rfl; exact hab hi'j
                      have ha2 : a ≠ i := by
                        rintro rfl; rw [hNA a b hab] at hij; exact lt_irrefl _ hij
                      simp [ha1, ha2, hNA a b hab]
                    · simp [hb, hNA a b hab]
                  · intro b
                    simp only [N']
                    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hNc b]
                    by_cases hb : b = j
                    · subst hb; simp
                    · simp [hb]
                have hrow' : ∀ a, ∑ b, N' a b = (∑ b, N a b) + (if a = i' then ε else 0)
                    - (if a = i then ε else 0) := by
                  intro a
                  simp only [N']
                  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
                  simp
                have hle : Φ N ≤ Φ N' := hNmin hN'S
                simp only [Φ] at hle
                have hdiff : ∑ a, (∑ b, N' a b) ^ 2 / r a - ∑ a, (∑ b, N a b) ^ 2 / r a
                    = ((w i' * r i' + ε) ^ 2 - (w i' * r i') ^ 2) / r i'
                      + ((w i * r i - ε) ^ 2 - (w i * r i) ^ 2) / r i := by
                  rw [← Finset.sum_sub_distrib]
                  have : ∀ a, (∑ b, N' a b) ^ 2 / r a - (∑ b, N a b) ^ 2 / r a =
                      (if a = i' then ((w i' * r i' + ε) ^ 2 - (w i' * r i') ^ 2) / r i' else 0)
                      + (if a = i then ((w i * r i - ε) ^ 2 - (w i * r i) ^ 2) / r i else 0) := by
                    intro a
                    rw [hrow' a, hNr a]
                    by_cases ha : a = i
                    · subst ha; simp [hii]; ring
                    · by_cases ha' : a = i'
                      · subst ha'; simp [ha]; ring
                      · simp [ha, ha']
                  rw [Finset.sum_congr rfl (fun a _ => this a), Finset.sum_add_distrib]
                  simp
                have hneg : ((w i' * r i' + ε) ^ 2 - (w i' * r i') ^ 2) / r i'
                      + ((w i * r i - ε) ^ 2 - (w i * r i) ^ 2) / r i < 0 := by
                  have e : ((w i' * r i' + ε) ^ 2 - (w i' * r i') ^ 2) / r i'
                      + ((w i * r i - ε) ^ 2 - (w i * r i) ^ 2) / r i
                      = ε * (2 * (w i' - w i) + ε * K) := by
                    rw [hK]; field_simp [(hr i).ne', (hr i').ne']; ring
                  rw [e]
                  apply mul_neg_of_pos_of_neg hεpos
                  linarith
                linarith
              have hv2 : ∀ i j, 0 < N i j → v j = w i := by
                intro i j h
                have hAij : 0 < A i j := by
                  by_contra hn; rw [hNA i j hn] at h; exact lt_irrefl _ h
                refine le_antisymm (hv1 i j hAij) ?_
                apply Finset.le_inf'
                intro i' hi'
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi'
                exact hpert i i' j h hi'
              have hw : ∀ i, 0 < w i := by
                intro i
                obtain ⟨j, hj⟩ := hrow i
                have hcj : 0 < ∑ i', N i' j := by rw [hNc j]; exact hc j
                obtain ⟨i', _, hi'⟩ := Finset.exists_lt_of_sum_lt (s := univ) (f := fun _ => (0:ℝ))
                  (g := fun i' => N i' j) (by simpa using hcj)
                have hpi' : 0 < ∑ b, N i' b :=
                  lt_of_lt_of_le hi' (Finset.single_le_sum (f := fun b => N i' b) (fun b _ => hN0 i' b)
                    (Finset.mem_univ j))
                have hwi' : 0 < w i' := div_pos hpi' (hr i')
                have := hv2 i' j hi'
                have := hv1 i j hj
                linarith
              exact ⟨N, w, v, hN0, hNA, hNc, hNr, hw, hv1, hv2⟩
            have pieceC1 : ∀ (N : Matrix ι κ ℝ) (w : ι → ℝ) (v : κ → ℝ)
              (hN0 : ∀ i j, 0 ≤ N i j) (hNA : ∀ i j, ¬ 0 < A i j → N i j = 0)
              (hNc : ∀ j, ∑ i, N i j = c j) (hNr : ∀ i, ∑ j, N i j = w i * r i)
              (hw : ∀ i, 0 < w i) (hv1 : ∀ i j, 0 < A i j → v j ≤ w i)
              (hv2 : ∀ i j, 0 < N i j → v j = w i),
              ∀ (X : Finset ι) (Y : Finset κ), IsExtremeStable A r c X Y ↔
                ∃ t ∈ insert (0:ℝ) (univ.image w), X = univ.filter (fun i => w i ≤ t) ∧
                  Y = univ.filter (fun j => t < v j) := by
              intro N w v hN0 hNA hNc hNr hw hv1 hv2
              classical
              have rowpos : ∀ i, ∃ j, 0 < N i j := by
                intro i
                by_contra h
                push Not at h
                have h1 := Finset.sum_nonpos (fun j (_ : j ∈ (univ : Finset κ)) => h j)
                rw [hNr i] at h1
                nlinarith [hw i, hr i, mul_pos (hw i) (hr i)]
              have colpos : ∀ j, ∃ i, 0 < N i j := by
                intro j
                by_contra h
                push Not at h
                have h1 := Finset.sum_nonpos (fun i (_ : i ∈ (univ : Finset ι)) => h i)
                rw [hNc j] at h1
                linarith [hc j]
              have NposA : ∀ i j, 0 < N i j → 0 < A i j := by
                intro i j h; by_contra h'; rw [hNA i j h'] at h; exact lt_irrefl _ h
              have vrange : ∀ j, ∃ i, v j = w i := by
                intro j; obtain ⟨i, hi⟩ := colpos j; exact ⟨i, hv2 i j hi⟩
              have vpos : ∀ j, 0 < v j := by
                intro j; obtain ⟨i, hi⟩ := vrange j; rw [hi]; exact hw i
              -- value expression
              have hExpr : ∀ (ω : ℝ) (X' : Finset ι) (Y' : Finset κ),
                  ω * ∑ i ∈ X', r i + ∑ j ∈ Y', c j =
                    ∑ i, ∑ j, N i j * ((if i ∈ X' then ω / w i else 0) + (if j ∈ Y' then 1 else 0)) := by
                intro ω X' Y'
                simp only [mul_add, Finset.sum_add_distrib]
                congr 1
                · have : ∀ i, ∑ j, N i j * (if i ∈ X' then ω / w i else 0) =
                      if i ∈ X' then ω * r i else 0 := by
                    intro i
                    rw [← Finset.sum_mul, hNr i]
                    split_ifs
                    · field_simp [(hw i).ne']
                    · ring
                  rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_ite_mem, Finset.univ_inter,
                    Finset.mul_sum]
                · rw [Finset.sum_comm]
                  have : ∀ j, ∑ i, N i j * (if j ∈ Y' then (1:ℝ) else 0) = if j ∈ Y' then c j else 0 := by
                    intro j
                    rw [← Finset.sum_mul, hNc j]
                    split_ifs <;> ring
                  rw [Finset.sum_congr rfl (fun j _ => this j), Finset.sum_ite_mem, Finset.univ_inter]
              obtain ⟨B, hB⟩ : ∃ B : ℝ → ℝ, ∀ ω, B ω = ∑ i, ∑ j, N i j * max (ω / w i) 1 :=
                ⟨_, fun _ => rfl⟩
              -- V1 : bound for stable sets
              have hV1 : ∀ (ω : ℝ) (X' : Finset ι) (Y' : Finset κ), 0 < ω → SinkhornHall.IsStable A X' Y' →
                  ω * ∑ i ∈ X', r i + ∑ j ∈ Y', c j ≤ B ω := by
                intro ω X' Y' hω hst
                rw [hExpr, hB]
                apply Finset.sum_le_sum; intro i _
                apply Finset.sum_le_sum; intro j _
                by_cases hij : i ∈ X' ∧ j ∈ Y'
                · rw [hNA i j (hst i hij.1 j hij.2)]; simp
                · apply mul_le_mul_of_nonneg_left _ (hN0 i j)
                  have h1 : (0:ℝ) ≤ ω / w i := div_nonneg hω.le (hw i).le
                  split_ifs with h2 h3 h3
                  · exact absurd ⟨h2, h3⟩ hij
                  · simp
                  · simp
                  · simp
              -- V2 : equality case
              have hV2 : ∀ (ω : ℝ) (X' : Finset ι) (Y' : Finset κ), 0 < ω → SinkhornHall.IsStable A X' Y' →
                  ω * ∑ i ∈ X', r i + ∑ j ∈ Y', c j = B ω → ∀ i j, 0 < N i j →
                  (if i ∈ X' then ω / w i else 0) + (if j ∈ Y' then 1 else 0) = max (ω / w i) 1 := by
                intro ω X' Y' hω hst heq i j hN
                have hle : ∀ i j, N i j * ((if i ∈ X' then ω / w i else 0) + (if j ∈ Y' then 1 else 0)) ≤
                    N i j * max (ω / w i) 1 := by
                  intro i j
                  by_cases hij : i ∈ X' ∧ j ∈ Y'
                  · rw [hNA i j (hst i hij.1 j hij.2)]; simp
                  · apply mul_le_mul_of_nonneg_left _ (hN0 i j)
                    have h1 : (0:ℝ) ≤ ω / w i := div_nonneg hω.le (hw i).le
                    split_ifs with h2 h3 h3
                    · exact absurd ⟨h2, h3⟩ hij
                    · simp
                    · simp
                    · simp
                rw [hExpr, hB] at heq
                have h0 : ∑ i, ∑ j, (N i j * max (ω / w i) 1 -
                    N i j * ((if i ∈ X' then ω / w i else 0) + (if j ∈ Y' then 1 else 0))) = 0 := by
                  simp only [Finset.sum_sub_distrib]; linarith
                rw [Finset.sum_eq_zero_iff_of_nonneg] at h0
                · have h0' := h0 i (mem_univ _)
                  rw [Finset.sum_eq_zero_iff_of_nonneg] at h0'
                  · have := h0' j (mem_univ _)
                    have h3 : N i j * (max (ω / w i) 1 -
                      ((if i ∈ X' then ω / w i else 0) + (if j ∈ Y' then 1 else 0))) = 0 := by
                      rw [mul_sub]; exact this
                    rcases mul_eq_zero.mp h3 with h4 | h4
                    · linarith
                    · linarith
                  · intro j _; linarith [hle i j]
                · intro i _
                  apply Finset.sum_nonneg; intro j _; linarith [hle i j]
              obtain ⟨Gx, hGx⟩ : ∃ G : ℝ → Finset ι, ∀ t, G t = univ.filter (fun i => w i ≤ t) :=
                ⟨_, fun _ => rfl⟩
              obtain ⟨Gy, hGy⟩ : ∃ G : ℝ → Finset κ, ∀ t, G t = univ.filter (fun j => t < v j) :=
                ⟨_, fun _ => rfl⟩
              have memGx : ∀ t i, i ∈ Gx t ↔ w i ≤ t := by intro t i; rw [hGx]; simp
              have memGy : ∀ t j, j ∈ Gy t ↔ t < v j := by intro t j; rw [hGy]; simp
              have Gstab : ∀ t, SinkhornHall.IsStable A (Gx t) (Gy t) := by
                intro t i hi j hj hA'
                rw [memGx] at hi; rw [memGy] at hj
                linarith [hv1 i j hA']
              have hV3 : ∀ (ω t : ℝ), 0 < ω → (∀ i, w i ≤ t → w i ≤ ω) → (∀ i, t < w i → ω ≤ w i) →
                  ω * ∑ i ∈ Gx t, r i + ∑ j ∈ Gy t, c j = B ω := by
                intro ω t hω h1 h2
                rw [hExpr, hB]
                apply Finset.sum_congr rfl; intro i _
                apply Finset.sum_congr rfl; intro j _
                rcases (hN0 i j).lt_or_eq with hN | hN
                · congr 1
                  have hvw := hv2 i j hN
                  by_cases hi : w i ≤ t
                  · have hj : ¬ j ∈ Gy t := by rw [memGy]; linarith
                    rw [if_pos ((memGx t i).2 hi), if_neg hj, add_zero]
                    have : 1 ≤ ω / w i := by rw [le_div_iff₀ (hw i)]; linarith [h1 i hi]
                    exact (max_eq_left this).symm
                  · push Not at hi
                    have hj : j ∈ Gy t := by rw [memGy]; linarith
                    have hi' : ¬ i ∈ Gx t := by rw [memGx]; linarith
                    rw [if_neg hi', if_pos hj, zero_add]
                    have : ω / w i ≤ 1 := by rw [div_le_iff₀ (hw i)]; linarith [h2 i hi]
                    exact (max_eq_right this).symm
                · rw [← hN]; simp
              -- uniqueness
              have hU : ∀ (ω t : ℝ) (X' : Finset ι) (Y' : Finset κ), 0 < ω → (∀ i, w i ≠ ω) →
                  (∀ i, w i ≤ t ↔ w i < ω) → SinkhornHall.IsStable A X' Y' →
                  ω * ∑ i ∈ X', r i + ∑ j ∈ Y', c j = B ω → X' = Gx t ∧ Y' = Gy t := by
                intro ω t X' Y' hω hne hiff hst heq
                have hrowX : ∀ i, i ∈ X' ↔ w i < ω := by
                  intro i
                  obtain ⟨j, hj⟩ := rowpos i
                  have key := hV2 ω X' Y' hω hst heq i j hj
                  rcases lt_or_gt_of_ne (hne i) with hlt | hgt
                  · simp only [hlt, iff_true]
                    by_contra hX
                    rw [if_neg hX] at key
                    have h1 : 1 < ω / w i := by rw [lt_div_iff₀ (hw i)]; linarith
                    rw [max_eq_left h1.le] at key
                    split_ifs at key <;> linarith
                  · have hn : ¬ w i < ω := by linarith
                    simp only [hn, iff_false]
                    intro hX
                    have hY : j ∉ Y' := fun hY => hst i hX j hY (NposA i j hj)
                    rw [if_pos hX, if_neg hY, add_zero] at key
                    have h1 : ω / w i < 1 := by rw [div_lt_iff₀ (hw i)]; linarith
                    rw [max_eq_right h1.le] at key
                    linarith
                refine ⟨?_, ?_⟩
                · ext i; rw [hrowX, memGx, hiff]
                · ext j
                  rw [memGy]
                  obtain ⟨i, hi⟩ := colpos j
                  have hvw := hv2 i j hi
                  rw [hvw]
                  have key := hV2 ω X' Y' hω hst heq i j hi
                  rcases lt_or_gt_of_ne (hne i) with hlt | hgt
                  · have hX : i ∈ X' := (hrowX i).2 hlt
                    have hY : j ∉ Y' := fun hY => hst i hX j hY (NposA i j hi)
                    have : w i ≤ t := (hiff i).2 hlt
                    simp only [hY, false_iff, not_lt]; exact this
                  · have hX : i ∉ X' := fun h => by linarith [(hrowX i).1 h]
                    have ht : t < w i := by
                      by_contra h; push Not at h; linarith [(hiff i).1 h]
                    simp only [ht, iff_true]
                    rw [if_neg hX, zero_add] at key
                    have h1 : ω / w i < 1 := by rw [div_lt_iff₀ (hw i)]; linarith
                    rw [max_eq_right h1.le] at key
                    by_contra hY; rw [if_neg hY] at key; linarith
              -- gap
              have hGap : ∀ t, 0 ≤ t → ∃ ω, t < ω ∧ (∀ i, w i ≤ t ↔ w i < ω) ∧ (∀ i, w i ≠ ω) := by
                intro t ht
                by_cases h : ∃ i, t < w i
                · have hne : ((univ.filter (fun i => t < w i)).image w).Nonempty := by
                    obtain ⟨i, hi⟩ := h; exact ⟨w i, mem_image.2 ⟨i, by simp [hi], rfl⟩⟩
                  set m := ((univ.filter (fun i => t < w i)).image w).min' hne with hm
                  have hmS : m ∈ (univ.filter (fun i => t < w i)).image w := min'_mem _ _
                  have htm : t < m := by
                    obtain ⟨i, hi, hi'⟩ := mem_image.1 hmS; simp at hi; rw [← hi']; exact hi
                  have hmle : ∀ i, t < w i → m ≤ w i := fun i hi =>
                    min'_le _ _ (mem_image.2 ⟨i, by simp [hi], rfl⟩)
                  refine ⟨(t + m) / 2, by linarith, ?_, ?_⟩
                  · intro i; constructor
                    · intro h1; linarith
                    · intro h1; by_contra h2; push Not at h2; linarith [hmle i h2]
                  · intro i h1
                    by_cases h2 : t < w i
                    · linarith [hmle i h2]
                    · push Not at h2; linarith
                · push Not at h
                  refine ⟨t + 1, by linarith, fun i => ⟨fun _ => by linarith [h i], fun _ => h i⟩,
                    fun i h1 => by linarith [h i]⟩
              set W0 := insert (0:ℝ) (univ.image w) with hW0
              have hW0nn : ∀ t ∈ W0, 0 ≤ t := by
                intro t ht; rw [hW0, mem_insert, mem_image] at ht
                rcases ht with h | ⟨i, _, hi⟩
                · rw [h]
                · rw [← hi]; exact (hw i).le
              have hMaxT : ∀ ω, 0 < ω → ∃ t ∈ W0, (∀ i, w i ≤ t → w i ≤ ω) ∧ (∀ i, t < w i → ω ≤ w i) := by
                intro ω hω
                have hne : (W0.filter (fun x => x < ω)).Nonempty := ⟨0, by simp [hW0, hω]⟩
                set t := (W0.filter (fun x => x < ω)).max' hne
                have htm : t ∈ W0.filter (fun x => x < ω) := max'_mem _ _
                rw [mem_filter] at htm
                refine ⟨t, htm.1, fun i hi => by linarith [htm.2], fun i hi => ?_⟩
                by_contra h; push Not at h
                have : w i ≤ t := le_max' _ _ (by simp [hW0, h])
                linarith
              have hrnn : ∀ X' : Finset ι, 0 ≤ ∑ i ∈ X', r i := fun X' => sum_nonneg (fun i _ => (hr i).le)
              have hcnn : ∀ Y' : Finset κ, 0 ≤ ∑ j ∈ Y', c j := fun Y' => sum_nonneg (fun j _ => (hc j).le)
              have hrle : ∀ X' : Finset ι, ∑ i ∈ X', r i ≤ ∑ i, r i := fun X' =>
                sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => (hr i).le)
              have hcle : ∀ Y' : Finset κ, ∑ j ∈ Y', c j ≤ ∑ j, c j := fun Y' =>
                sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => (hc j).le)
              -- G(t) is extreme
              have hGext : ∀ t ∈ W0, IsExtremeStable A r c (Gx t) (Gy t) := by
                intro t ht
                obtain ⟨ω, htω, hiff, hne⟩ := hGap t (hW0nn t ht)
                have hω : 0 < ω := by linarith [hW0nn t ht]
                set g : ℝ × ℝ := (∑ i ∈ Gx t, r i, ∑ j ∈ Gy t, c j) with hg
                have hM : ω * g.1 + g.2 = B ω := by
                  refine hV3 ω t hω (fun i hi => le_of_lt ((hiff i).1 hi)) (fun i hi => ?_)
                  by_contra h; push Not at h
                  have := (hiff i).2 h; linarith
                let T : Set (ℝ × ℝ) := {z | ω * z.1 + z.2 < B ω ∨ z = g}
                have hTconv : Convex ℝ T := by
                  intro x hx y hy a b ha hb hab
                  rcases ha.lt_or_eq with ha' | ha'
                  · rcases hb.lt_or_eq with hb' | hb'
                    · have Fx : ω * x.1 + x.2 ≤ B ω := by
                        rcases hx with h | h
                        · exact h.le
                        · rw [h]; exact hM.le
                      have Fy : ω * y.1 + y.2 ≤ B ω := by
                        rcases hy with h | h
                        · exact h.le
                        · rw [h]; exact hM.le
                      have hF : ω * (a • x + b • y).1 + (a • x + b • y).2 =
                          a * (ω * x.1 + x.2) + b * (ω * y.1 + y.2) := by
                        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
                      by_cases hxg : x = g
                      · by_cases hyg : y = g
                        · right; rw [hxg, hyg, ← add_smul, hab, one_smul]
                        · left
                          have : ω * y.1 + y.2 < B ω := by
                            rcases hy with h | h
                            · exact h
                            · exact absurd h hyg
                          have Fxe : ω * x.1 + x.2 = B ω := by rw [hxg]; exact hM
                          have hsum : a * B ω + b * B ω = B ω := by rw [← add_mul, hab, one_mul]
                          rw [hF, Fxe]; nlinarith [mul_lt_mul_of_pos_left this hb']
                      · left
                        have : ω * x.1 + x.2 < B ω := by
                          rcases hx with h | h
                          · exact h
                          · exact absurd h hxg
                        have hsum : a * B ω + b * B ω = B ω := by rw [← add_mul, hab, one_mul]
                        rw [hF]; nlinarith [mul_lt_mul_of_pos_left this ha', mul_le_mul_of_nonneg_left Fy hb]
                    · rw [← hb', zero_smul, add_zero]
                      rw [← hb', add_zero] at hab; rw [hab, one_smul]; exact hx
                  · rw [← ha', zero_smul, zero_add]
                    rw [← ha', zero_add] at hab; rw [hab, one_smul]; exact hy
                have hST : stablePoints A r c ⊆ T := by
                  rintro z ⟨X', Y', hst, rfl⟩
                  by_cases hz : ω * ∑ i ∈ X', r i + ∑ j ∈ Y', c j = B ω
                  · obtain ⟨h1, h2⟩ := hU ω t X' Y' hω hne hiff hst hz
                    right; rw [h1, h2]
                  · left; exact lt_of_le_of_ne (hV1 ω X' Y' hω hst) hz
                have hCT : convS A r c ⊆ T := convexHull_min hST hTconv
                refine ⟨Gstab t, ?_, ?_⟩
                · intro h0
                  have h1 : ∑ i ∈ Gx t, r i = 0 := congrArg Prod.fst h0
                  have h2 : ∑ j ∈ Gy t, c j = 0 := congrArg Prod.snd h0
                  rw [hW0, mem_insert, mem_image] at ht
                  rcases ht with ht | ⟨i0, _, hi0⟩
                  · obtain ⟨j0, _⟩ := hrow (Classical.arbitrary ι)
                    have hj0 : j0 ∈ Gy t := by rw [memGy, ht]; exact vpos j0
                    have := Finset.single_le_sum (fun j _ => (hc j).le) hj0
                    linarith [hc j0]
                  · have hi0' : i0 ∈ Gx t := by rw [memGx, hi0]
                    have := Finset.single_le_sum (fun i _ => (hr i).le) hi0'
                    linarith [hr i0]
                · rw [mem_extremePoints]
                  refine ⟨subset_convexHull ℝ _ ⟨Gx t, Gy t, Gstab t, rfl⟩, ?_⟩
                  intro x1 hx1 x2 hx2 hseg
                  obtain ⟨a, b, ha, hb, hab, hx⟩ := hseg
                  have hx' : a • x1 + b • x2 = g := hx
                  have e1 : g.1 = a * x1.1 + b * x2.1 := by rw [← hx']; simp
                  have e2 : g.2 = a * x1.2 + b * x2.2 := by rw [← hx']; simp
                  have F1 : ω * x1.1 + x1.2 ≤ B ω := by
                    rcases hCT hx1 with h | h
                    · exact h.le
                    · rw [h]; exact hM.le
                  have F2 : ω * x2.1 + x2.2 ≤ B ω := by
                    rcases hCT hx2 with h | h
                    · exact h.le
                    · rw [h]; exact hM.le
                  have hFg : ω * g.1 + g.2 = a * (ω * x1.1 + x1.2) + b * (ω * x2.1 + x2.2) := by
                    linear_combination ω * e1 + e2
                  have hsum : a * B ω + b * B ω = B ω := by rw [← add_mul, hab, one_mul]
                  constructor
                  · rcases hCT hx1 with h | h
                    · exfalso; nlinarith [mul_lt_mul_of_pos_left h ha, mul_le_mul_of_nonneg_left F2 hb.le]
                    · exact h
                  · rcases hCT hx2 with h | h
                    · exfalso; nlinarith [mul_lt_mul_of_pos_left h hb, mul_le_mul_of_nonneg_left F1 ha.le]
                    · exact h
              -- the finite set of G-points
              set Gpts : Finset (ℝ × ℝ) := W0.image (fun t => (∑ i ∈ Gx t, r i, ∑ j ∈ Gy t, c j)) with hGpts
              set K : Set (ℝ × ℝ) := convexHull ℝ (↑(insert (0 : ℝ × ℝ) Gpts) : Set (ℝ × ℝ)) with hK
              have hGK : ∀ t ∈ W0, ((∑ i ∈ Gx t, r i, ∑ j ∈ Gy t, c j) : ℝ × ℝ) ∈ K := fun t ht =>
                subset_convexHull ℝ _ (Finset.mem_coe.2 (mem_insert_of_mem (mem_image_of_mem _ ht)))
              have h0K : (0 : ℝ × ℝ) ∈ K := subset_convexHull ℝ _ (Finset.mem_coe.2 (mem_insert_self _ _))
              have h0W : (0:ℝ) ∈ W0 := mem_insert_self _ _
              have hW0ne : W0.Nonempty := ⟨0, h0W⟩
              set tm := W0.max' hW0ne with htm
              have htmW : tm ∈ W0 := max'_mem _ _
              have hGxtm : ∑ i ∈ Gx tm, r i = ∑ i, r i := by
                congr 1; apply eq_univ_of_forall; intro i; rw [memGx]
                exact le_max' _ _ (by simp [hW0])
              have hGytm : ∑ j ∈ Gy tm, c j = 0 := by
                apply sum_eq_zero; intro j hj; rw [memGy] at hj
                obtain ⟨i, hi⟩ := vrange j
                have : w i ≤ tm := le_max' _ _ (by simp [hW0])
                linarith
              have hGx0 : ∑ i ∈ Gx 0, r i = 0 := by
                apply sum_eq_zero; intro i hi; rw [memGx] at hi; linarith [hw i]
              have hGy0 : ∑ j ∈ Gy 0, c j = ∑ j, c j := by
                congr 1; apply eq_univ_of_forall; intro j; rw [memGy]; exact vpos j
              have hSK : stablePoints A r c ⊆ K := by
                rintro z ⟨X', Y', hst', rfl⟩
                by_contra hzK
                have hKc : IsClosed K := (Set.Finite.isCompact_convexHull ℝ (insert (0:ℝ×ℝ) Gpts).finite_toSet).isClosed
                obtain ⟨f, u, hfz, hfK⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _) hKc hzK
                have hf : ∀ p : ℝ × ℝ, f p = p.1 * f (1, 0) + p.2 * f (0, 1) := by
                  intro p
                  have : p = p.1 • ((1:ℝ), (0:ℝ)) + p.2 • ((0:ℝ), (1:ℝ)) := by ext <;> simp
                  conv_lhs => rw [this]
                  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
                set α := f (1, 0)
                set β := f (0, 1)
                have k0 := hfK 0 h0K
                have k1 := hfK _ (hGK tm htmW)
                have k2 := hfK _ (hGK 0 h0W)
                rw [hf] at hfz k0 k1 k2
                simp only [hGxtm, hGytm, hGx0, hGy0, Prod.fst_zero, Prod.snd_zero] at k0 k1 k2 hfz
                have ha0 := hrnn X'; have hb0 := hcnn Y'; have ha1 := hrle X'; have hb1 := hcle Y'
                rcases le_or_gt 0 α with hα | hα <;> rcases le_or_gt 0 β with hβ | hβ
                · nlinarith [mul_nonneg ha0 hα, mul_nonneg hb0 hβ]
                · nlinarith [mul_le_mul_of_nonneg_right hb1 (le_refl 0), mul_le_mul_of_nonpos_right hb1 hβ.le,
                    mul_nonneg ha0 hα]
                · nlinarith [mul_le_mul_of_nonpos_right ha1 hα.le, mul_nonneg hb0 hβ]
                · have hω : 0 < α / β := div_pos_of_neg_of_neg hα hβ
                  obtain ⟨t, ht, h1, h2⟩ := hMaxT (α / β) hω
                  have e := hV3 (α / β) t hω h1 h2
                  have le := hV1 (α / β) X' Y' hω hst'
                  have k3 := hfK _ (hGK t ht)
                  rw [hf] at k3
                  simp only at k3
                  have hab : α / β * β = α := div_mul_cancel₀ α hβ.ne
                  have h4 := mul_le_mul_of_nonpos_left (e ▸ le) hβ.le
                  rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc, mul_comm β (α / β), hab] at h4
                  linarith
              have hKS : K ⊆ convS A r c := by
                apply convexHull_mono
                intro z hz
                rw [Finset.coe_insert, Set.mem_insert_iff] at hz
                rcases hz with rfl | hz
                · exact ⟨∅, ∅, fun i hi => absurd hi (Finset.notMem_empty i), by ext <;> simp⟩
                · obtain ⟨t, _, rfl⟩ := mem_image.1 (Finset.mem_coe.1 hz)
                  exact ⟨Gx t, Gy t, Gstab t, rfl⟩
              have hcK : convS A r c = K :=
                le_antisymm (convexHull_min hSK (convex_convexHull ℝ _)) hKS
              intro X Y
              constructor
              · rintro ⟨hst, hne0, hext⟩
                rw [hcK] at hext
                have hmem := extremePoints_convexHull_subset hext
                rw [Finset.coe_insert, Set.mem_insert_iff] at hmem
                rcases hmem with h | hmem
                · exact absurd h hne0
                obtain ⟨t, ht, hpt⟩ := mem_image.1 (Finset.mem_coe.1 hmem)
                obtain ⟨ω, htω, hiff, hne⟩ := hGap t (hW0nn t ht)
                have hω : 0 < ω := by linarith [hW0nn t ht]
                have hM := hV3 ω t hω (fun i hi => le_of_lt ((hiff i).1 hi)) (fun i hi => by
                  by_contra h; push Not at h
                  have := (hiff i).2 h; linarith)
                have e1 := congrArg Prod.fst hpt
                have e2 := congrArg Prod.snd hpt
                simp only at e1 e2
                rw [e1, e2] at hM
                obtain ⟨h1, h2⟩ := hU ω t X Y hω hne hiff hst hM
                exact ⟨t, ht, by rw [h1, hGx], by rw [h2, hGy]⟩
              · rintro ⟨t, ht, rfl, rfl⟩
                rw [← hGx, ← hGy]
                exact hGext t ht
            have pieceC2 : ∀ (N : Matrix ι κ ℝ) (w : ι → ℝ) (v : κ → ℝ)
              (hN0 : ∀ i j, 0 ≤ N i j) (hNA : ∀ i j, ¬ 0 < A i j → N i j = 0)
              (hNc : ∀ j, ∑ i, N i j = c j) (hNr : ∀ i, ∑ j, N i j = w i * r i)
              (hw : ∀ i, 0 < w i) (hv1 : ∀ i j, 0 < A i j → v j ≤ w i)
              (hv2 : ∀ i j, 0 < N i j → v j = w i)
              (hchar : ∀ (X : Finset ι) (Y : Finset κ), IsExtremeStable A r c X Y ↔
                ∃ t ∈ insert (0:ℝ) (univ.image w), X = univ.filter (fun i => w i ≤ t) ∧
                  Y = univ.filter (fun j => t < v j)),
              Nonempty (ExtremeChain A r c) ∧
                ∀ ch : ExtremeChain A r c, (fun i => ∑ j, N i j) = ch.rhoStar := by
              intro N w v hN0 hNA hNc hNr hw hv1 hv2 hchar
              classical
              set W : Finset ℝ := univ.image w with hWdef
              set W0 : Finset ℝ := insert (0:ℝ) W with hW0def
              have hW0nn : ∀ s ∈ W0, 0 ≤ s := by
                intro s hs
                rcases Finset.mem_insert.1 hs with h | h
                · rw [h]
                · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h; exact (hw i).le
              have hpos_W0 : ∀ s ∈ W0, 0 < s → ∃ i, w i = s := by
                intro s hs hs0
                rcases Finset.mem_insert.1 hs with h | h
                · exact absurd h hs0.ne'
                · obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h; exact ⟨i, hi⟩
              have hwW0 : ∀ i, w i ∈ W0 := fun i =>
                Finset.mem_insert_of_mem (Finset.mem_image_of_mem w (Finset.mem_univ i))
              have hrowsupp : ∀ i, ∃ j, 0 < N i j := by
                intro i
                by_contra hcon
                push Not at hcon
                have : ∑ j, N i j ≤ 0 := Finset.sum_nonpos (fun j _ => hcon j)
                rw [hNr] at this
                have := mul_pos (hw i) (hr i); linarith
              have hcolsupp : ∀ j, ∃ i, 0 < N i j := by
                intro j; by_contra hcon; push Not at hcon
                have : ∑ i, N i j ≤ 0 := Finset.sum_nonpos (fun i _ => hcon i)
                rw [hNc] at this; linarith [hc j]
              have hvW0 : ∀ j, v j ∈ W0 := by
                intro j; obtain ⟨i, hi⟩ := hcolsupp j; rw [hv2 i j hi]; exact hwW0 i
              have hle : ∀ s ∈ W0, ∀ s', 0 ≤ s' → univ.filter (fun i => w i ≤ s) ⊆
                  univ.filter (fun i => w i ≤ s') → s ≤ s' := by
                intro s hs s' hs' hsub
                by_contra hlt; push Not at hlt
                obtain ⟨i, hi⟩ := hpos_W0 s hs (lt_of_le_of_lt hs' hlt)
                have : i ∈ univ.filter (fun i => w i ≤ s') := hsub (by simp [hi])
                simp only [mem_filter, mem_univ, true_and] at this; linarith
              have h0W : (0:ℝ) ∉ W := by
                intro h; obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h; exact (hw i).ne' hi
              have hcard : W0.card = W.card + 1 := Finset.card_insert_of_notMem h0W
              refine ⟨⟨?_⟩, ?_⟩
              · let ω := W0.orderEmbOfFin hcard
                have hωmem : ∀ k, ω k ∈ W0 := fun k => Finset.orderEmbOfFin_mem W0 hcard k
                exact {
                  θ := W.card
                  X := fun k => univ.filter (fun i => w i ≤ ω k.rev)
                  Y := fun k => univ.filter (fun j => ω k.rev < v j)
                  extreme := fun k => (hchar _ _).2 ⟨ω k.rev, hωmem _, rfl, rfl⟩
                  complete := by
                    intro X' Y' hXY
                    obtain ⟨s, hs, hX, hY⟩ := (hchar _ _).1 hXY
                    have : s ∈ Set.range ω := by rw [Finset.range_orderEmbOfFin]; exact hs
                    obtain ⟨m, hm⟩ := this
                    exact ⟨m.rev, by simp [hm, hX], by simp [hm, hY]⟩
                  X_anti := by
                    intro a b hab
                    have hlt : ω b.rev < ω a.rev := ω.strictMono (Fin.rev_lt_rev.2 hab)
                    show univ.filter (fun i => w i ≤ ω b.rev) ⊂ univ.filter (fun i => w i ≤ ω a.rev)
                    obtain ⟨i, hi⟩ := hpos_W0 _ (hωmem a.rev) (lt_of_le_of_lt (hW0nn _ (hωmem b.rev)) hlt)
                    rw [Finset.ssubset_iff_of_subset]
                    · refine ⟨i, ?_, ?_⟩ <;> simp only [mem_filter, mem_univ, true_and, not_le] <;> linarith
                    · intro x hx; simp only [mem_filter, mem_univ, true_and] at hx ⊢; linarith
                  Y_mono := by
                    intro a b hab
                    have hlt : ω b.rev < ω a.rev := ω.strictMono (Fin.rev_lt_rev.2 hab)
                    show univ.filter (fun j => ω a.rev < v j) ⊂ univ.filter (fun j => ω b.rev < v j)
                    obtain ⟨i, hi⟩ := hpos_W0 _ (hωmem a.rev) (lt_of_le_of_lt (hW0nn _ (hωmem b.rev)) hlt)
                    obtain ⟨j, hj⟩ := hrowsupp i
                    have hvj := hv2 i j hj
                    rw [Finset.ssubset_iff_of_subset]
                    · refine ⟨j, ?_, ?_⟩ <;> simp only [mem_filter, mem_univ, true_and, not_lt] <;> linarith
                    · intro x hx; simp only [mem_filter, mem_univ, true_and] at hx ⊢; linarith }
              · intro ch
                choose t ht hX hY using fun k => (hchar _ _).1 (ch.extreme k)
                have hXsub : ∀ a b, t a ≤ t b → ch.X a ⊆ ch.X b := by
                  intro a b h x hx; rw [hX] at hx ⊢
                  simp only [mem_filter, mem_univ, true_and] at hx ⊢; linarith
                have tanti : StrictAnti t := by
                  intro a b hab
                  by_contra hcon; push Not at hcon
                  have h1 := ch.X_anti hab
                  have h2 : ch.X a ≤ ch.X b := hXsub a b hcon
                  exact absurd (lt_of_lt_of_le h1 h2) (lt_irrefl _)
                have tsurj : ∀ s ∈ W0, ∃ k, t k = s := by
                  intro s hs
                  obtain ⟨k, hk1, hk2⟩ := ch.complete _ _ ((hchar _ _).2 ⟨s, hs, rfl, rfl⟩)
                  have e : univ.filter (fun i => w i ≤ t k) = univ.filter (fun i => w i ≤ s) := by
                    rw [← hX k, hk1]
                  exact ⟨k, le_antisymm (hle _ (ht k) _ (hW0nn _ hs) e.le)
                    (hle _ hs _ (hW0nn _ (ht k)) e.ge)⟩
                have hint : ∀ (k : Fin ch.θ) (x : ℝ), x ∈ W0 →
                    (t k.succ < x ∧ x ≤ t k.castSucc ↔ x = t k.castSucc) := by
                  intro k x hx
                  constructor
                  · rintro ⟨h1, h2⟩
                    obtain ⟨m, rfl⟩ := tsurj x hx
                    have : m = k.castSucc := by
                      rcases lt_trichotomy m k.castSucc with h | h | h
                      · exact absurd (tanti h) (not_lt.2 h2)
                      · exact h
                      · have : k.succ ≤ m := by
                          rw [Fin.le_iff_val_le_val, Fin.val_succ]
                          rw [Fin.lt_def, Fin.val_castSucc] at h; omega
                        exact absurd (tanti.antitone this) (not_le.2 h1)
                    rw [this]
                  · intro h; rw [h]; exact ⟨tanti ((Fin.castSucc_lt_succ (i := k))), le_refl _⟩
                have hI : ∀ k i, i ∈ ch.I k ↔ w i = t k.castSucc := by
                  intro k i
                  unfold ExtremeChain.I
                  rw [Finset.mem_sdiff, hX, hX]
                  simp only [mem_filter, mem_univ, true_and, not_le]
                  rw [and_comm]; exact hint k (w i) (hwW0 i)
                have hJ : ∀ k j, j ∈ ch.J k ↔ v j = t k.castSucc := by
                  intro k j
                  unfold ExtremeChain.J
                  rw [Finset.mem_sdiff, hY, hY]
                  simp only [mem_filter, mem_univ, true_and, not_lt]
                  exact hint k (v j) (hvW0 j)
                have hratio : ∀ k, ch.Ck k / ch.Rk k = t k.castSucc := by
                  intro k
                  have hTpos : 0 < t k.castSucc :=
                    lt_of_le_of_lt (hW0nn _ (ht k.succ)) (tanti ((Fin.castSucc_lt_succ (i := k))))
                  obtain ⟨i0, hi0⟩ := hpos_W0 _ (ht _) hTpos
                  have hRpos : 0 < ch.Rk k := by
                    unfold ExtremeChain.Rk
                    exact Finset.sum_pos (fun i _ => hr i) ⟨i0, (hI k i0).2 hi0⟩
                  have hC : ch.Ck k = t k.castSucc * ch.Rk k := by
                    unfold ExtremeChain.Ck ExtremeChain.Rk
                    calc ∑ j ∈ ch.J k, c j = ∑ j ∈ ch.J k, ∑ i ∈ ch.I k, N i j := by
                          apply Finset.sum_congr rfl
                          intro j hj
                          rw [← hNc j]
                          symm
                          apply Finset.sum_subset (Finset.subset_univ _)
                          intro i _ hi
                          by_contra hne
                          have hp : 0 < N i j := lt_of_le_of_ne (hN0 i j) (Ne.symm hne)
                          exact hi ((hI k i).2 ((hv2 i j hp).symm.trans ((hJ k j).1 hj)))
                      _ = ∑ i ∈ ch.I k, ∑ j ∈ ch.J k, N i j := Finset.sum_comm
                      _ = ∑ i ∈ ch.I k, t k.castSucc * r i := by
                          apply Finset.sum_congr rfl
                          intro i hi
                          rw [← (hI k i).1 hi, ← hNr i]
                          apply Finset.sum_subset (Finset.subset_univ _)
                          intro j _ hj
                          by_contra hne
                          have hp : 0 < N i j := lt_of_le_of_ne (hN0 i j) (Ne.symm hne)
                          exact hj ((hJ k j).2 ((hv2 i j hp).trans ((hI k i).1 hi)))
                      _ = t k.castSucc * ∑ i ∈ ch.I k, r i := by rw [Finset.mul_sum]
                  rw [hC, mul_div_assoc, div_self hRpos.ne', mul_one]
                funext i
                obtain ⟨m, hm⟩ := tsurj (w i) (hwW0 i)
                have hlast : t (Fin.last ch.θ) = 0 := by
                  obtain ⟨k0, hk0⟩ := tsurj 0 (Finset.mem_insert_self _ _)
                  apply le_antisymm
                  · rw [← hk0]; exact tanti.antitone (Fin.le_last k0)
                  · exact hW0nn _ (ht _)
                have hmne : m ≠ Fin.last ch.θ := by
                  intro h; rw [h, hlast] at hm; exact (hw i).ne' hm.symm
                obtain ⟨k0, rfl⟩ := Fin.exists_castSucc_eq.2 hmne
                simp only [ExtremeChain.rhoStar]
                rw [Finset.sum_eq_single k0]
                · rw [if_pos ((hI k0 i).2 hm.symm), hratio k0, hm, hNr]
                · intro b _ hb
                  rw [if_neg]
                  intro hmem
                  apply hb
                  have := (hI b i).1 hmem
                  exact Fin.castSucc_injective _ (tanti.injective (this.symm.trans hm.symm))
                · intro h; exact absurd (Finset.mem_univ _) h
            obtain ⟨N, w, v, h1, h2, h3, h4, h5, h6, h7⟩ := pieceB
            refine ⟨(pieceC2 N w v h1 h2 h3 h4 h5 h6 h7 (pieceC1 N w v h1 h2 h3 h4 h5 h6 h7)).1, ?_⟩
            intro ch Nstar hlim
            obtain ⟨w', v', g1, g2, g3, g4, g5, g6, g7⟩ := pieceA Nstar hlim
            exact (pieceC2 Nstar w' v' g1 g2 g3 g4 g5 g6 g7
              (pieceC1 Nstar w' v' g1 g2 g3 g4 g5 g6 g7)).2 ch
