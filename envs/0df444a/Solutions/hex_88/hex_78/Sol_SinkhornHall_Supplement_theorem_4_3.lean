-- Prove2me | solution 1 for SinkhornHall.Supplement.theorem_4_3
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:06:04.416831+00:00
-- url     : https://prove2.me/submissions/bc0a08fc-e8e5-4190-b82e-c9c13e878f27

import Mathlib
import Definitions.hex_14.hex_24.Def_SinkhornHall_Model
import Definitions.hex_db.hex_e9.Def_SinkhornHall_Analysis
import Definitions.hex_b8.hex_23.Def_SinkhornHall_Supplement_KL
import Definitions.hex_bd.hex_f7.Def_SinkhornHall_Supplement_Extreme

open Finset Filter Topology

open SinkhornHall
open SinkhornHall.Supplement

/-- **Theorem 4.3 (extreme Hall blockers from marginals).**
Hayashi–Hirai–Sakabe, arXiv:2204.07425v2, Theorem 4.3, p.16: "Suppose that G has no perfect
matching. For ℓ > 16n⁶ log nA_max/A_min, the output contains all extreme Hall blockers."

The algorithm is "Sinkhorn & Sorting Marginals" (§4.2, p.16): step 0 `A ← C(A)`; step 1 repeats
`A ← C(R(A))` `ℓ` times; step 2 sets `p := A1` and sorts `p_{i_1} ≤ ⋯ ≤ p_{i_n}`; step 3 outputs
`U_k := {i_1, …, i_k}` for `k = 0, …, n`. Setting of §4 (p.15): `G = G(A)` for a nonnegative
`n × n` matrix `A` with no isolated node (no zero row or column), `(r, c) = (1, 1)`, `A_max` the
largest and `A_min` the least positive entry. An extreme Hall blocker is a row set `X` with
`X ⊔ ([n] \ Γ(X))` an extreme stable set and `|Γ(X)| < |X|` (p.16).

**Formalization Note.** After step 1 the matrix is `N_ℓ = sinkhornN A 1 1 ℓ` (p.17: "In the step 2
of the algorithm, the matrix A equals N_ℓ"). The conclusion holds for every tie-break `σ` of the
sort (`p ∘ σ` monotone): every extreme Hall blocker equals some prefix `U_k`, `k ≤ n`. `log` is
`Real.log`, `n` is the side length, and the threshold is strict. -/
theorem solution {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (hrow : ∀ i, ∃ j, 0 < A i j) (hcol : ∀ j, ∃ i, 0 < A i j)
    (hpm : ¬ SinkhornHall.HasPerfectMatching A) (ℓ : ℕ)
    (hℓ : 16 * (n : ℝ) ^ 6 * Real.log ((n : ℝ) * SinkhornHall.Amax A / SinkhornHall.Amin A) < ℓ)
    (σ : Equiv.Perm (Fin n)) (hσ : Monotone ((fun i => ∑ j, sinkhornN A 1 1 ℓ i j) ∘ σ)) :
    ∀ X : Finset (Fin n), IsExtremeSubset A X → SinkhornHall.IsHallBlocker A X →
      ∃ k ≤ n, X = sortPrefix σ k := by
        intro X hX hHB
        classical
        have key : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → (0 < a → 0 < b) →
            a * Real.log b - a * Real.log a ≤ b - a := by
          intro a b ha hb hab
          rcases ha.lt_or_eq with ha' | ha'
          · have hb' := hab ha'
            have h1 := Real.log_le_sub_one_of_pos (div_pos hb' ha')
            rw [Real.log_div hb'.ne' ha'.ne'] at h1
            have h2 := mul_le_mul_of_nonneg_left h1 ha'.le
            calc a * Real.log b - a * Real.log a = a * (Real.log b - Real.log a) := by ring
              _ ≤ a * (b / a - 1) := h2
              _ = b - a := by field_simp
          · subst ha'; simpa using hb
        -- strong convexity
        have hSC : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ≤ n → b ≤ n →
            (a - b)^2 ≤ 8 * n * (a * Real.log a + b * Real.log b - 2 * ((a + b) / 2 * Real.log ((a + b) / 2))) := by
          intro a b ha hb han hbn
          set m := (a + b) / 2 with hmdef
          rcases (show 0 ≤ m by positivity).lt_or_eq with hm | hm
          · have hBr : ∀ x : ℝ, 0 ≤ x → (Real.sqrt x - Real.sqrt m)^2 ≤
                x * Real.log x - x * Real.log m - x + m := by
              intro x hx
              rcases hx.lt_or_eq with hx' | hx'
              · have hs := Real.sqrt_pos.2 hx'
                have hr := Real.sqrt_pos.2 hm
                have hl := Real.log_le_sub_one_of_pos (div_pos hr hs)
                rw [Real.log_div hr.ne' hs.ne'] at hl
                have ex : Real.log x = 2 * Real.log (Real.sqrt x) := by
                  rw [Real.log_sqrt hx]; ring
                have em : Real.log m = 2 * Real.log (Real.sqrt m) := by
                  rw [Real.log_sqrt hm.le]; ring
                have hsx := Real.sq_sqrt hx
                have hsm := Real.sq_sqrt hm.le
                rw [ex, em]
                have h2 : 2 * Real.sqrt x ^ 2 * (Real.log (Real.sqrt m) - Real.log (Real.sqrt x)) ≤
                    2 * Real.sqrt x ^ 2 * (Real.sqrt m / Real.sqrt x - 1) :=
                  mul_le_mul_of_nonneg_left hl (by positivity)
                have h3 : 2 * Real.sqrt x ^ 2 * (Real.sqrt m / Real.sqrt x - 1) =
                    2 * Real.sqrt x * Real.sqrt m - 2 * Real.sqrt x ^ 2 := by field_simp
                have e1 : x * Real.log (Real.sqrt x) = Real.sqrt x ^ 2 * Real.log (Real.sqrt x) := by rw [hsx]
                have e2 : x * Real.log (Real.sqrt m) = Real.sqrt x ^ 2 * Real.log (Real.sqrt m) := by rw [hsx]
                have e3 : x * (2 * Real.log (Real.sqrt x)) - x * (2 * Real.log (Real.sqrt m)) - x + m =
                    2 * (Real.sqrt x ^ 2 * (Real.log (Real.sqrt x) - Real.log (Real.sqrt m))) - Real.sqrt x ^ 2 + Real.sqrt m ^ 2 := by
                  rw [hsx, hsm]; ring
                rw [e3]
                linarith only [h2, h3]
              · subst hx'; simp [Real.sq_sqrt hm.le]
            have h1 := hBr a ha
            have h2 := hBr b hb
            have hsa := Real.sq_sqrt ha
            have hsb := Real.sq_sqrt hb
            have hsa0 := Real.sqrt_nonneg a
            have hsb0 := Real.sqrt_nonneg b
            have e : a * Real.log a + b * Real.log b - 2 * (m * Real.log m) =
                (a * Real.log a - a * Real.log m - a + m) + (b * Real.log b - b * Real.log m - b + m) := by
              rw [hmdef]; ring
            rw [e]
            have h3 : (Real.sqrt a - Real.sqrt b)^2 ≤ 2 * ((Real.sqrt a - Real.sqrt m)^2 + (Real.sqrt b - Real.sqrt m)^2) := by
              linarith only [sq_nonneg (Real.sqrt a + Real.sqrt b - 2 * Real.sqrt m)]
            have h4 : (a - b)^2 = (Real.sqrt a - Real.sqrt b)^2 * (Real.sqrt a + Real.sqrt b)^2 := by
              calc (a - b)^2 = (Real.sqrt a ^ 2 - Real.sqrt b ^ 2)^2 := by rw [hsa, hsb]
                _ = _ := by ring
            have h5 : (Real.sqrt a + Real.sqrt b)^2 ≤ 4 * n := by
              linarith only [sq_nonneg (Real.sqrt a - Real.sqrt b), hsa, hsb, han, hbn]
            have h6 : (a - b)^2 ≤ (Real.sqrt a - Real.sqrt b)^2 * (4 * n) := by
              rw [h4]; exact mul_le_mul_of_nonneg_left h5 (sq_nonneg _)
            have hn0 : (0:ℝ) ≤ n := le_trans ha han
            have h7 := mul_le_mul_of_nonneg_left h3 (show (0:ℝ) ≤ 4 * n by linarith only [hn0])
            have h8 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (show (0:ℝ) ≤ 8 * n by linarith only [hn0])
            linarith only [h6, h7, h8]
          · have ha0 : a = 0 := by linarith
            have hb0 : b = 0 := by linarith
            subst ha0 hb0; rw [← hm]; simp
        have hAz : ∀ i j, ¬ 0 < A i j → A i j = 0 := fun i j h => le_antisymm (not_lt.1 h) (hA i j)
        obtain ⟨N, hN⟩ : ∃ N : ℕ → Fin n → Fin n → ℝ, ∀ k i j, N k i j = sinkhornN A 1 1 k i j :=
          ⟨fun k i j => sinkhornN A 1 1 k i j, fun _ _ _ => rfl⟩
        obtain ⟨p, hp⟩ : ∃ p : ℕ → Fin n → ℝ, ∀ k i, p k i = ∑ j, N k i j :=
          ⟨fun k i => ∑ j, N k i j, fun _ _ => rfl⟩
        obtain ⟨M, hM⟩ : ∃ M : ℕ → Fin n → Fin n → ℝ, ∀ k i j, M k i j = N k i j / p k i :=
          ⟨fun k i j => N k i j / p k i, fun _ _ _ => rfl⟩
        obtain ⟨c, hc⟩ : ∃ c : ℕ → Fin n → ℝ, ∀ k j, c k j = ∑ i, M k i j :=
          ⟨fun k j => ∑ i, M k i j, fun _ _ => rfl⟩
        have hN0 : ∀ i j, N 0 i j = A i j / ∑ i', A i' j := by
          intro i j; rw [hN]; simp [sinkhornN, colNormMat]; ring
        have hNs : ∀ k i j, N (k+1) i j = M k i j / c k j := by
          intro k i j
          rw [hc]; simp only [hM, hp, hN]
          simp [sinkhornN, colNormMat, rowNormMat]
          simp only [div_eq_inv_mul]
        have hcolA : ∀ j, 0 < ∑ i, A i j := by
          intro j; obtain ⟨i, hi⟩ := hcol j
          exact lt_of_lt_of_le hi (Finset.single_le_sum (fun i _ => hA i j) (Finset.mem_univ i))
        have hpos : ∀ k, (∀ i j, 0 < A i j → 0 < N k i j) ∧ (∀ i j, ¬ 0 < A i j → N k i j = 0) := by
          intro k
          induction k with
          | zero =>
            refine ⟨fun i j h => ?_, fun i j h => ?_⟩
            · rw [hN0]; exact div_pos h (hcolA j)
            · rw [hN0, hAz i j h]; simp
          | succ k ih =>
            have hnn : ∀ i j, 0 ≤ N k i j := by
              intro i j; by_cases h : 0 < A i j
              · exact (ih.1 i j h).le
              · rw [ih.2 i j h]
            have hpk : ∀ i, 0 < p k i := by
              intro i; obtain ⟨j, hj⟩ := hrow i; rw [hp]
              exact lt_of_lt_of_le (ih.1 i j hj) (Finset.single_le_sum (fun j _ => hnn i j) (Finset.mem_univ j))
            have hMnn : ∀ i j, 0 ≤ M k i j := fun i j => by rw [hM]; exact div_nonneg (hnn i j) (hpk i).le
            have hck : ∀ j, 0 < c k j := by
              intro j; obtain ⟨i, hi⟩ := hcol j; rw [hc]
              refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun i _ => hMnn i j) (Finset.mem_univ i))
              rw [hM]; exact div_pos (ih.1 i j hi) (hpk i)
            refine ⟨fun i j h => ?_, fun i j h => ?_⟩
            · rw [hNs, hM]; exact div_pos (div_pos (ih.1 i j h) (hpk i)) (hck j)
            · rw [hNs, hM, ih.2 i j h]; simp
        have hNnn : ∀ k i j, 0 ≤ N k i j := by
          intro k i j; by_cases h : 0 < A i j
          · exact ((hpos k).1 i j h).le
          · rw [(hpos k).2 i j h]
        have hp_pos : ∀ k i, 0 < p k i := by
          intro k i; obtain ⟨j, hj⟩ := hrow i; rw [hp]
          exact lt_of_lt_of_le ((hpos k).1 i j hj) (Finset.single_le_sum (fun j _ => hNnn k i j) (Finset.mem_univ j))
        have hMnn : ∀ k i j, 0 ≤ M k i j := fun k i j => by rw [hM]; exact div_nonneg (hNnn k i j) (hp_pos k i).le
        have hMpos : ∀ k i j, 0 < A i j → 0 < M k i j := fun k i j h => by
          rw [hM]; exact div_pos ((hpos k).1 i j h) (hp_pos k i)
        have hMz : ∀ k i j, ¬ 0 < A i j → M k i j = 0 := fun k i j h => by
          rw [hM, (hpos k).2 i j h]; simp
        have hc_pos : ∀ k j, 0 < c k j := by
          intro k j; obtain ⟨i, hi⟩ := hcol j; rw [hc]
          exact lt_of_lt_of_le (hMpos k i j hi) (Finset.single_le_sum (fun i _ => hMnn k i j) (Finset.mem_univ i))
        have hNcol : ∀ k j, ∑ i, N k i j = 1 := by
          intro k j
          cases k with
          | zero => simp only [hN0]; rw [← Finset.sum_div]; exact div_self (hcolA j).ne'
          | succ k => simp only [hNs]; rw [← Finset.sum_div, ← hc]; exact div_self (hc_pos k j).ne'
        have hMrow : ∀ k i, ∑ j, M k i j = 1 := by
          intro k i; simp only [hM]; rw [← Finset.sum_div, ← hp]; exact div_self (hp_pos k i).ne'
        have hpsum : ∀ k, ∑ i, p k i = n := by
          intro k; simp only [hp]; rw [Finset.sum_comm]; simp [hNcol]
        have hcsum : ∀ k, ∑ j, c k j = n := by
          intro k; simp only [hc]; rw [Finset.sum_comm]; simp [hMrow]
        have hNle : ∀ k i j, N k i j ≤ 1 := by
          intro k i j; rw [← hNcol k j]
          exact Finset.single_le_sum (fun i _ => hNnn k i j) (Finset.mem_univ i)
        have hple : ∀ k i, p k i ≤ n := by
          intro k i; rw [hp]
          calc ∑ j, N k i j ≤ ∑ _j : Fin n, (1:ℝ) := Finset.sum_le_sum (fun j _ => hNle k i j)
            _ = n := by simp
        obtain ⟨f, hf⟩ : ∃ f : (Fin n → ℝ) → ℝ, ∀ v, f v = ∑ i, v i * Real.log (v i) := ⟨_, fun _ => rfl⟩
        obtain ⟨K, hK⟩ : ∃ K : Set (Fin n → Fin n → ℝ), K = {B | (∀ i j, 0 ≤ B i j) ∧
            (∀ i j, ¬ 0 < A i j → B i j = 0) ∧ ∀ j, ∑ i, B i j = 1} := ⟨_, rfl⟩
        have hKc : IsCompact K := by
          have hsub : K ⊆ Set.pi Set.univ (fun _ => Set.pi Set.univ (fun _ => Set.Icc (0:ℝ) 1)) := by
            intro B hB i _ j _
            rw [hK] at hB
            exact ⟨hB.1 i j, by rw [← hB.2.2 j]; exact Finset.single_le_sum (fun i _ => hB.1 i j) (Finset.mem_univ i)⟩
          refine (isCompact_univ_pi (fun _ => isCompact_univ_pi (fun _ => isCompact_Icc))).of_isClosed_subset ?_ hsub
          have e : K = ((⋂ i, ⋂ j, {B : Fin n → Fin n → ℝ | 0 ≤ B i j}) ∩
              (⋂ i, ⋂ j, {B : Fin n → Fin n → ℝ | ¬ 0 < A i j → B i j = 0})) ∩
              ⋂ j, {B : Fin n → Fin n → ℝ | ∑ i, B i j = 1} := by
            ext B; simp [hK, and_assoc]
          rw [e]
          refine ((isClosed_iInter fun i => isClosed_iInter fun j => ?_).inter
            (isClosed_iInter fun i => isClosed_iInter fun j => ?_)).inter (isClosed_iInter fun j => ?_)
          · exact isClosed_le continuous_const ((continuous_apply j).comp (continuous_apply i))
          · by_cases h : 0 < A i j
            · simp [h]
            · simp only [h, not_false_eq_true, forall_const]
              exact isClosed_eq ((continuous_apply j).comp (continuous_apply i)) continuous_const
          · exact isClosed_eq (continuous_finsetSum _ fun i _ => (continuous_apply j).comp (continuous_apply i))
              continuous_const
        have hKN : ∀ k, N k ∈ K := fun k => by rw [hK]; exact ⟨hNnn k, (hpos k).2, hNcol k⟩
        have hFc : Continuous (fun B : Fin n → Fin n → ℝ => f (fun i => ∑ j, B i j)) := by
          simp only [hf]
          exact continuous_finsetSum _ fun i _ => Real.continuous_mul_log.comp
            (continuous_finsetSum _ fun j _ => (continuous_apply j).comp (continuous_apply i))
        obtain ⟨B, hBK, hBmin⟩ := hKc.exists_isMinOn ⟨_, hKN 0⟩ hFc.continuousOn
        obtain ⟨q, hq⟩ : ∃ q : Fin n → ℝ, ∀ i, q i = ∑ j, B i j := ⟨_, fun _ => rfl⟩
        have hqf : q = fun i => ∑ j, B i j := funext hq
        have hmin : ∀ B' ∈ K, f q ≤ f (fun i => ∑ j, B' i j) := by
          intro B' hB'; rw [hqf]; exact hBmin hB'
        have hBK' := hBK
        rw [hK] at hBK'
        obtain ⟨hBnn, hBz, hBcol⟩ := hBK'
        have hqnn : ∀ i, 0 ≤ q i := fun i => by rw [hq]; exact Finset.sum_nonneg fun j _ => hBnn i j
        -- KKT exchange property
        have hKKT : ∀ i i' j, 0 < B i j → 0 < A i' j → q i ≤ q i' := by
          intro i i' j hBij hA'
          clear * - hBij hA' hK hmin hq hBnn hBz hBcol hqnn hf
          by_contra hlt
          push Not at hlt
          have hii : i ≠ i' := by rintro rfl; exact lt_irrefl _ hlt
          set ε := min (B i j) ((q i - q i') / 2) with hε
          have hεpos : 0 < ε := lt_min hBij (by linarith)
          have hε1 : ε ≤ B i j := min_le_left _ _
          have hε2 : ε ≤ (q i - q i') / 2 := min_le_right _ _
          set B' : Fin n → Fin n → ℝ := fun a b => B a b + (if a = i' ∧ b = j then ε else 0) -
            (if a = i ∧ b = j then ε else 0) with hB'
          have hB'K : B' ∈ K := by
            rw [hK]
            refine ⟨fun a b => ?_, fun a b hab => ?_, fun b => ?_⟩
            · simp only [hB']
              by_cases h1 : a = i ∧ b = j
              · obtain ⟨rfl, rfl⟩ := h1
                simp [hii]; linarith
              · simp only [h1, if_false]; split_ifs <;> linarith [hBnn a b]
            · simp only [hB']
              have h1 : ¬ (a = i ∧ b = j) := by
                rintro ⟨rfl, rfl⟩; rw [hBz a b hab] at hBij; exact lt_irrefl _ hBij
              have h2 : ¬ (a = i' ∧ b = j) := by
                rintro ⟨rfl, rfl⟩; exact hab hA'
              simp [h1, h2, hBz a b hab]
            · simp only [hB']
              rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hBcol b]
              by_cases hb : b = j
              · subst hb; simp
              · simp [hb]
          have hrs : (fun a => ∑ b, B' a b) = fun a => q a + (if a = i' then ε else 0) - (if a = i then ε else 0) := by
            funext a; simp only [hB']
            rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← hq]
            by_cases h1 : a = i'
            · subst h1; simp [hii.symm]
            · by_cases h2 : a = i
              · subst h2; simp [h1]
              · simp [h1, h2]
          have hm := hmin B' hB'K
          rw [hrs, hf, hf] at hm
          have hdiff : ∑ a, (q a + (if a = i' then ε else 0) - (if a = i then ε else 0)) *
              Real.log (q a + (if a = i' then ε else 0) - (if a = i then ε else 0)) - ∑ a, q a * Real.log (q a)
              = ((q i - ε) * Real.log (q i - ε) - q i * Real.log (q i)) +
                ((q i' + ε) * Real.log (q i' + ε) - q i' * Real.log (q i')) := by
            rw [← Finset.sum_sub_distrib]
            rw [Fintype.sum_eq_add i i' hii]
            · simp [hii, hii.symm]
            · intro a ⟨h1, h2⟩; simp [h1, h2]
          have hsc := Real.strictConvexOn_mul_log
          have hd : 0 < q i - q i' := by linarith
          have hq'0 : (0:ℝ) ≤ q i' := hqnn i'
          have hd' : q i - q i' ≠ 0 := hd.ne'
          have h1 := hsc.2 (Set.mem_Ici.2 (hqnn i)) (Set.mem_Ici.2 hq'0) (ne_of_gt hlt)
            (div_pos (show 0 < q i - q i' - ε by linarith) hd) (div_pos hεpos hd) (by field_simp; ring)
          have h2 := hsc.2 (Set.mem_Ici.2 (hqnn i)) (Set.mem_Ici.2 hq'0) (ne_of_gt hlt)
            (div_pos hεpos hd) (div_pos (show 0 < q i - q i' - ε by linarith) hd) (by field_simp; ring)
          have e1 : (q i - q i' - ε) / (q i - q i') * q i + ε / (q i - q i') * q i' = q i - ε := by
            field_simp; ring
          have e2 : ε / (q i - q i') * q i + (q i - q i' - ε) / (q i - q i') * q i' = q i' + ε := by
            field_simp; ring
          simp only [smul_eq_mul] at h1 h2
          rw [e1] at h1; rw [e2] at h2
          have : (q i - q i' - ε) / (q i - q i') + ε / (q i - q i') = 1 := by field_simp; ring
          have hsum : (q i - q i' - ε) / (q i - q i') * (q i * Real.log (q i)) +
              ε / (q i - q i') * (q i' * Real.log (q i')) +
              (ε / (q i - q i') * (q i * Real.log (q i)) +
                (q i - q i' - ε) / (q i - q i') * (q i' * Real.log (q i'))) =
              q i * Real.log (q i) + q i' * Real.log (q i') := by
            linear_combination (q i * Real.log (q i) + q i' * Real.log (q i')) * this
          linarith
        have hBle : ∀ i j, B i j ≤ 1 := by
          intro i j; rw [← hBcol j]; exact Finset.single_le_sum (fun i _ => hBnn i j) (Finset.mem_univ i)
        have hqle : ∀ i, q i ≤ n := by
          intro i; rw [hq]
          calc ∑ j, B i j ≤ ∑ _j : Fin n, (1:ℝ) := Finset.sum_le_sum (fun j _ => hBle i j)
            _ = n := by simp
        have hqsum : ∑ i, q i = n := by
          simp only [hq]; rw [Finset.sum_comm]; simp [hBcol]
        have hGam : ∀ (U : Finset (Fin n)) j, j ∉ SinkhornHall.Gamma A U → ∀ i ∈ U, ¬ 0 < A i j := by
          intro U j hj i hi h
          exact hj (by simp only [SinkhornHall.Gamma, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨i, hi, h⟩)
        have hcardG : ∀ U : Finset (Fin n), ∑ j, (if j ∈ SinkhornHall.Gamma A U then (1:ℝ) else 0) =
            (SinkhornHall.Gamma A U).card := by
          intro U; rw [Finset.sum_boole]; congr 2; ext j; simp
        have hsubG : ∀ U : Finset (Fin n), ∑ i ∈ U, q i ≤ (SinkhornHall.Gamma A U).card := by
          intro U
          clear * - hq hcardG hBcol hBnn hBz hGam
          simp only [hq]; rw [Finset.sum_comm, ← hcardG U]
          refine Finset.sum_le_sum fun j _ => ?_
          by_cases hj : j ∈ SinkhornHall.Gamma A U
          · rw [if_pos hj, ← hBcol j]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hBnn i j)
          · rw [if_neg hj]
            exact le_of_eq (Finset.sum_eq_zero fun i hi => hBz i j (hGam U j hj i hi))
        have hthr : ∀ U : Finset (Fin n), (∀ k ∈ U, ∀ k' ∉ U, q k < q k') →
            ∑ i ∈ U, q i = (SinkhornHall.Gamma A U).card := by
          intro U hU
          clear * - hU hq hcardG hBcol hBnn hBz hGam hKKT
          simp only [hq]; rw [Finset.sum_comm, ← hcardG U]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : j ∈ SinkhornHall.Gamma A U
          · rw [if_pos hj, ← hBcol j]
            refine Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => ?_)
            simp only [SinkhornHall.Gamma, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            obtain ⟨k, hk, hAk⟩ := hj
            by_contra hne
            have hpos' : 0 < B i j := lt_of_le_of_ne (hBnn i j) (Ne.symm hne)
            have := hKKT i k j hpos' hAk
            have := hU k hk i hi
            linarith
          · rw [if_neg hj]
            exact Finset.sum_eq_zero fun i hi => hBz i j (hGam U j hj i hi)
        -- level values are fractions
        have hlev : ∀ i, ∃ m : ℤ, q i * ((univ.filter (fun k => q k ≤ q i)).filter (fun k => ¬ q k < q i)).card = m := by
          intro i
          clear * - hthr
          set U := univ.filter (fun k => q k ≤ q i) with hUdef
          have hLU : U.filter (fun k => q k < q i) ⊆ U := Finset.filter_subset _ _
          have h1 := hthr U (by
            intro k hk k' hk'; simp [hUdef] at hk hk'; linarith)
          have h2 := hthr (U.filter (fun k => q k < q i)) (by
            intro k hk k' hk'; simp [hUdef] at hk hk'
            by_cases h : q k' ≤ q i
            · linarith [hk' h]
            · linarith)
          have h3 := Finset.sum_filter_add_sum_filter_not U (fun k => q k < q i) q
          have h4 : ∑ k ∈ U.filter (fun k => ¬ q k < q i), q k =
              ∑ k ∈ U.filter (fun k => ¬ q k < q i), q i := by
            refine Finset.sum_congr rfl fun k hk => ?_
            simp [hUdef] at hk; linarith
          rw [h4, Finset.sum_const, nsmul_eq_mul] at h3
          refine ⟨((SinkhornHall.Gamma A U).card : ℤ) - (SinkhornHall.Gamma A (U.filter (fun k => q k < q i))).card, ?_⟩
          push_cast
          linarith
        have hgap : ∀ i i', q i < q i' → q i' - q i ≥ 4 / (n:ℝ)^2 := by
          intro i i' hlt
          clear * - hlev hlt
          obtain ⟨m, hm⟩ := hlev i
          obtain ⟨m', hm'⟩ := hlev i'
          set E := (univ.filter (fun k => q k ≤ q i)).filter (fun k => ¬ q k < q i)
          set E' := (univ.filter (fun k => q k ≤ q i')).filter (fun k => ¬ q k < q i')
          have hiE : i ∈ E := by simp [E]
          have hiE' : i' ∈ E' := by simp [E']
          have hdisj : Disjoint E E' := by
            rw [Finset.disjoint_left]; intro k hk hk'; simp [E, E'] at hk hk'
            linarith [hk.1, hk.2, hk'.1, hk'.2]
          have hcard : E.card + E'.card ≤ n := by
            rw [← Finset.card_union_of_disjoint hdisj]
            exact (Finset.card_le_univ _).trans (by simp)
          have hd : (0:ℝ) < E.card := by exact_mod_cast Finset.card_pos.2 ⟨i, hiE⟩
          have hd' : (0:ℝ) < E'.card := by exact_mod_cast Finset.card_pos.2 ⟨i', hiE'⟩
          have hint : (0:ℝ) < (m' * E.card - m * E'.card : ℤ) := by
            push_cast; rw [← hm, ← hm']
            have := mul_pos (sub_pos.2 hlt) (mul_pos hd hd')
            linarith only [this]
          have hint1 : (1:ℝ) ≤ (m' * E.card - m * E'.card : ℤ) := by
            have : (0:ℤ) < m' * E.card - m * E'.card := by exact_mod_cast hint
            exact_mod_cast this
          push_cast at hint1; rw [← hm, ← hm'] at hint1
          have hcR : (E.card : ℝ) + E'.card ≤ n := by exact_mod_cast hcard
          have hn : (0:ℝ) < n := by linarith
          rw [ge_iff_le, div_le_iff₀ (by positivity)]
          have h4 : 4 * ((E.card:ℝ) * E'.card) ≤ (n:ℝ)^2 := by
            have := mul_le_mul hcR hcR (by positivity) (by positivity)
            linarith only [sq_nonneg ((E.card:ℝ) - E'.card), this]
          have h5 : (1:ℝ) ≤ (q i' - q i) * ((E.card:ℝ) * E'.card) := by linarith only [hint1]
          have h6 := mul_le_mul_of_nonneg_left h4 (sub_nonneg.2 hlt.le)
          linarith only [h5, h6]
        have hsd : ∀ U : Finset (Fin n), ∑ j ∈ univ \ SinkhornHall.Gamma A U, (1 : Fin n → ℝ) j =
            (n:ℝ) - (SinkhornHall.Gamma A U).card := by
          intro U; rw [Finset.sum_sdiff_eq_sub (Finset.subset_univ _)]; simp
        have hsp : ∀ U : Finset (Fin n), ((U.card : ℝ), (n:ℝ) - (SinkhornHall.Gamma A U).card) ∈ convS A 1 1 := by
          intro U
          apply subset_convexHull
          refine ⟨U, univ \ SinkhornHall.Gamma A U, ?_, ?_⟩
          · intro i hi j hj
            exact hGam U j (Finset.mem_sdiff.1 hj).2 i hi
          · rw [hsd U]; simp
        have hsp0 : ∀ U : Finset (Fin n), ((U.card : ℝ), (0:ℝ)) ∈ convS A 1 1 := by
          intro U
          apply subset_convexHull
          refine ⟨U, ∅, ?_, ?_⟩
          · intro i hi j hj; simp at hj
          · simp
        have hz : ((X.card : ℝ), (n:ℝ) - (SinkhornHall.Gamma A X).card) ∈ (convS A 1 1).extremePoints ℝ := by
          have := hX.2.2; rw [hsd X] at this; simpa using this
        rw [mem_extremePoints] at hz
        have hHB' : ((SinkhornHall.Gamma A X).card : ℝ) < X.card := by exact_mod_cast hHB
        have haN : (X.card : ℝ) ≤ n := by exact_mod_cast (Finset.card_le_univ X).trans (by simp)
        have hXne : X.Nonempty := by
          rw [← Finset.card_pos]; unfold SinkhornHall.IsHallBlocker at hHB; omega
        have hsep : ∀ i ∈ X, ∀ i' ∉ X, q i < q i' := by
          clear * - hsubG hthr hsp hsp0 hz hHB' haN hXne
          have hune : (univ : Finset (Fin n)).Nonempty := ⟨hXne.choose, Finset.mem_univ _⟩
          obtain ⟨kmax, -, hkmax⟩ := Finset.exists_max_image univ q hune
          set T := univ.filter (fun k => X.card ≤ (univ.filter (fun k' => q k' ≤ q k)).card) with hT
          have hTne : T.Nonempty := by
            refine ⟨kmax, ?_⟩
            simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and]
            have : univ.filter (fun k' => q k' ≤ q kmax) = univ := by
              ext k; simp [hkmax k (Finset.mem_univ k)]
            rw [this]; exact Finset.card_le_univ X |>.trans (by simp)
          obtain ⟨k0, hk0T, hk0min⟩ := Finset.exists_min_image T q hTne
          set v := q k0 with hv
          set U := univ.filter (fun k => q k ≤ v) with hUd
          set L := univ.filter (fun k => q k < v) with hLd
          have hUa : X.card ≤ U.card := by
            simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and] at hk0T; exact hk0T
          have hLa : L.card < X.card := by
            by_contra hcon; push Not at hcon
            have hLne : L.Nonempty := by
              rw [← Finset.card_pos]; exact lt_of_lt_of_le (Finset.card_pos.2 hXne) hcon
            obtain ⟨k1, hk1L, hk1max⟩ := Finset.exists_max_image L q hLne
            have hk1T : k1 ∈ T := by
              simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and]
              refine hcon.trans (Finset.card_le_card ?_)
              intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hk1max k hk
            have := hk0min k1 hk1T
            simp [hLd] at hk1L; linarith
          have hLU : L ⊆ U := by intro k hk; simp [hLd, hUd] at hk ⊢; linarith
          have hSU := hthr U (by intro k hk k' hk'; simp [hUd] at hk hk'; linarith)
          have hSL := hthr L (by intro k hk k' hk'; simp [hLd] at hk hk'; linarith)
          -- sum over U minus L
          have hUL : ∑ k ∈ U, q k = ∑ k ∈ L, q k + ((U.card:ℝ) - L.card) * v := by
            rw [← Finset.sum_sdiff hLU]
            have e1 : ∑ k ∈ U \ L, q k = ∑ k ∈ U \ L, v := by
              refine Finset.sum_congr rfl fun k hk => ?_
              simp [hLd, hUd] at hk; linarith
            have e2 := Finset.card_sdiff_add_card_eq_card hLU
            have e3 : ((U \ L).card : ℝ) = U.card - L.card := by
              rw [← e2]; push_cast; ring
            rw [e1, Finset.sum_const, nsmul_eq_mul, e3]; ring
          -- lower bound on sum over X
          have hXL : ∑ k ∈ L, q k + ((X.card:ℝ) - L.card) * v ≤ ∑ k ∈ X, q k := by
            rw [← Finset.sum_inter_add_sum_sdiff X L q, ← Finset.sum_inter_add_sum_sdiff L X q,
              Finset.inter_comm L X]
            have h1 : ((X \ L).card : ℝ) * v ≤ ∑ k ∈ X \ L, q k := by
              rw [← nsmul_eq_mul]; refine Finset.card_nsmul_le_sum _ _ _ fun k hk => ?_
              simp [hLd] at hk; exact hk.2
            have h2 : ∑ k ∈ L \ X, q k ≤ ((L \ X).card : ℝ) * v := by
              rw [← nsmul_eq_mul]; refine Finset.sum_le_card_nsmul _ _ _ fun k hk => ?_
              simp [hLd] at hk; exact hk.1.le
            have e1 := Finset.card_sdiff_add_card_inter X L
            have e2 := Finset.card_sdiff_add_card_inter L X
            rw [Finset.inter_comm L X] at e2
            have e1' : ((X \ L).card : ℝ) + (X ∩ L).card = X.card := by exact_mod_cast e1
            have e2' : ((L \ X).card : ℝ) + (X ∩ L).card = L.card := by exact_mod_cast e2
            have : ((X.card:ℝ) - L.card) * v = ((X \ L).card : ℝ) * v - ((L \ X).card : ℝ) * v := by
              rw [← e1', ← e2']; ring
            linarith
          have hXG := hsubG X
          set zy : ℝ := (n:ℝ) - (SinkhornHall.Gamma A X).card with hzy
          set wy : ℝ := (n:ℝ) - ∑ k ∈ L, q k - ((X.card:ℝ) - L.card) * v with hwy
          have hzw : zy ≤ wy := by simp only [hzy, hwy]; linarith
          have hzpos : 0 < zy := by simp only [hzy]; linarith
          have hLaR : (L.card : ℝ) < X.card := by exact_mod_cast hLa
          have hUaR : (X.card : ℝ) ≤ U.card := by exact_mod_cast hUa
          have hPm := hsp L
          have hPp := hsp U
          rw [← hSL] at hPm; rw [← hSU] at hPp
          -- w in convS
          set t : ℝ := ((X.card:ℝ) - L.card) / ((U.card:ℝ) - L.card) with ht
          have hULpos : (0:ℝ) < (U.card:ℝ) - L.card := by linarith
          have ht0 : 0 < t := div_pos (by linarith) hULpos
          have ht1 : t ≤ 1 := by rw [ht, div_le_one hULpos]; linarith
          have hwcomb : (1 - t) • ((L.card:ℝ), (n:ℝ) - ∑ k ∈ L, q k) + t • ((U.card:ℝ), (n:ℝ) - ∑ k ∈ U, q k)
              = ((X.card:ℝ), wy) := by
            rw [hUL]
            ext
            · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, ht]; field_simp; ring
            · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, ht, hwy]; field_simp; ring
          have hw : ((X.card:ℝ), wy) ∈ convS A 1 1 := by
            rw [← hwcomb]
            exact (convex_convexHull ℝ _) hPm hPp (by linarith) ht0.le (by ring)
          rcases lt_or_eq_of_le hzw with hlt | heq
          · exfalso
            have hseg : ((X.card : ℝ), zy) ∈ openSegment ℝ ((X.card:ℝ), (0:ℝ)) ((X.card:ℝ), wy) := by
              refine ⟨1 - zy / wy, zy / wy, ?_, ?_, by ring, ?_⟩
              · rw [sub_pos, div_lt_one (by linarith)]; exact hlt
              · exact div_pos hzpos (by linarith)
              · ext
                · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring
                · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
                  have : wy ≠ 0 := by linarith
                  field_simp; ring
            have := (hz.2 _ (hsp0 X) _ hw hseg).1
            have := congrArg Prod.snd this
            simp at this; linarith
          · rcases lt_or_eq_of_le hUaR with hlt2 | heq2
            · exfalso
              have ht1' : t < 1 := by rw [ht, div_lt_one hULpos]; linarith
              have hseg : ((X.card : ℝ), zy) ∈ openSegment ℝ ((L.card:ℝ), (n:ℝ) - ∑ k ∈ L, q k)
                  ((U.card:ℝ), (n:ℝ) - ∑ k ∈ U, q k) := by
                refine ⟨1 - t, t, by linarith, ht0, by ring, ?_⟩
                rw [hwcomb, heq]
              have := (hz.2 _ hPm _ hPp hseg).1
              have := congrArg Prod.fst this
              simp at this; linarith
            · -- X = U
              have hGU : ((SinkhornHall.Gamma A X).card : ℝ) = ∑ k ∈ U, q k := by
                rw [hUL, ← heq2]; simp only [hzy, hwy] at heq; linarith
              have hXU : X ⊆ U := by
                intro k hk
                by_contra hkU
                have hlt3 : ∑ k ∈ U, q k < ∑ k ∈ X, q k := by
                  rw [← Finset.sum_inter_add_sum_sdiff X U q, ← Finset.sum_inter_add_sum_sdiff U X q,
                    Finset.inter_comm U X]
                  have h1 : ((X \ U).card : ℝ) * v < ∑ k ∈ X \ U, q k := by
                    rw [← nsmul_eq_mul, ← Finset.sum_const]
                    refine Finset.sum_lt_sum (fun k hk => ?_) ⟨k, Finset.mem_sdiff.2 ⟨hk, hkU⟩, ?_⟩
                    · simp [hUd] at hk; exact hk.2.le
                    · simp [hUd] at hkU; exact hkU
                  have h2 : ∑ k ∈ U \ X, q k ≤ ((U \ X).card : ℝ) * v := by
                    rw [← nsmul_eq_mul]; refine Finset.sum_le_card_nsmul _ _ _ fun k hk => ?_
                    simp [hUd] at hk; exact hk.1
                  have e1 := Finset.card_sdiff_add_card_inter X U
                  have e2 := Finset.card_sdiff_add_card_inter U X
                  rw [Finset.inter_comm U X] at e2
                  have e3 : (X \ U).card = (U \ X).card := by
                    have : X.card = U.card := by exact_mod_cast heq2
                    omega
                  rw [e3] at h1
                  linarith
                linarith
              have hXU' : X = U := Finset.eq_of_subset_of_card_le hXU (by exact_mod_cast heq2.symm.le)
              intro i hi i' hi'
              rw [hXU'] at hi hi'
              simp [hUd] at hi hi'
              linarith
        obtain ⟨T, hT⟩ : ∃ T : ℕ → ℝ, ∀ k, T k = ∑ i, ∑ j, (B i j * Real.log (B i j) - B i j * Real.log (M k i j)) :=
          ⟨_, fun _ => rfl⟩
        have hBsupp : ∀ i j, 0 < B i j → 0 < A i j := by
          intro i j h; by_contra h'; rw [hBz i j h'] at h; exact lt_irrefl _ h
        have hR1 : ∀ k, T k - T (k+1) = -∑ j, Real.log (c k j) - ∑ i, q i * Real.log (p (k+1) i) := by
          intro k
          clear * - hBz hM hNs hMpos hc_pos hp_pos hT hBcol hq
          have hent : ∀ i j, (B i j * Real.log (B i j) - B i j * Real.log (M k i j)) -
              (B i j * Real.log (B i j) - B i j * Real.log (M (k+1) i j)) =
              -(B i j * Real.log (c k j)) - B i j * Real.log (p (k+1) i) := by
            intro i j
            by_cases h : 0 < A i j
            · have e : M (k+1) i j = M k i j / c k j / p (k+1) i := by rw [hM, hNs]
              rw [e, Real.log_div (div_pos (hMpos k i j h) (hc_pos k j)).ne' (hp_pos (k+1) i).ne',
                Real.log_div (hMpos k i j h).ne' (hc_pos k j).ne']
              ring
            · rw [hBz i j h]; simp
          rw [hT, hT, ← Finset.sum_sub_distrib]
          simp_rw [← Finset.sum_sub_distrib, hent]
          simp only [Finset.sum_sub_distrib]
          have e1 : ∑ i, ∑ j, -(B i j * Real.log (c k j)) = -∑ j, Real.log (c k j) := by
            rw [Finset.sum_comm]; simp_rw [Finset.sum_neg_distrib, ← Finset.sum_mul, hBcol, one_mul]
          have e2 : ∑ i, ∑ j, B i j * Real.log (p (k+1) i) = ∑ i, q i * Real.log (p (k+1) i) := by
            simp_rw [← Finset.sum_mul, ← hq]
          rw [e1, e2]
        have hR2 : ∀ k, ∑ i, q i * Real.log (p k i) ≤ f q := by
          intro k
          clear * - hf key hqnn hp_pos hpsum hqsum
          rw [hf]
          have h := Finset.sum_le_sum (fun i (_ : i ∈ univ) =>
            key (q i) (p k i) (hqnn i) (hp_pos k i).le (fun _ => hp_pos k i))
          rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hpsum, hqsum, sub_self] at h
          linarith
        have hR3 : ∀ k, f (p (k+1)) ≤ -∑ j, Real.log (c k j) := by
          intro k
          clear * - key hNnn hp_pos hMpos hNs hc_pos hpos hMz hMrow hp hf hNcol
          have hent : ∀ i j, N (k+1) i j * (Real.log (p (k+1) i) + Real.log (c k j)) ≤
              p (k+1) i * M k i j - N (k+1) i j := by
            intro i j
            by_cases h : 0 < A i j
            · have hk := key (N (k+1) i j) (p (k+1) i * M k i j) (hNnn _ i j)
                (mul_pos (hp_pos _ i) (hMpos k i j h)).le (fun _ => mul_pos (hp_pos _ i) (hMpos k i j h))
              have e : Real.log (N (k+1) i j) = Real.log (M k i j) - Real.log (c k j) := by
                rw [hNs, Real.log_div (hMpos k i j h).ne' (hc_pos k j).ne']
              rw [Real.log_mul (hp_pos _ i).ne' (hMpos k i j h).ne', e] at hk
              linarith
            · rw [(hpos (k+1)).2 i j h, hMz k i j h]; simp
          have h := Finset.sum_le_sum (fun i (_ : i ∈ univ) => Finset.sum_le_sum (fun j (_ : j ∈ univ) => hent i j))
          have e1 : ∑ i, ∑ j, (p (k+1) i * M k i j - N (k+1) i j) = 0 := by
            simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hMrow, mul_one, ← hp, sub_self]
          have e2 : ∑ i, ∑ j, N (k+1) i j * (Real.log (p (k+1) i) + Real.log (c k j)) =
              f (p (k+1)) + ∑ j, Real.log (c k j) := by
            simp_rw [mul_add, Finset.sum_add_distrib]
            rw [hf]
            congr 1
            · simp_rw [← Finset.sum_mul, ← hp]
            · rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul, hNcol, one_mul]
          rw [e1, e2] at h
          linarith
        have hR4 : ∀ k, -∑ j, Real.log (c k j) ≤ f (p k) := by
          intro k
          clear * - key hNnn hpos hNs hM hp_pos hc_pos hp hpsum hf hNcol
          have hent : ∀ i j, N k i j - N (k+1) i j ≤
              N k i j * (Real.log (p k i) + Real.log (c k j)) := by
            intro i j
            by_cases h : 0 < A i j
            · have hk := key (N k i j) (N (k+1) i j) (hNnn _ i j) (hNnn _ i j)
                (fun _ => (hpos (k+1)).1 i j h)
              have e : Real.log (N (k+1) i j) = Real.log (N k i j) - Real.log (p k i) - Real.log (c k j) := by
                rw [hNs, hM, Real.log_div (div_pos ((hpos k).1 i j h) (hp_pos k i)).ne' (hc_pos k j).ne',
                  Real.log_div ((hpos k).1 i j h).ne' (hp_pos k i).ne']
              rw [e] at hk
              linarith
            · rw [(hpos (k+1)).2 i j h, (hpos k).2 i j h]; simp
          have h := Finset.sum_le_sum (fun i (_ : i ∈ univ) => Finset.sum_le_sum (fun j (_ : j ∈ univ) => hent i j))
          have e1 : ∑ i, ∑ j, (N k i j - N (k+1) i j) = 0 := by
            simp_rw [Finset.sum_sub_distrib, ← hp, hpsum, sub_self]
          have e2 : ∑ i, ∑ j, N k i j * (Real.log (p k i) + Real.log (c k j)) =
              f (p k) + ∑ j, Real.log (c k j) := by
            simp_rw [mul_add, Finset.sum_add_distrib]
            rw [hf]
            congr 1
            · simp_rw [← Finset.sum_mul, ← hp]
            · rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul, hNcol, one_mul]
          rw [e1, e2] at h
          linarith
        have hR5 : ∀ k, 0 ≤ T k := by
          intro k
          clear * - hT key hBnn hMnn hMpos hBsupp hMrow hq hqsum
          rw [hT]
          have h := Finset.sum_le_sum (fun i (_ : i ∈ univ) => Finset.sum_le_sum (fun j (_ : j ∈ univ) =>
            key (B i j) (M k i j) (hBnn i j) (hMnn k i j) (fun hb => hMpos k i j (hBsupp i j hb))))
          have e1 : ∑ i, ∑ j, (M k i j - B i j) = 0 := by
            simp_rw [Finset.sum_sub_distrib, hMrow, ← hq, hqsum]; simp
          rw [e1] at h
          have : ∑ i, ∑ j, (B i j * Real.log (B i j) - B i j * Real.log (M k i j)) =
              -∑ i, ∑ j, (B i j * Real.log (M k i j) - B i j * Real.log (B i j)) := by
            simp_rw [← Finset.sum_neg_distrib, neg_sub]
          linarith
        have htel : ∀ m : ℕ, (m:ℝ) * (f (p m) - f q) ≤ T 0 - T m := by
          intro m
          clear * - hR1 hR2 hR3 hR4
          induction m with
          | zero => simp
          | succ m ih =>
            have h1 := hR1 m
            have h2 := hR2 (m+1)
            have h3 := hR3 m
            have h4 := hR4 m
            have hmono : f (p (m+1)) ≤ f (p m) := by linarith only [h3, h4]
            have h5 : (m:ℝ) * (f (p (m+1)) - f q) ≤ (m:ℝ) * (f (p m) - f q) :=
              mul_le_mul_of_nonneg_left (by linarith only [hmono]) (Nat.cast_nonneg m)
            push_cast
            linarith only [ih, h1, h2, h3, h5]
        -- Amin / Amax
        have hn1 : (1:ℝ) ≤ n := by
          have : 0 < n := by
            obtain ⟨x, _⟩ := hXne; exact Fin.pos x
          exact_mod_cast this
        have hSfin : {a : ℝ | ∃ i j, 0 < A i j ∧ A i j = a}.Finite := by
          refine (Set.finite_range (fun pr : Fin n × Fin n => A pr.1 pr.2)).subset ?_
          rintro a ⟨i, j, -, rfl⟩; exact ⟨(i, j), rfl⟩
        have hSne : {a : ℝ | ∃ i j, 0 < A i j ∧ A i j = a}.Nonempty := by
          obtain ⟨x, _⟩ := hXne; obtain ⟨j, hj⟩ := hrow x; exact ⟨_, x, j, hj, rfl⟩
        have hAminmem := hSne.csInf_mem hSfin
        have hAmin_le : ∀ i j, 0 < A i j → SinkhornHall.Amin A ≤ A i j := fun i j h =>
          csInf_le ⟨0, fun a ⟨_, _, h', e⟩ => e ▸ h'.le⟩ ⟨i, j, h, rfl⟩
        have hTfin : {a : ℝ | ∃ i j, A i j = a}.Finite := by
          refine (Set.finite_range (fun pr : Fin n × Fin n => A pr.1 pr.2)).subset ?_
          rintro a ⟨i, j, rfl⟩; exact ⟨(i, j), rfl⟩
        have hle_Amax : ∀ i j, A i j ≤ SinkhornHall.Amax A := fun i j => le_csSup hTfin.bddAbove ⟨i, j, rfl⟩
        obtain ⟨i0, j0, hA0, hA0e⟩ := hAminmem
        have hAminpos : 0 < SinkhornHall.Amin A := by unfold SinkhornHall.Amin; rw [← hA0e]; exact hA0
        have hAminAmax : SinkhornHall.Amin A ≤ SinkhornHall.Amax A := by
          unfold SinkhornHall.Amin; rw [← hA0e]; exact hle_Amax i0 j0
        have hAmaxpos : 0 < SinkhornHall.Amax A := lt_of_lt_of_le hAminpos hAminAmax
        set R : ℝ := (n:ℝ) * SinkhornHall.Amax A / SinkhornHall.Amin A with hRdef
        have hR1 : 1 ≤ R := by
          rw [hRdef, le_div_iff₀ hAminpos]
          have := mul_le_mul_of_nonneg_right hn1 hAmaxpos.le
          linarith only [this, hAminAmax]
        have hRpos : 0 < R := by linarith
        have hLnn : 0 ≤ Real.log R := Real.log_nonneg hR1
        have hRinv : R⁻¹ ≤ 1 / n := by
          rw [hRdef, inv_div, div_le_div_iff₀ (by positivity) (by positivity)]
          have := mul_le_mul_of_nonneg_right hAminAmax (show (0:ℝ) ≤ n by linarith only [hn1])
          linarith only [this]
        have hM0 : ∀ i j, 0 < A i j → (R^2)⁻¹ ≤ M 0 i j := by
          intro i j h
          clear * - h hN0 hRdef hle_Amax hA hAmin_le hcolA hM hNnn hp_pos hple hRinv hRpos hn1
          have hcs : ∑ i', A i' j ≤ n * SinkhornHall.Amax A := by
            calc ∑ i', A i' j ≤ ∑ _i' : Fin n, SinkhornHall.Amax A := Finset.sum_le_sum fun i' _ => hle_Amax i' j
              _ = n * SinkhornHall.Amax A := by simp
          have hN0' : R⁻¹ ≤ N 0 i j := by
            rw [hN0, hRdef, inv_div]
            exact div_le_div₀ (hA i j) (hAmin_le i j h) (hcolA j) hcs
          have hM0' : N 0 i j / n ≤ M 0 i j := by
            rw [hM]; exact div_le_div_of_nonneg_left (hNnn 0 i j) (hp_pos 0 i) (hple 0 i)
          have hRinv0 : 0 ≤ R⁻¹ := inv_nonneg.2 hRpos.le
          have : (R^2)⁻¹ ≤ R⁻¹ / n := by
            rw [pow_two, mul_inv, div_eq_mul_one_div]
            exact mul_le_mul_of_nonneg_left hRinv hRinv0
          have : R⁻¹ / n ≤ N 0 i j / n := div_le_div_of_nonneg_right hN0' (by linarith)
          linarith
        have hT0 : T 0 ≤ 2 * n * Real.log R := by
          clear * - hT hBnn hBle hBsupp hM0 hRpos hq hqsum
          rw [hT]
          have hent : ∀ i j, B i j * Real.log (B i j) - B i j * Real.log (M 0 i j) ≤ B i j * (2 * Real.log R) := by
            intro i j
            have h1 : B i j * Real.log (B i j) ≤ 0 := Real.mul_log_nonpos (hBnn i j) (hBle i j)
            by_cases hb : 0 < B i j
            · have hA' := hBsupp i j hb
              have h2 : Real.log ((R^2)⁻¹) ≤ Real.log (M 0 i j) :=
                Real.log_le_log (by positivity) (hM0 i j hA')
              rw [Real.log_inv, Real.log_pow] at h2
              push_cast at h2
              have h3 := mul_le_mul_of_nonneg_left h2 (hBnn i j)
              linarith only [h1, h3]
            · have : B i j = 0 := le_antisymm (not_lt.1 hb) (hBnn i j)
              rw [this]; simp
          calc ∑ i, ∑ j, (B i j * Real.log (B i j) - B i j * Real.log (M 0 i j))
              ≤ ∑ i, ∑ j, B i j * (2 * Real.log R) :=
                Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hent i j
            _ = 2 * n * Real.log R := by
                simp_rw [← Finset.sum_mul, ← hq, hqsum]; ring
        have hnpos : (0:ℝ) < n := by linarith
        have hℓ' : 16 * (n:ℝ)^6 * Real.log R < ℓ := hℓ
        have hℓpos : (0:ℝ) < ℓ := lt_of_le_of_lt (mul_nonneg (by positivity) hLnn) hℓ'
        have hδ : 8 * (n:ℝ)^5 * (f (p ℓ) - f q) < 1 := by
          have h1 := htel ℓ
          have h2 := hR5 ℓ
          have h3 : (ℓ:ℝ) * (f (p ℓ) - f q) ≤ 2 * n * Real.log R := by linarith only [h1, h2, hT0]
          have h4 : (ℓ:ℝ) * (8 * (n:ℝ)^5 * (f (p ℓ) - f q)) < ℓ * 1 := by
            have h5 : 8 * (n:ℝ)^5 * ((ℓ:ℝ) * (f (p ℓ) - f q)) ≤ 8 * (n:ℝ)^5 * (2 * n * Real.log R) :=
              mul_le_mul_of_nonneg_left h3 (by positivity)
            have e1 : (ℓ:ℝ) * (8 * (n:ℝ)^5 * (f (p ℓ) - f q)) = 8 * (n:ℝ)^5 * ((ℓ:ℝ) * (f (p ℓ) - f q)) := by ring
            have e2 : 8 * (n:ℝ)^5 * (2 * n * Real.log R) = 16 * (n:ℝ)^6 * Real.log R := by ring
            rw [e1, mul_one]; linarith only [h5, e2, hℓ']
          exact lt_of_mul_lt_mul_left h4 hℓpos.le
        -- midpoint
        have hmidK : (fun i j => (N ℓ i j + B i j) / 2) ∈ K := by
          rw [hK]
          refine ⟨fun i j => by have := hNnn ℓ i j; have := hBnn i j; positivity, fun i j h => ?_, fun j => ?_⟩
          · simp [(hpos ℓ).2 i j h, hBz i j h]
          · rw [← Finset.sum_div, Finset.sum_add_distrib, hNcol, hBcol]; norm_num
        have hmid := hmin _ hmidK
        have hrsm : (fun i => ∑ j, (N ℓ i j + B i j) / 2) = fun i => (p ℓ i + q i) / 2 := by
          funext i; rw [← Finset.sum_div, Finset.sum_add_distrib, ← hp, ← hq]
        rw [hrsm] at hmid
        have hg : ∀ i, (p ℓ i - q i)^2 ≤ 8 * n * (p ℓ i * Real.log (p ℓ i) + q i * Real.log (q i) -
            2 * ((p ℓ i + q i) / 2 * Real.log ((p ℓ i + q i) / 2))) :=
          fun i => hSC _ _ (hp_pos ℓ i).le (hqnn i) (hple ℓ i) (hqle i)
        have hgnn : ∀ i, 0 ≤ p ℓ i * Real.log (p ℓ i) + q i * Real.log (q i) -
            2 * ((p ℓ i + q i) / 2 * Real.log ((p ℓ i + q i) / 2)) := by
          intro i
          have := hg i
          by_contra hneg; push Not at hneg
          have : 8 * (n:ℝ) * (p ℓ i * Real.log (p ℓ i) + q i * Real.log (q i) -
            2 * ((p ℓ i + q i) / 2 * Real.log ((p ℓ i + q i) / 2))) < 0 := by
            exact mul_neg_of_pos_of_neg (by positivity) hneg
          linarith only [hg i, this, sq_nonneg (p ℓ i - q i)]
        have hgsum : ∑ i, (p ℓ i * Real.log (p ℓ i) + q i * Real.log (q i) -
            2 * ((p ℓ i + q i) / 2 * Real.log ((p ℓ i + q i) / 2))) ≤ f (p ℓ) - f q := by
          simp only [hf] at hmid ⊢
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
          linarith only [hmid]
        have hclose : ∀ i, |p ℓ i - q i| < 1 / (n:ℝ)^2 := by
          intro i
          have h1 := Finset.single_le_sum (fun i _ => hgnn i) (Finset.mem_univ i)
          have h2 := hg i
          have h3 : (p ℓ i - q i)^2 < (1 / (n:ℝ)^2)^2 := by
            have : (p ℓ i - q i)^2 * (n:ℝ)^4 < 1 := by
              have h4 : (p ℓ i - q i)^2 ≤ 8 * n * (f (p ℓ) - f q) := by
                have := mul_le_mul_of_nonneg_left (h1.trans hgsum) (show (0:ℝ) ≤ 8 * n by positivity)
                linarith only [this, h2]
              have h5 := mul_le_mul_of_nonneg_right h4 (show (0:ℝ) ≤ (n:ℝ)^4 by positivity)
              linarith only [h5, hδ]
            rw [div_pow, one_pow, ← pow_mul, lt_div_iff₀ (by positivity)]
            simpa using this
          exact abs_lt_of_sq_lt_sq h3 (by positivity)
        have hpX : ∀ i ∈ X, ∀ i' ∉ X, p ℓ i < p ℓ i' := by
          intro i hi i' hi'
          have h1 := hgap i i' (hsep i hi i' hi')
          have h2 := abs_lt.1 (hclose i)
          have h3 := abs_lt.1 (hclose i')
          have : (4:ℝ) / (n:ℝ)^2 = 4 * (1 / (n:ℝ)^2) := by ring
          have h5 : (0:ℝ) < 1 / (n:ℝ)^2 := by positivity
          linarith only [h1, h2, h3, this, h5]
        -- sorting
        have hpl : (fun i => ∑ j, sinkhornN A 1 1 ℓ i j) = p ℓ := by
          funext i; rw [hp]; simp [hN]
        rw [hpl] at hσ
        have hdown : ∀ t t' : Fin n, σ t ∈ X → σ t' ∉ X → t < t' := by
          intro t t' ht ht'
          by_contra hc; push Not at hc
          have := hσ hc
          simp only [Function.comp] at this
          linarith only [this, hpX _ ht _ ht']
        have hSc : (univ.filter (fun t => σ t ∈ X)).card = X.card := by
          have : univ.filter (fun t => σ t ∈ X) = X.image σ.symm := by
            ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · intro h; exact ⟨σ t, h, by simp⟩
            · rintro ⟨x, hx, rfl⟩; simpa using hx
          rw [this, Finset.card_image_of_injective _ σ.symm.injective]
        have hiff : ∀ t : Fin n, σ t ∈ X ↔ (t : ℕ) < X.card := by
          intro t
          constructor
          · intro ht
            have hsub : Finset.Iic t ⊆ univ.filter (fun t => σ t ∈ X) := by
              intro t' ht'
              simp only [Finset.mem_Iic] at ht'
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              by_contra hn
              exact absurd (hdown t t' ht hn) (not_lt.2 ht')
            have := Finset.card_le_card hsub
            rw [Fin.card_Iic, hSc] at this
            omega
          · intro ht
            by_contra hn
            have hsub : univ.filter (fun t => σ t ∈ X) ⊆ Finset.Iio t := by
              intro t' ht'
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht'
              simp only [Finset.mem_Iio]
              exact hdown t' t ht' hn
            have := Finset.card_le_card hsub
            rw [Fin.card_Iio, hSc] at this
            omega
        refine ⟨X.card, (Finset.card_le_univ X).trans (by simp), ?_⟩
        ext x
        unfold sortPrefix
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hx
          exact ⟨σ.symm x, (hiff _).1 (by simpa using hx), by simp⟩
        · rintro ⟨t, ht, rfl⟩
          exact (hiff t).2 ht
