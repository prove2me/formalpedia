-- Prove2me | solution 1 for MultiStageAlloc.Supplement.corollary_1
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:10:24.071717+00:00
-- url     : https://prove2.me/submissions/bb1afdd8-dac1-48cc-ab10-cfa3d63ffbfd

import Mathlib
import Definitions.hex_32.hex_38.Def_MultiStageAlloc_Supplement_StageProgramMCA

open MultiStageAlloc
open MultiStageAlloc.Supplement

/-- **Corollary 1.** Feng & Niazadeh, *Batching and Optimal Multi-stage Bipartite Allocations*,
arXiv:2211.16581v1, p.28. Fix `k ∈ [K - 1]` and let `(x, y, z)` be an optimal solution of
(P^MCA_k). For every advertiser `j` and `τ ∈ [T]`:
* (Distribution Monotonicity) `H_{j,τ}(x, y) ≥ ∑_{τ' ≥ τ} η^(k-1)_{j,τ'}`;
* (Only Disposing Smallest)
  `∑_{τ' ≥ τ} (η^(k-1)_{j,τ'} - y_{j,τ'}) = ∑_{τ' ≥ τ} (η^(k-1)_{j,τ'} - y_{j,τ'}) · f_k(H_{j,τ}(x, y))`.

**Formalization Note.** The page prints the first summand as `η^(k-1)_{j,τ}`, with the summation
index `τ'` unused; it is read as `η^(k-1)_{j,τ'}`, matching the second bullet and the identity
`H_{j,τ}(x^(k), y^(k)) = ∑_{τ' ≥ τ} η^(k)_{j,τ'}` of p.27. Sums over `τ' ≥ τ` run over
`τ ≤ τ' ≤ T`. The state `η` is any vector with `η ≥ 0` and `∑_{τ ∈ [T]} η_{j,τ} ≤ 1` for each `j`,
which every state `η^(k-1)` of a run of Algorithm 2 satisfies. `f_k = regPoly K k`. -/
theorem solution {U C V : Type*} [Fintype U] [Fintype C] [Fintype V] {K : ℕ}
    (I : MCAInstance U C V K) (k : ℕ) (hk1 : 1 ≤ k) (hkK : k < K) (η : V → ℕ → ℝ)
    (hη0 : ∀ j τ, τ ∈ Finset.Icc 1 I.T → 0 ≤ η j τ)
    (hη1 : ∀ j, ∑ τ ∈ Finset.Icc 1 I.T, η j τ ≤ 1)
    (x : U → C → V → ℝ) (y : V → ℕ → ℝ) (z : U → C → ℝ)
    (hopt : IsMCAStageOptimal I k η x y z) :
    ∀ j τ, τ ∈ Finset.Icc 1 I.T →
      (∑ τ' ∈ Finset.Icc τ I.T, η j τ') ≤ levelH I k x y j τ ∧
      ∑ τ' ∈ Finset.Icc τ I.T, (η j τ' - y j τ') =
        ∑ τ' ∈ Finset.Icc τ I.T, (η j τ' - y j τ') * regPoly K k (levelH I k x y j τ) := by
          classical
          obtain ⟨hfeas, hbest⟩ := hopt
          obtain ⟨hx0, hy0, hz0, hxb, hzb, hcap, hzc, hxξ, hyη⟩ := hfeas
          have hfeasxy : MCAStageFeasible I k η x y z := ⟨hx0, hy0, hz0, hxb, hzb, hcap, hzc, hxξ, hyη⟩
          have hwmono : ∀ a b, a < b → b ≤ I.T → I.wgrid a < I.wgrid b := by
            intro a b hab hb
            induction b with
            | zero => omega
            | succ n ih =>
              rcases Nat.lt_succ_iff_lt_or_eq.mp hab with h | h
              · exact (ih h (by omega)).trans (I.wgrid_lt n (by omega))
              · subst h; exact I.wgrid_lt a (by omega)
          have hwle : ∀ a b, a ≤ b → b ≤ I.T → I.wgrid a ≤ I.wgrid b := by
            intro a b hab hb
            rcases eq_or_lt_of_le hab with h | h
            · rw [h]
            · exact (hwmono a b h hb).le
          have hΔpos : ∀ σ ∈ Finset.Icc 1 I.T, 0 < I.wgrid σ - I.wgrid (σ - 1) := by
            intro σ hσ
            rw [Finset.mem_Icc] at hσ
            have := hwmono (σ - 1) σ (by omega) hσ.2
            linarith
          have htele : ∀ ρ, ∑ σ ∈ Finset.Icc 1 ρ, (I.wgrid σ - I.wgrid (σ - 1)) = I.wgrid ρ := by
            intro ρ
            induction ρ with
            | zero => simp [I.wgrid_zero]
            | succ n ih =>
              rw [Finset.sum_Icc_succ_top (by omega), ih]
              simp
          set m : ℝ := ((K - k : ℕ) : ℝ) with hm
          have hm1 : (1:ℝ) ≤ m := by
            rw [hm]; exact_mod_cast (by omega : 1 ≤ K - k)
          have hmpos : (0:ℝ) < m := by linarith
          have hf : ∀ t, regPoly K k t = (1 - (1 - t) / m) ^ (K - k) := by
            intro t; rw [regPoly, if_pos hkK]
          have hcont : Continuous (regPoly K k) := by
            rw [show regPoly K k = fun t => (1 - (1 - t) / m) ^ (K - k) from funext hf]
            fun_prop
          have hbase : ∀ t, 0 ≤ t → t ≤ 1 → 0 ≤ 1 - (1 - t) / m ∧ 1 - (1 - t) / m ≤ 1 := by
            intro t h0 h1
            constructor
            · have : (1 - t) / m ≤ 1 := by rw [div_le_one hmpos]; linarith
              linarith
            · have : 0 ≤ (1 - t) / m := div_nonneg (by linarith) hmpos.le
              linarith
          have hfmono : ∀ s t, 0 ≤ s → s ≤ t → t ≤ 1 → regPoly K k s ≤ regPoly K k t := by
            intro s t hs hst ht
            rw [hf, hf]
            apply pow_le_pow_left₀ (hbase s hs (by linarith)).1
            have : (1 - t) / m ≤ (1 - s) / m := div_le_div_of_nonneg_right (by linarith) hmpos.le
            linarith
          have hfle1 : ∀ t, 0 ≤ t → t ≤ 1 → regPoly K k t ≤ 1 := by
            intro t h0 h1
            rw [hf]
            exact pow_le_one₀ (hbase t h0 h1).1 (hbase t h0 h1).2
          have hflt1 : ∀ t, 0 ≤ t → t < 1 → regPoly K k t < 1 := by
            intro t h0 h1
            rw [hf]
            apply pow_lt_one₀ (hbase t h0 h1.le).1
            · have : 0 < (1 - t) / m := div_pos (by linarith) hmpos
              linarith
            · omega
          have hf1 : regPoly K k 1 = 1 := by rw [hf]; simp
          have hG : ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 →
              (b - a) * (1 - regPoly K k b) ≤ (b - regF K k b) - (a - regF K k a) := by
            intro a b ha hab hb
            have hint : regF K k b - regF K k a = ∫ t in a..b, regPoly K k t := by
              unfold regF
              exact intervalIntegral.integral_interval_sub_left (hcont.intervalIntegrable _ _)
                (hcont.intervalIntegrable _ _)
            have hle : (∫ t in a..b, regPoly K k t) ≤ ∫ t in a..b, regPoly K k b :=
              intervalIntegral.integral_mono_on hab (hcont.intervalIntegrable _ _) intervalIntegrable_const
                (fun t ht => hfmono t b (le_trans ha ht.1) ht.2 hb)
            rw [intervalIntegral.integral_const, smul_eq_mul] at hle
            have e : (b - a) * (1 - regPoly K k b) = (b - a) - (b - a) * regPoly K k b := by ring
            linarith
          have hlin : ∀ (x : U → C → V → ℝ) (y : V → ℕ → ℝ) j,
              ∑ σ ∈ Finset.Icc 1 I.T, (I.wgrid σ - I.wgrid (σ - 1)) * levelH I k x y j σ =
                (∑ i ∈ batchSet I k, ∑ c, I.price i c j * x i c j) +
                  ∑ σ ∈ Finset.Icc 1 I.T, I.wgrid σ * y j σ := by
            intro x y j
            unfold levelH
            simp only [mul_add, Finset.sum_add_distrib]
            congr 1
            · simp only [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl (fun i _ => ?_)
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl (fun c _ => ?_)
              obtain ⟨ρ, hρ, hp⟩ := I.price_mem i c j
              rw [hp]
              have hρm := Finset.mem_Icc.mp hρ
              have hfil : (Finset.Icc 1 I.T).filter (fun σ => I.wgrid σ ≤ I.wgrid ρ) = Finset.Icc 1 ρ := by
                ext σ
                simp only [Finset.mem_filter, Finset.mem_Icc]
                constructor
                · rintro ⟨⟨h1, h2⟩, h3⟩
                  refine ⟨h1, ?_⟩
                  by_contra hc
                  have := hwmono ρ σ (by omega) h2
                  linarith
                · rintro ⟨h1, h2⟩
                  exact ⟨⟨h1, by omega⟩, hwle σ ρ h2 hρm.2⟩
              calc ∑ σ ∈ Finset.Icc 1 I.T, (I.wgrid σ - I.wgrid (σ - 1)) *
                    (if I.wgrid σ ≤ I.wgrid ρ then x i c j else 0)
                  = ∑ σ ∈ Finset.Icc 1 I.T, if I.wgrid σ ≤ I.wgrid ρ then
                      (I.wgrid σ - I.wgrid (σ - 1)) * x i c j else 0 := by
                    refine Finset.sum_congr rfl (fun σ _ => ?_); split_ifs <;> simp
                _ = ∑ σ ∈ Finset.Icc 1 ρ, (I.wgrid σ - I.wgrid (σ - 1)) * x i c j := by
                    rw [← Finset.sum_filter, hfil]
                _ = I.wgrid ρ * x i c j := by rw [← Finset.sum_mul, htele]
            · simp only [Finset.mul_sum]
              rw [Finset.sum_comm' (t' := Finset.Icc 1 I.T) (s' := fun σ' => Finset.Icc 1 σ')]
              · refine Finset.sum_congr rfl (fun σ' _ => ?_)
                rw [← Finset.sum_mul, htele]
              · intro σ σ'
                simp only [Finset.mem_Icc]
                omega
          have hobj : ∀ (x : U → C → V → ℝ) (y : V → ℕ → ℝ), mcaStageObj I k η x y =
              ∑ j, ∑ σ ∈ Finset.Icc 1 I.T, (I.wgrid σ - I.wgrid (σ - 1)) *
                (levelH I k x y j σ - regF K k (levelH I k x y j σ)) -
              ∑ j, ∑ σ ∈ Finset.Icc 1 I.T, I.wgrid σ * η j σ := by
            intro x y
            unfold mcaStageObj
            simp only [mul_sub, Finset.sum_sub_distrib, hlin, Finset.sum_add_distrib]
            have hcomm : ∑ i ∈ batchSet I k, ∑ c, ∑ j, I.price i c j * x i c j =
                ∑ j, ∑ i ∈ batchSet I k, ∑ c, I.price i c j * x i c j := by
              calc _ = ∑ i ∈ batchSet I k, ∑ j, ∑ c, I.price i c j * x i c j :=
                    Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
                _ = _ := Finset.sum_comm
            linarith [hcomm]
          have hHb : ∀ (x' : U → C → V → ℝ) (y' : V → ℕ → ℝ) (z' : U → C → ℝ),
              MCAStageFeasible I k η x' y' z' →
              ∀ j σ, σ ∈ Finset.Icc 1 I.T → 0 ≤ levelH I k x' y' j σ ∧ levelH I k x' y' j σ ≤ 1 := by
            intro x' y' z' hf' j σ hσ
            obtain ⟨hx0', hy0', -, -, -, hcap', -⟩ := hf'
            unfold levelH
            constructor
            · apply add_nonneg
              · exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun c _ => by
                  split_ifs
                  · exact hx0' i c j
                  · exact le_refl 0))
              · exact Finset.sum_nonneg (fun _ _ => hy0' _ _)
            · have h1 : (∑ i ∈ batchSet I k, ∑ c, if I.wgrid σ ≤ I.price i c j then x' i c j else 0) ≤
                  ∑ i ∈ batchSet I k, ∑ c, x' i c j :=
                Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun c _ => by
                  split_ifs
                  · exact le_refl _
                  · exact hx0' i c j))
              have h2 : ∑ τ' ∈ Finset.Icc σ I.T, y' j τ' ≤ ∑ τ' ∈ Finset.Icc 1 I.T, y' j τ' :=
                Finset.sum_le_sum_of_subset_of_nonneg
                  (Finset.Icc_subset_Icc_left (Finset.mem_Icc.mp hσ).1) (fun _ _ _ => hy0' _ _)
              linarith [hcap' j]
          have hImp : ∀ (x' : U → C → V → ℝ) (y' : V → ℕ → ℝ) j τ, τ ∈ Finset.Icc 1 I.T →
              MCAStageFeasible I k η x' y' z →
              (∀ j' σ, σ ∈ Finset.Icc 1 I.T → levelH I k x y j' σ ≤ levelH I k x' y' j' σ) →
              levelH I k x' y' j τ < 1 → levelH I k x y j τ < levelH I k x' y' j τ → False := by
            intro x' y' j τ hτ hf' hle hlt1 hlt
            have h := hbest x' y' z hf'
            rw [hobj, hobj] at h
            have hterm : ∀ j' σ, σ ∈ Finset.Icc 1 I.T →
                (I.wgrid σ - I.wgrid (σ - 1)) * (levelH I k x y j' σ - regF K k (levelH I k x y j' σ)) ≤
                (I.wgrid σ - I.wgrid (σ - 1)) * (levelH I k x' y' j' σ - regF K k (levelH I k x' y' j' σ)) := by
              intro j' σ hσ
              apply mul_le_mul_of_nonneg_left _ (hΔpos σ hσ).le
              have h0 := (hHb x y z hfeasxy j' σ hσ).1
              have h1' := (hHb x' y' z hf' j' σ hσ).2
              have h1 := hG _ _ h0 (hle j' σ hσ) h1'
              have h2 : 0 ≤ (levelH I k x' y' j' σ - levelH I k x y j' σ) *
                  (1 - regPoly K k (levelH I k x' y' j' σ)) :=
                mul_nonneg (by linarith [hle j' σ hσ])
                  (by linarith [hfle1 _ (le_trans h0 (hle j' σ hσ)) h1'])
              linarith
            have key : ∑ j, ∑ σ ∈ Finset.Icc 1 I.T, (I.wgrid σ - I.wgrid (σ - 1)) *
                  (levelH I k x y j σ - regF K k (levelH I k x y j σ)) <
                ∑ j, ∑ σ ∈ Finset.Icc 1 I.T, (I.wgrid σ - I.wgrid (σ - 1)) *
                  (levelH I k x' y' j σ - regF K k (levelH I k x' y' j σ)) := by
              apply Finset.sum_lt_sum
              · intro j' _
                exact Finset.sum_le_sum (fun σ hσ => hterm j' σ hσ)
              · refine ⟨j, Finset.mem_univ _, ?_⟩
                apply Finset.sum_lt_sum
                · intro σ hσ; exact hterm j σ hσ
                · refine ⟨τ, hτ, ?_⟩
                  apply mul_lt_mul_of_pos_left _ (hΔpos τ hτ)
                  have h0 := (hHb x y z hfeasxy j τ hτ).1
                  have h1 := hG _ _ h0 hlt.le hlt1.le
                  have h2 : 0 < (levelH I k x' y' j τ - levelH I k x y j τ) *
                      (1 - regPoly K k (levelH I k x' y' j τ)) :=
                    mul_pos (by linarith) (by linarith [hflt1 _ (by linarith) hlt1])
                  linarith
            linarith
          have hmk : ∀ (x' : U → C → V → ℝ) (y' : V → ℕ → ℝ), (∀ i c j, 0 ≤ x' i c j) →
              (∀ i c j, x' i c j ≤ x i c j) → (∀ j σ, 0 ≤ y' j σ) →
              (∀ j σ, σ ∈ Finset.Icc 1 I.T → y' j σ ≤ η j σ) →
              (∀ j, (∑ i ∈ batchSet I k, ∑ c, x' i c j) + ∑ σ ∈ Finset.Icc 1 I.T, y' j σ ≤ 1) →
              MCAStageFeasible I k η x' y' z := by
            intro x' y' h1 h2 h3 h4 h5
            exact ⟨h1, h3, hz0, fun i c j hb => le_antisymm (by rw [← hxb i c j hb]; exact h2 i c j) (h1 i c j),
              hzb, h5, hzc, fun i c j hb => (h2 i c j).trans (hxξ i c j hb), h4⟩
          have hsmall : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → ∃ ε : ℝ, 0 < ε ∧ ε ≤ a ∧ ε ≤ b ∧ ε < c := by
            intro a b c ha hb hc
            have := lt_min (lt_min ha hb) hc
            have h1 := min_le_left (min a b) c
            have h2 := min_le_right (min a b) c
            have h3 := min_le_left a b
            have h4 := min_le_right a b
            exact ⟨min (min a b) c / 2, by linarith, by linarith, by linarith, by linarith⟩
          have hkey : ∀ j τ τ', τ ∈ Finset.Icc 1 I.T → τ' ∈ Finset.Icc τ I.T → y j τ' < η j τ' →
              1 ≤ levelH I k x y j τ := by
            intro j τ τ' hτ hτ' hgap
            by_contra hH
            push Not at hH
            have hτm := Finset.mem_Icc.mp hτ
            have hτ'm := Finset.mem_Icc.mp hτ'
            have hτ'1 : τ' ∈ Finset.Icc 1 I.T := Finset.mem_Icc.mpr ⟨by omega, hτ'm.2⟩
            have hH0 := (hHb x y z hfeasxy j τ hτ).1
            have hysum : ∀ (ε δ : ℝ) (σ0 : ℕ) j' (s : Finset ℕ),
                ∑ σ ∈ s, (y j' σ + (if j' = j ∧ σ = τ' then ε else 0) -
                  (if j' = j ∧ σ = σ0 then δ else 0)) =
                ∑ σ ∈ s, y j' σ + (if j' = j ∧ τ' ∈ s then ε else 0) -
                  (if j' = j ∧ σ0 ∈ s then δ else 0) := by
              intro ε δ σ0 j' s
              rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
              by_cases hj : j' = j <;> simp [hj]
            have hlevY : ∀ (ε δ : ℝ) (σ0 : ℕ) j' σ,
                levelH I k x (fun j' σ => y j' σ + (if j' = j ∧ σ = τ' then ε else 0) -
                  (if j' = j ∧ σ = σ0 then δ else 0)) j' σ =
                levelH I k x y j' σ + (if j' = j ∧ τ' ∈ Finset.Icc σ I.T then ε else 0) -
                  (if j' = j ∧ σ0 ∈ Finset.Icc σ I.T then δ else 0) := by
              intro ε δ σ0 j' σ
              simp only [levelH]
              rw [hysum]
              ring
            obtain ⟨S, hS⟩ : ∃ S, (∑ i ∈ batchSet I k, ∑ c, x i c j) +
                ∑ σ ∈ Finset.Icc 1 I.T, y j σ = S := ⟨_, rfl⟩
            have hSle : S ≤ 1 := hS ▸ hcap j
            by_cases hSlt : S < 1
            · obtain ⟨ε, hεpos, hε1, hε2, hε3⟩ := hsmall (η j τ' - y j τ') (1 - S)
                (1 - levelH I k x y j τ) (by linarith) (by linarith) (by linarith)
              have hf' : MCAStageFeasible I k η x (fun j' σ => y j' σ + (if j' = j ∧ σ = τ' then ε else 0) -
                  (if j' = j ∧ σ = 0 then (0:ℝ) else 0)) z := by
                apply hmk x _ hx0 (fun _ _ _ => le_refl _)
                · intro j' σ
                  beta_reduce
                  have := hy0 j' σ
                  split_ifs <;> linarith
                · intro j' σ hσ
                  beta_reduce
                  have := hyη j' σ hσ
                  rw [ite_self]
                  by_cases h1 : j' = j ∧ σ = τ'
                  · rw [if_pos h1]
                    obtain ⟨rfl, rfl⟩ := h1
                    linarith
                  · rw [if_neg h1]; linarith
                · intro j'
                  rw [hysum]
                  by_cases hj : j' = j
                  · rw [if_pos ⟨hj, hτ'1⟩, ite_self, hj]; linarith
                  · rw [if_neg (fun h => hj h.1), ite_self]; linarith [hcap j']
              apply hImp x _ j τ hτ hf'
              · intro j' σ hσ
                rw [hlevY, ite_self]
                split_ifs <;> linarith
              · rw [hlevY, if_pos ⟨rfl, hτ'⟩, ite_self]; linarith
              · rw [hlevY, if_pos ⟨rfl, hτ'⟩, ite_self]; linarith
            by_cases hxsrc : ∃ i ∈ batchSet I k, ∃ c, I.price i c j < I.wgrid τ ∧ 0 < x i c j
            · obtain ⟨i0, hi0, c0, hp0, hxpos⟩ := hxsrc
              obtain ⟨ε, hεpos, hε1, hε2, hε3⟩ := hsmall (η j τ' - y j τ') (x i0 c0 j)
                (1 - levelH I k x y j τ) (by linarith) (by linarith) (by linarith)
              have hdelta : ∀ (w : U → C → ℝ) j', ∑ i ∈ batchSet I k, ∑ c,
                  (if j' = j ∧ i = i0 ∧ c = c0 then w i c else 0) = if j' = j then w i0 c0 else 0 := by
                intro w j'
                by_cases hj : j' = j
                · rw [if_pos hj]
                  rw [Finset.sum_eq_single i0]
                  · rw [Finset.sum_eq_single c0]
                    · rw [if_pos ⟨hj, rfl, rfl⟩]
                    · intro c _ hc; rw [if_neg (fun h => hc h.2.2)]
                    · intro h; exact absurd (Finset.mem_univ c0) h
                  · intro i _ hi
                    exact Finset.sum_eq_zero (fun c _ => if_neg (fun h => hi h.2.1))
                  · intro h; exact absurd hi0 h
                · rw [if_neg hj]
                  exact Finset.sum_eq_zero (fun i _ => Finset.sum_eq_zero (fun c _ => if_neg (fun h => hj h.1)))
              have hlev : ∀ j' σ, levelH I k (fun i c j' => x i c j' - if j' = j ∧ i = i0 ∧ c = c0 then ε else 0)
                  (fun j' σ => y j' σ + (if j' = j ∧ σ = τ' then ε else 0) -
                    (if j' = j ∧ σ = 0 then (0:ℝ) else 0)) j' σ =
                  levelH I k x y j' σ - (if j' = j then (if I.wgrid σ ≤ I.price i0 c0 j' then ε else 0) else 0)
                    + (if j' = j ∧ τ' ∈ Finset.Icc σ I.T then ε else 0) -
                    (if j' = j ∧ 0 ∈ Finset.Icc σ I.T then 0 else 0) := by
                intro j' σ
                simp only [levelH]
                rw [hysum]
                have pw : ∀ i c, (if I.wgrid σ ≤ I.price i c j' then
                      x i c j' - (if j' = j ∧ i = i0 ∧ c = c0 then ε else 0) else 0) =
                    (if I.wgrid σ ≤ I.price i c j' then x i c j' else 0) -
                    (if j' = j ∧ i = i0 ∧ c = c0 then (if I.wgrid σ ≤ I.price i c j' then ε else 0) else 0) := by
                  intro i c
                  split_ifs <;> ring
                rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun c _ => pw i c))]
                simp only [Finset.sum_sub_distrib]
                rw [hdelta (fun i c => if I.wgrid σ ≤ I.price i c j' then ε else 0) j']
                ring
              have hf' : MCAStageFeasible I k η
                  (fun i c j' => x i c j' - if j' = j ∧ i = i0 ∧ c = c0 then ε else 0)
                  (fun j' σ => y j' σ + (if j' = j ∧ σ = τ' then ε else 0) -
                    (if j' = j ∧ σ = 0 then (0:ℝ) else 0)) z := by
                apply hmk
                · intro i c j'
                  beta_reduce
                  by_cases h : j' = j ∧ i = i0 ∧ c = c0
                  · rw [if_pos h]; obtain ⟨rfl, rfl, rfl⟩ := h; linarith
                  · rw [if_neg h]; linarith [hx0 i c j']
                · intro i c j'
                  beta_reduce
                  split_ifs <;> linarith
                · intro j' σ
                  beta_reduce
                  have := hy0 j' σ
                  split_ifs <;> linarith
                · intro j' σ hσ
                  beta_reduce
                  have := hyη j' σ hσ
                  rw [ite_self]
                  by_cases h1 : j' = j ∧ σ = τ'
                  · rw [if_pos h1]
                    obtain ⟨rfl, rfl⟩ := h1
                    linarith
                  · rw [if_neg h1]; linarith
                · intro j'
                  rw [hysum]
                  simp only [Finset.sum_sub_distrib]
                  rw [hdelta (fun _ _ => ε) j']
                  by_cases hj : j' = j
                  · rw [if_pos hj, if_pos ⟨hj, hτ'1⟩, ite_self, hj]; linarith
                  · rw [if_neg hj, if_neg (fun h => hj h.1), ite_self]; linarith [hcap j']
              apply hImp _ _ j τ hτ hf'
              · intro j' σ hσ
                rw [hlev, ite_self]
                by_cases hj : j' = j
                · rw [if_pos hj]
                  by_cases hp : I.wgrid σ ≤ I.price i0 c0 j'
                  · have hστ : σ < τ := by
                      by_contra hc
                      push Not at hc
                      have := hwle τ σ hc (Finset.mem_Icc.mp hσ).2
                      rw [hj] at hp
                      linarith
                    rw [if_pos hp, if_pos ⟨hj, Finset.mem_Icc.mpr ⟨by omega, hτ'm.2⟩⟩]
                    linarith
                  · rw [if_neg hp]
                    split_ifs <;> linarith
                · rw [if_neg hj, if_neg (fun h => hj h.1)]; linarith
              · rw [hlev, ite_self, if_pos rfl, if_neg (by linarith), if_pos ⟨rfl, hτ'⟩]; linarith
              · rw [hlev, ite_self, if_pos rfl, if_neg (by linarith), if_pos ⟨rfl, hτ'⟩]; linarith
            by_cases hysrc : ∃ σ0 ∈ Finset.Icc 1 (τ - 1), 0 < y j σ0
            · obtain ⟨σ0, hσ0, hypos⟩ := hysrc
              have hσ0m := Finset.mem_Icc.mp hσ0
              have hσ0ne : σ0 ≠ τ' := by omega
              obtain ⟨ε, hεpos, hε1, hε2, hε3⟩ := hsmall (η j τ' - y j τ') (y j σ0)
                (1 - levelH I k x y j τ) (by linarith) (by linarith) (by linarith)
              have hf' : MCAStageFeasible I k η x (fun j' σ => y j' σ + (if j' = j ∧ σ = τ' then ε else 0) -
                  (if j' = j ∧ σ = σ0 then ε else 0)) z := by
                apply hmk x _ hx0 (fun _ _ _ => le_refl _)
                · intro j' σ
                  beta_reduce
                  have := hy0 j' σ
                  by_cases h1 : j' = j ∧ σ = σ0
                  · rw [if_pos h1, if_neg (fun h => hσ0ne (h1.2.symm.trans h.2))]
                    obtain ⟨rfl, rfl⟩ := h1
                    linarith
                  · rw [if_neg h1]
                    split_ifs <;> linarith
                · intro j' σ hσ
                  beta_reduce
                  have := hyη j' σ hσ
                  by_cases h1 : j' = j ∧ σ = τ'
                  · rw [if_pos h1, if_neg (fun h => hσ0ne (h.2.symm.trans h1.2))]
                    obtain ⟨rfl, rfl⟩ := h1
                    linarith
                  · rw [if_neg h1]
                    split_ifs <;> linarith
                · intro j'
                  rw [hysum]
                  by_cases hj : j' = j
                  · rw [if_pos ⟨hj, hτ'1⟩, if_pos ⟨hj, Finset.mem_Icc.mpr ⟨hσ0m.1, by omega⟩⟩, hj]
                    linarith
                  · rw [if_neg (fun h => hj h.1), if_neg (fun h => hj h.1)]; linarith [hcap j']
              apply hImp x _ j τ hτ hf'
              · intro j' σ hσ
                rw [hlevY]
                by_cases h0 : j' = j ∧ σ0 ∈ Finset.Icc σ I.T
                · have := Finset.mem_Icc.mp h0.2
                  rw [if_pos h0, if_pos ⟨h0.1, Finset.mem_Icc.mpr ⟨by omega, hτ'm.2⟩⟩]
                  linarith
                · rw [if_neg h0]
                  split_ifs <;> linarith
              · rw [hlevY, if_pos ⟨rfl, hτ'⟩, if_neg (fun h => by have := Finset.mem_Icc.mp h.2; omega)]
                linarith
              · rw [hlevY, if_pos ⟨rfl, hτ'⟩, if_neg (fun h => by have := Finset.mem_Icc.mp h.2; omega)]
                linarith
            · have hX : (∑ i ∈ batchSet I k, ∑ c, x i c j) ≤
                  ∑ i ∈ batchSet I k, ∑ c, if I.wgrid τ ≤ I.price i c j then x i c j else 0 := by
                apply Finset.sum_le_sum
                intro i hi
                apply Finset.sum_le_sum
                intro c _
                split_ifs with hp
                · exact le_refl _
                · push Not at hp
                  by_contra hc
                  push Not at hc
                  exact hxsrc ⟨i, hi, c, hp, hc⟩
              have hY : ∑ σ ∈ Finset.Icc 1 I.T, y j σ = ∑ σ ∈ Finset.Icc τ I.T, y j σ := by
                symm
                apply Finset.sum_subset (Finset.Icc_subset_Icc_left hτm.1)
                intro σ h1 h2
                have h1m := Finset.mem_Icc.mp h1
                have h2m : σ < τ := by
                  by_contra hc
                  exact h2 (Finset.mem_Icc.mpr ⟨by omega, h1m.2⟩)
                apply le_antisymm _ (hy0 j σ)
                by_contra hc
                push Not at hc
                exact hysrc ⟨σ, Finset.mem_Icc.mpr ⟨h1m.1, by omega⟩, hc⟩
              have : S ≤ levelH I k x y j τ := by
                unfold levelH
                linarith
              linarith
          intro j τ hτ
          have hHle := hHb x y z hfeasxy j τ hτ
          have hsplit : (∀ τ' ∈ Finset.Icc τ I.T, y j τ' = η j τ') ∨ 1 ≤ levelH I k x y j τ := by
            by_cases h : ∀ τ' ∈ Finset.Icc τ I.T, y j τ' = η j τ'
            · exact Or.inl h
            · push Not at h
              obtain ⟨τ', hτ', hne⟩ := h
              have hτ'1 : τ' ∈ Finset.Icc 1 I.T := by
                rw [Finset.mem_Icc] at hτ hτ' ⊢; omega
              exact Or.inr (hkey j τ τ' hτ hτ' (lt_of_le_of_ne (hyη j τ' hτ'1) hne))
          rcases hsplit with h | h
          · have hsum0 : ∑ τ' ∈ Finset.Icc τ I.T, (η j τ' - y j τ') = 0 :=
              Finset.sum_eq_zero (fun τ' h' => by rw [h τ' h']; ring)
            refine ⟨?_, by rw [← Finset.sum_mul, hsum0, zero_mul]⟩
            have e : ∑ τ' ∈ Finset.Icc τ I.T, η j τ' = ∑ τ' ∈ Finset.Icc τ I.T, y j τ' :=
              Finset.sum_congr rfl (fun τ' h' => (h τ' h').symm)
            have hX : 0 ≤ ∑ i ∈ batchSet I k, ∑ c, if I.wgrid τ ≤ I.price i c j then x i c j else 0 :=
              Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun c _ => by
                  split_ifs
                  · exact hx0 i c j
                  · exact le_refl 0))
            unfold levelH
            linarith
          · have hH1 : levelH I k x y j τ = 1 := le_antisymm hHle.2 h
            constructor
            · rw [hH1]
              calc ∑ τ' ∈ Finset.Icc τ I.T, η j τ' ≤ ∑ τ' ∈ Finset.Icc 1 I.T, η j τ' :=
                    Finset.sum_le_sum_of_subset_of_nonneg
                      (Finset.Icc_subset_Icc_left (Finset.mem_Icc.mp hτ).1) (fun t ht _ => hη0 j t ht)
                _ ≤ 1 := hη1 j
            · simp [hH1, hf1]
