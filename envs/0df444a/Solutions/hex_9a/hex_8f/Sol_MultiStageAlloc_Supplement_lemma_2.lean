-- Prove2me | solution 1 for MultiStageAlloc.Supplement.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:09:55.887387+00:00
-- url     : https://prove2.me/submissions/d6247f23-1ed1-4895-a58d-adcee82fbca8

import Mathlib
import Definitions.hex_32.hex_38.Def_MultiStageAlloc_Supplement_StageProgramMCA

open MultiStageAlloc
open MultiStageAlloc.Supplement

/-- **Lemma 2 (Duality-based Connection).** Feng & Niazadeh, *Batching and Optimal Multi-stage
Bipartite Allocations*, arXiv:2211.16581v1, pp.27–28. Fix a stage `k ∈ [K - 1]` and let
`(x, y, z)` be an optimal solution of (P^MCA_k). Then there are non-negative multipliers
`(λ, θ, µ, ψ, φ)` with `θ = 0` such that, for every user `i ∈ U_k`, configuration `c` and advertiser
`j`, complementary slackness, stationarity-1 and stationarity-2 hold:
`λ_i (∑_c z_{i,c} - 1) = 0`, `µ_{i,c,j} (x_{i,c,j} - ξ_{i,c,j} z_{i,c}) = 0`, `ψ_{i,c,j} x_{i,c,j} = 0`,
`φ_{i,c} z_{i,c} = 0`, `∑_j ξ_{i,c,j} µ_{i,c,j} - λ_i + φ_{i,c} = 0`, and
`w_{i,c,j} - ∑_{τ ∈ [T] : ŵ_τ ≤ w_{i,c,j}} (ŵ_τ - ŵ_{τ-1}) f_k(H_{j,τ}(x, y)) - µ_{i,c,j} + ψ_{i,c,j} = 0`.

**Formalization Note.** The page's "for all `(i, c, j) ∈ E_k`" reads as `i ∈ U_k, c ∈ C, j ∈ V`
(the configuration model has no edge set). `θ_j = 0` is stated for every `j`. The state `η` is any
vector with `η ≥ 0` and `∑_{τ ∈ [T]} η_{j,τ} ≤ 1` for each `j`, which every state `η^(k-1)` of a run
of Algorithm 2 satisfies. `f_k = regPoly K k`. -/
theorem solution {U C V : Type*} [Fintype U] [Fintype C] [Fintype V] {K : ℕ}
    (I : MCAInstance U C V K) (k : ℕ) (hk1 : 1 ≤ k) (hkK : k < K) (η : V → ℕ → ℝ)
    (hη0 : ∀ j τ, τ ∈ Finset.Icc 1 I.T → 0 ≤ η j τ)
    (hη1 : ∀ j, ∑ τ ∈ Finset.Icc 1 I.T, η j τ ≤ 1)
    (x : U → C → V → ℝ) (y : V → ℕ → ℝ) (z : U → C → ℝ)
    (hopt : IsMCAStageOptimal I k η x y z) :
    ∃ (lam : U → ℝ) (θ : V → ℝ) (μ ψ : U → C → V → ℝ) (φ : U → C → ℝ),
      (∀ i, 0 ≤ lam i) ∧ (∀ j, 0 ≤ θ j) ∧ (∀ i c j, 0 ≤ μ i c j) ∧ (∀ i c j, 0 ≤ ψ i c j) ∧
      (∀ i c, 0 ≤ φ i c) ∧ (∀ j, θ j = 0) ∧
      ∀ i c j, I.batch i = k →
        lam i * (∑ c', z i c' - 1) = 0 ∧
        μ i c j * (x i c j - I.ξ i c j * z i c) = 0 ∧
        ψ i c j * x i c j = 0 ∧
        φ i c * z i c = 0 ∧
        (∑ j', I.ξ i c j' * μ i c j') - lam i + φ i c = 0 ∧
        I.price i c j -
            (∑ τ ∈ (Finset.Icc 1 I.T).filter (fun τ => I.wgrid τ ≤ I.price i c j),
              (I.wgrid τ - I.wgrid (τ - 1)) * regPoly K k (levelH I k x y j τ)) -
            μ i c j + ψ i c j = 0 := by
              classical
              obtain ⟨hfeas, hmax⟩ := hopt
              obtain ⟨hx0, hy0, hz0, hxb, hzb, hcap, hzs, hxz, hyη⟩ := hfeas
              set B := batchSet I k with hB
              have memB : ∀ i, i ∈ B ↔ I.batch i = k := fun i => by simp [hB, batchSet]
              set f := regPoly K k with hfdef
              have hf_eq : ∀ s, f s = (1 - (1 - s) / ((K - k : ℕ) : ℝ)) ^ (K - k) := by
                intro s; simp [hfdef, regPoly, hkK]
              have hn1 : (1:ℝ) ≤ ((K - k : ℕ) : ℝ) := by
                have : 1 ≤ K - k := by omega
                exact_mod_cast this
              have hf01 : ∀ s, 0 ≤ s → s ≤ 1 → 0 ≤ f s ∧ f s ≤ 1 := by
                intro s h0 h1
                rw [hf_eq]
                have hn0 : (0:ℝ) < ((K - k : ℕ) : ℝ) := by linarith
                have ha : 0 ≤ (1 - s) / ((K - k : ℕ) : ℝ) := div_nonneg (by linarith) hn0.le
                have hb : (1 - s) / ((K - k : ℕ) : ℝ) ≤ 1 := by
                  rw [div_le_one hn0]; linarith
                constructor
                · exact pow_nonneg (by linarith) _
                · exact pow_le_one₀ (by linarith) (by linarith)
              have hf1 : f 1 = 1 := by rw [hf_eq]; simp
              have hfcont : Continuous f := by
                have : f = fun s => (1 - (1 - s) / ((K - k : ℕ) : ℝ)) ^ (K - k) := funext hf_eq
                rw [this]; fun_prop
              have hFderiv : ∀ t, HasDerivAt (regF K k) (f t) t := by
                intro t
                have := (hfcont.integral_hasStrictDerivAt 0 t).hasDerivAt
                exact this
              -- grid monotonicity
              have wlt : ∀ a b, a < b → b ≤ I.T → I.wgrid a < I.wgrid b := by
                intro a b hab hbT
                induction b with
                | zero => omega
                | succ b ih =>
                  rcases Nat.lt_succ_iff_lt_or_eq.mp hab with h | h
                  · exact lt_trans (ih h (by omega)) (I.wgrid_lt b (by omega))
                  · subst h; exact I.wgrid_lt a (by omega)
              have wle : ∀ a b, a ≤ I.T → b ≤ I.T → (I.wgrid a ≤ I.wgrid b ↔ a ≤ b) := by
                intro a b ha hb
                constructor
                · intro h; by_contra h'; exact absurd h (not_le.mpr (wlt b a (not_le.mp h') ha))
                · intro h; rcases h.lt_or_eq with h | h
                  · exact (wlt a b h hb).le
                  · rw [h]
              have tele : ∀ t, t ≤ I.T → ∑ τ ∈ Finset.Icc 1 t, (I.wgrid τ - I.wgrid (τ - 1)) = I.wgrid t := by
                intro t _
                induction t with
                | zero => simp [I.wgrid_zero]
                | succ t ih =>
                  rw [Finset.sum_Icc_succ_top (by omega), ih (by omega)]; simp
              have Δpos : ∀ τ ∈ Finset.Icc 1 I.T, 0 ≤ I.wgrid τ - I.wgrid (τ - 1) := by
                intro τ hτ
                rw [Finset.mem_Icc] at hτ
                have := wlt (τ - 1) τ (by omega) hτ.2
                linarith
              have filt1 : ∀ t, t ≤ I.T → (Finset.Icc 1 I.T).filter (fun τ => I.wgrid τ ≤ I.wgrid t) = Finset.Icc 1 t := by
                intro t ht
                ext τ
                simp only [Finset.mem_filter, Finset.mem_Icc]
                constructor
                · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, (wle τ t h2 ht).mp h3⟩
                · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by omega⟩, (wle τ t (by omega) ht).mpr h2⟩
              have filt2 : ∀ t, t ≤ I.T → (Finset.Icc 1 I.T).filter (fun τ => τ ≤ t) = Finset.Icc 1 t := by
                intro t ht
                ext τ
                simp only [Finset.mem_filter, Finset.mem_Icc]
                omega
              set H : V → ℕ → ℝ := fun j τ => levelH I k x y j τ with hH
              have H0 : ∀ j τ, 0 ≤ H j τ := by
                intro j τ
                simp only [hH, levelH]
                apply add_nonneg
                · apply Finset.sum_nonneg; intro i _; apply Finset.sum_nonneg; intro c _
                  split_ifs
                  · exact hx0 _ _ _
                  · exact le_refl _
                · exact Finset.sum_nonneg (fun τ' _ => hy0 _ _)
              have H1 : ∀ j τ, 1 ≤ τ → H j τ ≤ 1 := by
                intro j τ hτ
                refine le_trans ?_ (hcap j)
                simp only [hH, levelH]
                apply add_le_add
                · apply Finset.sum_le_sum; intro i _; apply Finset.sum_le_sum; intro c _
                  split_ifs
                  · exact le_refl _
                  · exact hx0 _ _ _
                · apply Finset.sum_le_sum_of_subset_of_nonneg
                  · intro t; simp only [Finset.mem_Icc]; omega
                  · intro t _ _; exact hy0 _ _
              set Δ : ℕ → ℝ := fun τ => I.wgrid τ - I.wgrid (τ - 1) with hΔ
              set g : U → C → V → ℝ := fun i c j => I.price i c j -
                  ∑ τ ∈ (Finset.Icc 1 I.T).filter (fun τ => I.wgrid τ ≤ I.price i c j), Δ τ * f (H j τ) with hg
              set Gy : V → ℕ → ℝ := fun j t => I.wgrid t -
                  ∑ τ ∈ (Finset.Icc 1 I.T).filter (fun τ => τ ≤ t), Δ τ * f (H j τ) with hGy
              have g0 : ∀ i c j, 0 ≤ g i c j := by
                intro i c j
                obtain ⟨t, ht, hp⟩ := I.price_mem i c j
                rw [Finset.mem_Icc] at ht
                simp only [hg, hp]
                rw [filt1 t ht.2, sub_nonneg]
                calc ∑ τ ∈ Finset.Icc 1 t, Δ τ * f (H j τ) ≤ ∑ τ ∈ Finset.Icc 1 t, Δ τ := by
                      apply Finset.sum_le_sum; intro τ hτ
                      rw [Finset.mem_Icc] at hτ
                      have hd := Δpos τ (by rw [Finset.mem_Icc]; omega)
                      have := (hf01 (H j τ) (H0 j τ) (H1 j τ hτ.1)).2
                      nlinarith
                  _ = I.wgrid t := tele t ht.2
              have VI : ∀ x' y' z', MCAStageFeasible I k η x' y' z' →
                  (∑ i ∈ B, ∑ c, ∑ j, g i c j * (x' i c j - x i c j)) +
                    ∑ j, ∑ τ ∈ Finset.Icc 1 I.T, Gy j τ * (y' j τ - y j τ) ≤ 0 := by
                intro x' y' z' hf'
                obtain ⟨hx0', hy0', hz0', hxb', hzb', hcap', hzs', hxz', hyη'⟩ := hf'
                set dx : U → C → V → ℝ := fun i c j => x' i c j - x i c j with hdx
                set dy : V → ℕ → ℝ := fun j τ => y' j τ - y j τ with hdy
                have levelAff : ∀ s j τ, levelH I k (fun i c j => x i c j + s * dx i c j)
                    (fun j τ => y j τ + s * dy j τ) j τ = H j τ + s * levelH I k dx dy j τ := by
                  intro s j τ
                  simp only [hH, levelH, mul_add, Finset.mul_sum]
                  rw [add_add_add_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
                  congr 1
                  apply Finset.sum_congr rfl; intro i _
                  rw [← Finset.sum_add_distrib]
                  apply Finset.sum_congr rfl; intro c _
                  split_ifs <;> ring
                have feasS : ∀ s, 0 ≤ s → s ≤ 1 → MCAStageFeasible I k η (fun i c j => x i c j + s * dx i c j)
                    (fun j τ => y j τ + s * dy j τ) (fun i c => z i c + s * (z' i c - z i c)) := by
                  intro s hs0 hs1
                  have h1s : 0 ≤ 1 - s := by linarith
                  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                  · intro i c j; simp only [hdx]
                    nlinarith [mul_nonneg h1s (hx0 i c j), mul_nonneg hs0 (hx0' i c j)]
                  · intro j τ; simp only [hdy]
                    nlinarith [mul_nonneg h1s (hy0 j τ), mul_nonneg hs0 (hy0' j τ)]
                  · intro i c
                    nlinarith [mul_nonneg h1s (hz0 i c), mul_nonneg hs0 (hz0' i c)]
                  · intro i c j hi; simp only [hdx, hxb i c j hi, hxb' i c j hi]; ring
                  · intro i c hi; simp only [hzb i c hi, hzb' i c hi]; ring
                  · intro j
                    have e : (∑ i ∈ B, ∑ c, (x i c j + s * dx i c j)) + ∑ τ ∈ Finset.Icc 1 I.T, (y j τ + s * dy j τ)
                        = (1 - s) * ((∑ i ∈ B, ∑ c, x i c j) + ∑ τ ∈ Finset.Icc 1 I.T, y j τ) +
                          s * ((∑ i ∈ B, ∑ c, x' i c j) + ∑ τ ∈ Finset.Icc 1 I.T, y' j τ) := by
                      simp only [hdx, hdy, mul_add, Finset.mul_sum, Finset.sum_add_distrib, mul_sub,
                        Finset.sum_sub_distrib, sub_mul, one_mul]
                      ring
                    rw [e]; nlinarith [hcap j, hcap' j]
                  · intro i hi
                    have e : ∑ c, (z i c + s * (z' i c - z i c)) = (1 - s) * ∑ c, z i c + s * ∑ c, z' i c := by
                      simp only [Finset.mul_sum, Finset.sum_add_distrib, mul_sub, Finset.sum_sub_distrib, sub_mul,
                        one_mul]; ring
                    rw [e]; nlinarith [hzs i hi, hzs' i hi]
                  · intro i c j hi; simp only [hdx]
                    nlinarith [mul_nonneg h1s (sub_nonneg.mpr (hxz i c j hi)),
                      mul_nonneg hs0 (sub_nonneg.mpr (hxz' i c j hi))]
                  · intro j τ hτ; simp only [hdy]
                    nlinarith [mul_nonneg h1s (sub_nonneg.mpr (hyη j τ hτ)),
                      mul_nonneg hs0 (sub_nonneg.mpr (hyη' j τ hτ))]
                set φ : ℝ → ℝ := fun s => mcaStageObj I k η (fun i c j => x i c j + s * dx i c j)
                    (fun j τ => y j τ + s * dy j τ) with hφ
                have hφ0 : φ 0 = mcaStageObj I k η x y := by
                  simp only [hφ, zero_mul, add_zero]
                have hφle : ∀ s, 0 ≤ s → s ≤ 1 → φ s ≤ φ 0 := by
                  intro s h0 h1
                  rw [hφ0]; exact hmax _ _ _ (feasS s h0 h1)
                set D0 : ℝ := (∑ i ∈ B, ∑ c, ∑ j, I.price i c j * dx i c j) +
                    (∑ j, ∑ τ ∈ Finset.Icc 1 I.T, I.wgrid τ * dy j τ) -
                    ∑ j, ∑ τ ∈ Finset.Icc 1 I.T, Δ τ * (f (H j τ) * levelH I k dx dy j τ) with hD0
                have hφeq : φ = fun s => (∑ i ∈ B, ∑ c, ∑ j, I.price i c j * (x i c j + s * dx i c j)) -
                    (∑ j, ∑ τ ∈ Finset.Icc 1 I.T, I.wgrid τ * (η j τ - (y j τ + s * dy j τ))) -
                    ∑ j, ∑ τ ∈ Finset.Icc 1 I.T, Δ τ * regF K k (H j τ + s * levelH I k dx dy j τ) := by
                  funext s
                  simp only [hφ, mcaStageObj, levelAff, hΔ]; rfl
                have hA : HasDerivAt (fun s => ∑ i ∈ B, ∑ c, ∑ j, I.price i c j * (x i c j + s * dx i c j))
                    (∑ i ∈ B, ∑ c, ∑ j, I.price i c j * dx i c j) 0 := by
                  apply HasDerivAt.fun_sum; intro i _; apply HasDerivAt.fun_sum; intro c _
                  apply HasDerivAt.fun_sum; intro j _
                  have := (((hasDerivAt_id (0:ℝ)).mul_const (dx i c j)).const_add (x i c j)).const_mul
                    (I.price i c j)
                  simpa using this
                have hBd : HasDerivAt (fun s => ∑ j, ∑ τ ∈ Finset.Icc 1 I.T,
                      I.wgrid τ * (η j τ - (y j τ + s * dy j τ)))
                      (∑ j, ∑ τ ∈ Finset.Icc 1 I.T, -(I.wgrid τ * dy j τ)) 0 := by
                  apply HasDerivAt.fun_sum; intro j _
                  apply HasDerivAt.fun_sum; intro τ _
                  have := ((((hasDerivAt_id (0:ℝ)).mul_const (dy j τ)).const_add (y j τ)).const_sub
                    (η j τ)).const_mul (I.wgrid τ)
                  convert this using 1 <;> first | rfl | simp
                have hCd : HasDerivAt (fun s => ∑ j, ∑ τ ∈ Finset.Icc 1 I.T,
                      Δ τ * regF K k (H j τ + s * levelH I k dx dy j τ))
                      (∑ j, ∑ τ ∈ Finset.Icc 1 I.T, Δ τ * (f (H j τ) * levelH I k dx dy j τ)) 0 := by
                  apply HasDerivAt.fun_sum; intro j _; apply HasDerivAt.fun_sum; intro τ _
                  have hin : HasDerivAt (fun s : ℝ => H j τ + s * levelH I k dx dy j τ)
                      (levelH I k dx dy j τ) 0 := by
                    simpa using ((hasDerivAt_id (0:ℝ)).mul_const (levelH I k dx dy j τ)).const_add (H j τ)
                  have h2 := hFderiv (H j τ + 0 * levelH I k dx dy j τ)
                  have := (h2.comp (0:ℝ) hin).const_mul (Δ τ)
                  convert this using 2 <;> first | rfl | simp
                have hderiv : HasDerivAt φ D0 0 := by
                  rw [hφeq, hD0]
                  have := (hA.fun_sub hBd).fun_sub hCd
                  convert this using 1 <;> first | rfl | (simp only [Finset.sum_neg_distrib]; ring)
                have hD0le : D0 ≤ 0 := by
                  have hslope := hderiv.tendsto_slope_zero_right
                  refine le_of_tendsto hslope ?_
                  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
                  simp only [zero_add, smul_eq_mul]
                  have := hφle t ht.1.le ht.2.le
                  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.1.le) (by linarith)
                have e1 : ∑ j, ∑ τ ∈ Finset.Icc 1 I.T, Δ τ * (f (H j τ) * levelH I k dx dy j τ) =
                    (∑ i ∈ B, ∑ c, ∑ j, (∑ τ ∈ (Finset.Icc 1 I.T).filter
                        (fun τ => I.wgrid τ ≤ I.price i c j), Δ τ * f (H j τ)) * dx i c j) +
                    ∑ j, ∑ τ' ∈ Finset.Icc 1 I.T, (∑ τ ∈ (Finset.Icc 1 I.T).filter (fun τ => τ ≤ τ'),
                        Δ τ * f (H j τ)) * dy j τ' := by
                  simp only [levelH, mul_add, Finset.sum_add_distrib]
                  congr 1
                  · simp only [Finset.sum_filter, Finset.sum_mul, Finset.mul_sum]
                    calc _ = ∑ j, ∑ i ∈ B, ∑ τ ∈ Finset.Icc 1 I.T, ∑ c,
                          Δ τ * (f (H j τ) * if I.wgrid τ ≤ I.price i c j then dx i c j else 0) :=
                          Finset.sum_congr rfl fun j _ => Finset.sum_comm
                      _ = ∑ j, ∑ i ∈ B, ∑ c, ∑ τ ∈ Finset.Icc 1 I.T,
                          Δ τ * (f (H j τ) * if I.wgrid τ ≤ I.price i c j then dx i c j else 0) :=
                          Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
                      _ = ∑ i ∈ B, ∑ j, ∑ c, ∑ τ ∈ Finset.Icc 1 I.T,
                          Δ τ * (f (H j τ) * if I.wgrid τ ≤ I.price i c j then dx i c j else 0) :=
                          Finset.sum_comm
                      _ = ∑ i ∈ B, ∑ c, ∑ j, ∑ τ ∈ Finset.Icc 1 I.T,
                          Δ τ * (f (H j τ) * if I.wgrid τ ≤ I.price i c j then dx i c j else 0) :=
                          Finset.sum_congr rfl fun i _ => Finset.sum_comm
                      _ = _ := by
                        apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro c _
                        apply Finset.sum_congr rfl; intro j _; apply Finset.sum_congr rfl; intro τ _
                        split_ifs <;> ring
                  · apply Finset.sum_congr rfl; intro j _
                    simp only [Finset.mul_sum, Finset.sum_mul]
                    rw [Finset.sum_comm' (t' := Finset.Icc 1 I.T)
                      (s' := fun τ' => (Finset.Icc 1 I.T).filter (fun τ => τ ≤ τ'))]
                    · apply Finset.sum_congr rfl; intro τ' _; apply Finset.sum_congr rfl; intro τ _; ring
                    · intro a b; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
                have hD0eq : D0 = (∑ i ∈ B, ∑ c, ∑ j, g i c j * (x' i c j - x i c j)) +
                    ∑ j, ∑ τ ∈ Finset.Icc 1 I.T, Gy j τ * (y' j τ - y j τ) := by
                  rw [hD0, e1]
                  simp only [hg, hGy, hdx, hdy, sub_mul, Finset.sum_sub_distrib]
                  ring
                linarith
              set xh : U → C → V → ℝ := fun i c j => if g i c j = 0 then 0 else x i c j with hxh
              set yh : V → ℕ → ℝ := fun j τ => if Gy j τ = 0 then 0 else y j τ with hyh
              have xh0 : ∀ i c j, 0 ≤ xh i c j := by
                intro i c j; simp only [hxh]; split_ifs
                · exact le_refl _
                · exact hx0 i c j
              have xhle : ∀ i c j, xh i c j ≤ x i c j := by
                intro i c j; simp only [hxh]; split_ifs
                · exact hx0 i c j
                · exact le_refl _
              have yh0 : ∀ j τ, 0 ≤ yh j τ := by
                intro j τ; simp only [hyh]; split_ifs
                · exact le_refl _
                · exact hy0 j τ
              have yhle : ∀ j τ, yh j τ ≤ y j τ := by
                intro j τ; simp only [hyh]; split_ifs
                · exact hy0 j τ
                · exact le_refl _
              have gxh : ∀ i c j, g i c j * xh i c j = g i c j * x i c j := by
                intro i c j; simp only [hxh]; split_ifs with h
                · rw [h]; ring
                · rfl
              have gyh : ∀ j τ, Gy j τ * yh j τ = Gy j τ * y j τ := by
                intro j τ; simp only [hyh]; split_ifs with h
                · rw [h]; ring
                · rfl
              have slack : ∀ j, (∑ i ∈ B, ∑ c, xh i c j) + ∑ τ ∈ Finset.Icc 1 I.T, yh j τ < 1 := by
                intro j
                by_contra hcon
                have hge := not_lt.mp hcon
                have hsum : (∑ i ∈ B, ∑ c, (x i c j - xh i c j)) + ∑ τ ∈ Finset.Icc 1 I.T, (y j τ - yh j τ) = 0 := by
                  have hle1 : (∑ i ∈ B, ∑ c, xh i c j) ≤ ∑ i ∈ B, ∑ c, x i c j :=
                    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun c _ => xhle i c j
                  have hle2 : (∑ τ ∈ Finset.Icc 1 I.T, yh j τ) ≤ ∑ τ ∈ Finset.Icc 1 I.T, y j τ :=
                    Finset.sum_le_sum fun τ _ => yhle j τ
                  simp only [Finset.sum_sub_distrib]
                  linarith [hcap j]
                have hn1 : 0 ≤ ∑ i ∈ B, ∑ c, (x i c j - xh i c j) :=
                  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun c _ => sub_nonneg.mpr (xhle i c j)
                have hn2 : 0 ≤ ∑ τ ∈ Finset.Icc 1 I.T, (y j τ - yh j τ) :=
                  Finset.sum_nonneg fun τ _ => sub_nonneg.mpr (yhle j τ)
                have hs1 : ∑ i ∈ B, ∑ c, (x i c j - xh i c j) = 0 := by linarith
                have hs2 : ∑ τ ∈ Finset.Icc 1 I.T, (y j τ - yh j τ) = 0 := by linarith
                have hxe : ∀ i ∈ B, ∀ c, xh i c j = x i c j := by
                  intro i hi c
                  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg
                    fun c _ => sub_nonneg.mpr (xhle i c j))).mp hs1 i hi
                  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun c _ => sub_nonneg.mpr (xhle i c j))).mp h1 c
                    (Finset.mem_univ _)
                  linarith
                have hye : ∀ τ ∈ Finset.Icc 1 I.T, yh j τ = y j τ := by
                  intro τ hτ
                  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun τ _ => sub_nonneg.mpr (yhle j τ))).mp hs2 τ hτ
                  linarith
                have hgx : ∀ i ∈ B, ∀ c, g i c j = 0 → x i c j = 0 := by
                  intro i hi c hgz
                  rw [← hxe i hi c]; simp only [hxh, hgz, if_true]
                have hgy : ∀ τ ∈ Finset.Icc 1 I.T, Gy j τ = 0 → y j τ = 0 := by
                  intro τ hτ hgz
                  rw [← hye τ hτ]; simp only [hyh, hgz, if_true]
                have htot : (∑ i ∈ B, ∑ c, x i c j) + ∑ τ ∈ Finset.Icc 1 I.T, y j τ = 1 := by
                  have hle1 : (∑ i ∈ B, ∑ c, xh i c j) ≤ ∑ i ∈ B, ∑ c, x i c j :=
                    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun c _ => xhle i c j
                  have hle2 : (∑ τ ∈ Finset.Icc 1 I.T, yh j τ) ≤ ∑ τ ∈ Finset.Icc 1 I.T, y j τ :=
                    Finset.sum_le_sum fun τ _ => yhle j τ
                  linarith [hcap j]
                set Lset := (Finset.Icc 1 I.T).filter (fun τ => (∃ i ∈ B, ∃ c, 0 < x i c j ∧
                  I.price i c j = I.wgrid τ) ∨ 0 < y j τ) with hLset
                have hne : Lset.Nonempty := by
                  by_contra hemp
                  rw [Finset.not_nonempty_iff_eq_empty] at hemp
                  have hx' : ∀ i ∈ B, ∀ c, x i c j = 0 := by
                    intro i hi c
                    by_contra hxne
                    have hxpos : 0 < x i c j := lt_of_le_of_ne (hx0 i c j) (Ne.symm hxne)
                    obtain ⟨t, ht, hp⟩ := I.price_mem i c j
                    have : t ∈ Lset := by
                      rw [hLset, Finset.mem_filter]; exact ⟨ht, Or.inl ⟨i, hi, c, hxpos, hp⟩⟩
                    rw [hemp] at this; simp at this
                  have hy' : ∀ τ ∈ Finset.Icc 1 I.T, y j τ = 0 := by
                    intro τ hτ
                    by_contra hyne
                    have hypos : 0 < y j τ := lt_of_le_of_ne (hy0 j τ) (Ne.symm hyne)
                    have : τ ∈ Lset := by
                      rw [hLset, Finset.mem_filter]; exact ⟨hτ, Or.inr hypos⟩
                    rw [hemp] at this; simp at this
                  have : (∑ i ∈ B, ∑ c, x i c j) + ∑ τ ∈ Finset.Icc 1 I.T, y j τ = 0 := by
                    rw [Finset.sum_eq_zero (fun i hi => Finset.sum_eq_zero (fun c _ => hx' i hi c)),
                      Finset.sum_eq_zero hy']; simp
                  linarith
                set τ0 := Lset.min' hne with hτ0
                have hτ0mem : τ0 ∈ Lset := Finset.min'_mem _ _
                have hτ0min : ∀ τ ∈ Lset, τ0 ≤ τ := fun τ hτ => Finset.min'_le _ _ hτ
                have hτ0I : τ0 ∈ Finset.Icc 1 I.T := (Finset.mem_filter.mp hτ0mem).1
                have hτ0T : τ0 ≤ I.T := (Finset.mem_Icc.mp hτ0I).2
                have hHone : ∀ τ ∈ Finset.Icc 1 τ0, H j τ = 1 := by
                  intro τ hτ
                  rw [Finset.mem_Icc] at hτ
                  rw [← htot]
                  simp only [hH, levelH]
                  congr 1
                  · apply Finset.sum_congr rfl; intro i hi; apply Finset.sum_congr rfl; intro c _
                    by_cases hxz0 : x i c j = 0
                    · simp [hxz0]
                    · have hxpos : 0 < x i c j := lt_of_le_of_ne (hx0 i c j) (Ne.symm hxz0)
                      obtain ⟨t, ht, hp⟩ := I.price_mem i c j
                      have htL : t ∈ Lset := by
                        rw [hLset, Finset.mem_filter]; exact ⟨ht, Or.inl ⟨i, hi, c, hxpos, hp⟩⟩
                      have h1 := hτ0min t htL
                      rw [Finset.mem_Icc] at ht
                      rw [if_pos]
                      rw [hp]; exact (wle τ t (by omega) ht.2).mpr (by omega)
                  · apply Finset.sum_subset
                    · intro t; simp only [Finset.mem_Icc]; omega
                    · intro t ht hnt
                      by_contra hyne
                      have hypos : 0 < y j t := lt_of_le_of_ne (hy0 j t) (Ne.symm hyne)
                      have htL : t ∈ Lset := by
                        rw [hLset, Finset.mem_filter]; exact ⟨ht, Or.inr hypos⟩
                      have h1 := hτ0min t htL
                      simp only [Finset.mem_Icc] at ht hnt
                      omega
                have hsumτ0 : ∑ τ ∈ Finset.Icc 1 τ0, Δ τ * f (H j τ) = I.wgrid τ0 := by
                  rw [← tele τ0 hτ0T]
                  apply Finset.sum_congr rfl; intro τ hτ
                  rw [hHone τ hτ, hf1, mul_one]
                rcases (Finset.mem_filter.mp hτ0mem).2 with ⟨i, hi, c, hxpos, hp⟩ | hypos
                · have : g i c j = 0 := by
                    simp only [hg, hp]
                    rw [filt1 τ0 hτ0T, hsumτ0, sub_self]
                  linarith [hgx i hi c this]
                · have : Gy j τ0 = 0 := by
                    simp only [hGy]
                    rw [filt2 τ0 hτ0T, hsumτ0, sub_self]
                  linarith [hgy τ0 hτ0I this]
              obtain ⟨ε, hε0, hε⟩ : ∃ ε > 0, ∀ j, (∑ i ∈ B, ∑ c, xh i c j) + ∑ τ ∈ Finset.Icc 1 I.T, yh j τ + ε ≤ 1 := by
                by_cases hV : Nonempty V
                · refine ⟨Finset.univ.inf' Finset.univ_nonempty (fun j => 1 - ((∑ i ∈ B, ∑ c, xh i c j) +
                    ∑ τ ∈ Finset.Icc 1 I.T, yh j τ)), ?_, ?_⟩
                  · rw [gt_iff_lt, Finset.lt_inf'_iff]
                    intro j _; linarith [slack j]
                  · intro j
                    have := Finset.inf'_le (fun j => 1 - ((∑ i ∈ B, ∑ c, xh i c j) +
                      ∑ τ ∈ Finset.Icc 1 I.T, yh j τ)) (Finset.mem_univ j)
                    linarith
                · refine ⟨1, one_pos, fun j => absurd ⟨j⟩ hV⟩
              set A : U → C → ℝ := fun i c => ∑ j, I.ξ i c j * g i c j with hA
              set Vv : U → ℝ := fun i => ∑ c, ∑ j, g i c j * x i c j with hVv
              have key : ∀ i0 ∈ B, ∀ c0, A i0 c0 ≤ Vv i0 := by
                intro i0 hi0 c0
                have hbi0 : I.batch i0 = k := (memB i0).mp hi0
                set S := ∑ j, I.ξ i0 c0 j with hS
                have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => I.ξ_nonneg _ _ _
                set s := min 1 (ε / (1 + S)) with hs
                have hs0 : 0 < s := lt_min one_pos (div_pos hε0 (by linarith))
                have hs1 : s ≤ 1 := min_le_left _ _
                have hsξ : ∀ j, s * I.ξ i0 c0 j ≤ ε := by
                  intro j
                  have h1 : I.ξ i0 c0 j ≤ S := Finset.single_le_sum (fun j _ => I.ξ_nonneg i0 c0 j) (Finset.mem_univ j)
                  have h2 : s ≤ ε / (1 + S) := min_le_right _ _
                  have h3 : ε / (1 + S) * (1 + S) = ε := div_mul_cancel₀ _ (by linarith)
                  have h4 := I.ξ_nonneg i0 c0 j
                  nlinarith
                set Xc : C → V → ℝ := fun c j => if c = c0 then I.ξ i0 c0 j else 0 with hXc
                set x' : U → C → V → ℝ := fun i c j => if i = i0 then (1 - s) * xh i c j + s * Xc c j
                  else xh i c j with hx'
                set z' : U → C → ℝ := fun i c => if i = i0 then (1 - s) * z i c + s * (if c = c0 then 1 else 0)
                  else z i c with hz'
                have hXc0 : ∀ c j, 0 ≤ Xc c j := by
                  intro c j; simp only [hXc]; split_ifs
                  · exact I.ξ_nonneg _ _ _
                  · exact le_refl _
                have feas' : MCAStageFeasible I k η x' yh z' := by
                  have h1s : 0 ≤ 1 - s := by linarith
                  refine ⟨?_, yh0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                  · intro i c j; simp only [hx']; split_ifs
                    · nlinarith [mul_nonneg h1s (xh0 i c j), mul_nonneg hs0.le (hXc0 c j)]
                    · exact xh0 i c j
                  · intro i c; simp only [hz']; split_ifs
                    · nlinarith [mul_nonneg h1s (hz0 i c)]
                    · nlinarith [mul_nonneg h1s (hz0 i c)]
                    · exact hz0 i c
                  · intro i c j hi
                    have hne : i ≠ i0 := fun h => hi (h ▸ hbi0)
                    simp only [hx', hne, if_false, hxh]
                    split_ifs
                    · rfl
                    · exact hxb i c j hi
                  · intro i c hi
                    have hne : i ≠ i0 := fun h => hi (h ▸ hbi0)
                    simp only [hz', hne, if_false]
                    exact hzb i c hi
                  · intro j
                    have hle : ∀ i c, x' i c j ≤ xh i c j + (if i = i0 then Xc c j * s else 0) := by
                      intro i c; simp only [hx']; split_ifs
                      · nlinarith [mul_nonneg hs0.le (xh0 i c j)]
                      · linarith
                    have hsum : (∑ i ∈ B, ∑ c, x' i c j) ≤ (∑ i ∈ B, ∑ c, xh i c j) + s * I.ξ i0 c0 j := by
                      calc (∑ i ∈ B, ∑ c, x' i c j) ≤ ∑ i ∈ B, ∑ c, (xh i c j + (if i = i0 then Xc c j * s else 0)) :=
                            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun c _ => hle i c
                        _ = (∑ i ∈ B, ∑ c, xh i c j) + s * I.ξ i0 c0 j := by
                            simp only [Finset.sum_add_distrib]
                            congr 1
                            rw [Finset.sum_eq_single_of_mem i0 hi0 (fun b _ hb => by simp [hb])]
                            rw [Finset.sum_eq_single_of_mem c0 (Finset.mem_univ _) (fun b _ hb => by simp [hXc, hb])]
                            simp [hXc, mul_comm]
                    linarith [hε j, hsξ j]
                  · intro i hi
                    simp only [hz']; split_ifs with h
                    · subst h
                      have e : ∑ c, ((1 - s) * z i c + s * (if c = c0 then (1:ℝ) else 0)) = (1 - s) * ∑ c, z i c + s := by
                        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
                        simp
                      rw [e]; nlinarith [hzs i hi]
                    · exact hzs i hi
                  · intro i c j hi
                    simp only [hx', hz']; split_ifs with h hc
                    · subst h; subst hc
                      simp only [hXc, if_true]
                      nlinarith [mul_le_mul_of_nonneg_left (le_trans (xhle i c j) (hxz i c j hi)) h1s]
                    · subst h
                      simp only [hXc, hc, if_false]
                      nlinarith [mul_le_mul_of_nonneg_left (le_trans (xhle i c j) (hxz i c j hi)) h1s]
                    · exact le_trans (xhle i c j) (hxz i c j hi)
                  · intro j τ hτ
                    exact le_trans (yhle j τ) (hyη j τ hτ)
                have hvi := VI x' yh z' feas'
                have hy2 : ∑ j, ∑ τ ∈ Finset.Icc 1 I.T, Gy j τ * (yh j τ - y j τ) = 0 := by
                  apply Finset.sum_eq_zero; intro j _; apply Finset.sum_eq_zero; intro τ _
                  rw [mul_sub, gyh, sub_self]
                have hx2 : ∑ i ∈ B, ∑ c, ∑ j, g i c j * (x' i c j - x i c j) = s * (A i0 c0 - Vv i0) := by
                  have hterm : ∀ i c j, g i c j * (x' i c j - x i c j) =
                      if i = i0 then s * (g i c j * Xc c j - g i c j * x i c j) else 0 := by
                    intro i c j
                    simp only [hx']
                    split_ifs
                    · have := gxh i c j
                      linear_combination (1 - s) * this
                    · rw [mul_sub, gxh, sub_self]
                  simp only [hterm]
                  rw [Finset.sum_eq_single_of_mem i0 hi0 (fun b _ hb => by simp [hb])]
                  have hXsum : ∑ c, ∑ j, g i0 c j * Xc c j = A i0 c0 := by
                    rw [Finset.sum_eq_single_of_mem c0 (Finset.mem_univ _) (fun b _ hb => by simp [hXc, hb])]
                    simp [hXc, hA, mul_comm]
                  rw [← hXsum]
                  simp only [hVv, if_true, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
                rw [hy2, hx2] at hvi
                by_contra hcon
                have : 0 < A i0 c0 - Vv i0 := by linarith [not_le.mp hcon]
                nlinarith
              have V0 : ∀ i, 0 ≤ Vv i := fun i =>
                Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun j _ => mul_nonneg (g0 i c j) (hx0 i c j)
              refine ⟨Vv, fun _ => 0, g, fun _ _ _ => 0, fun i c => max (Vv i - A i c) 0,
                V0, fun _ => le_refl _, g0, fun _ _ _ => le_refl _, fun _ _ => le_max_right _ _,
                fun _ => rfl, ?_⟩
              intro i c j hi
              have hiB : i ∈ B := (memB i).mpr hi
              have hAV := key i hiB
              have hφe : ∀ c, max (Vv i - A i c) 0 = Vv i - A i c := fun c => max_eq_left (sub_nonneg.mpr (hAV c))
              -- three nonnegative quantities summing to zero
              set a := ∑ c, ∑ j, g i c j * (I.ξ i c j * z i c - x i c j) with ha
              set b := ∑ c, (Vv i - A i c) * z i c with hb
              set d := Vv i * (1 - ∑ c, z i c) with hd
              have ha0 : 0 ≤ a := Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun j _ =>
                mul_nonneg (g0 i c j) (sub_nonneg.mpr (hxz i c j hi))
              have hb0 : 0 ≤ b := Finset.sum_nonneg fun c _ => mul_nonneg (sub_nonneg.mpr (hAV c)) (hz0 i c)
              have hd0 : 0 ≤ d := mul_nonneg (V0 i) (by linarith [hzs i hi])
              have hsum : a + b + d = 0 := by
                have ea : a = (∑ c, A i c * z i c) - Vv i := by
                  simp only [ha, hA, hVv, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
                  congr 1
                  apply Finset.sum_congr rfl; intro c _; apply Finset.sum_congr rfl; intro j _; ring
                have eb : b = Vv i * ∑ c, z i c - ∑ c, A i c * z i c := by
                  simp only [hb, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
                rw [ea, eb, hd]; ring
              have ha' : a = 0 := by linarith
              have hb' : b = 0 := by linarith
              have hd' : d = 0 := by linarith
              have hgterm : g i c j * (I.ξ i c j * z i c - x i c j) = 0 := by
                have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun c _ => Finset.sum_nonneg fun j _ =>
                  mul_nonneg (g0 i c j) (sub_nonneg.mpr (hxz i c j hi)))).mp ha' c (Finset.mem_univ _)
                exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
                  mul_nonneg (g0 i c j) (sub_nonneg.mpr (hxz i c j hi)))).mp h1 j (Finset.mem_univ _)
              have hzterm : (Vv i - A i c) * z i c = 0 :=
                (Finset.sum_eq_zero_iff_of_nonneg (fun c _ => mul_nonneg (sub_nonneg.mpr (hAV c)) (hz0 i c))).mp
                  hb' c (Finset.mem_univ _)
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
              · linear_combination -hd'
              · linear_combination -hgterm
              · ring
              · show max (Vv i - A i c) 0 * z i c = 0
                rw [hφe c]; exact hzterm
              · show _ - Vv i + max (Vv i - A i c) 0 = 0
                rw [hφe c]; simp only [hA]; ring
              · simp only [hg]; ring
