-- Prove2me | solution 1 for BauerleRiederMDP.LQ.Supplement.theorem_7_6_4
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T08:05:53.653005+00:00
-- url     : https://prove2.me/submissions/685f3168-e645-4637-be61-d5b7ad840b0a

import Mathlib
import Definitions.hex_57.hex_11.Def_MDPFinance_InfiniteHorizonApplications_Casino

open MDPFinance.InfiniteHorizonApplications


/-- **Theorem 7.6.4 (fair casino game)** (Bäuerle & Rieder, *Markov Decision Processes with
Applications to Finance* (2011), Theorem 7.6.4, p.229, PDF 240, model of §7.6.3, pp.226–227,
PDF 237–238). If `p = 1/2`, then the maximal probability that the player will reach `B` before going
bankrupt is `J_∞(x) = x/B`, `x ∈ E`, and every stationary strategy `(f, f, …)` with `f(x) > 0` for
`x > 0` is optimal.

**Formalization Note.** The casino model is the published `MDPFinance.InfiniteHorizonApplications
.CasinoMarket` (state space `E = {0, …, B}` as `Fin (B + 1)`, bets `D(x) = {0, …, min(x, B − x)}`,
`J_∞` the supremum over all Markov policies, `J_f` the value of `(f, f, …)`). `B ∈ ℕ` is the book's
`B ≥ 1` (for `B = 0` the formula `x/B` has no meaning). A rule `f` is a decision rule,
`f(x) ∈ D(x)`. Since `D(B) = {0}`, "`f(x) > 0` for `x > 0`" is required for `0 < x < B`, the states
at which a positive bet is feasible. -/
theorem solution (Mk : CasinoMarket) (hB : 1 ≤ Mk.B) (hp : Mk.p = 1 / 2) :
    (∀ x : Fin (Mk.B + 1), Mk.Jinf x = (x.1 : ℝ) / Mk.B) ∧
    ∀ f : Fin (Mk.B + 1) → ℕ, (∀ x, f x ∈ Mk.D x) → (∀ x, 0 < x.1 → x.1 < Mk.B → 0 < f x) →
      ∀ x, Mk.Jinfpi f x = Mk.Jinf x := by
        classical
        have hBpos : (0:ℝ) < Mk.B := by exact_mod_cast hB
        have hp0 := Mk.hp0
        have hp1 := Mk.hp1
        have h1p : (0:ℝ) ≤ 1 - Mk.p := by linarith
        have hnn : ∀ n (π : ℕ → Fin (Mk.B + 1) → ℕ) x, 0 ≤ Mk.VpiSeq π n x := by
          intro n
          induction n with
          | zero =>
            intro π x
            simp only [CasinoMarket.VpiSeq]
            split_ifs <;> norm_num
          | succ n ih =>
            intro π x
            simp only [CasinoMarket.VpiSeq]
            split_ifs
            · norm_num
            · norm_num
            · exact add_nonneg (mul_nonneg hp0.le (ih _ _)) (mul_nonneg h1p (ih _ _))
        have hub : ∀ n (π : ℕ → Fin (Mk.B + 1) → ℕ) x, Mk.VpiSeq π n x ≤ (x.1:ℝ) / Mk.B := by
          intro n
          induction n with
          | zero =>
            intro π x
            simp only [CasinoMarket.VpiSeq]
            split_ifs with h
            · rw [h, div_self hBpos.ne']
            · positivity
          | succ n ih =>
            intro π x
            simp only [CasinoMarket.VpiSeq]
            split_ifs with h1 h2
            · rw [h2, div_self hBpos.ne']
            · positivity
            · refine le_trans (add_le_add (mul_le_mul_of_nonneg_left (ih _ _) hp0.le)
                (mul_le_mul_of_nonneg_left (ih _ _) h1p)) (le_of_eq ?_)
              simp only [Fin.val_mk]
              rw [Nat.cast_sub (by omega), hp]
              push_cast
              field_simp
              ring
        have main : ∀ f : Fin (Mk.B + 1) → ℕ, (∀ x, f x ∈ Mk.D x) →
            (∀ x, 0 < x.1 → x.1 < Mk.B → 0 < f x) → ∀ x, Mk.Jinfpi f x = (x.1 : ℝ) / Mk.B := by
          intro f hfD hfpos
          have hfD' : ∀ x, f x ≤ min x.1 (Mk.B - x.1) := fun x => by
            have := hfD x
            simp [CasinoMarket.D] at this
            omega
          have hV0 : ∀ x, Mk.Vpi f 0 x = if x.1 = Mk.B then 1 else 0 := fun x => rfl
          have hVbd : ∀ n x, (x.1 = 0 ∨ x.1 = Mk.B) → Mk.Vpi f (n+1) x = if x.1 = Mk.B then 1 else 0 := by
            intro n x h
            simp only [CasinoMarket.Vpi, CasinoMarket.VpiSeq, if_pos h]
          have hVint : ∀ n x (h : ¬ (x.1 = 0 ∨ x.1 = Mk.B)), Mk.Vpi f (n+1) x =
              Mk.p * Mk.Vpi f n ⟨x.1 + f x, by have := hfD' x; omega⟩ +
              (1 - Mk.p) * Mk.Vpi f n ⟨x.1 - f x, by omega⟩ := by
            intro n x h
            have hm : min (f x) (min x.1 (Mk.B - x.1)) = f x := min_eq_left (hfD' x)
            simp only [CasinoMarket.Vpi, CasinoMarket.VpiSeq, if_neg h, hm]
          have hmono : ∀ n x, Mk.Vpi f n x ≤ Mk.Vpi f (n+1) x := by
            intro n
            induction n with
            | zero =>
              intro x
              by_cases h : x.1 = 0 ∨ x.1 = Mk.B
              · rw [hVbd 0 x h, hV0]
              · rw [hV0, if_neg (by tauto)]
                exact hnn _ _ _
            | succ n ih =>
              intro x
              by_cases h : x.1 = 0 ∨ x.1 = Mk.B
              · rw [hVbd _ x h, hVbd _ x h]
              · rw [hVint _ x h, hVint (n+1) x h]
                exact add_le_add (mul_le_mul_of_nonneg_left (ih _) hp0.le)
                  (mul_le_mul_of_nonneg_left (ih _) h1p)
          set J : Fin (Mk.B + 1) → ℝ := fun y => ⨆ n, Mk.Vpi f n y with hJdef
          have hbdd : ∀ y, BddAbove (Set.range fun n => Mk.Vpi f n y) := fun y =>
            ⟨(y.1:ℝ)/Mk.B, by rintro _ ⟨n, rfl⟩; exact hub n _ y⟩
          have htend : ∀ y, Filter.Tendsto (fun n => Mk.Vpi f n y) Filter.atTop (nhds (J y)) :=
            fun y => tendsto_atTop_ciSup (monotone_nat_of_le_succ (fun n => hmono n y)) (hbdd y)
          have hJle : ∀ y, J y ≤ (y.1:ℝ)/Mk.B := fun y => ciSup_le (fun n => hub n _ y)
          have hJbd : ∀ y, (y.1 = 0 ∨ y.1 = Mk.B) → J y = if y.1 = Mk.B then 1 else 0 := by
            intro y h
            have : ∀ n, Mk.Vpi f n y = if y.1 = Mk.B then 1 else 0 := by
              intro n
              cases n with
              | zero => exact hV0 y
              | succ n => exact hVbd n y h
            simp only [hJdef, this, ciSup_const]
          have hJint : ∀ x (h : ¬ (x.1 = 0 ∨ x.1 = Mk.B)), J x =
              Mk.p * J ⟨x.1 + f x, by have := hfD' x; omega⟩ +
              (1 - Mk.p) * J ⟨x.1 - f x, by omega⟩ := by
            intro x h
            refine tendsto_nhds_unique ((htend x).comp (Filter.tendsto_add_atTop_nat 1)) ?_
            have := ((htend ⟨x.1 + f x, by have := hfD' x; omega⟩).const_mul Mk.p).add
              ((htend ⟨x.1 - f x, by omega⟩).const_mul (1 - Mk.p))
            refine this.congr ?_
            intro n
            simp only [Function.comp]
            rw [hVint n x h]
          set D : Fin (Mk.B + 1) → ℝ := fun y => (y.1:ℝ)/Mk.B - J y with hDdef
          obtain ⟨y0, -, hy0⟩ := Finset.exists_max_image Finset.univ D Finset.univ_nonempty
          obtain ⟨z, hzS, hz⟩ := Finset.exists_max_image (Finset.univ.filter (fun y => D y = D y0))
            (fun y => y.1) ⟨y0, by simp⟩
          have hzM : D z = D y0 := (Finset.mem_filter.1 hzS).2
          have hDz : D z ≤ 0 := by
            by_cases hzb : z.1 = 0 ∨ z.1 = Mk.B
            · simp only [hDdef]
              rw [hJbd z hzb]
              rcases hzb with h | h
              · rw [if_neg (by omega), h]; simp
              · rw [if_pos h, h, div_self hBpos.ne']; simp
            · exfalso
              have hfz := hfD' z
              have hpos : 0 < f z := hfpos z (by omega) (by omega)
              have e := hJint z hzb
              have hw := hy0 ⟨z.1 + f z, by omega⟩ (Finset.mem_univ _)
              have hv := hy0 ⟨z.1 - f z, by omega⟩ (Finset.mem_univ _)
              simp only [hDdef] at hw hv hzM
              rw [Nat.cast_sub (by omega)] at hv
              push_cast at hw hv
              rw [hp] at e
              have hwM : D ⟨z.1 + f z, by omega⟩ = D y0 := by
                simp only [hDdef]
                push_cast
                apply le_antisymm hw
                rw [← hzM, e]
                have : ((z.1:ℝ) + f z)/Mk.B + ((z.1:ℝ) - f z)/Mk.B = 2 * ((z.1:ℝ)/Mk.B) := by
                  field_simp; ring
                linarith
              have := hz ⟨z.1 + f z, by omega⟩ (by simp [hwM])
              simp at this
              omega
          intro x
          have : D x ≤ 0 := by linarith [hy0 x (Finset.mem_univ _)]
          show J x = _
          apply le_antisymm (hJle x)
          simp only [hDdef] at this
          linarith
        have hJinf : ∀ x : Fin (Mk.B + 1), Mk.Jinf x = (x.1 : ℝ) / Mk.B := by
          intro x
          apply le_antisymm
          · apply ciSup_le; intro π; apply ciSup_le; intro n; exact hub n π x
          · have hbD : ∀ y, Mk.bold y ∈ Mk.D y := by
              intro y; simp [CasinoMarket.D, CasinoMarket.bold]
            have hbpos : ∀ y : Fin (Mk.B + 1), 0 < y.1 → y.1 < Mk.B → 0 < Mk.bold y := by
              intro y h1 h2; simp only [CasinoMarket.bold]; omega
            rw [← main Mk.bold hbD hbpos x]
            exact le_ciSup (f := fun π => ⨆ n, Mk.VpiSeq π n x)
              ⟨(x.1:ℝ)/Mk.B, by rintro _ ⟨π, rfl⟩; exact ciSup_le (fun n => hub n π x)⟩ (fun _ => Mk.bold)
        refine ⟨hJinf, ?_⟩
        intro f hfD hfpos x
        rw [main f hfD hfpos x, hJinf x]
