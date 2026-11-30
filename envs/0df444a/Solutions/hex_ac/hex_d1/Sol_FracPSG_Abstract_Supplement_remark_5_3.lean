-- Prove2me | solution 1 for FracPSG.Abstract.Supplement.remark_5_3
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:12:07.226241+00:00
-- url     : https://prove2.me/submissions/ec47607e-0502-4e4a-ba58-cb075d9ef576

import Mathlib
import Definitions.hex_e4.hex_d9.Def_NonconvexSplitting_Shared_StandingAssumptions
import Definitions.hex_09.hex_98.Def_NonconvexSplitting_Shared_LimitingSubdiff
import Definitions.hex_5e.hex_ae.Def_NonconvexSplitting_ADMMKL_KLProperty
import Definitions.hex_f5.hex_95.Def_FracPSG_Abstract_Basic

open Filter Topology

open FracPSG
open FracPSG.Abstract

open NonconvexSplitting.Shared NonconvexSplitting.ADMMKL FracPSG.Abstract

/-- Remark 5.3 (Parameter conditions; Boţ–Dao–Li, arXiv:2003.04124v2, pp. 17–18). In the setting
of §5 with (H1) and (H4), if `inf βₙ > 0` then:
(1) `inf_{n, i ∈ I} α_{n−i} βₙ² > 0` and `εₙ/βₙ → 0` (the conditions of Lemma 5.1(iii));
(2) if moreover `εₙ = O(h(z_{n−ı̄}) − h(z_{n+1−ı̲}))`, then for every `z̄ ∈ Ω₀` (so `h(zₙ) ↓ h(z̄)`)
`εₙ/βₙ = O(√(h(z_{n−ı̄}) − h(z_{n+1−ı̲})))` and `∑_{k ≥ n} ε_k = O(√(h(z_{n−ı̄}) − h(z̄)))`, the
parameter conditions of Theorem 5.2(iv). Indices `n − ı̄`, `n + 1 − ı̲` are read through
`Int.toNat`, which only matters for finitely many `n`. -/
theorem solution {P : ℕ} {h : EuclideanSpace ℝ (Fin P) → EReal}
    {z : ℕ → EuclideanSpace ℝ (Fin P)} {α β ε : ℕ → ℝ} {Δ : ℤ → ℝ} {ilo ihi : ℤ}
    {lam : ℤ → ℝ}
    (hset : AbstractSetting h α β ε Δ ilo ihi lam)
    (hH1 : H1 h z α Δ) (hH4 : H4 α β ε)
    (hβ : ∃ b : ℝ, 0 < b ∧ ∀ n, b ≤ β n) :
    (∃ d : ℝ, DeltaLowerBound α β ilo ihi d) ∧
    Tendsto (fun n => ε n / β n) atTop (𝓝 0) ∧
    ((∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
        ε n ≤ C * ((h (z ((n : ℤ) - ihi).toNat)).toReal -
          (h (z ((n : ℤ) + 1 - ilo).toNat)).toReal)) →
      (∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
        ε n / β n ≤ C * Real.sqrt ((h (z ((n : ℤ) - ihi).toNat)).toReal -
          (h (z ((n : ℤ) + 1 - ilo).toNat)).toReal)) ∧
      ∀ zbar ∈ omega0 h z, ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
        ∑' k : ℕ, ε (n + k) ≤
          C * Real.sqrt ((h (z ((n : ℤ) - ihi).toNat)).toReal - (h zbar).toReal)) := by
            classical
            obtain ⟨a, ha, hα⟩ := hH4.1
            obtain ⟨b, hb, hβb⟩ := hβ
            have heps := hH4.2.2
            have he0 : Tendsto ε atTop (𝓝 0) := heps.tendsto_atTop_zero
            have hratio : Tendsto (fun n => ε n / β n) atTop (𝓝 0) := by
              apply squeeze_zero (fun n => div_nonneg (hset.eps_nonneg n) (hset.beta_pos n).le)
                (fun n => div_le_div_of_nonneg_left (hset.eps_nonneg n) hb (hβb n))
              simpa using he0.div_const b
            refine ⟨?_, hratio, ?_⟩
            · refine ⟨a * b ^ 2, mul_pos ha (sq_pos_of_pos hb), ?_⟩
              intro n i hi hni
              exact mul_le_mul (hα _) (pow_le_pow_left₀ hb.le (hβb n) 2) (sq_nonneg _) (hset.alpha_pos _).le
            have hmono : Antitone (fun n => h (z n)) := by
              apply antitone_nat_of_succ_le
              intro n
              have hnon : (0 : EReal) ≤ ((α n * Δ n ^ 2 : ℝ) : EReal) := by
                exact_mod_cast mul_nonneg (hset.alpha_pos n).le (sq_nonneg (Δ n))
              exact (le_add_of_nonneg_right hnon).trans (hH1 n)
            have hwindow : ∀ n : ℕ, ((n : ℤ) - ihi).toNat ≤ ((n : ℤ) + 1 - ilo).toNat := by
              intro n
              apply Int.toNat_le_toNat
              have := hset.ilo_le_ihi
              omega
            intro hC
            obtain ⟨C, hC⟩ := hC
            by_cases hall : ∀ n, h (z n) = ⊤
            · have hz : ∀ᶠ n in atTop, ε n = 0 := by
                filter_upwards [hC] with n hn
                have : ε n ≤ 0 := by simpa [hall] using hn
                exact le_antisymm this (hset.eps_nonneg n)
              constructor
              · refine ⟨0, ?_⟩
                filter_upwards [hz] with n hn
                simp [hn]
              · intro zbar hzbar
                obtain ⟨N, hN⟩ := eventually_atTop.1 hz
                refine ⟨0, eventually_atTop.2 ⟨N, ?_⟩⟩
                intro n hn
                have hzall : ∀ k : ℕ, ε (n + k) = 0 := by
                  intro k
                  exact hN _ (by omega)
                simp only [hzall, tsum_zero, zero_mul, le_refl]
            push Not at hall
            obtain ⟨N, hN⟩ := hall
            have hfinite : ∀ n, N ≤ n → h (z n) ≠ ⊤ := by
              intro n hn
              exact ne_top_of_le_ne_top hN (hmono hn)
            have hrealmono : ∀ i j, N ≤ i → i ≤ j → (h (z j)).toReal ≤ (h (z i)).toReal := by
              intro i j hi hij
              exact EReal.toReal_le_toReal (hmono hij) (hset.proper.1 _) (hfinite i hi)
            have hlarge : ∀ᶠ n : ℕ in atTop, N ≤ ((n : ℤ) - ihi).toNat := by
              refine eventually_atTop.2 ⟨N + ihi.toNat, ?_⟩
              intro n hn
              have hi : ihi ≤ (ihi.toNat : ℤ) := Int.self_le_toNat ihi
              omega
            have hgap : ∀ᶠ n : ℕ in atTop, 0 ≤
                (h (z ((n : ℤ) - ihi).toNat)).toReal -
                (h (z ((n : ℤ) + 1 - ilo).toNat)).toReal := by
              filter_upwards [hlarge] with n hn
              exact sub_nonneg.2 (hrealmono _ _ hn (hwindow n))
            have hC' : ∀ᶠ n : ℕ in atTop, ε n ≤ max C 0 *
                ((h (z ((n : ℤ) - ihi).toNat)).toReal -
                (h (z ((n : ℤ) + 1 - ilo).toNat)).toReal) := by
              filter_upwards [hC, hgap] with n hn hg
              exact hn.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hg)
            have hCb : 0 ≤ max C 0 := le_max_right _ _
            have hsqrt : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → x ≤ Real.sqrt x := by
              intro x hx hx1
              nlinarith [Real.sq_sqrt hx, Real.sqrt_nonneg x, mul_self_le_mul_self hx hx1]
            have hevent : ∀ᶠ n in atTop, ε n ≤ 1 := by
              exact (tendsto_order.1 he0).2 1 zero_lt_one |>.mono (fun _ h => h.le)
            constructor
            · refine ⟨(max C 0 + 1) / b, ?_⟩
              filter_upwards [hC', hgap, hevent] with n hn hg he
              let x := (h (z ((n : ℤ) - ihi).toNat)).toReal -
                (h (z ((n : ℤ) + 1 - ilo).toNat)).toReal
              have hbound : ε n ≤ (max C 0 + 1) * Real.sqrt x := by
                by_cases hx : x ≤ 1
                · have := hsqrt x hg hx
                  nlinarith [mul_le_mul_of_nonneg_left this hCb, Real.sqrt_nonneg x]
                · have hs : 1 ≤ Real.sqrt x := by
                    nlinarith [Real.sq_sqrt hg, Real.sqrt_nonneg x]
                  nlinarith [mul_nonneg hCb (Real.sqrt_nonneg x)]
              calc
                ε n / β n ≤ ε n / b := div_le_div_of_nonneg_left (hset.eps_nonneg n) hb (hβb n)
                _ ≤ ((max C 0 + 1) * Real.sqrt x) / b := div_le_div_of_nonneg_right hbound hb.le
                _ = ((max C 0 + 1) / b) * Real.sqrt x := by ring
            · intro zbar hzbar
              have hlim := hzbar.2
              have hlower : ∀ n, h zbar ≤ h (z n) := hmono.le_of_tendsto hlim
              have hbarfinite : h zbar ≠ ⊤ := ne_top_of_le_ne_top hN (hlower N)
              have hrlower : ∀ n, N ≤ n → (h zbar).toReal ≤ (h (z n)).toReal := by
                intro n hn
                exact EReal.toReal_le_toReal (hlower n) (hset.proper.1 _) (hfinite n hn)
              have hsum : ∀ (u : ℕ → ℝ) (v : ℝ), Antitone u → (∀ k, v ≤ u k) →
                  ∀ L m : ℕ, ∑ k ∈ Finset.range m, (u k - u (k + L)) ≤
                    (L : ℝ) * (u 0 - v) := by
                intro u v hu hv L
                induction L with
                | zero => intro m; simp
                | succ L ih =>
                  intro m
                  have ht : ∑ k ∈ Finset.range m, (u (k + L) - u (k + L + 1)) =
                      u L - u (m + L) := by
                    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
                      Finset.sum_range_sub' (fun k => u (k + L)) m
                  have heq : ∑ k ∈ Finset.range m, (u k - u (k + (L + 1))) =
                      (∑ k ∈ Finset.range m, (u k - u (k + L))) +
                        ∑ k ∈ Finset.range m, (u (k + L) - u (k + L + 1)) := by
                    rw [← Finset.sum_add_distrib]
                    apply Finset.sum_congr rfl
                    intro k hk
                    simp only [Nat.add_assoc]
                    ring
                  rw [heq, ht, Nat.cast_add, Nat.cast_one]
                  have := ih m
                  have := hu (Nat.zero_le L)
                  have := hv (m + L)
                  nlinarith
              let L : ℕ := (ihi + 1 - ilo).toNat
              have hL : (L : ℤ) = ihi + 1 - ilo := by
                dsimp [L]
                rw [Int.toNat_of_nonneg]
                have := hset.ilo_le_ihi
                omega
              have hindices : ∀ n : ℕ, N + ihi.toNat ≤ n → ∀ k : ℕ,
                  ((n + k : ℕ) : ℤ) - ihi ≥ 0 ∧
                  (((n + k : ℕ) : ℤ) - ihi).toNat = ((n : ℤ) - ihi).toNat + k ∧
                  (((n + k : ℕ) : ℤ) + 1 - ilo).toNat = ((n : ℤ) - ihi).toNat + k + L := by
                intro n hn k
                have := Int.self_le_toNat ihi
                omega
              obtain ⟨M, hM⟩ := eventually_atTop.1 hC'
              let D : ℝ := (h (z N)).toReal - (h zbar).toReal
              have hD : 0 ≤ D := sub_nonneg.2 (hrlower N le_rfl)
              refine ⟨max C 0 * (L : ℝ) * (D + 1), ?_⟩
              refine eventually_atTop.2 ⟨max M (N + ihi.toNat), ?_⟩
              intro n hn
              have hnM : M ≤ n := (le_max_left _ _).trans hn
              have hnN : N + ihi.toNat ≤ n := (le_max_right _ _).trans hn
              let p : ℕ := ((n : ℤ) - ihi).toNat
              have hp : N ≤ p := by
                have := Int.self_le_toNat ihi
                dsimp [p]
                omega
              let u : ℕ → ℝ := fun k => (h (z (p + k))).toReal
              let v : ℝ := (h zbar).toReal
              have hu : Antitone u := by
                intro i j hij
                exact hrealmono _ _ (by omega) (by omega)
              have hv : ∀ k, v ≤ u k := by
                intro k
                exact hrlower _ (by omega)
              have hepsbound : ∑' k : ℕ, ε (n + k) ≤ max C 0 * (L : ℝ) * (u 0 - v) := by
                apply Real.tsum_le_of_sum_range_le (fun k => hset.eps_nonneg _)
                intro m
                calc
                  ∑ k ∈ Finset.range m, ε (n + k) ≤
                      ∑ k ∈ Finset.range m, max C 0 * (u k - u (k + L)) := by
                    apply Finset.sum_le_sum
                    intro k hk
                    have hbound := hM (n + k) (by omega)
                    have hi := hindices n hnN k
                    simpa only [hi.2.1, hi.2.2, u, p, Nat.add_assoc] using hbound
                  _ = max C 0 * (∑ k ∈ Finset.range m, (u k - u (k + L))) := by
                    rw [Finset.mul_sum]
                  _ ≤ max C 0 * ((L : ℝ) * (u 0 - v)) :=
                    mul_le_mul_of_nonneg_left (hsum u v hu hv L m) hCb
                  _ = max C 0 * (L : ℝ) * (u 0 - v) := by ring
              have hx0 : 0 ≤ u 0 - v := sub_nonneg.2 (hv 0)
              have hxD : u 0 - v ≤ D := by
                have := hrealmono N p le_rfl hp
                dsimp [u, v, D] at *
                simpa only [Nat.add_zero] using sub_le_sub_right this (h zbar).toReal
              have hxroot : u 0 - v ≤ (D + 1) * Real.sqrt (u 0 - v) := by
                by_cases hx : u 0 - v ≤ 1
                · have := hsqrt _ hx0 hx
                  nlinarith [mul_nonneg hD (Real.sqrt_nonneg (u 0 - v))]
                · have hs : 1 ≤ Real.sqrt (u 0 - v) := by
                    nlinarith [Real.sq_sqrt hx0, Real.sqrt_nonneg (u 0 - v)]
                  nlinarith [mul_le_mul_of_nonneg_left hs hD]
              have hcoef : 0 ≤ max C 0 * (L : ℝ) := mul_nonneg hCb (Nat.cast_nonneg _)
              have hfinal := hepsbound.trans (mul_le_mul_of_nonneg_left hxroot hcoef)
              simpa only [u, v, p, Nat.add_zero, mul_assoc] using hfinal
