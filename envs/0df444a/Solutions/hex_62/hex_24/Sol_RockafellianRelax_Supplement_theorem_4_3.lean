-- Prove2me | solution 1 for RockafellianRelax.Supplement.theorem_4_3
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:26:18.717137+00:00
-- url     : https://prove2.me/submissions/7a8a7094-a8ec-4933-8f5b-c9a6f7402612

import Mathlib
import Definitions.hex_55.hex_cb.Def_RockafellianRelax_argmin
import Definitions.hex_ce.hex_01.Def_RockafellianRelax_epsArgmin
import Definitions.hex_3e.hex_c8.Def_RockafellianRelax_Supplement_IsProper
import Definitions.hex_c0.hex_14.Def_RockafellianRelax_Supplement_euclidNorm
import Definitions.hex_2a.hex_22.Def_RockafellianRelax_Supplement_euclidDist
import Definitions.hex_a7.hex_a0.Def_RockafellianRelax_Supplement_expObjective
import Definitions.hex_fd.hex_c6.Def_RockafellianRelax_Supplement_etaRate
import Definitions.hex_c6.hex_38.Def_RockafellianRelax_Supplement_RateSetting

open RockafellianRelax
open RockafellianRelax.Supplement

/-- **Theorem 4.3 (rates in expectation minimization), with the constant σ corrected.**
Royset, Chen & Eckstrand, arXiv:2204.04762v4, Theorem 4.3, p.12: "… then there are positive constants σ and τ such that for sufficiently
large θν and sufficiently small ‖pν − p‖₂: dist(xν, (ε + 2ην)-argmin_x f₀(x) + ∑ p_i f_i(x)) ≤ ην
(4.5) … Specifically, one can take τ = βσ and σ = max{1, sup_ν ‖yν‖₂ + √s(max{κ, √(3/(2α)) β} + κ)}
… (4.5) holds for θν ≥ 9β²/α² and ‖pν − p‖_∞ ≤ α/3."

Conjunct (1) is the existence claim. Conjunct (2) is the explicit claim, with the printed
`√(3/(2α)) β` replaced by `3β²/(2α)`. The printed constant is false; the proof derives
`fᵢ(x) ≤ γν = 3(ρ + ρ‖yν‖₂ + 2κ)/α ≤ 3β²/(2α)` (pp.13–14), and its last line (p.14) misstates this
bound as `β√(3/(2α))`.

**Formalization Note.** In (1), `σ, τ`, the threshold `Θ > 0` for `θν` and the threshold `δ > 0` for
`‖pν − p‖₂` depend only on the fixed data `n, s, p, f₀, fᵢ, ρ` and on a bound `Y` of `‖yν‖₂`. They
are chosen before `ε` and the sequences. In (2), the two infimum conditions on `κ` are written
pointwise, `α` is the least positive `pᵢ`, the supremum of `‖yν‖₂` is that of a bounded nonempty
real family, and `‖pν − p‖_∞ ≤ α/3` is written coordinatewise. `dist` is in `ℝ≥0∞`, `⊤` on `∅`. -/
theorem solution {n s : ℕ} (f0 : (Fin n → ℝ) → EReal) (fi : Fin s → (Fin n → ℝ) → EReal)
    (p : Fin s → ℝ) (hp : p ∈ stdSimplex ℝ (Fin s))
    (hf0 : IsProper f0) (hf0lsc : LowerSemicontinuous f0)
    (hfi : ∀ i, IsProper (fi i)) (hfilsc : ∀ i, LowerSemicontinuous (fi i))
    (ρ : ℝ) (hρ : 0 ≤ ρ) :
    (∀ Y : ℝ, ∃ σ τ Θ δ : ℝ, 0 < σ ∧ 0 < τ ∧ 0 < Θ ∧ 0 < δ ∧
      ∀ (ε : ℝ) (pseq : ℕ → Fin s → ℝ) (θ : ℕ → ℝ) (y : ℕ → Fin s → ℝ)
        (z : ℕ → (Fin s → ℝ) × (Fin n → ℝ)),
        RateSetting f0 fi p ρ ε pseq θ y z → (∀ ν, euclidNorm (y ν) ≤ Y) →
        ∀ ν, Θ ≤ θ ν → euclidNorm (pseq ν - p) ≤ δ →
          euclidDist (z ν).2
              (epsArgmin (expObjective f0 fi p)
                (ε + 2 * etaRate σ τ (θ ν) (euclidNorm (pseq ν - p))))
            ≤ ENNReal.ofReal (etaRate σ τ (θ ν) (euclidNorm (pseq ν - p)))) ∧
    (∀ (ε : ℝ) (pseq : ℕ → Fin s → ℝ) (θ : ℕ → ℝ) (y : ℕ → Fin s → ℝ)
      (z : ℕ → (Fin s → ℝ) × (Fin n → ℝ)),
      RateSetting f0 fi p ρ ε pseq θ y z →
      BddAbove (Set.range fun ν => euclidNorm (y ν)) →
      ∀ κ : ℝ, 0 ≤ κ →
      (∀ x, euclidNorm x ≤ ρ → ((-κ : ℝ) : EReal) ≤ f0 x) →
      (∀ i x, euclidNorm x ≤ ρ → f0 x < ⊤ → ((-κ : ℝ) : EReal) ≤ fi i x) →
      ∀ α : ℝ, IsLeast {a : ℝ | ∃ i, 0 < p i ∧ p i = a} α →
      let Y : ℝ := ⨆ ν, euclidNorm (y ν)
      let β : ℝ := Real.sqrt (2 * ρ + 2 * ρ * Y + 4 * κ)
      let σ : ℝ := max 1 (Y + Real.sqrt s * (max κ (3 * β ^ 2 / (2 * α)) + κ))
      let τ : ℝ := β * σ
      ∀ ν, 9 * β ^ 2 / α ^ 2 ≤ θ ν → (∀ i, |pseq ν i - p i| ≤ α / 3) →
        euclidDist (z ν).2
            (epsArgmin (expObjective f0 fi p)
              (ε + 2 * etaRate σ τ (θ ν) (euclidNorm (pseq ν - p))))
          ≤ ENNReal.ofReal (etaRate σ τ (θ ν) (euclidNorm (pseq ν - p)))) := by
            have F0 : ∀ v : Fin s → ℝ, euclidNorm v = √(∑ i, v i ^ 2) := by
              intro v
              unfold euclidNorm
              rw [EuclideanSpace.norm_eq]
              simp [Real.norm_eq_abs, sq_abs]
            have F2 : ∀ {k : ℕ} (v : Fin k → ℝ) (i : Fin k), |v i| ≤ euclidNorm v := by
              intro k v i
              have := PiLp.norm_apply_le (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin k)) i
              simpa [euclidNorm, Real.norm_eq_abs] using this
            have F3 : ∀ y v : Fin s → ℝ, y ⬝ᵥ v ≤ euclidNorm y * euclidNorm v := by
              intro y v
              rw [F0, F0]
              exact Real.sum_mul_le_sqrt_mul_sqrt Finset.univ y v
            have F1 : ∀ v : Fin s → ℝ, ∑ i, |v i| ≤ √(s : ℝ) * euclidNorm v := by
              intro v
              have := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => |v i|) (fun _ => (1:ℝ))
              simp only [mul_one, sq_abs, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul] at this
              rw [F0]; linarith
            have F5 : ∀ {k : ℕ} (v : Fin k → ℝ), 0 ≤ euclidNorm v := fun v => norm_nonneg _
            have F4 : ∀ v w : Fin s → ℝ, euclidNorm (v - w) = euclidNorm (w - v) := by
              intro v w
              unfold euclidNorm
              rw [WithLp.toLp_sub, WithLp.toLp_sub, norm_sub_rev]
            have hcoe_sum : ∀ (A : Finset (Fin s)) (g : Fin s → ℝ),
                ((∑ i ∈ A, g i : ℝ) : EReal) = ∑ i ∈ A, (g i : EReal) := by
              intro A g
              induction A using Finset.induction_on with
              | empty => simp
              | insert j A hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, EReal.coe_add, ih]
            have hterm_ne_bot : ∀ (c : ℝ) (e : EReal), 0 ≤ c → e ≠ ⊥ → (c : EReal) * e ≠ ⊥ := by
              intro c e hc he
              rcases hc.eq_or_lt with h | h
              · rw [← h]; simp
              · induction e using EReal.rec with
                | bot => exact absurd rfl he
                | coe r => rw [← EReal.coe_mul]; exact EReal.coe_ne_bot _
                | top => rw [EReal.coe_mul_top_of_pos h]; exact top_ne_bot
            have hdist : ∀ (x : Fin n → ℝ) (C : Set (Fin n → ℝ)) (r : ENNReal), x ∈ C →
                euclidDist x C ≤ r := by
              intro x C r h
              unfold euclidDist
              rw [Metric.infEDist_zero_of_mem (Set.mem_image_of_mem _ h)]
              exact bot_le
            have core : ∀ (ε : ℝ) (pseq : ℕ → Fin s → ℝ) (θ : ℕ → ℝ) (y : ℕ → Fin s → ℝ)
                (z : ℕ → (Fin s → ℝ) × (Fin n → ℝ)),
                RateSetting f0 fi p ρ ε pseq θ y z →
                ∀ Y : ℝ, 0 ≤ Y → (∀ ν, euclidNorm (y ν) ≤ Y) →
                ∀ κ : ℝ, 0 ≤ κ →
                (∀ x, euclidNorm x ≤ ρ → ((-κ : ℝ) : EReal) ≤ f0 x) →
                (∀ i x, euclidNorm x ≤ ρ → f0 x < ⊤ → ((-κ : ℝ) : EReal) ≤ fi i x) →
                ∀ α : ℝ, 0 < α → (∀ i, 0 < p i → α ≤ p i) →
                ∀ β σ τ : ℝ, β = Real.sqrt (2 * ρ + 2 * ρ * Y + 4 * κ) →
                σ = max 1 (Y + Real.sqrt s * (max κ (3 * β ^ 2 / (2 * α)) + κ)) → τ = β * σ →
                ∀ ν, 9 * β ^ 2 / α ^ 2 ≤ θ ν → (∀ i, |pseq ν i - p i| ≤ α / 3) →
                  (z ν).2 ∈ epsArgmin (expObjective f0 fi p)
                        (ε + 2 * etaRate σ τ (θ ν) (euclidNorm (pseq ν - p))) := by
              intro ε pseq θ y z hRS Y hY0 hYb κ hκ0 hκ1 hκ2 α hα0 hαp β σ τ hβ hσ hτ ν hθ hq
              set q := pseq ν with hqdef
              set u := (z ν).1 with hudef
              set x := (z ν).2 with hxdef
              set th := θ ν with hthdef
              set d := euclidNorm (q - p) with hddef
              set G := tilt (quadApprox f0 fi q th) (y ν) with hGdef
              set φ := expObjective f0 fi p with hφdef
              have hθ0 : 0 ≤ th := hRS.theta_nonneg ν
              have hu : euclidNorm u ≤ ρ := hRS.iterate_u_le ν
              have hx : euclidNorm x ≤ ρ := hRS.iterate_x_le ν
              have hy : euclidNorm (y ν) ≤ Y := hYb ν
              obtain ⟨hzdom, hzle⟩ := hRS.iterate_mem ν
              change G (z ν) ≠ ⊤ at hzdom
              change G (z ν) ≤ (⨅ w, G w) + (ε : EReal) at hzle
              set w := q + u with hwdef
              have hw : w ∈ stdSimplex ℝ (Fin s) := by
                by_contra h
                apply hzdom
                have h1 : quadApprox f0 fi q th (z ν) = ⊤ := if_neg h
                show quadApprox f0 fi q th (z ν) - ((y ν ⬝ᵥ u : ℝ) : EReal) = ⊤
                rw [h1]
                exact EReal.top_sub_coe _
              have hG : G (z ν) = f0 x + (∑ i, (w i : EReal) * fi i x)
                  + ((1/2*th*euclidNorm u^2 : ℝ) : EReal) - ((y ν ⬝ᵥ u : ℝ) : EReal) := by
                have h1 : quadApprox f0 fi q th (z ν) = expObjective f0 fi w x
                    + ((1/2*th*euclidNorm u^2 : ℝ) : EReal) := if_pos hw
                show quadApprox f0 fi q th (z ν) - _ = _
                rw [h1]
                rfl
              have hS_nb : ∀ (c : Fin s → ℝ) (A : Finset (Fin s)), (∀ i, 0 ≤ c i) →
                  ∑ i ∈ A, (c i : EReal) * fi i x ≠ ⊥ := by
                intro c A hc
                induction A using Finset.induction_on with
                | empty => simp
                | insert j A hj ih =>
                  rw [Finset.sum_insert hj]
                  exact EReal.add_ne_bot_iff.2 ⟨hterm_ne_bot _ _ (hc j) ((hfi j).2 x), ih⟩
              have hw0 : ∀ i, 0 ≤ w i := hw.1
              have hf0top : f0 x ≠ ⊤ := by
                intro h
                apply hzdom
                rw [hG, h, EReal.top_add_of_ne_bot (hS_nb w _ hw0), EReal.top_add_coe, EReal.top_sub_coe]
              set a := (f0 x).toReal with hadef
              have hfa : f0 x = (a : EReal) := (EReal.coe_toReal hf0top (hf0.2 x)).symm
              have ha : -κ ≤ a := by
                have := hκ1 x hx
                rw [hfa] at this
                exact_mod_cast this
              have hfi_lb : ∀ i, ((-κ : ℝ) : EReal) ≤ fi i x :=
                fun i => hκ2 i x hx (lt_top_iff_ne_top.2 hf0top)
              have hfi_top : ∀ i, 0 < w i → fi i x ≠ ⊤ := by
                intro i hi h
                apply hzdom
                rw [hG, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), h, EReal.coe_mul_top_of_pos hi,
                  EReal.top_add_of_ne_bot (hS_nb w _ hw0), EReal.add_top_of_ne_bot (hf0.2 x),
                  EReal.top_add_coe, EReal.top_sub_coe]
              set b : Fin s → ℝ := fun i => (fi i x).toReal with hbdef
              have hterm : ∀ (c : Fin s → ℝ) i, 0 ≤ c i → (0 < c i → fi i x ≠ ⊤) →
                  (c i : EReal) * fi i x = ((c i * b i : ℝ) : EReal) := by
                intro c i hc htop
                rcases hc.eq_or_lt with h | h
                · rw [← h]; simp
                · rw [EReal.coe_mul, hbdef, EReal.coe_toReal (htop h) ((hfi i).2 x)]
              have hb_lb : ∀ i, fi i x ≠ ⊤ → -κ ≤ b i := by
                intro i h
                have := hfi_lb i
                rw [← EReal.coe_toReal h ((hfi i).2 x)] at this
                exact_mod_cast this
              have hwb_lb : ∀ i, -κ * w i ≤ w i * b i := by
                intro i
                rcases (hw0 i).eq_or_lt with h | h
                · rw [← h]; simp
                · have := mul_le_mul_of_nonneg_left (hb_lb i (hfi_top i h)) (hw0 i)
                  linarith
              have hcs : ∀ (g : Fin s → ℝ), ∑ i, ((g i : ℝ) : EReal) = ((∑ i, g i : ℝ) : EReal) :=
                fun g => (hcoe_sum Finset.univ g).symm
              have hGr : G (z ν) = ((a + ∑ i, w i * b i + 1/2*th*euclidNorm u^2 - y ν ⬝ᵥ u : ℝ) : EReal) := by
                rw [hG, hfa, Finset.sum_congr rfl (fun i _ => hterm w i (hw0 i) (hfi_top i)), hcs,
                  EReal.coe_sub, EReal.coe_add, EReal.coe_add]
              have hMup : (⨅ w', G w') ≤ ((ρ - ε : ℝ) : EReal) := hRS.approx_value_upper ν
              have R2 : a + ∑ i, w i * b i + 1/2*th*euclidNorm u^2 - y ν ⬝ᵥ u ≤ ρ := by
                have h1 : G (z ν) ≤ ((ρ - ε : ℝ) : EReal) + (ε : EReal) := hzle.trans (add_le_add hMup le_rfl)
                rw [hGr, ← EReal.coe_add] at h1
                have h2 := EReal.coe_le_coe_iff.1 h1
                linarith
              obtain ⟨xs, ⟨hxsdom, hxsle⟩, hxsρ⟩ := hRS.actual_minimizer
              change φ xs ≠ ⊤ at hxsdom
              have hmlo := hRS.actual_value_lower
              have hmup := hRS.actual_value_upper
              have hmtop : (⨅ x, φ x) ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hmup
              have hmbot : (⨅ x, φ x) ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hmlo
              set mr := (⨅ x, φ x).toReal with hmrdef
              have hm : (⨅ x, φ x) = (mr : EReal) := (EReal.coe_toReal hmtop hmbot).symm
              have hφxs_bot : φ xs ≠ ⊥ := ne_bot_of_le_ne_bot hmbot (iInf_le _ _)
              set c := (φ xs).toReal with hcdef
              have hc : φ xs = (c : EReal) := (EReal.coe_toReal hxsdom hφxs_bot).symm
              have hcm : c ≤ mr := by
                have : φ xs ≤ (⨅ x, φ x) + ((0:ℝ):EReal) := hxsle
                rw [EReal.coe_zero, add_zero, hc, hm] at this
                exact_mod_cast this
              have hGs : G (p - q, xs) = ((c + 1/2*th*d^2 - y ν ⬝ᵥ (p - q) : ℝ) : EReal) := by
                have hpq : q + (p - q, xs).1 = p := by simp
                have h1 : quadApprox f0 fi q th (p - q, xs) = expObjective f0 fi (q + (p - q, xs).1) xs
                    + ((1/2*th*euclidNorm (p - q, xs).1^2 : ℝ) : EReal) := if_pos (by rw [hpq]; exact hp)
                show quadApprox f0 fi q th (p - q, xs) - _ = _
                rw [h1, hpq]
                show φ xs + ((1/2*th*euclidNorm (p - q)^2 : ℝ) : EReal) - _ = _
                rw [hc, F4 p q, ← EReal.coe_add, ← EReal.coe_sub]
              have hMle : (⨅ w', G w') ≤ G (p - q, xs) := iInf_le _ _
              have R1 : a + ∑ i, w i * b i + 1/2*th*euclidNorm u^2 - y ν ⬝ᵥ u
                  ≤ c + 1/2*th*d^2 - y ν ⬝ᵥ (p - q) + ε := by
                have h1 := hzle.trans (add_le_add (hMle.trans hGs.le) le_rfl)
                rw [hGr, ← EReal.coe_add] at h1
                exact_mod_cast h1
              have hβsq : β ^ 2 = 2 * ρ + 2 * ρ * Y + 4 * κ := by
                rw [hβ]; exact Real.sq_sqrt (by positivity)
              have hβ0 : 0 ≤ β := by rw [hβ]; exact Real.sqrt_nonneg _
              have hu0 : 0 ≤ euclidNorm u := F5 u
              have hd0 : 0 ≤ d := F5 _
              have hyu : y ν ⬝ᵥ u ≤ Y * euclidNorm u :=
                (F3 _ _).trans (mul_le_mul_of_nonneg_right hy hu0)
              have hypq : -(y ν ⬝ᵥ (p - q)) ≤ Y * d := by
                have : y ν ⬝ᵥ (p - q) = -(y ν ⬝ᵥ (q - p)) := by rw [← dotProduct_neg, neg_sub]
                rw [this, neg_neg]
                exact (F3 _ _).trans (mul_le_mul_of_nonneg_right hy hd0)
              have hSw : ∑ i, w i = 1 := hw.2
              have hSwb : -κ ≤ ∑ i, w i * b i := by
                have h1 : ∑ i, -κ * w i ≤ ∑ i, w i * b i := Finset.sum_le_sum (fun i _ => hwb_lb i)
                rw [← Finset.mul_sum, hSw] at h1
                linarith
              have hYu : Y * euclidNorm u ≤ Y * ρ := mul_le_mul_of_nonneg_left hu hY0
              have hthu : th * euclidNorm u ^ 2 ≤ β ^ 2 := by linarith
              have h9 : 9 * β ^ 2 ≤ th * α ^ 2 := (div_le_iff₀ (by positivity)).1 hθ
              have hth0 : th = 0 → euclidNorm u = 0 := by
                intro h
                rw [h] at h9
                have hρY : 0 ≤ ρ * Y := mul_nonneg hρ hY0
                have hρ0 : ρ = 0 := by linarith
                rw [hρ0] at hu
                linarith
              have hu_small : euclidNorm u ≤ α / 3 := by
                rcases hθ0.eq_or_lt with h | h
                · rw [hth0 h.symm]; positivity
                · have h2 : euclidNorm u ^ 2 ≤ (α / 3) ^ 2 := by
                    have h3 : th * euclidNorm u ^ 2 ≤ th * (α / 3) ^ 2 := by linarith
                    exact le_of_mul_le_mul_left h3 h
                  exact (pow_le_pow_iff_left₀ hu0 (by positivity) (by norm_num)).1 h2
              have hσ1 : 1 ≤ σ := by rw [hσ]; exact le_max_left _ _
              have hσu : σ * euclidNorm u ≤ τ / √th := by
                rcases hθ0.eq_or_lt with h | h
                · rw [hth0 h.symm, ← h]; simp
                · have hs : 0 < √th := Real.sqrt_pos.2 h
                  have h2 : euclidNorm u * √th ≤ β := by
                    have h3 : (euclidNorm u * √th) ^ 2 ≤ β ^ 2 := by
                      rw [mul_pow, Real.sq_sqrt hθ0]; linarith
                    exact (pow_le_pow_iff_left₀ (by positivity) hβ0 (by norm_num)).1 h3
                  rw [hτ, le_div_iff₀ hs]
                  have := mul_le_mul_of_nonneg_left h2 (by linarith : (0:ℝ) ≤ σ)
                  linarith
              have hw_lb : ∀ i, 0 < p i → α / 3 ≤ w i := by
                intro i hi
                have h1 := abs_le.1 (hq i)
                have h2 := abs_le.1 ((F2 u i).trans hu_small)
                have h3 := hαp i hi
                show α / 3 ≤ q i + u i
                linarith [h1.1, h2.1]
              have hpos_top : ∀ i, 0 < p i → fi i x ≠ ⊤ :=
                fun i hi => hfi_top i (by linarith [hw_lb i hi])
              have hb_ub : ∀ i, 0 < p i → b i ≤ 3 * β ^ 2 / (2 * α) := by
                intro i hi
                have hsingle : w i * (b i + κ) ≤ ∑ j, w j * (b j + κ) :=
                  Finset.single_le_sum (f := fun j => w j * (b j + κ))
                    (fun j _ => by have := hwb_lb j; have := hw0 j; show 0 ≤ w j * (b j + κ); linarith) (Finset.mem_univ i)
                have hsum : ∑ j, w j * (b j + κ) = ∑ j, w j * b j + κ := by
                  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hSw, one_mul]
                have hthu0 : 0 ≤ th * euclidNorm u ^ 2 := by positivity
                have hwi := hw_lb i hi
                have hwk : 0 ≤ κ * w i := mul_nonneg hκ0 (hw0 i)
                have h1 : w i * b i ≤ β ^ 2 / 2 := by linarith
                rw [le_div_iff₀ (by positivity)]
                rcases le_or_gt (b i) 0 with hb | hb
                · have := mul_nonpos_of_nonpos_of_nonneg hb (by linarith : (0:ℝ) ≤ 2 * α)
                  have := sq_nonneg β
                  linarith
                · have := mul_le_mul_of_nonneg_left hwi hb.le
                  linarith
              set K := max κ (3 * β ^ 2 / (2 * α)) with hKdef
              have hterm_bd : ∀ i, (p i - w i) * b i ≤ K * |p i - w i| := by
                intro i
                rcases (hp.1 i).eq_or_lt with h | h
                · rw [← h]
                  have : |0 - w i| = w i := by rw [zero_sub, abs_neg, abs_of_nonneg (hw0 i)]
                  rw [this]
                  have := mul_le_mul_of_nonneg_right (le_max_left κ (3 * β ^ 2 / (2 * α))) (hw0 i)
                  have := hwb_lb i
                  linarith
                · have hk1 := le_max_left κ (3 * β ^ 2 / (2 * α))
                  have hk2 := le_max_right κ (3 * β ^ 2 / (2 * α))
                  have hb1 := hb_lb i (hpos_top i h)
                  have hb2 := hb_ub i h
                  have hbK : |b i| ≤ K := abs_le.2 ⟨by linarith, by linarith⟩
                  calc (p i - w i) * b i ≤ |(p i - w i) * b i| := le_abs_self _
                    _ = |p i - w i| * |b i| := abs_mul _ _
                    _ ≤ |p i - w i| * K := mul_le_mul_of_nonneg_left hbK (abs_nonneg _)
                    _ = K * |p i - w i| := mul_comm _ _
              have hsum_abs : ∑ i, |p i - w i| ≤ √(s : ℝ) * d + √(s : ℝ) * euclidNorm u := by
                have h1 : ∀ i, |p i - w i| ≤ |(q - p) i| + |u i| := by
                  intro i
                  have : p i - w i = -((q - p) i + u i) := by
                    simp only [hwdef, Pi.add_apply, Pi.sub_apply]; ring
                  rw [this, abs_neg]
                  exact abs_add_le _ _
                calc ∑ i, |p i - w i| ≤ ∑ i, (|(q - p) i| + |u i|) := Finset.sum_le_sum (fun i _ => h1 i)
                  _ = ∑ i, |(q - p) i| + ∑ i, |u i| := Finset.sum_add_distrib
                  _ ≤ √(s : ℝ) * d + √(s : ℝ) * euclidNorm u := add_le_add (F1 _) (F1 _)
              have hpb : ∑ i, p i * b i = ∑ i, w i * b i + ∑ i, (p i - w i) * b i := by
                rw [← Finset.sum_add_distrib]; congr 1; ext i; ring
              have hpwb : ∑ i, (p i - w i) * b i ≤ K * (√(s : ℝ) * d + √(s : ℝ) * euclidNorm u) := by
                calc ∑ i, (p i - w i) * b i ≤ ∑ i, K * |p i - w i| := Finset.sum_le_sum (fun i _ => hterm_bd i)
                  _ = K * ∑ i, |p i - w i| := (Finset.mul_sum _ _ _).symm
                  _ ≤ _ := mul_le_mul_of_nonneg_left hsum_abs (le_trans hκ0 (le_max_left _ _))
              have hφx : φ x = ((a + ∑ i, p i * b i : ℝ) : EReal) := by
                show f0 x + ∑ i, (p i : EReal) * fi i x = _
                rw [hfa, Finset.sum_congr rfl (fun i _ => hterm p i (hp.1 i) (hpos_top i)), hcs,
                  EReal.coe_add]
              have hσY : Y + √(s : ℝ) * K ≤ σ := by
                rw [hσ]
                refine le_trans ?_ (le_max_right _ _)
                have : 0 ≤ √(s : ℝ) * κ := mul_nonneg (Real.sqrt_nonneg _) hκ0
                linarith
              have hA : (Y + √(s : ℝ) * K) * d ≤ σ * d := mul_le_mul_of_nonneg_right hσY hd0
              have hB : (Y + √(s : ℝ) * K) * euclidNorm u ≤ σ * euclidNorm u :=
                mul_le_mul_of_nonneg_right hσY hu0
              have hσd : 0 ≤ σ * d := by positivity
              have hmx1 := le_max_left (1 / 2 * th * d ^ 2) (τ / √th)
              have hmx2 := le_max_right (1 / 2 * th * d ^ 2) (τ / √th)
              have hthu0 : 0 ≤ th * euclidNorm u ^ 2 := by positivity
              have hfinal : a + ∑ i, p i * b i ≤ mr + (ε + 2 * etaRate σ τ th d) := by
                unfold etaRate
                linarith
              refine ⟨?_, ?_⟩
              · show φ x ≠ ⊤
                rw [hφx]; exact EReal.coe_ne_top _
              · show φ x ≤ (⨅ x, φ x) + ((ε + 2 * etaRate σ τ th d : ℝ) : EReal)
                rw [hφx, hm, ← EReal.coe_add]
                exact_mod_cast hfinal
            have hκex : ∃ κ : ℝ, 1 ≤ κ ∧ (∀ x, euclidNorm x ≤ ρ → ((-κ:ℝ):EReal) ≤ f0 x) ∧
                (∀ i x, euclidNorm x ≤ ρ → ((-κ:ℝ):EReal) ≤ fi i x) := by
              have hlb : ∀ g : (Fin n → ℝ) → EReal, LowerSemicontinuous g → (∀ x, g x ≠ ⊥) →
                  ∃ c : ℝ, ∀ x, euclidNorm x ≤ ρ → (c : EReal) ≤ g x := by
                intro g hg hgb
                obtain ⟨x0, -, hx0⟩ :=
                  (hg.lowerSemicontinuousOn (Metric.closedBall (0 : Fin n → ℝ) ρ)).exists_isMinOn
                    ⟨0, Metric.mem_closedBall_self hρ⟩ (isCompact_closedBall _ _)
                refine ⟨(g x0).toReal, fun x hx => (EReal.coe_toReal_le (hgb x0)).trans
                  (isMinOn_iff.1 hx0 x ?_)⟩
                rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hρ]
                intro i
                rw [Real.norm_eq_abs]
                exact (F2 x i).trans hx
              obtain ⟨c0, hc0⟩ := hlb f0 hf0lsc hf0.2
              choose c hc using fun i => hlb (fi i) (hfilsc i) (hfi i).2
              have hcs0 : 0 ≤ ∑ i, |c i| := Finset.sum_nonneg (fun i _ => abs_nonneg (c i))
              refine ⟨1 + |c0| + ∑ i, |c i|, by linarith [abs_nonneg c0], ?_, ?_⟩
              · intro x hx
                refine le_trans ?_ (hc0 x hx)
                have : -(1 + |c0| + ∑ i, |c i|) ≤ c0 := by linarith [neg_abs_le c0]
                exact_mod_cast this
              · intro i x hx
                refine le_trans ?_ (hc i x hx)
                have h1 : |c i| ≤ ∑ j, |c j| :=
                  Finset.single_le_sum (f := fun j => |c j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
                have : -(1 + |c0| + ∑ i, |c i|) ≤ c i := by linarith [neg_abs_le (c i), abs_nonneg c0]
                exact_mod_cast this
            have hαex : ∃ α : ℝ, 0 < α ∧ ∀ i, 0 < p i → α ≤ p i := by
              have hT : (Finset.univ.filter (fun i => 0 < p i)).Nonempty := by
                by_contra h
                rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
                have : ∑ i, p i ≤ 0 := Finset.sum_nonpos (fun i _ => not_lt.1 (h (Finset.mem_univ i)))
                linarith [hp.2]
              obtain ⟨i0, hi0, hmin⟩ := Finset.exists_min_image _ p hT
              exact ⟨p i0, (Finset.mem_filter.1 hi0).2,
                fun i hi => hmin i (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩)⟩
            refine ⟨?_, ?_⟩
            · intro Y
              obtain ⟨κ, hκ1, hκf0, hκfi⟩ := hκex
              obtain ⟨α, hα0, hαp⟩ := hαex
              set Y' := max Y 0 with hY'
              set β := Real.sqrt (2 * ρ + 2 * ρ * Y' + 4 * κ) with hβ
              set σ := max 1 (Y' + Real.sqrt s * (max κ (3 * β ^ 2 / (2 * α)) + κ)) with hσ
              have hβpos : 0 < β := Real.sqrt_pos.2 (by
                have := mul_nonneg hρ (le_max_right Y 0); linarith)
              have hσpos : 0 < σ := lt_of_lt_of_le one_pos (le_max_left _ _)
              refine ⟨σ, β * σ, 9 * β ^ 2 / α ^ 2, α / 3, hσpos, mul_pos hβpos hσpos, by positivity,
                by positivity, ?_⟩
              intro ε pseq θ y z hRS hyY ν hθ hd
              apply hdist
              exact core ε pseq θ y z hRS Y' (le_max_right _ _) (fun ν => (hyY ν).trans (le_max_left _ _))
                κ (by linarith) hκf0 (fun i x hx _ => hκfi i x hx) α hα0 hαp β σ (β * σ) rfl rfl rfl ν hθ
                (fun i => (F2 (pseq ν - p) i).trans hd)
            · intro ε pseq θ y z hRS hbdd κ hκ0 hκf0 hκfi α hα Y β σ τ ν hθ hq
              have hY0 : 0 ≤ Y := (F5 (y 0)).trans (le_ciSup hbdd 0)
              have hYb : ∀ ν, euclidNorm (y ν) ≤ Y := fun ν => le_ciSup hbdd ν
              obtain ⟨⟨i0, hi0, hi0α⟩, hαlow⟩ := hα
              apply hdist
              exact core ε pseq θ y z hRS Y hY0 hYb κ hκ0 hκf0 hκfi α (hi0α ▸ hi0)
                (fun i hi => hαlow ⟨i, hi, rfl⟩) β σ τ rfl rfl rfl ν hθ hq
