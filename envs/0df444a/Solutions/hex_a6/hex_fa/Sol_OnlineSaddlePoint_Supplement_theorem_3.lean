-- Prove2me | solution 1 for OnlineSaddlePoint.Supplement.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:03:24.894067+00:00
-- url     : https://prove2.me/submissions/200f2643-fb2f-4ab8-8080-654d1a88d76c

import Mathlib
import Definitions.hex_38.hex_4f.Def_OnlineSaddlePoint_spRegret
import Definitions.hex_9b.hex_61.Def_OnlineSaddlePoint_IsLipschitzPayoff
import Definitions.hex_f4.hex_34.Def_OnlineSaddlePoint_IsSPFTLRun
import Definitions.hex_ac.hex_f1.Def_OnlineSaddlePoint_Supplement_regularizedPayoff
import Definitions.hex_1d.hex_c2.Def_OnlineSaddlePoint_Supplement_restrictedSimplex
import Definitions.hex_8c.hex_04.Def_OnlineSaddlePoint_Supplement_entropicRegularizer
import Definitions.hex_4e.hex_7d.Def_OnlineSaddlePoint_Supplement_bilinearPayoff

open OnlineSaddlePoint
open OnlineSaddlePoint.Supplement

open OnlineSaddlePoint

/-- **Theorem 3 (OMG-RFTL has `O(ln(T)√T + √T max{ln d₁, ln d₂})` SP-Regret).** Rivera Cardoso, Wang,
Xu, arXiv:1806.08301v3, Theorem 3, pp.16–17: "Let `{A_t}_{t=1}^T` be an arbitrary sequence of matrices
in `[−1, 1]^{d₁×d₂}`. Let `G_𝓛̄` be the Lipschitz constant (with respect to `‖·‖₁`) of `𝓛̄_t ≜ xᵀA_t y`
for `t = 1, ..., T`. Let `{(x_t, y_t)}_{t=1}^T` be the iterates of OMG-RFTL and choose
`θ = e^{−ηG_𝓛̄} ≤ min{1/d₁, 1/d₂}` such that `|ln(θ)|/η = G_𝓛̄`. By setting `η = √T/G_𝓛̄` in
Algorithm 3, it holds that `|∑_{t=1}^T x_tᵀA_t y_t − min_{x∈Δ_X} max_{y∈Δ_Y} ∑_{t=1}^T xᵀA_t y|
≤ 32 G_𝓛̄ √T (1 + ln(T)) + 2√T max{ln d₁, ln d₂} + 2 max{d₁, d₂} G_𝓛̄ T e^{−√T}`."

OMG-RFTL (Algorithm 3, p.16) is SP-FTL run on `Δ_{X,θ} × Δ_{Y,θ}` on the regularized payoffs
`xᵀA_t y + (1/η)R_X(x) − (1/η)R_Y(y)` with the entropic regularizers `R_X`, `R_Y`.

**Formalization Note.** Strategies are in `PiLp 1 (fun _ : Fin d => ℝ)` (`ℓ₁` norm);
`Δ_X = restrictedSimplex d₁ 0`, `Δ_{X,θ} = restrictedSimplex d₁ θ`. `G_𝓛̄` is any common `ℓ₁`
Lipschitz constant of the `𝓛̄_t` on `Δ_X × Δ_Y` (`IsLipschitzPayoff`, the `ℓ₁` norm of the stacked
vector) with `0 < G_𝓛̄ ≤ 1`: the least such constant is at most `1` because the entries lie in
`[−1, 1]` (the proof, pp.18–19), and it must be positive for `η = √T/G_𝓛̄` to be defined. `T ≥ 1`
because Algorithm 3 needs `η > 0`. The final `= O(·) + o(1)·max{d₁, d₂}` line of the theorem is the
asymptotic reading of the explicit bound and is not restated. `ln` is `Real.log`. -/
theorem solution {d₁ d₂ : ℕ} (A : ℕ → Matrix (Fin d₁) (Fin d₂) ℝ) (Gbar η θ : ℝ) (T : ℕ)
    (x : ℕ → PiLp 1 (fun _ : Fin d₁ => ℝ)) (y : ℕ → PiLp 1 (fun _ : Fin d₂ => ℝ))
    (hT : 1 ≤ T)
    (hA : ∀ t ∈ Finset.Icc 1 T, ∀ i j, |A t i j| ≤ 1)
    (hGpos : 0 < Gbar) (hGle : Gbar ≤ 1)
    (hlip : ∀ t ∈ Finset.Icc 1 T,
      IsLipschitzPayoff (restrictedSimplex d₁ 0) (restrictedSimplex d₂ 0) Gbar (bilinearPayoff A t))
    (hη : η = Real.sqrt T / Gbar) (hθ : θ = Real.exp (-(η * Gbar)))
    (hθd : θ ≤ min (1 / (d₁ : ℝ)) (1 / (d₂ : ℝ)))
    (hrun : IsSPFTLRun
      (regularizedPayoff (bilinearPayoff A) (entropicRegularizer d₁) (entropicRegularizer d₂) η)
      (restrictedSimplex d₁ θ) (restrictedSimplex d₂ θ) T x y) :
    spRegret (bilinearPayoff A) (restrictedSimplex d₁ 0) (restrictedSimplex d₂ 0) T x y ≤
      32 * Gbar * Real.sqrt T * (1 + Real.log T) +
        2 * Real.sqrt T * max (Real.log d₁) (Real.log d₂) +
        2 * max (d₁ : ℝ) (d₂ : ℝ) * Gbar * T * Real.exp (-Real.sqrt T) := by
          have E1 : ∀ p q : ℝ, 0 < p → 0 < q →
              (p - q) ^ 2 / (4 * (p + q)) ≤ p * Real.log p + q * Real.log q - 2 * ((p + q) / 2 * Real.log ((p + q) / 2)) := by
            intro p q hp hq
            set m := (p + q) / 2 with hm
            have hm0 : 0 < m := by rw [hm]; exact half_pos (add_pos hp hq)
            set α := Real.sqrt p
            set β := Real.sqrt q
            set μ := Real.sqrt m
            have hα : 0 < α := Real.sqrt_pos.2 hp
            have hβ : 0 < β := Real.sqrt_pos.2 hq
            have hμ : 0 < μ := Real.sqrt_pos.2 hm0
            have hα2 : α ^ 2 = p := Real.sq_sqrt hp.le
            have hβ2 : β ^ 2 = q := Real.sq_sqrt hq.le
            have hμ2 : μ ^ 2 = m := Real.sq_sqrt hm0.le
            have key : ∀ (a : ℝ), 0 < a → 2 * (a ^ 2 - a * μ) ≤ a ^ 2 * Real.log (a ^ 2) - a ^ 2 * Real.log (μ ^ 2) := by
              intro a ha
              have h1 := Real.log_le_sub_one_of_pos (div_pos hμ ha)
              rw [Real.log_div hμ.ne' ha.ne'] at h1
              rw [Real.log_pow, Real.log_pow, Nat.cast_ofNat]
              have h2 : a ^ 2 * (Real.log μ - Real.log a) ≤ a ^ 2 * (μ / a - 1) := mul_le_mul_of_nonneg_left h1 (sq_nonneg a)
              have h3 : a * (μ / a) = μ := mul_div_cancel₀ μ ha.ne'
              linear_combination 2 * h2 + 2 * a * h3
            have k1 := key α hα
            have k2 := key β hβ
            rw [hα2, hμ2] at k1
            rw [hβ2, hμ2] at k2
            have hmm : 2 * μ ^ 2 = α ^ 2 + β ^ 2 := by rw [hμ2, hα2, hβ2, hm]; ring
            have hlow : 4 * μ ^ 2 - 2 * μ * (α + β) ≤ p * Real.log p + q * Real.log q - 2 * (m * Real.log m) := by
              have e : 2 * (m * Real.log m) = p * Real.log m + q * Real.log m := by rw [hm]; ring
              rw [e]; linarith
            have hsq' : (α + β) ^ 2 ≤ (2 * μ) ^ 2 := by linear_combination sq_nonneg (α - β) - 2 * hmm
            have hs0 : 0 ≤ α + β := (add_pos hα hβ).le
            have hs : α + β ≤ 2 * μ := (pow_le_pow_iff_left₀ hs0 (by positivity) two_ne_zero).1 hsq'
            have hD : (2 * μ - (α + β)) * (2 * μ + (α + β)) = (α - β) ^ 2 := by linear_combination 2 * hmm
            have hpq : p + q = 2 * μ ^ 2 := by rw [← hα2, ← hβ2, hmm]
            have hpq' : (p - q) ^ 2 = (α - β) ^ 2 * (α + β) ^ 2 := by rw [← hα2, ← hβ2]; ring
            rw [div_le_iff₀ (by rw [hpq]; positivity), hpq', hpq]
            have hD0 : 0 ≤ 2 * μ - (α + β) := sub_nonneg.2 hs
            have hc : (2 * μ + (α + β)) * (α + β) ^ 2 ≤ 16 * μ ^ 3 := by
              calc (2 * μ + (α + β)) * (α + β) ^ 2 ≤ (4 * μ) * (2 * μ) ^ 2 :=
                    mul_le_mul (by linarith) hsq' (sq_nonneg _) (by linarith)
                _ = 16 * μ ^ 3 := by ring
            have h5 : (α - β) ^ 2 * (α + β) ^ 2 = (2 * μ - (α + β)) * ((2 * μ + (α + β)) * (α + β) ^ 2) := by
              rw [← hD]; ring
            rw [h5]
            have h4 : (4 * μ ^ 2 - 2 * μ * (α + β)) * (4 * (2 * μ ^ 2)) = (2 * μ - (α + β)) * (16 * μ ^ 3) := by ring
            calc (2 * μ - (α + β)) * ((2 * μ + (α + β)) * (α + β) ^ 2) ≤ (2 * μ - (α + β)) * (16 * μ ^ 3) :=
                  mul_le_mul_of_nonneg_left hc hD0
              _ = (4 * μ ^ 2 - 2 * μ * (α + β)) * (4 * (2 * μ ^ 2)) := h4.symm
              _ ≤ _ := mul_le_mul_of_nonneg_right hlow (by positivity)
          have E2 : ∀ p q c : ℝ, 0 < p → 0 < q → -c ≤ Real.log p → Real.log p ≤ 0 → -c ≤ Real.log q → Real.log q ≤ 0 →
              |p * Real.log p - q * Real.log q - (1 - c / 2) * (p - q)| ≤ c / 2 * |p - q| := by
            intro p q c hp hq h1 h2 h3 h4
            have br : ∀ a b : ℝ, 0 < a → 0 < b → 0 ≤ a * Real.log a - b * Real.log b - (1 + Real.log b) * (a - b) := by
              intro a b ha hb
              have h := Real.log_le_sub_one_of_pos (div_pos hb ha)
              rw [Real.log_div hb.ne' ha.ne'] at h
              have h5 : a * (Real.log b - Real.log a) ≤ a * (b / a - 1) := mul_le_mul_of_nonneg_left h ha.le
              have h3 : a * (b / a) = b := mul_div_cancel₀ b ha.ne'
              linear_combination h5 + h3
            have b1 := br p q hp hq
            have b2 := br q p hq hp
            have hu : |(Real.log q + c / 2) * (p - q)| ≤ c / 2 * |p - q| := by
              rw [abs_mul]; exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _)
            have hw : |(Real.log p + c / 2) * (p - q)| ≤ c / 2 * |p - q| := by
              rw [abs_mul]; exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _)
            rw [abs_le]
            constructor
            · linear_combination b1 + (neg_abs_le ((Real.log q + c / 2) * (p - q))) + hu
            · linear_combination b2 + (le_abs_self ((Real.log p + c / 2) * (p - q))) + hw
          have memΔ : ∀ (d : ℕ) (t : ℝ), 0 ≤ t → ∀ z : PiLp 1 (fun _ : Fin d => ℝ),
              z ∈ restrictedSimplex d t ↔ (∑ i, z i = 1 ∧ ∀ i, t ≤ z i) := by
            intro d t ht z
            unfold restrictedSimplex
            simp only [Set.mem_ofPred_eq, PiLp.norm_eq_of_L1, Real.norm_eq_abs]
            constructor
            · rintro ⟨h1, h2⟩
              refine ⟨?_, h2⟩
              rw [← h1]; exact Finset.sum_congr rfl (fun i _ => (abs_of_nonneg (ht.trans (h2 i))).symm)
            · rintro ⟨h1, h2⟩
              refine ⟨?_, h2⟩
              rw [← h1]; exact Finset.sum_congr rfl (fun i _ => (abs_of_nonneg (ht.trans (h2 i))))
          have Gibbs : ∀ (d : ℕ) (t : ℝ), 0 < t → ∀ z : PiLp 1 (fun _ : Fin d => ℝ),
              z ∈ restrictedSimplex d t → -Real.log d ≤ ∑ i, z i * Real.log (z i) ∧ ∑ i, z i * Real.log (z i) ≤ 0 := by
            intro d t ht z hz
            obtain ⟨h1, h2⟩ := (memΔ d t ht.le z).1 hz
            have hpos : ∀ i, 0 < z i := fun i => ht.trans_le (h2 i)
            have hle1 : ∀ i, z i ≤ 1 := by
              intro i; rw [← h1]
              exact Finset.single_le_sum (f := fun j => z j) (fun j _ => (hpos j).le) (Finset.mem_univ i)
            have hd : (0 : ℝ) < d := by
              rcases Nat.eq_zero_or_pos d with h | h
              · subst h; simp at h1
              · exact_mod_cast h
            constructor
            · have : ∀ i, z i * (-Real.log d - Real.log (z i)) ≤ 1 / d - z i := by
                intro i
                have h := Real.log_le_sub_one_of_pos (show 0 < 1 / (d * z i) by have := hpos i; positivity)
                rw [one_div, Real.log_inv, Real.log_mul hd.ne' (hpos i).ne'] at h
                have := mul_le_mul_of_nonneg_left h (hpos i).le
                have h3 : z i * ((d * z i)⁻¹ - 1) = 1 / d - z i := by
                  rw [mul_sub, mul_one]; congr 1; have := (hpos i).ne'; field_simp
                linarith
              have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => this i)
              rw [Finset.sum_sub_distrib, h1] at hs
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
              have : (d : ℝ) * (1 / d) = 1 := by field_simp
              have e : ∑ i, z i * (-Real.log d - Real.log (z i)) = -Real.log d * ∑ i, z i - ∑ i, z i * Real.log (z i) := by
                rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl (fun i _ => by ring)
              rw [e, h1] at hs
              linarith
            · apply Finset.sum_nonpos
              intro i _
              exact mul_nonpos_of_nonneg_of_nonpos (hpos i).le (Real.log_nonpos (hpos i).le (hle1 i))
          have hTpos : (0:ℝ) < T := by exact_mod_cast (show 0 < T by omega)
          have hsq : 0 < Real.sqrt T := Real.sqrt_pos.2 hTpos
          have hsq2 : Real.sqrt T * Real.sqrt T = T := Real.mul_self_sqrt hTpos.le
          have hηpos : 0 < η := by rw [hη]; positivity
          have hηG : η * Gbar = Real.sqrt T := by rw [hη]; field_simp
          have hθpos : 0 < θ := by rw [hθ]; exact Real.exp_pos _
          have hlogθ : Real.log θ = -Real.sqrt T := by rw [hθ, Real.log_exp, hηG]
          have hinvη : 1 / η = Gbar / Real.sqrt T := by rw [hη]; field_simp
          have hTη : (T:ℝ) * (1 / η) = Gbar * Real.sqrt T := by
            rw [hinvη, mul_div_assoc', div_eq_iff hsq.ne', mul_assoc, hsq2]; ring
          have coordle1 : ∀ (d : ℕ) (z : PiLp 1 (fun _ : Fin d => ℝ)), z ∈ restrictedSimplex d θ → ∀ i, 0 < z i ∧ z i ≤ 1 := by
            intro d z hz i
            obtain ⟨h1, h2⟩ := (memΔ d θ hθpos.le z).1 hz
            have hpos : ∀ i, 0 < z i := fun i => hθpos.trans_le (h2 i)
            refine ⟨hpos i, ?_⟩
            rw [← h1]
            exact Finset.single_le_sum (f := fun j => z j) (fun j _ => (hpos j).le) (Finset.mem_univ i)
          have ENTmid : ∀ (d : ℕ) (z w : PiLp 1 (fun _ : Fin d => ℝ)), z ∈ restrictedSimplex d θ →
              w ∈ restrictedSimplex d θ →
              ‖z - w‖ ^ 2 / 8 ≤ negEntropy z + negEntropy w - 2 * negEntropy ((1/2:ℝ) • (z + w)) := by
            intro d z w hz hw
            obtain ⟨hz1, hz2⟩ := (memΔ d θ hθpos.le z).1 hz
            obtain ⟨hw1, hw2⟩ := (memΔ d θ hθpos.le w).1 hw
            have hzp : ∀ i, 0 < z i := fun i => (coordle1 d z hz i).1
            have hwp : ∀ i, 0 < w i := fun i => (coordle1 d w hw i).1
            have hCS := Finset.sq_sum_div_le_sum_sq_div Finset.univ (fun i => |z i - w i|)
              (g := fun i => z i + w i) (fun i _ => add_pos (hzp i) (hwp i))
            rw [Finset.sum_add_distrib, hz1, hw1] at hCS
            have hE : ∀ i, |z i - w i| ^ 2 / (z i + w i) / 4 ≤ z i * Real.log (z i) + w i * Real.log (w i)
                - 2 * (1/2 * (z i + w i) * Real.log (1/2 * (z i + w i))) := by
              intro i
              have := E1 (z i) (w i) (hzp i) (hwp i)
              rw [sq_abs]
              have e1 : (z i - w i) ^ 2 / (z i + w i) / 4 = (z i - w i) ^ 2 / (4 * (z i + w i)) := by
                rw [div_div, mul_comm]
              have e2 : 1/2 * (z i + w i) = (z i + w i) / 2 := by ring
              rw [e1, e2]; exact this
            have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hE i)
            rw [← Finset.sum_div] at hsum
            have hR : negEntropy z + negEntropy w - 2 * negEntropy ((1/2:ℝ) • (z + w)) =
                ∑ i, (z i * Real.log (z i) + w i * Real.log (w i)
                - 2 * (1/2 * (z i + w i) * Real.log (1/2 * (z i + w i)))) := by
              unfold negEntropy
              simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
              rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
            rw [hR, PiLp.norm_eq_of_L1]
            simp only [PiLp.sub_apply, Real.norm_eq_abs]
            refine le_trans ?_ hsum
            have : (1:ℝ) + 1 = 2 := by norm_num
            rw [this] at hCS
            linarith
          have ENTlip : ∀ (d : ℕ) (z w : PiLp 1 (fun _ : Fin d => ℝ)), z ∈ restrictedSimplex d θ →
              w ∈ restrictedSimplex d θ → |negEntropy z - negEntropy w| ≤ Real.sqrt T / 2 * ‖z - w‖ := by
            intro d z w hz hw
            obtain ⟨hz1, hz2⟩ := (memΔ d θ hθpos.le z).1 hz
            obtain ⟨hw1, hw2⟩ := (memΔ d θ hθpos.le w).1 hw
            have key : negEntropy z - negEntropy w = ∑ i, (z i * Real.log (z i) - w i * Real.log (w i)
                - (1 - Real.sqrt T / 2) * (z i - w i)) := by
              unfold negEntropy
              rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hz1, hw1]
              ring
            rw [key, PiLp.norm_eq_of_L1, Finset.mul_sum]
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
            simp only [PiLp.sub_apply, Real.norm_eq_abs]
            have lb : ∀ (u : PiLp 1 (fun _ : Fin d => ℝ)), u ∈ restrictedSimplex d θ → -Real.sqrt T ≤ Real.log (u i) := by
              intro u hu
              rw [← hlogθ]
              exact Real.log_le_log hθpos (((memΔ d θ hθpos.le u).1 hu).2 i)
            exact E2 _ _ _ (coordle1 d z hz i).1 (coordle1 d w hw i).1 (lb z hz)
              (Real.log_nonpos (coordle1 d z hz i).1.le (coordle1 d z hz i).2) (lb w hw)
              (Real.log_nonpos (coordle1 d w hw i).1.le (coordle1 d w hw i).2)
          have hf : ∀ t x y, cumPayoff (regularizedPayoff (bilinearPayoff A) (entropicRegularizer d₁)
              (entropicRegularizer d₂) η) t x y
              = cumPayoff (bilinearPayoff A) t x y + (t:ℝ) * (1/η) * (entropicRegularizer d₁ x - entropicRegularizer d₂ y) := by
            intro t x y
            unfold cumPayoff regularizedPayoff
            rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
            simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
            ring
          have linx : ∀ t (a b : ℝ) x x' y, cumPayoff (bilinearPayoff A) t (a • x + b • x') y =
              a * cumPayoff (bilinearPayoff A) t x y + b * cumPayoff (bilinearPayoff A) t x' y := by
            intro t a b x x' y
            unfold cumPayoff bilinearPayoff
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
            ring
          have liny : ∀ t (a b : ℝ) x y y', cumPayoff (bilinearPayoff A) t x (a • y + b • y') =
              a * cumPayoff (bilinearPayoff A) t x y + b * cumPayoff (bilinearPayoff A) t x y' := by
            intro t a b x y y'
            unfold cumPayoff bilinearPayoff
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
            ring
          have sub0 : ∀ (d : ℕ) (z : PiLp 1 (fun _ : Fin d => ℝ)), z ∈ restrictedSimplex d θ → z ∈ restrictedSimplex d 0 := by
            intro d z hz
            obtain ⟨h1, h2⟩ := (memΔ d θ hθpos.le z).1 hz
            exact (memΔ d 0 le_rfl z).2 ⟨h1, fun i => hθpos.le.trans (h2 i)⟩
          have lipS : ∀ x ∈ restrictedSimplex d₁ 0, ∀ x' ∈ restrictedSimplex d₁ 0, ∀ y ∈ restrictedSimplex d₂ 0,
              ∀ y' ∈ restrictedSimplex d₂ 0, |cumPayoff (bilinearPayoff A) T x y - cumPayoff (bilinearPayoff A) T x' y'|
                ≤ T * Gbar * (‖x - x'‖ + ‖y - y'‖) := by
            intro x hx x' hx' y hy y' hy'
            unfold cumPayoff
            rw [← Finset.sum_sub_distrib]
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            calc _ ≤ ∑ t ∈ Finset.Icc 1 T, Gbar * (‖x - x'‖ + ‖y - y'‖) :=
                  Finset.sum_le_sum (fun t ht => (hlip t ht).2 x hx x' hx' y hy y' hy')
              _ = _ := by rw [Finset.sum_const, Nat.card_Icc]; simp; ring
          set Lr := regularizedPayoff (bilinearPayoff A) (entropicRegularizer d₁) (entropicRegularizer d₂) η with hLr
          have contx : ∀ t (y0 : PiLp 1 (fun _ : Fin d₂ => ℝ)), Continuous (fun x => cumPayoff Lr t x y0) := by
            intro t y0
            simp only [hf]
            unfold cumPayoff bilinearPayoff entropicRegularizer negEntropy
            have hc1 : ∀ i, Continuous (fun x : PiLp 1 (fun _ : Fin d₁ => ℝ) => x i * Real.log (x i)) :=
              fun i => Real.continuous_mul_log.comp (PiLp.continuous_apply 1 _ i)
            fun_prop
          have conty : ∀ t (x0 : PiLp 1 (fun _ : Fin d₁ => ℝ)), Continuous (fun y => cumPayoff Lr t x0 y) := by
            intro t x0
            simp only [hf]
            unfold cumPayoff bilinearPayoff entropicRegularizer negEntropy
            have hc1 : ∀ i, Continuous (fun x : PiLp 1 (fun _ : Fin d₂ => ℝ) => x i * Real.log (x i)) :=
              fun i => Real.continuous_mul_log.comp (PiLp.continuous_apply 1 _ i)
            fun_prop
          have cvx : ∀ (d : ℕ), Convex ℝ (restrictedSimplex d θ) := by
            intro d z hz w hw a b ha hb hab
            rw [memΔ d θ hθpos.le] at hz hw ⊢
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            constructor
            · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hz.1, hw.1]; linarith
            · intro i
              calc θ = a * θ + b * θ := by rw [← add_mul, hab, one_mul]
                _ ≤ a * z i + b * w i := add_le_add (mul_le_mul_of_nonneg_left (hz.2 i) ha)
                    (mul_le_mul_of_nonneg_left (hw.2 i) hb)
          have entcvx : ∀ (d : ℕ) (z w : PiLp 1 (fun _ : Fin d => ℝ)), z ∈ restrictedSimplex d θ →
              w ∈ restrictedSimplex d θ → ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
              negEntropy (a • z + b • w) ≤ a * negEntropy z + b * negEntropy w := by
            intro d z w hz hw a b ha hb hab
            unfold negEntropy
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun i _ => ?_
            have := Real.convexOn_mul_log.2 (Set.mem_Ici.2 (coordle1 d z hz i).1.le)
              (Set.mem_Ici.2 (coordle1 d w hw i).1.le) ha hb hab
            simpa [smul_eq_mul] using this
          have Fcvx : ∀ t y0, ConvexOn ℝ (restrictedSimplex d₁ θ) (fun x => cumPayoff Lr t x y0) := by
            intro t y0
            refine ⟨cvx d₁, fun z hz w hw a b ha hb hab => ?_⟩
            simp only [hf, linx, smul_eq_mul]
            unfold entropicRegularizer
            have h1 := entcvx d₁ z w hz hw a b ha hb hab
            have hc : 0 ≤ (t:ℝ) * (1/η) := by positivity
            have h2 := mul_le_mul_of_nonneg_left h1 hc
            obtain rfl : b = 1 - a := eq_sub_of_add_eq' hab
            linear_combination h2
          have Fccv : ∀ t x0, ConcaveOn ℝ (restrictedSimplex d₂ θ) (fun y => cumPayoff Lr t x0 y) := by
            intro t x0
            refine ⟨cvx d₂, fun z hz w hw a b ha hb hab => ?_⟩
            simp only [hf, liny, smul_eq_mul]
            unfold entropicRegularizer
            have h1 := entcvx d₂ z w hz hw a b ha hb hab
            have hc : 0 ≤ (t:ℝ) * (1/η) := by positivity
            have h2 := mul_le_mul_of_nonneg_left h1 hc
            obtain rfl : b = 1 - a := eq_sub_of_add_eq' hab
            linear_combination h2
          have cpt : ∀ d, IsCompact (restrictedSimplex d θ) := by
            intro d
            apply Metric.isCompact_of_isClosed_isBounded
            · have : restrictedSimplex d θ = {z | ‖z‖ = 1} ∩ ⋂ i, {z | θ ≤ z i} := by
                ext z; simp [restrictedSimplex]
              rw [this]
              exact (isClosed_eq continuous_norm continuous_const).inter
                (isClosed_iInter fun i => isClosed_le continuous_const (PiLp.continuous_apply _ _ i))
            · exact (Metric.isBounded_closedBall (x := 0) (r := 1)).subset (fun z hz => by
                rw [mem_closedBall_zero_iff]; exact hz.1.le)
          have Sad : ∀ t, t ≤ T → ∀ x' ∈ restrictedSimplex d₁ θ, ∀ y' ∈ restrictedSimplex d₂ θ,
              cumPayoff Lr t (x (t+1)) y' ≤ cumPayoff Lr t x' (y (t+1)) := by
            intro t htT
            rcases Nat.eq_zero_or_pos t with h0 | hpos
            · subst h0; intro x' _ y' _; simp [cumPayoff]
            have ht : t ∈ Finset.Icc 1 T := Finset.mem_Icc.2 ⟨hpos, htT⟩
            obtain ⟨hx1, hy1, hstep⟩ := hrun
            obtain ⟨hxm, hym, hmin, hmax⟩ := hstep t ht
            have q1 : ∀ y0 ∈ restrictedSimplex d₂ θ, QuasiconvexOn ℝ (restrictedSimplex d₁ θ) (fun x => cumPayoff Lr t x y0) :=
              fun y0 _ => (Fcvx t y0).quasiconvexOn
            have q2 : ∀ x0 ∈ restrictedSimplex d₁ θ, QuasiconcaveOn ℝ (restrictedSimplex d₂ θ) (fun y => cumPayoff Lr t x0 y) :=
              fun x0 _ => (Fccv t x0).quasiconcaveOn
            have l1 : ∀ y0 ∈ restrictedSimplex d₂ θ, LowerSemicontinuousOn (fun x => cumPayoff Lr t x y0) (restrictedSimplex d₁ θ) :=
              fun y0 _ => (contx t y0).continuousOn.lowerSemicontinuousOn
            have l2 : ∀ x0 ∈ restrictedSimplex d₁ θ, UpperSemicontinuousOn (fun y => cumPayoff Lr t x0 y) (restrictedSimplex d₂ θ) :=
              fun x0 _ => (conty t x0).continuousOn.upperSemicontinuousOn
            obtain ⟨a, ha, b, hb, hab⟩ := Sion.exists_isSaddlePointOn (X := restrictedSimplex d₁ θ)
              (Y := restrictedSimplex d₂ θ) (f := cumPayoff Lr t) ⟨_, hx1⟩ (cvx d₁) (cpt d₁)
              l1 q1 (cvx d₂) ⟨_, hy1⟩ (cpt d₂) l2 q2
            have bddA : ∀ x0, BddAbove ((fun y' => cumPayoff Lr t x0 y') '' restrictedSimplex d₂ θ) :=
              fun x0 => ((cpt d₂).image (conty t x0)).bddAbove
            have bddB : ∀ y0, BddBelow ((fun x' => cumPayoff Lr t x' y0) '' restrictedSimplex d₁ θ) :=
              fun y0 => ((cpt d₁).image (contx t y0)).bddBelow
            have h1 : ∀ y' ∈ restrictedSimplex d₂ θ, cumPayoff Lr t (x (t+1)) y' ≤ cumPayoff Lr t a b := by
              intro y' hy'
              calc cumPayoff Lr t (x (t+1)) y' ≤ sSup ((fun y' => cumPayoff Lr t (x (t+1)) y') '' restrictedSimplex d₂ θ) :=
                    le_csSup (bddA _) ⟨y', hy', rfl⟩
                _ ≤ sSup ((fun y' => cumPayoff Lr t a y') '' restrictedSimplex d₂ θ) := hmin a ha
                _ ≤ cumPayoff Lr t a b := csSup_le ⟨_, ⟨y', hy', rfl⟩⟩
                    (by rintro _ ⟨y'', hy'', rfl⟩; exact hab a ha y'' hy'')
            have h2 : ∀ x' ∈ restrictedSimplex d₁ θ, cumPayoff Lr t a b ≤ cumPayoff Lr t x' (y (t+1)) := by
              intro x' hx'
              calc cumPayoff Lr t a b ≤ sInf ((fun x' => cumPayoff Lr t x' b) '' restrictedSimplex d₁ θ) :=
                    le_csInf ⟨_, ⟨x', hx', rfl⟩⟩ (by rintro _ ⟨x'', hx'', rfl⟩; exact hab x'' hx'' b hb)
                _ ≤ sInf ((fun x' => cumPayoff Lr t x' (y (t+1))) '' restrictedSimplex d₁ θ) := hmax b hb
                _ ≤ cumPayoff Lr t x' (y (t+1)) := csInf_le (bddB _) ⟨x', hx', rfl⟩
            exact fun x' hx' y' hy' => (h1 y' hy').trans (h2 x' hx')
          have memxy : ∀ t, 1 ≤ t → t ≤ T + 1 → x t ∈ restrictedSimplex d₁ θ ∧ y t ∈ restrictedSimplex d₂ θ := by
            intro t h1 h2
            rcases Nat.lt_or_ge 1 t with h | h
            · obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
              have := hrun.2.2 s (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
              exact ⟨this.1, this.2.1⟩
            · obtain rfl : t = 1 := by omega
              exact ⟨hrun.1, hrun.2.1⟩
          have Frec : ∀ s x0 y0, cumPayoff Lr (s + 1) x0 y0 = cumPayoff Lr s x0 y0 + Lr (s + 1) x0 y0 := by
            intro s x0 y0
            unfold cumPayoff
            exact Finset.sum_Icc_succ_top (by omega) _
          have hK : 0 < 1 / η := by positivity
          have SCx : ∀ t, 1 ≤ t → t ≤ T → ∀ x' ∈ restrictedSimplex d₁ θ,
              (t:ℝ) * (1 / η) * (‖x' - x (t+1)‖ ^ 2 / 8) ≤
                cumPayoff Lr t x' (y (t+1)) - cumPayoff Lr t (x (t+1)) (y (t+1)) := by
            intro t h1 h2 x' hx'
            obtain ⟨ha', hb'⟩ := memxy (t+1) (by omega) (by omega)
            have hmid : (1/2:ℝ) • x' + (1/2:ℝ) • x (t+1) ∈ restrictedSimplex d₁ θ :=
              cvx d₁ hx' ha' (by norm_num) (by norm_num) (by norm_num)
            have hS := Sad t h2 _ hmid _ hb'
            have hE := ENTmid d₁ x' (x (t+1)) hx' ha'
            rw [smul_add] at hE
            simp only [hf] at hS ⊢
            rw [linx] at hS
            unfold entropicRegularizer at hS ⊢
            have hc : 0 ≤ (t:ℝ) * (1 / η) := by positivity
            have := mul_le_mul_of_nonneg_left hE hc
            linear_combination this + 2 * hS
          have SCy : ∀ t, 1 ≤ t → t ≤ T → ∀ y' ∈ restrictedSimplex d₂ θ,
              (t:ℝ) * (1 / η) * (‖y' - y (t+1)‖ ^ 2 / 8) ≤
                cumPayoff Lr t (x (t+1)) (y (t+1)) - cumPayoff Lr t (x (t+1)) y' := by
            intro t h1 h2 y' hy'
            obtain ⟨ha', hb'⟩ := memxy (t+1) (by omega) (by omega)
            have hmid : (1/2:ℝ) • y' + (1/2:ℝ) • y (t+1) ∈ restrictedSimplex d₂ θ :=
              cvx d₂ hy' hb' (by norm_num) (by norm_num) (by norm_num)
            have hS := Sad t h2 _ ha' _ hmid
            have hE := ENTmid d₂ y' (y (t+1)) hy' hb'
            rw [smul_add] at hE
            simp only [hf] at hS ⊢
            rw [liny] at hS
            unfold entropicRegularizer at hS ⊢
            have hc : 0 ≤ (t:ℝ) * (1 / η) := by positivity
            have := mul_le_mul_of_nonneg_left hE hc
            linear_combination this + 2 * hS
          have hKG : 1 / η * (Real.sqrt T / 2) = Gbar / 2 := by rw [hinvη]; field_simp
          have LipX : ∀ t ∈ Finset.Icc 1 T, ∀ a ∈ restrictedSimplex d₁ θ, ∀ a2 ∈ restrictedSimplex d₁ θ,
              ∀ b ∈ restrictedSimplex d₂ θ, |Lr t a b - Lr t a2 b| ≤ 3 / 2 * Gbar * ‖a - a2‖ := by
            intro t ht a ha a2 ha2 b hb
            have h1 := (hlip t ht).2 a (sub0 d₁ a ha) a2 (sub0 d₁ a2 ha2) b (sub0 d₂ b hb) b (sub0 d₂ b hb)
            rw [sub_self, norm_zero, add_zero] at h1
            have h2 := ENTlip d₁ a a2 ha ha2
            have e : Lr t a b - Lr t a2 b = (bilinearPayoff A t a b - bilinearPayoff A t a2 b) +
                1 / η * (negEntropy a - negEntropy a2) := by
              simp only [hLr, regularizedPayoff, entropicRegularizer]; ring
            rw [e]
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_of_pos hK]
            have h3 := mul_le_mul_of_nonneg_left h2 hK.le
            have h4 : 1 / η * (Real.sqrt T / 2 * ‖a - a2‖) = Gbar / 2 * ‖a - a2‖ := by rw [← mul_assoc, hKG]
            linarith
          have LipY : ∀ t ∈ Finset.Icc 1 T, ∀ a ∈ restrictedSimplex d₁ θ, ∀ b ∈ restrictedSimplex d₂ θ,
              ∀ b2 ∈ restrictedSimplex d₂ θ, |Lr t a b - Lr t a b2| ≤ 3 / 2 * Gbar * ‖b - b2‖ := by
            intro t ht a ha b hb b2 hb2
            have h1 := (hlip t ht).2 a (sub0 d₁ a ha) a (sub0 d₁ a ha) b (sub0 d₂ b hb) b2 (sub0 d₂ b2 hb2)
            rw [sub_self, norm_zero, zero_add] at h1
            have h2 := ENTlip d₂ b2 b hb2 hb
            have e : Lr t a b - Lr t a b2 = (bilinearPayoff A t a b - bilinearPayoff A t a b2) +
                1 / η * (negEntropy b2 - negEntropy b) := by
              simp only [hLr, regularizedPayoff, entropicRegularizer]; ring
            rw [e]
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_of_pos hK, norm_sub_rev b2 b] at *
            have h3 := mul_le_mul_of_nonneg_left h2 hK.le
            have h4 : 1 / η * (Real.sqrt T / 2 * ‖b - b2‖) = Gbar / 2 * ‖b - b2‖ := by rw [← mul_assoc, hKG]
            linarith
          have alg : ∀ W V M : ℝ, 0 ≤ W → 0 ≤ V → 0 ≤ M → W ^ 2 + V ^ 2 ≤ M * (W + V) → W ≤ 5 / 4 * M := by
            intro W V M hW hV hM h
            by_contra hc
            push_neg at hc
            have p1 : 0 < (W - 5 / 4 * M) * (W + 1 / 4 * M) := mul_pos (by linarith) (by linarith)
            linarith [sq_nonneg (V - M / 2), sq_nonneg M]
          have step : ∀ t, 1 ≤ t → t ≤ T →
              |cumPayoff Lr t (x t) (y t) - cumPayoff Lr t (x (t+1)) (y (t+1))| * t ≤ 45 / 2 * Gbar * Real.sqrt T := by
            intro t h1 h2
            obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
            have ht : s + 1 ∈ Finset.Icc 1 T := Finset.mem_Icc.2 ⟨h1, h2⟩
            obtain ⟨ha, hb⟩ := memxy (s+1) h1 (by omega)
            obtain ⟨ha', hb'⟩ := memxy (s+1+1) (by omega) (by omega)
            have c1 := SCx (s+1) h1 h2 (x (s+1)) ha
            have c2 := SCy (s+1) h1 h2 (y (s+1)) hb
            have s3 := Sad s (by omega) _ ha' _ hb'
            have s4 := Sad s (by omega) _ ha' _ hb
            have s5 := Sad s (by omega) _ ha _ hb'
            have t1 := Sad (s+1) h2 _ ha' _ hb
            have t2 := Sad (s+1) h2 _ ha _ hb'
            have l1 := (abs_le.1 (LipX (s+1) ht _ ha _ ha' _ hb')).2
            have l2 := (abs_le.1 (LipY (s+1) ht _ ha' _ hb' _ hb)).2
            have l3 := (abs_le.1 (LipX (s+1) ht _ ha _ ha' _ hb)).2
            have l4 := (abs_le.1 (LipY (s+1) ht _ ha _ hb _ hb')).1
            rw [norm_sub_rev (y (s+1+1)) (y (s+1))] at l2
            simp only [Frec] at c1 c2 t1 t2 ⊢
            push_cast at c1 c2
            set u := ‖x (s+1) - x (s+1+1)‖
            set v := ‖y (s+1) - y (s+1+1)‖
            have hu : 0 ≤ u := norm_nonneg _
            have hv : 0 ≤ v := norm_nonneg _
            have key : ((s:ℝ) + 1) * (1 / η) * ((u ^ 2 + v ^ 2) / 8) ≤ 3 / 2 * Gbar * (u + v) := by
              linear_combination c1 + c2 + s3 + l1 + l2
            have hT1 : (0:ℝ) < (s:ℝ) + 1 := by positivity
            have hGs : Real.sqrt T * (Gbar / Real.sqrt T) = Gbar := mul_div_cancel₀ Gbar hsq.ne'
            rw [hinvη] at key
            have key2' : Gbar * (((s+1) * u) ^ 2 + ((s+1) * v) ^ 2) ≤ Gbar * ((12 * Real.sqrt T) * ((s+1) * u + (s+1) * v)) := by
              have := mul_le_mul_of_nonneg_left key (show (0:ℝ) ≤ 8 * ((s:ℝ)+1) * Real.sqrt T by positivity)
              linear_combination this - ((s:ℝ)+1)^2*(u^2+v^2) * hGs
            have key2 := le_of_mul_le_mul_left key2' hGpos
            have key3 : ((s+1) * v) ^ 2 + ((s+1) * u) ^ 2 ≤ (12 * Real.sqrt T) * ((s+1) * v + (s+1) * u) := by
              linear_combination key2
            have h12 : (0:ℝ) ≤ 12 * Real.sqrt T := mul_nonneg (by norm_num) hsq.le
            have bu := alg _ _ _ (mul_nonneg hT1.le hu) (mul_nonneg hT1.le hv) h12 key2
            have bv := alg _ _ _ (mul_nonneg hT1.le hv) (mul_nonneg hT1.le hu) h12 key3
            have hr1 : cumPayoff Lr s (x (s+1)) (y (s+1)) + Lr (s + 1) (x (s+1)) (y (s+1)) - (cumPayoff Lr s (x (s+1+1)) (y (s+1+1)) + Lr (s + 1) (x (s+1+1)) (y (s+1+1))) ≤ 3/2 * Gbar * u := by
              linear_combination t1 + s4 + l3
            have hr2 : -(3/2 * Gbar * v) ≤ cumPayoff Lr s (x (s+1)) (y (s+1)) + Lr (s + 1) (x (s+1)) (y (s+1)) - (cumPayoff Lr s (x (s+1+1)) (y (s+1+1)) + Lr (s + 1) (x (s+1+1)) (y (s+1+1))) := by
              linear_combination t2 + s5 + l4
            have hpos : (0:ℝ) < ((s+1 : ℕ) : ℝ) := by positivity
            rw [← abs_of_pos hpos, ← abs_mul, abs_le]
            push_cast
            constructor
            · linear_combination (mul_le_mul_of_nonneg_right hr2 hT1.le) + (3/2) * (mul_le_mul_of_nonneg_left bv hGpos.le)
            · linear_combination (mul_le_mul_of_nonneg_right hr1 hT1.le) + (3/2) * (mul_le_mul_of_nonneg_left bu hGpos.le)
          have tele : ∀ n, ∑ t ∈ Finset.Icc 1 n, Lr t (x t) (y t) = cumPayoff Lr n (x (n+1)) (y (n+1)) +
              ∑ t ∈ Finset.Icc 1 n, (cumPayoff Lr t (x t) (y t) - cumPayoff Lr t (x (t+1)) (y (t+1))) := by
            intro n
            induction n with
            | zero => simp [cumPayoff]
            | succ n ih =>
              rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega), ih,
                Frec n (x (n+1)) (y (n+1))]
              ring
          have harm : ∑ t ∈ Finset.Icc 1 T, (1 / (t:ℝ)) ≤ 1 + Real.log T := by
            have h := harmonic_le_one_add_log T
            rw [harmonic_eq_sum_Icc] at h
            push_cast at h
            simpa [one_div] using h
          have hB : |∑ t ∈ Finset.Icc 1 T, (cumPayoff Lr t (x t) (y t) - cumPayoff Lr t (x (t+1)) (y (t+1)))|
              ≤ 45/2 * Gbar * Real.sqrt T * (1 + Real.log T) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            calc _ ≤ ∑ t ∈ Finset.Icc 1 T, 45/2 * Gbar * Real.sqrt T * (1 / (t:ℝ)) := Finset.sum_le_sum (fun t ht => by
                    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 ht
                    have := step t h1 h2
                    have htp : (0:ℝ) < t := Nat.cast_pos.2 h1
                    rw [mul_one_div, le_div_iff₀ htp]; exact this)
              _ = 45/2 * Gbar * Real.sqrt T * ∑ t ∈ Finset.Icc 1 T, (1 / (t:ℝ)) := by rw [Finset.mul_sum]
              _ ≤ _ := mul_le_mul_of_nonneg_left harm (by positivity)
          have hQ : ∑ t ∈ Finset.Icc 1 T, Lr t (x t) (y t) = ∑ t ∈ Finset.Icc 1 T, bilinearPayoff A t (x t) (y t) +
              1/η * ∑ t ∈ Finset.Icc 1 T, (entropicRegularizer d₁ (x t) - entropicRegularizer d₂ (y t)) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun t _ => ?_
            simp only [hLr, regularizedPayoff]; ring
          have Rb : ∀ (d : ℕ) (z : PiLp 1 (fun _ : Fin d => ℝ)), z ∈ restrictedSimplex d θ →
              0 ≤ entropicRegularizer d z ∧ entropicRegularizer d z ≤ Real.log d := by
            intro d z hz
            have := Gibbs d θ hθpos z hz
            unfold entropicRegularizer negEntropy
            constructor
            · linarith only [this.1]
            · linarith only [this.2]
          have hc : ((Finset.Icc 1 T).card : ℝ) = T := by simp
          have hRs1 : -((T:ℝ) * Real.log d₂) ≤ ∑ t ∈ Finset.Icc 1 T, (entropicRegularizer d₁ (x t) - entropicRegularizer d₂ (y t)) := by
            have := Finset.sum_le_sum (s := Finset.Icc 1 T) (f := fun _ => -Real.log d₂)
              (g := fun t => entropicRegularizer d₁ (x t) - entropicRegularizer d₂ (y t)) (fun t ht => by
                obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 ht
                obtain ⟨hx, hy⟩ := memxy t h1 (by omega)
                have r1 := Rb d₁ _ hx; have r2 := Rb d₂ _ hy
                linear_combination r1.1 + r2.2)
            rw [Finset.sum_const, nsmul_eq_mul, hc] at this; linear_combination this
          have hRs2 : ∑ t ∈ Finset.Icc 1 T, (entropicRegularizer d₁ (x t) - entropicRegularizer d₂ (y t)) ≤ (T:ℝ) * Real.log d₁ := by
            have := Finset.sum_le_sum (s := Finset.Icc 1 T) (g := fun _ => Real.log d₁)
              (f := fun t => entropicRegularizer d₁ (x t) - entropicRegularizer d₂ (y t)) (fun t ht => by
                obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 ht
                obtain ⟨hx, hy⟩ := memxy t h1 (by omega)
                have r1 := Rb d₁ _ hx; have r2 := Rb d₂ _ hy
                linear_combination r1.2 + r2.1)
            rw [Finset.sum_const, nsmul_eq_mul, hc] at this; linear_combination this
          have proj : ∀ (d : ℕ), (d:ℝ) * θ ≤ 1 → ∀ z ∈ restrictedSimplex d 0, ∃ zp ∈ restrictedSimplex d θ,
              ‖z - zp‖ ≤ 2 * d * θ := by
            intro d hd z hz
            obtain ⟨h1, h2⟩ := (memΔ d 0 le_rfl z).1 hz
            refine ⟨(1 - d * θ) • z + WithLp.toLp 1 (fun _ : Fin d => θ), (memΔ d θ hθpos.le _).2 ⟨?_, fun i => ?_⟩, ?_⟩
            · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.toLp_apply]
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul]
              ring
            · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.toLp_apply]
              have := mul_nonneg (sub_nonneg.2 hd) (h2 i)
              linarith only [this]
            · rw [PiLp.norm_eq_of_L1]
              simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.toLp_apply, Real.norm_eq_abs]
              calc ∑ i, |z i - ((1 - d*θ) * z i + θ)| ≤ ∑ i, (d * θ * z i + θ) := Finset.sum_le_sum fun i _ => by
                      rw [abs_le]
                      have := mul_nonneg (mul_nonneg (Nat.cast_nonneg d) hθpos.le) (h2 i)
                      constructor
                      · linarith only [this, hθpos]
                      · linarith only [this, hθpos]
                _ = 2 * d * θ := by
                      rw [Finset.sum_add_distrib, ← Finset.mul_sum, h1, Finset.sum_const, Finset.card_univ,
                        Fintype.card_fin, nsmul_eq_mul]
                      ring
          have hdθ : ∀ (d : ℕ), θ ≤ 1 / (d:ℝ) → (d:ℝ) * θ ≤ 1 := by
            intro d h
            rcases eq_or_ne (d:ℝ) 0 with h0 | h0
            · rw [h0, zero_mul]; exact zero_le_one
            · calc (d:ℝ) * θ ≤ d * (1 / d) := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
                _ = 1 := by field_simp
          have hd1 := hdθ d₁ (hθd.trans (min_le_left _ _))
          have hd2 := hdθ d₂ (hθd.trans (min_le_right _ _))
          obtain ⟨haT, hbT⟩ := memxy (T+1) (by omega) le_rfl
          have hx1 := sub0 d₁ _ (memxy 1 le_rfl (by omega)).1
          have hy1 := sub0 d₂ _ (memxy 1 le_rfl (by omega)).2
          have hTel := tele T
          have hBabs := abs_le.1 hB
          have hTG : (0:ℝ) ≤ T * Gbar := by positivity
          have bddA0 : ∀ x0 ∈ restrictedSimplex d₁ 0,
              BddAbove ((fun y' => cumPayoff (bilinearPayoff A) T x0 y') '' restrictedSimplex d₂ 0) := by
            intro x0 hx0
            refine ⟨cumPayoff (bilinearPayoff A) T x0 (y 1) + T * Gbar * 2, ?_⟩
            rintro _ ⟨y', hy', rfl⟩
            have h1 := (abs_le.1 (lipS x0 hx0 x0 hx0 y' hy' (y 1) hy1)).2
            rw [sub_self, norm_zero, zero_add] at h1
            have h2 : ‖y' - y 1‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [hy'.1, hy1.1]; norm_num)
            have h3 := mul_le_mul_of_nonneg_left h2 hTG
            linarith only [h1, h3]
          have lT := Real.log_natCast_nonneg T
          have l1 := Real.log_natCast_nonneg d₁
          have l2 := Real.log_natCast_nonneg d₂
          have hmax1 : (d₁:ℝ) ≤ max (d₁:ℝ) (d₂:ℝ) := le_max_left _ _
          have hmax2 : (d₂:ℝ) ≤ max (d₁:ℝ) (d₂:ℝ) := le_max_right _ _
          have hθ' : θ = Real.exp (-Real.sqrt T) := by rw [hθ, hηG]
          have hER : 45/2 * Gbar * Real.sqrt T * (1 + Real.log T) + Gbar * Real.sqrt T * (Real.log d₁ + Real.log d₂)
              + 2 * max (d₁:ℝ) (d₂:ℝ) * Gbar * T * θ ≤ 32 * Gbar * Real.sqrt T * (1 + Real.log T) +
                2 * Real.sqrt T * max (Real.log d₁) (Real.log d₂) +
                2 * max (d₁ : ℝ) (d₂ : ℝ) * Gbar * T * Real.exp (-Real.sqrt T) := by
            have e1 : 0 ≤ Gbar * Real.sqrt T * (1 + Real.log T) := by positivity
            have e2 : Gbar * Real.sqrt T * (Real.log d₁ + Real.log d₂) ≤ Real.sqrt T * (Real.log d₁ + Real.log d₂) :=
              mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hsq.le hGle) (add_nonneg l1 l2)
            have e3 : Real.log d₁ + Real.log d₂ ≤ 2 * max (Real.log d₁) (Real.log d₂) := by
              linarith only [le_max_left (Real.log d₁) (Real.log d₂), le_max_right (Real.log d₁) (Real.log d₂)]
            have e4 := mul_le_mul_of_nonneg_left e3 hsq.le
            rw [← hθ']
            linarith only [e1, e2, e4]
          refine le_trans ?_ hER
          unfold spRegret
          rw [abs_le]
          have hKs1 := mul_le_mul_of_nonneg_left hRs1 hK.le
          have hKs2 := mul_le_mul_of_nonneg_left hRs2 hK.le
          have hk1 : 1/η * ((T:ℝ) * Real.log d₁) = Gbar * Real.sqrt T * Real.log d₁ := by rw [← hTη]; ring
          have hk2 : 1/η * (-((T:ℝ) * Real.log d₂)) = -(Gbar * Real.sqrt T * Real.log d₂) := by rw [← hTη]; ring
          have hGs0 : (0:ℝ) ≤ Gbar * Real.sqrt T := by positivity
          have hGTθ : (0:ℝ) ≤ 2 * Gbar * T * θ := by positivity
          constructor
          · have hV : minimaxValue (restrictedSimplex d₁ 0) (restrictedSimplex d₂ 0) (cumPayoff (bilinearPayoff A) T) ≤
                ∑ t ∈ Finset.Icc 1 T, bilinearPayoff A t (x t) (y t) +
                (45/2 * Gbar * Real.sqrt T * (1 + Real.log T) + Gbar * Real.sqrt T * (Real.log d₁ + Real.log d₂)
                  + 2 * max (d₁:ℝ) (d₂:ℝ) * Gbar * T * θ) := by
              unfold minimaxValue
              have bddB0 : BddBelow ((fun x0 => sSup ((fun y' => cumPayoff (bilinearPayoff A) T x0 y') ''
                  restrictedSimplex d₂ 0)) '' restrictedSimplex d₁ 0) := by
                refine ⟨cumPayoff (bilinearPayoff A) T (x 1) (y 1) - T * Gbar * 2, ?_⟩
                rintro _ ⟨x0, hx0, rfl⟩
                refine le_trans ?_ (le_csSup (bddA0 x0 hx0) ⟨y 1, hy1, rfl⟩)
                have h1 := (abs_le.1 (lipS x0 hx0 (x 1) hx1 (y 1) hy1 (y 1) hy1)).1
                rw [sub_self, norm_zero, add_zero] at h1
                have h2 : ‖x0 - x 1‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [hx0.1, hx1.1]; norm_num)
                have h3 := mul_le_mul_of_nonneg_left h2 hTG
                linarith only [h1, h3]
              refine le_trans (csInf_le bddB0 ⟨x (T+1), sub0 d₁ _ haT, rfl⟩) ?_
              refine csSup_le ⟨_, ⟨y 1, hy1, rfl⟩⟩ ?_
              rintro _ ⟨y0, hy0, rfl⟩
              obtain ⟨yp, hyp, hypn⟩ := proj d₂ hd2 y0 hy0
              have h1 := (abs_le.1 (lipS (x (T+1)) (sub0 d₁ _ haT) (x (T+1)) (sub0 d₁ _ haT) y0 hy0 yp
                (sub0 d₂ _ hyp))).2
              rw [sub_self, norm_zero, zero_add] at h1
              have sd := Sad T le_rfl (x (T+1)) haT yp hyp
              have e := hf T (x (T+1)) yp
              have r1 := Rb d₁ _ haT
              have r2 := Rb d₂ _ hyp
              have f1 : -(Gbar * Real.sqrt T * Real.log d₂) ≤
                  (T:ℝ) * (1/η) * (entropicRegularizer d₁ (x (T+1)) - entropicRegularizer d₂ yp) := by
                rw [hTη]
                have := mul_le_mul_of_nonneg_left (show -(Real.log d₂) ≤ entropicRegularizer d₁ (x (T+1)) -
                  entropicRegularizer d₂ yp by linarith only [r1.1, r2.2]) hGs0
                linarith only [this]
              have f2a := mul_le_mul_of_nonneg_left hypn hTG
              have f2b := mul_le_mul_of_nonneg_left hmax2 hGTθ
              linarith only [h1, sd, e, f1, f2a, f2b, hTel, hQ, hBabs.1, hBabs.2, hKs2, hk1]
            linarith only [hV]
          · have hV : ∑ t ∈ Finset.Icc 1 T, bilinearPayoff A t (x t) (y t) -
                (45/2 * Gbar * Real.sqrt T * (1 + Real.log T) + Gbar * Real.sqrt T * (Real.log d₁ + Real.log d₂)
                  + 2 * max (d₁:ℝ) (d₂:ℝ) * Gbar * T * θ) ≤
                minimaxValue (restrictedSimplex d₁ 0) (restrictedSimplex d₂ 0) (cumPayoff (bilinearPayoff A) T) := by
              unfold minimaxValue
              refine le_csInf ⟨_, ⟨x 1, hx1, rfl⟩⟩ ?_
              rintro _ ⟨x0, hx0, rfl⟩
              refine le_trans ?_ (le_csSup (bddA0 x0 hx0) ⟨y (T+1), sub0 d₂ _ hbT, rfl⟩)
              obtain ⟨xp, hxp, hxpn⟩ := proj d₁ hd1 x0 hx0
              have h1 := (abs_le.1 (lipS x0 hx0 xp (sub0 d₁ _ hxp) (y (T+1)) (sub0 d₂ _ hbT) (y (T+1))
                (sub0 d₂ _ hbT))).1
              rw [sub_self, norm_zero, add_zero] at h1
              have sd := Sad T le_rfl xp hxp (y (T+1)) hbT
              have e := hf T xp (y (T+1))
              have r1 := Rb d₁ _ hxp
              have r2 := Rb d₂ _ hbT
              have f1 : (T:ℝ) * (1/η) * (entropicRegularizer d₁ xp - entropicRegularizer d₂ (y (T+1))) ≤
                  Gbar * Real.sqrt T * Real.log d₁ := by
                rw [hTη]
                have := mul_le_mul_of_nonneg_left (show entropicRegularizer d₁ xp -
                  entropicRegularizer d₂ (y (T+1)) ≤ Real.log d₁ by linarith only [r1.2, r2.1]) hGs0
                linarith only [this]
              have f2a := mul_le_mul_of_nonneg_left hxpn hTG
              have f2b := mul_le_mul_of_nonneg_left hmax1 hGTθ
              linarith only [h1, sd, e, f1, f2a, f2b, hTel, hQ, hBabs.1, hBabs.2, hKs1, hk2]
            linarith only [hV]
