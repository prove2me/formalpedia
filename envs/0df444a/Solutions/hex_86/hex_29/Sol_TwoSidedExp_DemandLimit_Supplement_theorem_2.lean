-- Prove2me | solution 1 for TwoSidedExp.DemandLimit.Supplement.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:46:40.752366+00:00
-- url     : https://prove2.me/submissions/bdfeb705-0ebf-41da-9bb3-2620fc051eb0

import Mathlib
import Definitions.hex_d4.hex_45.Def_TwoSidedExp_DemandLimit_Setting
import Definitions.hex_34.hex_85.Def_TwoSidedExp_DemandLimit_Supplement_Dynamics
import Definitions.hex_6d.hex_a6.Def_TwoSidedExp_DemandLimit_Supplement_Normalized

open Filter Topology MeasureTheory

open TwoSidedExp
open TwoSidedExp.DemandLimit
open TwoSidedExp.DemandLimit.Supplement
set_option maxHeartbeats 0

/-- Theorem 2 (12), p. 13. The probability is the outer probability of the uncountable
supremum event; on right-continuous paths this is the usual measurable event. -/
theorem solution {Γ Θ : Type} [Fintype Γ] [Fintype Θ]
    (M : Model Γ Θ) (hM : M.Standing) (lam tau : ℝ)
    (hlam : 0 < lam) (htau : 0 < tau)
    (F : (N : ℕ) → FiniteMarket Γ Θ N)
    (hm : ∀ θ, Tendsto (fun N => ((F N).m θ : ℝ) / N) atTop (𝓝 (M.sys.ρ θ)))
    (heps : ∀ γ, Tendsto (fun N => (F N).outside γ / N) atTop (𝓝 (M.sys.eps γ)))
    (harrival : ∀ γ, Tendsto (fun N => (F N).arrival γ / N) atTop (𝓝 (lam * M.sys.φ γ)))
    (σ₀ : (N : ℕ) → MarketState (F N)) (s₀ : Θ → ℝ)
    (hinit : Tendsto (fun N => normalized (F N) (σ₀ N)) atTop (𝓝 s₀))
    (Ω : ℕ → Type) [mΩ : ∀ N, MeasurableSpace (Ω N)]
    (μ : (N : ℕ) → Measure (Ω N)) [hμ : ∀ N, IsProbabilityMeasure (μ N)]
    (X : (N : ℕ) → ℝ → Ω N → MarketState (F N))
    (hchain : ∀ N, MarketChain (μ N) M hM (F N) tau (σ₀ N) (X N))
    (s : ℝ → Θ → ℝ) (hs : Trajectory M.sys lam tau s) (hsinit : s 0 = s₀)
    (δ u : ℝ) (hδ : 0 < δ) (hu : 0 < u) :
    Asymptotics.IsBigO atTop
      (fun N => (μ N).real {ω | ∃ t ∈ Set.Icc 0 u,
        δ < ‖normalized (F N) (X N t ω) - s t‖})
      (fun N : ℕ => (1 : ℝ) / N) := by
        (
        classical
        have hlyap :
          ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ n₀ : ℕ, ∀ n ≥ n₀,
                    ∃ (V : ℕ → MarketState (F N) → ℝ) (a e : ℝ), 0 < a ∧ 0 ≤ e ∧ (∀ k σ, 0 ≤ V k σ) ∧
                    (∀ k σ, ∑ η, (NormedSpace.exp (((u + 1) / 2 ^ n) • generator M hM (F N) tau)) σ η *
                        V (k+1) η ≤ V k σ + e) ∧
                    (∀ k : ℕ, k ≤ 2 ^ n → ∀ σ, δ < ‖normalized (F N) σ - s (k * (u + 1) / 2 ^ n)‖ →
                        a ≤ V k σ) ∧
                    (V 0 (σ₀ N) + (2 ^ n : ℕ) * e) / a ≤ C / N := by
          have C1 : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℝ), ∃ K : ℝ, 0 ≤ K ∧
            ∀ h : ℝ, 0 ≤ h → h ≤ 1 → ∀ (f : ι → ℝ) (B : ℝ), (∀ j, |f j| ≤ B) → ∀ i,
            |∑ j, NormedSpace.exp (h • G) i j * f j - f i - h * ∑ j, G i j * f j| ≤ K * h ^ 2 * B := by
            intro ι _ _ G
            let : NormedRing (Matrix ι ι ℝ) := Matrix.linftyOpNormedRing
            let : NormedAlgebra ℝ (Matrix ι ι ℝ) := Matrix.linftyOpNormedAlgebra
            refine ⟨‖G‖ ^ 2 * Real.exp ‖G‖, by positivity, ?_⟩
            intro h h0 h1 f B hf i
            have hB : 0 ≤ B := le_trans (abs_nonneg _) (hf i)
            set A : Matrix ι ι ℝ := h • G with hA
            set c : ℝ := ‖G‖ with hc
            have hc0 : 0 ≤ c := norm_nonneg _
            have hAn : ‖A‖ ≤ h * c := by
              rw [hA, norm_smul, Real.norm_eq_abs, abs_of_nonneg h0]
            have hS : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • A ^ n) (NormedSpace.exp A) :=
              NormedSpace.exp_series_hasSum_exp' A
            have hS2 : HasSum (fun n : ℕ => (((n + 2).factorial : ℝ)⁻¹) • A ^ (n + 2))
                (NormedSpace.exp A - 1 - A) := by
              have := (hasSum_nat_add_iff' 2).mpr hS
              rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at this
              simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, one_smul,
                pow_zero, pow_one, zero_add] at this
              rw [sub_sub]
              exact this
            have hR : HasSum (fun n : ℕ => h ^ 2 * c ^ 2 * (c ^ n / (n.factorial : ℝ)))
                (h ^ 2 * c ^ 2 * Real.exp c) := by
              have := NormedSpace.expSeries_div_hasSum_exp c
              rw [← Real.exp_eq_exp_ℝ] at this
              exact this.mul_left _
            have hE : ‖NormedSpace.exp A - 1 - A‖ ≤ h ^ 2 * c ^ 2 * Real.exp c := by
              refine hS2.norm_le_of_bounded hR ?_
              intro n
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
              have hp : ‖A ^ (n + 2)‖ ≤ ‖A‖ ^ (n + 2) := norm_pow_le' A (by omega)
              have hp2 : ‖A‖ ^ (n + 2) ≤ (h * c) ^ (n + 2) :=
                pow_le_pow_left₀ (norm_nonneg _) hAn _
              have hp3 : (h * c) ^ (n + 2) ≤ h ^ 2 * c ^ 2 * c ^ n := by
                rw [mul_pow, pow_add h, pow_add c]
                have : h ^ n ≤ 1 := pow_le_one₀ h0 h1
                have : 0 ≤ h ^ 2 * c ^ n * c ^ 2 := by positivity
                nlinarith
              have hf2 : ((n + 2).factorial : ℝ)⁻¹ ≤ ((n.factorial : ℝ))⁻¹ := by
                apply inv_anti₀ (by positivity)
                exact_mod_cast Nat.factorial_le (by omega)
              have hpos : 0 ≤ ‖A ^ (n + 2)‖ := norm_nonneg _
              calc ((n + 2).factorial : ℝ)⁻¹ * ‖A ^ (n + 2)‖
                  ≤ ((n.factorial : ℝ))⁻¹ * (h ^ 2 * c ^ 2 * c ^ n) :=
                    mul_le_mul hf2 (hp.trans (hp2.trans hp3)) hpos (by positivity)
                _ = h ^ 2 * c ^ 2 * (c ^ n / (n.factorial : ℝ)) := by ring
            set E := NormedSpace.exp A - 1 - A with hEdef
            have hkey : ∑ j, NormedSpace.exp A i j * f j - f i - h * ∑ j, G i j * f j
                = (Matrix.mulVec E f) i := by
              simp only [hEdef, Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply, hA,
                Matrix.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul,
                zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.mul_sum, mul_assoc]
            rw [hkey]
            have hfn : ‖f‖ ≤ B := (pi_norm_le_iff_of_nonneg hB).mpr (fun j => by
              rw [Real.norm_eq_abs]; exact hf j)
            calc |(Matrix.mulVec E f) i| = ‖(Matrix.mulVec E f) i‖ := (Real.norm_eq_abs _).symm
              _ ≤ ‖Matrix.mulVec E f‖ := norm_le_pi_norm _ i
              _ ≤ ‖E‖ * ‖f‖ := Matrix.linfty_opNorm_mulVec E f
              _ ≤ (h ^ 2 * c ^ 2 * Real.exp c) * B :=
                  mul_le_mul hE hfn (norm_nonneg _) (by positivity)
              _ = c ^ 2 * Real.exp c * h ^ 2 * B := by ring
          have C2 : ∀ {N : ℕ} (F : FiniteMarket Γ Θ N) (Φ : (Θ → ℝ) → ℝ) (σ : MarketState F),
            ∑ η, generator M hM F tau σ η * Φ (normalized F η) =
            ∑ θ, ((((F.m θ : ℝ) - (σ θ : ℕ)) * (tau * M.sys.ν θ)) *
                (Φ (normalized F σ + (1 / (N : ℝ)) • Pi.single θ 1) - Φ (normalized F σ)) +
              (∑ γ, F.arrival γ * finiteChoice M hM F γ θ σ) *
                (Φ (normalized F σ - (1 / (N : ℝ)) • Pi.single θ 1) - Φ (normalized F σ))) := by
            intro N F Φ σ
            classical
            have hoff_self : offRate M hM F tau σ σ = 0 := by
              unfold offRate
              apply Finset.sum_eq_zero
              intro θ _
              split_ifs with h1
              · exact absurd h1.2 (by omega)
              · rfl
            have hG : ∀ η, generator M hM F tau σ η =
                offRate M hM F tau σ η - if η = σ then ∑ ζ, offRate M hM F tau σ ζ else 0 := by
              intro η
              unfold generator
              by_cases h : σ = η
              · subst h
                rw [if_pos rfl, if_pos rfl, hoff_self, zero_sub, neg_inj]

                refine Finset.sum_congr (by first | rfl | (congr; exact Subsingleton.elim _ _) | congr) (fun ζ _ => ?_)
                split_ifs with hz
                · subst hz; exact hoff_self.symm
                · rfl
              · rw [if_neg h, if_neg (Ne.symm h), sub_zero]
            have step1 : ∑ η, generator M hM F tau σ η * Φ (normalized F η) =
                ∑ η, offRate M hM F tau σ η * (Φ (normalized F η) - Φ (normalized F σ)) := by
              simp only [hG, sub_mul, mul_sub, Finset.sum_sub_distrib, ite_mul, zero_mul,
                Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_mul]
            rw [step1]
            conv_lhs => simp only [offRate, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun θ _ => ?_)
            set up : ℝ := ((F.m θ : ℝ) - (σ θ : ℕ)) * (tau * M.sys.ν θ) with hup
            set dn : ℝ := ∑ γ, F.arrival γ * finiteChoice M hM F γ θ σ with hdn
            set y := normalized F σ with hy
            have hσθ := (σ θ).isLt
            let ηu : MarketState F := Function.update σ θ ⟨min ((σ θ : ℕ) + 1) (F.m θ), by omega⟩
            let ηd : MarketState F := Function.update σ θ ⟨(σ θ : ℕ) - 1, by omega⟩
            have hηu_ne : ∀ θ', θ' ≠ θ → ηu θ' = σ θ' := fun θ' h => Function.update_of_ne h _ _
            have hηd_ne : ∀ θ', θ' ≠ θ → ηd θ' = σ θ' := fun θ' h => Function.update_of_ne h _ _
            have hηu_θ : (ηu θ : ℕ) = min ((σ θ : ℕ) + 1) (F.m θ) := by
              simp only [ηu, Function.update_self]
            have hηd_θ : (ηd θ : ℕ) = (σ θ : ℕ) - 1 := by
              simp only [ηd, Function.update_self]
            have hext : ∀ η η' : MarketState F, (∀ θ', θ' ≠ θ → η θ' = σ θ') →
                (∀ θ', θ' ≠ θ → η' θ' = σ θ') → (η θ : ℕ) = (η' θ : ℕ) → η = η' := by
              intro η η' h1 h2 h3
              funext θ'
              by_cases h : θ' = θ
              · subst h; exact Fin.ext h3
              · rw [h1 θ' h, h2 θ' h]
            have hnorm : ∀ η : MarketState F, (∀ θ', θ' ≠ θ → η θ' = σ θ') →
                normalized F η = y + ((((η θ : ℕ) : ℝ) - ((σ θ : ℕ) : ℝ)) / (N : ℝ)) • Pi.single θ 1 := by
              intro η h
              funext θ'
              by_cases h' : θ' = θ
              · subst h'
                simp only [hy, normalized, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
                  mul_one]
                ring
              · simp only [hy, normalized, Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne h', smul_eq_mul,
                  mul_zero, add_zero, h θ' h']
            have hdn0 : (σ θ : ℕ) = 0 → dn = 0 := by
              intro h0
              rw [hdn]
              refine Finset.sum_eq_zero (fun γ _ => ?_)
              unfold finiteChoice
              rw [Finset.sum_eq_zero, mul_zero]
              intro d _
              have : (d θ : ℕ) = 0 := by have := (d θ).isLt; omega
              simp [this]
            calc _ = ∑ η : MarketState F, ((if η = ηu then up * (Φ (y + (1 / (N : ℝ)) • Pi.single θ 1) - Φ y) else 0)
                  + (if η = ηd then dn * (Φ (y - (1 / (N : ℝ)) • Pi.single θ 1) - Φ y) else 0)) := by
                    refine Finset.sum_congr rfl (fun η _ => ?_)
                    by_cases hA : (∀ θ', θ' ≠ θ → η θ' = σ θ') ∧ (η θ : ℕ) = (σ θ : ℕ) + 1
                    · have hηle : (σ θ : ℕ) + 1 ≤ F.m θ := by have := (η θ).isLt; omega
                      have e1 : η = ηu := hext _ _ hA.1 hηu_ne (by rw [hηu_θ, hA.2]; omega)
                      have e2 : η ≠ ηd := fun h => by
                        have : (η θ : ℕ) = (ηd θ : ℕ) := by rw [h]
                        omega
                      rw [if_pos hA, if_pos e1, if_neg e2, add_zero, hnorm η hA.1, hA.2]
                      congr 4
                      push_cast; ring
                    · rw [if_neg hA]
                      by_cases hB : (∀ θ', θ' ≠ θ → η θ' = σ θ') ∧ (σ θ : ℕ) = (η θ : ℕ) + 1
                      · have e1 : η = ηd := hext _ _ hB.1 hηd_ne (by rw [hηd_θ]; omega)
                        have e2 : η ≠ ηu := fun h => by
                          have : (η θ : ℕ) = (ηu θ : ℕ) := by rw [h]
                          omega
                        rw [if_pos hB, if_neg e2, if_pos e1, zero_add, hnorm η hB.1]
                        have hc : ((η θ : ℕ) : ℝ) - ((σ θ : ℕ) : ℝ) = -1 := by
                          have h2 : ((σ θ : ℕ) : ℝ) = ((η θ : ℕ) : ℝ) + 1 := by exact_mod_cast hB.2
                          rw [h2]; ring
                        rw [hc, neg_div, neg_smul, ← sub_eq_add_neg]
                      · rw [if_neg hB, zero_mul]
                        have hu0 : η = ηu → up = 0 := by
                          intro hu
                          have h1 : ∀ θ', θ' ≠ θ → η θ' = σ θ' := by rw [hu]; exact hηu_ne
                          have h2 : (η θ : ℕ) = min ((σ θ : ℕ) + 1) (F.m θ) := by rw [hu, hηu_θ]
                          have h3 : (σ θ : ℕ) = F.m θ := by
                            by_contra hne
                            exact hA ⟨h1, by rw [h2]; omega⟩
                          rw [hup, h3, sub_self, zero_mul]
                        have hd0 : η = ηd → dn = 0 := by
                          intro hd
                          have h1 : ∀ θ', θ' ≠ θ → η θ' = σ θ' := by rw [hd]; exact hηd_ne
                          have h2 : (η θ : ℕ) = (σ θ : ℕ) - 1 := by rw [hd, hηd_θ]
                          apply hdn0
                          by_contra hne
                          exact hB ⟨h1, by rw [h2]; omega⟩
                        split_ifs with hu hd hd
                        · rw [hu0 hu, hd0 hd]; ring
                        · rw [hu0 hu]; ring
                        · rw [hd0 hd]; ring
                        · ring
              _ = _ := by
                    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos (Finset.mem_univ _),
                      if_pos (Finset.mem_univ _)]
          have C3 : ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ∀ (σ : MarketState (F N)) (θ : Θ),
            |(∑ γ, (F N).arrival γ * finiteChoice M hM (F N) γ θ σ) / N -
              lam * ∑ γ, M.sys.φ γ * M.sys.choice γ θ (normalized (F N) σ)| ≤ ε := by
            intro ε hε
            classical
            have hBsum : ∀ (n : ℕ) (p : unitInterval),
                ∑ k : Fin (n+1), (ProbabilityTheory.binomial n p).real {(k:ℕ)} = 1 := by
              intro n p
              have := bernstein.probability n p
              simpa [bernstein_apply, ProbabilityTheory.binomial_real_singleton] using this
            have hBvar : ∀ (n : ℕ) (p : unitInterval), ∑ k : Fin (n+1),
                (ProbabilityTheory.binomial n p).real {(k:ℕ)} * (((k:ℕ):ℝ) - (p:ℝ) * n)^2 ≤ n := by
              intro n p
              rcases Nat.eq_zero_or_pos n with rfl | hn
              · simp
              have hv := bernstein.variance (n := n) hn.ne' p
              have hnR : (0:ℝ) < n := by exact_mod_cast hn
              have hx : ∑ k : Fin (n+1), (ProbabilityTheory.binomial n p).real {(k:ℕ)} * (((k:ℕ):ℝ) - (p:ℝ) * n)^2
                  = (n:ℝ)^2 * ∑ k : Fin (n+1), ((p:ℝ) - (bernstein.z k : ℝ))^2 * bernstein n k p := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [bernstein_apply, ProbabilityTheory.binomial_real_singleton]
                simp only [bernstein.z]
                field_simp
                ring
              rw [hx, hv]
              have h0 : (0:ℝ) ≤ p := p.2.1
              have h1 : (p:ℝ) ≤ 1 := p.2.2
              rw [show (n:ℝ)^2 * ((p:ℝ) * (1 - p) / n) = n * (p * (1 - p)) by field_simp]
              have : (p:ℝ) * (1 - p) ≤ 1 := by nlinarith
              nlinarith
            have hmarg : ∀ (s : Θ → ℕ) (p : Θ → unitInterval) (θ0 : Θ) (f : ℕ → ℝ),
                ∑ d : ((θ' : Θ) → Fin (s θ' + 1)),
                  (∏ θ', (ProbabilityTheory.binomial (s θ') (p θ')).real {((d θ' : Fin _) : ℕ)}) * f (d θ0)
                  = ∑ k : Fin (s θ0 + 1), (ProbabilityTheory.binomial (s θ0) (p θ0)).real {(k:ℕ)} * f k := by
              intro s p θ0 f
              have h := Fintype.prod_sum (fun (θ' : Θ) (k : Fin (s θ' + 1)) =>
                (ProbabilityTheory.binomial (s θ') (p θ')).real {(k:ℕ)} * (if θ' = θ0 then f k else 1))
              have hl : ∏ θ', ∑ k : Fin (s θ' + 1),
                  (ProbabilityTheory.binomial (s θ') (p θ')).real {(k:ℕ)} * (if θ' = θ0 then f k else 1)
                  = ∑ k : Fin (s θ0 + 1), (ProbabilityTheory.binomial (s θ0) (p θ0)).real {(k:ℕ)} * f k := by
                rw [Fintype.prod_eq_single θ0]
                · simp
                · intro θ' hθ'
                  simp [hθ', hBsum]
              rw [← hl, h]
              refine Finset.sum_congr rfl fun d _ => ?_
              rw [Finset.prod_mul_distrib]
              congr 1
              rw [Fintype.prod_eq_single θ0]
              · simp
              · intro θ' hθ'; simp [hθ']
            have hL : ∀ a b o a' b' o' : ℝ, 0 ≤ a → a ≤ b → 0 < o → 0 ≤ a' → a' ≤ b' → 0 < o' →
                |a/(o+b) - a'/(o'+b')| ≤ (|a - a'| + |b - b'| + |o - o'|)/o' := by
              intro a b o a' b' o' ha hab ho ha' hab' ho'
              have hD : 0 < o + b := by linarith
              have hD' : 0 < o' + b' := by linarith
              have e : a/(o+b) - a'/(o'+b') = (a/(o+b)) * ((o' + b') - (o + b)) / (o'+b') + (a - a')/(o'+b') := by
                field_simp; ring
              have hr0 : 0 ≤ a/(o+b) := by positivity
              have hr1 : a/(o+b) ≤ 1 := by rw [div_le_one hD]; linarith
              rw [e]
              refine (abs_add_le _ _).trans ?_
              rw [abs_div, abs_div, abs_of_pos hD', abs_mul, abs_of_nonneg hr0, ← add_div]
              have h1 : |o' + b' - (o + b)| ≤ |b - b'| + |o - o'| := by
                rw [show o' + b' - (o + b) = -((b - b') + (o - o')) by ring, abs_neg]; exact abs_add_le _ _
              have h2 : a / (o + b) * |o' + b' - (o + b)| ≤ |b - b'| + |o - o'| := by
                calc _ ≤ 1 * |o' + b' - (o + b)| := mul_le_mul_of_nonneg_right hr1 (abs_nonneg _)
                  _ ≤ _ := by rw [one_mul]; exact h1
              calc (a / (o + b) * |o' + b' - (o + b)| + |a - a'|) / (o' + b')
                  ≤ (|a - a'| + |b - b'| + |o - o'|) / (o' + b') := by
                    apply div_le_div_of_nonneg_right _ hD'.le; linarith
                _ ≤ _ := by
                    apply div_le_div_of_nonneg_left (by positivity) ho' (by linarith)
            have hpt : ∀ (N : ℕ) (FN : FiniteMarket Γ Θ N), 0 < N → ∀ (σ : MarketState FN) (θ : Θ) (γ : Γ)
                (c : ℝ), 0 < c →
                |finiteChoice M hM FN γ θ σ - M.sys.choice γ θ (normalized FN σ)| ≤
                  ((∑ θ', M.sys.v γ θ') * N / c + (∑ θ', M.sys.v γ θ') * c
                    + |FN.outside γ - N * M.sys.eps γ|) / (N * M.sys.eps γ) := by
              intro N FN hN σ θ γ c hc
              have hNR : (0:ℝ) < N := by exact_mod_cast hN
              have he := hM.eps_pos γ
              have ho := FN.outside_pos γ
              have hV : ∀ θ', 0 < M.sys.v γ θ' := hM.v_pos γ
              have hA0 : ∀ θ', 0 < M.sys.α γ θ' := hM.alpha_pos γ
              have hsN : ∀ θ', ((σ θ' : ℕ) : ℝ) ≤ N := by
                intro θ'
                have h1 : (σ θ' : ℕ) ≤ FN.m θ' := Nat.lt_succ_iff.1 (σ θ').2
                have h2 : FN.m θ' ≤ ∑ t, FN.m t :=
                  Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ θ')
                rw [FN.listing_sum] at h2
                exact_mod_cast h1.trans h2
              set S := ∑ θ', M.sys.v γ θ' with hS
              let p : Θ → unitInterval := fun θ' =>
                ⟨M.sys.α γ θ', ⟨(hM.alpha_pos γ θ').le, hM.alpha_le_one γ θ'⟩⟩
              obtain ⟨P, hP⟩ : ∃ P : ((θ' : Θ) → Fin ((σ θ' : ℕ) + 1)) → ℝ,
                  P = fun d => ∏ θ', (ProbabilityTheory.binomial (σ θ') (p θ')).real
                    {((d θ' : Fin _) : ℕ)} := ⟨_, rfl⟩
              have hP0 : ∀ d, 0 ≤ P d := fun d => by
                rw [hP]; exact Finset.prod_nonneg fun _ _ => measureReal_nonneg
              have hmarg' : ∀ θ' (f : ℕ → ℝ), ∑ d, P d * f (d θ') =
                  ∑ k : Fin ((σ θ' : ℕ) + 1), (ProbabilityTheory.binomial (σ θ') (p θ')).real {(k:ℕ)}
                    * f k := by
                intro θ' f; rw [hP]; exact hmarg (fun θ' => (σ θ' : ℕ)) p θ' f
              have hP1 : ∑ d, P d = 1 := by
                have := hmarg' θ (fun _ => 1)
                simp only [mul_one] at this
                rw [this]; exact hBsum _ _
              have hfc : finiteChoice M hM FN γ θ σ = ∑ d, P d * ((d θ : ℕ) * M.sys.v γ θ /
                  (FN.outside γ + ∑ θ', (d θ' : ℕ) * M.sys.v γ θ')) := by
                rw [hP]; rfl
              have hs0 : 0 ≤ ∑ θ', M.sys.α γ θ' * M.sys.v γ θ' * ((σ θ' : ℕ) : ℝ) :=
                Finset.sum_nonneg fun θ' _ => by have := hA0 θ'; have := hV θ'; positivity
              have hchoice : M.sys.choice γ θ (normalized FN σ) = M.sys.α γ θ * M.sys.v γ θ * (σ θ : ℕ)
                  / (N * M.sys.eps γ + ∑ θ', M.sys.α γ θ' * M.sys.v γ θ' * (σ θ' : ℕ)) := by
                unfold MFSystem.choice normalized
                simp only [mul_div_assoc', ← Finset.sum_div]
                rw [add_div' _ _ _ hNR.ne', div_div_div_cancel_right₀ hNR.ne']
                congr 1; ring
              have hpd : ∀ d : ((θ' : Θ) → Fin ((σ θ' : ℕ) + 1)),
                  |((d θ : ℕ) * M.sys.v γ θ / (FN.outside γ + ∑ θ', (d θ' : ℕ) * M.sys.v γ θ'))
                    - M.sys.α γ θ * M.sys.v γ θ * (σ θ : ℕ)
                      / (N * M.sys.eps γ + ∑ θ', M.sys.α γ θ' * M.sys.v γ θ' * (σ θ' : ℕ))|
                  ≤ (∑ θ', M.sys.v γ θ' / c * (((d θ' : ℕ):ℝ) - M.sys.α γ θ' * (σ θ' : ℕ))^2
                      + (S * c + |FN.outside γ - N * M.sys.eps γ|)) / (N * M.sys.eps γ) := by
                intro d
                have hz : ∀ θ', M.sys.v γ θ' * |((d θ' : ℕ):ℝ) - M.sys.α γ θ' * (σ θ' : ℕ)| * 2 ≤
                    M.sys.v γ θ' / c * (((d θ' : ℕ):ℝ) - M.sys.α γ θ' * (σ θ' : ℕ))^2
                      + M.sys.v γ θ' * c := by
                  intro θ'
                  have hv := hV θ'
                  generalize ((d θ' : ℕ):ℝ) - M.sys.α γ θ' * (σ θ' : ℕ) = z
                  have hq : 2 * |z| * c ≤ z^2 + c^2 := by nlinarith [sq_nonneg (|z| - c), sq_abs z]
                  have h2 : 2 * |z| ≤ z^2 / c + c := by
                    rw [div_add' _ _ _ hc.ne', le_div_iff₀ hc]; nlinarith
                  have := mul_le_mul_of_nonneg_left h2 hv.le
                  have e1 : M.sys.v γ θ' / c * z ^ 2 = M.sys.v γ θ' * (z^2 / c) := by ring
                  rw [e1]; nlinarith
                have hdn : ∀ θ', 0 ≤ ((d θ' : ℕ):ℝ) * M.sys.v γ θ' := fun θ' => by
                  have := hV θ'; positivity
                have hsn : ∀ θ', 0 ≤ M.sys.α γ θ' * M.sys.v γ θ' * ((σ θ' : ℕ):ℝ) := fun θ' => by
                  have := hV θ'; have := hA0 θ'; positivity
                have hab := hL (((d θ : ℕ):ℝ) * M.sys.v γ θ) (∑ θ', ((d θ' : ℕ):ℝ) * M.sys.v γ θ')
                  (FN.outside γ) (M.sys.α γ θ * M.sys.v γ θ * (σ θ : ℕ))
                  (∑ θ', M.sys.α γ θ' * M.sys.v γ θ' * ((σ θ' : ℕ):ℝ)) (N * M.sys.eps γ) (hdn θ)
                  (Finset.single_le_sum (fun θ' _ => hdn θ') (Finset.mem_univ θ)) ho (hsn θ)
                  (Finset.single_le_sum (fun θ' _ => hsn θ') (Finset.mem_univ θ)) (by positivity)
                refine hab.trans (div_le_div_of_nonneg_right ?_ (by positivity))
                have h1 : |((d θ : ℕ):ℝ) * M.sys.v γ θ - M.sys.α γ θ * M.sys.v γ θ * (σ θ : ℕ)| ≤
                    ∑ θ', M.sys.v γ θ' * |((d θ' : ℕ):ℝ) - M.sys.α γ θ' * (σ θ' : ℕ)| := by
                  rw [show ((d θ : ℕ):ℝ) * M.sys.v γ θ - M.sys.α γ θ * M.sys.v γ θ * (σ θ : ℕ)
                    = M.sys.v γ θ * (((d θ : ℕ):ℝ) - M.sys.α γ θ * (σ θ : ℕ)) by ring, abs_mul,
                    abs_of_pos (hV θ)]
                  exact Finset.single_le_sum
                    (f := fun θ' => M.sys.v γ θ' * |((d θ' : ℕ):ℝ) - M.sys.α γ θ' * (σ θ' : ℕ)|)
                    (fun θ' _ => by have := hV θ'; positivity) (Finset.mem_univ θ)
                have h2 : |∑ θ', ((d θ' : ℕ):ℝ) * M.sys.v γ θ' -
                    ∑ θ', M.sys.α γ θ' * M.sys.v γ θ' * ((σ θ' : ℕ):ℝ)| ≤
                    ∑ θ', M.sys.v γ θ' * |((d θ' : ℕ):ℝ) - M.sys.α γ θ' * (σ θ' : ℕ)| := by
                  rw [← Finset.sum_sub_distrib]
                  refine (Finset.abs_sum_le_sum_abs _ _).trans
                    (le_of_eq (Finset.sum_congr rfl fun θ' _ => ?_))
                  rw [show ((d θ' : ℕ):ℝ) * M.sys.v γ θ' - M.sys.α γ θ' * M.sys.v γ θ' * (σ θ' : ℕ)
                    = M.sys.v γ θ' * (((d θ' : ℕ):ℝ) - M.sys.α γ θ' * (σ θ' : ℕ)) by ring, abs_mul,
                    abs_of_pos (hV θ')]
                have h3 : (∑ θ', M.sys.v γ θ' * |((d θ' : ℕ):ℝ) - M.sys.α γ θ' * (σ θ' : ℕ)|) * 2 ≤
                    ∑ θ', M.sys.v γ θ' / c * (((d θ' : ℕ):ℝ) - M.sys.α γ θ' * (σ θ' : ℕ))^2 + S * c := by
                  rw [Finset.sum_mul, hS, Finset.sum_mul, ← Finset.sum_add_distrib]
                  exact Finset.sum_le_sum fun θ' _ => hz θ'
                linarith
              have hvar : ∀ θ', ∑ d, P d * (((d θ' : ℕ):ℝ) - M.sys.α γ θ' * (σ θ' : ℕ))^2 ≤ N := by
                intro θ'
                have := hmarg' θ' (fun n => ((n:ℝ) - M.sys.α γ θ' * (σ θ' : ℕ))^2)
                beta_reduce at this
                rw [this]
                exact (hBvar (σ θ') (p θ')).trans (hsN θ')
              rw [hfc, hchoice]
              generalize hg : (fun d : ((θ' : Θ) → Fin ((σ θ' : ℕ) + 1)) => ((d θ : ℕ) * M.sys.v γ θ /
                  (FN.outside γ + ∑ θ', (d θ' : ℕ) * M.sys.v γ θ'))) = g at hpd
              have hg' : ∀ d : ((θ' : Θ) → Fin ((σ θ' : ℕ) + 1)), ((d θ : ℕ) * M.sys.v γ θ /
                  (FN.outside γ + ∑ θ', (d θ' : ℕ) * M.sys.v γ θ')) = g d := fun d => by rw [← hg]
              simp only [hg']
              generalize M.sys.α γ θ * M.sys.v γ θ * (σ θ : ℕ)
                  / (N * M.sys.eps γ + ∑ θ', M.sys.α γ θ' * M.sys.v γ θ' * (σ θ' : ℕ)) = h at hpd ⊢
              have hsub : ∑ d, P d * g d - h = ∑ d, P d * (g d - h) := by
                simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hP1, one_mul]
              rw [hsub]
              have hNe : 0 < (N:ℝ) * M.sys.eps γ := by positivity
              calc _ ≤ ∑ d, P d * |g d - h| := (Finset.abs_sum_le_sum_abs _ _).trans
                    (le_of_eq (Finset.sum_congr rfl fun d _ => by rw [abs_mul, abs_of_nonneg (hP0 d)]))
                _ ≤ ∑ d, P d * ((∑ θ', M.sys.v γ θ' / c * (((d θ' : ℕ):ℝ) - M.sys.α γ θ' * (σ θ' : ℕ))^2
                      + (S * c + |FN.outside γ - N * M.sys.eps γ|)) / (N * M.sys.eps γ)) :=
                    Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (by rw [← hg' d]; exact hpd d) (hP0 d)
                _ = (∑ θ', M.sys.v γ θ' / c * ∑ d, P d * (((d θ' : ℕ):ℝ) - M.sys.α γ θ' * (σ θ' : ℕ))^2
                      + (S * c + |FN.outside γ - N * M.sys.eps γ|)) / (N * M.sys.eps γ) := by
                    rw [eq_div_iff hNe.ne', Finset.sum_mul]
                    have e1 : ∀ d, P d * ((∑ θ', M.sys.v γ θ' / c *
                        (((d θ' : ℕ):ℝ) - M.sys.α γ θ' * (σ θ' : ℕ))^2
                        + (S * c + |FN.outside γ - N * M.sys.eps γ|)) / (N * M.sys.eps γ)) *
                        (N * M.sys.eps γ) = P d * (∑ θ', M.sys.v γ θ' / c *
                        (((d θ' : ℕ):ℝ) - M.sys.α γ θ' * (σ θ' : ℕ))^2)
                        + P d * (S * c + |FN.outside γ - N * M.sys.eps γ|) := fun d => by
                      field_simp
                    simp only [e1]
                    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hP1, one_mul]
                    congr 1
                    simp only [Finset.mul_sum]
                    rw [Finset.sum_comm]
                    exact Finset.sum_congr rfl fun θ' _ => Finset.sum_congr rfl fun d _ => by ring
                _ ≤ _ := by
                    apply div_le_div_of_nonneg_right _ hNe.le
                    have h1 : ∑ θ', M.sys.v γ θ' / c *
                        ∑ d, P d * (((d θ' : ℕ):ℝ) - M.sys.α γ θ' * (σ θ' : ℕ))^2
                        ≤ ∑ θ', M.sys.v γ θ' / c * N :=
                      Finset.sum_le_sum fun θ' _ => mul_le_mul_of_nonneg_left (hvar θ')
                        (by have := hV θ'; positivity)
                    have h2 : ∑ θ', M.sys.v γ θ' / c * (N:ℝ) = S * N / c := by
                      rw [← Finset.sum_mul, ← Finset.sum_div]; ring
                    linarith
            have key : ∀ γ, ∀ η > 0, ∀ᶠ N in atTop, ∀ (σ : MarketState (F N)) θ,
                |finiteChoice M hM (F N) γ θ σ - M.sys.choice γ θ (normalized (F N) σ)| ≤ η := by
              intro γ η hη
              set S := ∑ θ', M.sys.v γ θ' with hS
              have hS0 : 0 ≤ S := Finset.sum_nonneg (fun θ' _ => (hM.v_pos γ θ').le)
              have he := hM.eps_pos γ
              set δ := η * M.sys.eps γ / (3 * (S + 1)) with hδ
              have hδpos : 0 < δ := by positivity
              have hA : ∀ᶠ N in atTop, |(F N).outside γ / N - M.sys.eps γ| ≤ η * M.sys.eps γ / 3 := by
                have := Metric.tendsto_nhds.1 (heps γ) _ (by positivity : 0 < η * M.sys.eps γ / 3)
                filter_upwards [this] with N hN
                exact (Real.dist_eq _ _ ▸ hN).le
              have hB : ∀ᶠ N : ℕ in atTop, 3 * S / (δ * M.sys.eps γ * η) + 1 ≤ (N:ℝ) := by
                obtain ⟨n, hn⟩ := exists_nat_ge (3 * S / (δ * M.sys.eps γ * η) + 1)
                filter_upwards [eventually_ge_atTop n] with N hN
                exact hn.trans (by exact_mod_cast hN)
              filter_upwards [hA, hB] with N hNA hNB
              intro σ θ
              have h30 : 0 ≤ 3 * S / (δ * M.sys.eps γ * η) := by positivity
              have hN : (0:ℝ) < N := by linarith
              have hN' : 0 < N := by exact_mod_cast hN
              refine (hpt N (F N) hN' σ θ γ (δ * N) (by positivity)).trans ?_
              have h1 : S * N / (δ * N) = S / δ := by field_simp
              have h2 : |(F N).outside γ - N * M.sys.eps γ| = N * |(F N).outside γ / N - M.sys.eps γ| := by
                rw [← abs_of_pos hN, ← abs_mul, abs_of_pos hN]
                congr 1
                field_simp
              rw [h1, h2, div_le_iff₀ (by positivity)]
              have h3 : S / δ ≤ η * M.sys.eps γ / 3 * N := by
                rw [div_le_iff₀ hδpos]
                have h4 : 3 * S / (δ * M.sys.eps γ * η) ≤ N := by linarith
                rw [div_le_iff₀ (by positivity)] at h4
                nlinarith
              have h5 : S * δ ≤ η * M.sys.eps γ / 3 := by
                rw [hδ, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
                have : 0 ≤ η * M.sys.eps γ := by positivity
                nlinarith
              have h6 : S * (δ * N) ≤ η * M.sys.eps γ / 3 * N := by
                rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h5 hN.le
              have h7 : N * |(F N).outside γ / N - M.sys.eps γ| ≤ N * (η * M.sys.eps γ / 3) :=
                mul_le_mul_of_nonneg_left hNA hN.le
              nlinarith
            have hch : ∀ N (σ : MarketState (F N)) γ θ, |M.sys.choice γ θ (normalized (F N) σ)| ≤ 1 := by
              intro N σ γ θ
              have hy : ∀ θ', 0 ≤ normalized (F N) σ θ' := fun θ' => by unfold normalized; positivity
              have ht : ∀ θ', 0 ≤ M.sys.α γ θ' * M.sys.v γ θ' * normalized (F N) σ θ' := fun θ' =>
                mul_nonneg (mul_nonneg (hM.alpha_pos γ θ').le (hM.v_pos γ θ').le) (hy θ')
              have hsum := Finset.single_le_sum (fun θ' _ => ht θ') (Finset.mem_univ θ)
              have he := hM.eps_pos γ
              have htθ := ht θ
              unfold MFSystem.choice
              rw [abs_of_nonneg (div_nonneg (ht θ) (by linarith)), div_le_one (by linarith)]
              linarith
            set K : ℝ := ∑ γ, (lam * M.sys.φ γ + 2) with hK
            have hK0 : 0 ≤ K := Finset.sum_nonneg (fun γ _ => by have := hM.phi_pos γ; positivity)
            set η := ε / (K + 1) with hη
            have hηpos : 0 < η := by positivity
            have h1 : ∀ᶠ N in atTop, ∀ γ, ∀ (σ : MarketState (F N)) θ,
                |finiteChoice M hM (F N) γ θ σ - M.sys.choice γ θ (normalized (F N) σ)| ≤ η :=
              Filter.eventually_all.2 (fun γ => key γ η hηpos)
            have h2 : ∀ᶠ N in atTop, ∀ γ, |(F N).arrival γ / N - lam * M.sys.φ γ| ≤ min η 1 :=
              Filter.eventually_all.2 (fun γ => by
                have := Metric.tendsto_nhds.1 (harrival γ) (min η 1) (lt_min hηpos one_pos)
                filter_upwards [this] with N hN
                exact (Real.dist_eq _ _ ▸ hN).le)
            filter_upwards [h1, h2] with N hN1 hN2
            intro σ θ
            have hdec : (∑ γ, (F N).arrival γ * finiteChoice M hM (F N) γ θ σ) / N -
                  lam * ∑ γ, M.sys.φ γ * M.sys.choice γ θ (normalized (F N) σ)
                = ∑ γ, ((F N).arrival γ / N * (finiteChoice M hM (F N) γ θ σ
                      - M.sys.choice γ θ (normalized (F N) σ))
                    + ((F N).arrival γ / N - lam * M.sys.φ γ) * M.sys.choice γ θ (normalized (F N) σ)) := by
              rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl (fun γ _ => by ring)
            rw [hdec]
            calc _ ≤ ∑ γ, |(F N).arrival γ / N * (finiteChoice M hM (F N) γ θ σ
                      - M.sys.choice γ θ (normalized (F N) σ))
                    + ((F N).arrival γ / N - lam * M.sys.φ γ) * M.sys.choice γ θ (normalized (F N) σ)| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ γ, (lam * M.sys.φ γ + 2) * η := Finset.sum_le_sum (fun γ _ => ?_)
              _ = K * η := by rw [Finset.sum_mul]
              _ ≤ ε := by
                rw [hη, mul_div_assoc', div_le_iff₀ (by positivity)]
                nlinarith
            have ha0 : 0 ≤ (F N).arrival γ / N := div_nonneg ((F N).arrival_pos γ).le (Nat.cast_nonneg _)
            have hb := hN2 γ
            have hb1 : |(F N).arrival γ / N - lam * M.sys.φ γ| ≤ η := hb.trans (min_le_left _ _)
            have hb2 : |(F N).arrival γ / N - lam * M.sys.φ γ| ≤ 1 := hb.trans (min_le_right _ _)
            have ha1 : (F N).arrival γ / N ≤ lam * M.sys.φ γ + 1 := by
              have := (abs_le.1 hb2).2; linarith
            have hc := hch N σ γ θ
            have hf := hN1 γ σ θ
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_mul, abs_of_nonneg ha0]
            have := mul_le_mul ha1 hf (abs_nonneg _) (by linarith)
            have := mul_le_mul hb1 hc (abs_nonneg _) hηpos.le
            nlinarith
          have C4 : ∃ L : ℝ, 0 ≤ L ∧ ∀ y z : Θ → ℝ, (∀ θ, 0 ≤ y θ) → (∀ θ, 0 ≤ z θ) → ∀ θ,
            |drift M.sys lam tau y θ - drift M.sys lam tau z θ| ≤ L * ∑ θ', |y θ' - z θ'| := by
            have key : ∀ a b A B e : ℝ, 0 < e → 0 ≤ A → 0 ≤ B → 0 ≤ b → b ≤ B →
                |a / (e + A) - b / (e + B)| ≤ (|a - b| + |A - B|) / e := by
              intro a b A B e he hA hB hb hbB
              have h1 : 0 < e + A := by linarith
              have h2 : 0 < e + B := by linarith
              rw [div_sub_div _ _ h1.ne' h2.ne', abs_div, abs_of_pos (mul_pos h1 h2),
                div_le_div_iff₀ (mul_pos h1 h2) he]
              have hid : a * (e + B) - (e + A) * b = (a - b) * (e + B) + b * (B - A) := by ring
              rw [hid]
              have t1 : |(a - b) * (e + B) + b * (B - A)| ≤ |a - b| * (e + B) + b * |A - B| := by
                calc _ ≤ |(a - b) * (e + B)| + |b * (B - A)| := abs_add_le _ _
                  _ = _ := by rw [abs_mul, abs_mul, abs_of_pos h2, abs_of_nonneg hb, abs_sub_comm B A]
              have p1 := abs_nonneg (a - b)
              have p2 := abs_nonneg (A - B)
              have q1 : |a - b| * (e + B) * e ≤ |a - b| * ((e + A) * (e + B)) := by
                have : (e + B) * e ≤ (e + A) * (e + B) := by nlinarith
                nlinarith
              have q2 : b * |A - B| * e ≤ |A - B| * ((e + A) * (e + B)) := by
                have : b * e ≤ (e + A) * (e + B) := by nlinarith
                nlinarith
              have t2 := mul_le_mul_of_nonneg_right t1 he.le
              nlinarith
            obtain ⟨_, _, _, _, hα, _, _, _, hv, _, he, _⟩ := hM
            set S := M.sys with hS
            refine ⟨∑ θ, |tau * S.ν θ| + ∑ γ, |lam| * |S.φ γ| *
                (2 * (∑ θ, S.α γ θ * S.v γ θ) / S.eps γ), ?_, ?_⟩
            · have : ∀ γ, 0 ≤ ∑ θ, S.α γ θ * S.v γ θ := fun γ =>
                Finset.sum_nonneg fun θ _ => (mul_pos (hα γ θ) (hv γ θ)).le
              exact add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
                (Finset.sum_nonneg fun γ _ => mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
                  (div_nonneg (mul_nonneg zero_le_two (this γ)) (he γ).le))
            intro y z hy hz θ
            set D := ∑ θ', |y θ' - z θ'| with hD
            have hD0 : 0 ≤ D := Finset.sum_nonneg fun _ _ => abs_nonneg _
            have hyz : |y θ - z θ| ≤ D :=
              Finset.single_le_sum (f := fun θ' => |y θ' - z θ'|) (fun _ _ => abs_nonneg _)
                (Finset.mem_univ θ)
            have hch : ∀ γ, |S.choice γ θ y - S.choice γ θ z| ≤
                2 * (∑ θ, S.α γ θ * S.v γ θ) / S.eps γ * D := by
              intro γ
              have hc : ∀ θ', 0 ≤ S.α γ θ' * S.v γ θ' := fun θ' => (mul_pos (hα γ θ') (hv γ θ')).le
              set C := ∑ θ, S.α γ θ * S.v γ θ with hC
              have hcC : S.α γ θ * S.v γ θ ≤ C :=
                Finset.single_le_sum (f := fun θ' => S.α γ θ' * S.v γ θ') (fun θ' _ => hc θ')
                  (Finset.mem_univ θ)
              unfold MFSystem.choice
              refine (key _ _ _ _ _ (he γ)
                (Finset.sum_nonneg fun θ' _ => mul_nonneg (hc θ') (hy θ'))
                (Finset.sum_nonneg fun θ' _ => mul_nonneg (hc θ') (hz θ'))
                (mul_nonneg (hc θ) (hz θ))
                (Finset.single_le_sum (f := fun θ' => S.α γ θ' * S.v γ θ' * z θ')
                  (fun θ' _ => mul_nonneg (hc θ') (hz θ')) (Finset.mem_univ θ))).trans ?_
              rw [div_mul_eq_mul_div]
              apply div_le_div_of_nonneg_right _ (he γ).le
              have e1 : |S.α γ θ * S.v γ θ * y θ - S.α γ θ * S.v γ θ * z θ| ≤ C * D := by
                rw [← mul_sub, abs_mul, abs_of_nonneg (hc θ)]
                exact mul_le_mul hcC hyz (abs_nonneg _) ((hc θ).trans hcC)
              have e2 : |∑ θ', S.α γ θ' * S.v γ θ' * y θ' - ∑ θ', S.α γ θ' * S.v γ θ' * z θ'| ≤ C * D := by
                rw [← Finset.sum_sub_distrib]
                refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
                rw [hC, Finset.sum_mul]
                refine Finset.sum_le_sum fun θ' _ => ?_
                rw [← mul_sub, abs_mul, abs_of_nonneg (hc θ')]
                exact mul_le_mul_of_nonneg_left
                  (Finset.single_le_sum (f := fun θ' => |y θ' - z θ'|) (fun _ _ => abs_nonneg _)
                    (Finset.mem_univ θ')) (hc θ')
              linarith
            have hsplit : drift S lam tau y θ - drift S lam tau z θ =
                (z θ - y θ) * (tau * S.ν θ) - lam * ∑ γ, S.φ γ * (S.choice γ θ y - S.choice γ θ z) := by
              simp only [drift, mul_sub, Finset.sum_sub_distrib]; ring
            rw [hsplit]
            refine (abs_sub _ _).trans ?_
            have f1 : |(z θ - y θ) * (tau * S.ν θ)| ≤ (∑ θ, |tau * S.ν θ|) * D := by
              rw [abs_mul, abs_sub_comm, mul_comm]
              exact mul_le_mul
                (Finset.single_le_sum (f := fun θ => |tau * S.ν θ|) (fun _ _ => abs_nonneg _)
                  (Finset.mem_univ θ)) hyz (abs_nonneg _)
                (Finset.sum_nonneg fun _ _ => abs_nonneg _)
            have f2 : |lam * ∑ γ, S.φ γ * (S.choice γ θ y - S.choice γ θ z)| ≤
                (∑ γ, |lam| * |S.φ γ| * (2 * (∑ θ, S.α γ θ * S.v γ θ) / S.eps γ)) * D := by
              rw [abs_mul, Finset.sum_mul]
              refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)).trans ?_
              rw [Finset.mul_sum]
              refine Finset.sum_le_sum fun γ _ => ?_
              rw [abs_mul, mul_assoc |lam|, mul_assoc |lam|, mul_assoc |S.φ γ|]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (hch γ) (abs_nonneg _)) (abs_nonneg _)
            rw [add_mul]
            linarith
          have C5 : ∀ T : ℝ, ∃ K : ℝ, 0 ≤ K ∧ ∀ t h : ℝ, 0 ≤ t → 0 ≤ h → t + h ≤ T → ∀ θ,
            |s (t + h) θ - s t θ| ≤ K * h ∧
            |s (t + h) θ - s t θ - h * drift M.sys lam tau (s (t + h)) θ| ≤ K * h ^ 2 := by
            intro T
            have hC4 : ∃ L : ℝ, 0 ≤ L ∧ ∀ y z : Θ → ℝ, (∀ θ, 0 ≤ y θ) → (∀ θ, 0 ≤ z θ) → ∀ θ,
                |drift M.sys lam tau y θ - drift M.sys lam tau z θ| ≤ L * ∑ θ', |y θ' - z θ'| := by
              have key : ∀ a b A B e : ℝ, 0 < e → 0 ≤ A → 0 ≤ B → 0 ≤ b → b ≤ B →
                  |a / (e + A) - b / (e + B)| ≤ (|a - b| + |A - B|) / e := by
                intro a b A B e he hA hB hb hbB
                have h1 : 0 < e + A := by linarith
                have h2 : 0 < e + B := by linarith
                rw [div_sub_div _ _ h1.ne' h2.ne', abs_div, abs_of_pos (mul_pos h1 h2),
                  div_le_div_iff₀ (mul_pos h1 h2) he]
                have hid : a * (e + B) - (e + A) * b = (a - b) * (e + B) + b * (B - A) := by ring
                rw [hid]
                have t1 : |(a - b) * (e + B) + b * (B - A)| ≤ |a - b| * (e + B) + b * |A - B| := by
                  calc _ ≤ |(a - b) * (e + B)| + |b * (B - A)| := abs_add_le _ _
                    _ = _ := by rw [abs_mul, abs_mul, abs_of_pos h2, abs_of_nonneg hb, abs_sub_comm B A]
                have p1 := abs_nonneg (a - b)
                have p2 := abs_nonneg (A - B)
                have q1 : |a - b| * (e + B) * e ≤ |a - b| * ((e + A) * (e + B)) := by
                  have : (e + B) * e ≤ (e + A) * (e + B) := by nlinarith
                  nlinarith
                have q2 : b * |A - B| * e ≤ |A - B| * ((e + A) * (e + B)) := by
                  have : b * e ≤ (e + A) * (e + B) := by nlinarith
                  nlinarith
                have t2 := mul_le_mul_of_nonneg_right t1 he.le
                nlinarith
              obtain ⟨_, _, _, _, hα, _, _, _, hv, _, he, _⟩ := hM
              set S := M.sys with hS
              refine ⟨∑ θ, |tau * S.ν θ| + ∑ γ, |lam| * |S.φ γ| *
                  (2 * (∑ θ, S.α γ θ * S.v γ θ) / S.eps γ), ?_, ?_⟩
              · have : ∀ γ, 0 ≤ ∑ θ, S.α γ θ * S.v γ θ := fun γ =>
                  Finset.sum_nonneg fun θ _ => (mul_pos (hα γ θ) (hv γ θ)).le
                exact add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
                  (Finset.sum_nonneg fun γ _ => mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
                    (div_nonneg (mul_nonneg zero_le_two (this γ)) (he γ).le))
              intro y z hy hz θ
              set D := ∑ θ', |y θ' - z θ'| with hD
              have hD0 : 0 ≤ D := Finset.sum_nonneg fun _ _ => abs_nonneg _
              have hyz : |y θ - z θ| ≤ D :=
                Finset.single_le_sum (f := fun θ' => |y θ' - z θ'|) (fun _ _ => abs_nonneg _)
                  (Finset.mem_univ θ)
              have hch : ∀ γ, |S.choice γ θ y - S.choice γ θ z| ≤
                  2 * (∑ θ, S.α γ θ * S.v γ θ) / S.eps γ * D := by
                intro γ
                have hc : ∀ θ', 0 ≤ S.α γ θ' * S.v γ θ' := fun θ' => (mul_pos (hα γ θ') (hv γ θ')).le
                set C := ∑ θ, S.α γ θ * S.v γ θ with hC
                have hcC : S.α γ θ * S.v γ θ ≤ C :=
                  Finset.single_le_sum (f := fun θ' => S.α γ θ' * S.v γ θ') (fun θ' _ => hc θ')
                    (Finset.mem_univ θ)
                unfold MFSystem.choice
                refine (key _ _ _ _ _ (he γ)
                  (Finset.sum_nonneg fun θ' _ => mul_nonneg (hc θ') (hy θ'))
                  (Finset.sum_nonneg fun θ' _ => mul_nonneg (hc θ') (hz θ'))
                  (mul_nonneg (hc θ) (hz θ))
                  (Finset.single_le_sum (f := fun θ' => S.α γ θ' * S.v γ θ' * z θ')
                    (fun θ' _ => mul_nonneg (hc θ') (hz θ')) (Finset.mem_univ θ))).trans ?_
                rw [div_mul_eq_mul_div]
                apply div_le_div_of_nonneg_right _ (he γ).le
                have e1 : |S.α γ θ * S.v γ θ * y θ - S.α γ θ * S.v γ θ * z θ| ≤ C * D := by
                  rw [← mul_sub, abs_mul, abs_of_nonneg (hc θ)]
                  exact mul_le_mul hcC hyz (abs_nonneg _) ((hc θ).trans hcC)
                have e2 : |∑ θ', S.α γ θ' * S.v γ θ' * y θ' - ∑ θ', S.α γ θ' * S.v γ θ' * z θ'| ≤ C * D := by
                  rw [← Finset.sum_sub_distrib]
                  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
                  rw [hC, Finset.sum_mul]
                  refine Finset.sum_le_sum fun θ' _ => ?_
                  rw [← mul_sub, abs_mul, abs_of_nonneg (hc θ')]
                  exact mul_le_mul_of_nonneg_left
                    (Finset.single_le_sum (f := fun θ' => |y θ' - z θ'|) (fun _ _ => abs_nonneg _)
                      (Finset.mem_univ θ')) (hc θ')
                linarith
              have hsplit : drift S lam tau y θ - drift S lam tau z θ =
                  (z θ - y θ) * (tau * S.ν θ) - lam * ∑ γ, S.φ γ * (S.choice γ θ y - S.choice γ θ z) := by
                simp only [drift, mul_sub, Finset.sum_sub_distrib]; ring
              rw [hsplit]
              refine (abs_sub _ _).trans ?_
              have f1 : |(z θ - y θ) * (tau * S.ν θ)| ≤ (∑ θ, |tau * S.ν θ|) * D := by
                rw [abs_mul, abs_sub_comm, mul_comm]
                exact mul_le_mul
                  (Finset.single_le_sum (f := fun θ => |tau * S.ν θ|) (fun _ _ => abs_nonneg _)
                    (Finset.mem_univ θ)) hyz (abs_nonneg _)
                  (Finset.sum_nonneg fun _ _ => abs_nonneg _)
              have f2 : |lam * ∑ γ, S.φ γ * (S.choice γ θ y - S.choice γ θ z)| ≤
                  (∑ γ, |lam| * |S.φ γ| * (2 * (∑ θ, S.α γ θ * S.v γ θ) / S.eps γ)) * D := by
                rw [abs_mul, Finset.sum_mul]
                refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)).trans ?_
                rw [Finset.mul_sum]
                refine Finset.sum_le_sum fun γ _ => ?_
                rw [abs_mul, mul_assoc |lam|, mul_assoc |lam|, mul_assoc |S.φ γ|]
                exact mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left (hch γ) (abs_nonneg _)) (abs_nonneg _)
              rw [add_mul]
              linarith
            obtain ⟨L, hL0, hL⟩ := hC4
            obtain ⟨hSin, hder⟩ := hs
            obtain ⟨hρ, _, hφ, _, hα, _, _, _, hv, _, he, _⟩ := hM
            set S := M.sys with hS
            set D := ∑ θ, S.ρ θ * |tau * S.ν θ| + |lam| * ∑ γ, |S.φ γ| with hDdef
            have hD0 : 0 ≤ D := add_nonneg
              (Finset.sum_nonneg fun θ _ => mul_nonneg (hρ θ).le (abs_nonneg _))
              (mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _))
            have hbound : ∀ y, S.InS y → ∀ θ, |drift S lam tau y θ| ≤ D := by
              intro y hy θ
              have hch : ∀ γ, |S.choice γ θ y| ≤ 1 := by
                intro γ
                have hc : ∀ θ', 0 ≤ S.α γ θ' * S.v γ θ' * y θ' := fun θ' =>
                  mul_nonneg (mul_pos (hα γ θ') (hv γ θ')).le (hy θ').1
                have hA := Finset.single_le_sum (f := fun θ' => S.α γ θ' * S.v γ θ' * y θ')
                  (fun θ' _ => hc θ') (Finset.mem_univ θ)
                unfold MFSystem.choice
                rw [abs_div, abs_of_nonneg (hc θ), abs_of_pos (by have := he γ; linarith [hc θ]),
                  div_le_one (by have := he γ; linarith [hc θ])]
                have := he γ
                linarith
              have t1 : |(S.ρ θ - y θ) * (tau * S.ν θ)| ≤ ∑ θ, S.ρ θ * |tau * S.ν θ| := by
                rw [abs_mul]
                refine le_trans ?_ (Finset.single_le_sum (f := fun θ => S.ρ θ * |tau * S.ν θ|)
                  (fun θ _ => mul_nonneg (hρ θ).le (abs_nonneg _)) (Finset.mem_univ θ))
                refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
                rw [abs_le]; constructor <;> linarith [(hy θ).1, (hy θ).2, hρ θ]
              have t2 : |lam * ∑ γ, S.φ γ * S.choice γ θ y| ≤ |lam| * ∑ γ, |S.φ γ| := by
                rw [abs_mul]
                refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
                  (Finset.sum_le_sum fun γ _ => ?_)) (abs_nonneg _)
                rw [abs_mul]
                exact mul_le_of_le_one_right (abs_nonneg _) (hch γ)
              unfold drift
              exact (abs_sub _ _).trans (by rw [hDdef]; linarith)
            have hmv1 : ∀ a b, 0 ≤ a → a ≤ b → ∀ θ, |s b θ - s a θ| ≤ D * (b - a) := by
              intro a b ha hab θ
              have := norm_image_sub_le_of_norm_deriv_right_le_segment
                (f := fun u => s u θ) (f' := fun u => drift S lam tau (s u) θ) (C := D)
                (fun x hx => (hder θ x (ha.trans hx.1)).continuousWithinAt.mono
                  (fun u hu => ha.trans hu.1))
                (fun x hx => (hder θ x (ha.trans hx.1)).mono (Set.Ici_subset_Ici.2 (ha.trans hx.1)))
                (fun x hx => by rw [Real.norm_eq_abs]; exact hbound _ (hSin x (ha.trans hx.1)) θ)
                b ⟨hab, le_rfl⟩
              simpa [Real.norm_eq_abs] using this
            refine ⟨max D (L * Fintype.card Θ * D), le_max_of_le_left hD0, ?_⟩
            intro t h ht hh _ θ
            have hK1 : D ≤ max D (L * Fintype.card Θ * D) := le_max_left _ _
            have hK2 : L * Fintype.card Θ * D ≤ max D (L * Fintype.card Θ * D) := le_max_right _ _
            constructor
            · have := hmv1 t (t + h) ht (by linarith) θ
              rw [add_sub_cancel_left] at this
              exact this.trans (mul_le_mul_of_nonneg_right hK1 hh)
            · set d := drift S lam tau (s (t + h)) θ with hd
              have hb2 : ∀ x ∈ Set.Ico t (t + h),
                  ‖drift S lam tau (s x) θ - d‖ ≤ L * (Fintype.card Θ * (D * h)) := by
                intro x hx
                rw [Real.norm_eq_abs, hd]
                have hx0 : 0 ≤ x := ht.trans hx.1
                refine (hL _ _ (fun θ' => (hSin x hx0 θ').1)
                  (fun θ' => (hSin (t + h) (by linarith) θ').1) θ).trans ?_
                refine mul_le_mul_of_nonneg_left ?_ hL0
                calc ∑ θ', |s x θ' - s (t + h) θ'| ≤ ∑ _θ' : Θ, D * h := by
                      refine Finset.sum_le_sum fun θ' _ => ?_
                      rw [abs_sub_comm]
                      refine (hmv1 x (t + h) hx0 hx.2.le θ').trans ?_
                      exact mul_le_mul_of_nonneg_left (by linarith [hx.1]) hD0
                  _ = Fintype.card Θ * (D * h) := by
                      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              have := norm_image_sub_le_of_norm_deriv_right_le_segment
                (f := fun u => s u θ - u * d) (f' := fun u => drift S lam tau (s u) θ - d)
                (fun x hx => ((hder θ x (ht.trans hx.1)).continuousWithinAt.mono
                  (fun u hu => ht.trans hu.1)).sub (continuousWithinAt_id.mul continuousWithinAt_const))
                (fun x hx => by
                  have h1 := ((hder θ x (ht.trans hx.1)).mono
                    (Set.Ici_subset_Ici.2 (ht.trans hx.1))).sub
                    ((hasDerivWithinAt_id x (Set.Ici x)).mul_const d)
                  convert h1 using 1
                  · funext u; simp
                  · ring)
                hb2 (t + h) ⟨by linarith, le_rfl⟩
              rw [Real.norm_eq_abs] at this
              have e : s (t + h) θ - (t + h) * d - (s t θ - t * d) = s (t + h) θ - s t θ - h * d := by ring
              rw [e, add_sub_cancel_left] at this
              refine this.trans ?_
              have : L * (Fintype.card Θ * (D * h)) * h = (L * Fintype.card Θ * D) * h ^ 2 := by ring
              rw [this]
              exact mul_le_mul_of_nonneg_right hK2 (sq_nonneg h)
          classical
          have gψup : ∀ r₀ a b : ℝ, (max (b - r₀) 0) ^ 2 ≤
              (max (a - r₀) 0) ^ 2 + 2 * max (a - r₀) 0 * (b - a) + (b - a) ^ 2 := by
            intro r₀ a b
            rcases le_total r₀ a with h1 | h1 <;> rcases le_total r₀ b with h2 | h2
            · rw [max_eq_left (show (0:ℝ) ≤ a - r₀ by linarith),
                max_eq_left (show (0:ℝ) ≤ b - r₀ by linarith)]
              nlinarith [sq_nonneg (b - a), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]
            · rw [max_eq_left (show (0:ℝ) ≤ a - r₀ by linarith),
                max_eq_right (show b - r₀ ≤ 0 by linarith)]
              nlinarith [sq_nonneg (b - a), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]
            · rw [max_eq_right (show a - r₀ ≤ 0 by linarith),
                max_eq_left (show (0:ℝ) ≤ b - r₀ by linarith)]
              nlinarith [sq_nonneg (b - a), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]
            · rw [max_eq_right (show a - r₀ ≤ 0 by linarith),
                max_eq_right (show b - r₀ ≤ 0 by linarith)]
              nlinarith [sq_nonneg (b - a), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]
          have gψconv : ∀ r₀ a b : ℝ, (max (a - r₀) 0) ^ 2 + 2 * max (a - r₀) 0 * (b - a) ≤
              (max (b - r₀) 0) ^ 2 := by
            intro r₀ a b
            rcases le_total r₀ a with h1 | h1 <;> rcases le_total r₀ b with h2 | h2
            · rw [max_eq_left (show (0:ℝ) ≤ a - r₀ by linarith),
                max_eq_left (show (0:ℝ) ≤ b - r₀ by linarith)]
              nlinarith [sq_nonneg (b - a), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]
            · rw [max_eq_left (show (0:ℝ) ≤ a - r₀ by linarith),
                max_eq_right (show b - r₀ ≤ 0 by linarith)]
              nlinarith [sq_nonneg (b - a), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]
            · rw [max_eq_right (show a - r₀ ≤ 0 by linarith),
                max_eq_left (show (0:ℝ) ≤ b - r₀ by linarith)]
              nlinarith [sq_nonneg (b - a), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]
            · rw [max_eq_right (show a - r₀ ≤ 0 by linarith),
                max_eq_right (show b - r₀ ≤ 0 by linarith)]
              nlinarith [sq_nonneg (b - a), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]
          have gΔ : ∀ x w' c d : ℝ, 0 < w' → w' ≤ 1 → x ≤ 1 → |c| ≤ x → |d| ≤ 1 →
              (w' * (2 * c * d + c ^ 2)) ^ 2 ≤ 9 * x ^ 2 := by
            intro x w' c d hw'0 hw'1 hx1 hc hd
            have h1 : |2 * c * d + c ^ 2| ≤ 3 * x := by
              have h2 : |c * d| ≤ x := by
                rw [abs_mul]; nlinarith [abs_nonneg c, abs_nonneg d]
              have h3 : |c ^ 2| ≤ x := by
                rw [abs_pow]; nlinarith [abs_nonneg c]
              calc |2 * c * d + c ^ 2| ≤ |2 * c * d| + |c ^ 2| := abs_add_le _ _
                _ = 2 * |c * d| + |c ^ 2| := by rw [mul_assoc, abs_mul, abs_two]
                _ ≤ 3 * x := by linarith
            have h4 : |w' * (2 * c * d + c ^ 2)| ≤ 3 * x := by
              rw [abs_mul, abs_of_pos hw'0]
              calc w' * |2 * c * d + c ^ 2| ≤ 1 * |2 * c * d + c ^ 2| :=
                    mul_le_mul_of_nonneg_right hw'1 (abs_nonneg _)
                _ ≤ 3 * x := by linarith
            calc (w' * (2 * c * d + c ^ 2)) ^ 2 = |w' * (2 * c * d + c ^ 2)| ^ 2 := (sq_abs _).symm
              _ ≤ (3 * x) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h4 2
              _ = 9 * x ^ 2 := by ring
          obtain ⟨L, hL0, hL⟩ := C4
          set T : ℝ := u + 1 with hT
          have hT0 : 0 < T := by linarith
          obtain ⟨K5, hK50, hK5⟩ := C5 T
          set nΘ : ℝ := (Fintype.card Θ : ℝ) with hnΘ
          have hnΘ0 : 0 ≤ nΘ := by positivity
          set A : ℝ := 2 * L * nΘ with hA
          have hA0 : 0 ≤ A := by positivity
          set c0 : ℝ := Real.exp (-(A * T)) with hc0def
          have hc0 : 0 < c0 := Real.exp_pos _
          have hc01 : c0 ≤ 1 := by
            rw [hc0def, Real.exp_le_one_iff]; have := mul_nonneg hA0 hT0.le; linarith
          set r₀ : ℝ := c0 * δ ^ 2 / 4 with hr₀
          have hr₀0 : 0 < r₀ := by positivity
          set κ : ℝ := c0 * δ ^ 2 / (4 * T) with hκdef
          have hκ : 0 < κ := by positivity
          set a : ℝ := (c0 * δ ^ 2 / 2) ^ 2 with ha
          have ha0 : 0 < a := by positivity
          set Rr : ℝ := tau * ∑ θ, M.sys.ν θ + lam + 1 with hRr
          have hνs : ∀ θ, M.sys.ν θ ≤ ∑ θ, M.sys.ν θ := fun θ =>
            Finset.single_le_sum (f := fun θ => M.sys.ν θ) (fun θ _ => (hM.nu_pos θ).le) (Finset.mem_univ θ)
          have hνs0 : 0 ≤ ∑ θ, M.sys.ν θ := Finset.sum_nonneg (fun θ _ => (hM.nu_pos θ).le)
          have hRr0 : 0 ≤ Rr := by have := mul_nonneg htau.le hνs0; linarith
          set ε₁ : ℝ := min 1 (κ / (4 * (nΘ + 1))) with hε₁
          have hε₁0 : 0 < ε₁ := lt_min one_pos (by positivity)
          have hε₁1 : ε₁ ≤ 1 := min_le_left _ _
          have hε₁κ : 2 * nΘ * ε₁ ≤ κ / 2 := by
            have h1 : ε₁ ≤ κ / (4 * (nΘ + 1)) := min_le_right _ _
            rw [le_div_iff₀ (by positivity)] at h1
            linarith
          set c1 : ℝ := 18 * nΘ * Rr with hc1
          have hc10 : 0 ≤ c1 := by positivity
          set C : ℝ := (T * c1 + 1) / a with hC
          -- the eventual properties of N
          set η₂ : ℝ := ε₁ / (2 * (tau * ∑ θ, M.sys.ν θ + 1)) with hη₂
          have hη₂0 : 0 < η₂ := by
            have := mul_nonneg htau.le hνs0
            positivity
          set η₃ : ℝ := min 1 (r₀ / (nΘ + 1)) with hη₃
          have hη₃0 : 0 < η₃ := lt_min one_pos (by positivity)
          have ev : ∀ᶠ N : ℕ in atTop, (1 ≤ N ∧ 4 * nΘ * Rr / κ ≤ N) ∧
              (∀ (σ : MarketState (F N)) (θ : Θ),
                |(∑ γ, (F N).arrival γ * finiteChoice M hM (F N) γ θ σ) / N -
                  lam * ∑ γ, M.sys.φ γ * M.sys.choice γ θ (normalized (F N) σ)| ≤ ε₁ / 2) ∧
              (∀ θ, |((F N).m θ : ℝ) / N - M.sys.ρ θ| ≤ η₂) ∧
              (∀ θ, |normalized (F N) (σ₀ N) θ - s₀ θ| ≤ η₃) := by
            have e1 : ∀ᶠ N : ℕ in atTop, 1 ≤ N ∧ 4 * nΘ * Rr / κ ≤ N := by
              have := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (4 * nΘ * Rr / κ)
              filter_upwards [this, eventually_ge_atTop 1] with N h1 h2
              exact ⟨h2, h1⟩
            have e3 : ∀ᶠ N : ℕ in atTop, ∀ θ, |((F N).m θ : ℝ) / N - M.sys.ρ θ| ≤ η₂ := by
              rw [eventually_all]
              intro θ
              have := (hm θ).eventually (Metric.closedBall_mem_nhds _ hη₂0)
              filter_upwards [this] with N hN
              simpa [Metric.mem_closedBall, Real.dist_eq] using hN
            have e4 : ∀ᶠ N : ℕ in atTop, ∀ θ, |normalized (F N) (σ₀ N) θ - s₀ θ| ≤ η₃ := by
              rw [eventually_all]
              intro θ
              have := (((continuous_apply θ).tendsto s₀).comp hinit).eventually
                (Metric.closedBall_mem_nhds _ hη₃0)
              filter_upwards [this] with N hN
              simpa [Metric.mem_closedBall, Real.dist_eq] using hN
            filter_upwards [e1, C3 (ε₁/2) (by positivity), e3, e4] with N h1 h2 h3 h4
            exact ⟨h1, h2, h3, h4⟩
          obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ev
          refine ⟨C, N₀, fun N hN => ?_⟩
          obtain ⟨⟨hN1, hNκ⟩, hC3, hmN, hinitN⟩ := hN₀ N hN
          have hN0 : (0:ℝ) < N := by exact_mod_cast hN1
          have hN1' : (1:ℝ) ≤ N := by exact_mod_cast hN1
          have hmle : ∀ θ, ((F N).m θ : ℝ) ≤ N := by
            intro θ
            have h1 := Finset.single_le_sum (f := fun θ => (F N).m θ) (fun _ _ => Nat.zero_le _)
              (Finset.mem_univ θ)
            rw [(F N).listing_sum] at h1
            exact_mod_cast h1
          have hσle : ∀ (σ : MarketState (F N)) θ, ((σ θ : ℕ) : ℝ) ≤ (F N).m θ := by
            intro σ θ; exact_mod_cast Nat.lt_succ_iff.mp (σ θ).isLt
          have hy0 : ∀ (σ : MarketState (F N)) θ, 0 ≤ normalized (F N) σ θ := fun σ θ => by
            unfold normalized; positivity
          have hy1 : ∀ (σ : MarketState (F N)) θ, normalized (F N) σ θ ≤ 1 := fun σ θ => by
            unfold normalized; rw [div_le_one hN0]; exact (hσle σ θ).trans (hmle θ)
          have hρ1 : ∀ θ, M.sys.ρ θ ≤ 1 := fun θ => by
            have h1 := Finset.single_le_sum (f := fun θ => M.sys.ρ θ) (fun θ _ => (hM.rho_pos θ).le)
              (Finset.mem_univ θ)
            rw [hM.rho_sum] at h1; exact h1
          have hs01 : ∀ t, 0 ≤ t → ∀ θ, 0 ≤ s t θ ∧ s t θ ≤ 1 := fun t ht θ =>
            ⟨(hs.1 t ht θ).1, (hs.1 t ht θ).2.trans (hρ1 θ)⟩
          have hys : ∀ (σ : MarketState (F N)) t, 0 ≤ t → ∀ θ,
              |normalized (F N) σ θ - s t θ| ≤ 1 := by
            intro σ t ht θ
            have h1 := hy0 σ θ; have h2 := hy1 σ θ; have h3 := hs01 t ht θ
            rw [abs_le]; constructor <;> linarith [h3.1, h3.2]
          set up : MarketState (F N) → Θ → ℝ := fun σ θ =>
            ((F N).m θ - ((σ θ : ℕ) : ℝ)) * (tau * M.sys.ν θ) with hup
          set dn : MarketState (F N) → Θ → ℝ := fun σ θ =>
            ∑ γ, (F N).arrival γ * finiteChoice M hM (F N) γ θ σ with hdn
          have hfc : ∀ γ θ (σ : MarketState (F N)), 0 ≤ finiteChoice M hM (F N) γ θ σ := by
            intro γ θ σ
            unfold finiteChoice
            refine Finset.sum_nonneg (fun d _ => mul_nonneg
              (Finset.prod_nonneg (fun _ _ => measureReal_nonneg)) ?_)
            have h1 : 0 < (F N).outside γ := (F N).outside_pos γ
            have h2 : 0 ≤ ∑ θ', ((d θ' : ℕ) : ℝ) * M.sys.v γ θ' :=
              Finset.sum_nonneg (fun θ' _ => mul_nonneg (by positivity) (hM.v_pos γ θ').le)
            exact div_nonneg (mul_nonneg (by positivity) (hM.v_pos γ θ).le) (by linarith)
          have hup0 : ∀ σ θ, 0 ≤ up σ θ := fun σ θ =>
            mul_nonneg (by linarith [hσle σ θ]) (mul_nonneg htau.le (hM.nu_pos θ).le)
          have hdn0 : ∀ σ θ, 0 ≤ dn σ θ := fun σ θ =>
            Finset.sum_nonneg (fun γ _ => mul_nonneg ((F N).arrival_pos γ).le (hfc γ θ σ))
          have hchoice : ∀ y : Θ → ℝ, (∀ θ, 0 ≤ y θ) → ∀ γ θ,
              0 ≤ M.sys.choice γ θ y ∧ M.sys.choice γ θ y ≤ 1 := by
            intro y hy γ θ
            unfold MFSystem.choice
            have hterm : ∀ θ', 0 ≤ M.sys.α γ θ' * M.sys.v γ θ' * y θ' := fun θ' =>
              mul_nonneg (mul_nonneg (hM.alpha_pos γ θ').le (hM.v_pos γ θ').le) (hy θ')
            have hle : M.sys.α γ θ * M.sys.v γ θ * y θ ≤ ∑ θ', M.sys.α γ θ' * M.sys.v γ θ' * y θ' :=
              Finset.single_le_sum (f := fun θ' => M.sys.α γ θ' * M.sys.v γ θ' * y θ')
                (fun θ' _ => hterm θ') (Finset.mem_univ θ)
            have he := hM.eps_pos γ
            have hs0 : 0 ≤ ∑ θ', M.sys.α γ θ' * M.sys.v γ θ' * y θ' :=
              Finset.sum_nonneg (fun θ' _ => hterm θ')
            constructor
            · exact div_nonneg (hterm θ) (by linarith)
            · rw [div_le_one (by linarith)]; linarith
          have hupR : ∀ σ θ, up σ θ ≤ Rr * N := by
            intro σ θ
            have h1 : up σ θ ≤ N * (tau * ∑ θ, M.sys.ν θ) := by
              simp only [hup]
              have h2 : ((F N).m θ - ((σ θ : ℕ) : ℝ)) ≤ N := by
                have := hmle θ; have : (0:ℝ) ≤ ((σ θ : ℕ) : ℝ) := by positivity
                linarith
              have h3 : tau * M.sys.ν θ ≤ tau * ∑ θ, M.sys.ν θ :=
                mul_le_mul_of_nonneg_left (hνs θ) htau.le
              have h4 : 0 ≤ tau * M.sys.ν θ := mul_nonneg htau.le (hM.nu_pos θ).le
              have h5 : 0 ≤ ((F N).m θ - ((σ θ : ℕ) : ℝ)) := by linarith [hσle σ θ]
              exact mul_le_mul h2 h3 h4 hN0.le
            have h6 : (N:ℝ) * (tau * ∑ θ, M.sys.ν θ) ≤ N * Rr :=
              mul_le_mul_of_nonneg_left (by linarith) hN0.le
            linarith
          have hdnR : ∀ σ θ, dn σ θ ≤ Rr * N := by
            intro σ θ
            have h1 := (abs_le.mp (hC3 σ θ)).2
            have h2 : ∑ γ, M.sys.φ γ * M.sys.choice γ θ (normalized (F N) σ) ≤ 1 := by
              calc _ ≤ ∑ γ, M.sys.φ γ * 1 := Finset.sum_le_sum (fun γ _ =>
                      mul_le_mul_of_nonneg_left (hchoice _ (hy0 σ) γ θ).2 (hM.phi_pos γ).le)
                _ = 1 := by simp [hM.phi_sum]
            have h3 : dn σ θ / N ≤ Rr := by
              simp only [hdn]
              have := mul_le_mul_of_nonneg_left h2 hlam.le
              have := mul_nonneg htau.le hνs0
              linarith
            rwa [div_le_iff₀ hN0] at h3
          have hdriftY : ∀ σ θ, |(up σ θ - dn σ θ) / N -
              drift M.sys lam tau (normalized (F N) σ) θ| ≤ ε₁ := by
            intro σ θ
            have h1 : (up σ θ - dn σ θ) / N - drift M.sys lam tau (normalized (F N) σ) θ =
                (((F N).m θ : ℝ) / N - M.sys.ρ θ) * (tau * M.sys.ν θ) -
                (dn σ θ / N - lam * ∑ γ, M.sys.φ γ * M.sys.choice γ θ (normalized (F N) σ)) := by
              simp only [hup, hdn, drift, normalized]
              field_simp
              ring
            rw [h1]
            have h2 : |(((F N).m θ : ℝ) / N - M.sys.ρ θ) * (tau * M.sys.ν θ)| ≤ ε₁ / 2 := by
              rw [abs_mul, abs_of_nonneg (mul_nonneg htau.le (hM.nu_pos θ).le)]
              have h3 : tau * M.sys.ν θ ≤ tau * ∑ θ, M.sys.ν θ + 1 := by
                have := mul_le_mul_of_nonneg_left (hνs θ) htau.le; linarith
              have h4 : η₂ * (tau * ∑ θ, M.sys.ν θ + 1) = ε₁ / 2 := by
                rw [hη₂]; have := mul_nonneg htau.le hνs0; field_simp
              calc _ ≤ η₂ * (tau * M.sys.ν θ) :=
                    mul_le_mul_of_nonneg_right (hmN θ) (mul_nonneg htau.le (hM.nu_pos θ).le)
                _ ≤ η₂ * (tau * ∑ θ, M.sys.ν θ + 1) := mul_le_mul_of_nonneg_left h3 hη₂0.le
                _ = ε₁ / 2 := h4
            have h5 := hC3 σ θ
            calc _ ≤ |(((F N).m θ : ℝ) / N - M.sys.ρ θ) * (tau * M.sys.ν θ)| +
                  |dn σ θ / N - lam * ∑ γ, M.sys.φ γ * M.sys.choice γ θ (normalized (F N) σ)| :=
                    abs_sub _ _
              _ ≤ ε₁ / 2 + ε₁ / 2 := add_le_add h2 h5
              _ = ε₁ := by ring
          obtain ⟨Kx, hKx0, hKx⟩ := C1 (MarketState (F N)) (generator M hM (F N) tau)
          set R : ℝ := 2 * nΘ * K5 + 2 * A * nΘ * K5 with hR
          have hR0 : 0 ≤ R := by positivity
          set c2 : ℝ := 2 * nΘ * R + Kx * nΘ ^ 2 with hc2
          have hc20 : 0 ≤ c2 := by positivity
          obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ℕ, T + T * T * c2 * N < 2 ^ n₀ :=
            pow_unbounded_of_one_lt _ (by norm_num)
          refine ⟨n₀, fun n hn => ?_⟩
          have h2n : (2:ℝ) ^ n₀ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
          have h2n0 : (0:ℝ) < 2 ^ n := by positivity
          set h : ℝ := (u + 1) / 2 ^ n with hh
          have hh0 : 0 < h := by positivity
          have hhT : h * 2 ^ n = T := by rw [hh, hT]; field_simp
          have hh1 : h ≤ 1 := by
            rw [hh, div_le_one h2n0]
            have : 0 ≤ T * T * c2 * N := by positivity
            linarith
          have hhc : T * c2 * h ≤ 1 / N := by
            rw [hh, le_div_iff₀ hN0]
            have h3 : T * c2 * ((u + 1) / 2 ^ n) * N = T * T * c2 * N / 2 ^ n := by
              rw [← hT]; ring
            rw [h3, div_le_one h2n0]
            linarith
          set tk : ℕ → ℝ := fun k => (k : ℝ) * (u + 1) / 2 ^ n with htk
          have htk0 : ∀ k, 0 ≤ tk k := fun k => by simp only [htk]; positivity
          have htks : ∀ k, tk (k+1) = tk k + h := fun k => by
            simp only [htk, hh]; push_cast; ring
          have htkT : ∀ k, k ≤ 2 ^ n → tk k ≤ T := by
            intro k hk
            simp only [htk]
            rw [div_le_iff₀ h2n0]
            have : (k : ℝ) ≤ 2 ^ n := by exact_mod_cast hk
            rw [← hT, mul_comm T]; exact mul_le_mul_of_nonneg_right this hT0.le
          set w : ℕ → ℝ := fun k => ((1 + A * h)⁻¹) ^ k with hw
          have hAh : 0 < 1 + A * h := by positivity
          have hw0 : ∀ k, 0 < w k := fun k => by simp only [hw]; positivity
          have hw1 : ∀ k, w k ≤ 1 := fun k => by
            simp only [hw]
            exact pow_le_one₀ (by positivity)
              (inv_le_one_of_one_le₀ (by linarith [mul_nonneg hA0 hh0.le]))
          have hws : ∀ k, w k = (1 + A * h) * w (k+1) := fun k => by
            simp only [hw]; rw [pow_succ]; field_simp
          have hwc : ∀ k, k ≤ 2 ^ n → c0 ≤ w k := by
            intro k hk
            simp only [hw, hc0def]
            rw [inv_pow, Real.exp_neg]
            apply inv_anti₀ (by positivity)
            calc (1 + A * h) ^ k ≤ (Real.exp (A * h)) ^ k := by
                  apply pow_le_pow_left₀ (by positivity)
                  have := Real.add_one_le_exp (A * h); linarith
              _ = Real.exp (A * h * k) := by rw [← Real.exp_nat_mul]; ring_nf
              _ ≤ Real.exp (A * T) := by
                  apply Real.exp_le_exp.mpr
                  have : (k : ℝ) ≤ 2 ^ n := by exact_mod_cast hk
                  rw [← hhT]
                  have := mul_le_mul_of_nonneg_left this (mul_nonneg hA0 hh0.le)
                  linarith
          set ψ : ℝ → ℝ := fun r => (max (r - r₀) 0) ^ 2 with hψ
          have hψup : ∀ a b, ψ b ≤ ψ a + 2 * max (a - r₀) 0 * (b - a) + (b - a) ^ 2 :=
            fun a b => gψup r₀ a b
          have hψconv : ∀ a b, ψ a + 2 * max (a - r₀) 0 * (b - a) ≤ ψ b := fun a b => gψconv r₀ a b
          set Qf : ℕ → (Θ → ℝ) → ℝ := fun k y => ∑ θ, (y θ - s (tk k) θ) ^ 2 with hQf
          set Zf : ℕ → (Θ → ℝ) → ℝ := fun k y => w k * Qf k y - κ * tk k with hZf
          set V : ℕ → MarketState (F N) → ℝ := fun k σ =>
            if k ≤ 2 ^ n then ψ (Zf k (normalized (F N) σ)) else 0 with hV
          have hQb : ∀ k (σ : MarketState (F N)), 0 ≤ Qf k (normalized (F N) σ) ∧
              Qf k (normalized (F N) σ) ≤ nΘ := by
            intro k σ
            constructor
            · exact Finset.sum_nonneg (fun θ _ => sq_nonneg _)
            · calc Qf k (normalized (F N) σ) ≤ ∑ θ : Θ, (1:ℝ) := Finset.sum_le_sum (fun θ _ => by
                    rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hys σ (tk k) (htk0 k) θ))
                _ = nΘ := by simp [hnΘ]
          have hZb : ∀ k (σ : MarketState (F N)), Zf k (normalized (F N) σ) ≤ nΘ := by
            intro k σ
            simp only [hZf]
            have h1 := hQb k σ; have h2 := hw0 k; have h3 := hw1 k
            have h4 : 0 ≤ κ * tk k := mul_nonneg hκ.le (htk0 k)
            have h5 : w k * Qf k (normalized (F N) σ) ≤ Qf k (normalized (F N) σ) :=
              mul_le_of_le_one_left h1.1 h3
            linarith [h1.2]
          have hψb : ∀ k (σ : MarketState (F N)), 0 ≤ ψ (Zf k (normalized (F N) σ)) ∧
              ψ (Zf k (normalized (F N) σ)) ≤ nΘ ^ 2 := by
            intro k σ
            simp only [hψ]
            have h1 := hZb k σ
            have h2 : max (Zf k (normalized (F N) σ) - r₀) 0 ≤ nΘ := max_le (by linarith) hnΘ0
            have h3 : 0 ≤ max (Zf k (normalized (F N) σ) - r₀) 0 := le_max_right _ _
            exact ⟨sq_nonneg _, pow_le_pow_left₀ h3 h2 2⟩
          have hVb : ∀ k σ, 0 ≤ V k σ ∧ V k σ ≤ nΘ ^ 2 := by
            intro k σ
            simp only [hV]
            split_ifs
            · exact hψb k σ
            · exact ⟨le_rfl, sq_nonneg _⟩
          have he0 : 0 ≤ h * c1 / N + c2 * h ^ 2 := by positivity
          refine ⟨V, a, h * c1 / N + c2 * h ^ 2, ha0, he0, fun k σ => (hVb k σ).1, ?_, ?_, ?_⟩
          · -- one step
            intro k σ
            by_cases hk : k + 1 ≤ 2 ^ n
            swap
            · have h0 : ∀ η, V (k+1) η = 0 := fun η => by simp only [hV]; exact if_neg hk
              simp only [h0, mul_zero, Finset.sum_const_zero]
              linarith [(hVb k σ).1]
            have hk' : k ≤ 2 ^ n := by omega
            obtain ⟨y, hy⟩ : ∃ y, y = normalized (F N) σ := ⟨_, rfl⟩
            obtain ⟨ŝ, hŝ⟩ : ∃ z, z = s (tk (k+1)) := ⟨_, rfl⟩
            obtain ⟨sk, hsk⟩ : ∃ z, z = s (tk k) := ⟨_, rfl⟩
            obtain ⟨w', hw'⟩ : ∃ z, z = w (k+1) := ⟨_, rfl⟩
            obtain ⟨x, hx⟩ : ∃ x : ℝ, x = 1 / N := ⟨_, rfl⟩
            have hx0 : 0 < x := by rw [hx]; positivity
            have hx1 : x ≤ 1 := by rw [hx, div_le_one hN0]; exact hN1'
            have hxN : x * N = 1 := by rw [hx]; field_simp
            have hw'0 : 0 < w' := hw' ▸ hw0 (k+1)
            have hw'1 : w' ≤ 1 := hw' ▸ hw1 (k+1)
            have hwk : w k = (1 + A * h) * w' := hw' ▸ hws k
            have hd1 : ∀ θ, |y θ - ŝ θ| ≤ 1 := fun θ => by
              rw [hy, hŝ]; exact hys σ _ (htk0 _) θ
            have hyn : ∀ θ, 0 ≤ y θ := fun θ => hy ▸ hy0 σ θ
            have hŝn : ∀ θ, 0 ≤ ŝ θ := fun θ => hŝ ▸ (hs01 _ (htk0 (k+1)) θ).1
            obtain ⟨Q', hQ'⟩ : ∃ q, q = ∑ θ, (y θ - ŝ θ) ^ 2 := ⟨_, rfl⟩
            obtain ⟨Q, hQ⟩ : ∃ q, q = ∑ θ, (y θ - sk θ) ^ 2 := ⟨_, rfl⟩
            obtain ⟨Z', hZ'⟩ : ∃ q, q = w' * Q' - κ * tk (k+1) := ⟨_, rfl⟩
            obtain ⟨Z, hZ⟩ : ∃ q, q = w k * Q - κ * tk k := ⟨_, rfl⟩
            obtain ⟨p, hp⟩ : ∃ q, q = max (Z' - r₀) 0 := ⟨_, rfl⟩
            have hp0 : 0 ≤ p := hp ▸ le_max_right _ _
            have hZ'b : Z' ≤ nΘ := by
              have := hZb (k+1) σ
              simp only [hZf, hQf] at this
              rw [hZ', hQ', hw', hŝ, hy]; exact this
            have hpn : p ≤ nΘ := hp ▸ max_le (by linarith) hnΘ0
            set Φ : (Θ → ℝ) → ℝ := fun z => ψ (w' * ∑ θ, (z θ - ŝ θ) ^ 2 - κ * tk (k+1)) with hΦ
            have hVΦ : ∀ η, V (k+1) η = Φ (normalized (F N) η) := by
              intro η; simp only [hV, if_pos hk, hZf, hQf, hΦ, hŝ, hw']
            have hVk : V k σ = ψ Z := by simp only [hV, if_pos hk', hZf, hQf, hZ, hQ, hsk, hy]
            have hVk1 : V (k+1) σ = ψ Z' := by rw [hVΦ, ← hy, hZ', hQ']
            have hC1 := hKx h hh0.le hh1 (V (k+1)) (nΘ ^ 2)
              (fun j => by rw [abs_of_nonneg (hVb _ j).1]; exact (hVb _ j).2) σ
            have hGV : ∑ η, generator M hM (F N) tau σ η * V (k+1) η =
                ∑ θ, (up σ θ * (Φ (y + x • Pi.single θ 1) - Φ y) +
                  dn σ θ * (Φ (y - x • Pi.single θ 1) - Φ y)) := by
              simp only [hVΦ]; rw [C2 (F N) Φ σ, ← hy, hx]
            have hsq : ∀ (c : ℝ) θ, ∑ θ', (y θ' + c * (Pi.single θ (1:ℝ) : Θ → ℝ) θ' - ŝ θ') ^ 2 =
                Q' + (2 * c * (y θ - ŝ θ) + c ^ 2) := by
              intro c θ
              have h1 : ∀ θ', (y θ' + c * (Pi.single θ (1:ℝ) : Θ → ℝ) θ' - ŝ θ') ^ 2 =
                  (y θ' - ŝ θ') ^ 2 + (if θ' = θ then 2 * c * (y θ - ŝ θ) + c ^ 2 else 0) := by
                intro θ'
                by_cases h : θ' = θ
                · subst h; simp only [Pi.single_eq_same, if_true]; ring
                · simp only [Pi.single_apply, h, if_false]; ring
              rw [Finset.sum_congr rfl (fun θ' _ => h1 θ'), Finset.sum_add_distrib, Finset.sum_ite_eq']
              simp only [Finset.mem_univ, if_true, hQ']
            have hΦp : ∀ θ, Φ (y + x • Pi.single θ 1) = ψ (Z' + w' * (2 * x * (y θ - ŝ θ) + x ^ 2)) := by
              intro θ
              simp only [hΦ]
              congr 1
              have h1 : ∀ θ', (y + x • (Pi.single θ (1:ℝ) : Θ → ℝ)) θ' =
                  y θ' + x * (Pi.single θ (1:ℝ) : Θ → ℝ) θ' := fun θ' => by
                simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              simp only [h1]; rw [hsq, hZ']; ring
            have hΦm : ∀ θ, Φ (y - x • Pi.single θ 1) =
                ψ (Z' + w' * (2 * (-x) * (y θ - ŝ θ) + (-x) ^ 2)) := by
              intro θ
              simp only [hΦ]
              congr 1
              have h1 : ∀ θ', (y - x • (Pi.single θ (1:ℝ) : Θ → ℝ)) θ' =
                  y θ' + (-x) * (Pi.single θ (1:ℝ) : Θ → ℝ) θ' := fun θ' => by
                simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
              simp only [h1]; rw [hsq, hZ']; ring
            have hΦy : Φ y = ψ Z' := by simp only [hΦ]; rw [hZ', hQ']
            have hΔ : ∀ c d : ℝ, |c| ≤ x → |d| ≤ 1 → (w' * (2 * c * d + c ^ 2)) ^ 2 ≤ 9 * x ^ 2 :=
              fun c d hc hd => gΔ x w' c d hw'0 hw'1 hx1 hc hd
            have hterm : ∀ θ, up σ θ * (Φ (y + x • Pi.single θ 1) - Φ y) +
                dn σ θ * (Φ (y - x • Pi.single θ 1) - Φ y) ≤
                2 * p * w' * (2 * x * (up σ θ - dn σ θ) * (y θ - ŝ θ) + x ^ 2 * (up σ θ + dn σ θ)) +
                  9 * x ^ 2 * (up σ θ + dn σ θ) := by
              intro θ
              rw [hΦp, hΦm, hΦy]
              have hu := hψup Z' (Z' + w' * (2 * x * (y θ - ŝ θ) + x ^ 2))
              have hd := hψup Z' (Z' + w' * (2 * (-x) * (y θ - ŝ θ) + (-x) ^ 2))
              rw [← hp, add_sub_cancel_left] at hu hd
              have hxa : |x| ≤ x := (abs_of_pos hx0).le
              have hxb : |-x| ≤ x := by rw [abs_neg]; exact hxa
              have e1 := hΔ x _ hxa (hd1 θ)
              have e2 := hΔ (-x) _ hxb (hd1 θ)
              have f1 := mul_le_mul_of_nonneg_left (show ψ (Z' + w' * (2 * x * (y θ - ŝ θ) + x ^ 2)) - ψ Z'
                  ≤ 2 * p * (w' * (2 * x * (y θ - ŝ θ) + x ^ 2)) + 9 * x ^ 2 by linarith only [hu, e1])
                (hup0 σ θ)
              have f2 := mul_le_mul_of_nonneg_left (show ψ (Z' + w' * (2 * (-x) * (y θ - ŝ θ) + (-x) ^ 2))
                  - ψ Z' ≤ 2 * p * (w' * (2 * (-x) * (y θ - ŝ θ) + (-x) ^ 2)) + 9 * x ^ 2 by
                    linarith only [hd, e2])
                (hdn0 σ θ)
              calc _ ≤ up σ θ * (2 * p * (w' * (2 * x * (y θ - ŝ θ) + x ^ 2)) + 9 * x ^ 2) +
                    dn σ θ * (2 * p * (w' * (2 * (-x) * (y θ - ŝ θ) + (-x) ^ 2)) + 9 * x ^ 2) :=
                    add_le_add f1 f2
                _ = _ := by ring
            obtain ⟨T1a, hT1a⟩ : ∃ q, q = ∑ θ, 2 * x * (up σ θ - dn σ θ) * (y θ - ŝ θ) := ⟨_, rfl⟩
            obtain ⟨T2, hT2⟩ : ∃ q, q = ∑ θ, (up σ θ + dn σ θ) := ⟨_, rfl⟩
            have hGb : ∑ η, generator M hM (F N) tau σ η * V (k+1) η ≤
                2 * p * w' * (T1a + x ^ 2 * T2) + 9 * x ^ 2 * T2 := by
              have h1 : 2 * p * w' * (T1a + x ^ 2 * T2) + 9 * x ^ 2 * T2 = ∑ θ,
                  (2 * p * w' * (2 * x * (up σ θ - dn σ θ) * (y θ - ŝ θ) + x ^ 2 * (up σ θ + dn σ θ)) +
                    9 * x ^ 2 * (up σ θ + dn σ θ)) := by
                rw [hT1a, hT2]
                simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
              rw [hGV, h1]
              exact Finset.sum_le_sum (fun θ _ => hterm θ)
            have hT2b : T2 ≤ nΘ * (2 * Rr * N) := by
              rw [hT2]
              calc _ ≤ ∑ θ : Θ, 2 * Rr * N := Finset.sum_le_sum (fun θ _ => by
                      linarith only [hupR σ θ, hdnR σ θ])
                _ = nΘ * (2 * Rr * N) := by simp [hnΘ]
            have hxT2 : x ^ 2 * T2 ≤ 2 * nΘ * Rr * x := by
              have h1 := mul_le_mul_of_nonneg_left hT2b (by positivity : (0:ℝ) ≤ x ^ 2)
              have h2 : x ^ 2 * (nΘ * (2 * Rr * N)) = 2 * nΘ * Rr * x := by
                linear_combination (2 * nΘ * Rr * x) * hxN
              linarith only [h1, h2]
            have hxκ : 2 * nΘ * Rr * x ≤ κ / 2 := by
              have h1 : 4 * nΘ * Rr ≤ κ * N := by
                rw [div_le_iff₀ hκ] at hNκ; linarith only [hNκ]
              have h2 := mul_le_mul_of_nonneg_right h1 hx0.le
              have h3 : κ * N * x = κ := by rw [mul_assoc, mul_comm (N:ℝ) x, hxN, mul_one]
              linarith only [h2, h3]
            -- time increments
            have htkk : tk (k+1) = tk k + h := htks k
            have hŝ' : s (tk k + h) = ŝ := by rw [hŝ, htkk]
            have hC5 : ∀ θ, |ŝ θ - sk θ| ≤ K5 * h ∧
                |ŝ θ - sk θ - h * drift M.sys lam tau ŝ θ| ≤ K5 * h ^ 2 := by
              intro θ
              have := hK5 (tk k) h (htk0 k) hh0.le (by rw [← htkk]; exact htkT (k+1) hk) θ
              rw [hŝ', ← hsk] at this
              exact this
            obtain ⟨E1, hE1⟩ : ∃ q, q = ∑ θ, (2 * (y θ - ŝ θ) * (ŝ θ - sk θ) + (ŝ θ - sk θ) ^ 2) :=
              ⟨_, rfl⟩
            obtain ⟨E2, hE2⟩ : ∃ q, q = ∑ θ, 2 * (y θ - ŝ θ) * (ŝ θ - sk θ) := ⟨_, rfl⟩
            obtain ⟨SdD, hSdD⟩ : ∃ q, q = ∑ θ, (y θ - ŝ θ) * drift M.sys lam tau ŝ θ := ⟨_, rfl⟩
            have hQE : Q = Q' + E1 := by
              rw [hQ, hQ', hE1, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl (fun θ _ => by ring)
            have hE12 : E2 ≤ E1 := by
              rw [hE1, hE2]
              exact Finset.sum_le_sum (fun θ _ => by linarith only [sq_nonneg (ŝ θ - sk θ)])
            have hE2lo : -(nΘ * (2 * K5 * h)) ≤ E2 := by
              have h1 : ∀ θ, -(2 * K5 * h) ≤ 2 * (y θ - ŝ θ) * (ŝ θ - sk θ) := by
                intro θ
                have i1 : |y θ - ŝ θ| * |ŝ θ - sk θ| ≤ 1 * (K5 * h) :=
                  mul_le_mul (hd1 θ) (hC5 θ).1 (abs_nonneg _) zero_le_one
                have i2 : -(|y θ - ŝ θ| * |ŝ θ - sk θ|) ≤ (y θ - ŝ θ) * (ŝ θ - sk θ) := by
                  rw [← abs_mul]; exact neg_abs_le _
                linarith only [i1, i2]
              calc -(nΘ * (2 * K5 * h)) = ∑ θ : Θ, -(2 * K5 * h) := by simp [hnΘ]
                _ ≤ E2 := by rw [hE2]; exact Finset.sum_le_sum (fun θ _ => h1 θ)
            have hE2D : 2 * h * SdD - nΘ * (2 * K5 * h ^ 2) ≤ E2 := by
              have h1 : ∀ θ, 2 * h * ((y θ - ŝ θ) * drift M.sys lam tau ŝ θ) - 2 * K5 * h ^ 2 ≤
                  2 * (y θ - ŝ θ) * (ŝ θ - sk θ) := by
                intro θ
                have i1 : |y θ - ŝ θ| * |ŝ θ - sk θ - h * drift M.sys lam tau ŝ θ| ≤ 1 * (K5 * h ^ 2) :=
                  mul_le_mul (hd1 θ) (hC5 θ).2 (abs_nonneg _) zero_le_one
                have i2 : -(|y θ - ŝ θ| * |ŝ θ - sk θ - h * drift M.sys lam tau ŝ θ|) ≤
                    (y θ - ŝ θ) * (ŝ θ - sk θ - h * drift M.sys lam tau ŝ θ) := by
                  rw [← abs_mul]; exact neg_abs_le _
                have i3 : (y θ - ŝ θ) * (ŝ θ - sk θ - h * drift M.sys lam tau ŝ θ) =
                    (y θ - ŝ θ) * (ŝ θ - sk θ) - h * ((y θ - ŝ θ) * drift M.sys lam tau ŝ θ) := by ring
                linarith only [i1, i2, i3]
              calc 2 * h * SdD - nΘ * (2 * K5 * h ^ 2) =
                    ∑ θ, (2 * h * ((y θ - ŝ θ) * drift M.sys lam tau ŝ θ) - 2 * K5 * h ^ 2) := by
                      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hSdD]; simp [hnΘ]
                _ ≤ E2 := by rw [hE2]; exact Finset.sum_le_sum (fun θ _ => h1 θ)
            -- inner drift bound
            obtain ⟨S1, hS1⟩ : ∃ q, q = ∑ θ, |y θ - ŝ θ| := ⟨_, rfl⟩
            have hS1Q : S1 ^ 2 ≤ nΘ * Q' := by
              have h1 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun θ => |y θ - ŝ θ|)
              simp only [sq_abs, Finset.card_univ] at h1
              rw [hS1, hQ', hnΘ]; exact h1
            have hθb : ∀ θ, 2 * x * (up σ θ - dn σ θ) * (y θ - ŝ θ) -
                2 * ((y θ - ŝ θ) * drift M.sys lam tau ŝ θ) ≤ 2 * ε₁ + 2 * L * S1 * |y θ - ŝ θ| := by
              intro θ
              have he1 : |x * (up σ θ - dn σ θ) - drift M.sys lam tau y θ| ≤ ε₁ := by
                have := hdriftY σ θ
                rw [← hy] at this
                have h2 : (up σ θ - dn σ θ) / N = x * (up σ θ - dn σ θ) := by rw [hx]; ring
                rwa [h2] at this
              have he2 : |drift M.sys lam tau y θ - drift M.sys lam tau ŝ θ| ≤ L * S1 := by
                rw [hS1]; exact hL y ŝ hyn hŝn θ
              have i1 : (y θ - ŝ θ) * (x * (up σ θ - dn σ θ) - drift M.sys lam tau y θ) ≤ 1 * ε₁ := by
                calc _ ≤ |(y θ - ŝ θ) * (x * (up σ θ - dn σ θ) - drift M.sys lam tau y θ)| :=
                      le_abs_self _
                  _ = |y θ - ŝ θ| * |x * (up σ θ - dn σ θ) - drift M.sys lam tau y θ| := abs_mul _ _
                  _ ≤ 1 * ε₁ := mul_le_mul (hd1 θ) he1 (abs_nonneg _) zero_le_one
              have i2 : (y θ - ŝ θ) * (drift M.sys lam tau y θ - drift M.sys lam tau ŝ θ) ≤
                  |y θ - ŝ θ| * (L * S1) := by
                calc _ ≤ |(y θ - ŝ θ) * (drift M.sys lam tau y θ - drift M.sys lam tau ŝ θ)| :=
                      le_abs_self _
                  _ = |y θ - ŝ θ| * |drift M.sys lam tau y θ - drift M.sys lam tau ŝ θ| := abs_mul _ _
                  _ ≤ |y θ - ŝ θ| * (L * S1) := mul_le_mul_of_nonneg_left he2 (abs_nonneg _)
              have i3 : 2 * x * (up σ θ - dn σ θ) * (y θ - ŝ θ) -
                  2 * ((y θ - ŝ θ) * drift M.sys lam tau ŝ θ) =
                  2 * ((y θ - ŝ θ) * (x * (up σ θ - dn σ θ) - drift M.sys lam tau y θ)) +
                  2 * ((y θ - ŝ θ) * (drift M.sys lam tau y θ - drift M.sys lam tau ŝ θ)) := by ring
              have i4 : |y θ - ŝ θ| * (L * S1) = L * S1 * |y θ - ŝ θ| := by ring
              linarith only [i1, i2, i3, i4]
            have hI : T1a + x ^ 2 * T2 - 2 * SdD - A * Q' ≤ κ := by
              have h1 : T1a - 2 * SdD ≤ nΘ * (2 * ε₁) + 2 * L * S1 * S1 := by
                calc T1a - 2 * SdD = ∑ θ, (2 * x * (up σ θ - dn σ θ) * (y θ - ŝ θ) -
                      2 * ((y θ - ŝ θ) * drift M.sys lam tau ŝ θ)) := by
                        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hT1a, hSdD]
                  _ ≤ ∑ θ, (2 * ε₁ + 2 * L * S1 * |y θ - ŝ θ|) := Finset.sum_le_sum (fun θ _ => hθb θ)
                  _ = nΘ * (2 * ε₁) + 2 * L * S1 * S1 := by
                        rw [Finset.sum_add_distrib]
                        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
                        rw [← Finset.mul_sum, ← hS1, hnΘ]
              have h2 : 2 * L * S1 * S1 ≤ A * Q' := by
                have := mul_le_mul_of_nonneg_left hS1Q (by positivity : (0:ℝ) ≤ 2 * L)
                rw [hA]; linarith only [this]
              linarith only [h1, h2, hxT2, hxκ, hε₁κ]
            -- the bracket
            have hZZ : Z' - Z + h * w' * (T1a + x ^ 2 * T2) ≤ R * h ^ 2 := by
              have hAhw : 0 ≤ A * h * w' := by positivity
              have f1 : (1 + A * h) * w' * E2 ≤ (1 + A * h) * w' * E1 :=
                mul_le_mul_of_nonneg_left hE12 (by positivity)
              have f2 : w' * (2 * h * SdD - nΘ * (2 * K5 * h ^ 2)) ≤ w' * E2 :=
                mul_le_mul_of_nonneg_left hE2D hw'0.le
              have f3 : A * h * w' * (-(nΘ * (2 * K5 * h))) ≤ A * h * w' * E2 :=
                mul_le_mul_of_nonneg_left hE2lo hAhw
              have f4 : w' * (nΘ * (2 * K5 * h ^ 2)) ≤ 1 * (nΘ * (2 * K5 * h ^ 2)) :=
                mul_le_mul_of_nonneg_right hw'1 (by positivity)
              have f5 : A * h * (nΘ * (2 * K5 * h)) * w' ≤ A * h * (nΘ * (2 * K5 * h)) * 1 :=
                mul_le_mul_of_nonneg_left hw'1 (by positivity)
              have f6 : h * w' * (T1a + x ^ 2 * T2 - 2 * SdD - A * Q') ≤ h * w' * κ :=
                mul_le_mul_of_nonneg_left hI (by positivity)
              have f7 : h * w' * κ ≤ h * 1 * κ := by
                have := mul_le_mul_of_nonneg_left hw'1 hh0.le
                exact mul_le_mul_of_nonneg_right this hκ.le
              have hZe : Z = (1 + A * h) * w' * (Q' + E1) - κ * tk k := by rw [hZ, hwk, hQE]
              have hZ'e : Z' = w' * Q' - κ * (tk k + h) := by rw [hZ', htkk]
              rw [hZe, hZ'e, hR]
              linarith only [f1, f2, f3, f4, f5, f6, f7]
            -- assemble
            have hL1 := (abs_le.mp hC1).2
            have hconv := hψconv Z' Z
            rw [← hp] at hconv
            have g1 := mul_le_mul_of_nonneg_left hGb hh0.le
            have g2 := mul_le_mul_of_nonneg_left hZZ (by positivity : (0:ℝ) ≤ 2 * p)
            have g3 : 2 * p * (R * h ^ 2) ≤ 2 * nΘ * (R * h ^ 2) :=
              mul_le_mul_of_nonneg_right (by linarith only [hpn]) (by positivity)
            have g4 := mul_le_mul_of_nonneg_left (show 9 * x ^ 2 * T2 ≤ c1 * x by
              have h1 := mul_le_mul_of_nonneg_left hT2b (by positivity : (0:ℝ) ≤ 9 * x ^ 2)
              have h2 : 9 * x ^ 2 * (nΘ * (2 * Rr * N)) = c1 * x := by
                rw [hc1]; linear_combination (18 * nΘ * Rr * x) * hxN
              linarith only [h1, h2]) hh0.le
            have hxe : h * c1 / N = h * (c1 * x) := by rw [hx]; ring
            rw [hVk, hxe, hc2]
            rw [hVk1] at hL1
            linarith only [hL1, hconv, g1, g2, g3, g4]
          · -- event
            intro k hk σ hσ
            have hex : ∃ θ, δ < |normalized (F N) σ θ - s (tk k) θ| := by
              by_contra hcon
              push_neg at hcon
              have : ‖normalized (F N) σ - s (tk k)‖ ≤ δ :=
                (pi_norm_le_iff_of_nonneg hδ.le).mpr (fun θ => by
                  rw [Pi.sub_apply, Real.norm_eq_abs]; exact hcon θ)
              exact absurd hσ (not_lt.mpr this)
            obtain ⟨θ, hθ⟩ := hex
            have hQ : δ ^ 2 ≤ Qf k (normalized (F N) σ) := by
              have h1 : (normalized (F N) σ θ - s (tk k) θ) ^ 2 ≤ Qf k (normalized (F N) σ) :=
                Finset.single_le_sum (f := fun θ => (normalized (F N) σ θ - s (tk k) θ) ^ 2)
                  (fun θ _ => sq_nonneg _) (Finset.mem_univ θ)
              have h2 : δ ^ 2 ≤ (normalized (F N) σ θ - s (tk k) θ) ^ 2 := by
                rw [← sq_abs (normalized (F N) σ θ - s (tk k) θ)]
                exact pow_le_pow_left₀ hδ.le hθ.le 2
              linarith
            have hκT : κ * T = c0 * δ ^ 2 / 4 := by rw [hκdef]; field_simp
            have hZ : c0 * δ ^ 2 / 2 ≤ Zf k (normalized (F N) σ) - r₀ := by
              simp only [hZf]
              have h1 := hwc k hk
              have h2 : κ * tk k ≤ κ * T := mul_le_mul_of_nonneg_left (htkT k hk) hκ.le
              have h3 : c0 * δ ^ 2 ≤ w k * Qf k (normalized (F N) σ) :=
                mul_le_mul h1 hQ (sq_nonneg δ) (hw0 k).le
              rw [hr₀]; linarith
            simp only [hV, if_pos hk, hψ, ha]
            rw [max_eq_left (by have : 0 < c0 * δ ^ 2 / 2 := by positivity
                                linarith)]
            exact pow_le_pow_left₀ (by positivity) hZ 2
          · -- final
            have hV0 : V 0 (σ₀ N) = 0 := by
              simp only [hV, if_pos (Nat.zero_le _), hψ, hZf]
              have hQ0 : Qf 0 (normalized (F N) (σ₀ N)) ≤ r₀ := by
                have htk00 : tk 0 = 0 := by simp [htk]
                simp only [hQf, htk00, hsinit]
                have h1 : ∀ θ, (normalized (F N) (σ₀ N) θ - s₀ θ) ^ 2 ≤ r₀ / (nΘ + 1) := by
                  intro θ
                  have h2 := hinitN θ
                  have h3 : η₃ ≤ 1 := min_le_left _ _
                  have h4 : η₃ ≤ r₀ / (nΘ + 1) := min_le_right _ _
                  rw [← sq_abs]
                  have h5 := pow_le_pow_left₀ (abs_nonneg _) h2 2
                  have h6 : η₃ ^ 2 ≤ η₃ := by
                    rw [sq]; exact mul_le_of_le_one_left hη₃0.le h3
                  linarith
                calc _ ≤ ∑ θ : Θ, r₀ / (nΘ + 1) := Finset.sum_le_sum (fun θ _ => h1 θ)
                  _ = nΘ * (r₀ / (nΘ + 1)) := by simp [hnΘ]
                  _ ≤ r₀ := by
                      rw [mul_div_assoc', div_le_iff₀ (by positivity)]; linarith
              have hw00 : w 0 = 1 := by simp [hw]
              have htk00 : tk 0 = 0 := by simp [htk]
              rw [hw00, htk00, max_eq_right (by linarith)]
              ring
            rw [hV0, zero_add]
            have h1 : ((2 ^ n : ℕ) : ℝ) * (h * c1 / N + c2 * h ^ 2) = T * c1 / N + T * c2 * h := by
              push_cast
              rw [← hhT]; ring
            rw [h1]
            have h4 : T * c1 / N + T * c2 * h ≤ (T * c1 + 1) / N := by rw [add_div]; linarith [hhc]
            calc (T * c1 / N + T * c2 * h) / a ≤ ((T * c1 + 1) / N) / a :=
                  div_le_div_of_nonneg_right h4 ha0.le
              _ = C / N := by rw [hC]; ring
        -- dyadic grid events on [0, u+1]
        set E : (N : ℕ) → ℕ → Set (Ω N) := fun N n => {ω | ∃ k : ℕ, k ≤ 2 ^ n ∧
          δ < ‖normalized (F N) (X N (k * (u + 1) / 2 ^ n) ω) - s (k * (u + 1) / 2 ^ n)‖} with hE
        -- core estimate (Kurtz with Chebyshev/Kolmogorov): uniform over fine grids
        have core : ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ n₀ : ℕ, ∀ n ≥ n₀,
            (μ N).real (E N n) ≤ C / N := by
          have hfdd : ∀ N n (p : Fin (2 ^ n + 1) → MarketState (F N)),
              (μ N).real {ω | ∀ i : Fin (2 ^ n + 1), X N (((i : ℕ) : ℝ) * (u + 1) / 2 ^ n) ω = p i} =
              MissionAbort.pathWeight (fun σ => if σ = σ₀ N then (1 : ℝ) else 0)
                (generator M hM (F N) tau)
                (fun i : Fin (2 ^ n + 1) => ((i : ℕ) : ℝ) * (u + 1) / 2 ^ n) p := by
            intro N n p
            have h := (hchain N).1
            refine h (2 ^ n) (fun i : Fin (2 ^ n + 1) => ((i : ℕ) : ℝ) * (u + 1) / 2 ^ n) p
              (by simp) ?_ ?_
            · intro i j hij
              have hu1 : (0 : ℝ) < u + 1 := by linarith
              have : ((i : ℕ) : ℝ) < (j : ℕ) := by exact_mod_cast hij
              dsimp only
              apply div_lt_div_of_pos_right _ (by positivity)
              exact mul_lt_mul_of_pos_right this hu1
            · intro i
              exact Set.mem_Ici.mpr (by have : (0:ℝ) ≤ u + 1 := by linarith
                                        positivity)
          have hEsum : ∀ N n, (μ N).real (E N n) = ∑ p ∈ Finset.univ.filter
              (fun p : Fin (2 ^ n + 1) → MarketState (F N) => ∃ i : Fin (2 ^ n + 1),
                δ < ‖normalized (F N) (p i) - s (((i : ℕ) : ℝ) * (u + 1) / 2 ^ n)‖),
              MissionAbort.pathWeight (fun σ => if σ = σ₀ N then (1 : ℝ) else 0)
                (generator M hM (F N) tau)
                (fun i : Fin (2 ^ n + 1) => ((i : ℕ) : ℝ) * (u + 1) / 2 ^ n) p := by
            intro N n
            have hset : E N n = ⋃ p ∈ Finset.univ.filter
                (fun p : Fin (2 ^ n + 1) → MarketState (F N) => ∃ i : Fin (2 ^ n + 1),
                  δ < ‖normalized (F N) (p i) - s (((i : ℕ) : ℝ) * (u + 1) / 2 ^ n)‖),
                {ω | ∀ i : Fin (2 ^ n + 1), X N (((i : ℕ) : ℝ) * (u + 1) / 2 ^ n) ω = p i} := by
              ext ω
              simp only [hE, Set.mem_setOf_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ,
                true_and, exists_prop]
              constructor
              · rintro ⟨k, hk, hk'⟩
                refine ⟨fun i => X N (((i : ℕ) : ℝ) * (u + 1) / 2 ^ n) ω,
                  ⟨⟨k, by omega⟩, by simpa using hk'⟩, fun i => rfl⟩
              · rintro ⟨p, ⟨i, hi⟩, hp⟩
                refine ⟨i, by omega, ?_⟩
                rw [hp i]; exact hi
            rw [hset, measureReal_biUnion_finset]
            · exact Finset.sum_congr rfl (fun p _ => hfdd N n p)
            · intro p _ q _ hpq
              refine Set.disjoint_left.mpr (fun ω h1 h2 => hpq ?_)
              funext i; rw [← h1 i, ← h2 i]
            · intro p _
              have : {ω | ∀ i : Fin (2 ^ n + 1), X N (((i : ℕ) : ℝ) * (u + 1) / 2 ^ n) ω = p i} =
                  ⋂ i : Fin (2 ^ n + 1), X N (((i : ℕ) : ℝ) * (u + 1) / 2 ^ n) ⁻¹' {p i} := by
                ext ω; simp
              rw [this]
              refine MeasurableSet.iInter (fun i => ?_)
              exact ((hchain N).2.1 _ (by have : (0:ℝ) ≤ u + 1 := by linarith
                                          positivity)) (measurableSet_singleton _)
          -- the finite-path estimate: a discrete-time Markov chain with transition exp(hQ)
          have hpath : ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ n₀ : ℕ, ∀ n ≥ n₀,
              ∑ p ∈ Finset.univ.filter
                (fun p : Fin (2 ^ n + 1) → MarketState (F N) => ∃ i : Fin (2 ^ n + 1),
                  δ < ‖normalized (F N) (p i) - s (((i : ℕ) : ℝ) * (u + 1) / 2 ^ n)‖),
                MissionAbort.pathWeight (fun σ => if σ = σ₀ N then (1 : ℝ) else 0)
                  (generator M hM (F N) tau)
                  (fun i : Fin (2 ^ n + 1) => ((i : ℕ) : ℝ) * (u + 1) / 2 ^ n) p ≤ C / N := by
            have ville : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (P : ι → ι → ℝ), (∀ i j, 0 ≤ P i j) →
                (∀ i, ∑ j, P i j = 1) → ∀ (a e : ℝ), 0 < a → 0 ≤ e → ∀ (K : ℕ) (V : ℕ → ι → ℝ),
                (∀ k i, 0 ≤ V k i) → (∀ k i, ∑ j, P i j * V (k+1) j ≤ V k i + e) → ∀ i0 : ι,
                ∑ q : Fin (K+1) → ι, (if q 0 = i0 then (1:ℝ) else 0) *
                  (∏ i : Fin K, P (q i.castSucc) (q i.succ)) *
                  (if ∃ k : Fin (K+1), a ≤ V k (q k) then 1 else 0) ≤ (V 0 i0 + K * e) / a := by
              intro ι _ _ P hP0 hP1 a e ha he
              classical
              -- total mass
              have mass : ∀ (K : ℕ) (i0 : ι), ∑ q : Fin (K+1) → ι, (if q 0 = i0 then (1:ℝ) else 0) *
                  (∏ i : Fin K, P (q i.castSucc) (q i.succ)) = 1 := by
                intro K
                induction K with
                | zero =>
                  intro i0
                  rw [Finset.sum_eq_single (fun _ => i0)]
                  · simp
                  · intro b _ hb
                    have : b 0 ≠ i0 := by
                      intro h; apply hb; funext x; rw [Fin.fin_one_eq_zero x]; exact h
                    simp [this]
                  · simp
                | succ K ih =>
                  intro i0
                  rw [← (Fin.consEquiv (fun _ => ι)).sum_comp, Fintype.sum_prod_type]
                  simp only [Fin.consEquiv_apply, Fin.cons_zero]
                  rw [Finset.sum_eq_single i0 (fun b _ hb => by simp [hb]) (by simp)]
                  simp only [if_true, one_mul]
                  have : ∀ q : Fin (K+1) → ι, (∏ i : Fin (K+1),
                      P ((Fin.cons i0 q : Fin (K+2) → ι) i.castSucc) ((Fin.cons i0 q : Fin (K+2) → ι) i.succ))
                      = P i0 (q 0) * ∏ i : Fin K, P (q i.castSucc) (q i.succ) := by
                    intro q
                    rw [Fin.prod_univ_succ]
                    simp [Fin.cons_succ]
                  simp_rw [this]
                  calc ∑ q : Fin (K+1) → ι, P i0 (q 0) * ∏ i : Fin K, P (q i.castSucc) (q i.succ)
                      = ∑ j, P i0 j * ∑ q : Fin (K+1) → ι, (if q 0 = j then (1:ℝ) else 0) *
                          (∏ i : Fin K, P (q i.castSucc) (q i.succ)) := by
                        simp_rw [Finset.mul_sum]
                        rw [Finset.sum_comm]
                        refine Finset.sum_congr rfl (fun q _ => ?_)
                        rw [Finset.sum_eq_single (q 0) (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
                        simp
                    _ = ∑ j, P i0 j * 1 := by
                        refine Finset.sum_congr rfl (fun j _ => ?_)
                        rw [ih j]
                    _ = 1 := by simp [hP1]
              intro K
              induction K with
              | zero =>
                intro V hV hsup i0
                rw [Finset.sum_eq_single (fun _ => i0)]
                · simp only [if_true, one_mul, Finset.univ_eq_empty, Finset.prod_empty]
                  split_ifs with h
                  · obtain ⟨k, hk⟩ := h
                    have : k = 0 := Fin.fin_one_eq_zero k
                    subst this
                    simp only [Nat.cast_zero, zero_mul, add_zero]
                    rw [le_div_iff₀ ha]; simpa using hk
                  · simp only [Nat.cast_zero, zero_mul, add_zero]
                    exact div_nonneg (hV 0 i0) ha.le
                · intro b _ hb
                  have : b 0 ≠ i0 := by
                    intro h; apply hb; funext x; rw [Fin.fin_one_eq_zero x]; exact h
                  simp [this]
                · simp
              | succ K ih =>
                intro V hV hsup i0
                have hprod : ∀ q : Fin (K+1) → ι, (∏ i : Fin (K+1),
                    P ((Fin.cons i0 q : Fin (K+2) → ι) i.castSucc) ((Fin.cons i0 q : Fin (K+2) → ι) i.succ))
                    = P i0 (q 0) * ∏ i : Fin K, P (q i.castSucc) (q i.succ) := by
                  intro q
                  rw [Fin.prod_univ_succ]
                  simp [Fin.cons_succ]
                have hwnn : ∀ (K : ℕ) (q : Fin (K+1) → ι), 0 ≤ ∏ i : Fin K, P (q i.castSucc) (q i.succ) :=
                  fun K q => Finset.prod_nonneg (fun i _ => hP0 _ _)
                by_cases h0 : a ≤ V 0 i0
                · calc _ ≤ ∑ q : Fin (K+2) → ι, (if q 0 = i0 then (1:ℝ) else 0) *
                          (∏ i : Fin (K+1), P (q i.castSucc) (q i.succ)) := by
                        refine Finset.sum_le_sum (fun q _ => ?_)
                        have h1 : 0 ≤ (if q 0 = i0 then (1:ℝ) else 0) *
                          (∏ i : Fin (K+1), P (q i.castSucc) (q i.succ)) :=
                          mul_nonneg (by split_ifs <;> norm_num) (hwnn _ q)
                        split_ifs <;> simp [hwnn _ q]
                    _ = 1 := mass (K+1) i0
                    _ ≤ V 0 i0 / a := by rw [le_div_iff₀ ha]; linarith
                    _ ≤ _ := by
                        apply div_le_div_of_nonneg_right _ ha.le
                        have : (0:ℝ) ≤ ((K+1 : ℕ) : ℝ) * e := by positivity
                        linarith
                · have ih' := ih (fun k => V (k+1)) (fun k i => hV _ _) (fun k i => hsup (k+1) i)
                  rw [← (Fin.consEquiv (fun _ => ι)).sum_comp, Fintype.sum_prod_type]
                  simp only [Fin.consEquiv_apply, Fin.cons_zero]
                  rw [Finset.sum_eq_single i0 (fun b _ hb => by simp [hb]) (by simp)]
                  simp only [if_true, one_mul]
                  have hev : ∀ q : Fin (K+1) → ι, (∃ k : Fin (K+2), a ≤ V k ((Fin.cons i0 q : Fin (K+2) → ι) k))
                      ↔ ∃ k : Fin (K+1), a ≤ V (k+1) (q k) := by
                    intro q
                    rw [Fin.exists_fin_succ]
                    simp [Fin.cons_succ, h0]
                  simp_rw [hprod, hev]
                  calc ∑ q : Fin (K+1) → ι, P i0 (q 0) * (∏ i : Fin K, P (q i.castSucc) (q i.succ)) *
                        (if ∃ k : Fin (K+1), a ≤ V (k+1) (q k) then (1:ℝ) else 0)
                      = ∑ j, P i0 j * ∑ q : Fin (K+1) → ι, (if q 0 = j then (1:ℝ) else 0) *
                          (∏ i : Fin K, P (q i.castSucc) (q i.succ)) *
                          (if ∃ k : Fin (K+1), a ≤ V (k+1) (q k) then (1:ℝ) else 0) := by
                        simp_rw [Finset.mul_sum]
                        rw [Finset.sum_comm]
                        refine Finset.sum_congr rfl (fun q _ => ?_)
                        rw [Finset.sum_eq_single (q 0) (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
                        simp only [if_true, mul_one]; ring
                    _ ≤ ∑ j, P i0 j * ((V 1 j + K * e) / a) := by
                        refine Finset.sum_le_sum (fun j _ => ?_)
                        exact mul_le_mul_of_nonneg_left (by simpa using ih' j) (hP0 _ _)
                    _ = ((∑ j, P i0 j * V 1 j) + K * e) / a := by
                        simp_rw [mul_div_assoc', ← Finset.sum_div, mul_add, Finset.sum_add_distrib,
                          ← Finset.sum_mul, hP1, one_mul]
                    _ ≤ _ := by
                        apply div_le_div_of_nonneg_right _ ha.le
                        have := hsup 0 i0
                        push_cast
                        simp only [zero_add] at this
                        linarith

            have stoch : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι ℝ),
                (∀ i j, i ≠ j → 0 ≤ Q i j) → (∀ i, ∑ j, Q i j = 0) → ∀ h : ℝ, 0 ≤ h →
                (∀ i j, 0 ≤ (NormedSpace.exp (h • Q)) i j) ∧ ∀ i, ∑ j, (NormedSpace.exp (h • Q)) i j = 1 := by
              intro ι _ _ Q hoff hrow h hh
              have hsum : ∀ A : Matrix ι ι ℝ,
                  HasSum (fun n => ((n.factorial : ℝ)⁻¹) • A ^ n) (NormedSpace.exp A) := by
                intro A
                letI : NormedRing (Matrix ι ι ℝ) := Matrix.linftyOpNormedRing
                letI : NormedAlgebra ℝ (Matrix ι ι ℝ) := Matrix.linftyOpNormedAlgebra
                exact NormedSpace.exp_series_hasSum_exp' A
              have entry : ∀ (A : Matrix ι ι ℝ) i j,
                  HasSum (fun n => ((n.factorial : ℝ)⁻¹) * (A ^ n) i j) (NormedSpace.exp A i j) := by
                intro A i j
                have h1 := Pi.hasSum.mp (hsum A) i
                have h2 := Pi.hasSum.mp h1 j
                simpa using h2
              constructor
              · set c : ℝ := ∑ i, |Q i i| with hc
                set B : Matrix ι ι ℝ := Q + c • (1 : Matrix ι ι ℝ) with hB
                have hBnn : ∀ i j, 0 ≤ B i j := by
                  intro i j
                  simp only [hB, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
                  by_cases hij : i = j
                  · subst hij
                    simp only [if_true, mul_one]
                    have : |Q i i| ≤ c := Finset.single_le_sum (f := fun i => |Q i i|)
                      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
                    have := neg_abs_le (Q i i)
                    linarith
                  · simp [hij, hoff i j hij]
                have hpow : ∀ (n : ℕ) i j, 0 ≤ ((h • B) ^ n) i j := by
                  intro n
                  induction n with
                  | zero => intro i j; simp only [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
                  | succ n ih =>
                    intro i j
                    rw [pow_succ, Matrix.mul_apply]
                    exact Finset.sum_nonneg (fun k _ => mul_nonneg (ih i k)
                      (by simp only [Matrix.smul_apply, smul_eq_mul]; exact mul_nonneg hh (hBnn k j)))
                have hexpB : ∀ i j, 0 ≤ NormedSpace.exp (h • B) i j := fun i j =>
                  (entry (h • B) i j).nonneg (fun n => mul_nonneg (by positivity) (hpow n i j))
                have hsplit : h • Q = h • B + Matrix.diagonal (fun _ => -(h * c)) := by
                  ext i j
                  simp only [hB, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
                    Matrix.diagonal_apply]
                  split_ifs <;> ring
                have hcomm : Commute (h • B) (Matrix.diagonal (fun _ : ι => -(h * c))) := by
                  have : Matrix.diagonal (fun _ : ι => -(h * c)) = (-(h * c)) • (1 : Matrix ι ι ℝ) := by
                    ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
                  rw [this]
                  exact (Commute.one_right _).smul_right _
                intro i j
                rw [hsplit, Matrix.exp_add_of_commute _ _ hcomm, Matrix.exp_diagonal, Matrix.mul_diagonal]
                refine mul_nonneg (hexpB i j) ?_
                rw [Pi.exp_def]; dsimp only; rw [← Real.exp_eq_exp_ℝ]
                exact (Real.exp_pos _).le
              · set J : Matrix ι ι ℝ := Matrix.of (fun _ _ => (1:ℝ)) with hJ
                have hQJ : (h • Q) * J = 0 := by
                  ext i j
                  simp [hJ, Matrix.mul_apply, ← Finset.mul_sum, hrow]
                have h1 := (hsum (h • Q)).mul_right J
                have h2 : HasSum (fun n => ((n.factorial : ℝ)⁻¹ • (h • Q) ^ n) * J)
                    (if (0:ℕ) = 0 then J else 0) := by
                  have : (fun n => ((n.factorial : ℝ)⁻¹ • (h • Q) ^ n) * J) =
                      fun n => if n = 0 then J else 0 := by
                    funext n
                    rcases n with _ | n
                    · simp
                    · rw [if_neg (Nat.succ_ne_zero n), smul_mul_assoc, pow_succ, mul_assoc, hQJ]
                      simp
                  rw [this]
                  exact hasSum_ite_eq 0 J
                have h3 := h1.unique h2
                intro i
                have := congrFun (congrFun h3 i) i
                simpa [hJ, Matrix.mul_apply] using this

            -- (A) the grid transition matrix is stochastic
            have hstoch : ∀ N (h : ℝ), 0 ≤ h →
                (∀ σ η, 0 ≤ (NormedSpace.exp (h • generator M hM (F N) tau)) σ η) ∧
                ∀ σ, ∑ η, (NormedSpace.exp (h • generator M hM (F N) tau)) σ η = 1 := by
              intro N h hh
              have hfc : ∀ γ θ (σ : MarketState (F N)), 0 ≤ finiteChoice M hM (F N) γ θ σ := by
                intro γ θ σ
                unfold finiteChoice
                refine Finset.sum_nonneg (fun d _ => mul_nonneg
                  (Finset.prod_nonneg (fun _ _ => measureReal_nonneg)) ?_)
                have h1 : 0 < (F N).outside γ := (F N).outside_pos γ
                have h2 : 0 ≤ ∑ θ', ((d θ' : ℕ) : ℝ) * M.sys.v γ θ' :=
                  Finset.sum_nonneg (fun θ' _ => mul_nonneg (by positivity) (hM.v_pos γ θ').le)
                exact div_nonneg (mul_nonneg (by positivity) (hM.v_pos γ θ).le) (by linarith)
              have hoffnn : ∀ σ η : MarketState (F N), 0 ≤ offRate M hM (F N) tau σ η := by
                intro σ η
                unfold offRate
                refine Finset.sum_nonneg (fun θ _ => ?_)
                split_ifs
                · have : ((σ θ : ℕ) : ℝ) ≤ (F N).m θ := by exact_mod_cast Nat.lt_succ_iff.mp (σ θ).isLt
                  exact mul_nonneg (by linarith) (mul_nonneg htau.le (hM.nu_pos θ).le)
                · exact Finset.sum_nonneg (fun γ _ => mul_nonneg ((F N).arrival_pos γ).le (hfc γ θ σ))
                · exact le_rfl
              refine stoch (MarketState (F N)) (generator M hM (F N) tau) ?_ ?_ h hh
              · intro σ η hne
                simp only [generator, if_neg hne]
                exact hoffnn σ η
              · intro σ
                simp only [generator]
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ σ), if_pos rfl,
                  ← Finset.add_sum_erase _ _ (Finset.mem_univ σ), if_pos rfl, zero_add]
                rw [Finset.sum_congr rfl (fun η hη => if_neg (Ne.symm (Finset.ne_of_mem_erase hη))),
                  Finset.sum_congr rfl (fun η hη => if_neg (Finset.ne_of_mem_erase hη))]
                ring
            obtain ⟨C, N₀, hC⟩ := hlyap
            refine ⟨C, N₀, fun N hN => ?_⟩
            obtain ⟨n₀, hn₀⟩ := hC N hN
            refine ⟨n₀, fun n hn => ?_⟩
            obtain ⟨V, a, e, ha, he, hV, hsup, hev, hfin⟩ := hn₀ n hn
            have hh : (0:ℝ) ≤ (u + 1) / 2 ^ n := by
              have : (0:ℝ) ≤ u + 1 := by linarith
              positivity
            obtain ⟨hP0, hP1⟩ := hstoch N _ hh
            have hv := ville (MarketState (F N))
              (fun σ η => (NormedSpace.exp (((u + 1) / 2 ^ n) • generator M hM (F N) tau)) σ η)
              hP0 hP1 a e ha he (2 ^ n) V hV hsup (σ₀ N)
            refine le_trans ?_ (hv.trans hfin)
            rw [Finset.sum_filter]
            refine Finset.sum_le_sum (fun p _ => ?_)
            have hw : MissionAbort.pathWeight (fun σ => if σ = σ₀ N then (1 : ℝ) else 0)
                (generator M hM (F N) tau)
                (fun i : Fin (2 ^ n + 1) => ((i : ℕ) : ℝ) * (u + 1) / 2 ^ n) p =
                (if p 0 = σ₀ N then (1:ℝ) else 0) * ∏ i : Fin (2 ^ n),
                  (NormedSpace.exp (((u + 1) / 2 ^ n) • generator M hM (F N) tau))
                    (p i.castSucc) (p i.succ) := by
              unfold MissionAbort.pathWeight
              congr 1
              refine Finset.prod_congr rfl (fun i _ => ?_)
              have : (((i.succ : Fin (2 ^ n + 1)) : ℕ) : ℝ) * (u + 1) / 2 ^ n -
                  (((i.castSucc : Fin (2 ^ n + 1)) : ℕ) : ℝ) * (u + 1) / 2 ^ n = (u + 1) / 2 ^ n := by
                simp only [Fin.val_succ, Fin.coe_castSucc]
                push_cast; ring
              rw [this]
            rw [hw]
            have hwn : 0 ≤ (if p 0 = σ₀ N then (1:ℝ) else 0) * ∏ i : Fin (2 ^ n),
                  (NormedSpace.exp (((u + 1) / 2 ^ n) • generator M hM (F N) tau))
                    (p i.castSucc) (p i.succ) :=
              mul_nonneg (by split_ifs <;> norm_num) (Finset.prod_nonneg (fun i _ => hP0 _ _))
            by_cases h1 : ∃ i : Fin (2 ^ n + 1),
                δ < ‖normalized (F N) (p i) - s (((i : ℕ) : ℝ) * (u + 1) / 2 ^ n)‖
            · have h2 : ∃ k : Fin (2 ^ n + 1), a ≤ V k (p k) := by
                obtain ⟨i, hi⟩ := h1
                exact ⟨i, hev i (by omega) _ hi⟩
              rw [if_pos h1, if_pos h2, mul_one]
            · rw [if_neg h1]
              exact mul_nonneg hwn (by split_ifs <;> norm_num)
          obtain ⟨C, N₀, hC⟩ := hpath
          refine ⟨C, N₀, fun N hN => ?_⟩
          obtain ⟨n₀, hn₀⟩ := hC N hN
          exact ⟨n₀, fun n hn => (hEsum N n).le.trans (hn₀ n hn)⟩
        -- continuity of s on [0, ∞)
        have hscont : ∀ t, 0 ≤ t → ContinuousWithinAt s (Set.Ici t) t := by
          intro t ht
          have h1 : ∀ θ, ContinuousWithinAt (fun r => s r θ) (Set.Ici t) t := fun θ =>
            ((hs.2 θ t ht).continuousWithinAt).mono (Set.Ici_subset_Ici.mpr ht)
          exact continuousWithinAt_pi.mpr h1
        have hmono : ∀ N, Monotone (E N) := by
          intro N
          refine monotone_nat_of_le_succ (fun n => ?_)
          rintro ω ⟨k, hk, hk'⟩
          refine ⟨2 * k, by rw [pow_succ]; omega, ?_⟩
          have : ((2 * k : ℕ) : ℝ) * (u + 1) / 2 ^ (n + 1) = k * (u + 1) / 2 ^ n := by
            push_cast; rw [pow_succ]; field_simp
          rw [this]; exact hk'
        have hcover : ∀ N, {ω | ∃ t ∈ Set.Icc 0 u,
              δ < ‖normalized (F N) (X N t ω) - s t‖} ⊆ ⋃ n, E N n := by
          intro N ω ⟨t, ⟨ht0, htu⟩, hδt⟩
          have hc : ContinuousWithinAt (fun r => ‖normalized (F N) (X N r ω) - s r‖) (Set.Ici t) t :=
            (((hchain N).2.2 ω t ht0).sub (hscont t ht0)).norm
          have hev : ∀ᶠ r in 𝓝[Set.Ici t] t, δ < ‖normalized (F N) (X N r ω) - s r‖ :=
            hc.eventually (lt_mem_nhds hδt)
          rcases (Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev)) with ⟨ε, hε, hεr⟩
          have hu1 : (0 : ℝ) < u + 1 := by linarith
          obtain ⟨n, hn⟩ : ∃ n : ℕ, (u + 1) / ε < 2 ^ n := pow_unbounded_of_one_lt _ (by norm_num)
          have h2n : (0 : ℝ) < 2 ^ n := by positivity
          set k := ⌈t * 2 ^ n / (u + 1)⌉₊ with hk
          have hk1 : t * 2 ^ n / (u + 1) ≤ k := Nat.le_ceil _
          have hk2 : (k : ℝ) < t * 2 ^ n / (u + 1) + 1 := Nat.ceil_lt_add_one (by positivity)
          have hkle : k ≤ 2 ^ n := by
            have : t * 2 ^ n / (u + 1) < 2 ^ n := by
              rw [div_lt_iff₀ hu1]; nlinarith
            have : (k : ℝ) ≤ 2 ^ n := by
              rw [hk]; exact_mod_cast (Nat.ceil_le.mpr (by exact_mod_cast this.le) : _)
            exact_mod_cast this
          refine Set.mem_iUnion.mpr ⟨n, k, hkle, ?_⟩
          apply hεr
          · rw [Real.dist_eq, abs_lt]
            constructor
            · have : t ≤ k * (u + 1) / 2 ^ n := by
                rw [le_div_iff₀ h2n]; rw [div_le_iff₀ hu1] at hk1; linarith
              linarith
            · have : k * (u + 1) / 2 ^ n < t + ε := by
                rw [div_lt_iff₀ h2n]
                have h3 : (u + 1) < 2 ^ n * ε := by rwa [div_lt_iff₀ hε] at hn
                have h4 : (k : ℝ) * (u + 1) < (t * 2 ^ n / (u + 1) + 1) * (u + 1) :=
                  mul_lt_mul_of_pos_right hk2 hu1
                rw [add_mul, div_mul_cancel₀ _ hu1.ne'] at h4
                nlinarith
              linarith
          · show t ≤ k * (u + 1) / 2 ^ n
            rw [le_div_iff₀ h2n]; rw [div_le_iff₀ hu1] at hk1; linarith
        obtain ⟨C, N₀, hC⟩ := core
        refine Asymptotics.IsBigO.of_bound C ?_
        filter_upwards [eventually_ge_atTop (max N₀ 1)] with N hN
        have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast le_of_max_le_right hN
        obtain ⟨n₀, hn₀⟩ := hC N (le_of_max_le_left hN)
        have hCnn : 0 ≤ C / N := le_trans measureReal_nonneg (hn₀ n₀ le_rfl)
        have hbound : (μ N) (⋃ n, E N n) ≤ ENNReal.ofReal (C / N) := by
          rw [(hmono N).measure_iUnion]
          refine iSup_le fun n => ?_
          have hle : (μ N) (E N n) ≤ (μ N) (E N (max n n₀)) := measure_mono (hmono N (le_max_left _ _))
          refine hle.trans ?_
          rw [← ENNReal.ofReal_toReal (measure_ne_top (μ N) _)]
          exact ENNReal.ofReal_le_ofReal (hn₀ _ (le_max_right _ _))
        have hfin : (μ N).real {ω | ∃ t ∈ Set.Icc 0 u,
              δ < ‖normalized (F N) (X N t ω) - s t‖} ≤ C / N := by
          rw [Measure.real]
          refine ENNReal.toReal_le_of_le_ofReal hCnn ((measure_mono (hcover N)).trans hbound)
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg,
          abs_of_pos (by positivity : (0:ℝ) < 1 / N)]
        calc _ ≤ C / N := hfin
          _ = C * (1 / N) := by ring)
