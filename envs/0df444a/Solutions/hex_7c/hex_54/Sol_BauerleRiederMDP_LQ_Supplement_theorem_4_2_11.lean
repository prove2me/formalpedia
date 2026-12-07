-- Prove2me | solution 1 for BauerleRiederMDP.LQ.Supplement.theorem_4_2_11
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T08:02:30.332985+00:00
-- url     : https://prove2.me/submissions/5a72c2bd-f245-45ea-8f27-a0ff656c5e88

import Mathlib
import Definitions.hex_b3.hex_2a.Def_BauerleRiederMDP_RegimeSwitching_eint
import Definitions.hex_05.hex_7a.Def_BauerleRiederMDP_NoArbitrage_IsUtilityFunction
import Definitions.hex_1c.hex_da.Def_BauerleRiederMDP_PartialObs_S0
import Definitions.hex_1d.hex_c0.Def_BauerleRiederMDP_LQ_Supplement_TWMarket
import Definitions.hex_fd.hex_76.Def_BauerleRiederMDP_LQ_Supplement_TWMarket_FM
import Definitions.hex_be.hex_8b.Def_BauerleRiederMDP_LQ_Supplement_TWMarket_wealth
import Definitions.hex_ca.hex_8a.Def_BauerleRiederMDP_LQ_Supplement_TWMarket_D
import Definitions.hex_51.hex_b7.Def_BauerleRiederMDP_LQ_Supplement_TWMarket_IsPolicy
import Definitions.hex_b7.hex_60.Def_BauerleRiederMDP_LQ_Supplement_TWMarket_Vpi
import Definitions.hex_29.hex_2e.Def_BauerleRiederMDP_LQ_Supplement_TWMarket_V
import Definitions.hex_4c.hex_35.Def_BauerleRiederMDP_LQ_Supplement_TWMarket_bellmanQ
import Definitions.hex_4a.hex_09.Def_BauerleRiederMDP_LQ_Supplement_TWMarket_IsMaximizer
import Definitions.hex_6d.hex_04.Def_BauerleRiederMDP_LQ_Supplement_TWMarket_powerValue

open MeasureTheory
open BauerleRiederMDP.PartialObs (S0)

open BauerleRiederMDP
open BauerleRiederMDP.LQ
open BauerleRiederMDP.LQ.Supplement

/-- **Theorem 4.2.11** (Bäuerle & Rieder, *Markov Decision Processes with Applications to Finance*
(2011), Theorem 4.2.11, p.88, PDF 102, with the model of p.88). Let `U(x) = (x + b)^γ` be the
HARA-utility with `b ≥ 0` and `0 < γ < 1`, so `dom U = {x | x + b ≥ 0}`; let
`E_n := {x ∈ ℝ | x S^0_N/S^0_n + b ≥ 0}` and
`D_n(x) := {a ∈ ℝ^d | (1 + i_{n+1})(x + a · R_{n+1}) ∈ E_{n+1} ℙ-a.s.}`, `x ∈ E_n`. Then:
a) the value functions are `V_n(x) = d_n (x S^0_N/S^0_n + b)^γ`, `x ∈ E_n`, with `d_N = 1` and
`d_n = ∏_{k=n}^{N−1} v_k`, where `v_n` is the value of problem (4.7);
b) the optimal amounts invested in the stocks are `f*_n(x) = α*_n (x + b S^0_n/S^0_N)`, `x ∈ E_n`,
where `α*_n` is the optimal solution of problem (4.7); the optimal portfolio strategy is
`(f*_0, …, f*_{N−1})`.

**Formalization Note.** Assumption (FM) of §4.2 is in force ("Throughout we suppose that Assumption
(FM) is valid", p.83). The state sets are those of p.88, not `dom U` at every stage. `v_k` is
`powerValue` in `[0, ∞]`; part a) includes that each `v_k` is finite, so `toReal` loses nothing.
"The optimal solution" `α*_n` of (4.7) is any maximizer (it exists by Theorem 4.1.1, which is
included); b) is stated for every choice. `b = 0` is allowed. Optimality means
`V_{0π}(x) = V_0(x)` for `x ∈ E_0`. -/
theorem solution {d N : ℕ} (Mk : TWMarket d) (hFM : Mk.FM N) (b γ : ℝ) (hb : 0 ≤ b)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    let U : ℝ → ℝ := fun x => (x + b) ^ γ
    let Es : ℕ → Set ℝ := fun n => {x | x * (S0 Mk.i N / S0 Mk.i n) + b ≥ 0}
    let A : ℕ → Set (Fin d → ℝ) := fun n =>
      {α | ∀ᵐ z ∂(Mk.ν (n + 1) : Measure (Fin d → ℝ)), 0 ≤ 1 + α ⬝ᵥ z}
    (∀ k < N, Mk.powerValue γ k ≠ ⊤) ∧
    (∀ n ≤ N, ∀ x ∈ Es n, Mk.V Es U N n x =
      (((∏ k ∈ Finset.Ico n N, (Mk.powerValue γ k).toReal) *
        (x * (S0 Mk.i N / S0 Mk.i n) + b) ^ γ : ℝ) : EReal)) ∧
    (∀ n < N, ∃ α ∈ A n, ∫⁻ z, ENNReal.ofReal ((1 + α ⬝ᵥ z) ^ γ)
      ∂(Mk.ν (n + 1) : Measure (Fin d → ℝ)) = Mk.powerValue γ n) ∧
    ∀ αstar : ℕ → Fin d → ℝ,
      (∀ n < N, αstar n ∈ A n ∧ ∫⁻ z, ENNReal.ofReal ((1 + αstar n ⬝ᵥ z) ^ γ)
        ∂(Mk.ν (n + 1) : Measure (Fin d → ℝ)) = Mk.powerValue γ n) →
      Mk.IsPolicy Es N (fun n x => (x + b * (S0 Mk.i n / S0 Mk.i N)) • αstar n) ∧
        ∀ x ∈ Es 0, Mk.Vpi U N (fun n x => (x + b * (S0 Mk.i n / S0 Mk.i N)) • αstar n) 0 x =
          Mk.V Es U N 0 x := by
            intro U Es A
            have hstepA : ∀ (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ],
              (∀ φ : Fin d → ℝ, (∀ᵐ z ∂μ, 0 ≤ φ ⬝ᵥ z) → ∀ᵐ z ∂μ, φ ⬝ᵥ z = 0) →
              (∫⁻ z, ‖z‖ₑ ∂μ < ⊤) →
              ∃ α ∈ {α : Fin d → ℝ | ∀ᵐ z ∂μ, 0 ≤ 1 + α ⬝ᵥ z},
                (∀ β ∈ {α : Fin d → ℝ | ∀ᵐ z ∂μ, 0 ≤ 1 + α ⬝ᵥ z},
                  ∫⁻ z, ENNReal.ofReal ((1 + β ⬝ᵥ z) ^ γ) ∂μ ≤ ∫⁻ z, ENNReal.ofReal ((1 + α ⬝ᵥ z) ^ γ) ∂μ) ∧
                ∫⁻ z, ENNReal.ofReal ((1 + α ⬝ᵥ z) ^ γ) ∂μ < ⊤ := by
              intro μ _ hNA hint
              set Aset := {α : Fin d → ℝ | ∀ᵐ z ∂μ, 0 ≤ 1 + α ⬝ᵥ z} with hAset
              have hzi : Integrable (fun z : Fin d → ℝ => ‖z‖) μ := by
                refine ⟨continuous_norm.aestronglyMeasurable, ?_⟩
                simpa [HasFiniteIntegral] using hint
              have hdot : ∀ α z : Fin d → ℝ, |α ⬝ᵥ z| ≤ d * ‖α‖ * ‖z‖ := by
                intro α z
                unfold dotProduct
                calc |∑ i, α i * z i| ≤ ∑ i, |α i * z i| := Finset.abs_sum_le_sum_abs _ _
                  _ ≤ ∑ i : Fin d, ‖α‖ * ‖z‖ := by
                      apply Finset.sum_le_sum; intro i _; rw [abs_mul]
                      exact mul_le_mul (norm_le_pi_norm α i) (norm_le_pi_norm z i) (abs_nonneg _) (norm_nonneg _)
                  _ = d * ‖α‖ * ‖z‖ := by simp; ring
              have hcontdot : ∀ z : Fin d → ℝ, Continuous fun α : Fin d → ℝ => α ⬝ᵥ z :=
                fun z => continuous_id.dotProduct continuous_const
              have hcontdot' : ∀ α : Fin d → ℝ, Continuous fun z : Fin d → ℝ => α ⬝ᵥ z :=
                fun α => continuous_const.dotProduct continuous_id
              have hcont : ∀ g : ℝ → ℝ, Continuous g → (∀ t, |g t| ≤ 2 + |t|) → ∀ R : ℝ,
                  ContinuousOn (fun α : Fin d → ℝ => ∫ z, g (α ⬝ᵥ z) ∂μ) (Metric.closedBall 0 R) := by
                intro g hg hgb R
                refine continuousOn_of_dominated (bound := fun z => 2 + d * R * ‖z‖) ?_ ?_ ?_ ?_
                · intro α _; exact (hg.comp (hcontdot' α)).aestronglyMeasurable
                · intro α hα; refine ae_of_all _ (fun z => ?_)
                  have hαR : ‖α‖ ≤ R := by simpa using hα
                  rw [Real.norm_eq_abs]
                  calc |g (α ⬝ᵥ z)| ≤ 2 + |α ⬝ᵥ z| := hgb _
                    _ ≤ 2 + d * R * ‖z‖ := by
                      have := hdot α z
                      have : (d:ℝ) * ‖α‖ * ‖z‖ ≤ d * R * ‖z‖ := by gcongr
                      linarith
                · exact (integrable_const 2).add (hzi.const_mul _)
                · exact ae_of_all _ (fun z => (hg.comp (hcontdot z)).continuousOn)
              have hintg : ∀ g : ℝ → ℝ, Continuous g → (∀ t, |g t| ≤ 2 + |t|) → ∀ α : Fin d → ℝ,
                  Integrable (fun z => g (α ⬝ᵥ z)) μ := by
                intro g hg hgb α
                refine Integrable.mono' ((integrable_const 2).add (hzi.const_mul (d * ‖α‖)))
                  (hg.comp (hcontdot' α)).aestronglyMeasurable (ae_of_all _ (fun z => ?_))
                rw [Real.norm_eq_abs]
                have := hgb (α ⬝ᵥ z); have := hdot α z
                simp only [Pi.add_apply]; linarith
              -- the null subspace
              let L : Submodule ℝ (Fin d → ℝ) :=
                { carrier := {φ | ∀ᵐ z ∂μ, φ ⬝ᵥ z = 0}
                  add_mem' := by
                    intro a b ha hb
                    show ∀ᵐ z ∂μ, (a + b) ⬝ᵥ z = 0
                    filter_upwards [ha, hb] with z h1 h2
                    simp [add_dotProduct, h1, h2]
                  zero_mem' := by simp
                  smul_mem' := by
                    intro c a ha
                    show ∀ᵐ z ∂μ, (c • a) ⬝ᵥ z = 0
                    filter_upwards [ha] with z h
                    simp [smul_dotProduct, h] }
              obtain ⟨W, hW⟩ := exists_isCompl L
              have hWclosed : IsClosed (W : Set (Fin d → ℝ)) := Submodule.closed_of_finiteDimensional W
              -- m
              let g2 : ℝ → ℝ := fun t => max (-t) 0
              have hg2c : Continuous g2 := by fun_prop
              have hg2b : ∀ t, |g2 t| ≤ 2 + |t| := by
                intro t; simp only [g2]; rw [abs_of_nonneg (le_max_right _ _)]
                rcases le_total (-t) 0 with h | h
                · rw [max_eq_right h]; positivity
                · rw [max_eq_left h]; have := neg_le_abs t; linarith
              let m : (Fin d → ℝ) → ℝ := fun β => ∫ z, g2 (β ⬝ᵥ z) ∂μ
              let S := (W : Set (Fin d → ℝ)) ∩ Metric.sphere 0 1
              have hScomp : IsCompact S := (isCompact_sphere 0 1).inter_left hWclosed
              have hSsub : S ⊆ Metric.closedBall 0 1 := fun β hβ => Metric.sphere_subset_closedBall hβ.2
              have hmpos : ∀ β ∈ S, 0 < m β := by
                intro β hβ
                have hnn : 0 ≤ m β := integral_nonneg (fun z => le_max_right _ _)
                refine lt_of_le_of_ne hnn (fun h0 => ?_)
                have h1 : (fun z => g2 (β ⬝ᵥ z)) =ᵐ[μ] 0 :=
                  (integral_eq_zero_iff_of_nonneg (fun z => le_max_right _ _) (hintg g2 hg2c hg2b β)).mp h0.symm
                have h2 : ∀ᵐ z ∂μ, 0 ≤ β ⬝ᵥ z := by
                  filter_upwards [h1] with z hz
                  simp only [g2, Pi.zero_apply] at hz
                  have := le_max_left (-(β ⬝ᵥ z)) 0
                  linarith
                have hL : β ∈ L := hNA β h2
                have hb0 : β ∈ L ⊓ W := Submodule.mem_inf.mpr ⟨hL, hβ.1⟩
                rw [hW.inf_eq_bot, Submodule.mem_bot] at hb0
                have := hβ.2
                rw [hb0] at this
                simp at this
              have hc : ∃ c > 0, ∀ β ∈ S, c ≤ m β := by
                rcases S.eq_empty_or_nonempty with he | hne
                · exact ⟨1, one_pos, by simp [he]⟩
                · obtain ⟨β0, hβ0, hmin⟩ := hScomp.exists_isMinOn hne ((hcont g2 hg2c hg2b 1).mono hSsub)
                  exact ⟨m β0, hmpos β0 hβ0, fun β hβ => hmin hβ⟩
              obtain ⟨c, hc0, hcS⟩ := hc
              have hmle : ∀ α ∈ Aset, m α ≤ 1 := by
                intro α hα
                calc m α ≤ ∫ z, (1 : ℝ) ∂μ := by
                      refine integral_mono_ae (hintg g2 hg2c hg2b α) (integrable_const 1) ?_
                      filter_upwards [hα] with z hz
                      simp only [g2]
                      exact max_le (by linarith) zero_le_one
                  _ = 1 := by simp
              have hmsmul : ∀ (t : ℝ), 0 ≤ t → ∀ β, m (t • β) = t * m β := by
                intro t ht β
                simp only [m, g2]
                rw [← integral_const_mul]
                congr 1; ext z
                rw [smul_dotProduct, smul_eq_mul, ← mul_zero t, ← mul_neg, mul_zero]
                rw [mul_max_of_nonneg _ _ ht, mul_zero]
              have hbound : ∀ α ∈ Aset, α ∈ W → ‖α‖ ≤ 1 / c := by
                intro α hα hαW
                by_cases h0 : α = 0
                · rw [h0, norm_zero]; positivity
                have hn : 0 < ‖α‖ := norm_pos_iff.mpr h0
                have hβS : ‖α‖⁻¹ • α ∈ S := by
                  refine ⟨W.smul_mem _ hαW, ?_⟩
                  simp [norm_smul, hn.ne']
                have h1 := hcS _ hβS
                have h2 : m α = ‖α‖ * m (‖α‖⁻¹ • α) := by
                  rw [hmsmul _ (inv_nonneg.mpr hn.le), ← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul]
                have h3 := hmle α hα
                rw [le_div_iff₀ hc0]
                nlinarith
              -- closedness of Aset
              have hAclosed : IsClosed Aset := by
                refine isClosed_of_closure_subset (fun α hα => ?_)
                obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp hα
                have : ∀ᵐ z ∂μ, ∀ k, 0 ≤ 1 + u k ⬝ᵥ z := ae_all_iff.mpr (fun k => hu k)
                show ∀ᵐ z ∂μ, 0 ≤ 1 + α ⬝ᵥ z
                filter_upwards [this] with z hz
                exact ge_of_tendsto ((continuous_const.add (hcontdot z)).continuousAt.tendsto.comp hlim)
                  (Filter.Eventually.of_forall hz)
              let K := Aset ∩ (W : Set (Fin d → ℝ))
              have hKsub : K ⊆ Metric.closedBall 0 (1 / c) := by
                intro α hα; simpa using hbound α hα.1 hα.2
              have hKcomp : IsCompact K :=
                Metric.isCompact_of_isClosed_isBounded (hAclosed.inter hWclosed)
                  (Metric.isBounded_closedBall.subset hKsub)
              have h0K : (0 : Fin d → ℝ) ∈ K := ⟨by simp [Aset], W.zero_mem⟩
              let g1 : ℝ → ℝ := fun t => (max (1 + t) 0) ^ γ
              have hg1c : Continuous g1 := by
                exact (by fun_prop : Continuous fun t : ℝ => max (1 + t) 0).rpow_const (fun _ => Or.inr hγ0.le)
              have hrpow : ∀ y : ℝ, 0 ≤ y → y ^ γ ≤ 1 + y := by
                intro y hy
                rcases le_total y 1 with h | h
                · have := Real.rpow_le_one hy h hγ0.le; linarith
                · have := Real.rpow_le_rpow_of_exponent_le h hγ1.le
                  rw [Real.rpow_one] at this; linarith
              have hg1b : ∀ t, |g1 t| ≤ 2 + |t| := by
                intro t; simp only [g1]
                rw [abs_of_nonneg (Real.rpow_nonneg (le_max_right _ _) _)]
                have := hrpow _ (le_max_right (1 + t) 0)
                have : max (1 + t) 0 ≤ 1 + |t| := max_le (by have := le_abs_self t; linarith) (by positivity)
                linarith
              let G : (Fin d → ℝ) → ℝ := fun α => ∫ z, g1 (α ⬝ᵥ z) ∂μ
              obtain ⟨αs, hαsK, hmax⟩ := hKcomp.exists_isMaxOn ⟨0, h0K⟩ ((hcont g1 hg1c hg1b (1 / c)).mono hKsub)
              have hFG : ∀ α ∈ Aset, ∫⁻ z, ENNReal.ofReal ((1 + α ⬝ᵥ z) ^ γ) ∂μ = ENNReal.ofReal (G α) := by
                intro α hα
                rw [ofReal_integral_eq_lintegral_ofReal (hintg g1 hg1c hg1b α)
                  (ae_of_all _ (fun z => Real.rpow_nonneg (le_max_right _ _) _))]
                apply lintegral_congr_ae
                filter_upwards [hα] with z hz
                simp only [g1, max_eq_left hz]
              refine ⟨αs, hαsK.1, fun β hβ => ?_, ?_⟩
              · have htop : β ∈ L ⊔ W := by rw [hW.sup_eq_top]; exact Submodule.mem_top
                obtain ⟨l, hl, w, hw, hlw⟩ := Submodule.mem_sup.mp htop
                have hdotw : ∀ᵐ z ∂μ, β ⬝ᵥ z = w ⬝ᵥ z := by
                  filter_upwards [show ∀ᵐ z ∂μ, l ⬝ᵥ z = 0 from hl] with z hz
                  rw [← hlw, add_dotProduct, hz, zero_add]
                have hwA : w ∈ Aset := by
                  show ∀ᵐ z ∂μ, 0 ≤ 1 + w ⬝ᵥ z
                  filter_upwards [hβ, hdotw] with z h1 h2
                  rwa [← h2]
                have hFw : ∫⁻ z, ENNReal.ofReal ((1 + β ⬝ᵥ z) ^ γ) ∂μ
                    = ∫⁻ z, ENNReal.ofReal ((1 + w ⬝ᵥ z) ^ γ) ∂μ := by
                  apply lintegral_congr_ae
                  filter_upwards [hdotw] with z hz
                  rw [hz]
                rw [hFw, hFG w hwA, hFG αs hαsK.1]
                exact ENNReal.ofReal_le_ofReal (hmax ⟨hwA, hw⟩)
              · rw [hFG αs hαsK.1]; exact ENNReal.ofReal_lt_top
            have hdec : ∀ (k : ℕ) (μ : Fin (k+1) → Measure (Fin d → ℝ)), (∀ i, IsProbabilityMeasure (μ i)) →
                ∀ (G : (Fin (k+1) → Fin d → ℝ) → ENNReal), Measurable G →
                ∫⁻ r, G r ∂Measure.pi μ = ∫⁻ r', ∫⁻ z, G (Fin.snoc r' z) ∂μ (Fin.last k)
                  ∂Measure.pi (fun j => μ (Fin.castSucc j)) := by
              intro k μ hμ G hG
              have e := measurePreserving_piFinSuccAbove μ (Fin.last k)
              rw [← e.symm.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
              rw [lintegral_prod_symm (fun a => G ((MeasurableEquiv.piFinSuccAbove (fun _ => Fin d → ℝ) (Fin.last k)).symm a)) ((hG.comp (MeasurableEquiv.measurable _)).aemeasurable)]
              have hsy : ∀ (y : Fin k → Fin d → ℝ) (z : Fin d → ℝ),
                  (MeasurableEquiv.piFinSuccAbove (fun _ => Fin d → ℝ) (Fin.last k)).symm (z, y) = Fin.snoc y z := by
                intro y z
                rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
                exact Fin.insertNth_last' z y
              simp only [hsy]
              simp only [Fin.succAbove_last]
            have hs : ∀ n, 0 < S0 Mk.i n := fun n =>
              Finset.prod_pos (fun k _ => by linarith [Mk.i_nonneg (k+1)])
            have hsucc : ∀ n, S0 Mk.i (n+1) = S0 Mk.i n * (1 + Mk.i (n+1)) := fun n =>
              Finset.prod_range_succ _ _
            have hi : ∀ n, 0 < 1 + Mk.i n := fun n => by linarith [Mk.i_nonneg n]
            have hpv : ∀ n < N, ∃ α ∈ A n, ∫⁻ z, ENNReal.ofReal ((1 + α ⬝ᵥ z) ^ γ)
                ∂(Mk.ν (n + 1) : Measure (Fin d → ℝ)) = Mk.powerValue γ n ∧ Mk.powerValue γ n ≠ ⊤ := by
              intro n hn
              obtain ⟨α, hα, hmax, hlt⟩ :=
                hstepA _ (hFM.1 (n+1) (by omega) (by omega)) (hFM.2 (n+1) (by omega) (by omega))
              have heq : ∫⁻ z, ENNReal.ofReal ((1 + α ⬝ᵥ z) ^ γ)
                  ∂(Mk.ν (n + 1) : Measure (Fin d → ℝ)) = Mk.powerValue γ n := by
                unfold TWMarket.powerValue
                exact le_antisymm (le_iSup₂_of_le α hα le_rfl) (iSup₂_le hmax)
              exact ⟨α, hα, heq, heq ▸ hlt.ne⟩
            have hfin : ∀ k < N, Mk.powerValue γ k ≠ ⊤ := fun k hk => (hpv k hk).choose_spec.2.2
            have hvpos : ∀ n, Mk.powerValue γ n ≠ 0 := by
              intro n
              apply ne_of_gt
              unfold TWMarket.powerValue
              refine lt_of_lt_of_le ?_ (le_iSup₂_of_le (0 : Fin d → ℝ) (by simp) le_rfl)
              simp
            let ψ : ℕ → ℝ → ENNReal := fun m x => if 0 ≤ x * (S0 Mk.i N / S0 Mk.i m) + b then
              ENNReal.ofReal ((x * (S0 Mk.i N / S0 Mk.i m) + b) ^ γ) else ⊤
            let χ : ℕ → ℝ → ENNReal := fun m x => if 0 ≤ x * (S0 Mk.i N / S0 Mk.i m) + b then
              ENNReal.ofReal ((x * (S0 Mk.i N / S0 Mk.i m) + b) ^ γ) else 0
            have hT : ∀ m x (a z : Fin d → ℝ), (1 + Mk.i (m+1)) * (x + a ⬝ᵥ z) * (S0 Mk.i N / S0 Mk.i (m+1)) + b
                = x * (S0 Mk.i N / S0 Mk.i m) + b + (S0 Mk.i N / S0 Mk.i m) * (a ⬝ᵥ z) := by
              intro m x a z
              rw [hsucc]
              have := (hs m).ne'; have := (hi (m+1)).ne'
              field_simp
              ring
            have hkey : ∀ m x (α z : Fin d → ℝ),
                (1 + Mk.i (m+1)) * (x + ((x + b * (S0 Mk.i m / S0 Mk.i N)) • α) ⬝ᵥ z)
                  * (S0 Mk.i N / S0 Mk.i (m+1)) + b
                = (x * (S0 Mk.i N / S0 Mk.i m) + b) * (1 + α ⬝ᵥ z) := by
              intro m x α z
              rw [hT, smul_dotProduct, smul_eq_mul]
              have := (hs m).ne'; have := (hs N).ne'
              field_simp
            have hup1 : ∀ m < N, ∀ x (a : Fin d → ℝ), (0 ≤ x * (S0 Mk.i N / S0 Mk.i m) + b → a ∈ Mk.D Es m x) →
                ∫⁻ z, ψ (m+1) ((1 + Mk.i (m+1)) * (x + a ⬝ᵥ z)) ∂(Mk.ν (m + 1) : Measure (Fin d → ℝ))
                  ≤ Mk.powerValue γ m * ψ m x := by
              intro m hm x a hD
              by_cases hx : 0 ≤ x * (S0 Mk.i N / S0 Mk.i m) + b
              swap
              · simp only [ψ, if_neg hx, ENNReal.mul_top (hvpos m)]; exact le_top
              have ha : ∀ᵐ z ∂(Mk.ν (m + 1) : Measure (Fin d → ℝ)),
                  0 ≤ x * (S0 Mk.i N / S0 Mk.i m) + b + (S0 Mk.i N / S0 Mk.i m) * (a ⬝ᵥ z) := by
                filter_upwards [hD hx] with z hz
                have hz' : 0 ≤ (1 + Mk.i (m+1)) * (x + a ⬝ᵥ z) * (S0 Mk.i N / S0 Mk.i (m+1)) + b := hz
                rwa [hT] at hz'
              have hcongr : ∀ᵐ z ∂(Mk.ν (m + 1) : Measure (Fin d → ℝ)),
                  ψ (m+1) ((1 + Mk.i (m+1)) * (x + a ⬝ᵥ z)) = ENNReal.ofReal
                    ((x * (S0 Mk.i N / S0 Mk.i m) + b + (S0 Mk.i N / S0 Mk.i m) * (a ⬝ᵥ z)) ^ γ) := by
                filter_upwards [ha] with z hz
                simp only [ψ]
                rw [hT, if_pos hz]
              rcases hx.lt_or_eq with hy | hy
              · let α : Fin d → ℝ := ((S0 Mk.i N / S0 Mk.i m) / (x * (S0 Mk.i N / S0 Mk.i m) + b)) • a
                have hαe : ∀ z, x * (S0 Mk.i N / S0 Mk.i m) + b + (S0 Mk.i N / S0 Mk.i m) * (a ⬝ᵥ z)
                    = (x * (S0 Mk.i N / S0 Mk.i m) + b) * (1 + α ⬝ᵥ z) := by
                  intro z
                  simp only [α, smul_dotProduct, smul_eq_mul]
                  generalize x * (S0 Mk.i N / S0 Mk.i m) + b = Y at hy ⊢
                  have := hy.ne'
                  field_simp
                have hαA : α ∈ A m := by
                  show ∀ᵐ z ∂(Mk.ν (m + 1) : Measure (Fin d → ℝ)), 0 ≤ 1 + α ⬝ᵥ z
                  filter_upwards [ha] with z hz
                  rw [hαe] at hz
                  exact nonneg_of_mul_nonneg_right (by linarith) hy
                calc ∫⁻ z, ψ (m+1) ((1 + Mk.i (m+1)) * (x + a ⬝ᵥ z)) ∂(Mk.ν (m + 1) : Measure (Fin d → ℝ))
                    = ∫⁻ z, ENNReal.ofReal ((x * (S0 Mk.i N / S0 Mk.i m) + b) ^ γ)
                        * ENNReal.ofReal ((1 + α ⬝ᵥ z) ^ γ) ∂(Mk.ν (m + 1) : Measure (Fin d → ℝ)) := by
                      apply lintegral_congr_ae
                      filter_upwards [hcongr, hαA] with z h1 h2
                      rw [h1, hαe, Real.mul_rpow hy.le h2, ENNReal.ofReal_mul (Real.rpow_nonneg hy.le _)]
                  _ = ENNReal.ofReal ((x * (S0 Mk.i N / S0 Mk.i m) + b) ^ γ)
                        * ∫⁻ z, ENNReal.ofReal ((1 + α ⬝ᵥ z) ^ γ) ∂(Mk.ν (m + 1) : Measure (Fin d → ℝ)) :=
                      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
                  _ ≤ ENNReal.ofReal ((x * (S0 Mk.i N / S0 Mk.i m) + b) ^ γ) * Mk.powerValue γ m := by
                      gcongr
                      unfold TWMarket.powerValue
                      exact le_iSup₂_of_le α hαA le_rfl
                  _ = Mk.powerValue γ m * ψ m x := by
                      simp only [ψ, if_pos hx]; rw [mul_comm]
              · have hnn : ∀ᵐ z ∂(Mk.ν (m + 1) : Measure (Fin d → ℝ)),
                    0 ≤ ((S0 Mk.i N / S0 Mk.i m) • a) ⬝ᵥ z := by
                  filter_upwards [ha] with z hz
                  rw [smul_dotProduct, smul_eq_mul]; linarith
                have h0 := hFM.1 (m+1) (by omega) (by omega) _ hnn
                calc ∫⁻ z, ψ (m+1) ((1 + Mk.i (m+1)) * (x + a ⬝ᵥ z)) ∂(Mk.ν (m + 1) : Measure (Fin d → ℝ))
                    = ∫⁻ z, 0 ∂(Mk.ν (m + 1) : Measure (Fin d → ℝ)) := by
                      apply lintegral_congr_ae
                      filter_upwards [hcongr, h0] with z h1 h2
                      rw [h1]; rw [smul_dotProduct, smul_eq_mul] at h2
                      rw [h2, ← hy, add_zero, Real.zero_rpow hγ0.ne', ENNReal.ofReal_zero]
                  _ = 0 := lintegral_zero
                  _ ≤ _ := zero_le
            have hlow1 : ∀ m < N, ∀ α ∈ A m, ∫⁻ z, ENNReal.ofReal ((1 + α ⬝ᵥ z) ^ γ)
                ∂(Mk.ν (m + 1) : Measure (Fin d → ℝ)) = Mk.powerValue γ m → ∀ x,
                Mk.powerValue γ m * χ m x ≤ ∫⁻ z, χ (m+1) ((1 + Mk.i (m+1)) *
                  (x + ((x + b * (S0 Mk.i m / S0 Mk.i N)) • α) ⬝ᵥ z)) ∂(Mk.ν (m + 1) : Measure (Fin d → ℝ)) := by
              intro m hm α hα hF x
              by_cases hx : 0 ≤ x * (S0 Mk.i N / S0 Mk.i m) + b
              swap
              · simp only [χ, if_neg hx, mul_zero]; exact zero_le
              refine le_of_eq ?_
              calc Mk.powerValue γ m * χ m x
                  = ENNReal.ofReal ((x * (S0 Mk.i N / S0 Mk.i m) + b) ^ γ)
                        * ∫⁻ z, ENNReal.ofReal ((1 + α ⬝ᵥ z) ^ γ) ∂(Mk.ν (m + 1) : Measure (Fin d → ℝ)) := by
                    simp only [χ, if_pos hx]; rw [hF, mul_comm]
                _ = ∫⁻ z, ENNReal.ofReal ((x * (S0 Mk.i N / S0 Mk.i m) + b) ^ γ)
                        * ENNReal.ofReal ((1 + α ⬝ᵥ z) ^ γ) ∂(Mk.ν (m + 1) : Measure (Fin d → ℝ)) :=
                    (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
                _ = _ := by
                    apply lintegral_congr_ae
                    filter_upwards [hα] with z hz
                    simp only [χ]
                    rw [hkey, if_pos (mul_nonneg hx hz), Real.mul_rpow hx hz,
                      ENNReal.ofReal_mul (Real.rpow_nonneg hx _)]
            have hDstar : ∀ m < N, ∀ α ∈ A m, ∀ x ∈ Es m,
                (x + b * (S0 Mk.i m / S0 Mk.i N)) • α ∈ Mk.D Es m x := by
              intro m hm α hα x hx
              show ∀ᵐ z ∂(Mk.ν (m + 1) : Measure (Fin d → ℝ)),
                (1 + Mk.i (m+1)) * (x + ((x + b * (S0 Mk.i m / S0 Mk.i N)) • α) ⬝ᵥ z) ∈ Es (m+1)
              filter_upwards [hα] with z hz
              show 0 ≤ (1 + Mk.i (m+1)) * (x + ((x + b * (S0 Mk.i m / S0 Mk.i N)) • α) ⬝ᵥ z)
                  * (S0 Mk.i N / S0 Mk.i (m+1)) + b
              rw [hkey]; exact mul_nonneg hx hz
            have hWm : ∀ (f : ℕ → ℝ → Fin d → ℝ) (n k : ℕ), (∀ j < k, Measurable (f (n + j))) → ∀ x,
                Measurable (fun r : Fin k → Fin d → ℝ => Mk.wealth f n x k r) := by
              intro f n k
              induction k with
              | zero => intro _ x; exact measurable_const
              | succ k ih =>
                intro hf x
                have h1 : Measurable (fun r : Fin (k+1) → Fin d → ℝ => Mk.wealth f n x k (Fin.init r)) :=
                  (ih (fun j hj => hf j (by omega)) x).comp
                    (measurable_pi_lambda _ (fun i => measurable_pi_apply _))
                have h2 : Measurable (fun r : Fin (k+1) → Fin d → ℝ =>
                    f (n + k) (Mk.wealth f n x k (Fin.init r))) := (hf k (by omega)).comp h1
                have h3 : Measurable (fun r : Fin (k+1) → Fin d → ℝ => r (Fin.last k)) :=
                  measurable_pi_apply _
                have h4 : Measurable (fun r : Fin (k+1) → Fin d → ℝ =>
                    f (n + k) (Mk.wealth f n x k (Fin.init r)) ⬝ᵥ r (Fin.last k)) :=
                  (continuous_fst.dotProduct continuous_snd).measurable.comp (h2.prodMk h3)
                simp only [TWMarket.wealth]
                exact measurable_const.mul (h1.add h4)
            have hψm : ∀ m, Measurable (ψ m) := by
              intro m
              refine Measurable.ite (measurableSet_le measurable_const (by fun_prop))
                (ENNReal.measurable_ofReal.comp
                  ((by fun_prop : Measurable fun x : ℝ => x * (S0 Mk.i N / S0 Mk.i m) + b).pow_const γ))
                measurable_const
            have hχm : ∀ m, Measurable (χ m) := by
              intro m
              refine Measurable.ite (measurableSet_le measurable_const (by fun_prop))
                (ENNReal.measurable_ofReal.comp
                  ((by fun_prop : Measurable fun x : ℝ => x * (S0 Mk.i N / S0 Mk.i m) + b).pow_const γ))
                measurable_const
            have hwsnoc : ∀ (f : ℕ → ℝ → Fin d → ℝ) (n k : ℕ) (x : ℝ) (r' : Fin k → Fin d → ℝ)
                (z : Fin d → ℝ), Mk.wealth f n x (k+1) (Fin.snoc r' z) =
                  (1 + Mk.i (n+k+1)) * (Mk.wealth f n x k r' + f (n+k) (Mk.wealth f n x k r') ⬝ᵥ z) := by
              intro f n k x r' z
              simp only [TWMarket.wealth, Fin.init_snoc, Fin.snoc_last]
            have hup : ∀ (f : ℕ → ℝ → Fin d → ℝ), Mk.IsPolicy Es N f → ∀ n k, n + k ≤ N → ∀ x,
                ∫⁻ r, ψ (n+k) (Mk.wealth f n x k r)
                  ∂Measure.pi (fun j : Fin k => (Mk.ν (n + j + 1) : Measure (Fin d → ℝ)))
                  ≤ (∏ j ∈ Finset.Ico n (n+k), Mk.powerValue γ j) * ψ n x := by
              intro f hf n k
              induction k with
              | zero => intro _ x; simp [TWMarket.wealth]
              | succ k ih =>
                intro hk x
                have hfm : ∀ j < k + 1, Measurable (f (n + j)) := fun j hj => (hf (n+j) (by omega)).1
                have hfm' : ∀ j < k, Measurable (f (n + j)) := fun j hj => hfm j (by omega)
                rw [hdec k _ (fun i => inferInstance) (fun r => ψ (n+(k+1)) (Mk.wealth f n x (k+1) r))
                  ((hψm _).comp (hWm f n (k+1) hfm x))]
                refine le_trans (lintegral_mono (g := fun r' => Mk.powerValue γ (n+k) *
                  ψ (n+k) (Mk.wealth f n x k r')) (fun r' => ?_)) ?_
                · have := hup1 (n+k) (by omega) (Mk.wealth f n x k r') (f (n+k) (Mk.wealth f n x k r'))
                    (fun h => (hf (n+k) (by omega)).2 _ h)
                  simp only [hwsnoc, Fin.val_last]
                  exact this
                · rw [lintegral_const_mul' _ _ (hfin (n+k) (by omega))]
                  calc Mk.powerValue γ (n+k) * ∫⁻ r', ψ (n+k) (Mk.wealth f n x k r')
                        ∂Measure.pi (fun j : Fin k => (Mk.ν (n + ↑(Fin.castSucc j) + 1) : Measure (Fin d → ℝ)))
                      ≤ Mk.powerValue γ (n+k) * ((∏ j ∈ Finset.Ico n (n+k), Mk.powerValue γ j) * ψ n x) := by
                        gcongr; exact ih (by omega) x
                    _ = (∏ j ∈ Finset.Ico n (n+(k+1)), Mk.powerValue γ j) * ψ n x := by
                        rw [← Nat.add_assoc, Finset.prod_Ico_succ_top (by omega)]; ring
            let fs : (ℕ → Fin d → ℝ) → ℕ → ℝ → Fin d → ℝ := fun αs n x =>
              (x + b * (S0 Mk.i n / S0 Mk.i N)) • αs n
            have hfsm : ∀ αs m, Measurable (fs αs m) := fun αs m =>
              ((continuous_id.add continuous_const).smul continuous_const).measurable
            have hlow : ∀ αs : ℕ → Fin d → ℝ, (∀ n < N, αs n ∈ A n ∧ ∫⁻ z, ENNReal.ofReal ((1 + αs n ⬝ᵥ z) ^ γ)
                  ∂(Mk.ν (n + 1) : Measure (Fin d → ℝ)) = Mk.powerValue γ n) → ∀ n k, n + k ≤ N → ∀ x,
                (∏ j ∈ Finset.Ico n (n+k), Mk.powerValue γ j) * χ n x ≤
                ∫⁻ r, χ (n+k) (Mk.wealth (fs αs) n x k r)
                  ∂Measure.pi (fun j : Fin k => (Mk.ν (n + j + 1) : Measure (Fin d → ℝ))) := by
              intro αs hαs n k
              induction k with
              | zero => intro _ x; simp [TWMarket.wealth]
              | succ k ih =>
                intro hk x
                rw [hdec k _ (fun i => inferInstance) (fun r => χ (n+(k+1)) (Mk.wealth (fs αs) n x (k+1) r))
                  ((hχm _).comp (hWm (fs αs) n (k+1) (fun j _ => hfsm αs _) x))]
                refine le_trans ?_ (lintegral_mono (f := fun r' => Mk.powerValue γ (n+k) *
                  χ (n+k) (Mk.wealth (fs αs) n x k r')) (fun r' => ?_))
                · rw [lintegral_const_mul' _ _ (hfin (n+k) (by omega))]
                  calc (∏ j ∈ Finset.Ico n (n+(k+1)), Mk.powerValue γ j) * χ n x
                      = Mk.powerValue γ (n+k) * ((∏ j ∈ Finset.Ico n (n+k), Mk.powerValue γ j) * χ n x) := by
                        rw [← Nat.add_assoc, Finset.prod_Ico_succ_top (by omega)]; ring
                    _ ≤ Mk.powerValue γ (n+k) * ∫⁻ r', χ (n+k) (Mk.wealth (fs αs) n x k r')
                        ∂Measure.pi (fun j : Fin k => (Mk.ν (n + ↑(Fin.castSucc j) + 1) : Measure (Fin d → ℝ))) := by
                        gcongr; exact ih (by omega) x
                · have := hlow1 (n+k) (by omega) (αs (n+k)) (hαs (n+k) (by omega)).1 (hαs (n+k) (by omega)).2
                    (Mk.wealth (fs αs) n x k r')
                  simp only [hwsnoc, Fin.val_last]
                  exact this
            have hprod : ∀ n ≤ N, ∏ j ∈ Finset.Ico n N, Mk.powerValue γ j
                = ENNReal.ofReal (∏ j ∈ Finset.Ico n N, (Mk.powerValue γ j).toReal) := by
              intro n hn
              rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)]
              refine Finset.prod_congr rfl (fun j hj => ?_)
              rw [ENNReal.ofReal_toReal (hfin j (by simp at hj; omega))]
            have hCnn : ∀ n, 0 ≤ ∏ j ∈ Finset.Ico n N, (Mk.powerValue γ j).toReal :=
              fun n => Finset.prod_nonneg (fun _ _ => ENNReal.toReal_nonneg)
            have hNN : S0 Mk.i N / S0 Mk.i N = 1 := div_self (hs N).ne'
            have hUψ : ∀ w, ((U w : ℝ) : EReal).toENNReal ≤ ψ N w := by
              intro w
              rw [EReal.real_coe_toENNReal]
              simp only [ψ, U, hNN, mul_one]
              split_ifs
              · exact le_rfl
              · exact le_top
            have hχU : ∀ w, χ N w ≤ ((U w : ℝ) : EReal).toENNReal := by
              intro w
              rw [EReal.real_coe_toENNReal]
              simp only [χ, U, hNN, mul_one]
              split_ifs
              · exact le_rfl
              · exact zero_le
            have hUneg : ∀ w, 0 ≤ w * (S0 Mk.i N / S0 Mk.i N) + b →
                (-((U w : ℝ) : EReal)).toENNReal = 0 := by
              intro w hw
              apply EReal.toENNReal_of_nonpos
              rw [← EReal.coe_neg]
              rw [hNN, mul_one] at hw
              exact EReal.coe_nonpos.mpr (neg_nonpos.mpr (Real.rpow_nonneg hw _))
            have hRHS : ∀ n ≤ N, ∀ x ∈ Es n, (∏ j ∈ Finset.Ico n N, Mk.powerValue γ j) * ψ n x
                = ENNReal.ofReal ((∏ j ∈ Finset.Ico n N, (Mk.powerValue γ j).toReal) *
                    (x * (S0 Mk.i N / S0 Mk.i n) + b) ^ γ) := by
              intro n hn x hx
              have hx' : 0 ≤ x * (S0 Mk.i N / S0 Mk.i n) + b := hx
              simp only [ψ, if_pos hx']
              rw [hprod n hn, ← ENNReal.ofReal_mul (hCnn n)]
            have hRHSχ : ∀ n ≤ N, ∀ x ∈ Es n, (∏ j ∈ Finset.Ico n N, Mk.powerValue γ j) * χ n x
                = ENNReal.ofReal ((∏ j ∈ Finset.Ico n N, (Mk.powerValue γ j).toReal) *
                    (x * (S0 Mk.i N / S0 Mk.i n) + b) ^ γ) := by
              intro n hn x hx
              have hx' : 0 ≤ x * (S0 Mk.i N / S0 Mk.i n) + b := hx
              simp only [χ, if_pos hx']
              rw [hprod n hn, ← ENNReal.ofReal_mul (hCnn n)]
            have hcoe : ∀ r : ℝ, 0 ≤ r → ((ENNReal.ofReal r : ENNReal) : EReal) = (r : EReal) := by
              intro r hr; rw [EReal.coe_ennreal_ofReal, max_eq_left hr]
            have hVpi_le : ∀ f, Mk.IsPolicy Es N f → ∀ n ≤ N, ∀ x ∈ Es n, Mk.Vpi U N f n x ≤
                (((∏ j ∈ Finset.Ico n N, (Mk.powerValue γ j).toReal) *
                  (x * (S0 Mk.i N / S0 Mk.i n) + b) ^ γ : ℝ) : EReal) := by
              intro f hf n hn x hx
              have h1 := hup f hf n (N-n) (by omega) x
              rw [Nat.add_sub_cancel' hn, hRHS n hn x hx] at h1
              have hx' : 0 ≤ x * (S0 Mk.i N / S0 Mk.i n) + b := hx
              unfold TWMarket.Vpi RegimeSwitching.eint
              refine (EReal.sub_le_sub le_rfl (EReal.coe_ennreal_nonneg _)).trans ?_
              rw [sub_zero, ← hcoe _ (mul_nonneg (hCnn n) (Real.rpow_nonneg hx' _))]
              exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr ((lintegral_mono (fun r => hUψ _)).trans h1)
            have hpol : ∀ αs : ℕ → Fin d → ℝ, (∀ n < N, αs n ∈ A n ∧ ∫⁻ z, ENNReal.ofReal ((1 + αs n ⬝ᵥ z) ^ γ)
                  ∂(Mk.ν (n + 1) : Measure (Fin d → ℝ)) = Mk.powerValue γ n) → Mk.IsPolicy Es N (fs αs) :=
              fun αs hαs k hk => ⟨hfsm αs k, fun x hx => hDstar k hk (αs k) (hαs k hk).1 x hx⟩
            have hVpi_eq : ∀ αs : ℕ → Fin d → ℝ, (∀ n < N, αs n ∈ A n ∧ ∫⁻ z, ENNReal.ofReal ((1 + αs n ⬝ᵥ z) ^ γ)
                  ∂(Mk.ν (n + 1) : Measure (Fin d → ℝ)) = Mk.powerValue γ n) → ∀ n ≤ N, ∀ x ∈ Es n,
                Mk.Vpi U N (fs αs) n x = (((∏ j ∈ Finset.Ico n N, (Mk.powerValue γ j).toReal) *
                  (x * (S0 Mk.i N / S0 Mk.i n) + b) ^ γ : ℝ) : EReal) := by
              intro αs hαs n hn x hx
              have hx' : 0 ≤ x * (S0 Mk.i N / S0 Mk.i n) + b := hx
              have h1 := hup (fs αs) (hpol αs hαs) n (N-n) (by omega) x
              have h2 := hlow αs hαs n (N-n) (by omega) x
              rw [Nat.add_sub_cancel' hn, hRHS n hn x hx] at h1
              rw [Nat.add_sub_cancel' hn, hRHSχ n hn x hx] at h2
              have hae : ∀ᵐ r ∂(Measure.pi fun j : Fin (N - n) => (Mk.ν (n + j + 1) : Measure (Fin d → ℝ))),
                  0 ≤ Mk.wealth (fs αs) n x (N-n) r * (S0 Mk.i N / S0 Mk.i N) + b := by
                have := ae_lt_top ((hψm N).comp (hWm (fs αs) n (N-n) (fun j _ => hfsm αs _) x))
                  (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1)
                filter_upwards [this] with r hr
                by_contra hcon
                simp only [Function.comp, ψ, if_neg hcon] at hr
                exact lt_irrefl _ hr
              have hM : ∫⁻ r, (-((U (Mk.wealth (fs αs) n x (N-n) r) : ℝ) : EReal)).toENNReal
                  ∂(Measure.pi fun j : Fin (N - n) => (Mk.ν (n + j + 1) : Measure (Fin d → ℝ))) = 0 := by
                rw [lintegral_congr_ae (g := fun _ => 0) ?_, lintegral_zero]
                filter_upwards [hae] with r hr
                exact hUneg _ hr
              have hP : ∫⁻ r, ((U (Mk.wealth (fs αs) n x (N-n) r) : ℝ) : EReal).toENNReal
                  ∂(Measure.pi fun j : Fin (N - n) => (Mk.ν (n + j + 1) : Measure (Fin d → ℝ)))
                  = ENNReal.ofReal ((∏ j ∈ Finset.Ico n N, (Mk.powerValue γ j).toReal) *
                    (x * (S0 Mk.i N / S0 Mk.i n) + b) ^ γ) :=
                le_antisymm ((lintegral_mono (fun r => hUψ _)).trans h1)
                  (h2.trans (lintegral_mono (fun r => hχU _)))
              unfold TWMarket.Vpi RegimeSwitching.eint
              beta_reduce
              rw [hM, hP, EReal.coe_ennreal_zero, sub_zero,
                hcoe _ (mul_nonneg (hCnn n) (Real.rpow_nonneg hx' _))]
            have hV : ∀ αs : ℕ → Fin d → ℝ, (∀ n < N, αs n ∈ A n ∧ ∫⁻ z, ENNReal.ofReal ((1 + αs n ⬝ᵥ z) ^ γ)
                  ∂(Mk.ν (n + 1) : Measure (Fin d → ℝ)) = Mk.powerValue γ n) → ∀ n ≤ N, ∀ x ∈ Es n,
                Mk.V Es U N n x = (((∏ j ∈ Finset.Ico n N, (Mk.powerValue γ j).toReal) *
                  (x * (S0 Mk.i N / S0 Mk.i n) + b) ^ γ : ℝ) : EReal) := by
              intro αs hαs n hn x hx
              unfold TWMarket.V
              refine le_antisymm (iSup₂_le (fun f hf => hVpi_le f hf n hn x hx)) ?_
              rw [← hVpi_eq αs hαs n hn x hx]
              exact le_iSup₂_of_le (fs αs) (hpol αs hαs) le_rfl
            have hex : ∀ n, ∃ α : Fin d → ℝ, n < N → (α ∈ A n ∧ ∫⁻ z, ENNReal.ofReal ((1 + α ⬝ᵥ z) ^ γ)
                  ∂(Mk.ν (n + 1) : Measure (Fin d → ℝ)) = Mk.powerValue γ n) := by
              intro n
              by_cases hn : n < N
              · obtain ⟨α, hα, heq, _⟩ := hpv n hn
                exact ⟨α, fun _ => ⟨hα, heq⟩⟩
              · exact ⟨0, fun h => absurd h hn⟩
            choose αs0 hαs0 using hex
            refine ⟨hfin, fun n hn x hx => hV αs0 hαs0 n hn x hx, fun n hn => ?_,
              fun αs hαs => ⟨hpol αs hαs, fun x hx => ?_⟩⟩
            · obtain ⟨α, hα, heq, _⟩ := hpv n hn
              exact ⟨α, hα, heq⟩
            · exact (hVpi_eq αs hαs 0 (Nat.zero_le _) x hx).trans (hV αs hαs 0 (Nat.zero_le _) x hx).symm
