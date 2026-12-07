-- Prove2me | solution 1 for BauerleRiederMDP.LQ.Supplement.theorem_4_2_4
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T08:02:05.382901+00:00
-- url     : https://prove2.me/submissions/a4b575b9-0ce7-4ebe-bfc1-528bd540833b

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

open MeasureTheory
open BauerleRiederMDP.NoArbitrage (IsUtilityFunction)
open BauerleRiederMDP.PartialObs (S0)

open BauerleRiederMDP
open BauerleRiederMDP.LQ
open BauerleRiederMDP.LQ.Supplement

/-- **Theorem 4.2.4** (Bäuerle & Rieder, *Markov Decision Processes with Applications to Finance*
(2011), Theorem 4.2.4, p.82, PDF 96). Let `𝔼 R_n = 0` for `n = 1, …, N`. Then it holds:
a) the value functions are given by `V_n(x) = U(x S^0_N/S^0_n)`, `x ∈ E`;
b) the optimal portfolio strategy `(f*_0, …, f*_{N−1})` is given by `f*_n(x) ≡ 0`, i.e. the strategy
"invest all the money in the bond" is optimal.

**Formalization Note.** The standing assumptions of §4.2 are kept: `dom U = [0, ∞)` or `(0, ∞)` and
`E = dom U`, `U` a utility function, independent returns and Assumption (FM), whose part (ii)
makes `𝔼 R_n` a genuine (Bochner) mean of an integrable vector. `𝔼 R_n = 0` is componentwise.
`S^0_n = ∏_{k=1}^n (1 + i_k)` is the published `PartialObs.S0`. Optimality means
`V_{0π}(x) = V_0(x)` for `x ∈ E`. -/
theorem solution {d N : ℕ} (Mk : TWMarket d) (hFM : Mk.FM N) (dom : Set ℝ)
    (hdom : dom = Set.Ici 0 ∨ dom = Set.Ioi 0) (U : ℝ → ℝ) (hU : IsUtilityFunction dom U)
    (hmean : ∀ n, 1 ≤ n → n ≤ N → ∀ k, ∫ z, z k ∂(Mk.ν n : Measure (Fin d → ℝ)) = 0) :
    (∀ n ≤ N, ∀ x ∈ dom, Mk.V (fun _ => dom) U N n x = (U (x * (S0 Mk.i N / S0 Mk.i n)) : EReal)) ∧
    Mk.IsPolicy (fun _ => dom) N (fun _ _ => 0) ∧
    ∀ x ∈ dom, Mk.Vpi U N (fun _ _ => 0) 0 x = Mk.V (fun _ => dom) U N 0 x := by
      classical
      -- domain facts
      have hD1 : ∀ y ∈ dom, 0 ≤ y := by
        intro y hy
        rcases hdom with h | h <;> rw [h] at hy
        · exact hy
        · exact le_of_lt hy
      have hD2 : ∀ y : ℝ, 0 < y → y ∈ dom := by
        intro y hy
        rcases hdom with h | h <;> rw [h]
        · exact le_of_lt hy
        · exact hy
      have hD3 : ∀ y ∈ dom, ∀ t : ℝ, 1 ≤ t → t * y ∈ dom := by
        intro y hy t ht
        rcases hdom with h | h <;> rw [h] at hy ⊢
        · exact Set.mem_Ici.2 (mul_nonneg (by linarith) (Set.mem_Ici.1 hy))
        · exact Set.mem_Ioi.2 (mul_pos (by linarith) (Set.mem_Ioi.1 hy))
      have hDm : MeasurableSet dom := by
        rcases hdom with h | h <;> rw [h]
        · exact measurableSet_Ici
        · exact measurableSet_Ioi
      -- eint facts
      have hE1 : ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (g : Ω → ℝ), Integrable g μ →
          BauerleRiederMDP.RegimeSwitching.eint μ (fun r => ((g r : ℝ) : EReal)) =
            ((∫ r, g r ∂μ : ℝ) : EReal) := by
        intro Ω _ μ g hg
        unfold BauerleRiederMDP.RegimeSwitching.eint
        have h1 : (∫⁻ r, ENNReal.ofReal (g r) ∂μ) ≠ ⊤ := by
          refine ne_of_lt (lt_of_le_of_lt (lintegral_mono fun r => ?_) hg.2)
          exact ENNReal.ofReal_le_of_le_toReal (by simp [le_abs_self])
        have h2 : (∫⁻ r, ENNReal.ofReal (-g r) ∂μ) ≠ ⊤ := by
          refine ne_of_lt (lt_of_le_of_lt (lintegral_mono fun r => ?_) hg.2)
          exact ENNReal.ofReal_le_of_le_toReal (by simp [neg_le_abs])
        simp only [EReal.real_coe_toENNReal, ← EReal.coe_neg]
        rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hg, EReal.coe_sub,
          EReal.coe_ennreal_toReal h1, EReal.coe_ennreal_toReal h2]
      have hE2 : ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (v w : Ω → EReal),
          (∀ᵐ r ∂μ, v r ≤ w r) →
          BauerleRiederMDP.RegimeSwitching.eint μ v ≤ BauerleRiederMDP.RegimeSwitching.eint μ w := by
        intro Ω _ μ v w h
        unfold BauerleRiederMDP.RegimeSwitching.eint
        apply EReal.sub_le_sub
        · exact EReal.coe_ennreal_le_coe_ennreal_iff.2
            (lintegral_mono_ae (h.mono fun r hr => EReal.toENNReal_le_toENNReal hr))
        · exact EReal.coe_ennreal_le_coe_ennreal_iff.2
            (lintegral_mono_ae (h.mono fun r hr => EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.2 hr)))
      -- supergradient
      have hSG : ∀ m : ℝ, 0 < m → ∃ c : ℝ, ∀ y ∈ dom, U y ≤ U m + c * (y - m) := by
        intro m hm
        have hcc := hU.strictConcaveOn.concaveOn
        set S := (fun z => (U z - U m) / (z - m)) '' Set.Ioi m with hS
        have hbdd : BddAbove S := by
          refine ⟨(U m - U (m/2)) / (m - m/2), ?_⟩
          rintro s ⟨z, hz, rfl⟩
          exact hcc.slope_anti_adjacent (hD2 _ (by linarith)) (hD2 z (by simp at hz; linarith))
            (by linarith) hz
        have hne : S.Nonempty := ⟨_, m + 1, by simp, rfl⟩
        refine ⟨sSup S, fun y hy => ?_⟩
        rcases lt_trichotomy y m with hlt | heq | hgt
        · have : sSup S ≤ (U m - U y) / (m - y) := by
            apply csSup_le hne
            rintro s ⟨z, hz, rfl⟩
            exact hcc.slope_anti_adjacent hy (hD2 z (by simp at hz; linarith)) hlt hz
          rw [le_div_iff₀ (by linarith)] at this
          nlinarith
        · subst heq; simp
        · have : (U y - U m) / (y - m) ≤ sSup S := le_csSup hbdd ⟨y, hgt, rfl⟩
          rw [div_le_iff₀ (by linarith)] at this
          linarith
      -- one-step mean
      have hInt : ∀ m, 1 ≤ m → m ≤ N → ∀ k : Fin d,
          Integrable (fun z : Fin d → ℝ => z k) (Mk.ν m : Measure (Fin d → ℝ)) := by
        intro m h1 h2 k
        have hid : Integrable (fun z : Fin d → ℝ => z) (Mk.ν m : Measure (Fin d → ℝ)) :=
          ⟨measurable_id.aestronglyMeasurable, hFM.2 m h1 h2⟩
        exact Integrable.mono' hid.norm (measurable_pi_apply k).aestronglyMeasurable
          (ae_of_all _ fun z => norm_le_pi_norm z k)
      have hStep : ∀ m, 1 ≤ m → m ≤ N → ∀ (w : ℝ) (a : Fin d → ℝ),
          (∀ᵐ z ∂(Mk.ν m : Measure (Fin d → ℝ)), 0 ≤ (1 + Mk.i m) * (w + a ⬝ᵥ z)) →
          ∫⁻ z, ENNReal.ofReal ((1 + Mk.i m) * (w + a ⬝ᵥ z)) ∂(Mk.ν m : Measure (Fin d → ℝ)) =
            ENNReal.ofReal ((1 + Mk.i m) * w) := by
        intro m h1 h2 w a hnn
        have hdi : Integrable (fun z : Fin d → ℝ => a ⬝ᵥ z) (Mk.ν m : Measure (Fin d → ℝ)) := by
          simp only [dotProduct]
          exact integrable_finsetSum _ fun k _ => (hInt m h1 h2 k).const_mul (a k)
        have hdz : ∫ z, a ⬝ᵥ z ∂(Mk.ν m : Measure (Fin d → ℝ)) = 0 := by
          simp only [dotProduct]
          rw [integral_finsetSum _ fun k _ => (hInt m h1 h2 k).const_mul (a k)]
          simp [integral_const_mul, hmean m h1 h2]
        have hI : Integrable (fun z : Fin d → ℝ => (1 + Mk.i m) * (w + a ⬝ᵥ z))
            (Mk.ν m : Measure (Fin d → ℝ)) := ((integrable_const w).add hdi).const_mul _
        rw [← ofReal_integral_eq_lintegral_ofReal hI hnn, integral_const_mul,
          integral_add (integrable_const w) hdi, hdz]
        simp
      have hMain : ∀ f, Mk.IsPolicy (fun _ => dom) N f → ∀ n x, x ∈ dom → ∀ K, n + K ≤ N →
          Measurable (Mk.wealth f n x K) ∧
          (∀ᵐ r ∂(Measure.pi fun j : Fin K => (Mk.ν (n + ↑j + 1) : Measure (Fin d → ℝ))),
            Mk.wealth f n x K r ∈ dom) ∧
          ∫⁻ r, ENNReal.ofReal (Mk.wealth f n x K r)
              ∂(Measure.pi fun j : Fin K => (Mk.ν (n + ↑j + 1) : Measure (Fin d → ℝ))) =
            ENNReal.ofReal (x * ∏ j ∈ Finset.range K, (1 + Mk.i (n + j + 1))) := by
        intro f hf n x hx K
        induction K with
        | zero =>
          intro _
          refine ⟨measurable_const, ae_of_all _ fun r => hx, ?_⟩
          simp [TWMarket.wealth]
        | succ K ih =>
          intro hK
          obtain ⟨hWm, hWae, hWl⟩ := ih (by omega)
          set μK := (Measure.pi fun j : Fin K => (Mk.ν (n + ↑j + 1) : Measure (Fin d → ℝ))) with hμK
          set ν' := (Mk.ν (n + K + 1) : Measure (Fin d → ℝ)) with hν'
          set G : (Fin d → ℝ) × (Fin K → Fin d → ℝ) → ℝ := fun p =>
            (1 + Mk.i (n + K + 1)) * (Mk.wealth f n x K p.2 + f (n + K) (Mk.wealth f n x K p.2) ⬝ᵥ p.1)
            with hG
          set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (K + 1) => Fin d → ℝ) (Fin.last K)
            with he
          have hmp : MeasurePreserving e
              (Measure.pi fun j : Fin (K + 1) => (Mk.ν (n + ↑j + 1) : Measure (Fin d → ℝ)))
              (ν'.prod μK) := by
            have := measurePreserving_piFinSuccAbove
              (fun j : Fin (K + 1) => (Mk.ν (n + ↑j + 1) : Measure (Fin d → ℝ))) (Fin.last K)
            simp only [Fin.succAbove_last, Fin.val_last, Fin.val_castSucc] at this
            exact this
          have hWe : ∀ r, Mk.wealth f n x (K + 1) r = G (e r) := by
            intro r
            simp [TWMarket.wealth, hG, he, MeasurableEquiv.piFinSuccAbove_apply]
          have hfm : Measurable (f (n + K)) := (hf (n + K) (by omega)).1
          have hGm : Measurable G := by
            have h1 : Measurable fun p : (Fin d → ℝ) × (Fin K → Fin d → ℝ) =>
                Mk.wealth f n x K p.2 := hWm.comp measurable_snd
            have h2 : Measurable fun p : (Fin d → ℝ) × (Fin K → Fin d → ℝ) =>
                f (n + K) (Mk.wealth f n x K p.2) := hfm.comp h1
            refine measurable_const.mul (h1.add ?_)
            simp only [dotProduct]
            exact Finset.measurable_sum _ fun k _ =>
              ((measurable_pi_apply k).comp h2).mul ((measurable_pi_apply k).comp measurable_fst)
          have hWm' : Measurable (Mk.wealth f n x (K + 1)) := by
            have : Mk.wealth f n x (K + 1) = G ∘ e := funext hWe
            rw [this]; exact hGm.comp e.measurable
          have hset : MeasurableSet {p : (Fin d → ℝ) × (Fin K → Fin d → ℝ) | G p ∈ dom} := hGm hDm
          have hprodae : ∀ᵐ p ∂(ν'.prod μK), G p ∈ dom := by
            rw [Measure.ae_prod_iff_ae_ae hset]
            rw [Measure.ae_ae_comm (p := fun z y => G (z, y) ∈ dom) hset]
            filter_upwards [hWae] with y hy
            exact (hf (n + K) (by omega)).2 _ hy
          have hi0 : 0 ≤ 1 + Mk.i (n + K + 1) := by linarith [Mk.i_nonneg (n + K + 1)]
          refine ⟨hWm', ?_, ?_⟩
          · filter_upwards [hmp.quasiMeasurePreserving.ae hprodae] with r hr
            rw [hWe]; exact hr
          · calc ∫⁻ r, ENNReal.ofReal (Mk.wealth f n x (K + 1) r)
                  ∂(Measure.pi fun j : Fin (K + 1) => (Mk.ν (n + ↑j + 1) : Measure (Fin d → ℝ)))
                = ∫⁻ r, ENNReal.ofReal (G (e r))
                  ∂(Measure.pi fun j : Fin (K + 1) => (Mk.ν (n + ↑j + 1) : Measure (Fin d → ℝ))) := by
                  simp_rw [hWe]
              _ = ∫⁻ p, ENNReal.ofReal (G p) ∂(ν'.prod μK) :=
                  hmp.lintegral_comp_emb e.measurableEmbedding (fun p => ENNReal.ofReal (G p))
              _ = ∫⁻ y, ∫⁻ z, ENNReal.ofReal (G (z, y)) ∂ν' ∂μK :=
                  lintegral_prod_symm _ hGm.ennreal_ofReal.aemeasurable
              _ = ∫⁻ y, ENNReal.ofReal (1 + Mk.i (n + K + 1)) *
                    ENNReal.ofReal (Mk.wealth f n x K y) ∂μK := by
                  apply lintegral_congr_ae
                  filter_upwards [hWae] with y hy
                  rw [← ENNReal.ofReal_mul hi0]
                  have hnn : ∀ᵐ z ∂(Mk.ν (n + K + 1) : Measure (Fin d → ℝ)), 0 ≤ (1 + Mk.i (n + K + 1)) *
                      (Mk.wealth f n x K y + f (n + K) (Mk.wealth f n x K y) ⬝ᵥ z) := by
                    filter_upwards [(hf (n + K) (by omega)).2 _ hy] with z hz
                    exact hD1 _ hz
                  exact hStep (n + K + 1) (by omega) (by omega) _ _ hnn
              _ = _ := by
                  rw [lintegral_const_mul _ hWm.ennreal_ofReal, hWl, ← ENNReal.ofReal_mul hi0,
                    Finset.prod_range_succ]
                  congr 1; ring
      have hZpol : Mk.IsPolicy (fun _ => dom) N (fun _ _ => 0) := by
        intro k _
        refine ⟨measurable_const, fun x hx => ae_of_all _ fun z => ?_⟩
        have := hD3 x hx (1 + Mk.i (k + 1)) (by linarith [Mk.i_nonneg (k + 1)])
        simpa using this
      have hZw : ∀ n x K r, Mk.wealth (fun _ _ => 0) n x K r =
          x * ∏ j ∈ Finset.range K, (1 + Mk.i (n + j + 1)) := by
        intro n x K
        induction K with
        | zero => intro r; simp [TWMarket.wealth]
        | succ K ih =>
          intro r
          simp only [TWMarket.wealth, ih, zero_dotProduct, add_zero, Finset.prod_range_succ]
          ring
      have hS0 : ∀ n ≤ N, S0 Mk.i N / S0 Mk.i n = ∏ j ∈ Finset.range (N - n), (1 + Mk.i (n + j + 1)) := by
        intro n hn
        have hpos : 0 < S0 Mk.i n := Finset.prod_pos fun j _ => by linarith [Mk.i_nonneg (j + 1)]
        rw [div_eq_iff hpos.ne']
        unfold S0
        rw [show N = n + (N - n) by omega, Finset.prod_range_add, show n + (N - n) - n = N - n by omega]
        rw [mul_comm]
      have hZV : ∀ n ≤ N, ∀ x, Mk.Vpi U N (fun _ _ => 0) n x = (U (x * (S0 Mk.i N / S0 Mk.i n)) : EReal) := by
        intro n hn x
        unfold TWMarket.Vpi
        simp_rw [hZw]
        rw [hS0 n hn, hE1 _ (fun _ => U (x * ∏ j ∈ Finset.range (N - n), (1 + Mk.i (n + j + 1))))
          (integrable_const _)]
        simp
      have hUB : ∀ f, Mk.IsPolicy (fun _ => dom) N f → ∀ n ≤ N, ∀ x ∈ dom,
          Mk.Vpi U N f n x ≤ (U (x * (S0 Mk.i N / S0 Mk.i n)) : EReal) := by
        intro f hf n hn x hx
        obtain ⟨hWm, hWae, hWl⟩ := hMain f hf n x hx (N - n) (by omega)
        rw [hS0 n hn]
        set P := ∏ j ∈ Finset.range (N - n), (1 + Mk.i (n + j + 1)) with hPdef
        set μ := (Measure.pi fun j : Fin (N - n) => (Mk.ν (n + ↑j + 1) : Measure (Fin d → ℝ))) with hμ
        set X := Mk.wealth f n x (N - n) with hXdef
        have hX0 : 0 ≤ᵐ[μ] X := hWae.mono fun r hr => hD1 _ hr
        have hP : 0 < P := Finset.prod_pos fun j _ => by linarith [Mk.i_nonneg (n + j + 1)]
        have hm0 : 0 ≤ x * P := mul_nonneg (hD1 x hx) hP.le
        have hXi : Integrable X μ := ⟨hWm.aestronglyMeasurable,
          (hasFiniteIntegral_iff_ofReal hX0).2 (by rw [hWl]; exact ENNReal.ofReal_lt_top)⟩
        have hXint : ∫ r, X r ∂μ = x * P := by
          have := ofReal_integral_eq_lintegral_ofReal hXi hX0
          rw [hWl] at this
          exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hX0) hm0).1 this
        obtain ⟨w, hwi, hwle, hwint⟩ : ∃ w : (Fin (N - n) → Fin d → ℝ) → ℝ, Integrable w μ ∧
            (∀ᵐ r ∂μ, U (X r) ≤ w r) ∧ ∫ r, w r ∂μ = U (x * P) := by
          rcases hm0.lt_or_eq with hpos | hzero
          · obtain ⟨c, hc⟩ := hSG _ hpos
            refine ⟨fun r => (U (x * P) - c * (x * P)) + c * X r,
              (integrable_const _).add (hXi.const_mul c), ?_, ?_⟩
            · filter_upwards [hWae] with r hr
              have := hc _ hr
              linarith
            · rw [integral_add (integrable_const _) (hXi.const_mul c), integral_const_mul, hXint]
              simp
          · refine ⟨fun _ => U (x * P), integrable_const _, ?_, by simp⟩
            have : X =ᵐ[μ] 0 :=
              (integral_eq_zero_iff_of_nonneg_ae hX0 hXi).1 (by rw [hXint]; exact hzero.symm)
            filter_upwards [this] with r hr
            simp only [Pi.zero_apply] at hr
            rw [hr, hzero]
        unfold TWMarket.Vpi
        calc _ ≤ BauerleRiederMDP.RegimeSwitching.eint μ (fun r => ((w r : ℝ) : EReal)) :=
              hE2 _ _ _ (hwle.mono fun r hr => EReal.coe_le_coe_iff.2 hr)
          _ = _ := by rw [hE1 _ _ hwi, hwint]
      have hPart1 : ∀ n ≤ N, ∀ x ∈ dom,
          Mk.V (fun _ => dom) U N n x = (U (x * (S0 Mk.i N / S0 Mk.i n)) : EReal) := by
        intro n hn x hx
        apply le_antisymm
        · unfold TWMarket.V
          exact iSup₂_le fun f hf => hUB f hf n hn x hx
        · unfold TWMarket.V
          rw [← hZV n hn x]
          exact le_iSup₂_of_le (f := fun f (_ : f ∈ {f : ℕ → ℝ → Fin d → ℝ |
            Mk.IsPolicy (fun _ => dom) N f}) => Mk.Vpi U N f n x) (fun _ _ => 0) hZpol le_rfl
      refine ⟨hPart1, hZpol, fun x hx => ?_⟩
      rw [hZV 0 (Nat.zero_le _) x, hPart1 0 (Nat.zero_le _) x hx]
