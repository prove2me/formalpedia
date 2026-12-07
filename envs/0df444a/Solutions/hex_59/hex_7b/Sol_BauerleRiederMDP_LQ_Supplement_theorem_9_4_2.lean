-- Prove2me | solution 1 for BauerleRiederMDP.LQ.Supplement.theorem_9_4_2
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T08:10:09.916932+00:00
-- url     : https://prove2.me/submissions/e688a3fe-61ff-4397-af8a-5cfd12d3c159

import Mathlib
import Definitions.hex_2e.hex_31.Def_BauerleRiederMDP_LQ_Supplement_TradeExec
import Definitions.hex_79.hex_6b.Def_BauerleRiederMDP_LQ_Supplement_TradeStrategy
import Definitions.hex_94.hex_c9.Def_BauerleRiederMDP_LQ_Supplement_TradeExec_state
import Definitions.hex_78.hex_2e.Def_BauerleRiederMDP_LQ_Supplement_TradeExec_Vstrat
import Definitions.hex_fd.hex_a9.Def_BauerleRiederMDP_LQ_Supplement_TradeExec_V
import Definitions.hex_6c.hex_50.Def_BauerleRiederMDP_LQ_Supplement_TradeExec_Top
import Definitions.hex_ea.hex_6a.Def_BauerleRiederMDP_LQ_Supplement_TradeExec_IMcx
import Definitions.hex_ca.hex_48.Def_BauerleRiederMDP_LQ_Supplement_TradeExec_fstar

open BauerleRiederMDP
open BauerleRiederMDP.LQ
open BauerleRiederMDP.LQ.Supplement

/-- **Theorem 9.4.2** (trade execution) (Bäuerle & Rieder, *Markov Decision Processes with
Applications to Finance* (2011), Theorem 9.4.2, p.296, PDF 306, problem of §9.4, pp.293–295,
PDF 303–305).
a) The value function `V(t, x)` is the unique fixed point of `T` in `IM_cx`.
b) There exists an optimal Markov strategy `π* = (π*_t)` with `π*_t = f*(t, X_{t−})`, where `f*`
satisfies `f*(t, x) ≤ f*(t, x + 1) ≤ f*(t, x) + 1`, and `(X_t)` is the corresponding number of
shares process.

**Formalization Note.** `V` is the infimum of the expected cost over all admissible predictable
control processes (`TradeExec.V`), finite (`V ≤ C(x)`) and read as a real function `Vr`; `T` and
`IM_cx` are those of p.295, all statements on `E = [0, T] × ℕ_0`. `f*` is the smallest minimizer
(9.22) for `v = V`. The strategy `π*` sells, between the jumps `T_n` and `T_{n+1}`, the amount
`f*(t, Z_n)` at time `t = T_n + s`, i.e. `π*_t = f*(t, X_{t−})`; it is admissible (`f*(t, x) ≤ x`)
and measurable, and optimal: its cost is `V` at every `(t, x) ∈ E`. -/
theorem solution (P : TradeExec) :
    let Vr : ℝ × ℕ → ℝ := fun p => (P.V p).toReal
    let f : ℝ × ℕ → ℕ := P.fstar Vr
    -- a)
    ((∀ p, P.V p ≠ ⊤) ∧ Vr ∈ P.IMcx ∧ (∀ t ∈ Set.Icc 0 P.T, ∀ x, P.Top Vr (t, x) = Vr (t, x)) ∧
      ∀ w ∈ P.IMcx, (∀ t ∈ Set.Icc 0 P.T, ∀ x, P.Top w (t, x) = w (t, x)) →
        ∀ t ∈ Set.Icc 0 P.T, ∀ x, w (t, x) = Vr (t, x)) ∧
    -- b)
    ((∃ g : TradeStrategy, (∀ n q, (g n).1 q = f (q.2.2.1 + q.1, q.2.2.2)) ∧
        ∀ t ∈ Set.Icc 0 P.T, ∀ x, P.Vstrat g (t, x) = P.V (t, x)) ∧
      ∀ t ∈ Set.Icc 0 P.T, ∀ x, f (t, x) ≤ f (t, x + 1) ∧ f (t, x + 1) ≤ f (t, x) + 1) := by
        intro Vr f
        have L_bound : ∀ (P : TradeExec) (g : TradeStrategy) (t : ℝ) (x : ℕ),  P.Vstrat g (t, x) ≤ ENNReal.ofReal (2 * P.C x) := by
          intro P g t x
          haveI := ProbabilityTheory.isProbabilityMeasure_expMeasure P.lam_pos
          have hΔ : Monotone (fun n : ℕ => P.C (n+1) - P.C n) := by
            apply monotone_nat_of_le_succ
            intro n
            have := P.C_strictConvex (n+1) (by omega)
            simp only [Nat.add_sub_cancel] at this
            show P.C (n+1) - P.C n ≤ P.C (n+1+1) - P.C (n+1)
            linarith
          have hsup : ∀ a b : ℕ, P.C a + P.C b ≤ P.C (a + b) := by
            intro a b
            induction a with
            | zero => simp [P.C_zero]
            | succ a ih =>
              have := hΔ (show a ≤ a + b by omega)
              simp only at this
              rw [show a + 1 + b = a + b + 1 by ring]
              linarith
          have hC0 : ∀ n, 0 ≤ P.C n := fun n => P.C_zero ▸ P.C_strictMono.monotone (Nat.zero_le n)
          have hpt : ∀ ω : ℕ → ℝ, ((∑' n : ℕ, ENNReal.ofReal
              (if (P.state g t x ω (n + 1)).1 ≤ P.T then
                P.C ((g n).1 (ω n, ((fun j : Fin n => ω j), P.state g t x ω n))) else 0)) +
            ENNReal.ofReal (P.C (P.state g t x ω (sSup {n : ℕ | (P.state g t x ω n).1 ≤ P.T})).2))
              ≤ ENNReal.ofReal (2 * P.C x) := by
            intro ω
            have hZ : ∀ n, (P.state g t x ω n).2 ≤ x := by
              intro n
              induction n with
              | zero => exact le_rfl
              | succ n ih =>
                have e : (P.state g t x ω (n+1)).2 = (P.state g t x ω n).2 -
                    (g n).1 (ω n, ((fun j : Fin n => ω j), P.state g t x ω n)) := rfl
                rw [e]; omega
            have hsum : ∀ N, (∑ n ∈ Finset.range N,
                P.C ((g n).1 (ω n, ((fun j : Fin n => ω j), P.state g t x ω n)))) +
                P.C (P.state g t x ω N).2 ≤ P.C x := by
              intro N
              induction N with
              | zero => exact le_of_eq (by simp; rfl)
              | succ N ih =>
                rw [Finset.sum_range_succ]
                have hle : (g N).1 (ω N, ((fun j : Fin N => ω j), P.state g t x ω N)) ≤
                    (P.state g t x ω N).2 := (g N).2.2 _
                have := hsup ((g N).1 (ω N, ((fun j : Fin N => ω j), P.state g t x ω N)))
                  ((P.state g t x ω N).2 - (g N).1 (ω N, ((fun j : Fin N => ω j), P.state g t x ω N)))
                rw [Nat.add_sub_cancel' hle] at this
                have e : (P.state g t x ω (N+1)).2 = (P.state g t x ω N).2 -
                    (g N).1 (ω N, ((fun j : Fin N => ω j), P.state g t x ω N)) := rfl
                rw [e]; linarith
            have h1 : (∑' n : ℕ, ENNReal.ofReal
                (if (P.state g t x ω (n + 1)).1 ≤ P.T then
                  P.C ((g n).1 (ω n, ((fun j : Fin n => ω j), P.state g t x ω n))) else 0))
                  ≤ ENNReal.ofReal (P.C x) := by
              apply ENNReal.tsum_le_of_sum_range_le
              intro N
              refine le_trans (Finset.sum_le_sum (g := fun n => ENNReal.ofReal
                (P.C ((g n).1 (ω n, ((fun j : Fin n => ω j), P.state g t x ω n))))) ?_) ?_
              · intro n _
                apply ENNReal.ofReal_le_ofReal
                split_ifs
                · exact le_rfl
                · exact hC0 _
              · rw [← ENNReal.ofReal_sum_of_nonneg (fun n _ => hC0 _)]
                apply ENNReal.ofReal_le_ofReal
                linarith [hsum N, hC0 (P.state g t x ω N).2]
            have h2 : ENNReal.ofReal (P.C (P.state g t x ω
                (sSup {n : ℕ | (P.state g t x ω n).1 ≤ P.T})).2) ≤ ENNReal.ofReal (P.C x) :=
              ENNReal.ofReal_le_ofReal (P.C_strictMono.monotone (hZ _))
            calc _ ≤ ENNReal.ofReal (P.C x) + ENNReal.ofReal (P.C x) := add_le_add h1 h2
              _ = ENNReal.ofReal (2 * P.C x) := by
                rw [← ENNReal.ofReal_add (hC0 x) (hC0 x), two_mul]
          unfold TradeExec.Vstrat
          calc _ ≤ ∫⁻ _ω, ENNReal.ofReal (2 * P.C x) ∂(MeasureTheory.Measure.infinitePi
                fun _ : ℕ => ProbabilityTheory.expMeasure P.lam) := MeasureTheory.lintegral_mono hpt
            _ = _ := by simp
        have L_V_le : ∀ (P : TradeExec) (t : ℝ) (x : ℕ), P.V (t, x) ≤ ENNReal.ofReal (P.C x) := by
          intro P t x
          haveI := ProbabilityTheory.isProbabilityMeasure_expMeasure P.lam_pos
          let g0 : TradeStrategy := fun n => ⟨fun _ => 0, measurable_const, fun _ => Nat.zero_le _⟩
          refine le_trans (iInf_le _ g0) ?_
          have hZ : ∀ ω n, (P.state g0 t x ω n).2 = x := by
            intro ω n
            induction n with
            | zero => rfl
            | succ n ih =>
              have e : (P.state g0 t x ω (n+1)).2 = (P.state g0 t x ω n).2 - 0 := rfl
              rw [e, ih]; rfl
          have hpt : ∀ ω : ℕ → ℝ, ((∑' n : ℕ, ENNReal.ofReal
              (if (P.state g0 t x ω (n + 1)).1 ≤ P.T then
                P.C ((g0 n).1 (ω n, ((fun j : Fin n => ω j), P.state g0 t x ω n))) else 0)) +
            ENNReal.ofReal (P.C (P.state g0 t x ω (sSup {n : ℕ | (P.state g0 t x ω n).1 ≤ P.T})).2))
              ≤ ENNReal.ofReal (P.C x) := by
            intro ω
            rw [hZ]
            have : ∀ n, ENNReal.ofReal
                (if (P.state g0 t x ω (n + 1)).1 ≤ P.T then
                  P.C ((g0 n).1 (ω n, ((fun j : Fin n => ω j), P.state g0 t x ω n))) else 0) = 0 := by
              intro n
              have : (g0 n).1 (ω n, ((fun j : Fin n => ω j), P.state g0 t x ω n)) = 0 := rfl
              rw [this, P.C_zero]; simp
            simp [this]
          unfold TradeExec.Vstrat
          calc _ ≤ ∫⁻ _ω, ENNReal.ofReal (P.C x) ∂(MeasureTheory.Measure.infinitePi
                fun _ : ℕ => ProbabilityTheory.expMeasure P.lam) := MeasureTheory.lintegral_mono hpt
            _ = _ := by simp
        have L_conv : ∀ (P : TradeExec) (t : ℝ) (ht : t ≤ P.T) (G : ℝ → ℝ) (hG : Measurable G) (hG0 : ∀ r, 0 ≤ G r) (K : ℝ) (hGK : ∀ r, G r ≤ K) (c : ℝ) (hc : 0 ≤ c),  ∫⁻ s, (if t + s ≤ P.T then ENNReal.ofReal (G (t + s)) else ENNReal.ofReal c) ∂(ProbabilityTheory.expMeasure P.lam) = ENNReal.ofReal ((∫ s in (0:ℝ)..(P.T - t), P.lam * Real.exp (-P.lam * s) * G (t + s)) + Real.exp (-P.lam * (P.T - t)) * c) := by
          intro P t ht G hG hG0 K hGK c hc
          have hP := ProbabilityTheory.isProbabilityMeasure_expMeasure P.lam_pos
          have hτ0 : 0 ≤ P.T - t := by linarith
          have hF : (fun s => if t + s ≤ P.T then ENNReal.ofReal (G (t + s)) else ENNReal.ofReal c) =
              fun s => (Set.Iic (P.T - t)).indicator (fun s => ENNReal.ofReal (G (t + s))) s +
                (Set.Ioi (P.T - t)).indicator (fun _ => ENNReal.ofReal c) s := by
            ext s
            by_cases h : s ≤ P.T - t
            · have h' : t + s ≤ P.T := by linarith
              simp [Set.indicator, h, h', not_lt.2 h]
            · have h' : ¬ t + s ≤ P.T := by intro h''; apply h; linarith
              simp [Set.indicator, h, h', lt_of_not_ge h]
          have htail : ProbabilityTheory.expMeasure P.lam (Set.Ioi (P.T - t)) =
              ENNReal.ofReal (Real.exp (-P.lam * (P.T - t))) := by
            rw [← Set.compl_Iic, MeasureTheory.prob_compl_eq_one_sub measurableSet_Iic,
              ← ProbabilityTheory.ofReal_cdf, ProbabilityTheory.cdf_expMeasure_eq P.lam_pos, if_pos hτ0,
              ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by
                have : Real.exp (-(P.lam * (P.T - t))) ≤ 1 := by
                  rw [Real.exp_le_one_iff]; nlinarith [P.lam_pos]
                linarith)]
            congr 1
            ring_nf
          have hint : MeasureTheory.IntegrableOn (fun s => P.lam * Real.exp (-P.lam * s) * G (t + s))
              (Set.Icc 0 (P.T - t)) := by
            refine MeasureTheory.Measure.integrableOn_of_bounded (M := P.lam * K) measure_Icc_lt_top.ne ?_ ?_
            · exact (by fun_prop : Measurable fun s => P.lam * Real.exp (-P.lam * s)).mul
                (hG.comp (measurable_const_add t)) |>.aestronglyMeasurable
            · refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_Icc fun s hs => ?_
              have he : Real.exp (-P.lam * s) ≤ 1 := by
                rw [Real.exp_le_one_iff]; nlinarith [P.lam_pos, hs.1]
              have he0 := Real.exp_pos (-P.lam * s)
              have hg := hG0 (t + s)
              have hgK := hGK (t + s)
              rw [Real.norm_eq_abs, abs_of_nonneg (by have := P.lam_pos; positivity)]
              have h1 : Real.exp (-P.lam * s) * G (t + s) ≤ K := by nlinarith
              have := P.lam_pos
              nlinarith
          have hmain : ∫⁻ s in Set.Iic (P.T - t), ENNReal.ofReal (G (t + s)) ∂(ProbabilityTheory.expMeasure P.lam)
              = ENNReal.ofReal (∫ s in (0:ℝ)..(P.T - t), P.lam * Real.exp (-P.lam * s) * G (t + s)) := by
            rw [ProbabilityTheory.expMeasure, ProbabilityTheory.gammaMeasure,
              MeasureTheory.restrict_withDensity measurableSet_Iic,
              MeasureTheory.lintegral_withDensity_eq_lintegral_mul _
                (show Measurable (ProbabilityTheory.gammaPDF 1 P.lam) from
                  (ProbabilityTheory.measurable_gammaPDFReal 1 P.lam).ennreal_ofReal)
                (show Measurable fun s => ENNReal.ofReal (G (t + s)) from
                  (hG.comp (measurable_const_add t)).ennreal_ofReal),
              _root_.lintegral_Iic_eq_lintegral_Iio_add_Icc _ hτ0]
            rw [MeasureTheory.setLIntegral_congr_fun measurableSet_Iio (g := fun _ => 0)
              (fun s hs => by simp [ProbabilityTheory.gammaPDF_of_neg (Set.mem_Iio.1 hs)]),
              MeasureTheory.lintegral_zero, zero_add]
            rw [MeasureTheory.setLIntegral_congr_fun measurableSet_Icc
              (g := fun s => ENNReal.ofReal (P.lam * Real.exp (-P.lam * s) * G (t + s)))
              (fun s hs => by
                have h := ProbabilityTheory.exponentialPDF_of_nonneg (r := P.lam) hs.1
                simp only [Pi.mul_apply, Function.comp_apply]
                rw [show ProbabilityTheory.gammaPDF 1 P.lam s = ProbabilityTheory.exponentialPDF P.lam s from rfl,
                  h, ← ENNReal.ofReal_mul (by have := P.lam_pos; positivity)]
                congr 2
                ring_nf)]
            rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
              (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Icc fun s hs => by
                have := P.lam_pos; have := hG0 (t + s); positivity),
              MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hτ0]
          rw [hF, MeasureTheory.lintegral_add_right _ ((measurable_const).indicator measurableSet_Ioi),
            MeasureTheory.lintegral_indicator measurableSet_Iic,
            MeasureTheory.lintegral_indicator_const measurableSet_Ioi, hmain, htail,
            ← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_add]
          · congr 1; ring
          · exact intervalIntegral.integral_nonneg hτ0 fun s _ => by
              have := P.lam_pos; have := hG0 (t + s); positivity
          · have := Real.exp_pos (-P.lam * (P.T - t)); positivity
        have L_ind : ∀ (P : TradeExec) (t : ℝ) (D : ENNReal),  ∫⁻ s, (if t + s ≤ P.T then D else 0) ∂(ProbabilityTheory.expMeasure P.lam) ≤ D * ENNReal.ofReal (1 - Real.exp (-P.lam * (P.T - t))) := by
          intro P t D
          have := ProbabilityTheory.isProbabilityMeasure_expMeasure P.lam_pos
          have h : (fun s => if t + s ≤ P.T then D else 0) = (Set.Iic (P.T - t)).indicator (fun _ => D) := by
            ext s
            simp only [Set.indicator, Set.mem_Iic]
            split_ifs <;> first | rfl | (exfalso; linarith)
          rw [h, MeasureTheory.lintegral_indicator_const measurableSet_Iic,
            ← ProbabilityTheory.ofReal_cdf, ProbabilityTheory.cdf_expMeasure_eq P.lam_pos]
          split_ifs with h0
          · rw [neg_mul]
          · simp
        have L_ae_pos : ∀ (P : TradeExec), ∀ᵐ s ∂(ProbabilityTheory.expMeasure P.lam), 0 ≤ s := by
          intro P
          rw [MeasureTheory.ae_iff]
          have h : {a : ℝ | ¬ 0 ≤ a} = Set.Iio 0 := by ext a; simp
          rw [h, ProbabilityTheory.expMeasure, ProbabilityTheory.gammaMeasure,
            MeasureTheory.withDensity_apply _ measurableSet_Iio]
          exact ProbabilityTheory.lintegral_exponentialPDF_of_nonpos le_rfl
        have L_fstar_spec : ∀ (P : TradeExec) (v : ℝ × ℕ → ℝ) (p : ℝ × ℕ),  P.fstar v p ≤ p.2 ∧ ∀ u ≤ p.2, P.C (P.fstar v p) + v (p.1, p.2 - P.fstar v p) ≤ P.C u + v (p.1, p.2 - u) := by
          intro P v p
          unfold TradeExec.fstar
          generalize_proofs h
          exact Nat.find_spec h
        have L_fstar_mono : ∀ (P : TradeExec) (v : ℝ × ℕ → ℝ) (t : ℝ) (hv : ∀ x : ℕ, 1 ≤ x → v (t, x) - v (t, x - 1) ≤ v (t, x + 1) - v (t, x)) (x : ℕ),  P.fstar v (t, x) ≤ P.fstar v (t, x + 1) ∧ P.fstar v (t, x + 1) ≤ P.fstar v (t, x) + 1 := by
          intro P v t hv x
          have spec : ∀ p : ℝ × ℕ, P.fstar v p ≤ p.2 ∧ ∀ u ≤ p.2,
              P.C (P.fstar v p) + v (p.1, p.2 - P.fstar v p) ≤ P.C u + v (p.1, p.2 - u) := by
            intro p; unfold TradeExec.fstar; generalize_proofs h; exact Nat.find_spec h
          have hmin : ∀ (p : ℝ × ℕ) (m : ℕ), m < P.fstar v p → m ≤ p.2 →
              P.C (P.fstar v p) + v (p.1, p.2 - P.fstar v p) < P.C m + v (p.1, p.2 - m) := by
            intro p m hm hmx
            by_contra hc
            push_neg at hc
            have hm' := hm
            unfold TradeExec.fstar at hm'
            generalize_proofs h at hm'
            apply Nat.find_min h hm'
            exact ⟨hmx, fun u hu => le_trans hc ((spec p).2 u hu)⟩
          have hΔ : ∀ a b : ℕ, a ≤ b → v (t, a + 1) - v (t, a) ≤ v (t, b + 1) - v (t, b) := by
            intro a b hab
            induction b, hab using Nat.le_induction with
            | base => exact le_rfl
            | succ n hn ih =>
              have := hv (n + 1) (by omega)
              simp only [Nat.add_sub_cancel] at this
              linarith
          have hΔC : ∀ a b : ℕ, a ≤ b → P.C (a + 1) - P.C a ≤ P.C (b + 1) - P.C b := by
            intro a b hab
            induction b, hab using Nat.le_induction with
            | base => exact le_rfl
            | succ n hn ih =>
              have := P.C_strictConvex (n + 1) (by omega)
              simp only [Nat.add_sub_cancel] at this
              linarith
          obtain ⟨s0, s0'⟩ := spec (t, x)
          obtain ⟨s1, s1'⟩ := spec (t, x + 1)
          dsimp only at s0 s0' s1 s1'
          set f0 := P.fstar v (t, x) with hf0
          set f1 := P.fstar v (t, x + 1) with hf1
          constructor
          · by_contra h
            push_neg at h
            have a1 := hmin (t, x) f1 (by rw [← hf0]; exact h) (by dsimp only; omega)
            rw [← hf0] at a1
            dsimp only at a1
            have a2 := s1' f0 (by omega)
            have e1 : x + 1 - f1 = (x - f1) + 1 := by omega
            have e2 : x + 1 - f0 = (x - f0) + 1 := by omega
            rw [e1, e2] at a2
            have := hΔ (x - f0) (x - f1) (by omega)
            linarith
          · by_contra h
            push_neg at h
            have b1 := hmin (t, x + 1) (f0 + 1) (by rw [← hf1]; exact h) (by dsimp only; omega)
            rw [← hf1] at b1
            dsimp only at b1
            have b2 := s0' (f1 - 1) (by omega)
            have e1 : x + 1 - (f0 + 1) = x - f0 := by omega
            have e2 : x - (f1 - 1) = x + 1 - f1 := by omega
            rw [e1] at b1
            rw [e2] at b2
            have := hΔC f0 (f1 - 1) (by omega)
            have e3 : f1 - 1 + 1 = f1 := by omega
            rw [e3] at this
            linarith
        have L_fstar_meas : ∀ (P : TradeExec) (v : ℝ × ℕ → ℝ) (hv : ∀ x, Measurable fun t => v (t, x)) (x : ℕ),  Measurable fun t => P.fstar v (t, x) := by
          intro P v hv x
          have hset : ∀ k : ℕ, MeasurableSet {t : ℝ | k ≤ x ∧ ∀ u ≤ x,
              P.C k + v (t, x - k) ≤ P.C u + v (t, x - u)} := by
            intro k
            have : {t : ℝ | k ≤ x ∧ ∀ u ≤ x, P.C k + v (t, x - k) ≤ P.C u + v (t, x - u)} =
                {_t : ℝ | k ≤ x} ∩ ⋂ u ∈ Finset.range (x + 1),
                  {t | P.C k + v (t, x - k) ≤ P.C u + v (t, x - u)} := by
              ext t; simp [Nat.lt_succ_iff]
            rw [this]
            refine MeasurableSet.inter (MeasurableSet.const _) ?_
            refine Finset.measurableSet_biInter _ fun u _ => ?_
            exact measurableSet_le (measurable_const.add (hv _)) (measurable_const.add (hv _))
          refine measurable_to_countable' fun m => ?_
          have : (fun t => P.fstar v (t, x)) ⁻¹' {m} =
              {t : ℝ | m ≤ x ∧ ∀ u ≤ x, P.C m + v (t, x - m) ≤ P.C u + v (t, x - u)} ∩
                ⋂ k ∈ Finset.range m,
                  {t : ℝ | k ≤ x ∧ ∀ u ≤ x, P.C k + v (t, x - k) ≤ P.C u + v (t, x - u)}ᶜ := by
            ext t
            simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_setOf_eq,
              Set.mem_iInter, Finset.mem_range, Set.mem_compl_iff]
            unfold TradeExec.fstar
            rw [Nat.find_eq_iff]
          rw [this]
          exact (hset m).inter (Finset.measurableSet_biInter _ fun k _ => (hset k).compl)
        have L_good : ∀ (P : TradeExec), ∀ᵐ ω ∂(MeasureTheory.Measure.infinitePi fun _ : ℕ => ProbabilityTheory.expMeasure P.lam), (∀ n, 0 ≤ ω n) ∧ ∀ M : ℝ, ∃ n, M < ∑ j ∈ Finset.range n, ω j := by
          intro P
          have hP := ProbabilityTheory.isProbabilityMeasure_expMeasure P.lam_pos
          set μ := MeasureTheory.Measure.infinitePi fun _ : ℕ => ProbabilityTheory.expMeasure P.lam with hμ
          have hae0 : ∀ᵐ s ∂(ProbabilityTheory.expMeasure P.lam), 0 ≤ s := by
            rw [MeasureTheory.ae_iff]
            have h : {a : ℝ | ¬ 0 ≤ a} = Set.Iio 0 := by ext a; simp
            rw [h, ProbabilityTheory.expMeasure, ProbabilityTheory.gammaMeasure,
              MeasureTheory.withDensity_apply _ measurableSet_Iio]
            exact ProbabilityTheory.lintegral_exponentialPDF_of_nonpos le_rfl
          have hpos : ∀ᵐ ω ∂μ, ∀ n, 0 ≤ ω n := by
            rw [MeasureTheory.ae_all_iff]
            intro n
            have hmap : μ.map (fun ω => ω n) = ProbabilityTheory.expMeasure P.lam :=
              MeasureTheory.Measure.infinitePi_map_eval _ n
            rw [← hmap] at hae0
            exact MeasureTheory.ae_of_ae_map (measurable_pi_apply n).aemeasurable hae0
          have hbig : ∀ N : ℕ, ∀ᵐ ω ∂μ, ∃ j, (N:ℝ) + 1 ≤ ω j := by
            intro N
            rw [MeasureTheory.ae_iff]
            set p := ProbabilityTheory.expMeasure P.lam (Set.Iio ((N:ℝ)+1)) with hp_def
            have hp : p < 1 := by
              calc p ≤ ProbabilityTheory.expMeasure P.lam (Set.Iic ((N:ℝ)+1)) :=
                    MeasureTheory.measure_mono Set.Iio_subset_Iic_self
                _ = ENNReal.ofReal (ProbabilityTheory.cdf (ProbabilityTheory.expMeasure P.lam) ((N:ℝ)+1)) :=
                    (ProbabilityTheory.ofReal_cdf _ _).symm
                _ < 1 := by
                  rw [ProbabilityTheory.cdf_expMeasure_eq P.lam_pos, if_pos (by positivity),
                    ENNReal.ofReal_lt_one]
                  linarith [Real.exp_pos (-(P.lam * ((N:ℝ)+1)))]
            have hle : ∀ K : ℕ, μ {ω | ¬ ∃ j, (N:ℝ)+1 ≤ ω j} ≤ p ^ K := by
              intro K
              calc μ {ω | ¬ ∃ j, (N:ℝ)+1 ≤ ω j}
                  ≤ μ (Set.pi (↑(Finset.range K)) (fun _ => Set.Iio ((N:ℝ)+1))) := by
                    apply MeasureTheory.measure_mono
                    intro ω hω
                    simp only [Set.mem_setOf_eq, not_exists, not_le] at hω
                    simp only [Set.mem_pi, Set.mem_Iio]
                    intro i _
                    exact hω i
                _ = ∏ i ∈ Finset.range K, p :=
                    MeasureTheory.Measure.infinitePi_pi _ (fun _ _ => measurableSet_Iio)
                _ = p ^ K := by simp
            exact le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hp) hle)
              (zero_le)
          have hbig' := MeasureTheory.ae_all_iff.2 hbig
          filter_upwards [hpos, hbig'] with ω h1 h2
          refine ⟨h1, fun M => ?_⟩
          obtain ⟨j, hj⟩ := h2 ⌈M⌉₊
          refine ⟨j + 1, ?_⟩
          have h3 : ω j ≤ ∑ i ∈ Finset.range (j+1), ω i :=
            Finset.single_le_sum (fun i _ => h1 i) (Finset.self_mem_range_succ j)
          have h4 := Nat.le_ceil M
          linarith
        have L_split : ∀ (P : TradeExec),  ((ProbabilityTheory.expMeasure P.lam).prod (MeasureTheory.Measure.infinitePi fun _ : ℕ => ProbabilityTheory.expMeasure P.lam)).map (fun p : ℝ × (ℕ → ℝ) => fun n : ℕ => if n = 0 then p.1 else p.2 (n - 1)) = MeasureTheory.Measure.infinitePi fun _ : ℕ => ProbabilityTheory.expMeasure P.lam := by
          intro P
          have := ProbabilityTheory.isProbabilityMeasure_expMeasure P.lam_pos
          have hmeas : Measurable (fun p : ℝ × (ℕ → ℝ) => fun n : ℕ => if n = 0 then p.1 else p.2 (n - 1)) := by
            refine measurable_pi_iff.mpr fun n => ?_
            by_cases hn : n = 0
            · simp only [hn, if_true]; exact measurable_fst
            · simp only [hn, if_false]; exact (measurable_pi_apply (n - 1)).comp measurable_snd
          apply MeasureTheory.Measure.eq_infinitePi
          intro s t ht
          classical
          rw [MeasureTheory.Measure.map_apply hmeas (MeasurableSet.pi s.countable_toSet (fun i _ => ht i))]
          obtain ⟨N, hN⟩ : ∃ N, s ⊆ Finset.range (N + 1) := ⟨s.sup id, fun i hi => by
            simp only [Finset.mem_range]; have := Finset.le_sup (f := id) hi; simp at this; omega⟩
          set t' : ℕ → Set ℝ := fun i => if i ∈ s then t i else Set.univ with ht'
          have h1 : Set.pi (↑s) t = Set.pi (↑(Finset.range (N + 1))) t' := by
            ext f
            simp only [Set.mem_pi, Finset.mem_coe, Finset.mem_range, ht']
            constructor
            · intro h i _
              split_ifs with his
              · exact h i his
              · trivial
            · intro h i his
              have := h i (by have := hN his; simpa using this)
              simpa [his] using this
          have h2 : ∏ i ∈ s, (ProbabilityTheory.expMeasure P.lam) (t i)
              = ∏ i ∈ Finset.range (N + 1), (ProbabilityTheory.expMeasure P.lam) (t' i) := by
            calc ∏ i ∈ s, (ProbabilityTheory.expMeasure P.lam) (t i)
                = ∏ i ∈ s, (ProbabilityTheory.expMeasure P.lam) (t' i) :=
                  Finset.prod_congr rfl (fun i hi => by simp [ht', hi])
              _ = _ := Finset.prod_subset hN (fun i _ hi => by simp [ht', hi])
          have h3 : (fun p : ℝ × (ℕ → ℝ) => fun n : ℕ => if n = 0 then p.1 else p.2 (n - 1)) ⁻¹'
              Set.pi (↑(Finset.range (N + 1))) t' = t' 0 ×ˢ Set.pi (↑(Finset.range N)) (fun j => t' (j + 1)) := by
            ext ⟨a, f⟩
            simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_range, Set.mem_prod]
            constructor
            · intro h
              refine ⟨by simpa using h 0 (by omega), fun j hj => ?_⟩
              have := h (j + 1) (by omega)
              simpa using this
            · rintro ⟨h0, h⟩ i hi
              rcases i with _ | j
              · simpa using h0
              · simpa using h j (by omega)
          have hmt' : ∀ i, MeasurableSet (t' i) := fun i => by
            simp only [ht']; split_ifs
            · exact ht i
            · exact MeasurableSet.univ
          rw [h1, h3, MeasureTheory.Measure.prod_prod, MeasureTheory.Measure.infinitePi_pi _ (fun i _ => hmt' (i + 1)),
            h2, Finset.prod_range_succ', mul_comm]
        have L_cost_meas : ∀ (P : TradeExec) (g : TradeStrategy) (t : ℝ) (x : ℕ),  Measurable fun ω : ℕ → ℝ => ((∑' n : ℕ, ENNReal.ofReal (if (P.state g t x ω (n + 1)).1 ≤ P.T then P.C ((g n).1 (ω n, ((fun j : Fin n => ω j), P.state g t x ω n))) else 0)) + ENNReal.ofReal (P.C (P.state g t x ω (sSup {n : ℕ | (P.state g t x ω n).1 ≤ P.T})).2)) := by
          intro P g t x
          have hst : ∀ n, Measurable fun ω => P.state g t x ω n := by
            intro n
            induction n with
            | zero => exact measurable_const
            | succ n ih =>
              have hg : Measurable fun ω : ℕ → ℝ => (g n).1 (ω n, ((fun j : Fin n => ω j), P.state g t x ω n)) :=
                (g n).2.1.comp (Measurable.prodMk (measurable_pi_apply n)
                  (Measurable.prodMk (measurable_pi_lambda _ fun j => measurable_pi_apply _) ih))
              show Measurable fun ω => ((P.state g t x ω n).1 + ω n,
                (P.state g t x ω n).2 - (g n).1 (ω n, ((fun j : Fin n => ω j), P.state g t x ω n)))
              exact Measurable.prodMk ((measurable_fst.comp ih).add (measurable_pi_apply n))
                ((measurable_of_countable (fun p : ℕ × ℕ => p.1 - p.2)).comp
                  (Measurable.prodMk (measurable_snd.comp ih) hg))
          have hsum : Measurable fun ω : ℕ → ℝ => ∑' n : ℕ, ENNReal.ofReal
              (if (P.state g t x ω (n + 1)).1 ≤ P.T then
                P.C ((g n).1 (ω n, ((fun j : Fin n => ω j), P.state g t x ω n))) else 0) := by
            refine Measurable.ennreal_tsum fun n => ENNReal.measurable_ofReal.comp ?_
            have hg : Measurable fun ω : ℕ → ℝ => (g n).1 (ω n, ((fun j : Fin n => ω j), P.state g t x ω n)) :=
              (g n).2.1.comp (Measurable.prodMk (measurable_pi_apply n)
                (Measurable.prodMk (measurable_pi_lambda _ fun j => measurable_pi_apply _) (hst n)))
            exact Measurable.ite (measurableSet_le (measurable_fst.comp (hst (n + 1))) measurable_const)
              ((measurable_of_countable P.C).comp hg) measurable_const
          have hins : ∀ S : Set ℕ, sSup (insert 0 S) = sSup S := by
            intro S
            by_cases hb : BddAbove S
            · rcases S.eq_empty_or_nonempty with h | h
              · simp [h]
              · rw [csSup_insert hb h]; simp
            · have hb' : ¬ BddAbove (insert 0 S) := fun h => hb (h.mono (Set.subset_insert _ _))
              rw [csSup_of_not_bddAbove hb, csSup_of_not_bddAbove hb']
          have hk : Measurable fun ω : ℕ → ℝ => sSup {n : ℕ | (P.state g t x ω n).1 ≤ P.T} := by
            have e : (fun ω : ℕ → ℝ => sSup {n : ℕ | (P.state g t x ω n).1 ≤ P.T}) =
                fun ω => ⨆ n, (if (P.state g t x ω n).1 ≤ P.T then n else 0) := by
              funext ω
              rw [iSup, ← hins (Set.range _), ← hins {n : ℕ | (P.state g t x ω n).1 ≤ P.T}]
              congr 1
              ext m
              simp only [Set.mem_insert_iff, Set.mem_range, Set.mem_setOf_eq]
              symm
              constructor
              · rintro (h | ⟨n, hn⟩)
                · exact Or.inl h
                · split_ifs at hn with h
                  · exact Or.inr (hn ▸ h)
                  · exact Or.inl hn.symm
              · rintro (h | h)
                · exact Or.inl h
                · exact Or.inr ⟨m, by simp [h]⟩
            rw [e]
            refine Measurable.iSup fun n => ?_
            exact Measurable.ite (measurableSet_le (measurable_fst.comp (hst n)) measurable_const)
              measurable_const measurable_const
          have hterm : Measurable fun ω : ℕ → ℝ =>
              ENNReal.ofReal (P.C (P.state g t x ω (sSup {n : ℕ | (P.state g t x ω n).1 ≤ P.T})).2) := by
            have hF : Measurable fun q : (ℕ → ℝ) × ℕ => ENNReal.ofReal (P.C (P.state g t x q.1 q.2).2) :=
              measurable_from_prod_countable_left fun m =>
                ENNReal.measurable_ofReal.comp ((measurable_of_countable P.C).comp (measurable_snd.comp (hst m)))
            exact hF.comp (Measurable.prodMk measurable_id hk)
          exact hsum.add hterm
        have L_rec_ge : ∀ (P : TradeExec) (g : TradeStrategy) (t : ℝ) (x : ℕ),  ∫⁻ s, (if t + s ≤ P.T then ENNReal.ofReal (P.C ((g 0).1 (s, ((fun _ => 0), (t, x))))) + P.V (t + s, x - (g 0).1 (s, ((fun _ => 0), (t, x)))) else ENNReal.ofReal (P.C x)) ∂(ProbabilityTheory.expMeasure P.lam) ≤ P.Vstrat g (t, x) := by
          intro P g t x
          classical
          haveI := ProbabilityTheory.isProbabilityMeasure_expMeasure P.lam_pos
          let cons : ℝ × (ℕ → ℝ) → (ℕ → ℝ) := fun p n => if n = 0 then p.1 else p.2 (n - 1)
          let cost : TradeStrategy → ℝ → ℕ → (ℕ → ℝ) → ENNReal := fun g t x ω => (∑' n : ℕ, ENNReal.ofReal
              (if (P.state g t x ω (n + 1)).1 ≤ P.T then
                P.C ((g n).1 (ω n, ((fun j : Fin n => ω j), P.state g t x ω n))) else 0)) +
            ENNReal.ofReal (P.C (P.state g t x ω (sSup {n : ℕ | (P.state g t x ω n).1 ≤ P.T})).2)
          have hconsm : ∀ (s : ℝ) (n : ℕ), Measurable fun q : ℝ × ((Fin n → ℝ) × (ℝ × ℕ)) =>
              (q.1, ((Fin.cons s q.2.1 : Fin (n+1) → ℝ), q.2.2)) := by
            intro s n
            refine measurable_fst.prodMk (Measurable.prodMk ?_ (measurable_snd.comp measurable_snd))
            refine measurable_pi_iff.2 fun i => ?_
            refine Fin.cases ?_ (fun j => ?_) i
            · simp only [Fin.cons_zero]; exact measurable_const
            · simp only [Fin.cons_succ]; exact (measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)
          let sh : ℝ → TradeStrategy → TradeStrategy := fun s g n =>
            ⟨fun q => (g (n+1)).1 (q.1, ((Fin.cons s q.2.1 : Fin (n+1) → ℝ), q.2.2)),
              (g (n+1)).2.1.comp (hconsm s n), fun q => (g (n+1)).2.2 _⟩
          have htime : ∀ g t x ω n, (P.state g t x ω n).1 = t + ∑ j ∈ Finset.range n, ω j := by
            intro g t x ω n
            induction n with
            | zero => simp [TradeExec.state]
            | succ n ih => simp only [TradeExec.state, ih, Finset.sum_range_succ]; ring
          have hfin : ∀ (s : ℝ) (ω' : ℕ → ℝ) (n : ℕ),
              (Fin.cons s (fun j : Fin n => ω' j) : Fin (n+1) → ℝ) = fun j : Fin (n+1) => cons (s, ω') j := by
            intro s ω' n
            funext j
            refine Fin.cases ?_ (fun j => ?_) j
            · simp [cons]
            · simp [cons, Fin.cons_succ]
          have hstate : ∀ g t x (s : ℝ) (ω' : ℕ → ℝ) (n : ℕ), P.state g t x (cons (s, ω')) (n+1) =
              P.state (sh s g) (t + s) (x - (g 0).1 (s, ((fun _ => 0), (t, x)))) ω' n := by
            intro g t x s ω' n
            induction n with
            | zero =>
              simp only [TradeExec.state]
              have : (fun j : Fin 0 => cons (s, ω') j) = fun _ => 0 := Subsingleton.elim _ _
              simp [cons, this]
            | succ n ih =>
              rw [TradeExec.state, ih, TradeExec.state]
              simp only [sh]
              rw [hfin]
              simp [cons]
          have hcost : ∀ g t x (s : ℝ) (ω' : ℕ → ℝ), 0 ≤ s → (∀ n, 0 ≤ ω' n) →
              (∀ M : ℝ, ∃ n, M < ∑ j ∈ Finset.range n, ω' j) →
              cost g t x (cons (s, ω')) = if t + s ≤ P.T then
                ENNReal.ofReal (P.C ((g 0).1 (s, ((fun _ => 0), (t, x))))) +
                  cost (sh s g) (t + s) (x - (g 0).1 (s, ((fun _ => 0), (t, x)))) ω'
                else ENNReal.ofReal (P.C x) := by
            intro g t x s ω' hs hω' hdiv
            set u := (g 0).1 (s, ((fun _ => 0), (t, x))) with hu
            have hA1 : ∀ n, (P.state g t x (cons (s, ω')) (n+1)).1 = t + s + ∑ j ∈ Finset.range n, ω' j := by
              intro n; rw [hstate, htime]
            have hsum0 : ∀ n, 0 ≤ ∑ j ∈ Finset.range n, ω' j := fun n => Finset.sum_nonneg fun j _ => hω' j
            have hterm : ∀ n, (if (P.state g t x (cons (s, ω')) (n + 1 + 1)).1 ≤ P.T then
                P.C ((g (n+1)).1 ((cons (s, ω')) (n+1), ((fun j : Fin (n+1) => (cons (s, ω')) j),
                  P.state g t x (cons (s, ω')) (n+1)))) else 0) =
                (if (P.state (sh s g) (t+s) (x-u) ω' (n + 1)).1 ≤ P.T then
                  P.C ((sh s g n).1 (ω' n, ((fun j : Fin n => ω' j), P.state (sh s g) (t+s) (x-u) ω' n)))
                  else 0) := by
              intro n
              rw [hstate, hstate]
              simp only [sh]
              rw [hfin]
              simp [cons, hu]
            have hterm0 : (if (P.state g t x (cons (s, ω')) (0 + 1)).1 ≤ P.T then
                P.C ((g 0).1 ((cons (s, ω')) 0, ((fun j : Fin 0 => (cons (s, ω')) j),
                  P.state g t x (cons (s, ω')) 0))) else 0) = if t + s ≤ P.T then P.C u else 0 := by
              have : (fun j : Fin 0 => cons (s, ω') j) = fun _ => 0 := Subsingleton.elim _ _
              simp [TradeExec.state, this, cons, hu]
            simp only [cost]
            rw [tsum_eq_zero_add' ENNReal.summable, hterm0]
            simp_rw [hterm]
            split_ifs with h
            · -- terminal
              set SB := {n : ℕ | (P.state (sh s g) (t + s) (x - u) ω' n).1 ≤ P.T} with hSB
              obtain ⟨N, hN⟩ := hdiv (P.T - t - s)
              have hbdd : BddAbove SB := by
                refine ⟨N, fun n hn => ?_⟩
                by_contra hlt
                push Not at hlt
                have h1 : (P.state (sh s g) (t + s) (x - u) ω' n).1 ≤ P.T := hn
                rw [htime] at h1
                have : ∑ j ∈ Finset.range N, ω' j ≤ ∑ j ∈ Finset.range n, ω' j :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hlt.le) (fun j _ _ => hω' j)
                linarith
              have h0 : 0 ∈ SB := by
                show (P.state (sh s g) (t + s) (x - u) ω' 0).1 ≤ P.T
                simpa [TradeExec.state] using h
              have hk : sSup SB ∈ SB := Nat.sSup_mem ⟨0, h0⟩ hbdd
              have hA : sSup {n : ℕ | (P.state g t x (cons (s, ω')) n).1 ≤ P.T} = sSup SB + 1 := by
                apply IsGreatest.csSup_eq
                refine ⟨?_, ?_⟩
                · show (P.state g t x (cons (s, ω')) (sSup SB + 1)).1 ≤ P.T
                  rw [hstate]; exact hk
                · intro m hm
                  rcases m with _ | m
                  · omega
                  · have : m ∈ SB := by
                      show (P.state (sh s g) (t + s) (x - u) ω' m).1 ≤ P.T
                      have hm' : (P.state g t x (cons (s, ω')) (m+1)).1 ≤ P.T := hm
                      rwa [hstate] at hm'
                    have := le_csSup hbdd this
                    omega
              rw [hA, hstate, add_assoc]
            · have hz : ∀ n, (if (P.state (sh s g) (t+s) (x-u) ω' (n + 1)).1 ≤ P.T then
                  P.C ((sh s g n).1 (ω' n, ((fun j : Fin n => ω' j), P.state (sh s g) (t+s) (x-u) ω' n)))
                  else 0) = 0 := by
                intro n
                rw [← hstate, hA1, if_neg]
                have := hsum0 n
                have := hsum0 (n+1)
                intro hc; apply h; linarith
              simp_rw [hz]
              have hS : sSup {n : ℕ | (P.state g t x (cons (s, ω')) n).1 ≤ P.T} = 0 := by
                have hsub : {n : ℕ | (P.state g t x (cons (s, ω')) n).1 ≤ P.T} ⊆ {0} := by
                  intro n hn
                  rcases n with _ | n
                  · rfl
                  · exfalso
                    have hn' : (P.state g t x (cons (s, ω')) (n+1)).1 ≤ P.T := hn
                    rw [hA1] at hn'
                    have := hsum0 n
                    apply h; linarith
                rcases Set.subset_singleton_iff_eq.1 hsub with he | he
                · rw [he, Nat.sSup_def ⟨0, fun _ h => absurd h (Set.notMem_empty _)⟩]; simp
                · rw [he, csSup_singleton]
              rw [hS]
              simp [TradeExec.state]
          have hcm : Measurable cons := by
            refine measurable_pi_iff.2 fun n => ?_
            rcases n with _ | n
            · simpa [cons] using measurable_fst
            · simp only [cons, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
              exact (measurable_pi_apply n).comp measurable_snd
          have hkey : ∀ g t x, P.Vstrat g (t, x) = ∫⁻ s, (if t + s ≤ P.T then
              ENNReal.ofReal (P.C ((g 0).1 (s, ((fun _ => 0), (t, x))))) +
                P.Vstrat (sh s g) (t + s, x - (g 0).1 (s, ((fun _ => 0), (t, x))))
              else ENNReal.ofReal (P.C x)) ∂(ProbabilityTheory.expMeasure P.lam) := by
            intro g t x
            have hmeas : Measurable (cost g t x) := L_cost_meas P g t x
            have h1 : P.Vstrat g (t, x) = ∫⁻ ω, cost g t x ω
                ∂(MeasureTheory.Measure.infinitePi fun _ : ℕ => ProbabilityTheory.expMeasure P.lam) := rfl
            rw [h1, ← L_split P, MeasureTheory.lintegral_map hmeas hcm,
              MeasureTheory.lintegral_prod (fun p => cost g t x (cons p)) (hmeas.comp hcm).aemeasurable]
            apply MeasureTheory.lintegral_congr_ae
            filter_upwards [L_ae_pos P] with s hs
            have h2 : ∫⁻ ω', cost g t x (cons (s, ω'))
                ∂(MeasureTheory.Measure.infinitePi fun _ : ℕ => ProbabilityTheory.expMeasure P.lam) =
                ∫⁻ ω', (if t + s ≤ P.T then
                ENNReal.ofReal (P.C ((g 0).1 (s, ((fun _ => 0), (t, x))))) +
                  cost (sh s g) (t + s) (x - (g 0).1 (s, ((fun _ => 0), (t, x)))) ω'
                else ENNReal.ofReal (P.C x))
                ∂(MeasureTheory.Measure.infinitePi fun _ : ℕ => ProbabilityTheory.expMeasure P.lam) := by
              apply MeasureTheory.lintegral_congr_ae
              filter_upwards [L_good P] with ω' hω'
              exact hcost g t x s ω' hs hω'.1 hω'.2
            rw [h2]
            split_ifs with h
            · rw [MeasureTheory.lintegral_add_left measurable_const, MeasureTheory.lintegral_const,
                MeasureTheory.measure_univ, mul_one]
              rfl
            · rw [MeasureTheory.lintegral_const, MeasureTheory.measure_univ, mul_one]
          rw [hkey g t x]
          apply MeasureTheory.lintegral_mono
          intro s
          beta_reduce
          split_ifs
          · gcongr
            exact iInf_le _ _
          · exact le_rfl
        have L_rec_markov : ∀ (P : TradeExec) (φ : ℝ → ℕ → ℕ) (hφm : ∀ x, Measurable fun t => φ t x) (g : TradeStrategy) (hg : ∀ n q, (g n).1 q = φ (q.2.2.1 + q.1) q.2.2.2) (t : ℝ) (x : ℕ),  P.Vstrat g (t, x) ≤ ∫⁻ s, (if t + s ≤ P.T then ENNReal.ofReal (P.C (φ (t + s) x)) + P.Vstrat g (t + s, x - φ (t + s) x) else ENNReal.ofReal (P.C x)) ∂(ProbabilityTheory.expMeasure P.lam) := by
          intro P φ hφm g hg t x
          classical
          haveI := ProbabilityTheory.isProbabilityMeasure_expMeasure P.lam_pos
          let cons : ℝ × (ℕ → ℝ) → (ℕ → ℝ) := fun p n => if n = 0 then p.1 else p.2 (n - 1)
          let cost : TradeStrategy → ℝ → ℕ → (ℕ → ℝ) → ENNReal := fun g t x ω => (∑' n : ℕ, ENNReal.ofReal
              (if (P.state g t x ω (n + 1)).1 ≤ P.T then
                P.C ((g n).1 (ω n, ((fun j : Fin n => ω j), P.state g t x ω n))) else 0)) +
            ENNReal.ofReal (P.C (P.state g t x ω (sSup {n : ℕ | (P.state g t x ω n).1 ≤ P.T})).2)
          have hconsm : ∀ (s : ℝ) (n : ℕ), Measurable fun q : ℝ × ((Fin n → ℝ) × (ℝ × ℕ)) =>
              (q.1, ((Fin.cons s q.2.1 : Fin (n+1) → ℝ), q.2.2)) := by
            intro s n
            refine measurable_fst.prodMk (Measurable.prodMk ?_ (measurable_snd.comp measurable_snd))
            refine measurable_pi_iff.2 fun i => ?_
            refine Fin.cases ?_ (fun j => ?_) i
            · simp only [Fin.cons_zero]; exact measurable_const
            · simp only [Fin.cons_succ]; exact (measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)
          let sh : ℝ → TradeStrategy → TradeStrategy := fun s g n =>
            ⟨fun q => (g (n+1)).1 (q.1, ((Fin.cons s q.2.1 : Fin (n+1) → ℝ), q.2.2)),
              (g (n+1)).2.1.comp (hconsm s n), fun q => (g (n+1)).2.2 _⟩
          have htime : ∀ g t x ω n, (P.state g t x ω n).1 = t + ∑ j ∈ Finset.range n, ω j := by
            intro g t x ω n
            induction n with
            | zero => simp [TradeExec.state]
            | succ n ih => simp only [TradeExec.state, ih, Finset.sum_range_succ]; ring
          have hfin : ∀ (s : ℝ) (ω' : ℕ → ℝ) (n : ℕ),
              (Fin.cons s (fun j : Fin n => ω' j) : Fin (n+1) → ℝ) = fun j : Fin (n+1) => cons (s, ω') j := by
            intro s ω' n
            funext j
            refine Fin.cases ?_ (fun j => ?_) j
            · simp [cons]
            · simp [cons, Fin.cons_succ]
          have hstate : ∀ g t x (s : ℝ) (ω' : ℕ → ℝ) (n : ℕ), P.state g t x (cons (s, ω')) (n+1) =
              P.state (sh s g) (t + s) (x - (g 0).1 (s, ((fun _ => 0), (t, x)))) ω' n := by
            intro g t x s ω' n
            induction n with
            | zero =>
              simp only [TradeExec.state]
              have : (fun j : Fin 0 => cons (s, ω') j) = fun _ => 0 := Subsingleton.elim _ _
              simp [cons, this]
            | succ n ih =>
              rw [TradeExec.state, ih, TradeExec.state]
              simp only [sh]
              rw [hfin]
              simp [cons]
          have hcost : ∀ g t x (s : ℝ) (ω' : ℕ → ℝ), 0 ≤ s → (∀ n, 0 ≤ ω' n) →
              (∀ M : ℝ, ∃ n, M < ∑ j ∈ Finset.range n, ω' j) →
              cost g t x (cons (s, ω')) = if t + s ≤ P.T then
                ENNReal.ofReal (P.C ((g 0).1 (s, ((fun _ => 0), (t, x))))) +
                  cost (sh s g) (t + s) (x - (g 0).1 (s, ((fun _ => 0), (t, x)))) ω'
                else ENNReal.ofReal (P.C x) := by
            intro g t x s ω' hs hω' hdiv
            set u := (g 0).1 (s, ((fun _ => 0), (t, x))) with hu
            have hA1 : ∀ n, (P.state g t x (cons (s, ω')) (n+1)).1 = t + s + ∑ j ∈ Finset.range n, ω' j := by
              intro n; rw [hstate, htime]
            have hsum0 : ∀ n, 0 ≤ ∑ j ∈ Finset.range n, ω' j := fun n => Finset.sum_nonneg fun j _ => hω' j
            have hterm : ∀ n, (if (P.state g t x (cons (s, ω')) (n + 1 + 1)).1 ≤ P.T then
                P.C ((g (n+1)).1 ((cons (s, ω')) (n+1), ((fun j : Fin (n+1) => (cons (s, ω')) j),
                  P.state g t x (cons (s, ω')) (n+1)))) else 0) =
                (if (P.state (sh s g) (t+s) (x-u) ω' (n + 1)).1 ≤ P.T then
                  P.C ((sh s g n).1 (ω' n, ((fun j : Fin n => ω' j), P.state (sh s g) (t+s) (x-u) ω' n)))
                  else 0) := by
              intro n
              rw [hstate, hstate]
              simp only [sh]
              rw [hfin]
              simp [cons, hu]
            have hterm0 : (if (P.state g t x (cons (s, ω')) (0 + 1)).1 ≤ P.T then
                P.C ((g 0).1 ((cons (s, ω')) 0, ((fun j : Fin 0 => (cons (s, ω')) j),
                  P.state g t x (cons (s, ω')) 0))) else 0) = if t + s ≤ P.T then P.C u else 0 := by
              have : (fun j : Fin 0 => cons (s, ω') j) = fun _ => 0 := Subsingleton.elim _ _
              simp [TradeExec.state, this, cons, hu]
            simp only [cost]
            rw [tsum_eq_zero_add' ENNReal.summable, hterm0]
            simp_rw [hterm]
            split_ifs with h
            · -- terminal
              set SB := {n : ℕ | (P.state (sh s g) (t + s) (x - u) ω' n).1 ≤ P.T} with hSB
              obtain ⟨N, hN⟩ := hdiv (P.T - t - s)
              have hbdd : BddAbove SB := by
                refine ⟨N, fun n hn => ?_⟩
                by_contra hlt
                push Not at hlt
                have h1 : (P.state (sh s g) (t + s) (x - u) ω' n).1 ≤ P.T := hn
                rw [htime] at h1
                have : ∑ j ∈ Finset.range N, ω' j ≤ ∑ j ∈ Finset.range n, ω' j :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hlt.le) (fun j _ _ => hω' j)
                linarith
              have h0 : 0 ∈ SB := by
                show (P.state (sh s g) (t + s) (x - u) ω' 0).1 ≤ P.T
                simpa [TradeExec.state] using h
              have hk : sSup SB ∈ SB := Nat.sSup_mem ⟨0, h0⟩ hbdd
              have hA : sSup {n : ℕ | (P.state g t x (cons (s, ω')) n).1 ≤ P.T} = sSup SB + 1 := by
                apply IsGreatest.csSup_eq
                refine ⟨?_, ?_⟩
                · show (P.state g t x (cons (s, ω')) (sSup SB + 1)).1 ≤ P.T
                  rw [hstate]; exact hk
                · intro m hm
                  rcases m with _ | m
                  · omega
                  · have : m ∈ SB := by
                      show (P.state (sh s g) (t + s) (x - u) ω' m).1 ≤ P.T
                      have hm' : (P.state g t x (cons (s, ω')) (m+1)).1 ≤ P.T := hm
                      rwa [hstate] at hm'
                    have := le_csSup hbdd this
                    omega
              rw [hA, hstate, add_assoc]
            · have hz : ∀ n, (if (P.state (sh s g) (t+s) (x-u) ω' (n + 1)).1 ≤ P.T then
                  P.C ((sh s g n).1 (ω' n, ((fun j : Fin n => ω' j), P.state (sh s g) (t+s) (x-u) ω' n)))
                  else 0) = 0 := by
                intro n
                rw [← hstate, hA1, if_neg]
                have := hsum0 n
                have := hsum0 (n+1)
                intro hc; apply h; linarith
              simp_rw [hz]
              have hS : sSup {n : ℕ | (P.state g t x (cons (s, ω')) n).1 ≤ P.T} = 0 := by
                have hsub : {n : ℕ | (P.state g t x (cons (s, ω')) n).1 ≤ P.T} ⊆ {0} := by
                  intro n hn
                  rcases n with _ | n
                  · rfl
                  · exfalso
                    have hn' : (P.state g t x (cons (s, ω')) (n+1)).1 ≤ P.T := hn
                    rw [hA1] at hn'
                    have := hsum0 n
                    apply h; linarith
                rcases Set.subset_singleton_iff_eq.1 hsub with he | he
                · rw [he, Nat.sSup_def ⟨0, fun _ h => absurd h (Set.notMem_empty _)⟩]; simp
                · rw [he, csSup_singleton]
              rw [hS]
              simp [TradeExec.state]
          have hcm : Measurable cons := by
            refine measurable_pi_iff.2 fun n => ?_
            rcases n with _ | n
            · simpa [cons] using measurable_fst
            · simp only [cons, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
              exact (measurable_pi_apply n).comp measurable_snd
          have hkey : ∀ g t x, P.Vstrat g (t, x) = ∫⁻ s, (if t + s ≤ P.T then
              ENNReal.ofReal (P.C ((g 0).1 (s, ((fun _ => 0), (t, x))))) +
                P.Vstrat (sh s g) (t + s, x - (g 0).1 (s, ((fun _ => 0), (t, x))))
              else ENNReal.ofReal (P.C x)) ∂(ProbabilityTheory.expMeasure P.lam) := by
            intro g t x
            have hmeas : Measurable (cost g t x) := L_cost_meas P g t x
            have h1 : P.Vstrat g (t, x) = ∫⁻ ω, cost g t x ω
                ∂(MeasureTheory.Measure.infinitePi fun _ : ℕ => ProbabilityTheory.expMeasure P.lam) := rfl
            rw [h1, ← L_split P, MeasureTheory.lintegral_map hmeas hcm,
              MeasureTheory.lintegral_prod (fun p => cost g t x (cons p)) (hmeas.comp hcm).aemeasurable]
            apply MeasureTheory.lintegral_congr_ae
            filter_upwards [L_ae_pos P] with s hs
            have h2 : ∫⁻ ω', cost g t x (cons (s, ω'))
                ∂(MeasureTheory.Measure.infinitePi fun _ : ℕ => ProbabilityTheory.expMeasure P.lam) =
                ∫⁻ ω', (if t + s ≤ P.T then
                ENNReal.ofReal (P.C ((g 0).1 (s, ((fun _ => 0), (t, x))))) +
                  cost (sh s g) (t + s) (x - (g 0).1 (s, ((fun _ => 0), (t, x)))) ω'
                else ENNReal.ofReal (P.C x))
                ∂(MeasureTheory.Measure.infinitePi fun _ : ℕ => ProbabilityTheory.expMeasure P.lam) := by
              apply MeasureTheory.lintegral_congr_ae
              filter_upwards [L_good P] with ω' hω'
              exact hcost g t x s ω' hs hω'.1 hω'.2
            rw [h2]
            split_ifs with h
            · rw [MeasureTheory.lintegral_add_left measurable_const, MeasureTheory.lintegral_const,
                MeasureTheory.measure_univ, mul_one]
              rfl
            · rw [MeasureTheory.lintegral_const, MeasureTheory.measure_univ, mul_one]
          have hsh : ∀ s, sh s g = g := by
            intro s
            funext n
            apply Subtype.ext
            funext q
            simp only [sh]
            rw [hg, hg]
          rw [hkey g t x]
          apply le_of_eq
          apply MeasureTheory.lintegral_congr
          intro s
          simp only [hsh, hg]
        have L_W : ∀ (P : TradeExec), ∃ W : ℝ × ℕ → ℝ, (∀ t ≤ P.T, ∀ x, P.Top W (t, x) = W (t, x)) ∧ (∀ t ≤ P.T, ∀ x, 0 ≤ W (t, x) ∧ W (t, x) ≤ P.C x) ∧ (∀ t ≤ P.T, W (t, 0) = 0) ∧ (∀ t ≤ P.T, ∀ x : ℕ, 1 ≤ x → W (t, x) - W (t, x - 1) ≤ W (t, x + 1) - W (t, x)) ∧ (∀ x, ContinuousOn (fun t => W (t, x)) (Set.Iic P.T)) ∧ (∀ x, MonotoneOn (fun t => W (t, x)) (Set.Iic P.T)) ∧ (∀ t ≤ P.T, Monotone fun x => W (t, x)) := by
          intro P
          classical
          have hl : 0 < P.lam := P.lam_pos
          have hC0 : ∀ n, 0 ≤ P.C n := fun n => P.C_zero ▸ P.C_strictMono.monotone (Nat.zero_le n)
          have hCm : Monotone P.C := P.C_strictMono.monotone
          -- integral of the density
          have hE : ∀ a b : ℝ, ∫ s in a..b, P.lam * Real.exp (-P.lam * s) =
              Real.exp (-P.lam * a) - Real.exp (-P.lam * b) := by
            intro a b
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => -Real.exp (-P.lam * s))]
            · ring
            · intro s _
              have := ((hasDerivAt_id s).const_mul (-P.lam)).exp.neg
              convert this using 1
              · funext x; simp
              · simp; ring
            · exact (by fun_prop : Continuous fun s => P.lam * Real.exp (-P.lam * s)).intervalIntegrable _ _
          have hInt : ∀ g : ℝ → ℝ, Monotone g → ∀ a b : ℝ,
              IntervalIntegrable (fun s => P.lam * Real.exp (-P.lam * s) * g s) MeasureTheory.volume a b := by
            intro g hg a b
            exact (hg.intervalIntegrable).continuousOn_mul
              ((by fun_prop : Continuous fun s => P.lam * Real.exp (-P.lam * s)).continuousOn)
          -- the inner minimum
          let G : (ℝ × ℕ → ℝ) → ℝ → ℕ → ℝ := fun v r x =>
            (Finset.range (x + 1)).inf' Finset.nonempty_range_add_one (fun u => P.C u + v (r, x - u))
          have hTop : ∀ v t x, P.Top v (t, x) = (∫ s in (0:ℝ)..(P.T - t),
              P.lam * Real.exp (-P.lam * s) * G v (t + s) x) + Real.exp (-P.lam * (P.T - t)) * P.C x :=
            fun _ _ _ => rfl
          have hinf : ∀ (f g : ℕ → ℝ) (x : ℕ) (ε : ℝ), (∀ u ≤ x, |f u - g u| ≤ ε) →
              |(Finset.range (x + 1)).inf' Finset.nonempty_range_add_one f -
                (Finset.range (x + 1)).inf' Finset.nonempty_range_add_one g| ≤ ε := by
            intro f g x ε h
            have key : ∀ f g : ℕ → ℝ, (∀ u ≤ x, |f u - g u| ≤ ε) →
                (Finset.range (x + 1)).inf' Finset.nonempty_range_add_one f - ε ≤
                (Finset.range (x + 1)).inf' Finset.nonempty_range_add_one g := by
              intro f g h
              apply Finset.le_inf'
              intro j hj
              have h1 := Finset.inf'_le f hj
              have h2 := h j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
              rw [abs_le] at h2
              linarith
            rw [abs_le]
            have k1 := key f g h
            have k2 := key g f (fun u hu => by rw [abs_sub_comm]; exact h u hu)
            constructor <;> linarith
          -- balancing for convex sequences
          have hbal : ∀ φ : ℕ → ℝ, (∀ x : ℕ, 1 ≤ x → φ x - φ (x - 1) ≤ φ (x + 1) - φ x) →
              ∀ d i j a b, j = i + d → a + b = i + j → a ≤ b → b ≤ a + 1 → φ a + φ b ≤ φ i + φ j := by
            intro φ hφ
            have hΔ : Monotone fun k => φ (k + 1) - φ k := by
              apply monotone_nat_of_le_succ
              intro k
              have := hφ (k + 1) (by omega)
              simpa using this
            intro d
            induction d using Nat.strong_induction_on with
            | _ d ih =>
              intro i j a b hj hab hab1 hab2
              by_cases hd : d ≤ 1
              · have ha : a = i := by omega
                have hb : b = j := by omega
                subst ha hb; exact le_refl _
              · have h1 := ih (d - 2) (by omega) (i + 1) (j - 1) a b (by omega) (by omega) hab1 hab2
                have h2 := hΔ (show i ≤ j - 1 by omega)
                simp only at h2
                rw [show j - 1 + 1 = j by omega] at h2
                linarith
          have hbal' : ∀ φ : ℕ → ℝ, (∀ x : ℕ, 1 ≤ x → φ x - φ (x - 1) ≤ φ (x + 1) - φ x) →
              ∀ i j a b, a + b = i + j → a ≤ b → b ≤ a + 1 → φ a + φ b ≤ φ i + φ j := by
            intro φ hφ i j a b h1 h2 h3
            rcases le_total i j with h | h
            · exact hbal φ hφ (j - i) i j a b (by omega) h1 h2 h3
            · have := hbal φ hφ (i - j) j i a b (by omega) (by omega) h2 h3
              linarith
          have hCc : ∀ x : ℕ, 1 ≤ x → P.C x - P.C (x - 1) ≤ P.C (x + 1) - P.C x :=
            fun x hx => (P.C_strictConvex x hx).le
          let K : (ℝ × ℕ → ℝ) → Prop := fun v =>
            (∀ p : ℝ × ℕ, 0 ≤ v p ∧ v p ≤ P.C p.2) ∧ (∀ t, v (t, 0) = 0) ∧
            (∀ t (x : ℕ), 1 ≤ x → v (t, x) - v (t, x - 1) ≤ v (t, x + 1) - v (t, x)) ∧
            (∀ t, Monotone fun x => v (t, x)) ∧ (∀ x, Monotone fun t => v (t, x))
          have hGb : ∀ v, K v → ∀ r x, 0 ≤ G v r x ∧ G v r x ≤ P.C x := by
            intro v hv r x
            obtain ⟨hb, h0, -, -, -⟩ := hv
            constructor
            · apply Finset.le_inf'
              intro u _
              have := (hb (r, x - u)).1
              have := hC0 u
              linarith
            · have := Finset.inf'_le (fun u => P.C u + v (r, x - u)) (Finset.self_mem_range_succ x)
              simp only [Nat.sub_self, h0, add_zero] at this
              exact this
          have hG0 : ∀ v, K v → ∀ r, G v r 0 = 0 := by
            intro v hv r
            obtain ⟨-, h0, -, -, -⟩ := hv
            simp [G, h0, P.C_zero]
          have hGt : ∀ v, K v → ∀ x, Monotone fun r => G v r x := by
            intro v hv x r r' hrr
            obtain ⟨-, -, -, -, ht⟩ := hv
            apply Finset.le_inf'
            intro u hu
            have := Finset.inf'_le (fun u => P.C u + v (r, x - u)) hu
            have := ht (x - u) hrr
            simp only at *
            linarith
          have hGx : ∀ v, K v → ∀ r x, G v r x ≤ G v r (x + 1) := by
            intro v hv r x
            obtain ⟨-, -, -, hx, -⟩ := hv
            apply Finset.le_inf'
            intro u hu
            have hu' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hu)
            rcases Nat.lt_or_ge u (x + 1) with h | h
            · have := Finset.inf'_le (fun u => P.C u + v (r, x - u)) (Finset.mem_range.2 h)
              have := hx r (show x - u ≤ x + 1 - u by omega)
              simp only at *
              linarith
            · have hu1 : u = x + 1 := by omega
              subst hu1
              have := Finset.inf'_le (fun u => P.C u + v (r, x - u)) (Finset.self_mem_range_succ x)
              have := hCm (Nat.le_succ x)
              simp only [Nat.sub_self] at *
              linarith
          have hGc : ∀ v, K v → ∀ r (x : ℕ), 1 ≤ x → 2 * G v r x ≤ G v r (x - 1) + G v r (x + 1) := by
            intro v hv r x hx1
            obtain ⟨-, -, hc, -, -⟩ := hv
            obtain ⟨u1, hu1, e1⟩ := Finset.exists_mem_eq_inf' (Finset.nonempty_range_add_one (n := x + 1))
              (fun u => P.C u + v (r, x + 1 - u))
            obtain ⟨u2, hu2, e2⟩ := Finset.exists_mem_eq_inf' (Finset.nonempty_range_add_one (n := x - 1))
              (fun u => P.C u + v (r, x - 1 - u))
            have hu1' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hu1)
            have hu2' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hu2)
            have k1 := hbal' P.C hCc u1 u2 ((u1 + u2) / 2) (u1 + u2 - (u1 + u2) / 2)
              (by omega) (by omega) (by omega)
            have k2 := hbal' (fun y => v (r, y)) (fun y hy => hc r y hy) (x + 1 - u1) (x - 1 - u2)
              (x - (u1 + u2 - (u1 + u2) / 2)) (x - (u1 + u2) / 2) (by omega) (by omega) (by omega)
            have l1 := Finset.inf'_le (fun u => P.C u + v (r, x - u))
              (Finset.mem_range.2 (show (u1 + u2) / 2 < x + 1 by omega))
            have l2 := Finset.inf'_le (fun u => P.C u + v (r, x - u))
              (Finset.mem_range.2 (show u1 + u2 - (u1 + u2) / 2 < x + 1 by omega))
            have e1' : G v r (x + 1) = P.C u1 + v (r, x + 1 - u1) := e1
            have e2' : G v r (x - 1) = P.C u2 + v (r, x - 1 - u2) := e2
            have l1' : G v r x ≤ P.C ((u1 + u2) / 2) + v (r, x - (u1 + u2) / 2) := l1
            have l2' : G v r x ≤ P.C (u1 + u2 - (u1 + u2) / 2) + v (r, x - (u1 + u2 - (u1 + u2) / 2)) := l2
            linarith
          have hII : ∀ v, K v → ∀ t x a b, IntervalIntegrable
              (fun s => P.lam * Real.exp (-P.lam * s) * G v (t + s) x) MeasureTheory.volume a b :=
            fun v hv t x a b => hInt (fun s => G v (t + s) x)
              (fun s s' h => hGt v hv x (by linarith : t + s ≤ t + s')) a b
          have hIc : ∀ (c : ℝ) a b, IntervalIntegrable
              (fun s => P.lam * Real.exp (-P.lam * s) * c) MeasureTheory.volume a b :=
            fun c a b => hInt (fun _ => c) monotone_const a b
          have hEc : ∀ (c : ℝ) a b, ∫ s in a..b, P.lam * Real.exp (-P.lam * s) * c =
              (Real.exp (-P.lam * a) - Real.exp (-P.lam * b)) * c := by
            intro c a b
            rw [intervalIntegral.integral_mul_const, hE]
          have hd : ∀ s, 0 ≤ P.lam * Real.exp (-P.lam * s) := fun s => by positivity
          have hTb : ∀ v, K v → ∀ t ≤ P.T, ∀ x, 0 ≤ P.Top v (t, x) ∧ P.Top v (t, x) ≤ P.C x := by
            intro v hv t ht x
            rw [hTop]
            have h1 : 0 ≤ ∫ s in (0:ℝ)..(P.T - t), P.lam * Real.exp (-P.lam * s) * G v (t + s) x :=
              intervalIntegral.integral_nonneg (by linarith) (fun s _ =>
                mul_nonneg (hd s) (hGb v hv _ _).1)
            have h2 : (∫ s in (0:ℝ)..(P.T - t), P.lam * Real.exp (-P.lam * s) * G v (t + s) x) ≤
                ∫ s in (0:ℝ)..(P.T - t), P.lam * Real.exp (-P.lam * s) * P.C x :=
              intervalIntegral.integral_mono_on (by linarith) (hII v hv t x _ _) (hIc _ _ _)
                (fun s _ => mul_le_mul_of_nonneg_left (hGb v hv _ _).2 (hd s))
            rw [hEc] at h2
            have h3 : 0 ≤ Real.exp (-P.lam * (P.T - t)) * P.C x := by have := hC0 x; positivity
            simp only [mul_zero, Real.exp_zero] at h2
            constructor <;> nlinarith
          have hT0 : ∀ v, K v → ∀ t, P.Top v (t, 0) = 0 := by
            intro v hv t
            rw [hTop]
            simp [hG0 v hv, P.C_zero]
          have hTx : ∀ v, K v → ∀ t ≤ P.T, ∀ x, P.Top v (t, x) ≤ P.Top v (t, x + 1) := by
            intro v hv t ht x
            rw [hTop, hTop]
            have h2 : (∫ s in (0:ℝ)..(P.T - t), P.lam * Real.exp (-P.lam * s) * G v (t + s) x) ≤
                ∫ s in (0:ℝ)..(P.T - t), P.lam * Real.exp (-P.lam * s) * G v (t + s) (x + 1) :=
              intervalIntegral.integral_mono_on (by linarith) (hII v hv t x _ _) (hII v hv t _ _ _)
                (fun s _ => mul_le_mul_of_nonneg_left (hGx v hv _ _) (hd s))
            have h3 := mul_le_mul_of_nonneg_left (hCm (Nat.le_succ x))
              (Real.exp_pos (-P.lam * (P.T - t))).le
            linarith
          have hTc : ∀ v, K v → ∀ t ≤ P.T, ∀ x : ℕ, 1 ≤ x →
              2 * P.Top v (t, x) ≤ P.Top v (t, x - 1) + P.Top v (t, x + 1) := by
            intro v hv t ht x hx
            rw [hTop, hTop, hTop]
            have h2 : (∫ s in (0:ℝ)..(P.T - t), 2 * (P.lam * Real.exp (-P.lam * s) * G v (t + s) x)) ≤
                ∫ s in (0:ℝ)..(P.T - t), (P.lam * Real.exp (-P.lam * s) * G v (t + s) (x - 1) +
                  P.lam * Real.exp (-P.lam * s) * G v (t + s) (x + 1)) :=
              intervalIntegral.integral_mono_on (by linarith) ((hII v hv t x _ _).const_mul 2)
                ((hII v hv t _ _ _).add (hII v hv t _ _ _))
                (fun s _ => by
                  have := mul_le_mul_of_nonneg_left (hGc v hv (t + s) x hx) (hd s)
                  linarith)
            rw [intervalIntegral.integral_const_mul,
              intervalIntegral.integral_add (hII v hv t _ _ _) (hII v hv t _ _ _)] at h2
            have h3 := mul_le_mul_of_nonneg_left (by linarith [hCc x hx] :
              2 * P.C x ≤ P.C (x - 1) + P.C (x + 1)) (Real.exp_pos (-P.lam * (P.T - t))).le
            linarith
          have hTt : ∀ v, K v → ∀ t t', t ≤ t' → t' ≤ P.T → ∀ x, P.Top v (t, x) ≤ P.Top v (t', x) := by
            intro v hv t t' htt ht' x
            rw [hTop, hTop]
            rw [← intervalIntegral.integral_add_adjacent_intervals (hII v hv t x 0 (P.T - t'))
              (hII v hv t x (P.T - t') (P.T - t))]
            have h1 : (∫ s in (0:ℝ)..(P.T - t'), P.lam * Real.exp (-P.lam * s) * G v (t + s) x) ≤
                ∫ s in (0:ℝ)..(P.T - t'), P.lam * Real.exp (-P.lam * s) * G v (t' + s) x :=
              intervalIntegral.integral_mono_on (by linarith) (hII v hv t x _ _) (hII v hv t' x _ _)
                (fun s _ => mul_le_mul_of_nonneg_left (hGt v hv x (by linarith)) (hd s))
            have h2 : (∫ s in (P.T - t')..(P.T - t), P.lam * Real.exp (-P.lam * s) * G v (t + s) x) ≤
                ∫ s in (P.T - t')..(P.T - t), P.lam * Real.exp (-P.lam * s) * P.C x :=
              intervalIntegral.integral_mono_on (by linarith) (hII v hv t x _ _) (hIc _ _ _)
                (fun s _ => mul_le_mul_of_nonneg_left (hGb v hv _ _).2 (hd s))
            rw [hEc] at h2
            linarith
          have hContr : ∀ u v, K u → K v → ∀ t ≤ P.T, ∀ x (ε : ℝ),
              (∀ r, t ≤ r → ∀ y ≤ x, |u (r, y) - v (r, y)| ≤ ε) →
              |P.Top u (t, x) - P.Top v (t, x)| ≤ ε * (1 - Real.exp (-P.lam * (P.T - t))) := by
            intro u v hu hv t ht x ε hε
            rw [hTop, hTop]
            have e1 : (∫ s in (0:ℝ)..(P.T - t), P.lam * Real.exp (-P.lam * s) * G u (t + s) x) -
                (∫ s in (0:ℝ)..(P.T - t), P.lam * Real.exp (-P.lam * s) * G v (t + s) x) =
                ∫ s in (0:ℝ)..(P.T - t), (P.lam * Real.exp (-P.lam * s) * G u (t + s) x -
                  P.lam * Real.exp (-P.lam * s) * G v (t + s) x) :=
              (intervalIntegral.integral_sub (hII u hu t x _ _) (hII v hv t x _ _)).symm
            have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := MeasureTheory.volume)
              (f := fun s => P.lam * Real.exp (-P.lam * s) * G u (t + s) x -
                  P.lam * Real.exp (-P.lam * s) * G v (t + s) x) (show (0:ℝ) ≤ P.T - t by linarith)
            have h2 : (∫ s in (0:ℝ)..(P.T - t), |P.lam * Real.exp (-P.lam * s) * G u (t + s) x -
                  P.lam * Real.exp (-P.lam * s) * G v (t + s) x|) ≤
                ∫ s in (0:ℝ)..(P.T - t), P.lam * Real.exp (-P.lam * s) * ε :=
              intervalIntegral.integral_mono_on (by linarith)
                (((hII u hu t x _ _).sub (hII v hv t x _ _)).abs) (hIc _ _ _)
                (fun s hs => by
                  rw [← mul_sub, abs_mul, abs_of_nonneg (hd s)]
                  apply mul_le_mul_of_nonneg_left _ (hd s)
                  exact hinf _ _ x ε (fun w hw => by
                    rw [add_sub_add_left_eq_sub]
                    exact hε (t + s) (by linarith [hs.1]) (x - w) (Nat.sub_le _ _)))
            rw [hEc] at h2
            simp only [mul_zero, Real.exp_zero] at h2
            have : (∫ s in (0:ℝ)..(P.T - t), P.lam * Real.exp (-P.lam * s) * G u (t + s) x) +
                Real.exp (-P.lam * (P.T - t)) * P.C x -
                ((∫ s in (0:ℝ)..(P.T - t), P.lam * Real.exp (-P.lam * s) * G v (t + s) x) +
                Real.exp (-P.lam * (P.T - t)) * P.C x) =
                (∫ s in (0:ℝ)..(P.T - t), P.lam * Real.exp (-P.lam * s) * G u (t + s) x) -
                (∫ s in (0:ℝ)..(P.T - t), P.lam * Real.exp (-P.lam * s) * G v (t + s) x) := by ring
            rw [this, e1]
            linarith
          let Φ : (ℝ × ℕ → ℝ) → ℝ × ℕ → ℝ := fun v p => P.Top v (min p.1 P.T, p.2)
          have hΦK : ∀ v, K v → K (Φ v) := by
            intro v hv
            refine ⟨fun p => hTb v hv _ (min_le_right _ _) p.2, fun t => hT0 v hv _,
              fun t x hx => ?_, fun t => monotone_nat_of_le_succ fun x => hTx v hv _ (min_le_right _ _) x,
              fun x t t' h => hTt v hv _ _ (min_le_min_right _ h) (min_le_right _ _) x⟩
            have := hTc v hv _ (min_le_right t P.T) x hx
            simp only [Φ]
            linarith
          let w : ℕ → ℝ × ℕ → ℝ := fun n => Nat.rec (fun p => P.C p.2) (fun _ v => Φ v) n
          have hwS : ∀ n, w (n + 1) = Φ (w n) := fun n => rfl
          have hwK : ∀ n, K (w n) := by
            intro n
            induction n with
            | zero =>
              exact ⟨fun p => ⟨hC0 _, le_rfl⟩, fun t => P.C_zero, fun t x hx => hCc x hx,
                fun t => hCm, fun x => fun _ _ _ => le_rfl⟩
            | succ n ih => rw [hwS]; exact hΦK _ ih
          let q : ℝ → ℝ := fun t => 1 - Real.exp (-P.lam * (P.T - min t P.T))
          have hq0 : ∀ t, 0 ≤ q t := by
            intro t
            have : Real.exp (-P.lam * (P.T - min t P.T)) ≤ 1 := by
              rw [Real.exp_le_one_iff]
              have := min_le_right t P.T
              nlinarith
            simp only [q]; linarith
          have hq1 : ∀ t, q t < 1 := fun t => by simp only [q]; linarith [Real.exp_pos (-P.lam * (P.T - min t P.T))]
          have hqm : ∀ t r, min t P.T ≤ r → q r ≤ q t := by
            intro t r h
            simp only [q]
            have : min t P.T ≤ min r P.T := le_min h (min_le_right _ _)
            have := Real.exp_le_exp.2 (show -P.lam * (P.T - min t P.T) ≤ -P.lam * (P.T - min r P.T) by nlinarith)
            linarith
          have hstep : ∀ n (p : ℝ × ℕ), |w (n + 1) p - w n p| ≤ q p.1 ^ n * P.C p.2 := by
            intro n
            induction n with
            | zero =>
              intro p
              have h1 := (hwK 1).1 p
              show |w 1 p - w 0 p| ≤ q p.1 ^ 0 * P.C p.2
              rw [pow_zero, one_mul, show w 0 p = P.C p.2 from rfl, abs_le]
              constructor <;> linarith [h1.1, h1.2]
            | succ n ih =>
              intro p
              rw [hwS (n + 1), hwS n]
              have := hContr (w (n + 1)) (w n) (hwK (n + 1)) (hwK n) (min p.1 P.T) (min_le_right _ _) p.2
                (q p.1 ^ n * P.C p.2) (fun r hr y hy => by
                  refine (ih (r, y)).trans ?_
                  exact mul_le_mul (pow_le_pow_left₀ (hq0 _) (hqm _ _ hr) n) (hCm hy) (hC0 _)
                    (pow_nonneg (hq0 _) _))
              simp only [Φ]
              refine this.trans (le_of_eq ?_)
              simp only [q]; ring
          have hcauchy : ∀ p : ℝ × ℕ, CauchySeq fun n => w n p := fun p =>
            cauchySeq_of_le_geometric (q p.1) (P.C p.2) (hq1 _) (fun n => by
              rw [Real.dist_eq, abs_sub_comm, mul_comm]; exact hstep n p)
          let W : ℝ × ℕ → ℝ := fun p => Filter.limUnder Filter.atTop fun n => w n p
          have hWlim : ∀ p, Filter.Tendsto (fun n => w n p) Filter.atTop (nhds (W p)) :=
            fun p => (hcauchy p).tendsto_limUnder
          have hWdist : ∀ p n, |w n p - W p| ≤ P.C p.2 * q p.1 ^ n / (1 - q p.1) := fun p n => by
            rw [← Real.dist_eq]
            exact dist_le_of_le_geometric_of_tendsto (q p.1) (P.C p.2) (hq1 _) (fun n => by
              rw [Real.dist_eq, abs_sub_comm, mul_comm]; exact hstep n p) (hWlim p) n
          have hWK : K W := by
            refine ⟨fun p => ⟨ge_of_tendsto' (hWlim p) (fun n => ((hwK n).1 p).1),
                le_of_tendsto' (hWlim p) (fun n => ((hwK n).1 p).2)⟩,
              fun t => le_antisymm (le_of_tendsto' (hWlim _) (fun n => ((hwK n).2.1 t).le))
                (ge_of_tendsto' (hWlim _) (fun n => ((hwK n).2.1 t).ge)), fun t x hx => ?_,
              fun t => monotone_nat_of_le_succ fun x => le_of_tendsto_of_tendsto' (hWlim _) (hWlim _)
                (fun n => (hwK n).2.2.2.1 t (Nat.le_succ x)),
              fun x t t' h => le_of_tendsto_of_tendsto' (hWlim _) (hWlim _)
                (fun n => (hwK n).2.2.2.2 x h)⟩
            have := le_of_tendsto_of_tendsto' ((hWlim (t, x)).const_mul 2)
              ((hWlim (t, x - 1)).add (hWlim (t, x + 1)))
              (fun n => by have := (hwK n).2.2.1 t x hx; linarith)
            linarith
          have hfix : ∀ t ≤ P.T, ∀ x, P.Top W (t, x) = W (t, x) := by
            intro t ht x
            have hmt : min t P.T = t := min_eq_left ht
            have hb : ∀ n, |w (n + 1) (t, x) - P.Top W (t, x)| ≤
                P.C x * q t ^ n / (1 - q t) := by
              intro n
              rw [hwS]
              simp only [Φ, hmt]
              refine (hContr (w n) W (hwK n) hWK t ht x (P.C x * q t ^ n / (1 - q t)) ?_).trans ?_
              · intro r hr y hy
                refine (hWdist (r, y) n).trans ?_
                have hq := hqm t r (by rw [hmt]; exact hr)
                have h1 := hq1 t
                have h2 := hq0 r
                have h3 : 0 < 1 - q t := by linarith
                have h4 : 1 - q t ≤ 1 - q r := by linarith
                exact div_le_div₀ (by have := hC0 x; have := hq0 t; positivity)
                  (mul_le_mul (hCm hy) (pow_le_pow_left₀ h2 hq n) (pow_nonneg h2 _) (hC0 _)) h3 h4
              · have h0 : 0 ≤ P.C x * q t ^ n / (1 - q t) := by
                  have := hC0 x; have := hq0 t; have := hq1 t
                  apply div_nonneg (by positivity) (by linarith)
                have : 0 < Real.exp (-P.lam * (P.T - t)) := Real.exp_pos _
                nlinarith
            have hlim1 : Filter.Tendsto (fun n => w (n + 1) (t, x)) Filter.atTop (nhds (P.Top W (t, x))) := by
              rw [tendsto_iff_dist_tendsto_zero]
              refine squeeze_zero (g := fun n => P.C x * q t ^ n / (1 - q t)) (fun n => dist_nonneg) (fun n => by rw [Real.dist_eq]; exact hb n) ?_
              have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (hq0 t) (hq1 t)).const_mul (P.C x)).div_const
                (1 - q t)
              simpa using this
            exact tendsto_nhds_unique hlim1 ((hWlim (t, x)).comp (Filter.tendsto_add_atTop_nat 1))
          have hcont : ∀ x, Continuous fun t => P.Top W (t, x) := by
            intro x
            let h : ℝ → ℝ := fun r => P.lam * Real.exp (-P.lam * r) * G W r x
            have hh : ∀ a b, IntervalIntegrable h MeasureTheory.volume a b :=
              fun a b => hInt (fun r => G W r x) (hGt W hWK x) a b
            have heq : ∀ t, P.Top W (t, x) = Real.exp (P.lam * t) *
                ((∫ r in (0:ℝ)..P.T, h r) - ∫ r in (0:ℝ)..t, h r) +
                Real.exp (-P.lam * (P.T - t)) * P.C x := by
              intro t
              rw [hTop, intervalIntegral.integral_interval_sub_left (hh _ _) (hh _ _)]
              congr 1
              have : ∀ s, P.lam * Real.exp (-P.lam * s) * G W (t + s) x =
                  (fun r => Real.exp (P.lam * t) * h r) (t + s) := by
                intro s
                simp only [h]
                have : Real.exp (-P.lam * s) = Real.exp (P.lam * t) * Real.exp (-P.lam * (t + s)) := by
                  rw [← Real.exp_add]; ring_nf
                rw [this]; ring
              simp_rw [this]
              rw [intervalIntegral.integral_comp_add_left (fun r => Real.exp (P.lam * t) * h r) t,
                intervalIntegral.integral_const_mul]
              simp
            have hp := intervalIntegral.continuous_primitive hh 0
            rw [show (fun t => P.Top W (t, x)) = _ from funext heq]
            fun_prop
          refine ⟨W, hfix, fun t _ x => hWK.1 (t, x), fun t _ => hWK.2.1 t,
            fun t _ x hx => hWK.2.2.1 t x hx, fun x => ?_, fun x => (hWK.2.2.2.2 x).monotoneOn _,
            fun t _ => hWK.2.2.2.1 t⟩
          exact (hcont x).continuousOn.congr (fun t ht => (hfix t ht x).symm)
        have hCmono : Monotone P.C := P.C_strictMono.monotone
        have hC0 : ∀ x, 0 ≤ P.C x := fun x => P.C_zero ▸ hCmono (Nat.zero_le x)
        have HC : ∀ (a : ℝ) (A B : ℝ × ℕ → ENNReal) (K : ℕ → ℝ),
            (∀ t ∈ Set.Icc a P.T, ∀ y, A (t, y) ≤ ENNReal.ofReal (K y)) → Monotone K →
            (∀ t ∈ Set.Icc a P.T, ∀ y (D : ENNReal),
              (∀ r ∈ Set.Icc t P.T, ∀ z ≤ y, A (r, z) ≤ B (r, z) + D) →
              A (t, y) ≤ B (t, y) + D * ENNReal.ofReal (1 - Real.exp (-P.lam * (P.T - a)))) →
            ∀ t ∈ Set.Icc a P.T, ∀ y, A (t, y) ≤ B (t, y) := by
          intro a A B K hAK hK hstep t ht x
          set q := ENNReal.ofReal (1 - Real.exp (-P.lam * (P.T - a))) with hq
          have hq1 : q < 1 := by
            rw [hq, ENNReal.ofReal_lt_one]; have := Real.exp_pos (-P.lam * (P.T - a)); linarith
          set D : ENNReal := ⨆ r ∈ Set.Icc a P.T, ⨆ z ∈ Set.Iic x, (A (r, z) - B (r, z)) with hD
          have hDle : ∀ r ∈ Set.Icc a P.T, ∀ z ≤ x, A (r, z) - B (r, z) ≤ D := fun r hr z hz =>
            le_iSup₂_of_le (f := fun r _ => ⨆ z ∈ Set.Iic x, (A (r, z) - B (r, z))) r hr
              (le_iSup₂_of_le (f := fun z _ => A (r, z) - B (r, z)) z hz le_rfl)
          have hDfin : D ≠ ⊤ := by
            apply ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := K x))
            refine iSup₂_le fun r hr => iSup₂_le fun z hz => ?_
            exact tsub_le_self.trans ((hAK r hr z).trans (ENNReal.ofReal_le_ofReal (hK hz)))
          have hDD : D ≤ D * q := by
            refine iSup₂_le fun r hr => iSup₂_le fun z hz => ?_
            rw [tsub_le_iff_left]
            apply hstep r hr z D
            intro r' hr' z' hz'
            rw [← tsub_le_iff_left]
            exact hDle r' ⟨hr.1.trans hr'.1, hr'.2⟩ z' (le_trans hz' hz)
          have hD0 : D = 0 := by
            by_contra h
            have : D * q < D := by
              calc D * q < D * 1 := by
                    rw [mul_comm D q, mul_comm D 1]; exact ENNReal.mul_lt_mul_left h hDfin hq1
                _ = D := mul_one D
            exact absurd hDD (not_le.2 this)
          have := hDle t ht x le_rfl
          rw [hD0, nonpos_iff_eq_zero, tsub_eq_zero_iff_le] at this
          exact this
        have Hclamp : ∀ a r, a ≤ P.T → r ∈ Set.Icc a P.T → max a (min r P.T) = r := by
          intro a r _ hr; rw [min_eq_left hr.2, max_eq_right hr.1]
        have Hclamp_mem : ∀ a r, a ≤ P.T → max a (min r P.T) ∈ Set.Icc a P.T := fun a r h =>
          ⟨le_max_left _ _, max_le h (min_le_right _ _)⟩
        have HG : ∀ a ≤ P.T, ∀ w : ℝ × ℕ → ℝ,
            (∀ t ∈ Set.Icc a P.T, ∀ x, 0 ≤ w (t, x) ∧ w (t, x) ≤ P.C x) →
            (∀ x, ContinuousOn (fun t => w (t, x)) (Set.Icc a P.T)) →
            ∀ t ∈ Set.Icc a P.T, ∀ y, ∃ G : ℝ → ℝ, Measurable G ∧ (∀ r, 0 ≤ G r) ∧
              (∀ r, G r ≤ 2 * P.C y) ∧
              (∀ r ∈ Set.Icc a P.T, ∀ u ≤ y, G r ≤ P.C u + w (r, y - u)) ∧
              (∀ r ∈ Set.Icc a P.T, G r = P.C (P.fstar w (r, y)) + w (r, y - P.fstar w (r, y))) ∧
              ENNReal.ofReal (P.Top w (t, y)) = ∫⁻ s, (if t + s ≤ P.T then ENNReal.ofReal (G (t + s))
                else ENNReal.ofReal (P.C y)) ∂(ProbabilityTheory.expMeasure P.lam) := by
          intro a ha w hw hwc t ht y
          set G : ℝ → ℝ := fun r => (Finset.range (y + 1)).inf' Finset.nonempty_range_add_one
            (fun u => P.C u + w (max a (min r P.T), y - u)) with hGdef
          have hGm : Measurable G := by
            apply Continuous.measurable
            apply Continuous.finset_inf'_apply Finset.nonempty_range_add_one
            intro u _
            apply continuous_const.add
            exact (hwc (y - u)).comp_continuous
              (continuous_const.max (continuous_id.min continuous_const)) (fun r => Hclamp_mem a r ha)
          have hG0 : ∀ r, 0 ≤ G r := by
            intro r
            apply Finset.le_inf'
            intro u _
            exact add_nonneg (hC0 u) (hw _ (Hclamp_mem a r ha) _).1
          have hGK : ∀ r, G r ≤ 2 * P.C y := by
            intro r
            refine (Finset.inf'_le _ (Finset.mem_range.2 (Nat.lt_succ_self y))).trans ?_
            simp only [Nat.sub_self]
            have := (hw _ (Hclamp_mem a r ha) 0).2
            rw [P.C_zero] at this; linarith [hC0 y]
          have hGle : ∀ r ∈ Set.Icc a P.T, ∀ u ≤ y, G r ≤ P.C u + w (r, y - u) := by
            intro r hr u hu
            refine (Finset.inf'_le _ (Finset.mem_range.2 (Nat.lt_succ_of_le hu))).trans ?_
            simp only [Hclamp a r ha hr, le_refl]
          have hGeq : ∀ r ∈ Set.Icc a P.T,
              G r = P.C (P.fstar w (r, y)) + w (r, y - P.fstar w (r, y)) := by
            intro r hr
            obtain ⟨h1, h2⟩ := L_fstar_spec P w (r, y)
            apply le_antisymm (hGle r hr _ h1)
            apply Finset.le_inf'
            intro u hu
            simp only [Hclamp a r ha hr]
            exact h2 u (Nat.lt_succ_iff.1 (Finset.mem_range.1 hu))
          refine ⟨G, hGm, hG0, hGK, hGle, hGeq, ?_⟩
          rw [L_conv P t ht.2 G hGm hG0 (2 * P.C y) hGK (P.C y) (hC0 y)]
          congr 1
          unfold TradeExec.Top
          congr 1
          apply intervalIntegral.integral_congr
          intro s hs
          rw [Set.uIcc_of_le (by linarith [ht.2])] at hs
          have hmem : t + s ∈ Set.Icc a P.T := ⟨by linarith [ht.1, hs.1], by linarith [hs.2]⟩
          simp only [hGdef, Hclamp a (t + s) ha hmem]
        have HL : ∀ a ≤ P.T, ∀ w : ℝ × ℕ → ℝ,
            (∀ t ∈ Set.Icc a P.T, ∀ x, 0 ≤ w (t, x) ∧ w (t, x) ≤ P.C x) →
            (∀ x, ContinuousOn (fun t => w (t, x)) (Set.Icc a P.T)) →
            (∀ t ∈ Set.Icc a P.T, ∀ x, P.Top w (t, x) = w (t, x)) →
            ∀ t ∈ Set.Icc a P.T, ∀ x, ENNReal.ofReal (w (t, x)) ≤ P.V (t, x) := by
          intro a ha w hw hwc hfix
          refine HC a (fun p => ENNReal.ofReal (w p)) P.V P.C
            (fun t ht y => ENNReal.ofReal_le_ofReal (hw t ht y).2) hCmono ?_
          intro t ht y D hD
          obtain ⟨G, hGm, hG0, hGK, hGle, -, hGint⟩ := HG a ha w hw hwc t ht y
          have hq : ENNReal.ofReal (1 - Real.exp (-P.lam * (P.T - t))) ≤
              ENNReal.ofReal (1 - Real.exp (-P.lam * (P.T - a))) := by
            apply ENNReal.ofReal_le_ofReal
            have : Real.exp (-P.lam * (P.T - a)) ≤ Real.exp (-P.lam * (P.T - t)) := by
              apply Real.exp_le_exp.2; nlinarith [P.lam_pos, ht.1]
            linarith
          show ENNReal.ofReal (w (t, y)) ≤ P.V (t, y) + D * _
          rw [← hfix t ht y, hGint]
          unfold TradeExec.V
          rw [ENNReal.iInf_add]
          refine le_iInf fun g => ?_
          calc ∫⁻ s, (if t + s ≤ P.T then ENNReal.ofReal (G (t + s)) else ENNReal.ofReal (P.C y))
                ∂(ProbabilityTheory.expMeasure P.lam)
              ≤ ∫⁻ s, ((if t + s ≤ P.T then ENNReal.ofReal (P.C ((g 0).1 (s, ((fun _ => 0), (t, y))))) +
                  P.V (t + s, y - (g 0).1 (s, ((fun _ => 0), (t, y)))) else ENNReal.ofReal (P.C y)) +
                  (if t + s ≤ P.T then D else 0)) ∂(ProbabilityTheory.expMeasure P.lam) := by
                apply MeasureTheory.lintegral_mono_ae
                filter_upwards [L_ae_pos P] with s hs
                split_ifs with h
                · have hr : t + s ∈ Set.Icc a P.T := ⟨by linarith [ht.1], h⟩
                  set u := (g 0).1 (s, ((fun _ => 0), (t, y)))
                  have hu : u ≤ y := (g 0).2.2 _
                  calc ENNReal.ofReal (G (t + s)) ≤ ENNReal.ofReal (P.C u + w (t + s, y - u)) :=
                        ENNReal.ofReal_le_ofReal (hGle _ hr u hu)
                    _ = ENNReal.ofReal (P.C u) + ENNReal.ofReal (w (t + s, y - u)) :=
                        ENNReal.ofReal_add (hC0 u) (hw _ hr _).1
                    _ ≤ ENNReal.ofReal (P.C u) + (P.V (t + s, y - u) + D) := by
                        gcongr; exact hD _ ⟨by linarith, h⟩ _ (Nat.sub_le _ _)
                    _ = _ := by ring
                · simp
            _ = ∫⁻ s, (if t + s ≤ P.T then ENNReal.ofReal (P.C ((g 0).1 (s, ((fun _ => 0), (t, y))))) +
                  P.V (t + s, y - (g 0).1 (s, ((fun _ => 0), (t, y)))) else ENNReal.ofReal (P.C y))
                  ∂(ProbabilityTheory.expMeasure P.lam) +
                ∫⁻ s, (if t + s ≤ P.T then D else 0) ∂(ProbabilityTheory.expMeasure P.lam) := by
                apply MeasureTheory.lintegral_add_right
                exact Measurable.ite (measurableSet_le (measurable_const.add measurable_id)
                  measurable_const) measurable_const measurable_const
            _ ≤ P.Vstrat g (t, y) + D * ENNReal.ofReal (1 - Real.exp (-P.lam * (P.T - a))) := by
                gcongr
                · exact L_rec_ge P g t y
                · exact (L_ind P t D).trans (by gcongr)
        have HU : ∀ a ≤ P.T, ∀ w : ℝ × ℕ → ℝ,
            (∀ t ∈ Set.Icc a P.T, ∀ x, 0 ≤ w (t, x) ∧ w (t, x) ≤ P.C x) →
            (∀ x, ContinuousOn (fun t => w (t, x)) (Set.Icc a P.T)) →
            (∀ t ∈ Set.Icc a P.T, ∀ x, P.Top w (t, x) = w (t, x)) →
            ∀ φ : ℝ → ℕ → ℕ, (∀ x, Measurable fun t => φ t x) →
            (∀ r ∈ Set.Icc a P.T, ∀ x, φ r x = P.fstar w (r, x)) →
            ∀ g : TradeStrategy, (∀ n q, (g n).1 q = φ (q.2.2.1 + q.1) q.2.2.2) →
            ∀ t ∈ Set.Icc a P.T, ∀ x, P.Vstrat g (t, x) ≤ ENNReal.ofReal (w (t, x)) := by
          intro a ha w hw hwc hfix φ hφm hφ g hg
          refine HC a (fun p => P.Vstrat g p) (fun p => ENNReal.ofReal (w p)) (fun x => 2 * P.C x)
            (fun t _ y => L_bound P g t y) (fun x x' h => by have := hCmono h; dsimp only; linarith) ?_
          intro t ht y D hD
          obtain ⟨G, hGm, hG0, hGK, -, hGeq, hGint⟩ := HG a ha w hw hwc t ht y
          have hq : ENNReal.ofReal (1 - Real.exp (-P.lam * (P.T - t))) ≤
              ENNReal.ofReal (1 - Real.exp (-P.lam * (P.T - a))) := by
            apply ENNReal.ofReal_le_ofReal
            have : Real.exp (-P.lam * (P.T - a)) ≤ Real.exp (-P.lam * (P.T - t)) := by
              apply Real.exp_le_exp.2; nlinarith [P.lam_pos, ht.1]
            linarith
          show P.Vstrat g (t, y) ≤ ENNReal.ofReal (w (t, y)) + D * _
          calc P.Vstrat g (t, y) ≤ ∫⁻ s, (if t + s ≤ P.T then ENNReal.ofReal (P.C (φ (t + s) y)) +
                P.Vstrat g (t + s, y - φ (t + s) y) else ENNReal.ofReal (P.C y))
                ∂(ProbabilityTheory.expMeasure P.lam) := L_rec_markov P φ hφm g hg t y
            _ ≤ ∫⁻ s, ((if t + s ≤ P.T then ENNReal.ofReal (G (t + s)) else ENNReal.ofReal (P.C y)) +
                  (if t + s ≤ P.T then D else 0)) ∂(ProbabilityTheory.expMeasure P.lam) := by
                apply MeasureTheory.lintegral_mono_ae
                filter_upwards [L_ae_pos P] with s hs
                split_ifs with h
                · have hr : t + s ∈ Set.Icc a P.T := ⟨by linarith [ht.1], h⟩
                  rw [hGeq _ hr, ← hφ _ hr, ENNReal.ofReal_add (hC0 _) (hw _ hr _).1, add_assoc]
                  gcongr
                  exact hD _ ⟨by linarith, h⟩ _ (Nat.sub_le _ _)
                · simp
            _ = ∫⁻ s, (if t + s ≤ P.T then ENNReal.ofReal (G (t + s)) else ENNReal.ofReal (P.C y))
                  ∂(ProbabilityTheory.expMeasure P.lam) +
                ∫⁻ s, (if t + s ≤ P.T then D else 0) ∂(ProbabilityTheory.expMeasure P.lam) := by
                apply MeasureTheory.lintegral_add_right
                exact Measurable.ite (measurableSet_le (measurable_const.add measurable_id)
                  measurable_const) measurable_const measurable_const
            _ ≤ ENNReal.ofReal (w (t, y)) + D * ENNReal.ofReal (1 - Real.exp (-P.lam * (P.T - a))) := by
                rw [← hGint, hfix t ht y]
                gcongr
                exact (L_ind P t D).trans (by gcongr)
        have Hmk : ∀ φ : ℝ → ℕ → ℕ, (∀ x, Measurable fun t => φ t x) → (∀ t x, φ t x ≤ x) →
            ∃ g : TradeStrategy, ∀ n q, (g n).1 q = φ (q.2.2.1 + q.1) q.2.2.2 := by
          intro φ hφm hφ
          refine ⟨fun n => ⟨fun q => φ (q.2.2.1 + q.1) q.2.2.2, ?_, fun q => hφ _ _⟩, fun n q => rfl⟩
          have h2 : Measurable (fun p : ℝ × ℕ => φ p.1 p.2) :=
            measurable_from_prod_countable_left (f := fun p : ℝ × ℕ => φ p.1 p.2) (fun y => hφm y)
          exact h2.comp ((measurable_snd.snd.fst.add measurable_fst).prodMk measurable_snd.snd.snd)
        have Hfcongr : ∀ (v v' : ℝ × ℕ → ℝ) (p : ℝ × ℕ), (∀ z, v (p.1, z) = v' (p.1, z)) →
            P.fstar v p = P.fstar v' p := by
          intro v v' p h
          unfold TradeExec.fstar
          exact Nat.find_congr' (by intro n; simp only [h])
        have HV : ∀ a ≤ P.T, ∀ w : ℝ × ℕ → ℝ,
            (∀ t ∈ Set.Icc a P.T, ∀ x, 0 ≤ w (t, x) ∧ w (t, x) ≤ P.C x) →
            (∀ x, ContinuousOn (fun t => w (t, x)) (Set.Icc a P.T)) →
            (∀ t ∈ Set.Icc a P.T, ∀ x, P.Top w (t, x) = w (t, x)) →
            ∀ t ∈ Set.Icc a P.T, ∀ x, P.V (t, x) = ENNReal.ofReal (w (t, x)) := by
          intro a ha w hw hwc hfix t ht x
          apply le_antisymm
          · set φ : ℝ → ℕ → ℕ := fun r z => P.fstar (fun p => w (max a (min p.1 P.T), p.2)) (r, z)
              with hφdef
            have hφm : ∀ z, Measurable fun r => φ r z := fun z => L_fstar_meas P _ (fun z' =>
              ((hwc z').comp_continuous (continuous_const.max (continuous_id.min continuous_const))
                (fun r => Hclamp_mem a r ha)).measurable) z
            have hφle : ∀ r z, φ r z ≤ z := fun r z => (L_fstar_spec P _ (r, z)).1
            obtain ⟨g, hg⟩ := Hmk φ hφm hφle
            have hφ : ∀ r ∈ Set.Icc a P.T, ∀ z, φ r z = P.fstar w (r, z) := by
              intro r hr z
              exact Hfcongr _ _ (r, z) (fun z' => by simp only [Hclamp a r ha hr])
            exact (iInf_le _ g).trans (HU a ha w hw hwc hfix φ hφm hφ g hg t ht x)
          · exact HL a ha w hw hwc hfix t ht x
        obtain ⟨W, hWfix, hWb, hW0, hWcx, hWc, hWmt, hWmx⟩ := L_W P
        have hWb' : ∀ a, ∀ t ∈ Set.Icc a P.T, ∀ x, 0 ≤ W (t, x) ∧ W (t, x) ≤ P.C x :=
          fun a t ht x => hWb t ht.2 x
        have hWc' : ∀ a x, ContinuousOn (fun t => W (t, x)) (Set.Icc a P.T) :=
          fun a x => (hWc x).mono (fun t ht => ht.2)
        have hWfix' : ∀ a, ∀ t ∈ Set.Icc a P.T, ∀ x, P.Top W (t, x) = W (t, x) :=
          fun a t ht x => hWfix t ht.2 x
        have hVW : ∀ t ≤ P.T, ∀ x, P.V (t, x) = ENNReal.ofReal (W (t, x)) := fun t ht x =>
          HV t ht W (hWb' t) (hWc' t) (hWfix' t) t ⟨le_rfl, ht⟩ x
        have hVC : ∀ t, P.T < t → ∀ x, P.V (t, x) = ENNReal.ofReal (P.C x) := by
          intro t ht x
          apply le_antisymm (L_V_le P t x)
          refine le_iInf fun g => le_trans ?_ (L_rec_ge P g t x)
          rw [MeasureTheory.lintegral_congr_ae (g := fun _ => ENNReal.ofReal (P.C x))]
          · haveI := ProbabilityTheory.isProbabilityMeasure_expMeasure P.lam_pos; simp
          · filter_upwards [L_ae_pos P] with s hs
            rw [if_neg (by linarith)]
        have hVfin : ∀ p, P.V p ≠ ⊤ := fun p =>
          ne_top_of_le_ne_top ENNReal.ofReal_ne_top (L_V_le P p.1 p.2)
        have hVrW : ∀ t ≤ P.T, ∀ x, Vr (t, x) = W (t, x) := by
          intro t ht x
          show (P.V (t, x)).toReal = _
          rw [hVW t ht x, ENNReal.toReal_ofReal (hWb t ht x).1]
        have hVrC : ∀ t, P.T < t → ∀ x, Vr (t, x) = P.C x := by
          intro t ht x
          show (P.V (t, x)).toReal = _
          rw [hVC t ht x, ENNReal.toReal_ofReal (hC0 x)]
        have hVrmeas : ∀ x, Measurable fun t => Vr (t, x) := by
          intro x
          have : (fun t => Vr (t, x)) = fun t => if t ≤ P.T then W (min t P.T, x) else P.C x := by
            funext t
            split_ifs with h
            · rw [hVrW t h, min_eq_left h]
            · exact hVrC t (not_le.1 h) x
          rw [this]
          exact Measurable.ite measurableSet_Iic ((hWc x).comp_continuous
            (continuous_id.min continuous_const) (fun t => (min_le_right t P.T : _))).measurable measurable_const
        have hfm : ∀ x, Measurable fun t => f (t, x) := fun x => L_fstar_meas P Vr hVrmeas x
        obtain ⟨gs, hgs⟩ := Hmk (fun r z => f (r, z)) hfm (fun r z => (L_fstar_spec P Vr (r, z)).1)
        have hgsV : ∀ t ∈ Set.Icc 0 P.T, ∀ x, P.Vstrat gs (t, x) = P.V (t, x) := by
          intro t ht x
          apply le_antisymm
          · rw [hVW t ht.2 x]
            exact HU 0 P.T_pos.le W (hWb' 0) (hWc' 0) (hWfix' 0) (fun r z => f (r, z)) hfm
              (fun r hr z => Hfcongr Vr W (r, z) (fun z' => hVrW r hr.2 z')) gs hgs t ht x
          · exact iInf_le _ gs
        have hVrcx : ∀ t ∈ Set.Icc 0 P.T, ∀ x : ℕ, 1 ≤ x →
            Vr (t, x) - Vr (t, x - 1) ≤ Vr (t, x + 1) - Vr (t, x) := by
          intro t ht x hx
          rw [hVrW t ht.2, hVrW t ht.2, hVrW t ht.2]
          exact hWcx t ht.2 x hx
        refine ⟨⟨hVfin, ?_, ?_, ?_⟩, ⟨gs, hgs, hgsV⟩, fun t ht x => L_fstar_mono P Vr t (hVrcx t ht) x⟩
        · refine ⟨⟨1, ?_⟩, ?_, ?_, hVrcx, ?_, ?_, ?_⟩
          · intro t ht x
            rw [hVrW t ht.2, one_mul, abs_of_nonneg (hWb t ht.2 x).1]
            exact (hWb t ht.2 x).2
          · intro t ht x
            rw [hVrW t ht.2]
            exact (hWb t ht.2 x).2
          · intro t ht
            rw [hVrW t ht.2]
            exact hW0 t ht.2
          · intro x
            exact (hWc' 0 x).congr (fun t ht => hVrW t ht.2 x)
          · intro x a ha b hb hab
            show Vr (a, x) ≤ Vr (b, x)
            rw [hVrW a ha.2, hVrW b hb.2]
            exact hWmt x ha.2 hb.2 hab
          · intro t ht a b hab
            show Vr (t, a) ≤ Vr (t, b)
            rw [hVrW t ht.2, hVrW t ht.2]
            exact hWmx t ht.2 hab
        · intro t ht x
          have : P.Top Vr (t, x) = P.Top W (t, x) := by
            unfold TradeExec.Top
            congr 1
            apply intervalIntegral.integral_congr
            intro s hs
            rw [Set.uIcc_of_le (by linarith [ht.2])] at hs
            have h1 : t + s ≤ P.T := by linarith [hs.2]
            simp only [hVrW (t + s) h1]
          rw [this, hWfix t ht.2 x, hVrW t ht.2 x]
        · intro w hw hfixw t ht x
          have hw0 : ∀ t ∈ Set.Icc 0 P.T, ∀ x, 0 ≤ w (t, x) := by
            intro t ht x
            have := hw.2.2.2.2.2.2 t ht (Nat.zero_le x)
            simp only at this
            rw [hw.2.2.1 t ht] at this
            exact this
          have hwb : ∀ t ∈ Set.Icc 0 P.T, ∀ x, 0 ≤ w (t, x) ∧ w (t, x) ≤ P.C x :=
            fun t ht x => ⟨hw0 t ht x, hw.2.1 t ht x⟩
          have e1 := HV 0 P.T_pos.le w hwb hw.2.2.2.2.1 hfixw t ht x
          rw [hVW t ht.2 x, ENNReal.ofReal_eq_ofReal_iff (hWb t ht.2 x).1 (hw0 t ht x)] at e1
          rw [hVrW t ht.2 x, e1]
