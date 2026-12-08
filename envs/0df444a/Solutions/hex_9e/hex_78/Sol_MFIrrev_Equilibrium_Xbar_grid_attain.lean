-- Prove2me | solution 1 for MFIrrev.Equilibrium.Xbar_grid_attain
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T20:58:44.101477+00:00
-- url     : https://prove2.me/submissions/d48ecd7c-f900-45cf-bdcd-0eaeb4385b55

import Mathlib
import Definitions.hex_91.hex_99.Def_MFIrrev_Equilibrium_StoppingProblem
import Theorems.hex_e4.hex_05.Thm_MFIrrev_Equilibrium_ito_exponential_le_one
import Theorems.hex_5e.hex_10.Thm_MFIrrev_Equilibrium_Xbar_markov_set

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BoundedContinuousFunction

namespace MFIrrevOS
open MFIrrev.Equilibrium

/-- right grid point `(k+1)/(n+1)` -/
noncomputable def kk (n k : ℕ) : ℝ≥0 := Real.toNNReal (((k : ℝ) + 1) / ((n : ℝ) + 1))

/-- grid index of `t` -/
noncomputable def fl (n : ℕ) (t : ℝ) : ℕ := ⌊((n : ℝ) + 1) * t⌋₊

lemma kk_fl_bounds (n : ℕ) (t : ℝ) :
    ((t.toNNReal : ℝ≥0) : ℝ) < kk n (fl n t) ∧
      (kk n (fl n t) : ℝ) ≤ (t.toNNReal : ℝ) + 1 / ((n : ℝ) + 1) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hfl : fl n t = ⌊((n : ℝ) + 1) * (t.toNNReal : ℝ)⌋₊ := by
    unfold fl
    rcases le_or_gt 0 t with ht | ht
    · rw [Real.coe_toNNReal _ ht]
    · rw [Real.toNNReal_of_nonpos ht.le, NNReal.coe_zero, mul_zero, Nat.floor_zero]
      exact Nat.floor_of_nonpos (by nlinarith)
  set u : ℝ := (t.toNNReal : ℝ) with hu
  have hu0 : 0 ≤ u := NNReal.coe_nonneg _
  have hpos : 0 ≤ (((fl n t : ℕ) : ℝ) + 1) / ((n : ℝ) + 1) := by positivity
  unfold kk
  rw [Real.coe_toNNReal _ hpos, hfl]
  have h1 := Nat.lt_floor_add_one (((n : ℝ) + 1) * u)
  have h2 := Nat.floor_le (mul_nonneg hn.le hu0)
  constructor
  · rw [lt_div_iff₀ hn]; linarith
  · rw [div_le_iff₀ hn]
    have : (u + 1 / ((n : ℝ) + 1)) * ((n : ℝ) + 1) = ((n : ℝ) + 1) * u + 1 := by
      field_simp
    rw [this]; linarith

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

lemma eps_eventually (S : Setting Ω)
    (hR : ∀ (ω : Ω) (t : ℝ≥0), ∃ h : ℝ≥0, 0 < h ∧ ∀ s, t ≤ s → s < t + h → S.ε s ω = S.ε t ω)
    (t : ℝ) (ω : Ω) :
    ∀ᶠ n : ℕ in atTop, S.ε (kk n (fl n t)) ω = S.ε t.toNNReal ω := by
  obtain ⟨h, hh, hc⟩ := hR ω t.toNNReal
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show (0 : ℝ) < h from hh)
  filter_upwards [eventually_ge_atTop N] with n hn
  obtain ⟨b1, b2⟩ := kk_fl_bounds n t
  apply hc
  · exact le_of_lt (by exact_mod_cast b1)
  · have : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      have : (N : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have : (kk n (fl n t) : ℝ) < (t.toNNReal : ℝ) + (h : ℝ) := by linarith
    exact_mod_cast this

lemma epsG_meas (S : Setting Ω) (hA : ∀ t, Measurable[S.ℱ t] (S.ε t))
    (hR : ∀ (ω : Ω) (t : ℝ≥0), ∃ h : ℝ≥0, 0 < h ∧ ∀ s, t ≤ s → s < t + h → S.ε s ω = S.ε t ω)
    (g : Fin 2 → ℝ) : Measurable (fun p : ℝ × Ω => g (S.ε p.1.toNNReal p.2)) := by
  have hmeas : ∀ n : ℕ, Measurable (fun p : ℝ × Ω => g (S.ε (kk n (fl n p.1)) p.2)) := by
    intro n
    have h1 : Measurable (fun q : ℕ × Ω => g (S.ε (kk n q.1) q.2)) := by
      refine measurable_from_prod_countable_right
        (f := fun q : ℕ × Ω => g (S.ε (kk n q.1) q.2)) (fun k => ?_)
      have hk : Measurable (S.ε (kk n k)) := (hA (kk n k)).mono (S.ℱ.le (kk n k)) le_rfl
      exact (measurable_of_countable g).comp hk
    have h2 : Measurable (fun p : ℝ × Ω => (fl n p.1, p.2)) := by
      refine Measurable.prodMk ?_ measurable_snd
      unfold fl
      exact Nat.measurable_floor.comp ((measurable_const.mul measurable_id).comp measurable_fst)
    exact Measurable.comp (g := fun q : ℕ × Ω => g (S.ε (kk n q.1) q.2))
      (f := fun p : ℝ × Ω => (fl n p.1, p.2)) h1 h2
  refine measurable_of_tendsto_metrizable hmeas ?_
  rw [tendsto_pi_nhds]
  intro p
  apply tendsto_const_nhds.congr'
  filter_upwards [eps_eventually S hR p.1 p.2] with n hn
  simp [hn]

lemma intervalIntegrable_of_bdd {f : ℝ → ℝ} (hf : Measurable f) (C : ℝ) (hC : ∀ x, |f x| ≤ C)
    (a b : ℝ) : IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := C) (by simp) hf.aestronglyMeasurable ?_
  exact Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hC x

lemma M_meas (m : Params) (P : Measure Ω) (S : Setting Ω) (hS : IsSetting m P S) (t : ℝ≥0) :
    Measurable (S.M t) := by
  obtain ⟨hP, hcomp, hB, hchain, -, -, -, hito, -, -⟩ := hS
  have := hcomp
  obtain ⟨a, ha, -, -, hJ⟩ := hito.2 t
  have : AEMeasurable (S.M t) P := by
    refine hJ.aemeasurable (fun n => ?_)
    unfold EthierKurtz.itoStepSum
    refine Finset.aemeasurable_fun_sum _ (fun k hk => ?_)
    have hk' : k < 2 ^ n := Finset.mem_range.1 hk
    exact ((ha n k hk').mono (S.ℱ.le _) le_rfl).aemeasurable.mul
      ((hB.toIsPreBrownianReal.aemeasurable _).sub (hB.toIsPreBrownianReal.aemeasurable _))
  exact aemeasurable_iff_measurable.1 this


section Part2
variable (m : Params) (P : Measure Ω) (S : Setting Ω)

/-- bundled regularity facts extracted from `IsSetting` -/
structure Reg : Prop where
  adapt : ∀ t, Measurable[S.ℱ t] (S.ε t)
  rc : ∀ (ω : Ω) (t : ℝ≥0), ∃ h : ℝ≥0, 0 < h ∧ ∀ s, t ≤ s → s < t + h → S.ε s ω = S.ε t ω
  Mmeas : ∀ t, Measurable (S.M t)
  Mcont : ∀ ω, Continuous fun t => S.M t ω

lemma reg_of (hS : IsSetting m P S) : Reg S :=
  ⟨hS.2.2.2.1.1, hS.2.2.2.1.2.1, M_meas m P S hS, hS.2.2.2.2.2.2.2.2.1⟩

variable {S}

lemma epsG_path (hR : Reg S) (g : Fin 2 → ℝ) (ω : Ω) :
    Measurable (fun t : ℝ => g (S.ε t.toNNReal ω)) :=
  (epsG_meas S hR.adapt hR.rc g).comp (measurable_id.prodMk measurable_const)

lemma epsG_bdd (g : Fin 2 → ℝ) (j : Fin 2) : |g j| ≤ |g 0| + |g 1| := by
  fin_cases j <;> simp [abs_nonneg]

lemma sigSq_ii (hR : Reg S) (ω : Ω) (a b : ℝ) :
    IntervalIntegrable (fun s : ℝ => m.σ (S.ε s.toNNReal ω) ^ 2) volume a b :=
  intervalIntegrable_of_bdd (epsG_path hR (fun j => m.σ j ^ 2) ω) _
    (fun x => epsG_bdd (fun j => m.σ j ^ 2) _) a b

lemma sigSqInt_cont (hR : Reg S) (ω : Ω) : Continuous fun t : ℝ≥0 => sigSqInt m S t ω := by
  unfold sigSqInt
  exact (intervalIntegral.continuous_primitive (sigSq_ii m hR ω) 0).comp NNReal.continuous_coe

lemma sigSqInt_meas (hR : Reg S) (t : ℝ≥0) : Measurable fun ω => sigSqInt m S t ω := by
  unfold sigSqInt
  simp_rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg t)]
  have hsm : StronglyMeasurable (Function.uncurry fun (ω : Ω) (s : ℝ) => m.σ (S.ε s.toNNReal ω) ^ 2) :=
    ((epsG_meas S hR.adapt hR.rc (fun j => m.σ j ^ 2)).comp measurable_swap).stronglyMeasurable
  exact (hsm.integral_prod_right (ν := volume.restrict (Ioc (0 : ℝ) t))).measurable


end Part2

lemma kk_tendsto (t : ℝ) :
    Tendsto (fun n => kk n (fl n t)) atTop (𝓝[≥] t.toNNReal) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, Eventually.of_forall fun n => le_of_lt (by exact_mod_cast (kk_fl_bounds n t).1)⟩
  rw [← NNReal.tendsto_coe]
  have h0 : Tendsto (fun n : ℕ => (t.toNNReal : ℝ) + 1 / ((n : ℝ) + 1)) atTop
      (𝓝 ((t.toNNReal : ℝ) + 0)) :=
    tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
  rw [add_zero] at h0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
    (fun n => le_of_lt (kk_fl_bounds n t).1) (fun n => (kk_fl_bounds n t).2)

/-- A right-continuous process with measurable sections is jointly measurable. -/
lemma ctrl_meas (K : ℝ≥0 → Ω → ℝ) (hK : ∀ t, Measurable (K t))
    (hrc : ∀ ω t, ContinuousWithinAt (fun s => K s ω) (Ici t) t) :
    Measurable (fun p : ℝ × Ω => K p.1.toNNReal p.2) := by
  have hmeas : ∀ n : ℕ, Measurable (fun p : ℝ × Ω => K (kk n (fl n p.1)) p.2) := by
    intro n
    have h1 : Measurable (fun q : ℕ × Ω => K (kk n q.1) q.2) :=
      measurable_from_prod_countable_right (f := fun q : ℕ × Ω => K (kk n q.1) q.2)
        (fun k => hK (kk n k))
    have h2 : Measurable (fun p : ℝ × Ω => (fl n p.1, p.2)) := by
      refine Measurable.prodMk ?_ measurable_snd
      unfold fl
      exact Nat.measurable_floor.comp ((measurable_const.mul measurable_id).comp measurable_fst)
    exact Measurable.comp (g := fun q : ℕ × Ω => K (kk n q.1) q.2)
      (f := fun p : ℝ × Ω => (fl n p.1, p.2)) h1 h2
  refine measurable_of_tendsto_metrizable hmeas ?_
  rw [tendsto_pi_nhds]
  intro p
  exact (hrc p.2 p.1.toNNReal).tendsto.comp (kk_tendsto p.1)

section Main
variable (m : Params) {S : Setting Ω}

lemma Y_cont (hR : Reg S) (x : ℝ) (ω : Ω) : Continuous fun t : ℝ≥0 => Y m S x t ω := by
  unfold Y
  have := sigSqInt_cont m hR ω
  have := hR.Mcont ω
  fun_prop

lemma Y_meas (hR : Reg S) (x : ℝ) : Measurable fun p : ℝ≥0 × Ω => Y m S x p.1 p.2 :=
  measurable_uncurry_of_continuous_of_measurable (u := fun t ω => Y m S x t ω)
    (Y_cont m hR x) (fun t => by
      unfold Y
      have := sigSqInt_meas m hR t
      have := hR.Mmeas t
      fun_prop)

lemma Y_pos (x : ℝ) (hx : 0 < x) (t : ℝ≥0) (ω : Ω) : 0 < Y m S x t ω := by
  unfold Y; positivity

lemma X_eq (x : ℝ) (I : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    X m S x I t ω = Y m S x t ω * Real.exp (I t ω) := by
  unfold X Y; rw [mul_assoc, ← Real.exp_add]

end Main

section Growth
variable (m : Params) {P : Measure Ω} {S : Setting Ω}

lemma pcond_prob (hS : IsSetting m P S) (i : Fin 2) : IsProbabilityMeasure (Pcond P S i) := by
  haveI := hS.1
  exact cond_isProbabilityMeasure (hS.2.2.2.2.1 i).ne'

lemma Xbar_cont (hR : Reg S) (x : ℝ) (ω : Ω) : Continuous fun t : ℝ≥0 => Xbar m S x t ω := by
  unfold Xbar
  have := sigSqInt_cont m hR ω
  have := hR.Mcont ω
  fun_prop

lemma Xbar_meas (hR : Reg S) (x : ℝ) : Measurable fun p : ℝ≥0 × Ω => Xbar m S x p.1 p.2 :=
  measurable_uncurry_of_continuous_of_measurable (u := fun t ω => Xbar m S x t ω)
    (Xbar_cont m hR x) (fun t => by
      unfold Xbar
      have := sigSqInt_meas m hR t
      have := hR.Mmeas t
      fun_prop)

noncomputable def smax : ℝ := max (m.σ 0 ^ 2) (m.σ 1 ^ 2)

lemma sig_le (j : Fin 2) : m.σ j ^ 2 ≤ smax m := by
  fin_cases j
  · exact le_max_left _ _
  · exact le_max_right _ _

lemma sigSqInt_le (hR : Reg S) (t : ℝ≥0) (ω : Ω) : sigSqInt m S t ω ≤ smax m * t := by
  unfold sigSqInt
  have h := intervalIntegral.integral_mono_on (NNReal.coe_nonneg t) (sigSq_ii m hR ω 0 t)
    (intervalIntegrable_const (c := smax m)) (fun s _ => sig_le m _)
  simpa [mul_comm] using h

lemma Xbar_split (x : ℝ) (t : ℝ≥0) (ω : Ω) :
    Xbar m S x t ω = x * Real.exp (S.M t ω - sigSqInt m S t ω / 2)
      * Real.exp (-(m.δ * t) + sigSqInt m S t ω) := by
  unfold Xbar
  rw [mul_assoc, ← Real.exp_add]
  congr 2; ring

lemma Xbar_mean (hS : IsSetting m P S) (x : ℝ) (hx : 0 ≤ x) (i : Fin 2) (t : ℝ≥0) :
    ∫⁻ ω, ENNReal.ofReal (Xbar m S x t ω) ∂(Pcond P S i)
      ≤ ENNReal.ofReal (x * Real.exp ((smax m - m.δ) * t)) := by
  have hR := reg_of m P S hS
  have hpt : ∀ ω, ENNReal.ofReal (Xbar m S x t ω)
      ≤ ENNReal.ofReal (x * Real.exp ((smax m - m.δ) * t))
        * ENNReal.ofReal (Real.exp (S.M t ω - sigSqInt m S t ω / 2)) := by
    intro ω
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [Xbar_split]
    have h1 : Real.exp (-(m.δ * t) + sigSqInt m S t ω) ≤ Real.exp ((smax m - m.δ) * t) := by
      apply Real.exp_le_exp.2
      have := sigSqInt_le m hR t ω
      nlinarith
    have h2 := Real.exp_pos (S.M t ω - sigSqInt m S t ω / 2)
    calc x * Real.exp (S.M t ω - sigSqInt m S t ω / 2) * Real.exp (-(m.δ * t) + sigSqInt m S t ω)
        ≤ x * Real.exp (S.M t ω - sigSqInt m S t ω / 2) * Real.exp ((smax m - m.δ) * t) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  calc ∫⁻ ω, ENNReal.ofReal (Xbar m S x t ω) ∂(Pcond P S i)
      ≤ ∫⁻ ω, ENNReal.ofReal (x * Real.exp ((smax m - m.δ) * t))
        * ENNReal.ofReal (Real.exp (S.M t ω - sigSqInt m S t ω / 2)) ∂(Pcond P S i) :=
        lintegral_mono hpt
    _ = ENNReal.ofReal (x * Real.exp ((smax m - m.δ) * t))
        * ∫⁻ ω, ENNReal.ofReal (Real.exp (S.M t ω - sigSqInt m S t ω / 2)) ∂(Pcond P S i) := by
        rw [lintegral_const_mul]
        have := sigSqInt_meas m hR t
        have := hR.Mmeas t
        fun_prop
    _ ≤ ENNReal.ofReal (x * Real.exp ((smax m - m.δ) * t)) * 1 := by
        gcongr
        exact ito_exponential_le_one m P S hS i t
    _ = _ := mul_one _


/-- discounted capacity `e^{-(ρ+δ)t} X̄_t` -/
noncomputable def gD (x : ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  Real.exp (-(m.ρ + m.δ) * t) * Xbar m S x t.toNNReal ω

lemma gD_meas (hR : Reg S) (x : ℝ) : Measurable fun p : Ω × ℝ => gD m (S := S) x p.2 p.1 := by
  unfold gD
  have h := (Xbar_meas m hR x).comp
    ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst)
  exact (Real.measurable_exp.comp (measurable_const.mul measurable_snd)).mul h

lemma gD_nonneg (x : ℝ) (hx : 0 ≤ x) (t : ℝ) (ω : Ω) : 0 ≤ gD m (S := S) x t ω := by
  unfold gD Xbar; positivity

noncomputable def Zl (x : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (gD m (S := S) x t ω)

lemma Zl_meas (hR : Reg S) (x : ℝ) : Measurable (Zl m (S := S) x) := by
  unfold Zl
  exact ((gD_meas m hR x).ennreal_ofReal).lintegral_prod_right'

lemma Zl_mean (hS : IsSetting m P S) (hρ : 0 < m.ρ) (hδ : 0 < m.δ)
    (hA21 : 2 * max (m.σ 0 ^ 2) (m.σ 1 ^ 2) < m.ρ)
    (x : ℝ) (hx : 0 ≤ x) (i : Fin 2) :
    ∫⁻ ω, Zl m (S := S) x ω ∂(Pcond P S i)
      ≤ ENNReal.ofReal (x / (m.ρ + 2 * m.δ - smax m)) := by
  have hR := reg_of m P S hS
  haveI := pcond_prob m hS i
  have hr : 0 < m.ρ + 2 * m.δ - smax m := by
    have : 0 ≤ smax m := le_max_of_le_left (sq_nonneg _)
    unfold smax at *; linarith
  unfold Zl
  rw [lintegral_lintegral_swap ((gD_meas m hR x).ennreal_ofReal.aemeasurable)]
  calc ∫⁻ t in Ioi (0 : ℝ), ∫⁻ ω, ENNReal.ofReal (gD m (S := S) x t ω) ∂(Pcond P S i)
      ≤ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (x * Real.exp (-(m.ρ + 2 * m.δ - smax m) * t)) := by
        apply setLIntegral_mono' measurableSet_Ioi
        intro t ht
        have ht0 : (0 : ℝ) ≤ t := le_of_lt ht
        unfold gD
        simp_rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
        have hXm : Measurable fun ω => ENNReal.ofReal (Xbar m S x t.toNNReal ω) :=
          ((Xbar_meas m hR x).comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
        rw [lintegral_const_mul _ hXm]
        have hm := Xbar_mean m hS x hx i t.toNNReal
        calc ENNReal.ofReal (Real.exp (-(m.ρ + m.δ) * t))
              * ∫⁻ ω, ENNReal.ofReal (Xbar m S x t.toNNReal ω) ∂(Pcond P S i)
            ≤ ENNReal.ofReal (Real.exp (-(m.ρ + m.δ) * t))
              * ENNReal.ofReal (x * Real.exp ((smax m - m.δ) * t.toNNReal)) := by gcongr
          _ = _ := by
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, Real.coe_toNNReal _ ht0]
            congr 1
            rw [mul_left_comm, ← Real.exp_add]
            congr 2; ring
    _ = ENNReal.ofReal (x / (m.ρ + 2 * m.δ - smax m)) := by
        have hint : IntegrableOn (fun t : ℝ => x * Real.exp (-(m.ρ + 2 * m.δ - smax m) * t))
            (Ioi 0) := (exp_neg_integrableOn_Ioi 0 hr).const_mul x
        rw [← ofReal_integral_eq_lintegral_ofReal hint
          (Eventually.of_forall fun t => by positivity)]
        congr 1
        rw [integral_const_mul, integral_exp_mul_Ioi (by linarith) 0]
        simp only [mul_zero, Real.exp_zero]
        field_simp


lemma eta_pos (hφ : ∀ j, 0 < m.φ j) (hζ : ∀ j, 0 < m.ζ j) (Q : Fin 2 → ℝ) (hQ : ∀ j, 0 < Q j)
    (j : Fin 2) : 0 < eta m Q j := by
  unfold eta
  have := Real.rpow_pos_of_pos (hQ j) (-m.α)
  have := hφ j; have := hζ j
  positivity

lemma payoff_ge (hR : Reg S) (hρδ : 0 < m.ρ + m.δ) (hc : 0 < m.c) (hκ : 0 < m.κ)
    (hφ : ∀ j, 0 < m.φ j) (hζ : ∀ j, 0 < m.ζ j) (Q : Fin 2 → ℝ) (hQ : ∀ j, 0 < Q j)
    (x : ℝ) (hx : 0 ≤ x) (τ : Ω → WithTop ℝ≥0) (ω : Ω) (hZ : Zl m (S := S) x ω < ⊤) :
    -(2 * m.c) * (Zl m (S := S) x ω).toReal ≤ stopPayoff m S Q x τ ω := by
  set hE : ℝ → ℝ := fun t => Real.exp (-(m.ρ + m.δ) * t) * eta m Q (S.ε t.toNNReal ω) with hhE
  have hgc : Continuous fun t => gD m (S := S) x t ω := by
    unfold gD
    have := (Xbar_cont m hR x ω).comp continuous_real_toNNReal
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul this
  have hg0 : ∀ t, 0 ≤ gD m (S := S) x t ω := fun t => gD_nonneg m x hx t ω
  have hgi : IntegrableOn (fun t => gD m (S := S) x t ω) (Ioi 0) := by
    refine ⟨hgc.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hg0)]
    exact hZ
  have hZr : (Zl m (S := S) x ω).toReal = ∫ t in Ioi (0 : ℝ), gD m (S := S) x t ω := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hg0) hgc.aestronglyMeasurable]
    rfl
  have hE0 : ∀ t, 0 ≤ hE t := fun t => by
    have := eta_pos m hφ hζ Q hQ (S.ε t.toNNReal ω)
    simp only [hhE]; positivity
  have hEi : IntegrableOn hE (Ioi 0) := by
    have hmeas : Measurable hE :=
      (Real.measurable_exp.comp (measurable_const.mul measurable_id)).mul
        (epsG_path hR (eta m Q) ω)
    refine Integrable.mono' ((exp_neg_integrableOn_Ioi 0 hρδ).const_mul
      (|eta m Q 0| + |eta m Q 1|)) hmeas.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
    exact mul_le_mul_of_nonneg_right (epsG_bdd (eta m Q) _) (Real.exp_pos _).le
  have hrc : (fun t => runCost m S Q x t ω) = fun t => hE t - 2 * m.c * gD m (S := S) x t ω := by
    funext t; simp only [hhE, runCost, gD]; ring
  unfold stopPayoff
  cases hτ : τ ω using WithTop.recTopCoe with
  | top =>
    simp only
    rw [hrc, integral_sub hEi (hgi.const_mul _), integral_const_mul, hZr]
    have : 0 ≤ ∫ t in Ioi (0 : ℝ), hE t :=
      setIntegral_nonneg (μ := volume) measurableSet_Ioi fun t _ => hE0 t
    linarith
  | coe s =>
    simp only
    have hs : (0 : ℝ) ≤ s := s.2
    have hsub : Ioc (0 : ℝ) s ⊆ Ioi 0 := Ioc_subset_Ioi_self
    have hEs : IntervalIntegrable hE volume 0 s :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hs).2 (hEi.mono_set hsub)
    have hgs : IntervalIntegrable (fun t => gD m (S := S) x t ω) volume 0 s :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hs).2 (hgi.mono_set hsub)
    rw [hrc, intervalIntegral.integral_sub hEs (hgs.const_mul _),
      intervalIntegral.integral_const_mul, hZr]
    have h1 : 0 ≤ ∫ t in (0 : ℝ)..s, hE t := intervalIntegral.integral_nonneg hs fun t _ => hE0 t
    have h2 : ∫ t in (0 : ℝ)..s, gD m (S := S) x t ω ≤ ∫ t in Ioi (0 : ℝ), gD m (S := S) x t ω := by
      rw [intervalIntegral.integral_of_le hs]
      exact setIntegral_mono_set hgi (Eventually.of_forall hg0) hsub.eventuallyLE
    have h3 : 0 ≤ m.κ * Real.exp (-(m.ρ + m.δ) * (s : ℝ)) := by positivity
    nlinarith


lemma payoff_int_ge (hS : IsSetting m P S) (hρ : 0 < m.ρ) (hδ : 0 < m.δ) (hc : 0 < m.c)
    (hκ : 0 < m.κ) (hφ : ∀ j, 0 < m.φ j) (hζ : ∀ j, 0 < m.ζ j)
    (hA21 : 2 * max (m.σ 0 ^ 2) (m.σ 1 ^ 2) < m.ρ)
    (Q : Fin 2 → ℝ) (hQ : ∀ j, 0 < Q j) (x : ℝ) (hx : 0 ≤ x) (i : Fin 2)
    (τ : Ω → WithTop ℝ≥0) :
    -(2 * m.c * (x / (m.ρ + 2 * m.δ - smax m))) ≤ ∫ ω, stopPayoff m S Q x τ ω ∂(Pcond P S i) := by
  have hR := reg_of m P S hS
  have hr : 0 < m.ρ + 2 * m.δ - smax m := by
    have : 0 ≤ smax m := le_max_of_le_left (sq_nonneg _)
    unfold smax at *; linarith
  have hB : 0 ≤ x / (m.ρ + 2 * m.δ - smax m) := div_nonneg hx hr.le
  by_cases hint : Integrable (fun ω => stopPayoff m S Q x τ ω) (Pcond P S i)
  · have hZm := Zl_meas m hR x
    have hZ := Zl_mean m hS hρ hδ hA21 x hx i
    have hZne : ∫⁻ ω, Zl m (S := S) x ω ∂(Pcond P S i) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hZ
    have hlt := ae_lt_top hZm hZne
    have hZi := integrable_toReal_of_lintegral_ne_top hZm.aemeasurable hZne
    have h1 : ∫ ω, -(2 * m.c) * (Zl m (S := S) x ω).toReal ∂(Pcond P S i)
        ≤ ∫ ω, stopPayoff m S Q x τ ω ∂(Pcond P S i) := by
      apply integral_mono_ae (hZi.const_mul _) hint
      filter_upwards [hlt] with ω hω
      exact payoff_ge m hR (by linarith) hc hκ hφ hζ Q hQ x hx τ ω hω
    rw [integral_const_mul, integral_toReal hZm.aemeasurable hlt] at h1
    have h2 : (∫⁻ ω, Zl m (S := S) x ω ∂(Pcond P S i)).toReal
        ≤ x / (m.ρ + 2 * m.δ - smax m) := ENNReal.toReal_le_of_le_ofReal hB hZ
    nlinarith
  · rw [integral_undef hint]
    have : 0 ≤ 2 * m.c * (x / (m.ρ + 2 * m.δ - smax m)) := by positivity
    linarith

end Growth

section Anti
variable (m : Params) {P : Measure Ω} {S : Setting Ω}

/-- discounted revenue part of the running cost -/
noncomputable def hEf (Q : Fin 2 → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  Real.exp (-(m.ρ + m.δ) * t) * eta m Q (S.ε t.toNNReal ω)

/-- the constant `∫_0^∞ (|η_1|+|η_2|) e^{-(ρ+δ)t} dt` -/
noncomputable def C0 (Q : Fin 2 → ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), (|eta m Q 0| + |eta m Q 1|) * Real.exp (-(m.ρ + m.δ) * t)

lemma C0_nonneg (Q : Fin 2 → ℝ) : 0 ≤ C0 m Q :=
  setIntegral_nonneg measurableSet_Ioi fun t _ => by positivity

lemma runCost_eq (Q : Fin 2 → ℝ) (x : ℝ) (ω : Ω) :
    (fun t => runCost m S Q x t ω) =
      fun t => hEf m (S := S) Q t ω - 2 * m.c * gD m (S := S) x t ω := by
  funext t; simp only [hEf, runCost, gD]; ring

lemma runCost_meas (hR : Reg S) (Q : Fin 2 → ℝ) (x : ℝ) :
    Measurable fun p : ℝ × Ω => runCost m S Q x p.1 p.2 := by
  unfold runCost
  have h1 := epsG_meas S hR.adapt hR.rc (eta m Q)
  have h2 := (Xbar_meas m hR x).comp
    ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)
  have h3 : Measurable fun p : ℝ × Ω => Real.exp (-(m.ρ + m.δ) * p.1) :=
    Real.measurable_exp.comp (measurable_const.mul measurable_fst)
  exact h3.mul (h1.sub (measurable_const.mul h2))

lemma runCost_ii (hR : Reg S) (Q : Fin 2 → ℝ) (x : ℝ) (ω : Ω) (a b : ℝ) :
    IntervalIntegrable (fun t => runCost m S Q x t ω) volume a b := by
  have he : Continuous fun t : ℝ => Real.exp (-(m.ρ + m.δ) * t) := by fun_prop
  have hX : Continuous fun t : ℝ => Xbar m S x t.toNNReal ω :=
    (Xbar_cont m hR x ω).comp continuous_real_toNNReal
  have hη : IntervalIntegrable (fun t : ℝ => eta m Q (S.ε t.toNNReal ω)) volume a b :=
    intervalIntegrable_of_bdd (epsG_path hR (eta m Q) ω) _ (fun t => epsG_bdd (eta m Q) _) a b
  have : (fun t => runCost m S Q x t ω) = fun t => Real.exp (-(m.ρ + m.δ) * t) *
      eta m Q (S.ε t.toNNReal ω) - Real.exp (-(m.ρ + m.δ) * t) *
      (2 * m.c * Xbar m S x t.toNNReal ω) := by
    funext t; unfold runCost; ring
  rw [this]
  exact (hη.continuousOn_mul he.continuousOn).sub
    ((he.mul (continuous_const.mul hX)).intervalIntegrable a b)

/-- payoff of stopping at the deterministic time `s` -/
noncomputable def Gs (Q : Fin 2 → ℝ) (x : ℝ) (s : ℝ≥0) (ω : Ω) : ℝ :=
  (∫ t in (0 : ℝ)..(s : ℝ), runCost m S Q x t ω) + m.κ * Real.exp (-(m.ρ + m.δ) * (s : ℝ))

lemma payoff_meas (hR : Reg S) (Q : Fin 2 → ℝ) (x : ℝ) (τ : Ω → WithTop ℝ≥0)
    (hτ : IsStoppingTime S.ℱ τ) : Measurable (stopPayoff m S Q x τ) := by
  have hsm : StronglyMeasurable (Function.uncurry fun (ω : Ω) (t : ℝ) => runCost m S Q x t ω) :=
    ((runCost_meas m hR Q x).comp measurable_swap).stronglyMeasurable
  have hGm : ∀ s, Measurable (Gs m (S := S) Q x s) := by
    intro s
    have : Gs m (S := S) Q x s = fun ω => (∫ t in Ioc (0 : ℝ) s, runCost m S Q x t ω) +
        m.κ * Real.exp (-(m.ρ + m.δ) * (s : ℝ)) := by
      funext ω; unfold Gs; rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg s)]
    rw [this]
    exact (hsm.integral_prod_right (ν := volume.restrict (Ioc (0 : ℝ) s))).measurable.add
      measurable_const
  have hGc : ∀ ω, Continuous fun s => Gs m (S := S) Q x s ω := by
    intro ω
    have := intervalIntegral.continuous_primitive (fun a b => runCost_ii m hR Q x ω a b) 0
    unfold Gs
    exact (this.comp NNReal.continuous_coe).add (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)))
  have hGj : Measurable (Function.uncurry (Gs m (S := S) Q x)) :=
    measurable_uncurry_of_continuous_of_measurable hGc hGm
  have hI : Measurable fun ω => ∫ t in Ioi (0 : ℝ), runCost m S Q x t ω :=
    (hsm.integral_prod_right (ν := volume.restrict (Ioi (0 : ℝ)))).measurable
  have he : stopPayoff m S Q x τ = fun ω => if τ ω = ⊤ then ∫ t in Ioi (0 : ℝ), runCost m S Q x t ω
      else Gs m (S := S) Q x ((τ ω).untopD 0) ω := by
    funext ω; unfold stopPayoff
    cases h : τ ω using WithTop.recTopCoe with
    | top => simp
    | coe a => simp only [WithTop.coe_ne_top, if_false, WithTop.untopD_coe]; rfl
  rw [he]
  exact Measurable.ite hτ.measurableSet_eq_top hI
    (hGj.comp ((hτ.measurable'.untopD 0).prodMk measurable_id))

lemma gD_cont (hR : Reg S) (x : ℝ) (ω : Ω) : Continuous fun t => gD m (S := S) x t ω := by
  unfold gD
  have := (Xbar_cont m hR x ω).comp continuous_real_toNNReal
  exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul this

lemma gD_int (hR : Reg S) (x : ℝ) (hx : 0 ≤ x) (ω : Ω) (hZ : Zl m (S := S) x ω < ⊤) :
    IntegrableOn (fun t => gD m (S := S) x t ω) (Ioi 0) := by
  refine ⟨(gD_cont m hR x ω).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun t => gD_nonneg m x hx t ω)]
  exact hZ

lemma hEf_int (hR : Reg S) (hρδ : 0 < m.ρ + m.δ) (Q : Fin 2 → ℝ) (ω : Ω) :
    IntegrableOn (fun t => hEf m (S := S) Q t ω) (Ioi 0) := by
  have hmeas : Measurable fun t => hEf m (S := S) Q t ω :=
    (Real.measurable_exp.comp (measurable_const.mul measurable_id)).mul
      (epsG_path hR (eta m Q) ω)
  refine Integrable.mono' ((exp_neg_integrableOn_Ioi 0 hρδ).const_mul
    (|eta m Q 0| + |eta m Q 1|)) hmeas.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  unfold hEf
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
  exact mul_le_mul_of_nonneg_right (epsG_bdd (eta m Q) _) (Real.exp_pos _).le

lemma hEf_le_C0 (hR : Reg S) (hρδ : 0 < m.ρ + m.δ) (Q : Fin 2 → ℝ) (ω : Ω) :
    ∫ t in Ioi (0 : ℝ), hEf m (S := S) Q t ω ≤ C0 m Q := by
  unfold C0
  refine integral_mono (hEf_int m hR hρδ Q ω)
    ((exp_neg_integrableOn_Ioi 0 hρδ).const_mul (|eta m Q 0| + |eta m Q 1|)) fun t => ?_
  unfold hEf
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (epsG_bdd (eta m Q) _))
    (Real.exp_pos _).le

lemma payoff_le (hR : Reg S) (hρδ : 0 < m.ρ + m.δ) (hc : 0 < m.c) (hκ : 0 < m.κ)
    (hφ : ∀ j, 0 < m.φ j) (hζ : ∀ j, 0 < m.ζ j) (Q : Fin 2 → ℝ) (hQ : ∀ j, 0 < Q j)
    (x : ℝ) (hx : 0 ≤ x) (τ : Ω → WithTop ℝ≥0) (ω : Ω) (hZ : Zl m (S := S) x ω < ⊤) :
    stopPayoff m S Q x τ ω ≤ C0 m Q + m.κ := by
  have hEi := hEf_int m hR hρδ Q ω
  have hgi := gD_int m hR x hx ω hZ
  have hE0 : ∀ t, 0 ≤ hEf m (S := S) Q t ω := fun t => by
    have := eta_pos m hφ hζ Q hQ (S.ε t.toNNReal ω)
    unfold hEf; positivity
  have hg0 : ∀ t, 0 ≤ gD m (S := S) x t ω := fun t => gD_nonneg m x hx t ω
  have hC := hEf_le_C0 m hR hρδ Q ω
  unfold stopPayoff
  cases hτ : τ ω using WithTop.recTopCoe with
  | top =>
    simp only
    rw [runCost_eq, integral_sub hEi (hgi.const_mul _), integral_const_mul]
    have : 0 ≤ ∫ t in Ioi (0 : ℝ), gD m (S := S) x t ω :=
      setIntegral_nonneg measurableSet_Ioi fun t _ => hg0 t
    nlinarith
  | coe s =>
    simp only
    have hs : (0 : ℝ) ≤ s := s.2
    have hsub : Ioc (0 : ℝ) s ⊆ Ioi 0 := Ioc_subset_Ioi_self
    have hEs : IntervalIntegrable (fun t => hEf m (S := S) Q t ω) volume 0 s :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hs).2 (hEi.mono_set hsub)
    have hgs : IntervalIntegrable (fun t => gD m (S := S) x t ω) volume 0 s :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hs).2 (hgi.mono_set hsub)
    rw [runCost_eq, intervalIntegral.integral_sub hEs (hgs.const_mul _),
      intervalIntegral.integral_const_mul]
    have h1 : ∫ t in (0 : ℝ)..s, hEf m (S := S) Q t ω ≤ ∫ t in Ioi (0 : ℝ), hEf m (S := S) Q t ω := by
      rw [intervalIntegral.integral_of_le hs]
      exact setIntegral_mono_set hEi (Eventually.of_forall hE0) hsub.eventuallyLE
    have h2 : 0 ≤ ∫ t in (0 : ℝ)..s, gD m (S := S) x t ω :=
      intervalIntegral.integral_nonneg hs fun t _ => hg0 t
    have h3 : Real.exp (-(m.ρ + m.δ) * (s : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith)
    nlinarith

lemma payoff_mono (hR : Reg S) (hρδ : 0 < m.ρ + m.δ) (hc : 0 < m.c)
    (Q : Fin 2 → ℝ) (x x' : ℝ) (hx : 0 ≤ x) (hxx : x ≤ x') (τ : Ω → WithTop ℝ≥0) (ω : Ω)
    (hZ : Zl m (S := S) x ω < ⊤) (hZ' : Zl m (S := S) x' ω < ⊤) :
    stopPayoff m S Q x' τ ω ≤ stopPayoff m S Q x τ ω := by
  have hEi := hEf_int m hR hρδ Q ω
  have hgi := gD_int m hR x hx ω hZ
  have hgi' := gD_int m hR x' (hx.trans hxx) ω hZ'
  have hle : ∀ t, gD m (S := S) x t ω ≤ gD m (S := S) x' t ω := fun t => by
    unfold gD Xbar
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hxx (Real.exp_pos _).le)
      (Real.exp_pos _).le
  unfold stopPayoff
  cases hτ : τ ω using WithTop.recTopCoe with
  | top =>
    simp only
    rw [runCost_eq m Q x', runCost_eq m Q x, integral_sub hEi (hgi'.const_mul _),
      integral_sub hEi (hgi.const_mul _), integral_const_mul, integral_const_mul]
    have := integral_mono hgi hgi' hle
    nlinarith
  | coe s =>
    simp only
    have hs : (0 : ℝ) ≤ s := s.2
    have hsub : Ioc (0 : ℝ) s ⊆ Ioi 0 := Ioc_subset_Ioi_self
    have hEs : IntervalIntegrable (fun t => hEf m (S := S) Q t ω) volume 0 s :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hs).2 (hEi.mono_set hsub)
    have hgs : IntervalIntegrable (fun t => gD m (S := S) x t ω) volume 0 s :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hs).2 (hgi.mono_set hsub)
    have hgs' : IntervalIntegrable (fun t => gD m (S := S) x' t ω) volume 0 s :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hs).2 (hgi'.mono_set hsub)
    rw [runCost_eq m Q x', runCost_eq m Q x, intervalIntegral.integral_sub hEs (hgs'.const_mul _),
      intervalIntegral.integral_sub hEs (hgs.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    have := intervalIntegral.integral_mono_on hs hgs hgs' fun t _ => hle t
    nlinarith

lemma Zl_ae (hS : IsSetting m P S) (hρ : 0 < m.ρ) (hδ : 0 < m.δ)
    (hA21 : 2 * max (m.σ 0 ^ 2) (m.σ 1 ^ 2) < m.ρ) (x : ℝ) (hx : 0 ≤ x) (j : Fin 2) :
    (∀ᵐ ω ∂(Pcond P S j), Zl m (S := S) x ω < ⊤) ∧
      Integrable (fun ω => (Zl m (S := S) x ω).toReal) (Pcond P S j) := by
  have hR := reg_of m P S hS
  have hZm := Zl_meas m hR x
  have hZ := Zl_mean m hS hρ hδ hA21 x hx j
  have hZne : ∫⁻ ω, Zl m (S := S) x ω ∂(Pcond P S j) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hZ
  exact ⟨ae_lt_top hZm hZne, integrable_toReal_of_lintegral_ne_top hZm.aemeasurable hZne⟩

lemma payoff_int (hS : IsSetting m P S) (hρ : 0 < m.ρ) (hδ : 0 < m.δ) (hc : 0 < m.c)
    (hκ : 0 < m.κ) (hφ : ∀ j, 0 < m.φ j) (hζ : ∀ j, 0 < m.ζ j)
    (hA21 : 2 * max (m.σ 0 ^ 2) (m.σ 1 ^ 2) < m.ρ)
    (Q : Fin 2 → ℝ) (hQ : ∀ j, 0 < Q j) (x : ℝ) (hx : 0 ≤ x) (j : Fin 2)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime S.ℱ τ) :
    Integrable (stopPayoff m S Q x τ) (Pcond P S j) := by
  have hR := reg_of m P S hS
  haveI := pcond_prob m hS j
  have hρδ : 0 < m.ρ + m.δ := by linarith
  obtain ⟨hlt, hZi⟩ := Zl_ae m hS hρ hδ hA21 x hx j
  refine Integrable.mono' ((integrable_const (C0 m Q + m.κ)).add (hZi.const_mul (2 * m.c)))
    (payoff_meas m hR Q x τ hτ).aestronglyMeasurable ?_
  filter_upwards [hlt] with ω hω
  rw [Real.norm_eq_abs, abs_le, Pi.add_apply]
  have h1 := payoff_ge m hR hρδ hc hκ hφ hζ Q hQ x hx τ ω hω
  have h2 := payoff_le m hR hρδ hc hκ hφ hζ Q hQ x hx τ ω hω
  have h3 : 0 ≤ (Zl m (S := S) x ω).toReal := ENNReal.toReal_nonneg
  have h4 := C0_nonneg m Q
  constructor <;> nlinarith

end Anti

section OneStep
variable (m : Params) {P : Measure Ω} {S : Setting Ω}

lemma Xbar_nonneg' (x : ℝ) (hx : 0 ≤ x) (t : ℝ≥0) (ω : Ω) : 0 ≤ Xbar m S x t ω := by
  unfold Xbar; positivity

lemma Xbar_scale2 (y : ℝ) (t : ℝ≥0) (ω : Ω) : Xbar m S y t ω = y * Xbar m S 1 t ω := by
  simp [Xbar]

lemma Xbar_meas_y (hR : Reg S) : Measurable fun q : ℝ × ℝ≥0 × Ω => Xbar m S q.1 q.2.1 q.2.2 := by
  have : (fun q : ℝ × ℝ≥0 × Ω => Xbar m S q.1 q.2.1 q.2.2) =
      fun q => q.1 * Xbar m S 1 q.2.1 q.2.2 := by
    funext q; exact Xbar_scale2 m q.1 q.2.1 q.2.2
  rw [this]
  exact measurable_fst.mul ((Xbar_meas m hR 1).comp measurable_snd)

/-- a nonnegative function's `P`-integral is bounded by any common bound of its `P_i`-integrals -/
lemma lint_P_le (hS : IsSetting m P S) (f : Ω → ℝ≥0∞) (B : ℝ≥0∞)
    (hB : ∀ i, ∫⁻ ω, f ω ∂(Pcond P S i) ≤ B) : ∫⁻ ω, f ω ∂P ≤ B := by
  haveI := hS.1
  have hR := reg_of m P S hS
  have hE : ∀ i : Fin 2, MeasurableSet (S.ε 0 ⁻¹' {i}) := fun i =>
    S.ℱ.le 0 _ (hR.adapt 0 (measurableSet_singleton i))
  have hpos : ∀ i : Fin 2, P (S.ε 0 ⁻¹' {i}) ≠ 0 := fun i => (hS.2.2.2.2.1 i).ne'
  have hun : (⋃ i : Fin 2, S.ε 0 ⁻¹' {i}) = univ := by
    ext ω; simp
  have hdisj : Pairwise (Function.onFun Disjoint fun i : Fin 2 => S.ε 0 ⁻¹' {i}) := by
    intro i j hij
    refine Set.disjoint_left.2 fun ω h1 h2 => hij ?_
    simp only [mem_preimage, mem_singleton_iff] at h1 h2
    rw [← h1, ← h2]
  have hsplit : ∫⁻ ω, f ω ∂P = ∑ i : Fin 2, ∫⁻ ω in S.ε 0 ⁻¹' {i}, f ω ∂P := by
    rw [← setLIntegral_univ, ← hun, lintegral_iUnion hE hdisj, tsum_fintype]
  have hcond : ∀ i : Fin 2, ∫⁻ ω in S.ε 0 ⁻¹' {i}, f ω ∂P =
      P (S.ε 0 ⁻¹' {i}) * ∫⁻ ω, f ω ∂(Pcond P S i) := by
    intro i
    unfold Pcond ProbabilityTheory.cond
    rw [lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel (hpos i) (measure_ne_top _ _), one_mul]
  rw [hsplit]
  calc ∑ i : Fin 2, ∫⁻ ω in S.ε 0 ⁻¹' {i}, f ω ∂P
      ≤ ∑ i : Fin 2, P (S.ε 0 ⁻¹' {i}) * B := Finset.sum_le_sum fun i _ => by
        rw [hcond i]; exact mul_le_mul_right (hB i) _
    _ = (∑ i : Fin 2, P (S.ε 0 ⁻¹' {i})) * B := by rw [Finset.sum_mul]
    _ = P (⋃ i : Fin 2, S.ε 0 ⁻¹' {i}) * B := by
        rw [measure_iUnion hdisj hE, tsum_fintype]
    _ = B := by rw [hun, measure_univ, one_mul]

lemma Xbar_P_mean (hS : IsSetting m P S) (x : ℝ) (hx : 0 ≤ x) (t : ℝ≥0) :
    ∫⁻ ω, ENNReal.ofReal (Xbar m S x t ω) ∂P ≤ ENNReal.ofReal (x * Real.exp ((smax m - m.δ) * t)) :=
  lint_P_le m hS _ _ fun i => Xbar_mean m hS x hx i t

lemma exp_mono_bd (C : ℝ) (t T : ℝ) (ht : 0 ≤ t) (htT : t ≤ T) :
    Real.exp (C * t) ≤ Real.exp (|C| * T) := by
  apply Real.exp_le_exp.2
  calc C * t ≤ |C| * t := mul_le_mul_of_nonneg_right (le_abs_self C) ht
    _ ≤ |C| * T := mul_le_mul_of_nonneg_left htT (abs_nonneg C)

lemma Xbar_int_of (μ : Measure Ω) (hR : Reg S) (x : ℝ) (hx : 0 ≤ x) (t : ℝ≥0) (B : ℝ)
    (hB : ∫⁻ ω, ENNReal.ofReal (Xbar m S x t ω) ∂μ ≤ ENNReal.ofReal B) :
    Integrable (fun ω => Xbar m S x t ω) μ := by
  refine ⟨((Xbar_meas m hR x).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ω => Xbar_nonneg' m x hx t ω)]
  exact lt_of_le_of_lt hB ENNReal.ofReal_lt_top

/-- dominated integrability on a product -/
lemma int_prod_dom {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α)
    [IsFiniteMeasure μ] (ν : Measure β) [IsFiniteMeasure ν] (F X : α × β → ℝ)
    (hF : AEStronglyMeasurable F (μ.prod ν)) (hX : Measurable X)
    (C1 C2 : ℝ) (hb : ∀ z, |F z| ≤ C1 + C2 * X z) (hX0 : ∀ z, 0 ≤ X z)
    (hXB : ∫⁻ z, ENNReal.ofReal (X z) ∂(μ.prod ν) ≠ ⊤) :
    Integrable F (μ.prod ν) := by
  have hXi : Integrable X (μ.prod ν) := by
    refine ⟨hX.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hX0)]
    exact hXB.lt_top
  refine ((integrable_const C1).add (hXi.const_mul C2)).mono' hF (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs]; exact hb z

lemma runCost_bd (Q : Fin 2 → ℝ) (hr : 0 ≤ m.ρ + m.δ) (y : ℝ) (hy : 0 ≤ y) (t : ℝ) (ht : 0 ≤ t)
    (ω : Ω) : |runCost m S Q y t ω| ≤
      (|eta m Q 0| + |eta m Q 1|) + 2 * |m.c| * Xbar m S y t.toNNReal ω := by
  unfold runCost
  have he : Real.exp (-(m.ρ + m.δ) * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have he0 := Real.exp_pos (-(m.ρ + m.δ) * t)
  have hX := Xbar_nonneg' m (S := S) y hy t.toNNReal ω
  have hη := epsG_bdd (eta m Q) (S.ε t.toNNReal ω)
  rw [abs_mul, abs_of_pos he0]
  have h2 : |eta m Q (S.ε t.toNNReal ω) - 2 * m.c * Xbar m S y t.toNNReal ω| ≤
      (|eta m Q 0| + |eta m Q 1|) + 2 * |m.c| * Xbar m S y t.toNNReal ω := by
    calc _ ≤ |eta m Q (S.ε t.toNNReal ω)| + |2 * m.c * Xbar m S y t.toNNReal ω| := abs_sub _ _
      _ = |eta m Q (S.ε t.toNNReal ω)| + 2 * |m.c| * Xbar m S y t.toNNReal ω := by
          rw [abs_mul, abs_mul, abs_of_nonneg hX]; norm_num
      _ ≤ _ := by linarith
  calc Real.exp (-(m.ρ + m.δ) * t) * |eta m Q (S.ε t.toNNReal ω) - 2 * m.c * Xbar m S y t.toNNReal ω|
      ≤ 1 * |eta m Q (S.ε t.toNNReal ω) - 2 * m.c * Xbar m S y t.toNNReal ω| :=
        mul_le_mul_of_nonneg_right he (abs_nonneg _)
    _ ≤ _ := by rw [one_mul]; exact h2

end OneStep

section OneStep2
variable (m : Params) {P : Measure Ω} {S : Setting Ω}

lemma ae_prod_snd_mem {α : Type*} [MeasurableSpace α] (μ : Measure α) [SFinite μ] (U : Set ℝ)
    (hU : MeasurableSet U) : ∀ᵐ z ∂(μ.prod (volume.restrict U)), z.2 ∈ U := by
  rw [ae_iff]
  have : {z : α × ℝ | ¬ z.2 ∈ U} = univ ×ˢ Uᶜ := by ext z; simp
  rw [this, Measure.prod_prod, Measure.restrict_apply hU.compl, compl_inter_self, measure_empty,
    mul_zero]

lemma ae_prod_fst_mem {α : Type*} [MeasurableSpace α] (μ : Measure α) [SFinite μ] (U : Set ℝ)
    (hU : MeasurableSet U) : ∀ᵐ z ∂((volume.restrict U).prod μ), z.1 ∈ U := by
  rw [ae_iff]
  have : {z : ℝ × α | ¬ z.1 ∈ U} = Uᶜ ×ˢ univ := by ext z; simp
  rw [this, Measure.prod_prod, Measure.restrict_apply hU.compl, compl_inter_self, measure_empty,
    zero_mul]

lemma int_prod_dom' {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α)
    [IsFiniteMeasure μ] (ν : Measure β) [IsFiniteMeasure ν] (F X : α × β → ℝ)
    (hF : AEStronglyMeasurable F (μ.prod ν)) (hX : Measurable X)
    (C1 C2 : ℝ) (hb : ∀ᵐ z ∂(μ.prod ν), |F z| ≤ C1 + C2 * X z) (hX0 : ∀ z, 0 ≤ X z)
    (hXB : ∫⁻ z, ENNReal.ofReal (X z) ∂(μ.prod ν) ≠ ⊤) :
    Integrable F (μ.prod ν) := by
  have hXi : Integrable X (μ.prod ν) := by
    refine ⟨hX.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hX0)]
    exact hXB.lt_top
  refine ((integrable_const C1).add (hXi.const_mul C2)).mono' hF (hb.mono fun z hz => ?_)
  rw [Real.norm_eq_abs]; exact hz

lemma runCost_meas_y (hR : Reg S) (Q : Fin 2 → ℝ) :
    Measurable fun q : (ℝ × ℝ) × Ω => runCost m S Q q.1.1 q.1.2 q.2 := by
  unfold runCost
  have h1 := epsG_meas S hR.adapt hR.rc (eta m Q)
  have h2 := (Xbar_meas_y m hR).comp (measurable_fst.comp measurable_fst |>.prodMk
    ((measurable_real_toNNReal.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd))
  refine (Real.measurable_exp.comp (measurable_const.mul
    (measurable_snd.comp measurable_fst))).mul ?_
  refine Measurable.sub ?_ (measurable_const.mul h2)
  exact h1.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)

/-- product integrability of the running cost under `P_j` on `[0, h]` -/
lemma run_prod_int_j (hρ : 0 < m.ρ) (hδ : 0 < m.δ) (hS : IsSetting m P S) (Q : Fin 2 → ℝ)
    (j : Fin 2) (h : ℝ≥0) (y : ℝ) (hy : 0 ≤ y) :
    Integrable (fun z : Ω × ℝ => runCost m S Q y z.2 z.1)
      ((Pcond P S j).prod (volume.restrict (Ioc (0 : ℝ) h))) := by
  have hR := reg_of m P S hS
  haveI := pcond_prob m hS j
  haveI : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) h)) := by
    rw [isFiniteMeasure_restrict]; exact measure_Ioc_lt_top.ne
  refine int_prod_dom' _ _ _ (fun z => Xbar m S y z.2.toNNReal z.1) ?_ ?_
    (|eta m Q 0| + |eta m Q 1|) (2 * |m.c|) ?_ (fun z => Xbar_nonneg' m y hy _ _) ?_
  · exact ((runCost_meas_y m hR Q).comp ((measurable_const.prodMk measurable_snd).prodMk
      measurable_fst)).aestronglyMeasurable
  · exact (Xbar_meas m hR y).comp ((measurable_real_toNNReal.comp measurable_snd).prodMk
      measurable_fst)
  · filter_upwards [ae_prod_snd_mem (Pcond P S j) _ measurableSet_Ioc] with z hz
    exact runCost_bd m Q (by linarith) y hy z.2 hz.1.le z.1
  · have hXm : Measurable fun z : Ω × ℝ => ENNReal.ofReal (Xbar m S y z.2.toNNReal z.1) :=
      ENNReal.measurable_ofReal.comp ((Xbar_meas m hR y).comp
        ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst))
    rw [lintegral_prod_symm _ hXm.aemeasurable]
    refine ne_of_lt (lt_of_le_of_lt (setLIntegral_mono (g := fun _ =>
      ENNReal.ofReal (y * Real.exp (|smax m - m.δ| * h))) measurable_const fun u hu => ?_) ?_)
    · refine (Xbar_mean m hS y hy j u.toNNReal).trans (ENNReal.ofReal_le_ofReal ?_)
      refine mul_le_mul_of_nonneg_left (exp_mono_bd _ _ _ (NNReal.coe_nonneg _) ?_) hy
      rw [Real.coe_toNNReal _ hu.1.le]; exact hu.2
    · rw [setLIntegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Ioc_lt_top

end OneStep2

section OneStep3
variable (m : Params) {P : Measure Ω} {S : Setting Ω}

lemma Xbar_int_j (hS : IsSetting m P S) (j : Fin 2) (y : ℝ) (hy : 0 ≤ y) (h : ℝ≥0) (t : ℝ≥0)
    (ht : t ≤ h) : Integrable (fun ω => Xbar m S y t ω) (Pcond P S j) ∧
      ∫ ω, Xbar m S y t ω ∂(Pcond P S j) ≤ y * Real.exp (|smax m - m.δ| * h) := by
  have hR := reg_of m P S hS
  have hB : ∫⁻ ω, ENNReal.ofReal (Xbar m S y t ω) ∂(Pcond P S j) ≤
      ENNReal.ofReal (y * Real.exp (|smax m - m.δ| * h)) :=
    (Xbar_mean m hS y hy j t).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (exp_mono_bd _ _ _ t.2 (by exact_mod_cast ht)) hy))
  have hi := Xbar_int_of m (Pcond P S j) hR y hy t _ hB
  refine ⟨hi, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω => Xbar_nonneg' m y hy t ω)
    hi.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hB

lemma run_j_bd (hρ : 0 < m.ρ) (hδ : 0 < m.δ) (hS : IsSetting m P S) (Q : Fin 2 → ℝ) (j : Fin 2)
    (h : ℝ≥0) (y : ℝ) (hy : 0 ≤ y) (u : ℝ) (hu : u ∈ Ioc (0 : ℝ) h) :
    |∫ ω', runCost m S Q y u ω' ∂(Pcond P S j)| ≤
      (|eta m Q 0| + |eta m Q 1|) + 2 * |m.c| * Real.exp (|smax m - m.δ| * h) * y := by
  have hR := reg_of m P S hS
  haveI := pcond_prob m hS j
  obtain ⟨hXi, hXb⟩ := Xbar_int_j m hS j y hy h u.toNNReal (by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hu.1.le]; exact hu.2)
  have hdom : Integrable (fun ω' => (|eta m Q 0| + |eta m Q 1|) + 2 * |m.c| *
      Xbar m S y u.toNNReal ω') (Pcond P S j) := (integrable_const _).add (hXi.const_mul _)
  calc |∫ ω', runCost m S Q y u ω' ∂(Pcond P S j)|
      ≤ ∫ ω', |runCost m S Q y u ω'| ∂(Pcond P S j) := abs_integral_le_integral_abs
    _ ≤ ∫ ω', ((|eta m Q 0| + |eta m Q 1|) + 2 * |m.c| * Xbar m S y u.toNNReal ω')
          ∂(Pcond P S j) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) hdom
          (Eventually.of_forall fun ω' => runCost_bd m Q (by linarith) y hy u hu.1.le ω')
    _ = (|eta m Q 0| + |eta m Q 1|) + 2 * |m.c| * ∫ ω', Xbar m S y u.toNNReal ω' ∂(Pcond P S j) := by
        rw [integral_add (integrable_const _) (hXi.const_mul _), integral_const, integral_const_mul]
        simp
    _ ≤ _ := by
        have : 0 ≤ 2 * |m.c| := by positivity
        nlinarith


lemma run_shift_int (hρ : 0 < m.ρ) (hδ : 0 < m.δ) (hS : IsSetting m P S) (Q : Fin 2 → ℝ)
    (s h : ℝ≥0) (x : ℝ) (hx : 0 ≤ x) (A : Set Ω) :
    Integrable (fun z : Ω × ℝ => runCost m S Q x ((s : ℝ) + z.2) z.1)
      ((P.restrict A).prod (volume.restrict (Ioc (0 : ℝ) h))) := by
  haveI := hS.1
  have hR := reg_of m P S hS
  haveI : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) h)) := by
    rw [isFiniteMeasure_restrict]; exact measure_Ioc_lt_top.ne
  have hFm : Measurable fun z : Ω × ℝ => runCost m S Q x ((s : ℝ) + z.2) z.1 :=
    (runCost_meas m hR Q x).comp ((measurable_const.add measurable_snd).prodMk measurable_fst)
  have hXm : Measurable fun z : Ω × ℝ => Xbar m S x ((s : ℝ) + z.2).toNNReal z.1 :=
    (Xbar_meas m hR x).comp ((measurable_real_toNNReal.comp
      (measurable_const.add measurable_snd)).prodMk measurable_fst)
  have hbd : ∀ u ∈ Ioc (0 : ℝ) h, ∫⁻ ω in A, ENNReal.ofReal (Xbar m S x ((s : ℝ) + u).toNNReal ω) ∂P
      ≤ ENNReal.ofReal (x * Real.exp (|smax m - m.δ| * ((s : ℝ) + h))) := by
    intro u hu
    refine (setLIntegral_le_lintegral _ _).trans ((Xbar_P_mean m hS x hx _).trans
      (ENNReal.ofReal_le_ofReal ?_))
    refine mul_le_mul_of_nonneg_left (exp_mono_bd _ _ _ (NNReal.coe_nonneg _) ?_) hx
    have hu0 : 0 ≤ (s : ℝ) + u := add_nonneg s.coe_nonneg hu.1.le
    rw [Real.coe_toNNReal _ hu0]
    linarith [hu.2]
  have hfin : ∫⁻ z, ENNReal.ofReal (Xbar m S x ((s : ℝ) + z.2).toNNReal z.1)
      ∂((P.restrict A).prod (volume.restrict (Ioc (0 : ℝ) h))) ≠ ⊤ := by
    rw [lintegral_prod_symm (f := fun z : Ω × ℝ => ENNReal.ofReal (Xbar m S x ((s : ℝ) + z.2).toNNReal z.1))
      (ENNReal.measurable_ofReal.comp hXm).aemeasurable]
    refine ne_of_lt (lt_of_le_of_lt (setLIntegral_mono (g := fun _ =>
      ENNReal.ofReal (x * Real.exp (|smax m - m.δ| * ((s : ℝ) + h)))) measurable_const hbd) ?_)
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Ioc_lt_top
  refine int_prod_dom' _ _ _ _ hFm.aestronglyMeasurable hXm (|eta m Q 0| + |eta m Q 1|)
    (2 * |m.c|) ?_ (fun z => Xbar_nonneg' m x hx _ _) hfin
  filter_upwards [ae_prod_snd_mem (P.restrict A) (Ioc (0 : ℝ) h) measurableSet_Ioc] with z hz
  exact runCost_bd m Q (by linarith) x hx _ (add_nonneg s.coe_nonneg hz.1.le) z.1

lemma run_shift (Q : Fin 2 → ℝ) (s h : ℝ≥0) (x : ℝ) (ω : Ω) :
    ∫ t in (s : ℝ)..((s + h : ℝ≥0) : ℝ), runCost m S Q x t ω =
      ∫ u in Ioc (0 : ℝ) h, runCost m S Q x ((s : ℝ) + u) ω := by
  have := intervalIntegral.integral_comp_add_left (fun t => runCost m S Q x t ω) (s : ℝ)
    (a := 0) (b := h)
  rw [add_zero] at this
  rw [NNReal.coe_add, ← this, intervalIntegral.integral_of_le h.coe_nonneg]

/-- pointwise (in the time variable) Markov identity for the running cost -/
lemma run_markov_u (hρ : 0 < m.ρ) (hδ : 0 < m.δ) (hS : IsSetting m P S) (Q : Fin 2 → ℝ)
    (a p : ℕ) (x : ℝ) (hx : 0 ≤ x) (A : Set Ω)
    (hA : MeasurableSet[S.ℱ ((a : ℝ≥0) / 2 ^ p)] A) (u : ℝ) (hu0 : 0 ≤ u) :
    ∫ ω in A, runCost m S Q x ((((a : ℝ≥0) / 2 ^ p : ℝ≥0) : ℝ) + u) ω ∂P =
      ∑ j : Fin 2, ∫ ω in A ∩ S.ε ((a : ℝ≥0) / 2 ^ p) ⁻¹' {j},
        Real.exp (-(m.ρ + m.δ) * (((a : ℝ≥0) / 2 ^ p : ℝ≥0) : ℝ)) *
          ∫ ω', runCost m S Q (Xbar m S x ((a : ℝ≥0) / 2 ^ p) ω) u ω' ∂(Pcond P S j) ∂P := by
  haveI := hS.1
  have hR := reg_of m P S hS
  have hr0 : 0 ≤ m.ρ + m.δ := by linarith
  have hAm : MeasurableSet A := S.ℱ.le _ A hA
  have hEm : ∀ j : Fin 2, MeasurableSet (S.ε ((a : ℝ≥0) / 2 ^ p) ⁻¹' {j}) := fun j =>
    S.ℱ.le _ _ (hR.adapt _ (measurableSet_singleton j))
  set s : ℝ≥0 := (a : ℝ≥0) / 2 ^ p with hs
  let Φu : (ℝ≥0 → ℝ) → (ℝ≥0 → Fin 2) → ℝ := fun w e => Real.exp (-(m.ρ + m.δ) * ((s : ℝ) + u)) *
    (eta m Q (e u.toNNReal) - 2 * m.c * w u.toNNReal)
  have hΦum : Measurable fun q : (ℝ≥0 → ℝ) × (ℝ≥0 → Fin 2) => Φu q.1 q.2 := by
    refine measurable_const.mul (Measurable.sub ?_ (measurable_const.mul
      ((measurable_pi_apply _).comp measurable_fst)))
    exact (measurable_of_finite (eta m Q)).comp ((measurable_pi_apply _).comp measurable_snd)
  have hsu : ((s : ℝ) + u).toNNReal = s + u.toNNReal := by
    rw [Real.toNNReal_add s.coe_nonneg hu0, Real.toNNReal_coe]
  have hFe : ∀ ω, runCost m S Q x ((s : ℝ) + u) ω = Φu (fun r' => Xbar m S x (s + r') ω)
      (fun r' => S.ε (s + r') ω) := by
    intro ω; simp only [Φu, runCost, hsu]
  have hint : Integrable (fun ω => Φu (fun r' => Xbar m S x (s + r') ω)
      (fun r' => S.ε (s + r') ω)) (P.restrict A) := by
    have hXi := Xbar_int_of m P hR x hx (s + u.toNNReal) _ (Xbar_P_mean m hS x hx _)
    have hm : Measurable fun ω => runCost m S Q x ((s : ℝ) + u) ω :=
      (runCost_meas m hR Q x).comp (measurable_const.prodMk measurable_id)
    refine (((integrable_const (|eta m Q 0| + |eta m Q 1|)).add
      (hXi.const_mul (2 * |m.c|))).restrict).mono' ?_ ?_
    · have hm' : Measurable fun ω => Φu (fun r' => Xbar m S x (s + r') ω)
          (fun r' => S.ε (s + r') ω) := by
        convert hm using 1; exact (funext hFe).symm
      exact hm'.aestronglyMeasurable
    · refine Eventually.of_forall fun ω => ?_
      rw [← hFe, Real.norm_eq_abs]
      have := runCost_bd m Q hr0 x hx ((s : ℝ) + u) (add_nonneg s.coe_nonneg hu0) ω (S := S)
      rw [hsu] at this
      exact this
  obtain ⟨-, heq⟩ := Xbar_markov_set m P S hS a p x A hA Φu hΦum hint
  rw [show (fun ω => runCost m S Q x ((s : ℝ) + u) ω) = fun ω =>
      Φu (fun r' => Xbar m S x (s + r') ω) (fun r' => S.ε (s + r') ω) from funext hFe]
  rw [heq]
  refine Finset.sum_congr rfl fun j _ => setIntegral_congr_fun (hAm.inter (hEm j)) fun ω _ => ?_
  simp only [Φu]
  rw [← integral_const_mul]
  congr 1; funext ω'
  simp only [runCost]
  rw [show -(m.ρ + m.δ) * ((s : ℝ) + u) = -(m.ρ + m.δ) * s + -(m.ρ + m.δ) * u by ring,
    Real.exp_add, mul_assoc]

end OneStep3

section OneStep4
variable (m : Params) {P : Measure Ω} {S : Setting Ω}

lemma psi_int (hρ : 0 < m.ρ) (hδ : 0 < m.δ) (hS : IsSetting m P S) (Q : Fin 2 → ℝ)
    (s h : ℝ≥0) (x : ℝ) (hx : 0 ≤ x) (B : Set Ω) (j : Fin 2) :
    Integrable (fun z : ℝ × Ω => Real.exp (-(m.ρ + m.δ) * (s : ℝ)) *
      ∫ ω', runCost m S Q (Xbar m S x s z.2) z.1 ω' ∂(Pcond P S j))
      ((volume.restrict (Ioc (0 : ℝ) h)).prod (P.restrict B)) := by
  haveI := hS.1
  have hR := reg_of m P S hS
  haveI := pcond_prob m hS j
  haveI : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) h)) := by
    rw [isFiniteMeasure_restrict]; exact measure_Ioc_lt_top.ne
  have hGm : Measurable fun q : (ℝ × Ω) × Ω =>
      runCost m S Q (Xbar m S x s q.1.2) q.1.1 q.2 :=
    (runCost_meas_y m hR Q).comp ((((Xbar_meas m hR x).comp (measurable_const.prodMk
      (measurable_snd.comp measurable_fst))).prodMk (measurable_fst.comp measurable_fst)).prodMk
        measurable_snd)
  have hψm : StronglyMeasurable fun z : ℝ × Ω => Real.exp (-(m.ρ + m.δ) * (s : ℝ)) *
      ∫ ω', runCost m S Q (Xbar m S x s z.2) z.1 ω' ∂(Pcond P S j) :=
    stronglyMeasurable_const.mul hGm.stronglyMeasurable.integral_prod_right'
  have hXs : Measurable fun z : ℝ × Ω => Xbar m S x s z.2 :=
    (Xbar_meas m hR x).comp (measurable_const.prodMk measurable_snd)
  have hfin : ∫⁻ z, ENNReal.ofReal (Xbar m S x s z.2)
      ∂((volume.restrict (Ioc (0 : ℝ) h)).prod (P.restrict B)) ≠ ⊤ := by
    rw [lintegral_prod (f := fun z : ℝ × Ω => ENNReal.ofReal (Xbar m S x s z.2))
      (ENNReal.measurable_ofReal.comp hXs).aemeasurable]
    simp only [lintegral_const]
    refine ENNReal.mul_ne_top ?_ (measure_ne_top _ _)
    exact (lt_of_le_of_lt ((setLIntegral_le_lintegral B _).trans (Xbar_P_mean m hS x hx s))
      ENNReal.ofReal_lt_top).ne
  refine int_prod_dom' _ _ _ (fun z => Xbar m S x s z.2) hψm.aestronglyMeasurable hXs
    (|eta m Q 0| + |eta m Q 1|) (2 * |m.c| * Real.exp (|smax m - m.δ| * h)) ?_
    (fun z => Xbar_nonneg' m x hx _ _) hfin
  filter_upwards [ae_prod_fst_mem (P.restrict B) (Ioc (0 : ℝ) h) measurableSet_Ioc] with z hz
  have hb := run_j_bd m hρ hδ hS Q j h (Xbar m S x s z.2) (Xbar_nonneg' m x hx s z.2 (S := S)) z.1 hz
  have he : Real.exp (-(m.ρ + m.δ) * (s : ℝ)) ≤ 1 := Real.exp_le_one_iff.2 (by
    have := s.coe_nonneg; nlinarith)
  have he0 := Real.exp_pos (-(m.ρ + m.δ) * (s : ℝ))
  rw [abs_mul, abs_of_pos he0]
  calc Real.exp (-(m.ρ + m.δ) * (s : ℝ)) * |∫ ω', runCost m S Q (Xbar m S x s z.2) z.1 ω' ∂(Pcond P S j)|
      ≤ 1 * |∫ ω', runCost m S Q (Xbar m S x s z.2) z.1 ω' ∂(Pcond P S j)| :=
        mul_le_mul_of_nonneg_right he (abs_nonneg _)
    _ ≤ _ := by rw [one_mul]; linarith

lemma psi_inner (hρ : 0 < m.ρ) (hδ : 0 < m.δ) (hS : IsSetting m P S) (Q : Fin 2 → ℝ)
    (h : ℝ≥0) (y : ℝ) (hy : 0 ≤ y) (j : Fin 2) (c0 : ℝ) :
    ∫ u in Ioc (0 : ℝ) h, c0 * ∫ ω', runCost m S Q y u ω' ∂(Pcond P S j) =
      c0 * ∫ ω', (∫ t in (0 : ℝ)..(h : ℝ), runCost m S Q y t ω') ∂(Pcond P S j) := by
  haveI := pcond_prob m hS j
  rw [integral_const_mul]
  congr 1
  have hsw := integral_integral_swap (f := fun ω' u => runCost m S Q y u ω')
    (run_prod_int_j m hρ hδ hS Q j h y hy)
  rw [← hsw]
  congr 1; funext ω'
  rw [intervalIntegral.integral_of_le h.coe_nonneg]

/-- the running-cost part of the one-step identity -/
lemma run_part (hρ : 0 < m.ρ) (hδ : 0 < m.δ) (hS : IsSetting m P S) (Q : Fin 2 → ℝ)
    (a p : ℕ) (h : ℝ≥0) (x : ℝ) (hx : 0 ≤ x) (A : Set Ω)
    (hA : MeasurableSet[S.ℱ ((a : ℝ≥0) / 2 ^ p)] A) :
    Integrable (fun ω => ∫ t in (((a : ℝ≥0) / 2 ^ p : ℝ≥0) : ℝ)..(((a : ℝ≥0) / 2 ^ p + h : ℝ≥0) : ℝ),
      runCost m S Q x t ω) (P.restrict A) ∧
    (∀ j : Fin 2, Integrable (fun ω => Real.exp (-(m.ρ + m.δ) * (((a : ℝ≥0) / 2 ^ p : ℝ≥0) : ℝ)) *
      ∫ ω', (∫ t in (0 : ℝ)..(h : ℝ), runCost m S Q (Xbar m S x ((a : ℝ≥0) / 2 ^ p) ω) t ω')
        ∂(Pcond P S j)) (P.restrict (A ∩ S.ε ((a : ℝ≥0) / 2 ^ p) ⁻¹' {j}))) ∧
    ∫ ω in A, (∫ t in (((a : ℝ≥0) / 2 ^ p : ℝ≥0) : ℝ)..(((a : ℝ≥0) / 2 ^ p + h : ℝ≥0) : ℝ),
        runCost m S Q x t ω) ∂P =
      ∑ j : Fin 2, ∫ ω in A ∩ S.ε ((a : ℝ≥0) / 2 ^ p) ⁻¹' {j},
        Real.exp (-(m.ρ + m.δ) * (((a : ℝ≥0) / 2 ^ p : ℝ≥0) : ℝ)) *
          ∫ ω', (∫ t in (0 : ℝ)..(h : ℝ), runCost m S Q (Xbar m S x ((a : ℝ≥0) / 2 ^ p) ω) t ω')
            ∂(Pcond P S j) ∂P := by
  haveI := hS.1
  have hR := reg_of m P S hS
  have hAm : MeasurableSet A := S.ℱ.le _ A hA
  have hEm : ∀ j : Fin 2, MeasurableSet (S.ε ((a : ℝ≥0) / 2 ^ p) ⁻¹' {j}) := fun j =>
    S.ℱ.le _ _ (hR.adapt _ (measurableSet_singleton j))
  have hFi := run_shift_int m hρ hδ hS Q ((a : ℝ≥0) / 2 ^ p) h x hx A
  have hψi := fun j => psi_int m hρ hδ hS Q ((a : ℝ≥0) / 2 ^ p) h x hx
    (A ∩ S.ε ((a : ℝ≥0) / 2 ^ p) ⁻¹' {j}) j
  refine ⟨?_, ?_, ?_⟩
  · refine hFi.integral_prod_left.congr (Eventually.of_forall fun ω => ?_)
    exact (run_shift m Q _ h x ω).symm
  · intro j
    refine (hψi j).integral_prod_right.congr (Eventually.of_forall fun ω => ?_)
    exact psi_inner m hρ hδ hS Q h _ (Xbar_nonneg' m x hx _ ω (S := S)) j _
  · simp_rw [run_shift m Q _ h x]
    rw [integral_integral_swap hFi]
    rw [setIntegral_congr_fun measurableSet_Ioc fun u hu =>
      run_markov_u m hρ hδ hS Q a p x hx A hA u hu.1.le]
    rw [integral_finset_sum _ fun j _ => (hψi j).integral_prod_left]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_integral_swap (hψi j)]
    exact setIntegral_congr_fun (hAm.inter (hEm j)) fun ω _ =>
      psi_inner m hρ hδ hS Q h _ (Xbar_nonneg' m x hx _ ω (S := S)) j _

end OneStep4

section OneStep5
variable (m : Params) {P : Measure Ω} {S : Setting Ω}

lemma g_int (hR : Reg S) (μ : Measure Ω) [IsFiniteMeasure μ] (y : ℝ) (hy : 0 ≤ y) (t : ℝ≥0)
    (g : ℝ → Fin 2 → ℝ) (hg : Measurable fun q : ℝ × Fin 2 => g q.1 q.2) (K : ℝ)
    (hgb : ∀ y j, 0 ≤ y → |g y j| ≤ K * (1 + y))
    (hXi : Integrable (fun ω => Xbar m S y t ω) μ) :
    Integrable (fun ω => g (Xbar m S y t ω) (S.ε t ω)) μ := by
  have hεm : Measurable (S.ε t) := (hR.adapt t).mono (S.ℱ.le t) le_rfl
  have hm : Measurable fun ω => g (Xbar m S y t ω) (S.ε t ω) :=
    hg.comp (((Xbar_meas m hR y).comp (measurable_const.prodMk measurable_id)).prodMk hεm)
  refine (((integrable_const (1 : ℝ)).add hXi).const_mul K).mono' hm.aestronglyMeasurable ?_
  exact Eventually.of_forall fun ω => by
    rw [Real.norm_eq_abs]; exact hgb _ _ (Xbar_nonneg' m y hy t ω)

lemma setInt_split (B : Set Ω) (hB : MeasurableSet B) (e : Ω → Fin 2) (he : Measurable e)
    (f : Ω → ℝ) (hf : ∀ j : Fin 2, Integrable f (P.restrict (B ∩ e ⁻¹' {j}))) :
    ∫ ω in B, f ω ∂P = ∑ j : Fin 2, ∫ ω in B ∩ e ⁻¹' {j}, f ω ∂P := by
  have hU : B = (B ∩ e ⁻¹' {0}) ∪ (B ∩ e ⁻¹' {1}) := by
    ext ω
    simp only [mem_union, mem_inter_iff, mem_preimage, mem_singleton_iff]
    constructor
    · intro hω
      have h01 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
      rcases h01 (e ω) with h0 | h1
      · exact Or.inl ⟨hω, h0⟩
      · exact Or.inr ⟨hω, h1⟩
    · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h
  rw [Fin.sum_univ_two]
  conv_lhs => rw [hU]
  refine setIntegral_union ?_ (hB.inter (he (measurableSet_singleton 1))) (hf 0) (hf 1)
  rw [Set.disjoint_left]
  rintro ω ⟨-, h0⟩ ⟨-, h1⟩
  simp only [mem_preimage, mem_singleton_iff] at h0 h1
  rw [h0] at h1; exact absurd h1 (by decide)

end OneStep5

section OneStep6
variable (m : Params) {P : Measure Ω} {S : Setting Ω}

lemma pt_eq (hρ : 0 < m.ρ) (hδ : 0 < m.δ) (hS : IsSetting m P S) (Q : Fin 2 → ℝ)
    (s h : ℝ≥0) (y : ℝ) (hy : 0 ≤ y) (i j : Fin 2) (hij : i = j) (g : ℝ → Fin 2 → ℝ)
    (hg : Measurable fun q : ℝ × Fin 2 => g q.1 q.2) (K : ℝ)
    (hgb : ∀ y j, 0 ≤ y → |g y j| ≤ K * (1 + y)) :
    Real.exp (-(m.ρ + m.δ) * (s : ℝ)) *
      ∫ ω', ((∫ t in (0 : ℝ)..(h : ℝ), runCost m S Q y t ω')
        + Real.exp (-(m.ρ + m.δ) * (h : ℝ)) * g (Xbar m S y h ω') (S.ε h ω')) ∂(Pcond P S i) =
    Real.exp (-(m.ρ + m.δ) * (s : ℝ)) *
        ∫ ω', (∫ t in (0 : ℝ)..(h : ℝ), runCost m S Q y t ω') ∂(Pcond P S j)
      + ∫ ω', Real.exp (-(m.ρ + m.δ) * ((s + h : ℝ≥0) : ℝ)) * g (Xbar m S y h ω') (S.ε h ω')
          ∂(Pcond P S j) := by
  subst hij
  have hR := reg_of m P S hS
  haveI := pcond_prob m hS i
  have hRi : Integrable (fun ω' => ∫ t in (0 : ℝ)..(h : ℝ), runCost m S Q y t ω') (Pcond P S i) := by
    refine (run_prod_int_j m hρ hδ hS Q i h y hy).integral_prod_left.congr
      (Eventually.of_forall fun ω' => ?_)
    exact (intervalIntegral.integral_of_le h.coe_nonneg).symm
  have hGi : Integrable (fun ω' => g (Xbar m S y h ω') (S.ε h ω')) (Pcond P S i) :=
    g_int m hR _ y hy h g hg K hgb (Xbar_int_j m hS i y hy h h le_rfl).1
  rw [integral_add hRi (hGi.const_mul _), mul_add, integral_const_mul, integral_const_mul,
    ← mul_assoc, ← Real.exp_add, NNReal.coe_add]
  congr 3
  ring

theorem one_step_main (hρ : 0 < m.ρ) (hδ : 0 < m.δ) (hS : IsSetting m P S) (Q : Fin 2 → ℝ)
    (a p : ℕ) (h : ℝ≥0) (x : ℝ) (hx : 0 ≤ x) (A : Set Ω)
    (hA : MeasurableSet[S.ℱ ((a : ℝ≥0) / 2 ^ p)] A) (g : ℝ → Fin 2 → ℝ)
    (hg : Measurable fun q : ℝ × Fin 2 => g q.1 q.2) (K : ℝ)
    (hgb : ∀ y j, 0 ≤ y → |g y j| ≤ K * (1 + y)) :
    ∫ ω in A, ((∫ t in (((a : ℝ≥0) / 2 ^ p : ℝ≥0) : ℝ)..(((a : ℝ≥0) / 2 ^ p + h : ℝ≥0) : ℝ),
          runCost m S Q x t ω)
        + Real.exp (-(m.ρ + m.δ) * (((a : ℝ≥0) / 2 ^ p + h : ℝ≥0) : ℝ)) *
          g (Xbar m S x ((a : ℝ≥0) / 2 ^ p + h) ω) (S.ε ((a : ℝ≥0) / 2 ^ p + h) ω)) ∂P =
      ∫ ω in A, Real.exp (-(m.ρ + m.δ) * (((a : ℝ≥0) / 2 ^ p : ℝ≥0) : ℝ)) *
        ∫ ω', ((∫ t in (0 : ℝ)..(h : ℝ), runCost m S Q (Xbar m S x ((a : ℝ≥0) / 2 ^ p) ω) t ω')
          + Real.exp (-(m.ρ + m.δ) * (h : ℝ)) *
            g (Xbar m S (Xbar m S x ((a : ℝ≥0) / 2 ^ p) ω) h ω') (S.ε h ω'))
          ∂(Pcond P S (S.ε ((a : ℝ≥0) / 2 ^ p) ω)) ∂P := by
  haveI := hS.1
  have hR := reg_of m P S hS
  have hAm : MeasurableSet A := S.ℱ.le _ A hA
  have hεm : ∀ t, Measurable (S.ε t) := fun t => (hR.adapt t).mono (S.ℱ.le t) le_rfl
  obtain ⟨hRi, hRj, hReq⟩ := run_part m hρ hδ hS Q a p h x hx A hA
  let ΦG : (ℝ≥0 → ℝ) → (ℝ≥0 → Fin 2) → ℝ := fun w e =>
    Real.exp (-(m.ρ + m.δ) * (((a : ℝ≥0) / 2 ^ p + h : ℝ≥0) : ℝ)) * g (w h) (e h)
  have hΦG : Measurable fun q : (ℝ≥0 → ℝ) × (ℝ≥0 → Fin 2) => ΦG q.1 q.2 :=
    measurable_const.mul (hg.comp (f := fun q : (ℝ≥0 → ℝ) × (ℝ≥0 → Fin 2) => (q.1 h, q.2 h))
      (((measurable_pi_apply h).comp measurable_fst).prodMk
      ((measurable_pi_apply h).comp measurable_snd)))
  have hGint : Integrable (fun ω => ΦG (fun r => Xbar m S x ((a : ℝ≥0) / 2 ^ p + r) ω)
      (fun r => S.ε ((a : ℝ≥0) / 2 ^ p + r) ω)) (P.restrict A) :=
    ((g_int m hR P x hx _ g hg K hgb (Xbar_int_of m P hR x hx _ _
      (Xbar_P_mean m hS x hx _))).const_mul _).restrict
  obtain ⟨hGj, hGeq⟩ := Xbar_markov_set m P S hS a p x A hA ΦG hΦG hGint
  refine (integral_add hRi hGint).trans ?_
  rw [hReq, hGeq, ← Finset.sum_add_distrib]
  have hpt : ∀ j : Fin 2, ∀ ω ∈ A ∩ S.ε ((a : ℝ≥0) / 2 ^ p) ⁻¹' {j},
      Real.exp (-(m.ρ + m.δ) * (((a : ℝ≥0) / 2 ^ p : ℝ≥0) : ℝ)) *
        ∫ ω', ((∫ t in (0 : ℝ)..(h : ℝ), runCost m S Q (Xbar m S x ((a : ℝ≥0) / 2 ^ p) ω) t ω')
          + Real.exp (-(m.ρ + m.δ) * (h : ℝ)) *
            g (Xbar m S (Xbar m S x ((a : ℝ≥0) / 2 ^ p) ω) h ω') (S.ε h ω'))
          ∂(Pcond P S (S.ε ((a : ℝ≥0) / 2 ^ p) ω)) =
      Real.exp (-(m.ρ + m.δ) * (((a : ℝ≥0) / 2 ^ p : ℝ≥0) : ℝ)) *
        ∫ ω', (∫ t in (0 : ℝ)..(h : ℝ), runCost m S Q (Xbar m S x ((a : ℝ≥0) / 2 ^ p) ω) t ω')
          ∂(Pcond P S j)
      + ∫ ω', ΦG (fun r => Xbar m S (Xbar m S x ((a : ℝ≥0) / 2 ^ p) ω) r ω')
          (fun r => S.ε r ω') ∂(Pcond P S j) := fun j ω hω =>
    pt_eq m hρ hδ hS Q _ h _ (Xbar_nonneg' m x hx _ ω) _ j (Set.mem_singleton_iff.mp hω.2)
      g hg K hgb
  have hEm : ∀ j : Fin 2, MeasurableSet (A ∩ S.ε ((a : ℝ≥0) / 2 ^ p) ⁻¹' {j}) := fun j =>
    hAm.inter (hεm _ (measurableSet_singleton j))
  rw [setInt_split A hAm _ (hεm _) _ fun j => ((hRj j).add (hGj j)).congr
    ((ae_restrict_iff' (hEm j)).2 (Eventually.of_forall fun ω hω => (hpt j ω hω).symm))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← integral_add (hRj j) (hGj j)]
  exact (setIntegral_congr_fun (hEm j) fun ω hω => hpt j ω hω).symm

end OneStep6

section GridVerif
variable (m : Params) {P : Measure Ω} {S : Setting Ω}

lemma int_union2 (B : Set Ω) (e : Ω → Fin 2) (f : Ω → ℝ)
    (hf : ∀ j : Fin 2, Integrable f (P.restrict (B ∩ e ⁻¹' {j}))) :
    Integrable f (P.restrict B) := by
  have hU : B = (B ∩ e ⁻¹' {0}) ∪ (B ∩ e ⁻¹' {1}) := by
    ext ω
    simp only [mem_union, mem_inter_iff, mem_preimage, mem_singleton_iff]
    constructor
    · intro hω
      have h01 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
      rcases h01 (e ω) with h0 | h1
      · exact Or.inl ⟨hω, h0⟩
      · exact Or.inr ⟨hω, h1⟩
    · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h
  have : IntegrableOn f ((B ∩ e ⁻¹' {0}) ∪ (B ∩ e ⁻¹' {1})) P :=
    integrableOn_union.2 ⟨hf 0, hf 1⟩
  rw [← hU] at this
  exact this

/-- integrability of the right-hand side of the one-step identity -/
lemma one_step_int (hρ : 0 < m.ρ) (hδ : 0 < m.δ) (hS : IsSetting m P S) (Q : Fin 2 → ℝ)
    (a p : ℕ) (h : ℝ≥0) (x : ℝ) (hx : 0 ≤ x) (A : Set Ω)
    (hA : MeasurableSet[S.ℱ ((a : ℝ≥0) / 2 ^ p)] A) (g : ℝ → Fin 2 → ℝ)
    (hg : Measurable fun q : ℝ × Fin 2 => g q.1 q.2) (K : ℝ)
    (hgb : ∀ y j, 0 ≤ y → |g y j| ≤ K * (1 + y)) :
    Integrable (fun ω => Real.exp (-(m.ρ + m.δ) * (((a : ℝ≥0) / 2 ^ p : ℝ≥0) : ℝ)) *
        ∫ ω', ((∫ t in (0 : ℝ)..(h : ℝ), runCost m S Q (Xbar m S x ((a : ℝ≥0) / 2 ^ p) ω) t ω')
          + Real.exp (-(m.ρ + m.δ) * (h : ℝ)) *
            g (Xbar m S (Xbar m S x ((a : ℝ≥0) / 2 ^ p) ω) h ω') (S.ε h ω'))
          ∂(Pcond P S (S.ε ((a : ℝ≥0) / 2 ^ p) ω))) (P.restrict A) := by
  haveI := hS.1
  have hR := reg_of m P S hS
  have hAm : MeasurableSet A := S.ℱ.le _ A hA
  have hεm : ∀ t, Measurable (S.ε t) := fun t => (hR.adapt t).mono (S.ℱ.le t) le_rfl
  obtain ⟨-, hRj, -⟩ := run_part m hρ hδ hS Q a p h x hx A hA
  let ΦG : (ℝ≥0 → ℝ) → (ℝ≥0 → Fin 2) → ℝ := fun w e =>
    Real.exp (-(m.ρ + m.δ) * (((a : ℝ≥0) / 2 ^ p + h : ℝ≥0) : ℝ)) * g (w h) (e h)
  have hΦG : Measurable fun q : (ℝ≥0 → ℝ) × (ℝ≥0 → Fin 2) => ΦG q.1 q.2 :=
    measurable_const.mul (hg.comp (f := fun q : (ℝ≥0 → ℝ) × (ℝ≥0 → Fin 2) => (q.1 h, q.2 h))
      (((measurable_pi_apply h).comp measurable_fst).prodMk
      ((measurable_pi_apply h).comp measurable_snd)))
  have hGint : Integrable (fun ω => ΦG (fun r => Xbar m S x ((a : ℝ≥0) / 2 ^ p + r) ω)
      (fun r => S.ε ((a : ℝ≥0) / 2 ^ p + r) ω)) (P.restrict A) :=
    ((g_int m hR P x hx _ g hg K hgb (Xbar_int_of m P hR x hx _ _
      (Xbar_P_mean m hS x hx _))).const_mul _).restrict
  obtain ⟨hGj, -⟩ := Xbar_markov_set m P S hS a p x A hA ΦG hΦG hGint
  have hEm : ∀ j : Fin 2, MeasurableSet (A ∩ S.ε ((a : ℝ≥0) / 2 ^ p) ⁻¹' {j}) := fun j =>
    hAm.inter (hεm _ (measurableSet_singleton j))
  refine int_union2 A (S.ε ((a : ℝ≥0) / 2 ^ p)) _ fun j => ((hRj j).add (hGj j)).congr
    ((ae_restrict_iff' (hEm j)).2 (Eventually.of_forall fun ω hω => ?_))
  exact (pt_eq m hρ hδ hS Q _ h _ (Xbar_nonneg' m x hx _ ω) _ j (Set.mem_singleton_iff.mp hω.2)
      g hg K hgb).symm

lemma runInt_int (hρ : 0 < m.ρ) (hδ : 0 < m.δ) (hS : IsSetting m P S) (Q : Fin 2 → ℝ)
    (t : ℝ≥0) (x : ℝ) (hx : 0 ≤ x) (A : Set Ω) :
    Integrable (fun ω => ∫ u in (0 : ℝ)..(t : ℝ), runCost m S Q x u ω) (P.restrict A) := by
  have := (run_shift_int m hρ hδ hS Q 0 t x hx A).integral_prod_left
  refine this.congr (Eventually.of_forall fun ω => ?_)
  have h2 := run_shift m (S := S) Q 0 t x ω
  simp only [NNReal.coe_zero, zero_add] at h2 ⊢
  exact h2.symm

end GridVerif

section GridVerif2
variable (m : Params) {P : Measure Ω} {S : Setting Ω}

/-- grid point `k / 2^n` -/
noncomputable def gpt (n k : ℕ) : ℝ≥0 := (k : ℝ≥0) / 2 ^ n

/-- running cost up to `s` plus the discounted value `g` at time `s` -/
noncomputable def gT (Q : Fin 2 → ℝ) (x : ℝ) (g : ℝ → Fin 2 → ℝ) (s : ℝ≥0) (ω : Ω) : ℝ :=
  (∫ t in (0 : ℝ)..(s : ℝ), runCost m S Q x t ω)
    + Real.exp (-(m.ρ + m.δ) * (s : ℝ)) * g (Xbar m S x s ω) (S.ε s ω)

lemma grid_succ (k n : ℕ) : ((k : ℝ≥0) / 2 ^ n + 1 / 2 ^ n : ℝ≥0) = gpt n (k + 1) := by
  unfold gpt; push_cast; ring

lemma gpt_le_iff (j k n : ℕ) : gpt n j ≤ gpt n k ↔ j ≤ k := by
  unfold gpt
  rw [div_le_div_iff_of_pos_right (by positivity)]
  exact Nat.cast_le

lemma payoff_at (Q : Fin 2 → ℝ) (x : ℝ) (σ : Ω → WithTop ℝ≥0) (ω : Ω) (s : ℝ≥0)
    (h : σ ω = (s : WithTop ℝ≥0)) :
    stopPayoff m S Q x σ ω = (∫ t in (0 : ℝ)..(s : ℝ), runCost m S Q x t ω)
      + m.κ * Real.exp (-(m.ρ + m.δ) * (s : ℝ)) := by
  unfold stopPayoff; rw [h]

end GridVerif2

section GridVerif3
variable (m : Params) {P : Measure Ω} {S : Setting Ω}

lemma gT_int (hρ : 0 < m.ρ) (hδ : 0 < m.δ) (hS : IsSetting m P S) (Q : Fin 2 → ℝ)
    (x : ℝ) (hx : 0 ≤ x) (g : ℝ → Fin 2 → ℝ) (hg : Measurable fun q : ℝ × Fin 2 => g q.1 q.2)
    (K : ℝ) (hgb : ∀ y j, 0 ≤ y → |g y j| ≤ K * (1 + y)) (s : ℝ≥0) (A : Set Ω) :
    Integrable (gT m (S := S) Q x g s) (P.restrict A) := by
  haveI := hS.1
  have hR := reg_of m P S hS
  exact (runInt_int m hρ hδ hS Q s x hx A).add
    ((g_int m hR P x hx s g hg K hgb (Xbar_int_of m P hR x hx _ _
      (Xbar_P_mean m hS x hx _))).const_mul _).restrict

/-- on a set where `σ = s`, the payoff is integrable and dominates `gT g s` when `g ≤ κ` -/
lemma at_level (hρ : 0 < m.ρ) (hδ : 0 < m.δ) (hS : IsSetting m P S) (Q : Fin 2 → ℝ)
    (x : ℝ) (hx : 0 ≤ x) (g : ℝ → Fin 2 → ℝ) (hg : Measurable fun q : ℝ × Fin 2 => g q.1 q.2)
    (K : ℝ) (hgb : ∀ y j, 0 ≤ y → |g y j| ≤ K * (1 + y)) (hgκ : ∀ y j, 0 ≤ y → g y j ≤ m.κ)
    (σ : Ω → WithTop ℝ≥0) (s : ℝ≥0) (B : Set Ω) (hB : MeasurableSet B)
    (hBσ : ∀ ω ∈ B, σ ω = (s : WithTop ℝ≥0)) :
    IntegrableOn (stopPayoff m S Q x σ) B P ∧
      ∫ ω in B, gT m (S := S) Q x g s ω ∂P ≤ ∫ ω in B, stopPayoff m S Q x σ ω ∂P := by
  haveI := hS.1
  have hPi : IntegrableOn (stopPayoff m S Q x σ) B P :=
    ((runInt_int m hρ hδ hS Q s x hx B).add (integrable_const _)).congr
      ((ae_restrict_iff' hB).2 (Eventually.of_forall fun ω hω =>
        (payoff_at m Q x σ ω s (hBσ ω hω)).symm))
  refine ⟨hPi, setIntegral_mono_on (gT_int m hρ hδ hS Q x hx g hg K hgb s B) hPi hB
    fun ω hω => ?_⟩
  rw [payoff_at m Q x σ ω s (hBσ ω hω)]
  unfold gT
  have h1 := hgκ _ (S.ε s ω) (Xbar_nonneg' m x hx s ω (S := S))
  have he := Real.exp_pos (-(m.ρ + m.δ) * (s : ℝ))
  nlinarith

/-- the one-step inequality on the grid -/
lemma step_ineq (hρ : 0 < m.ρ) (hδ : 0 < m.δ) (hS : IsSetting m P S) (Q : Fin 2 → ℝ)
    (n k : ℕ) (g g' : ℝ → Fin 2 → ℝ) (hg : Measurable fun q : ℝ × Fin 2 => g q.1 q.2)
    (hg' : Measurable fun q : ℝ × Fin 2 => g' q.1 q.2) (K : ℝ)
    (hgb : ∀ y j, 0 ≤ y → |g y j| ≤ K * (1 + y)) (hgb' : ∀ y j, 0 ≤ y → |g' y j| ≤ K * (1 + y))
    (hgk : ∀ y j, 0 ≤ y → g' y j ≤
      ∫ ω', ((∫ t in (0 : ℝ)..(((1 : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ), runCost m S Q y t ω')
        + Real.exp (-(m.ρ + m.δ) * (((1 : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ)) *
          g (Xbar m S y ((1 : ℝ≥0) / 2 ^ n) ω') (S.ε ((1 : ℝ≥0) / 2 ^ n) ω')) ∂(Pcond P S j))
    (x : ℝ) (hx : 0 ≤ x) (A : Set Ω) (hA : MeasurableSet[S.ℱ (gpt n k)] A) :
    ∫ ω in A, gT m (S := S) Q x g' (gpt n k) ω ∂P ≤ ∫ ω in A, gT m (S := S) Q x g (gpt n (k + 1)) ω ∂P := by
  have e : gpt n k = (k : ℝ≥0) / 2 ^ n := rfl
  rw [e] at hA ⊢
  haveI := hS.1
  have hR := reg_of m P S hS
  have hAm : MeasurableSet A := S.ℱ.le _ A hA
  have hos := one_step_main m hρ hδ hS Q k n ((1 : ℝ≥0) / 2 ^ n) x hx A hA g hg K hgb
  have hosi := one_step_int m hρ hδ hS Q k n ((1 : ℝ≥0) / 2 ^ n) x hx A hA g hg K hgb
  have hrun := (run_part m hρ hδ hS Q k n ((1 : ℝ≥0) / 2 ^ n) x hx A hA).1
  have hgs : ((k : ℝ≥0) / 2 ^ n + 1 / 2 ^ n : ℝ≥0) = gpt n (k + 1) := grid_succ k n
  rw [hgs] at hos hrun
  have hRk := runInt_int m hρ hδ hS Q (((k : ℝ≥0) / 2 ^ n)) x hx A
  have hGi : Integrable (fun ω => Real.exp (-(m.ρ + m.δ) * ((gpt n (k + 1) : ℝ≥0) : ℝ)) *
      g (Xbar m S x (gpt n (k + 1)) ω) (S.ε (gpt n (k + 1)) ω)) (P.restrict A) :=
    ((g_int m hR P x hx _ g hg K hgb (Xbar_int_of m P hR x hx _ _
      (Xbar_P_mean m hS x hx _))).const_mul _).restrict
  -- first: pointwise Bellman inequality
  have h1 : ∫ ω in A, gT m (S := S) Q x g' (((k : ℝ≥0) / 2 ^ n)) ω ∂P ≤
      ∫ ω in A, ((∫ t in (0 : ℝ)..((((k : ℝ≥0) / 2 ^ n) : ℝ≥0) : ℝ), runCost m S Q x t ω) +
        Real.exp (-(m.ρ + m.δ) * ((((k : ℝ≥0) / 2 ^ n) : ℝ≥0) : ℝ)) *
        ∫ ω', ((∫ t in (0 : ℝ)..(((1 : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ),
            runCost m S Q (Xbar m S x (((k : ℝ≥0) / 2 ^ n)) ω) t ω')
          + Real.exp (-(m.ρ + m.δ) * (((1 : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ)) *
            g (Xbar m S (Xbar m S x (((k : ℝ≥0) / 2 ^ n)) ω) ((1 : ℝ≥0) / 2 ^ n) ω')
              (S.ε ((1 : ℝ≥0) / 2 ^ n) ω'))
          ∂(Pcond P S (S.ε (((k : ℝ≥0) / 2 ^ n)) ω))) ∂P := by
    refine setIntegral_mono_on (gT_int m hρ hδ hS Q x hx g' hg' K hgb' _ A) (hRk.add hosi) hAm
      fun ω _ => ?_
    unfold gT
    have := hgk _ (S.ε (((k : ℝ≥0) / 2 ^ n)) ω) (Xbar_nonneg' m x hx ((k : ℝ≥0) / 2 ^ n) ω (S := S))
    have he := Real.exp_pos (-(m.ρ + m.δ) * ((((k : ℝ≥0) / 2 ^ n) : ℝ≥0) : ℝ))
    have := mul_le_mul_of_nonneg_left this he.le
    linarith
  refine h1.trans (le_of_eq ?_)
  rw [integral_add hRk hosi]
  erw [← hos]
  rw [← integral_add hRk (by exact hrun.add hGi)]
  refine setIntegral_congr_fun hAm fun ω _ => ?_
  unfold gT
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (runCost_ii m hR Q x ω 0 (((k : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ)) (runCost_ii m hR Q x ω (((k : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ) (gpt n (k + 1)))
  rw [← hadj]
  ring

end GridVerif3

section GridVerif3b
variable (m : Params) {P : Measure Ω} {S : Setting Ω}

/-- the one-step equality on the grid, where the Bellman equation holds along the path -/
lemma step_eq (hρ : 0 < m.ρ) (hδ : 0 < m.δ) (hS : IsSetting m P S) (Q : Fin 2 → ℝ)
    (n k : ℕ) (g g' : ℝ → Fin 2 → ℝ) (hg : Measurable fun q : ℝ × Fin 2 => g q.1 q.2)
    (hg' : Measurable fun q : ℝ × Fin 2 => g' q.1 q.2) (K : ℝ)
    (hgb : ∀ y j, 0 ≤ y → |g y j| ≤ K * (1 + y)) (hgb' : ∀ y j, 0 ≤ y → |g' y j| ≤ K * (1 + y))
    (x : ℝ) (hx : 0 ≤ x) (A : Set Ω) (hA : MeasurableSet[S.ℱ (gpt n k)] A)
    (hgk : ∀ ω ∈ A, g' (Xbar m S x (gpt n k) ω) (S.ε (gpt n k) ω) =
      ∫ ω', ((∫ t in (0 : ℝ)..(((1 : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ),
          runCost m S Q (Xbar m S x (gpt n k) ω) t ω')
        + Real.exp (-(m.ρ + m.δ) * (((1 : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ)) *
          g (Xbar m S (Xbar m S x (gpt n k) ω) ((1 : ℝ≥0) / 2 ^ n) ω')
            (S.ε ((1 : ℝ≥0) / 2 ^ n) ω')) ∂(Pcond P S (S.ε (gpt n k) ω))) :
    ∫ ω in A, gT m (S := S) Q x g' (gpt n k) ω ∂P = ∫ ω in A, gT m (S := S) Q x g (gpt n (k + 1)) ω ∂P := by
  have e : gpt n k = (k : ℝ≥0) / 2 ^ n := rfl
  rw [e] at hA hgk ⊢
  haveI := hS.1
  have hR := reg_of m P S hS
  have hAm : MeasurableSet A := S.ℱ.le _ A hA
  have hos := one_step_main m hρ hδ hS Q k n ((1 : ℝ≥0) / 2 ^ n) x hx A hA g hg K hgb
  have hosi := one_step_int m hρ hδ hS Q k n ((1 : ℝ≥0) / 2 ^ n) x hx A hA g hg K hgb
  have hrun := (run_part m hρ hδ hS Q k n ((1 : ℝ≥0) / 2 ^ n) x hx A hA).1
  have hgs : ((k : ℝ≥0) / 2 ^ n + 1 / 2 ^ n : ℝ≥0) = gpt n (k + 1) := grid_succ k n
  rw [hgs] at hos hrun
  have hRk := runInt_int m hρ hδ hS Q (((k : ℝ≥0) / 2 ^ n)) x hx A
  have hGi : Integrable (fun ω => Real.exp (-(m.ρ + m.δ) * ((gpt n (k + 1) : ℝ≥0) : ℝ)) *
      g (Xbar m S x (gpt n (k + 1)) ω) (S.ε (gpt n (k + 1)) ω)) (P.restrict A) :=
    ((g_int m hR P x hx _ g hg K hgb (Xbar_int_of m P hR x hx _ _
      (Xbar_P_mean m hS x hx _))).const_mul _).restrict
  -- first: pointwise Bellman inequality
  have h1 : ∫ ω in A, gT m (S := S) Q x g' (((k : ℝ≥0) / 2 ^ n)) ω ∂P =
      ∫ ω in A, ((∫ t in (0 : ℝ)..((((k : ℝ≥0) / 2 ^ n) : ℝ≥0) : ℝ), runCost m S Q x t ω) +
        Real.exp (-(m.ρ + m.δ) * ((((k : ℝ≥0) / 2 ^ n) : ℝ≥0) : ℝ)) *
        ∫ ω', ((∫ t in (0 : ℝ)..(((1 : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ),
            runCost m S Q (Xbar m S x (((k : ℝ≥0) / 2 ^ n)) ω) t ω')
          + Real.exp (-(m.ρ + m.δ) * (((1 : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ)) *
            g (Xbar m S (Xbar m S x (((k : ℝ≥0) / 2 ^ n)) ω) ((1 : ℝ≥0) / 2 ^ n) ω')
              (S.ε ((1 : ℝ≥0) / 2 ^ n) ω'))
          ∂(Pcond P S (S.ε (((k : ℝ≥0) / 2 ^ n)) ω))) ∂P := by
    refine setIntegral_congr_fun hAm fun ω hω => ?_
    unfold gT
    rw [hgk ω hω]
  refine h1.trans ?_
  rw [integral_add hRk hosi]
  erw [← hos]
  rw [← integral_add hRk (by exact hrun.add hGi)]
  refine setIntegral_congr_fun hAm fun ω _ => ?_
  unfold gT
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (runCost_ii m hR Q x ω 0 (((k : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ)) (runCost_ii m hR Q x ω (((k : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ) (gpt n (k + 1)))
  rw [← hadj]
  ring

end GridVerif3b

section GridVerif4
variable (m : Params) {P : Measure Ω} {S : Setting Ω}

lemma gpt_mono (n k : ℕ) : gpt n k ≤ gpt n (k + 1) := (gpt_le_iff k (k + 1) n).2 (Nat.le_succ k)

/-- backward induction on the grid -/
lemma grid_claim (hρ : 0 < m.ρ) (hδ : 0 < m.δ) (hS : IsSetting m P S) (Q : Fin 2 → ℝ)
    (n M : ℕ) (g : ℕ → ℝ → Fin 2 → ℝ)
    (hg : ∀ k, Measurable fun q : ℝ × Fin 2 => g k q.1 q.2) (K : ℝ)
    (hgb : ∀ k y j, 0 ≤ y → |g k y j| ≤ K * (1 + y))
    (hg0 : ∀ y j, 0 ≤ y → g 0 y j ≤ m.κ)
    (hgk : ∀ k y j, 0 ≤ y → g (k + 1) y j ≤ m.κ ∧ g (k + 1) y j ≤
      ∫ ω', ((∫ t in (0 : ℝ)..(((1 : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ), runCost m S Q y t ω')
        + Real.exp (-(m.ρ + m.δ) * (((1 : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ)) *
          g k (Xbar m S y ((1 : ℝ≥0) / 2 ^ n) ω') (S.ε ((1 : ℝ≥0) / 2 ^ n) ω')) ∂(Pcond P S j))
    (x : ℝ) (hx : 0 ≤ x) (σ : Ω → WithTop ℝ≥0) (hσ : IsStoppingTime S.ℱ σ)
    (hσg : ∀ ω, ∃ k ≤ M, σ ω = (gpt n k : WithTop ℝ≥0)) :
    ∀ d k, k + d = M → ∀ A : Set Ω, MeasurableSet[S.ℱ (gpt n k)] A →
      (∀ ω ∈ A, (gpt n k : WithTop ℝ≥0) ≤ σ ω) →
      IntegrableOn (stopPayoff m S Q x σ) A P ∧
        ∫ ω in A, gT m (S := S) Q x (g d) (gpt n k) ω ∂P ≤
          ∫ ω in A, stopPayoff m S Q x σ ω ∂P := by
  intro d
  induction d with
  | zero =>
    intro k hk A hA hAσ
    rw [add_zero] at hk
    subst hk
    have hAm : MeasurableSet A := S.ℱ.le _ A hA
    refine at_level m hρ hδ hS Q x hx (g 0) (hg 0) K (hgb 0) hg0 σ (gpt n k) A hAm
      fun ω hω => ?_
    obtain ⟨j, hj, hσj⟩ := hσg ω
    have hle := hAσ ω hω
    rw [hσj, WithTop.coe_le_coe, gpt_le_iff] at hle
    rw [hσj, le_antisymm hj hle]
  | succ d ih =>
    intro k hk A hA hAσ
    have hAm : MeasurableSet A := S.ℱ.le _ A hA
    have hk1 : (k + 1) + d = M := by omega
    have hA1m : MeasurableSet[S.ℱ (gpt n k)] (A ∩ {ω | σ ω = (gpt n k : WithTop ℝ≥0)}) :=
      hA.inter (hσ.measurableSet_eq _)
    have hA2m : MeasurableSet[S.ℱ (gpt n k)] (A ∩ {ω | σ ω ≤ (gpt n k : WithTop ℝ≥0)}ᶜ) :=
      hA.inter (hσ _).compl
    have hA2m' : MeasurableSet[S.ℱ (gpt n (k + 1))] (A ∩ {ω | σ ω ≤ (gpt n k : WithTop ℝ≥0)}ᶜ) :=
      S.ℱ.mono (gpt_mono n k) _ hA2m
    have hA2σ : ∀ ω ∈ A ∩ {ω | σ ω ≤ (gpt n k : WithTop ℝ≥0)}ᶜ,
        (gpt n (k + 1) : WithTop ℝ≥0) ≤ σ ω := by
      intro ω hω
      obtain ⟨j, hj, hσj⟩ := hσg ω
      have h2 : ¬ σ ω ≤ (gpt n k : WithTop ℝ≥0) := hω.2
      rw [hσj, WithTop.coe_le_coe, gpt_le_iff] at h2
      rw [hσj, WithTop.coe_le_coe, gpt_le_iff]
      omega
    obtain ⟨hP2, hI2⟩ := ih (k + 1) hk1 _ hA2m' hA2σ
    obtain ⟨hP1, hI1⟩ := at_level m hρ hδ hS Q x hx (g (d + 1)) (hg (d + 1)) K (hgb (d + 1))
      (fun y j hy => (hgk d y j hy).1) σ (gpt n k) _ (S.ℱ.le _ _ hA1m) fun ω hω => hω.2
    have hst := step_ineq m hρ hδ hS Q n k (g d) (g (d + 1)) (hg d) (hg (d + 1)) K (hgb d)
      (hgb (d + 1)) (fun y j hy => (hgk d y j hy).2) x hx _ hA2m
    have hU : A = (A ∩ {ω | σ ω = (gpt n k : WithTop ℝ≥0)}) ∪
        (A ∩ {ω | σ ω ≤ (gpt n k : WithTop ℝ≥0)}ᶜ) := by
      ext ω
      simp only [mem_union, mem_inter_iff, mem_setOf_eq, mem_compl_iff]
      constructor
      · intro hω
        by_cases he : σ ω = (gpt n k : WithTop ℝ≥0)
        · exact Or.inl ⟨hω, he⟩
        · refine Or.inr ⟨hω, fun hle => he (le_antisymm hle (hAσ ω hω))⟩
      · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h
    have hD : Disjoint (A ∩ {ω | σ ω = (gpt n k : WithTop ℝ≥0)})
        (A ∩ {ω | σ ω ≤ (gpt n k : WithTop ℝ≥0)}ᶜ) := by
      rw [Set.disjoint_left]
      rintro ω ⟨-, h1⟩ ⟨-, h2⟩
      exact h2 (le_of_eq h1)
    have hA2mm : MeasurableSet (A ∩ {ω | σ ω ≤ (gpt n k : WithTop ℝ≥0)}ᶜ) := S.ℱ.le _ _ hA2m
    rw [hU]
    refine ⟨hP1.union hP2, ?_⟩
    rw [setIntegral_union hD hA2mm
        (gT_int m hρ hδ hS Q x hx (g (d + 1)) (hg (d + 1)) K (hgb (d + 1)) _ _)
        (gT_int m hρ hδ hS Q x hx (g (d + 1)) (hg (d + 1)) K (hgb (d + 1)) _ _),
      setIntegral_union hD hA2mm hP1 hP2]
    exact add_le_add hI1 (hst.trans hI2)

end GridVerif4

section GridAttain
variable (m : Params) {P : Measure Ω} {S : Setting Ω}

lemma at_level_eq (hρ : 0 < m.ρ) (hδ : 0 < m.δ) (hS : IsSetting m P S) (Q : Fin 2 → ℝ)
    (x : ℝ) (hx : 0 ≤ x) (g : ℝ → Fin 2 → ℝ) (hg : Measurable fun q : ℝ × Fin 2 => g q.1 q.2)
    (K : ℝ) (hgb : ∀ y j, 0 ≤ y → |g y j| ≤ K * (1 + y))
    (σ : Ω → WithTop ℝ≥0) (s : ℝ≥0) (B : Set Ω) (hB : MeasurableSet B)
    (hBσ : ∀ ω ∈ B, σ ω = (s : WithTop ℝ≥0) ∧ g (Xbar m S x s ω) (S.ε s ω) = m.κ) :
    IntegrableOn (stopPayoff m S Q x σ) B P ∧
      ∫ ω in B, gT m (S := S) Q x g s ω ∂P = ∫ ω in B, stopPayoff m S Q x σ ω ∂P := by
  haveI := hS.1
  have hPi : IntegrableOn (stopPayoff m S Q x σ) B P :=
    ((runInt_int m hρ hδ hS Q s x hx B).add (integrable_const _)).congr
      ((ae_restrict_iff' hB).2 (Eventually.of_forall fun ω hω =>
        (payoff_at m Q x σ ω s (hBσ ω hω).1).symm))
  refine ⟨hPi, setIntegral_congr_fun hB fun ω hω => ?_⟩
  rw [payoff_at m Q x σ ω s (hBσ ω hω).1]
  unfold gT
  rw [(hBσ ω hω).2]
  ring

lemma grid_claim_eq (hρ : 0 < m.ρ) (hδ : 0 < m.δ) (hS : IsSetting m P S) (Q : Fin 2 → ℝ)
    (n M : ℕ) (g : ℕ → ℝ → Fin 2 → ℝ)
    (hg : ∀ k, Measurable fun q : ℝ × Fin 2 => g k q.1 q.2) (K : ℝ)
    (hgb : ∀ k y j, 0 ≤ y → |g k y j| ≤ K * (1 + y))
    (hgk : ∀ k y j, 0 ≤ y → g (k + 1) y j < m.κ → g (k + 1) y j =
      ∫ ω', ((∫ t in (0 : ℝ)..(((1 : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ), runCost m S Q y t ω')
        + Real.exp (-(m.ρ + m.δ) * (((1 : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ)) *
          g k (Xbar m S y ((1 : ℝ≥0) / 2 ^ n) ω') (S.ε ((1 : ℝ≥0) / 2 ^ n) ω')) ∂(Pcond P S j))
    (x : ℝ) (hx : 0 ≤ x) (σ : Ω → WithTop ℝ≥0) (hσ : IsStoppingTime S.ℱ σ)
    (hσg : ∀ ω, ∃ k ≤ M, σ ω = (gpt n k : WithTop ℝ≥0) ∧
      g (M - k) (Xbar m S x (gpt n k) ω) (S.ε (gpt n k) ω) = m.κ ∧
      ∀ l < k, g (M - l) (Xbar m S x (gpt n l) ω) (S.ε (gpt n l) ω) < m.κ) :
    ∀ d k, k + d = M → ∀ A : Set Ω, MeasurableSet[S.ℱ (gpt n k)] A →
      (∀ ω ∈ A, (gpt n k : WithTop ℝ≥0) ≤ σ ω) →
      IntegrableOn (stopPayoff m S Q x σ) A P ∧
        ∫ ω in A, gT m (S := S) Q x (g d) (gpt n k) ω ∂P =
          ∫ ω in A, stopPayoff m S Q x σ ω ∂P := by
  intro d
  induction d with
  | zero =>
    intro k hk A hA hAσ
    rw [add_zero] at hk
    subst hk
    have hAm : MeasurableSet A := S.ℱ.le _ A hA
    refine at_level_eq m hρ hδ hS Q x hx (g 0) (hg 0) K (hgb 0) σ (gpt n k) A hAm
      fun ω hω => ?_
    obtain ⟨j, hj, hσj, hgj, -⟩ := hσg ω
    have hle := hAσ ω hω
    rw [hσj, WithTop.coe_le_coe, gpt_le_iff] at hle
    have hjk : j = k := le_antisymm hj hle
    subst hjk
    rw [Nat.sub_self] at hgj
    exact ⟨hσj, hgj⟩
  | succ d ih =>
    intro k hk A hA hAσ
    have hAm : MeasurableSet A := S.ℱ.le _ A hA
    have hk1 : (k + 1) + d = M := by omega
    have hMk : M - k = d + 1 := by omega
    have hA1m : MeasurableSet[S.ℱ (gpt n k)] (A ∩ {ω | σ ω = (gpt n k : WithTop ℝ≥0)}) :=
      hA.inter (hσ.measurableSet_eq _)
    have hA2m : MeasurableSet[S.ℱ (gpt n k)] (A ∩ {ω | σ ω ≤ (gpt n k : WithTop ℝ≥0)}ᶜ) :=
      hA.inter (hσ _).compl
    have hA2m' : MeasurableSet[S.ℱ (gpt n (k + 1))] (A ∩ {ω | σ ω ≤ (gpt n k : WithTop ℝ≥0)}ᶜ) :=
      S.ℱ.mono (gpt_mono n k) _ hA2m
    have hA2σ : ∀ ω ∈ A ∩ {ω | σ ω ≤ (gpt n k : WithTop ℝ≥0)}ᶜ,
        (gpt n (k + 1) : WithTop ℝ≥0) ≤ σ ω ∧
          g (d + 1) (Xbar m S x (gpt n k) ω) (S.ε (gpt n k) ω) < m.κ := by
      intro ω hω
      obtain ⟨j, hj, hσj, -, hlt⟩ := hσg ω
      have h2 : ¬ σ ω ≤ (gpt n k : WithTop ℝ≥0) := hω.2
      rw [hσj, WithTop.coe_le_coe, gpt_le_iff] at h2
      refine ⟨?_, ?_⟩
      · rw [hσj, WithTop.coe_le_coe, gpt_le_iff]; omega
      · have := hlt k (by omega)
        rwa [hMk] at this
    obtain ⟨hP2, hI2⟩ := ih (k + 1) hk1 _ hA2m' fun ω hω => (hA2σ ω hω).1
    obtain ⟨hP1, hI1⟩ := at_level_eq m hρ hδ hS Q x hx (g (d + 1)) (hg (d + 1)) K (hgb (d + 1))
      σ (gpt n k) _ (S.ℱ.le _ _ hA1m) fun ω hω => by
        refine ⟨hω.2, ?_⟩
        obtain ⟨j, hj, hσj, hgj, -⟩ := hσg ω
        have h1 : σ ω = (gpt n k : WithTop ℝ≥0) := hω.2
        rw [hσj, WithTop.coe_inj] at h1
        have hjk : j = k := by
          have := (gpt_le_iff j k n).1 h1.le
          have := (gpt_le_iff k j n).1 h1.ge
          omega
        subst hjk
        rwa [hMk] at hgj
    have hst := step_eq m hρ hδ hS Q n k (g d) (g (d + 1)) (hg d) (hg (d + 1)) K (hgb d)
      (hgb (d + 1)) x hx _ hA2m fun ω hω =>
        hgk d _ _ (Xbar_nonneg' m x hx _ ω (S := S)) (hA2σ ω hω).2
    have hU : A = (A ∩ {ω | σ ω = (gpt n k : WithTop ℝ≥0)}) ∪
        (A ∩ {ω | σ ω ≤ (gpt n k : WithTop ℝ≥0)}ᶜ) := by
      ext ω
      simp only [mem_union, mem_inter_iff, mem_setOf_eq, mem_compl_iff]
      constructor
      · intro hω
        by_cases he : σ ω = (gpt n k : WithTop ℝ≥0)
        · exact Or.inl ⟨hω, he⟩
        · refine Or.inr ⟨hω, fun hle => he (le_antisymm hle (hAσ ω hω))⟩
      · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h
    have hD : Disjoint (A ∩ {ω | σ ω = (gpt n k : WithTop ℝ≥0)})
        (A ∩ {ω | σ ω ≤ (gpt n k : WithTop ℝ≥0)}ᶜ) := by
      rw [Set.disjoint_left]
      rintro ω ⟨-, h1⟩ ⟨-, h2⟩
      exact h2 (le_of_eq h1)
    have hA2mm : MeasurableSet (A ∩ {ω | σ ω ≤ (gpt n k : WithTop ℝ≥0)}ᶜ) := S.ℱ.le _ _ hA2m
    rw [hU]
    refine ⟨hP1.union hP2, ?_⟩
    rw [setIntegral_union hD hA2mm
        (gT_int m hρ hδ hS Q x hx (g (d + 1)) (hg (d + 1)) K (hgb (d + 1)) _ _)
        (gT_int m hρ hδ hS Q x hx (g (d + 1)) (hg (d + 1)) K (hgb (d + 1)) _ _),
      setIntegral_union hD hA2mm hP1 hP2, hI1, hst, hI2]

theorem grid_attain_main (hρ : 0 < m.ρ) (hδ : 0 < m.δ) (hS : IsSetting m P S) (Q : Fin 2 → ℝ)
    (n M : ℕ) (g : ℕ → ℝ → Fin 2 → ℝ)
    (hg : ∀ k, Measurable fun q : ℝ × Fin 2 => g k q.1 q.2) (K : ℝ)
    (hgb : ∀ k y j, 0 ≤ y → |g k y j| ≤ K * (1 + y))
    (hgk : ∀ k y j, 0 ≤ y → g (k + 1) y j < m.κ → g (k + 1) y j =
      ∫ ω', ((∫ t in (0 : ℝ)..(((1 : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ), runCost m S Q y t ω')
        + Real.exp (-(m.ρ + m.δ) * (((1 : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ)) *
          g k (Xbar m S y ((1 : ℝ≥0) / 2 ^ n) ω') (S.ε ((1 : ℝ≥0) / 2 ^ n) ω')) ∂(Pcond P S j))
    (x : ℝ) (hx : 0 ≤ x) (σ : Ω → WithTop ℝ≥0) (hσ : IsStoppingTime S.ℱ σ)
    (hσg : ∀ ω, ∃ k ≤ M, σ ω = (((k : ℝ≥0) / 2 ^ n : ℝ≥0) : WithTop ℝ≥0) ∧
      g (M - k) (Xbar m S x ((k : ℝ≥0) / 2 ^ n) ω) (S.ε ((k : ℝ≥0) / 2 ^ n) ω) = m.κ ∧
      ∀ l < k, g (M - l) (Xbar m S x ((l : ℝ≥0) / 2 ^ n) ω) (S.ε ((l : ℝ≥0) / 2 ^ n) ω) < m.κ)
    (i : Fin 2) :
    Integrable (stopPayoff m S Q x σ) (Pcond P S i) ∧
      g M x i = ∫ ω, stopPayoff m S Q x σ ω ∂(Pcond P S i) := by
  haveI := hS.1
  have hR := reg_of m P S hS
  have h0 : gpt n 0 = 0 := by simp [gpt]
  have hEm0 : MeasurableSet[S.ℱ (gpt n 0)] (S.ε 0 ⁻¹' {i}) := by
    rw [h0]; exact hR.adapt 0 (measurableSet_singleton i)
  have hEm : MeasurableSet (S.ε 0 ⁻¹' {i}) := S.ℱ.le _ _ hEm0
  obtain ⟨hPi, hle⟩ := grid_claim_eq m hρ hδ hS Q n M g hg K hgb hgk x hx σ hσ hσg M 0
    (by simp) _ hEm0 (fun ω _ => by rw [h0]; exact bot_le)
  have hT : ∫ ω in S.ε 0 ⁻¹' {i}, gT m (S := S) Q x (g M) (gpt n 0) ω ∂P =
      ∫ ω in S.ε 0 ⁻¹' {i}, g M x i ∂P := by
    refine setIntegral_congr_fun hEm fun ω hω => ?_
    have hM : S.M 0 ω = 0 := hS.2.2.2.2.2.2.2.2.2 ω
    have hX : Xbar m S x 0 ω = x := by simp [Xbar, sigSqInt, hM]
    have hε : S.ε 0 ω = i := hω
    unfold gT
    rw [h0, hX, hε]
    simp
  rw [hT, setIntegral_const, smul_eq_mul] at hle
  have hPE : 0 < P (S.ε 0 ⁻¹' {i}) := hS.2.2.2.2.1 i
  have hPE' : 0 < P.real (S.ε 0 ⁻¹' {i}) :=
    ENNReal.toReal_pos hPE.ne' (measure_ne_top _ _)
  unfold Pcond ProbabilityTheory.cond
  refine ⟨hPi.smul_measure (ENNReal.inv_ne_top.2 hPE.ne'), ?_⟩
  rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, ← hle]
  have : (P (S.ε 0 ⁻¹' {i})).toReal = P.real (S.ε 0 ⁻¹' {i}) := rfl
  rw [this]
  field_simp

end GridAttain
end MFIrrevOS

open MFIrrev.Equilibrium in
theorem solution (m : Params) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (S : Setting Ω) (hρ : 0 < m.ρ) (hδ : 0 < m.δ) (hS : IsSetting m P S) (Q : Fin 2 → ℝ)
    (n M : ℕ) (g : ℕ → ℝ → Fin 2 → ℝ)
    (hg : ∀ k, Measurable fun q : ℝ × Fin 2 => g k q.1 q.2) (K : ℝ)
    (hgb : ∀ k y j, 0 ≤ y → |g k y j| ≤ K * (1 + y))
    (hgk : ∀ k y j, 0 ≤ y → g (k + 1) y j < m.κ → g (k + 1) y j =
      ∫ ω', ((∫ t in (0 : ℝ)..(((1 : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ), runCost m S Q y t ω')
        + Real.exp (-(m.ρ + m.δ) * (((1 : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ)) *
          g k (Xbar m S y ((1 : ℝ≥0) / 2 ^ n) ω') (S.ε ((1 : ℝ≥0) / 2 ^ n) ω')) ∂(Pcond P S j))
    (x : ℝ) (hx : 0 ≤ x) (σ : Ω → WithTop ℝ≥0) (hσ : IsStoppingTime S.ℱ σ)
    (hσg : ∀ ω, ∃ k ≤ M, σ ω = (((k : ℝ≥0) / 2 ^ n : ℝ≥0) : WithTop ℝ≥0) ∧
      g (M - k) (Xbar m S x ((k : ℝ≥0) / 2 ^ n) ω) (S.ε ((k : ℝ≥0) / 2 ^ n) ω) = m.κ ∧
      ∀ l < k, g (M - l) (Xbar m S x ((l : ℝ≥0) / 2 ^ n) ω) (S.ε ((l : ℝ≥0) / 2 ^ n) ω) < m.κ)
    (i : Fin 2) :
    Integrable (stopPayoff m S Q x σ) (Pcond P S i) ∧
      g M x i = ∫ ω, stopPayoff m S Q x σ ω ∂(Pcond P S i) :=
  MFIrrevOS.grid_attain_main m hρ hδ hS Q n M g hg K hgb hgk x hx σ hσ hσg i
