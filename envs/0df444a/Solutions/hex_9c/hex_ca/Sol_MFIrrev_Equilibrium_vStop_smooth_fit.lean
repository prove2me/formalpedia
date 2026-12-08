-- Prove2me | solution 1 for MFIrrev.Equilibrium.vStop_smooth_fit
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T18:17:37.133738+00:00
-- url     : https://prove2.me/submissions/be1da193-10de-4ac2-ada5-4a2534dcd786
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_91.hex_99.Def_MFIrrev_Equilibrium_StoppingProblem
import Theorems.hex_e4.hex_05.Thm_MFIrrev_Equilibrium_ito_exponential_le_one
import Theorems.hex_e1.hex_76.Thm_MFIrrev_Equilibrium_hitTime_optimal
import Theorems.hex_5a.hex_31.Thm_MFIrrev_Equilibrium_vStop_continuation_ode
import Theorems.hex_ed.hex_21.Thm_MFIrrev_Equilibrium_vStop_antitone
import Theorems.hex_b4.hex_f5.Thm_MFIrrev_Equilibrium_Xbar_immediate_dip

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BoundedContinuousFunction

namespace MFIrrevTC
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

section TC
variable (m : Params) {P : Measure Ω} {S : Setting Ω}

lemma exp_int (r : ℝ) (hr : r ≠ 0) (h : ℝ) :
    ∫ t in (0 : ℝ)..h, Real.exp (-r * t) = (1 - Real.exp (-r * h)) / r := by
  have := intervalIntegral.integral_comp_mul_left (a := 0) (b := h) Real.exp (c := -r) (neg_ne_zero.2 hr)
  rw [this, integral_exp, mul_zero, Real.exp_zero, smul_eq_mul]
  field_simp
  ring

/-- the running cost is affine in `(η, x)` -/
lemma runCost_aff (Q1 Q2 Q3 : Fin 2 → ℝ) (a b : ℝ)
    (he : ∀ k, eta m Q3 k = a * eta m Q1 k + b * eta m Q2 k) (x1 x2 : ℝ) (t : ℝ) (ω : Ω) :
    runCost m S Q3 (a * x1 + b * x2) t ω = a * runCost m S Q1 x1 t ω + b * runCost m S Q2 x2 t ω := by
  unfold runCost Xbar
  rw [he]
  ring

lemma runCost_intOn (hR : Reg S) (hρδ : 0 < m.ρ + m.δ) (Q : Fin 2 → ℝ) (x : ℝ) (hx : 0 ≤ x)
    (ω : Ω) (hZ : Zl m (S := S) x ω < ⊤) :
    IntegrableOn (fun t => runCost m S Q x t ω) (Ioi 0) := by
  rw [runCost_eq]
  exact (hEf_int m hR hρδ Q ω).sub ((gD_int m hR x hx ω hZ).const_mul _)

lemma payoff_aff (hR : Reg S) (hρδ : 0 < m.ρ + m.δ) (Q1 Q2 Q3 : Fin 2 → ℝ) (a b : ℝ)
    (hab : a + b = 1) (he : ∀ k, eta m Q3 k = a * eta m Q1 k + b * eta m Q2 k)
    (x1 x2 : ℝ) (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) (τ : Ω → WithTop ℝ≥0) (ω : Ω)
    (hZ1 : Zl m (S := S) x1 ω < ⊤) (hZ2 : Zl m (S := S) x2 ω < ⊤) :
    stopPayoff m S Q3 (a * x1 + b * x2) τ ω =
      a * stopPayoff m S Q1 x1 τ ω + b * stopPayoff m S Q2 x2 τ ω := by
  have hr : (fun t => runCost m S Q3 (a * x1 + b * x2) t ω) =
      fun t => a * runCost m S Q1 x1 t ω + b * runCost m S Q2 x2 t ω :=
    funext fun t => runCost_aff m Q1 Q2 Q3 a b he x1 x2 t ω
  unfold stopPayoff
  cases hτ : τ ω using WithTop.recTopCoe with
  | top =>
    simp only
    rw [hr, integral_add ((runCost_intOn m hR hρδ Q1 x1 hx1 ω hZ1).const_mul a)
      ((runCost_intOn m hR hρδ Q2 x2 hx2 ω hZ2).const_mul b), integral_const_mul,
      integral_const_mul]
  | coe s =>
    simp only
    rw [hr, intervalIntegral.integral_add ((runCost_ii m hR Q1 x1 ω 0 s).const_mul a)
      ((runCost_ii m hR Q2 x2 ω 0 s).const_mul b), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    linear_combination (-(m.κ * Real.exp (-(m.ρ + m.δ) * (s : ℝ)))) * hab

/-- joint concavity of the stopping value in `(η, x)` -/
lemma vStop_conc (hS : IsSetting m P S) (hρ : 0 < m.ρ) (hδ : 0 < m.δ) (hc : 0 < m.c)
    (hκ : 0 < m.κ) (hφ : ∀ j, 0 < m.φ j) (hζ : ∀ j, 0 < m.ζ j)
    (hA21 : 2 * max (m.σ 0 ^ 2) (m.σ 1 ^ 2) < m.ρ)
    (Q1 Q2 Q3 : Fin 2 → ℝ) (hQ1 : ∀ j, 0 < Q1 j) (hQ2 : ∀ j, 0 < Q2 j) (hQ3 : ∀ j, 0 < Q3 j)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (he : ∀ k, eta m Q3 k = a * eta m Q1 k + b * eta m Q2 k)
    (x1 x2 : ℝ) (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) (j : Fin 2) :
    a * vStop m P S Q1 x1 j + b * vStop m P S Q2 x2 j ≤ vStop m P S Q3 (a * x1 + b * x2) j := by
  have hR := reg_of m P S hS
  haveI := pcond_prob m hS j
  have hρδ : 0 < m.ρ + m.δ := by linarith
  haveI : Nonempty {τ : Ω → WithTop ℝ≥0 // IsStoppingTime S.ℱ τ} :=
    ⟨⟨fun _ => ((0 : ℝ≥0) : WithTop ℝ≥0), isStoppingTime_const S.ℱ _⟩⟩
  have hbdd : ∀ Q : Fin 2 → ℝ, (∀ j, 0 < Q j) → ∀ x : ℝ, 0 ≤ x →
      BddBelow (Set.range fun τ : {τ : Ω → WithTop ℝ≥0 // IsStoppingTime S.ℱ τ} =>
        ∫ ω, stopPayoff m S Q x τ.1 ω ∂(Pcond P S j)) := fun Q hQ x hx =>
    ⟨_, by rintro _ ⟨τ, rfl⟩; exact payoff_int_ge m hS hρ hδ hc hκ hφ hζ hA21 Q hQ x hx j τ.1⟩
  unfold vStop
  refine le_ciInf fun τ => ?_
  have h1 := ciInf_le (hbdd Q1 hQ1 x1 hx1) τ
  have h2 := ciInf_le (hbdd Q2 hQ2 x2 hx2) τ
  have i1 := payoff_int m hS hρ hδ hc hκ hφ hζ hA21 Q1 hQ1 x1 hx1 j τ.1 τ.2
  have i2 := payoff_int m hS hρ hδ hc hκ hφ hζ hA21 Q2 hQ2 x2 hx2 j τ.1 τ.2
  obtain ⟨z1, -⟩ := Zl_ae m hS hρ hδ hA21 x1 hx1 j
  obtain ⟨z2, -⟩ := Zl_ae m hS hρ hδ hA21 x2 hx2 j
  have heq : ∫ ω, stopPayoff m S Q3 (a * x1 + b * x2) τ.1 ω ∂(Pcond P S j) =
      a * ∫ ω, stopPayoff m S Q1 x1 τ.1 ω ∂(Pcond P S j) +
        b * ∫ ω, stopPayoff m S Q2 x2 τ.1 ω ∂(Pcond P S j) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (i1.const_mul a) (i2.const_mul b)]
    apply integral_congr_ae
    filter_upwards [z1, z2] with ω w1 w2
    exact payoff_aff m hR hρδ Q1 Q2 Q3 a b hab he x1 x2 hx1 hx2 τ.1 ω w1 w2
  rw [heq]
  have := mul_le_mul_of_nonneg_left h1 ha
  have := mul_le_mul_of_nonneg_left h2 hb
  linarith

lemma payoff_zero_ge (hR : Reg S) (hρδ : 0 < m.ρ + m.δ) (Q : Fin 2 → ℝ)
    (hη : ∀ j, (m.ρ + m.δ) * m.κ ≤ eta m Q j) (τ : Ω → WithTop ℝ≥0) (ω : Ω) :
    m.κ ≤ stopPayoff m S Q 0 τ ω := by
  have hr : ∀ t, (m.ρ + m.δ) * m.κ * Real.exp (-(m.ρ + m.δ) * t) ≤ runCost m S Q 0 t ω := by
    intro t
    unfold runCost Xbar
    simp only [zero_mul, mul_zero, sub_zero]
    have := mul_le_mul_of_nonneg_left (hη (S.ε t.toNNReal ω)) (Real.exp_pos (-(m.ρ + m.δ) * t)).le
    linarith
  have hZ : Zl m (S := S) 0 ω < ⊤ := by
    have : Zl m (S := S) 0 ω = 0 := by simp [Zl, gD, Xbar]
    rw [this]; exact ENNReal.zero_lt_top
  have hgi : IntegrableOn (fun t : ℝ => (m.ρ + m.δ) * m.κ * Real.exp (-(m.ρ + m.δ) * t)) (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 hρδ).const_mul _
  unfold stopPayoff
  cases hτ : τ ω using WithTop.recTopCoe with
  | top =>
    simp only
    have hv : ∫ t in Ioi (0 : ℝ), (m.ρ + m.δ) * m.κ * Real.exp (-(m.ρ + m.δ) * t) = m.κ := by
      rw [integral_const_mul, integral_exp_mul_Ioi (by linarith) 0]
      simp only [mul_zero, Real.exp_zero]
      field_simp
    calc m.κ = _ := hv.symm
      _ ≤ _ := integral_mono hgi (runCost_intOn m hR hρδ Q 0 le_rfl ω hZ) hr
  | coe s =>
    simp only
    have hs : (0 : ℝ) ≤ s := s.2
    have hv : ∫ t in (0 : ℝ)..s, (m.ρ + m.δ) * m.κ * Real.exp (-(m.ρ + m.δ) * t) =
        m.κ * (1 - Real.exp (-(m.ρ + m.δ) * s)) := by
      rw [intervalIntegral.integral_const_mul, exp_int _ hρδ.ne']
      field_simp
    have hle := intervalIntegral.integral_mono_on hs ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs).2 (hgi.mono_set Ioc_subset_Ioi_self))
      (runCost_ii m hR Q 0 ω 0 s) fun t _ => hr t
    rw [hv] at hle
    linarith

lemma vStop_zero_ge (hS : IsSetting m P S) (hρ : 0 < m.ρ) (hδ : 0 < m.δ) (hc : 0 < m.c)
    (hκ : 0 < m.κ) (hφ : ∀ j, 0 < m.φ j) (hζ : ∀ j, 0 < m.ζ j)
    (hA21 : 2 * max (m.σ 0 ^ 2) (m.σ 1 ^ 2) < m.ρ)
    (hpin : ∀ j, (m.ρ + m.δ) * m.κ < m.φ j)
    (Q : Fin 2 → ℝ) (hQ : ∀ j, 0 < Q j) (j : Fin 2) : m.κ ≤ vStop m P S Q 0 j := by
  have hR := reg_of m P S hS
  haveI := pcond_prob m hS j
  have hρδ : 0 < m.ρ + m.δ := by linarith
  haveI : Nonempty {τ : Ω → WithTop ℝ≥0 // IsStoppingTime S.ℱ τ} :=
    ⟨⟨fun _ => ((0 : ℝ≥0) : WithTop ℝ≥0), isStoppingTime_const S.ℱ _⟩⟩
  have hη : ∀ k, (m.ρ + m.δ) * m.κ ≤ eta m Q k := fun k => by
    have : 0 < m.ζ k * Q k ^ (-m.α) := mul_pos (hζ k) (Real.rpow_pos_of_pos (hQ k) _)
    unfold eta; linarith [hpin k]
  unfold vStop
  refine le_ciInf fun τ => ?_
  have hi := payoff_int m hS hρ hδ hc hκ hφ hζ hA21 Q hQ 0 le_rfl j τ.1 τ.2
  calc m.κ = ∫ _ω, m.κ ∂(Pcond P S j) := by simp
    _ ≤ _ := integral_mono (integrable_const _) hi fun ω => payoff_zero_ge m hR hρδ Q hη τ.1 ω

end TC

section SF
variable (m : Params) {P : Measure Ω} {S : Setting Ω}

lemma Xbar_scale (y : ℝ) (t : ℝ≥0) (ω : Ω) : Xbar m S y t ω = y * Xbar m S 1 t ω := by
  unfold Xbar; ring

lemma gD_scale (y t : ℝ) (ω : Ω) : gD m (S := S) y t ω = y * gD m (S := S) 1 t ω := by
  unfold gD; rw [Xbar_scale]; ring

lemma gD_zero (t : ℝ) (ω : Ω) : gD m (S := S) 0 t ω = 0 := by
  rw [gD_scale]; ring

lemma Zl_scale (hR : Reg S) (y : ℝ) (hy : 0 ≤ y) (ω : Ω) :
    Zl m (S := S) y ω = ENNReal.ofReal y * Zl m (S := S) 1 ω := by
  unfold Zl
  simp_rw [gD_scale m y, ENNReal.ofReal_mul hy]
  rw [lintegral_const_mul]
  exact ((gD_cont m hR 1 ω).measurable).ennreal_ofReal

lemma hit_le (a : Fin 2 → ℝ) (x : ℝ) (ω : Ω) (s : ℝ≥0) (h : Xbar m S x s ω ≤ a (S.ε s ω)) :
    hitTime m S a x ω ≤ (s : WithTop ℝ≥0) := by
  unfold hitTime
  exact iInf₂_le s h

/-- after an immediate dip, the hitting time from just above the boundary is small -/
lemma hit_small (hR : Reg S) (a : Fin 2 → ℝ) (j : Fin 2) (haj : 0 < a j) (ω : Ω)
    (h0 : S.ε 0 ω = j) (hdip : ∀ h : ℝ≥0, 0 < h → ∃ s : ℝ≥0, s < h ∧ Xbar m S 1 s ω < 1)
    (h : ℝ≥0) (hh : 0 < h) :
    ∃ s : ℝ≥0, s ≤ h ∧ ∀ᶠ y in 𝓝[>] (a j), hitTime m S a y ω ≤ (s : WithTop ℝ≥0) := by
  obtain ⟨h1, h1p, hc⟩ := hR.rc ω 0
  obtain ⟨s, hs, hX⟩ := hdip (min h h1) (lt_min hh h1p)
  have hX0 : 0 < Xbar m S 1 s ω := by unfold Xbar; positivity
  have hε : S.ε s ω = j := by
    rw [hc s (by simp) (by rw [zero_add]; exact hs.trans_le (min_le_right _ _)), h0]
  have hlt : a j < a j / Xbar m S 1 s ω := by
    rw [lt_div_iff₀ hX0]; nlinarith
  refine ⟨s, hs.le.trans (min_le_left _ _), ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hlt] with y hy
  apply hit_le
  rw [Xbar_scale, hε]
  have := hy.2
  rw [lt_div_iff₀ hX0] at this
  linarith

/-- the gain of starting at `0` instead of `y` along a fixed stopping rule -/
noncomputable def Gt (τ : Ω → WithTop ℝ≥0) (ω : Ω) : ℝ :=
  match τ ω with
  | ⊤ => ∫ t in Ioi (0 : ℝ), gD m (S := S) 1 t ω
  | (s : ℝ≥0) => ∫ t in (0 : ℝ)..(s : ℝ), gD m (S := S) 1 t ω

lemma Dp_eq (hR : Reg S) (hρδ : 0 < m.ρ + m.δ) (Q : Fin 2 → ℝ) (y : ℝ) (hy : 0 ≤ y)
    (τ : Ω → WithTop ℝ≥0) (ω : Ω) (hZ : Zl m (S := S) 1 ω < ⊤) :
    stopPayoff m S Q 0 τ ω - stopPayoff m S Q y τ ω = 2 * m.c * y * Gt m (S := S) τ ω := by
  have hd : ∀ t, runCost m S Q 0 t ω - runCost m S Q y t ω = 2 * m.c * y * gD m (S := S) 1 t ω := by
    intro t
    have h0 := congrFun (runCost_eq m (S := S) Q 0 ω) t
    have h1 := congrFun (runCost_eq m (S := S) Q y ω) t
    rw [h0, h1, gD_zero, gD_scale m y]; ring
  have hZy : Zl m (S := S) y ω < ⊤ := by
    rw [Zl_scale m hR y hy]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hZ
  have hZ0 : Zl m (S := S) 0 ω < ⊤ := by
    rw [Zl_scale m hR 0 le_rfl, ENNReal.ofReal_zero, zero_mul]; exact ENNReal.zero_lt_top
  unfold stopPayoff Gt
  cases hτ : τ ω using WithTop.recTopCoe with
  | top =>
    simp only
    rw [← integral_sub (runCost_intOn m hR hρδ Q 0 le_rfl ω hZ0)
      (runCost_intOn m hR hρδ Q y hy ω hZy)]
    simp_rw [hd]
    rw [integral_const_mul]
  | coe s =>
    simp only
    have : ((∫ t in (0 : ℝ)..(s : ℝ), runCost m S Q 0 t ω) + m.κ * Real.exp (-(m.ρ + m.δ) * (s : ℝ)))
        - ((∫ t in (0 : ℝ)..(s : ℝ), runCost m S Q y t ω) + m.κ * Real.exp (-(m.ρ + m.δ) * (s : ℝ)))
        = (∫ t in (0 : ℝ)..(s : ℝ), runCost m S Q 0 t ω) - ∫ t in (0 : ℝ)..(s : ℝ), runCost m S Q y t ω := by
      ring
    rw [this, ← intervalIntegral.integral_sub (runCost_ii m hR Q 0 ω 0 s) (runCost_ii m hR Q y ω 0 s)]
    simp_rw [hd]
    rw [intervalIntegral.integral_const_mul]

lemma Gt_nonneg (hR : Reg S) (τ : Ω → WithTop ℝ≥0) (ω : Ω) : 0 ≤ Gt m (S := S) τ ω := by
  unfold Gt
  cases hτ : τ ω using WithTop.recTopCoe with
  | top => simp only; exact setIntegral_nonneg measurableSet_Ioi fun t _ => gD_nonneg m 1 zero_le_one t ω
  | coe s =>
    simp only
    exact intervalIntegral.integral_nonneg (NNReal.coe_nonneg s)
      fun t _ => gD_nonneg m 1 zero_le_one t ω

lemma Gt_le (hR : Reg S) (τ : Ω → WithTop ℝ≥0) (ω : Ω) (hZ : Zl m (S := S) 1 ω < ⊤) :
    Gt m (S := S) τ ω ≤ (Zl m (S := S) 1 ω).toReal := by
  have hint := gD_int m hR 1 zero_le_one ω hZ
  have hZe : (Zl m (S := S) 1 ω).toReal = ∫ t in Ioi (0 : ℝ), gD m (S := S) 1 t ω := by
    unfold Zl
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun t => gD_nonneg m 1 zero_le_one t ω)
      (gD_cont m hR 1 ω).aestronglyMeasurable]
  rw [hZe]
  unfold Gt
  cases hτ : τ ω using WithTop.recTopCoe with
  | top => simp only; exact le_rfl
  | coe s =>
    simp only
    rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg s)]
    exact setIntegral_mono_set hint
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ => gD_nonneg m 1 zero_le_one t ω)
      (Eventually.of_forall Ioc_subset_Ioi_self)

lemma Gt_small (hR : Reg S) (ω : Ω) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (τ : Ω → WithTop ℝ≥0) (s : ℝ≥0), τ ω = (s : WithTop ℝ≥0) → (s : ℝ) ≤ 1 →
      Gt m (S := S) τ ω ≤ K * s := by
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (gD_cont m hR 1 ω).continuousOn
  refine ⟨max K 0, le_max_right _ _, fun τ s hτ hs1 => ?_⟩
  unfold Gt
  rw [hτ]
  simp only
  have hs0 : (0 : ℝ) ≤ s := NNReal.coe_nonneg s
  calc (∫ t in (0 : ℝ)..(s : ℝ), gD m (S := S) 1 t ω) ≤ ∫ t in (0 : ℝ)..(s : ℝ), max K 0 := by
        apply intervalIntegral.integral_mono_on hs0
        · exact (gD_cont m hR 1 ω).intervalIntegrable _ _
        · exact intervalIntegrable_const
        · intro t ht
          have := hK t ⟨ht.1, ht.2.trans hs1⟩
          rw [Real.norm_eq_abs] at this
          exact (le_abs_self _).trans (this.trans (le_max_left _ _))
    _ = max K 0 * s := by simp [mul_comm]

end SF


section SF2
variable (m : Params) {P : Measure Ω} {S : Setting Ω}

lemma Gt_hit_tendsto (hR : Reg S) (a : Fin 2 → ℝ) (j : Fin 2) (haj : 0 < a j) (ω : Ω)
    (h0 : S.ε 0 ω = j) (hdip : ∀ h : ℝ≥0, 0 < h → ∃ s : ℝ≥0, s < h ∧ Xbar m S 1 s ω < 1) :
    Tendsto (fun y => Gt m (S := S) (hitTime m S a y) ω) (𝓝[>] (a j)) (𝓝 0) := by
  obtain ⟨K, hK0, hK⟩ := Gt_small m hR ω
  rw [tendsto_order]
  refine ⟨fun e he => Eventually.of_forall fun y => lt_of_lt_of_le he (Gt_nonneg m hR _ ω),
    fun e he => ?_⟩
  set hr : ℝ := min 1 (e / (2 * (K + 1))) with hhr
  have hr0 : 0 < hr := lt_min one_pos (by positivity)
  obtain ⟨s, hsh, hev⟩ := hit_small m hR a j haj ω h0 hdip hr.toNNReal (Real.toNNReal_pos.2 hr0)
  filter_upwards [hev] with y hy
  have hs1 : (s : ℝ) ≤ hr := by
    have := NNReal.coe_le_coe.2 hsh; rwa [Real.coe_toNNReal _ hr0.le] at this
  cases hτ : hitTime m S a y ω using WithTop.recTopCoe with
  | top => rw [hτ] at hy; exact absurd hy (not_le.2 (WithTop.coe_lt_top s))
  | coe s' =>
    rw [hτ] at hy
    have hs' : (s' : ℝ) ≤ s := by exact_mod_cast WithTop.coe_le_coe.1 hy
    have hs'1 : (s' : ℝ) ≤ 1 := hs'.trans (hs1.trans (min_le_left _ _))
    have := hK (hitTime m S a y) s' hτ hs'1
    have h2 : (s' : ℝ) ≤ e / (2 * (K + 1)) := hs'.trans (hs1.trans (min_le_right _ _))
    have h3 : K * s' ≤ (K + 1) * (e / (2 * (K + 1))) :=
      mul_le_mul (by linarith) h2 (NNReal.coe_nonneg _) (by linarith)
    have h4 : (K + 1) * (e / (2 * (K + 1))) = e / 2 := by field_simp
    linarith

lemma Gt_hit_aesm (hS : IsSetting m P S) (hρ : 0 < m.ρ) (hδ : 0 < m.δ)
    (hA21 : 2 * max (m.σ 0 ^ 2) (m.σ 1 ^ 2) < m.ρ) (hc : 0 < m.c)
    (Q : Fin 2 → ℝ) (a : Fin 2 → ℝ) (y : ℝ) (hy : 0 < y) (j : Fin 2)
    (hst : IsStoppingTime S.ℱ (hitTime m S a y)) :
    AEStronglyMeasurable (Gt m (S := S) (hitTime m S a y)) (Pcond P S j) := by
  have hR := reg_of m P S hS
  have hρδ : 0 < m.ρ + m.δ := by linarith
  obtain ⟨hlt, -⟩ := Zl_ae m hS hρ hδ hA21 1 zero_le_one j
  have hm : Measurable fun ω => (stopPayoff m S Q 0 (hitTime m S a y) ω
      - stopPayoff m S Q y (hitTime m S a y) ω) / (2 * m.c * y) :=
    ((payoff_meas m hR Q 0 _ hst).sub (payoff_meas m hR Q y _ hst)).div_const _
  refine hm.aestronglyMeasurable.congr ?_
  filter_upwards [hlt] with ω hω
  rw [Dp_eq m hR hρδ Q y hy.le _ ω hω]
  have : 2 * m.c * y ≠ 0 := by positivity
  field_simp

lemma Delta_tendsto (hS : IsSetting m P S) (hρ : 0 < m.ρ) (hδ : 0 < m.δ)
    (hA21 : 2 * max (m.σ 0 ^ 2) (m.σ 1 ^ 2) < m.ρ) (hc : 0 < m.c)
    (Q : Fin 2 → ℝ) (a : Fin 2 → ℝ) (j : Fin 2) (haj : 0 < a j)
    (hst : ∀ y : ℝ, 0 < y → IsStoppingTime S.ℱ (hitTime m S a y))
    (hdip : ∀ᵐ ω ∂P, ∀ h : ℝ≥0, 0 < h → ∃ s : ℝ≥0, s < h ∧ Xbar m S 1 s ω < 1) :
    Tendsto (fun y => ∫ ω, Gt m (S := S) (hitTime m S a y) ω ∂(Pcond P S j))
      (𝓝[>] (a j)) (𝓝 0) := by
  have hR := reg_of m P S hS
  obtain ⟨hlt, hZi⟩ := Zl_ae m hS hρ hδ hA21 1 zero_le_one j
  have hε0 : ∀ᵐ ω ∂(Pcond P S j), S.ε 0 ω = j := by
    have hms : MeasurableSet (S.ε 0 ⁻¹' {j}) :=
      ((hR.adapt 0).mono (S.ℱ.le 0) le_rfl) (measurableSet_singleton j)
    exact ae_cond_mem hms
  have hdip' : ∀ᵐ ω ∂(Pcond P S j), ∀ h : ℝ≥0, 0 < h → ∃ s : ℝ≥0, s < h ∧ Xbar m S 1 s ω < 1 :=
    cond_absolutelyContinuous.ae_le hdip
  have h := tendsto_integral_filter_of_dominated_convergence (μ := Pcond P S j)
    (l := 𝓝[>] (a j)) (F := fun y ω => Gt m (S := S) (hitTime m S a y) ω) (f := fun _ => 0)
    (fun ω => (Zl m (S := S) 1 ω).toReal) ?_ ?_ hZi ?_
  · simpa using h
  · filter_upwards [self_mem_nhdsWithin] with y hy
    exact Gt_hit_aesm m hS hρ hδ hA21 hc Q a y (haj.trans hy) j (hst y (haj.trans hy))
  · refine Eventually.of_forall fun y => ?_
    filter_upwards [hlt] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (Gt_nonneg m hR _ ω)]
    exact Gt_le m hR _ ω hω
  · filter_upwards [hε0, hdip'] with ω h0 hd
    exact Gt_hit_tendsto m hR a j haj ω h0 hd

end SF2


section SF3
variable (m : Params) {P : Measure Ω} {S : Setting Ω}

lemma Gt_hit_int (hS : IsSetting m P S) (hρ : 0 < m.ρ) (hδ : 0 < m.δ)
    (hA21 : 2 * max (m.σ 0 ^ 2) (m.σ 1 ^ 2) < m.ρ) (hc : 0 < m.c)
    (Q : Fin 2 → ℝ) (a : Fin 2 → ℝ) (y : ℝ) (hy : 0 < y) (j : Fin 2)
    (hst : IsStoppingTime S.ℱ (hitTime m S a y)) :
    Integrable (Gt m (S := S) (hitTime m S a y)) (Pcond P S j) := by
  have hR := reg_of m P S hS
  obtain ⟨hlt, hZi⟩ := Zl_ae m hS hρ hδ hA21 1 zero_le_one j
  refine hZi.mono' (Gt_hit_aesm m hS hρ hδ hA21 hc Q a y hy j hst) ?_
  filter_upwards [hlt] with ω hω
  rw [Real.norm_eq_abs, abs_of_nonneg (Gt_nonneg m hR _ ω)]
  exact Gt_le m hR _ ω hω

/-- envelope inequality: the optimal rule at `y` is admissible at `x' < y` -/
lemma envelope (hS : IsSetting m P S) (hρ : 0 < m.ρ) (hδ : 0 < m.δ) (hc : 0 < m.c)
    (hκ : 0 < m.κ) (hφ : ∀ j, 0 < m.φ j) (hζ : ∀ j, 0 < m.ζ j)
    (hA21 : 2 * max (m.σ 0 ^ 2) (m.σ 1 ^ 2) < m.ρ)
    (Q : Fin 2 → ℝ) (hQ : ∀ j, 0 < Q j) (a : Fin 2 → ℝ) (y x' : ℝ) (hx' : 0 < x') (hxy : x' < y)
    (j : Fin 2) (hst : IsStoppingTime S.ℱ (hitTime m S a y))
    (hopt : ∫ ω, stopPayoff m S Q y (hitTime m S a y) ω ∂(Pcond P S j) = vStop m P S Q y j) :
    vStop m P S Q x' j ≤ vStop m P S Q y j +
      2 * m.c * (y - x') * ∫ ω, Gt m (S := S) (hitTime m S a y) ω ∂(Pcond P S j) := by
  have hR := reg_of m P S hS
  haveI := pcond_prob m hS j
  have hρδ : 0 < m.ρ + m.δ := by linarith
  have hy : 0 < y := hx'.trans hxy
  haveI : Nonempty {τ : Ω → WithTop ℝ≥0 // IsStoppingTime S.ℱ τ} :=
    ⟨⟨fun _ => ((0 : ℝ≥0) : WithTop ℝ≥0), isStoppingTime_const S.ℱ _⟩⟩
  have hbdd : BddBelow (Set.range fun τ : {τ : Ω → WithTop ℝ≥0 // IsStoppingTime S.ℱ τ} =>
      ∫ ω, stopPayoff m S Q x' τ.1 ω ∂(Pcond P S j)) :=
    ⟨_, by rintro _ ⟨τ, rfl⟩; exact payoff_int_ge m hS hρ hδ hc hκ hφ hζ hA21 Q hQ x' hx'.le j τ.1⟩
  have h1 : vStop m P S Q x' j ≤ ∫ ω, stopPayoff m S Q x' (hitTime m S a y) ω ∂(Pcond P S j) :=
    ciInf_le hbdd ⟨hitTime m S a y, hst⟩
  obtain ⟨hlt, -⟩ := Zl_ae m hS hρ hδ hA21 1 zero_le_one j
  have hiy := payoff_int m hS hρ hδ hc hκ hφ hζ hA21 Q hQ y hy.le j _ hst
  have hiG := Gt_hit_int m hS hρ hδ hA21 hc Q a y hy j hst
  have heq : ∫ ω, stopPayoff m S Q x' (hitTime m S a y) ω ∂(Pcond P S j) =
      ∫ ω, stopPayoff m S Q y (hitTime m S a y) ω ∂(Pcond P S j) +
        2 * m.c * (y - x') * ∫ ω, Gt m (S := S) (hitTime m S a y) ω ∂(Pcond P S j) := by
    rw [← integral_const_mul, ← integral_add hiy (hiG.const_mul _)]
    apply integral_congr_ae
    filter_upwards [hlt] with ω hω
    have e1 := Dp_eq m hR hρδ Q x' hx'.le (hitTime m S a y) ω hω
    have e2 := Dp_eq m hR hρδ Q y hy.le (hitTime m S a y) ω hω
    linarith
  rw [heq, hopt] at h1
  exact h1

end SF3

/-- the smooth-fit argument: an envelope bound on the derivative and the vanishing of the
expected discounted capacity accumulated before the hitting time -/
theorem sf_main (m : Params) (hδ : 0 < m.δ)
    (hρ : 0 < m.ρ) (hc : 0 < m.c) (hκ : 0 < m.κ) (hφ : ∀ j, 0 < m.φ j) (hζ : ∀ j, 0 < m.ζ j)
    (hA21 : 2 * max (m.σ 0 ^ 2) (m.σ 1 ^ 2) < m.ρ)
    {P : Measure Ω} {S : Setting Ω} (hS : IsSetting m P S)
    (Q : Fin 2 → ℝ) (hQ : ∀ j, 0 < Q j) (a : Fin 2 → ℝ) (j : Fin 2) (haj : 0 < a j)
    (hopt : ∀ x : ℝ, 0 < x → ∀ i : Fin 2, IsStoppingTime S.ℱ (hitTime m S a x) ∧
      ∫ ω, stopPayoff m S Q x (hitTime m S a x) ω ∂(Pcond P S i) = vStop m P S Q x i)
    (hdiff : ∀ y : ℝ, a j < y → DifferentiableAt ℝ (fun z => vStop m P S Q z j) y)
    (hanti : AntitoneOn (fun y => vStop m P S Q y j) (Ioi 0))
    (hdip : ∀ᵐ ω ∂P, ∀ h : ℝ≥0, 0 < h → ∃ s : ℝ≥0, s < h ∧ Xbar m S 1 s ω < 1) :
    Tendsto (deriv fun z => vStop m P S Q z j) (𝓝[>] (a j)) (𝓝 0) := by
  set f := fun z => vStop m P S Q z j with hf
  set g : ℝ → ℝ := fun y => ∫ ω, Gt m (S := S) (hitTime m S a y) ω ∂(Pcond P S j) with hg
  have hgt := Delta_tendsto m hS hρ hδ hA21 hc Q a j haj (fun y hy => (hopt y hy j).1) hdip
  -- lower bound `f' y ≥ -2c g y`
  have hlow : ∀ y, a j < y → -(2 * m.c * g y) ≤ deriv f y := by
    intro y hy
    have hy0 : 0 < y := haj.trans hy
    have hd := (hdiff y hy).hasDerivAt.hasDerivWithinAt (s := Iio y)
    rw [hasDerivWithinAt_iff_tendsto_slope] at hd
    rw [diff_singleton_eq_self (show y ∉ Iio y from lt_irrefl y)] at hd
    apply ge_of_tendsto hd
    filter_upwards [Ioo_mem_nhdsLT hy0] with x' hx'
    have he := envelope m hS hρ hδ hc hκ hφ hζ hA21 Q hQ a y x' hx'.1 hx'.2 j
      (hopt y hy0 j).1 (hopt y hy0 j).2
    rw [slope_def_field]
    have hneg : x' - y < 0 := by linarith [hx'.2]
    rw [le_div_iff_of_neg hneg]
    simp only [hf]
    nlinarith
  -- upper bound `f' y ≤ 0`
  have hup : ∀ y, a j < y → deriv f y ≤ 0 := by
    intro y hy
    have hy0 : 0 < y := haj.trans hy
    rw [← derivWithin_of_isOpen isOpen_Ioi hy0]
    exact hanti.derivWithin_nonpos
  have hlim : Tendsto (fun y => -(2 * m.c * g y)) (𝓝[>] (a j)) (𝓝 0) := by
    have := (hgt.const_mul (2 * m.c)).neg
    simpa using this
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds
  · filter_upwards [self_mem_nhdsWithin] with y hy using hlow y hy
  · filter_upwards [self_mem_nhdsWithin] with y hy using hup y hy

end MFIrrevTC

open MFIrrev.Equilibrium in
theorem solution (m : Params) (hδ : 0 < m.δ) (hσ : ∀ j, 0 < m.σ j)
    (hp : ∀ j, 0 < m.p j ∧ m.p j < 1)
    (hρ : 0 < m.ρ) (hc : 0 < m.c) (hκ : 0 < m.κ) (hφ : ∀ j, 0 < m.φ j) (hζ : ∀ j, 0 < m.ζ j)
    (hα0 : 0 < m.α) (hα1 : m.α < 1) (hφρδ : ∀ j, m.ρ + m.δ < m.φ j)
    (hA21 : 2 * max (m.σ 0 ^ 2) (m.σ 1 ^ 2) < m.ρ)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setting Ω) (hS : IsSetting m P S)
    (Q : Fin 2 → ℝ) (hQ : ∀ j, 0 < Q j)
    (a : Fin 2 → ℝ) (ha : ∀ j, 0 ≤ a j)
    (hreg : ∀ j, ∀ y : ℝ, 0 < y → (vStop m P S Q y j < m.κ ↔ a j < y)) :
    ∀ j, 0 < a j →
      Tendsto (deriv fun z => vStop m P S Q z j) (𝓝[>] (a j)) (𝓝 0) := by
  intro j haj
  have hopt := hitTime_optimal m hδ hσ hp hρ hc hκ hφ hζ hα0 hα1 hφρδ hA21 P S hS Q hQ a ha hreg
  obtain ⟨hC2, -⟩ := vStop_continuation_ode m hδ hσ hp hρ hc hκ hφ hζ hα0 hα1 hφρδ hA21
    P S hS Q hQ a ha hreg
  have hanti := vStop_antitone m hδ hσ hp hρ hc hκ hφ hζ hα0 hα1 hφρδ hA21 P S hS Q hQ
  have hdip := Xbar_immediate_dip m hδ hσ hp P S hS
  exact MFIrrevTC.sf_main m hδ hρ hc hκ hφ hζ hA21 hS Q hQ a j haj hopt
    (fun y hy => ((hC2 j).differentiableOn two_ne_zero y hy).differentiableAt (Ioi_mem_nhds hy))
    (hanti j) hdip
