-- Prove2me | solution 1 for MFIrrev.Equilibrium.barrier_admissible
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T14:25:56.684227+00:00
-- url     : https://prove2.me/submissions/3acccc75-42db-4c8e-8ea3-4867f678d9ed

import Mathlib
import Definitions.hex_91.hex_99.Def_MFIrrev_Equilibrium_StoppingProblem
import Theorems.hex_3a.hex_55.Thm_MFIrrev_Equilibrium_barrier_isControl
import Theorems.hex_7d.hex_8c.Thm_MFIrrev_Equilibrium_barrier_second_moment
import Theorems.hex_50.hex_66.Thm_MFIrrev_Equilibrium_barrier_circ_finite

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BoundedContinuousFunction

namespace MFIrrevADM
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


end Growth

section Red
variable {Ω : Type} [mΩ : MeasurableSpace Ω]

theorem adm_main (m : Params) (hδ : 0 < m.δ) (hρ : 0 < m.ρ)
    (hA21 : 2 * max (m.σ 0 ^ 2) (m.σ 1 ^ 2) < m.ρ)
    (P : Measure Ω) (S : Setting Ω) (hS : IsSetting m P S)
    (a : Fin 2 → ℝ) (ha : ∀ j, 0 < a j) (x : ℝ) (hx : 0 < x) (i : Fin 2) :
    IsAdmissible m P S x i (barrier m S a x) := by
  have hR := reg_of m P S hS
  haveI := pcond_prob m hS i
  have hC := barrier_isControl m P S hS a x
  obtain ⟨C, hCb⟩ := barrier_second_moment m hδ P S hS a ha x hx i
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = 2 * max (m.σ 0 ^ 2) (m.σ 1 ^ 2) := ⟨_, rfl⟩
  rw [← hβ] at hCb hA21
  have hXm : ∀ t, Measurable (X m S x (barrier m S a x) t) := fun t => by
    unfold X
    have h1 := sigSqInt_meas m hR t
    have h2 := hR.Mmeas t
    have h3 : Measurable (barrier m S a x t) := (hC.1 t).mono (S.ℱ.le t) le_rfl
    fun_prop
  have hdecay : Tendsto (fun T : ℝ => Real.exp ((β - m.ρ) * T)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ => (m.ρ - β) * T) atTop atTop :=
      tendsto_id.const_mul_atTop (by linarith)
    refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).congr fun T => ?_
    simp only [Function.comp]; congr 1; ring
  refine ⟨hC, ?_, ?_⟩
  · have hlim : Tendsto (fun T : ℝ≥0 => ENNReal.ofReal (C * Real.exp ((β - m.ρ) * T))) atTop
        (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      apply ENNReal.tendsto_ofReal
      have := (hdecay.comp (NNReal.tendsto_coe_atTop.2 tendsto_id)).const_mul C
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
      (fun T => ?_)
    calc ∫⁻ ω, ENNReal.ofReal (Real.exp (-m.ρ * T) * X m S x (barrier m S a x) T ω ^ 2)
          ∂(Pcond P S i)
        = ENNReal.ofReal (Real.exp (-m.ρ * T)) *
            ∫⁻ ω, ENNReal.ofReal (X m S x (barrier m S a x) T ω ^ 2) ∂(Pcond P S i) := by
          rw [← lintegral_const_mul _ ((hXm T).pow_const 2).ennreal_ofReal]
          congr 1; funext ω; rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
      _ ≤ ENNReal.ofReal (Real.exp (-m.ρ * T)) * ENNReal.ofReal (C * Real.exp (β * T)) := by
          gcongr; exact hCb T
      _ = ENNReal.ofReal (C * Real.exp ((β - m.ρ) * T)) := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]; congr 1
          rw [show (β - m.ρ) * (T : ℝ) = -m.ρ * T + β * T by ring, Real.exp_add]; ring
  · have hrc : ∀ ω t, ContinuousWithinAt (fun s => X m S x (barrier m S a x) s ω) (Ici t) t := by
      intro ω t
      have h1 := (Y_cont m hR x ω).continuousWithinAt (s := Ici t) (x := t)
      have h2 : ContinuousWithinAt (fun s => Real.exp (barrier m S a x s ω)) (Ici t) t :=
        (hC.2.2.2 ω t).rexp
      have e : (fun s => X m S x (barrier m S a x) s ω) =
          fun s => Y m S x s ω * Real.exp (barrier m S a x s ω) :=
        funext fun s => X_eq m x (barrier m S a x) s ω
      rw [e]
      exact h1.mul h2
    obtain ⟨Xf, hXf⟩ : ∃ Xf : ℝ≥0 → Ω → ℝ, Xf = X m S x (barrier m S a x) := ⟨_, rfl⟩
    rw [← hXf] at hXm hrc ⊢
    have hjoint : Measurable fun p : ℝ × Ω => Xf p.1.toNNReal p.2 := ctrl_meas Xf hXm hrc
    have hF : Measurable (Function.uncurry fun (ω : Ω) (t : ℝ) =>
        ENNReal.ofReal (Real.exp (-m.ρ * t) * Xf t.toNNReal ω ^ 2)) := by
      have h2 : Measurable fun p : Ω × ℝ => Xf p.2.toNNReal p.1 :=
        hjoint.comp (measurable_snd.prodMk measurable_fst)
      have h3 : Measurable fun p : Ω × ℝ => Real.exp (-m.ρ * p.2) := by fun_prop
      exact ENNReal.measurable_ofReal.comp (h3.mul (h2.pow_const 2))
    have hFm : Measurable fun ω => ∫⁻ t in Ici (0 : ℝ),
        ENNReal.ofReal (Real.exp (-m.ρ * t) * Xf t.toNNReal ω ^ 2) :=
      hF.lintegral_prod_right' (ν := volume.restrict (Ici (0 : ℝ)))
    rw [lintegral_add_left hFm]
    refine ENNReal.add_lt_top.2 ⟨?_, barrier_circ_finite m hδ hρ (hβ ▸ hA21) P S hS a ha x hx i⟩
    rw [lintegral_lintegral_swap hF.aemeasurable]
    have hint : IntegrableOn (fun t : ℝ => C * Real.exp (-(m.ρ - β) * t)) (Ici 0) := by
      rw [integrableOn_Ici_iff_integrableOn_Ioi]
      exact (exp_neg_integrableOn_Ioi 0 (by linarith)).const_mul C
    refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ici fun t ht => ?_) hint.lintegral_lt_top
    have ht0 : (0 : ℝ) ≤ t := ht
    calc ∫⁻ ω, ENNReal.ofReal (Real.exp (-m.ρ * t) * Xf t.toNNReal ω ^ 2) ∂(Pcond P S i)
        = ENNReal.ofReal (Real.exp (-m.ρ * t)) *
            ∫⁻ ω, ENNReal.ofReal (Xf t.toNNReal ω ^ 2) ∂(Pcond P S i) := by
          rw [← lintegral_const_mul _ ((hXm _).pow_const 2).ennreal_ofReal]
          congr 1; funext ω; rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
      _ ≤ ENNReal.ofReal (Real.exp (-m.ρ * t)) *
            ENNReal.ofReal (C * Real.exp (β * (t.toNNReal : ℝ))) := by
          gcongr; rw [hXf]; exact hCb _
      _ = ENNReal.ofReal (C * Real.exp (-(m.ρ - β) * t)) := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, Real.coe_toNNReal _ ht0]; congr 1
          rw [show -(m.ρ - β) * t = -m.ρ * t + β * t by ring, Real.exp_add]; ring

end Red
end MFIrrevADM

open MFIrrev.Equilibrium in
theorem solution (m : Params) (hδ : 0 < m.δ) (hρ : 0 < m.ρ)
    (hA21 : 2 * max (m.σ 0 ^ 2) (m.σ 1 ^ 2) < m.ρ)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setting Ω) (hS : IsSetting m P S)
    (a : Fin 2 → ℝ) (ha : ∀ j, 0 < a j) (x : ℝ) (hx : 0 < x) (i : Fin 2) :
    IsAdmissible m P S x i (barrier m S a x) :=
  MFIrrevADM.adm_main m hδ hρ hA21 P S hS a ha x hx i
