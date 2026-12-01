-- Prove2me | solution 1 for MFIrrev.Equilibrium.stationary_mean_map
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:24:57.089338+00:00
-- url     : https://prove2.me/submissions/d284e145-0a9b-441f-b715-e578f11d55d8
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_09.hex_af.Def_MFIrrev_Equilibrium_Model
import Theorems.hex_51.hex_40.Thm_MFIrrev_Equilibrium_stationary_means_exist

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BoundedContinuousFunction

namespace MFIrrevSMM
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

section Barrier
variable (m : Params) {S : Setting Ω}

/-- the function whose running supremum defines the barrier control -/
noncomputable def gB (S : Setting Ω) (a : Fin 2 → ℝ) (x : ℝ) (s : ℝ≥0) (ω : Ω) : ℝ :=
  Real.log (a (S.ε s ω) / x) + (m.δ * (s : ℝ) + sigSqInt m S s ω / 2) - S.M s ω

lemma barrier_eq (a : Fin 2 → ℝ) (x : ℝ) (t : ℝ≥0) (ω : Ω) :
    barrier m S a x t ω = max 0 (⨆ s : Icc (0 : ℝ≥0) t, gB m S a x s ω) := rfl

lemma gB_cont_part (hR : Reg S) (ω : Ω) :
    Continuous fun s : ℝ≥0 => m.δ * (s : ℝ) + sigSqInt m S s ω / 2 - S.M s ω := by
  have := sigSqInt_cont m hR ω
  have := hR.Mcont ω
  fun_prop

lemma gB_le (hR : Reg S) (a : Fin 2 → ℝ) (x : ℝ) (ω : Ω) (t : ℝ≥0) :
    ∃ C, ∀ s : ℝ≥0, s ≤ t → gB m S a x s ω ≤ C := by
  obtain ⟨C1, hC1⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).bddAbove_image
    (gB_cont_part m hR ω).continuousOn
  refine ⟨max (Real.log (a 0 / x)) (Real.log (a 1 / x)) + C1, fun s hs => ?_⟩
  have h1 : Real.log (a (S.ε s ω) / x) ≤ max (Real.log (a 0 / x)) (Real.log (a 1 / x)) := by
    rcases Fin.exists_fin_two.mp ⟨S.ε s ω, rfl⟩ with h | h <;> rw [h]
    · exact le_max_left _ _
    · exact le_max_right _ _
  have h2 := hC1 ⟨s, ⟨zero_le, hs⟩, rfl⟩
  unfold gB
  linarith

lemma gB_bdd (hR : Reg S) (a : Fin 2 → ℝ) (x : ℝ) (ω : Ω) (t : ℝ≥0) :
    BddAbove (Set.range fun s : Icc (0 : ℝ≥0) t => gB m S a x s ω) := by
  obtain ⟨C, hC⟩ := gB_le m hR a x ω t
  exact ⟨C, by rintro _ ⟨s, rfl⟩; exact hC s s.2.2⟩

lemma gB_rc (hR : Reg S) (a : Fin 2 → ℝ) (x : ℝ) (ω : Ω) (s : ℝ≥0) :
    ContinuousWithinAt (fun u => gB m S a x u ω) (Ici s) s := by
  obtain ⟨h, hh, hc⟩ := hR.rc ω s
  have hev : (fun u => Real.log (a (S.ε u ω) / x)) =ᶠ[𝓝[≥] s]
      fun _ => Real.log (a (S.ε s ω) / x) := by
    filter_upwards [Ico_mem_nhdsGE (show s < s + h by exact lt_add_of_pos_right s hh)] with u hu
    rw [hc u hu.1 hu.2]
  have h1 : ContinuousWithinAt (fun u => Real.log (a (S.ε u ω) / x)) (Ici s) s :=
    continuousWithinAt_const.congr_of_eventuallyEq hev rfl
  have h2 := (gB_cont_part m hR ω).continuousWithinAt (s := Ici s) (x := s)
  have := h1.add h2
  refine this.congr (fun u _ => ?_) ?_ <;> (simp only [Pi.add_apply]; unfold gB; ring)

lemma gB_meas (hR : Reg S) (a : Fin 2 → ℝ) (x : ℝ) (s : ℝ≥0) :
    Measurable fun ω => gB m S a x s ω := by
  unfold gB
  have he : Measurable (S.ε s) := (hR.adapt s).mono (S.ℱ.le s) le_rfl
  have h1 : Measurable fun ω => Real.log (a (S.ε s ω) / x) :=
    (measurable_of_countable (fun j : Fin 2 => Real.log (a j / x))).comp he
  have h2 := sigSqInt_meas m hR s
  have h3 := hR.Mmeas s
  fun_prop

/-- countable index set: rational times before `t`, and `t` itself -/
noncomputable def ptB (t : ℝ≥0) : Option {q : ℚ // (0 : ℝ) ≤ q ∧ (q : ℝ) < t} → ℝ≥0
  | none => t
  | some q => (q.1 : ℝ).toNNReal

lemma ptB_le (t : ℝ≥0) (i : Option {q : ℚ // (0 : ℝ) ≤ q ∧ (q : ℝ) < t}) : ptB t i ≤ t := by
  cases i with
  | none => exact le_rfl
  | some q => exact Real.toNNReal_le_iff_le_coe.2 q.2.2.le

lemma sup_eq (hR : Reg S) (a : Fin 2 → ℝ) (x : ℝ) (t : ℝ≥0) (ω : Ω) :
    (⨆ s : Icc (0 : ℝ≥0) t, gB m S a x s ω) =
      ⨆ i : Option {q : ℚ // (0 : ℝ) ≤ q ∧ (q : ℝ) < t}, gB m S a x (ptB t i) ω := by
  have hb := gB_bdd m hR a x ω t
  obtain ⟨C, hC⟩ := gB_le m hR a x ω t
  have hb' : BddAbove (Set.range fun i : Option {q : ℚ // (0 : ℝ) ≤ q ∧ (q : ℝ) < t} =>
      gB m S a x (ptB t i) ω) := ⟨C, by rintro _ ⟨i, rfl⟩; exact hC _ (ptB_le t i)⟩
  haveI : Nonempty (Icc (0 : ℝ≥0) t) := ⟨⟨0, le_rfl, zero_le⟩⟩
  apply le_antisymm
  · apply ciSup_le
    rintro ⟨s, hs0, hst⟩
    rcases eq_or_lt_of_le hst with h | h
    · subst h
      exact le_ciSup hb' none
    · -- approximate `s` from the right by rationals below `t`
      have hseq : ∀ n : ℕ, ∃ q : ℚ, (s : ℝ) < q ∧ (q : ℝ) < t ∧
          (q : ℝ) < (s : ℝ) + 1 / ((n : ℝ) + 1) := by
        intro n
        have hlt : (s : ℝ) < min (t : ℝ) ((s : ℝ) + 1 / ((n : ℝ) + 1)) := by
          apply lt_min (by exact_mod_cast h)
          have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          linarith
        obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hlt
        exact ⟨r, hr1, lt_of_lt_of_le hr2 (min_le_left _ _), lt_of_lt_of_le hr2 (min_le_right _ _)⟩
      choose q hq1 hq2 hq3 using hseq
      have hq0 : ∀ n, (0 : ℝ) ≤ q n := fun n => le_trans (NNReal.coe_nonneg s) (hq1 n).le
      have hcoe : ∀ n, (((q n : ℝ).toNNReal : ℝ≥0) : ℝ) = q n := fun n => Real.coe_toNNReal _ (hq0 n)
      have htend : Tendsto (fun n => ((q n : ℝ).toNNReal)) atTop (𝓝[≥] s) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Eventually.of_forall fun n => ?_⟩
        · rw [← NNReal.tendsto_coe]
          have h0 : Tendsto (fun n : ℕ => (s : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 ((s : ℝ) + 0)) :=
            tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
          rw [add_zero] at h0
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
            (fun n => ?_) (fun n => ?_)
          · show (s : ℝ) ≤ (((q n : ℝ).toNNReal : ℝ≥0) : ℝ)
            rw [hcoe]; exact (hq1 n).le
          · show (((q n : ℝ).toNNReal : ℝ≥0) : ℝ) ≤ _
            rw [hcoe]; exact (hq3 n).le
        · show s ≤ (q n : ℝ).toNNReal
          rw [← NNReal.coe_le_coe, hcoe]; exact (hq1 n).le
      have hlim := (gB_rc m hR a x ω s).tendsto.comp htend
      exact le_of_tendsto' hlim fun n => le_ciSup hb' (some ⟨q n, hq0 n, hq2 n⟩)
  · apply ciSup_le
    intro i
    exact le_ciSup hb ⟨ptB t i, zero_le, ptB_le t i⟩

lemma barrier_meas (hR : Reg S) (a : Fin 2 → ℝ) (x : ℝ) (t : ℝ≥0) :
    Measurable (barrier m S a x t) := by
  have : barrier m S a x t = fun ω =>
      max 0 (⨆ i : Option {q : ℚ // (0 : ℝ) ≤ q ∧ (q : ℝ) < t}, gB m S a x (ptB t i) ω) := by
    funext ω; rw [barrier_eq, sup_eq m hR]
  rw [this]
  exact measurable_const.max (Measurable.iSup fun i => gB_meas m hR a x _)

lemma Xb_meas (hR : Reg S) (a : Fin 2 → ℝ) (x : ℝ) (t : ℝ≥0) :
    Measurable fun ω => X m S x (barrier m S a x) t ω := by
  unfold X
  have h1 := sigSqInt_meas m hR t
  have h2 := hR.Mmeas t
  have h3 := barrier_meas m hR a x t
  fun_prop

lemma barrier_mono (hR : Reg S) (a a' : Fin 2 → ℝ) (x : ℝ) (hx : 0 < x) (ha : ∀ j, 0 < a j)
    (haa' : ∀ j, a j ≤ a' j) (t : ℝ≥0) (ω : Ω) :
    barrier m S a x t ω ≤ barrier m S a' x t ω := by
  rw [barrier_eq, barrier_eq]
  refine max_le_max le_rfl (ciSup_mono (gB_bdd m hR a' x ω t) fun s => ?_)
  unfold gB
  have : Real.log (a (S.ε s ω) / x) ≤ Real.log (a' (S.ε s ω) / x) :=
    Real.log_le_log (div_pos (ha _) hx) (div_le_div_of_nonneg_right (haa' _) hx.le)
  linarith

lemma Xb_mono (hR : Reg S) (a a' : Fin 2 → ℝ) (x : ℝ) (hx : 0 < x) (ha : ∀ j, 0 < a j)
    (haa' : ∀ j, a j ≤ a' j) (t : ℝ≥0) (ω : Ω) :
    X m S x (barrier m S a x) t ω ≤ X m S x (barrier m S a' x) t ω := by
  unfold X
  have := barrier_mono m hR a a' x hx ha haa' t ω
  gcongr

lemma Xb_ge (hR : Reg S) (a : Fin 2 → ℝ) (x : ℝ) (hx : 0 < x) (ha : ∀ j, 0 < a j)
    (t : ℝ≥0) (ω : Ω) : a (S.ε t ω) ≤ X m S x (barrier m S a x) t ω := by
  have hge : gB m S a x t ω ≤ barrier m S a x t ω := by
    rw [barrier_eq]
    exact le_max_of_le_right (le_ciSup (gB_bdd m hR a x ω t) ⟨t, zero_le, le_rfl⟩)
  unfold gB at hge
  unfold X
  have hpos : 0 < a (S.ε t ω) / x := div_pos (ha _) hx
  calc a (S.ε t ω) = x * Real.exp (Real.log (a (S.ε t ω) / x)) := by
        rw [Real.exp_log hpos]; field_simp
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hx.le
        apply Real.exp_le_exp.2
        linarith

end Barrier


section Prob
variable (m : Params) {P : Measure Ω} {S : Setting Ω}

lemma pcond_prob (hS : IsSetting m P S) (i : Fin 2) : IsProbabilityMeasure (Pcond P S i) := by
  haveI := hS.1
  exact cond_isProbabilityMeasure (hS.2.2.2.2.1 i).ne'

lemma chain_trans (hS : IsSetting m P S) (i j : Fin 2) (t : ℝ≥0) :
    ∫ ω, (S.ε t ⁻¹' {j}).indicator (fun _ => (1 : ℝ)) ω ∂(Pcond P S i)
      = twoStateTrans m.p t i j := by
  haveI := hS.1
  have hchain := hS.2.2.2.1
  have hpos := hS.2.2.2.2.1 i
  set A := S.ε 0 ⁻¹' {i} with hAdef
  have hA0 : MeasurableSet[S.ℱ 0] A := (hchain.1 0) (measurableSet_singleton i)
  have hA : MeasurableSet A := S.ℱ.le 0 _ hA0
  have hεt : Measurable (S.ε t) := (hchain.1 t).mono (S.ℱ.le t) le_rfl
  have hf : Integrable ((S.ε t ⁻¹' {j}).indicator (fun _ => (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator (hεt (measurableSet_singleton j))
  have hm := hchain.2.2.2 0 t j
  simp only [zero_add] at hm
  have h1 : ∫ ω in A, (S.ε t ⁻¹' {j}).indicator (fun _ => (1 : ℝ)) ω ∂P
      = ∫ ω in A, twoStateTrans m.p t i j ∂P := by
    rw [← setIntegral_condExp (S.ℱ.le 0) hf hA0]
    rw [setIntegral_congr_ae hA (hm.mono fun ω h _ => h)]
    apply setIntegral_congr_fun hA
    intro ω hω
    simp only [hAdef, Set.mem_preimage, Set.mem_singleton_iff] at hω
    simp only [hω]
  unfold Pcond ProbabilityTheory.cond
  rw [integral_smul_measure, h1, setIntegral_const, smul_eq_mul, smul_eq_mul, measureReal_def,
    ENNReal.toReal_inv, ← mul_assoc, inv_mul_cancel₀, one_mul]
  exact ENNReal.toReal_ne_zero.2 ⟨hpos.ne', measure_ne_top _ _⟩

lemma trans_tendsto (hp : 0 < m.p 0 + m.p 1) (i j : Fin 2) :
    Tendsto (fun t : ℝ≥0 => twoStateTrans m.p t i j) atTop (𝓝 (piStat m j)) := by
  have h1 : Tendsto (fun t : ℝ≥0 => (t : ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.2 tendsto_id
  have h2 : Tendsto (fun t : ℝ≥0 => Real.exp (-(m.p 0 + m.p 1) * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (h1.const_mul_atTop_of_neg (by linarith))
  have := (h2.const_mul ((if i = j then 1 else 0) - twoStatePi m.p j)).const_add
    (twoStatePi m.p j)
  simpa [twoStateTrans, piStat] using this

/-- the indicator of a regime as a bounded continuous function -/
noncomputable def indJ (j : Fin 2) : (ℝ × Fin 2) →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun z => if z.2 = j then 1 else 0,
      (continuous_of_discreteTopology (f := fun k : Fin 2 => if k = j then (1 : ℝ) else 0)).comp
        continuous_snd⟩ 1
    (fun z w => by
      simp only [ContinuousMap.coe_mk]
      split_ifs <;> simp [Real.dist_eq])

lemma indJ_apply (j : Fin 2) (z : ℝ × Fin 2) : indJ j z = if z.2 = j then 1 else 0 := rfl

lemma meas_j (j : Fin 2) : MeasurableSet {z : ℝ × Fin 2 | z.2 = j} :=
  measurable_snd (measurableSet_singleton j)

lemma integral_indJ (μ : Measure (ℝ × Fin 2)) (j : Fin 2) :
    ∫ z, indJ j z ∂μ = μ.real {z | z.2 = j} := by
  have : (fun z => indJ j z) = {z : ℝ × Fin 2 | z.2 = j}.indicator 1 := by
    funext z; simp [indJ_apply, Set.indicator_apply]
  rw [this, integral_indicator_one (meas_j j)]

lemma limit_mass (hS : IsSetting m P S) (hp : ∀ j, 0 < m.p j ∧ m.p j < 1) (x : ℝ) (i : Fin 2)
    (I : ℝ≥0 → Ω → ℝ) (μ : Measure (ℝ × Fin 2)) (hμ : HasLimitLaw m P S x i I μ) (j : Fin 2) :
    μ.real {z | z.2 = j} = piStat m j := by
  have hlim := hμ.2 (indJ j)
  have hseq : ∀ t : ℝ≥0, ∫ ω, indJ j (X m S x I t ω, S.ε t ω) ∂(Pcond P S i)
      = twoStateTrans m.p t i j := by
    intro t
    rw [← chain_trans m hS i j t]
    congr 1; funext ω
    rw [indJ_apply]
    by_cases h : S.ε t ω = j
    · rw [if_pos h, Set.indicator_of_mem (by simp [h])]
    · rw [if_neg h, Set.indicator_of_notMem (by simp [h])]
  have h2 := (trans_tendsto m (by linarith [(hp 0).1, (hp 1).1]) i j).congr
    (fun t => (hseq t).symm)
  rw [← integral_indJ]
  exact tendsto_nhds_unique hlim h2

/-- a limit law of a process bounded below by `c` lives on `[c, ∞)` -/
lemma limit_support (x : ℝ) (i : Fin 2) (I : ℝ≥0 → Ω → ℝ) (μ : Measure (ℝ × Fin 2))
    (hμ : HasLimitLaw m P S x i I μ) (c : ℝ) (hX : ∀ t ω, c ≤ X m S x I t ω) :
    ∀ᵐ z ∂μ, c ≤ z.1 := by
  haveI := hμ.1
  let g : (ℝ × Fin 2) →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun z => min 1 (max (c - z.1) 0), by fun_prop⟩ 2
    (fun z w => by
      simp only [ContinuousMap.coe_mk]
      have h1 : 0 ≤ min 1 (max (c - z.1) 0) := le_min zero_le_one (le_max_right _ _)
      have h2 : min 1 (max (c - z.1) 0) ≤ 1 := min_le_left _ _
      have h3 : 0 ≤ min 1 (max (c - w.1) 0) := le_min zero_le_one (le_max_right _ _)
      have h4 : min 1 (max (c - w.1) 0) ≤ 1 := min_le_left _ _
      rw [Real.dist_eq, abs_le]; constructor <;> linarith)
  have hg : ∀ z, g z = min 1 (max (c - z.1) 0) := fun z => rfl
  have hzero : ∀ t : ℝ≥0, ∫ ω, g (X m S x I t ω, S.ε t ω) ∂(Pcond P S i) = 0 := by
    intro t
    have : (fun ω => g (X m S x I t ω, S.ε t ω)) = fun _ => 0 := by
      funext ω; rw [hg]
      have := hX t ω
      simp only
      rw [max_eq_right (by linarith), min_eq_right zero_le_one]
    rw [this, integral_zero]
  have hint : ∫ z, g z ∂μ = 0 :=
    tendsto_nhds_unique (hμ.2 g) (tendsto_const_nhds.congr fun t => (hzero t).symm)
  have hnn : 0 ≤ᵐ[μ] fun z => g z := Eventually.of_forall fun z => by
    show 0 ≤ g z
    rw [hg]; exact le_min zero_le_one (le_max_right _ _)
  have hgi : Integrable (fun z => g z) μ := g.integrable μ
  have hae := (integral_eq_zero_iff_of_nonneg_ae hnn hgi).1 hint
  filter_upwards [hae] with z hz
  simp only [Pi.zero_apply, hg] at hz
  by_contra hlt; push Not at hlt
  have : 0 < min 1 (max (c - z.1) 0) :=
    lt_min zero_lt_one (lt_max_of_lt_left (by linarith))
  linarith

/-- comparison of limit laws of barrier-controlled capacities -/
lemma cmp_bcf (hS : IsSetting m P S) (x : ℝ) (hx : 0 < x) (i : Fin 2) (a a' : Fin 2 → ℝ)
    (ha : ∀ j, 0 < a j) (haa' : ∀ j, a j ≤ a' j) (μ μ' : Measure (ℝ × Fin 2))
    (hμ : HasLimitLaw m P S x i (barrier m S a x) μ)
    (hμ' : HasLimitLaw m P S x i (barrier m S a' x) μ')
    (f : (ℝ × Fin 2) →ᵇ ℝ) (hf : ∀ (y y' : ℝ) (k : Fin 2), y ≤ y' → f (y, k) ≤ f (y', k)) :
    ∫ z, f z ∂μ ≤ ∫ z, f z ∂μ' := by
  haveI := pcond_prob m hS i
  have hR := reg_of m P S hS
  refine le_of_tendsto_of_tendsto' (hμ.2 f) (hμ'.2 f) (fun t => ?_)
  have hε : Measurable (S.ε t) := (hR.adapt t).mono (S.ℱ.le t) le_rfl
  have mk : ∀ b : Fin 2 → ℝ, Measurable fun ω => f (X m S x (barrier m S b x) t ω, S.ε t ω) :=
    fun b => f.continuous.measurable.comp ((Xb_meas m hR b x t).prodMk hε)
  have hi : ∀ b : Fin 2 → ℝ, Integrable (fun ω => f (X m S x (barrier m S b x) t ω, S.ε t ω))
      (Pcond P S i) := fun b =>
    (integrable_const ‖f‖).mono' (mk b).aestronglyMeasurable
      (Eventually.of_forall fun ω => f.norm_coe_le_norm _)
  exact integral_mono (hi a) (hi a') (fun ω => hf _ _ _ (Xb_mono m hR a a' x hx ha haa' t ω))

/-- truncated regime-`j` capacity -/
noncomputable def fT (j : Fin 2) (n : ℕ) : (ℝ × Fin 2) →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun z => (if z.2 = j then 1 else 0) * min (max z.1 0) n,
      ((continuous_of_discreteTopology (f := fun k : Fin 2 => if k = j then (1 : ℝ) else 0)).comp
        continuous_snd).mul (by fun_prop)⟩ (n : ℝ)
    (fun z w => by
      simp only [ContinuousMap.coe_mk]
      have hb : ∀ v : ℝ × Fin 2, 0 ≤ (if v.2 = j then (1 : ℝ) else 0) * min (max v.1 0) n ∧
          (if v.2 = j then (1 : ℝ) else 0) * min (max v.1 0) n ≤ n := by
        intro v
        have h0 : 0 ≤ min (max v.1 0) (n : ℝ) := le_min (le_max_right _ _) (Nat.cast_nonneg n)
        have h1 : min (max v.1 0) (n : ℝ) ≤ n := min_le_right _ _
        split_ifs <;> simp [h0, h1]
      obtain ⟨h1, h2⟩ := hb z
      obtain ⟨h3, h4⟩ := hb w
      rw [Real.dist_eq, abs_le]; constructor <;> linarith)

lemma fT_apply (j : Fin 2) (n : ℕ) (z : ℝ × Fin 2) :
    fT j n z = (if z.2 = j then 1 else 0) * min (max z.1 0) n := rfl

lemma fT_mono (j : Fin 2) (n : ℕ) (y y' : ℝ) (k : Fin 2) (h : y ≤ y') :
    fT j n (y, k) ≤ fT j n (y', k) := by
  rw [fT_apply, fT_apply]
  apply mul_le_mul_of_nonneg_left _ (by split_ifs <;> norm_num)
  exact min_le_min_right _ (max_le_max_right _ h)

lemma mean_lim (μ : Measure (ℝ × Fin 2)) [IsFiniteMeasure μ] (j : Fin 2)
    (hint : Integrable (fun z : ℝ × Fin 2 => if z.2 = j then z.1 else 0) μ)
    (hpos : ∀ᵐ z ∂μ, 0 ≤ z.1) :
    Tendsto (fun n : ℕ => ∫ z, fT j n z ∂μ) atTop
      (𝓝 (∫ z, (if z.2 = j then z.1 else 0) ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence
    (fun z => |if z.2 = j then z.1 else 0|)
    (fun n => (fT j n).continuous.aestronglyMeasurable) hint.abs (fun n => ?_) ?_
  · refine Eventually.of_forall fun z => ?_
    rw [fT_apply, Real.norm_eq_abs]
    by_cases hj : z.2 = j
    · simp only [hj, if_true, one_mul]
      have h0 : 0 ≤ min (max z.1 0) (n : ℝ) := le_min (le_max_right _ _) (Nat.cast_nonneg n)
      rw [abs_of_nonneg h0]
      rcases le_total 0 z.1 with h | h
      · rw [abs_of_nonneg h]; exact (min_le_left _ _).trans (le_of_eq (max_eq_left h))
      · rw [max_eq_right h, min_eq_left (Nat.cast_nonneg n)]; exact abs_nonneg _
    · simp [hj]
  · filter_upwards [hpos] with z hz
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop ⌈z.1⌉₊] with n hn
    have hn' : z.1 ≤ n := (Nat.le_ceil z.1).trans (by exact_mod_cast hn)
    rw [fT_apply, max_eq_left hz, min_eq_left hn']
    split_ifs <;> simp

lemma Xb_ge_min (hS : IsSetting m P S) (a : Fin 2 → ℝ) (ha : ∀ j, 0 < a j) (x : ℝ) (hx : 0 < x)
    (t : ℝ≥0) (ω : Ω) : min (a 0) (a 1) ≤ X m S x (barrier m S a x) t ω := by
  have := Xb_ge m (reg_of m P S hS) a x hx ha t ω
  refine le_trans ?_ this
  rcases Fin.exists_fin_two.mp ⟨S.ε t ω, rfl⟩ with h | h <;> rw [h]
  · exact min_le_left _ _
  · exact min_le_right _ _

lemma mean_mono (hS : IsSetting m P S) (x : ℝ) (hx : 0 < x) (i : Fin 2) (a a' : Fin 2 → ℝ)
    (ha : ∀ j, 0 < a j) (haa' : ∀ j, a j ≤ a' j) (μ μ' : Measure (ℝ × Fin 2))
    (hμ : HasLimitLaw m P S x i (barrier m S a x) μ)
    (hμ' : HasLimitLaw m P S x i (barrier m S a' x) μ') (j : Fin 2)
    (hint : Integrable (fun z : ℝ × Fin 2 => if z.2 = j then z.1 else 0) μ)
    (hint' : Integrable (fun z : ℝ × Fin 2 => if z.2 = j then z.1 else 0) μ') :
    ∫ z, (if z.2 = j then z.1 else 0) ∂μ ≤ ∫ z, (if z.2 = j then z.1 else 0) ∂μ' := by
  haveI := hμ.1
  haveI := hμ'.1
  have ha' : ∀ j, 0 < a' j := fun j => (ha j).trans_le (haa' j)
  have hs := limit_support m x i _ μ hμ _ (Xb_ge_min m hS a ha x hx)
  have hs' := limit_support m x i _ μ' hμ' _ (Xb_ge_min m hS a' ha' x hx)
  have hmin : 0 < min (a 0) (a 1) := lt_min (ha 0) (ha 1)
  have hmin' : 0 < min (a' 0) (a' 1) := lt_min (ha' 0) (ha' 1)
  exact le_of_tendsto_of_tendsto'
    (mean_lim μ j hint (hs.mono fun z hz => hmin.le.trans hz))
    (mean_lim μ' j hint' (hs'.mono fun z hz => hmin'.le.trans hz))
    (fun n => cmp_bcf m hS x hx i a a' ha haa' μ μ' hμ hμ' (fT j n) (fT_mono j n))

lemma mean_pos (hS : IsSetting m P S) (hp : ∀ j, 0 < m.p j ∧ m.p j < 1) (x : ℝ) (hx : 0 < x)
    (i : Fin 2) (a : Fin 2 → ℝ) (ha : ∀ j, 0 < a j) (μ : Measure (ℝ × Fin 2))
    (hμ : HasLimitLaw m P S x i (barrier m S a x) μ) (j : Fin 2)
    (hint : Integrable (fun z : ℝ × Fin 2 => if z.2 = j then z.1 else 0) μ) :
    0 < ∫ z, (if z.2 = j then z.1 else 0) ∂μ := by
  haveI := hμ.1
  set c := min (a 0) (a 1) with hc
  have hc0 : 0 < c := lt_min (ha 0) (ha 1)
  have hs := limit_support m x i _ μ hμ c (Xb_ge_min m hS a ha x hx)
  have hπ : 0 < piStat m j := by
    have h0 := (hp 0).1
    have h1 := (hp 1).1
    fin_cases j
    · simp [piStat, twoStatePi]; positivity
    · simp [piStat, twoStatePi]; positivity
  have hle : ∫ z, c * indJ j z ∂μ ≤ ∫ z, (if z.2 = j then z.1 else 0) ∂μ := by
    refine integral_mono_ae (((indJ j).integrable μ).const_mul c) hint ?_
    filter_upwards [hs] with z hz
    rw [indJ_apply]
    split_ifs <;> simp [hz]
  rw [integral_const_mul, integral_indJ, limit_mass m hS hp x i _ μ hμ j] at hle
  exact lt_of_lt_of_le (mul_pos hc0 hπ) hle

end Prob

end MFIrrevSMM

open MFIrrev.Equilibrium in
theorem solution (m : Params) (hδ : 0 < m.δ) (hσ : ∀ j, 0 < m.σ j) (hp : ∀ j, 0 < m.p j ∧ m.p j < 1)
    (hρ : 0 < m.ρ) (hc : 0 < m.c) (hκ : 0 < m.κ) (hφ : ∀ j, 0 < m.φ j) (hζ : ∀ j, 0 < m.ζ j)
    (hα0 : 0 < m.α) (hα1 : m.α < 1) (hφρδ : ∀ j, m.ρ + m.δ < m.φ j)
    (hA21 : 2 * max (m.σ 0 ^ 2) (m.σ 1 ^ 2) < m.ρ)
    (hpin : ∀ j, (m.ρ + m.δ) * m.κ < m.φ j)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setting Ω) (hS : IsSetting m P S)
    (hθ : ∀ θ : ℝ, -1 ≤ θ → θ < 0 → phiBar m θ ≠ 0)
    (x : ℝ) (hx : 0 < x) (i : Fin 2) :
    ∃ Mf : (Fin 2 → ℝ) → (Fin 2 → ℝ),
      ContinuousOn Mf {a | ∀ j, 0 < a j} ∧
      (∀ a a' : Fin 2 → ℝ, (∀ j, 0 < a j) → (∀ j, a j ≤ a' j) → ∀ j, Mf a j ≤ Mf a' j) ∧
      (∀ a : Fin 2 → ℝ, (∀ j, 0 < a j) → ∀ j, 0 < Mf a j) ∧
      ∀ a : Fin 2 → ℝ, (∀ j, 0 < a j) →
        ∃ μ : Measure (ℝ × Fin 2), HasLimitLaw m P S x i (barrier m S a x) μ ∧ ∀ j : Fin 2,
          Integrable (fun z : ℝ × Fin 2 => if z.2 = j then z.1 else 0) μ ∧
          ∫ z, (if z.2 = j then z.1 else 0) ∂μ = Mf a j := by
  obtain ⟨Mf, hcont, hlaw⟩ := stationary_means_exist m hδ hσ hp hρ hc hκ hφ hζ hα0 hα1 hφρδ hA21
    hpin P S hS hθ x hx i
  refine ⟨Mf, hcont, ?_, ?_, hlaw⟩
  · intro a a' ha haa' j
    have ha' : ∀ j, 0 < a' j := fun j => (ha j).trans_le (haa' j)
    obtain ⟨μ, hμ, hμj⟩ := hlaw a ha
    obtain ⟨μ', hμ', hμj'⟩ := hlaw a' ha'
    rw [← (hμj j).2, ← (hμj' j).2]
    exact MFIrrevSMM.mean_mono m hS x hx i a a' ha haa' μ μ' hμ hμ' j (hμj j).1 (hμj' j).1
  · intro a ha j
    obtain ⟨μ, hμ, hμj⟩ := hlaw a ha
    rw [← (hμj j).2]
    exact MFIrrevSMM.mean_pos m hS hp x hx i a ha μ hμ j (hμj j).1
