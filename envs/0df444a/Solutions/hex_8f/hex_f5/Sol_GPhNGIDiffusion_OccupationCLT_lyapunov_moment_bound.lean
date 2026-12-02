-- Prove2me | solution 1 for GPhNGIDiffusion.OccupationCLT.lyapunov_moment_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T07:52:35.499156+00:00
-- url     : https://prove2.me/submissions/4f15b2cd-5598-4608-91e5-4bfadb007002

import Mathlib
import Definitions.hex_98.hex_a1.Def_EthierKurtz_HasBrownianItoIntegral
import Definitions.hex_a8.hex_6c.Def_GPhNGIDiffusion_OccupationCLT_Generator
import Definitions.hex_de.hex_7b.Def_GPhNGIDiffusion_OccupationCLT_Diffusion
import Theorems.hex_3c.hex_ae.Thm_GPhNGIDiffusion_OccupationCLT_brownian_past_indep_future
import Theorems.hex_48.hex_69.Thm_GPhNGIDiffusion_OccupationCLT_solution_adapted
import Theorems.hex_ef.hex_4f.Thm_GPhNGIDiffusion_OccupationCLT_drift_lipschitz
import Theorems.hex_8a.hex_15.Thm_ManyServerQED_Scheduling_brownian_ito_formula_for_given_filtration
import Theorems.hex_0e.hex_dd.Thm_GPhNGIDiffusion_OccupationCLT_solution_moments


open MeasureTheory Filter Topology
open scoped NNReal

namespace GPhNGIDiffusion.OccupationCLT.P37

lemma sum_ite_Ioc (f : ℕ → ℝ) (hf : Monotone f) (c u : ℝ) (N : ℕ) :
    (∑ k ∈ Finset.range N, if f k < u ∧ u ≤ f (k + 1) then c else 0) =
      if f 0 < u ∧ u ≤ f N then c else 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 := hf (Nat.zero_le N)
    have h2 := hf (Nat.le_succ N)
    by_cases ha : f 0 < u ∧ u ≤ f N
    · rw [if_pos ha, if_neg (by intro h; linarith [h.1, ha.2]), if_pos ⟨ha.1, ha.2.trans h2⟩]
      simp
    · rw [if_neg ha, zero_add]
      by_cases hb : f N < u ∧ u ≤ f (N + 1)
      · rw [if_pos hb, if_pos ⟨lt_of_le_of_lt h1 hb.1, hb.2⟩]
      · rw [if_neg hb, if_neg]
        rintro ⟨h3, h4⟩
        by_cases h5 : u ≤ f N
        · exact ha ⟨h3, h5⟩
        · exact hb ⟨lt_of_not_ge h5, h4⟩

lemma itoStepValue_const {Ω : Type*} (t : ℝ≥0) (n : ℕ) (c : ℝ) (u : ℝ) (ω : Ω)
    (hu : u ∈ Set.Ioc 0 (t : ℝ)) :
    EthierKurtz.itoStepValue t n (fun _ _ => c) u ω = c := by
  unfold EthierKurtz.itoStepValue
  have hmono : Monotone (fun k : ℕ => (k : ℝ) * t.val / (2 : ℝ) ^ n) := by
    intro a b hab
    have : (a : ℝ) ≤ b := by exact_mod_cast hab
    have ht : (0:ℝ) ≤ t.val := t.2
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right this ht) (by positivity)
  have h := sum_ite_Ioc (fun k : ℕ => (k : ℝ) * t.val / (2 : ℝ) ^ n) hmono c u (2 ^ n)
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_mul, zero_div, Nat.cast_pow,
    Nat.cast_ofNat] at h
  rw [h, if_pos]
  refine ⟨hu.1, ?_⟩
  rw [mul_div_cancel_left₀ _ (by positivity)]
  exact hu.2

lemma itoStepSum_const {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (n : ℕ) (c : ℝ) (ω : Ω) :
    EthierKurtz.itoStepSum W t n (fun _ _ => c) ω = c * (W t ω - W 0 ω) := by
  unfold EthierKurtz.itoStepSum
  rw [← Finset.mul_sum]
  congr 1
  have h := Finset.sum_range_sub (fun k : ℕ => W ((k : ℝ≥0) * t / (2 : ℝ≥0) ^ n) ω) (2 ^ n)
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_mul, zero_div, Nat.cast_pow,
    Nat.cast_ofNat] at h
  rw [h, mul_div_cancel_left₀ _ (by positivity)]

lemma tendstoInMeasure_self {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (g : Ω → ℝ) :
    TendstoInMeasure P (fun (_ : ℕ) => g) atTop g := by
  intro ε hε
  have : {x | ε ≤ edist (g x) (g x)} = ∅ := by
    ext x; simp only [edist_self, Set.mem_empty_iff_false, iff_false]
    exact not_le.2 hε
  simp only [this, measure_empty]
  exact tendsto_const_nhds

/-- The Itô integral of a constant integrand is the scaled increment. -/
lemma ito_const {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ℱ : ℝ≥0 → MeasurableSpace Ω) (W : ℝ≥0 → Ω → ℝ) (c : ℝ) :
    EthierKurtz.HasBrownianItoIntegral P ℱ W (fun _ _ => c) (fun s ω => c * (W s ω - W 0 ω)) := by
  refine ⟨fun t ω => intervalIntegrable_const, fun t => ⟨fun _ _ _ => c, ?_, ?_, ?_, ?_⟩⟩
  · intro n k _; exact measurable_const
  · intro n; exact ⟨|c|, fun _ _ _ => le_refl _⟩
  · have h0 : (fun n ω => ∫ u in (0 : ℝ)..t.val,
        (EthierKurtz.itoStepValue t n (fun (_ : ℕ) (_ : Ω) => c) u ω - c) ^ 2) = fun _ _ => (0:ℝ) := by
      funext n ω
      rw [intervalIntegral.integral_of_le t.2]
      rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ => (0:ℝ)) ?_]
      · simp
      · intro u hu
        simp only
        rw [itoStepValue_const t n c u ω hu]; ring
    rw [h0]
    exact tendstoInMeasure_self P _
  · have h0 : (fun n => EthierKurtz.itoStepSum W t n (fun (_ : ℕ) (_ : Ω) => c)) =
        fun _ ω => c * (W t ω - W 0 ω) := by
      funext n ω; exact itoStepSum_const W t n c ω
    rw [h0]
    exact tendstoInMeasure_self P _

end GPhNGIDiffusion.OccupationCLT.P37


open MeasureTheory Filter Topology Set

namespace GPhNGIDiffusion.OccupationCLT.Lyap

/-- Smooth cutoff `χ = 1` on `(-∞,1]`, `χ = 0` on `[2,∞)`, nonincreasing. -/
noncomputable def chi (u : ℝ) : ℝ := 1 - Real.smoothTransition (u - 1)

lemma chi_contDiff {n : ℕ∞} : ContDiff ℝ n chi :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))

lemma chi_cont : Continuous chi := (chi_contDiff (n := 0)).continuous

lemma chi_nonneg (u : ℝ) : 0 ≤ chi u := by
  unfold chi; linarith [Real.smoothTransition.le_one (u - 1)]

lemma chi_le_one (u : ℝ) : chi u ≤ 1 := by
  unfold chi; linarith [Real.smoothTransition.nonneg (u - 1)]

lemma chi_of_le {u : ℝ} (h : u ≤ 1) : chi u = 1 := by
  unfold chi; rw [Real.smoothTransition.zero_of_nonpos (by linarith)]; ring

lemma chi_of_ge {u : ℝ} (h : 2 ≤ u) : chi u = 0 := by
  unfold chi; rw [Real.smoothTransition.one_of_one_le (by linarith)]; ring

lemma chi_antitone : Antitone chi := fun a b hab => by
  unfold chi; linarith [Real.smoothTransition.monotone (show a - 1 ≤ b - 1 by linarith)]

lemma chi_hasDerivAt (u : ℝ) : HasDerivAt chi (deriv chi u) u :=
  ((chi_contDiff (n := 1)).differentiable (by norm_num) u).hasDerivAt

lemma deriv_chi_nonpos (u : ℝ) : deriv chi u ≤ 0 := by
  have hm : Monotone (fun u => -chi u) := fun a b h => neg_le_neg (chi_antitone h)
  have h1 := hm.deriv_nonneg (x := u)
  have h2 : HasDerivAt (fun u => -chi u) (-deriv chi u) u := (chi_hasDerivAt u).neg
  rw [h2.deriv] at h1
  linarith

lemma deriv_chi_cont : Continuous (deriv chi) :=
  (chi_contDiff (n := 1)).continuous_deriv (by norm_num)

/-- `ψ(v) = ∫₀^v χ`: `ψ(v) = v` for `v ≤ 1`, constant for `v ≥ 2`, concave. -/
noncomputable def psi (v : ℝ) : ℝ := ∫ u in (0 : ℝ)..v, chi u

lemma psi_hasDerivAt (v : ℝ) : HasDerivAt psi (chi v) v :=
  (chi_cont.integral_hasStrictDerivAt 0 v).hasDerivAt

lemma deriv_psi : deriv psi = chi := funext fun v => (psi_hasDerivAt v).deriv

lemma psi_contDiff : ContDiff ℝ 2 psi := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun v => (psi_hasDerivAt v).differentiableAt, by simp, ?_⟩
  rw [deriv_psi]; exact chi_contDiff

lemma psi_of_le {v : ℝ} (h : v ≤ 1) : psi v = v := by
  unfold psi
  rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) (fun u hu => chi_of_le
    (le_trans hu.2 (max_le zero_le_one h)))]
  simp

lemma psi_nonneg {v : ℝ} (hv : 0 ≤ v) : 0 ≤ psi v :=
  intervalIntegral.integral_nonneg hv (fun u _ => chi_nonneg u)

lemma psi_le {v : ℝ} (hv : 0 ≤ v) : psi v ≤ v := by
  have := intervalIntegral.integral_mono_on hv (chi_cont.intervalIntegrable 0 v)
    (continuous_const.intervalIntegrable (μ := volume) 0 v) (fun u _ => chi_le_one u)
  simpa [psi] using this

lemma psi_le_two {v : ℝ} (hv : 0 ≤ v) : psi v ≤ 2 := by
  rcases le_or_gt v 2 with h | h
  · linarith [psi_le hv]
  · have hadd : psi 2 + ∫ u in (2 : ℝ)..v, chi u = psi v :=
      intervalIntegral.integral_add_adjacent_intervals (chi_cont.intervalIntegrable _ _)
        (chi_cont.intervalIntegrable _ _)
    have h0 : ∫ u in (2 : ℝ)..v, chi u = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun u hu => chi_of_ge
        (le_trans (le_min le_rfl h.le) hu.1))]
      simp
    have := psi_le (show (0 : ℝ) ≤ 2 by norm_num)
    linarith

lemma psi_sub_le {v : ℝ} (hv : 0 ≤ v) : psi v - chi v * v ≤ v ^ 2 := by
  rcases le_or_gt v 1 with h | h
  · rw [psi_of_le h, chi_of_le h]; nlinarith
  · have h1 := psi_le hv
    have h2 : 0 ≤ chi v * v := mul_nonneg (chi_nonneg v) hv
    nlinarith

lemma psi_ge {v : ℝ} (hv : 0 ≤ v) : v - v ^ 2 ≤ psi v := by
  rcases le_or_gt v 1 with h | h
  · rw [psi_of_le h]; nlinarith
  · have := psi_nonneg hv; nlinarith

/-- Comparison: if `z(t) − z(s) ≤ −c∫ₛᵗ z + δ(t−s)` on `[0,T]` then `z(T) ≤ max(z 0, 0) + δT`. -/
lemma comparison (z : ℝ → ℝ) (c δ T : ℝ) (hc : 0 ≤ c) (hδ : 0 ≤ δ) (hT : 0 ≤ T)
    (hz : ContinuousOn z (Icc 0 T))
    (h : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → z t - z s ≤ -c * (∫ r in s..t, z r) + δ * (t - s)) :
    z T ≤ max (z 0) 0 + δ * T := by
  set a := max (z 0) 0 with ha
  set S := Icc 0 T ∩ z ⁻¹' Iic a with hS
  have hSc : IsClosed S := hz.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, hT⟩, show z 0 ≤ a from le_max_left _ _⟩
  have hbdd : BddAbove S := ⟨T, fun s hs => hs.1.2⟩
  set s₀ := sSup S with hs₀
  have hs₀S : s₀ ∈ S := hSc.csSup_mem ⟨0, h0S⟩ hbdd
  by_cases hTa : z T ≤ a
  · nlinarith
  have hgt : ∀ r ∈ Ioc s₀ T, a < z r := by
    intro r hr
    by_contra hcon
    push Not at hcon
    have : r ∈ S := ⟨⟨le_trans hs₀S.1.1 hr.1.le, hr.2⟩, hcon⟩
    have := le_csSup hbdd this
    linarith [hr.1]
  have hint : 0 ≤ ∫ r in s₀..T, z r := by
    rw [intervalIntegral.integral_of_le hs₀S.1.2]
    exact setIntegral_nonneg measurableSet_Ioc fun u hu =>
      le_of_lt (lt_of_le_of_lt (le_max_right _ _) (hgt u hu))
  have := h s₀ T hs₀S.1.1 hs₀S.1.2 le_rfl
  have hz0 : z s₀ ≤ a := hs₀S.2
  have : δ * (T - s₀) ≤ δ * T := mul_le_mul_of_nonneg_left (by linarith [hs₀S.1.1]) hδ
  nlinarith [mul_nonneg hc hint]

/-- The solution of `w' = k − c w`, `w(0) = A`. -/
noncomputable def wsol (c k A r : ℝ) : ℝ := Real.exp (-c * r) * A + k / c * (1 - Real.exp (-c * r))

lemma wsol_hasDerivAt (c k A r : ℝ) (hc : c ≠ 0) :
    HasDerivAt (wsol c k A) (k - c * wsol c k A r) r := by
  have he : HasDerivAt (fun r => Real.exp (-c * r)) (Real.exp (-c * r) * (-c)) r := by
    have := ((hasDerivAt_id r).const_mul (-c)).exp
    simpa using this
  have h := (he.mul_const A).add ((he.const_sub 1).const_mul (k / c))
  have hw : wsol c k A = (fun y => Real.exp (-c * y) * A) + fun y => k / c * (1 - Real.exp (-c * y)) := by
    funext y; rfl
  rw [hw]
  refine h.congr_deriv ?_
  show _ = k - c * (Real.exp (-c * r) * A + k / c * (1 - Real.exp (-c * r)))
  field_simp
  ring

lemma wsol_cont (c k A : ℝ) : Continuous (wsol c k A) := by
  unfold wsol; fun_prop

lemma wsol_sub (c k A : ℝ) (hc : c ≠ 0) (s t : ℝ) :
    wsol c k A t - wsol c k A s = ∫ r in s..t, (k - c * wsol c k A r) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => wsol_hasDerivAt c k A r hc)]
  exact (continuous_const.sub (continuous_const.mul (wsol_cont c k A))).intervalIntegrable _ _

end GPhNGIDiffusion.OccupationCLT.Lyap


open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace GPhNGIDiffusion.OccupationCLT.Lyap

open GPhNGIDiffusion.OccupationCLT

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- The natural filtration `F_s = σ(B_r : r ≤ s)`. -/
def natFilt (B : ℝ≥0 → Ω → E d) (hB : ∀ t, Measurable (B t)) : Filtration ℝ≥0 mΩ where
  seq s := ⨆ r : Set.Iic s, MeasurableSpace.comap (B r.1) inferInstance
  mono' s s' h := iSup_le fun r =>
    le_iSup_of_le (⟨r.1, le_trans r.2 h⟩ : Set.Iic s') le_rfl
  le' s := iSup_le fun r => (hB r.1).comap_le

lemma natFilt_B (B : ℝ≥0 → Ω → E d) (hB : ∀ t, Measurable (B t)) (s : ℝ≥0) :
    Measurable[natFilt B hB s] (B s) :=
  Measurable.of_comap_le
    (le_iSup (fun r : Set.Iic s => MeasurableSpace.comap (B r.1) inferInstance)
      ⟨s, Set.mem_Iic.2 le_rfl⟩)

lemma mat_apply (A : Matrix (Fin d) (Fin d) ℝ) (v : E d) (i : Fin d) :
    mat A v i = ∑ j, A i j * v j := by
  simp [mat, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]

lemma clm_expand (ℓ : E d →L[ℝ] ℝ) (v : E d) :
    ℓ v = ∑ l, v l * ℓ (EuclideanSpace.single l 1) := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v]
  simp [map_sum, map_smul]

lemma bdd_of_supp {F : Type*} [NormedAddCommGroup F] (φ : E d → F) (hφ : Continuous φ) (r : ℝ)
    (h : ∀ y, r < ‖y‖ → φ y = 0) : ∃ L, ∀ y, ‖φ y‖ ≤ L := by
  obtain ⟨L, hL⟩ := (isCompact_closedBall (0 : E d) r).exists_bound_of_continuousOn
    hφ.continuousOn
  refine ⟨max L 0, fun y => ?_⟩
  by_cases hy : ‖y‖ ≤ r
  · exact (hL y (by simpa using hy)).trans (le_max_left _ _)
  · rw [h y (lt_of_not_ge hy), norm_zero]; exact le_max_right _ _

lemma fderiv2_supp (f : E d → ℝ) (r : ℝ) (h : ∀ y, r < ‖y‖ → fderiv ℝ f y = 0) :
    ∀ y, r < ‖y‖ → fderiv ℝ (fderiv ℝ f) y = 0 := by
  intro y hy
  have hopen : IsOpen {z : E d | r < ‖z‖} := isOpen_lt continuous_const continuous_norm
  have : fderiv ℝ f =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [hopen.mem_nhds hy] with z hz using h z hz
  rw [this.fderiv_eq]; simp

lemma fderiv2_cont (f : E d → ℝ) (hf : ContDiff ℝ 2 f) : Continuous (fderiv ℝ (fderiv ℝ f)) := by
  have : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  exact this.continuous_fderiv (by norm_num)

lemma gen_cont (M : Model d) (f : E d → ℝ) (hf : ContDiff ℝ 2 f) : Continuous (M.gen f) := by
  have h1 : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
  have h2 := fderiv2_cont f hf
  have hg : Continuous M.g := (drift_lipschitz M).1.continuous
  unfold Model.gen
  refine (h1.clm_apply hg).add (continuous_const.mul ?_)
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun i' _ =>
    continuous_finsetSum _ fun j _ => ?_
  exact (((h2.clm_apply continuous_const).clm_apply continuous_const).mul
    continuous_const).mul continuous_const

lemma gen_supp (M : Model d) (f : E d → ℝ) (r : ℝ) (h : ∀ y, r < ‖y‖ → fderiv ℝ f y = 0) :
    ∀ y, r < ‖y‖ → M.gen f y = 0 := by
  intro y hy
  simp [Model.gen, h y hy, fderiv2_supp f r h y hy]

lemma B0_ae (P : Measure Ω) (B : ℝ≥0 → Ω → E d) (hB : EthierKurtz.IsStandardBrownian P B) :
    ∀ᵐ ω ∂P, B 0 ω = 0 := by
  have h : ∀ i, ∀ᵐ ω ∂P, B 0 ω i = 0 := fun i =>
    (hB.2.2.1 i).toIsPreBrownianReal.eval_zero_ae_eq_zero
  filter_upwards [ae_all_iff.2 h] with ω hω
  ext i; simpa using hω i

/-- Dynkin's formula for a bounded `C²` function whose gradient has compact support. -/
theorem dynkin_cs (M : Model d) (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → E d)
    (hB : EthierKurtz.IsStandardBrownian P B) (X : E d → ℝ≥0 → Ω → E d)
    (hsol : IsSolution M.g M.σ B X) (f : E d → ℝ) (hf : ContDiff ℝ 2 f) (Lf : ℝ)
    (hfb : ∀ y, |f y| ≤ Lf) (r : ℝ) (hsupp : ∀ y, r < ‖y‖ → fderiv ℝ f y = 0)
    (x : E d) (t : ℝ≥0) :
    ∫ ω, f (X x t ω) ∂P = f x + ∫ u in (0 : ℝ)..t.val, ∫ ω, M.gen f (X x u.toNNReal ω) ∂P := by
  have ht0 : (0 : ℝ) ≤ t.val := t.2
  set Fl := natFilt B hB.1 with hFl
  have hWF : ∀ s : ℝ≥0, Indep (Fl s)
      (MeasurableSpace.comap (fun ω (p : ℝ≥0 × Fin d) => B (s + p.1) ω p.2 - B s ω p.2)
        inferInstance) P := fun s => brownian_past_indep_future P B hB s
  have hFA : ∀ s : ℝ≥0, Measurable[Fl s] (B s) := natFilt_B B hB.1
  obtain ⟨ito1, ito2, ito3⟩ :=
    ManyServerQED.Scheduling.brownian_ito_formula_for_given_filtration hB Fl hWF hFA
  have hlip := (drift_lipschitz M).1
  obtain ⟨had, hmeasX, -⟩ := solution_adapted M.g M.Cop.toNNReal hlip M.σ B hB.1 X hsol x
  have hadF : ∀ s, Measurable[Fl s] (X x s) := had
  have hXc : ∀ ω, Continuous fun s => X x s ω := fun ω => (hsol x ω).1
  have hfd : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
  obtain ⟨Lg, hLg⟩ := bdd_of_supp (fderiv ℝ f) hfd r hsupp
  -- integrands of the Itô integrals of `∇f`
  set H' : Fin d → Fin d → ℝ≥0 → Ω → ℝ := fun i j s ω =>
    fderiv ℝ f (X x s ω) (EuclideanSpace.single i 1) * M.σ i j with hH'
  have hφc : ∀ i j, Continuous fun y : E d => fderiv ℝ f y (EuclideanSpace.single i 1) * M.σ i j :=
    fun i j => (hfd.clm_apply continuous_const).mul continuous_const
  have hH'cont : ∀ i j ω, Continuous fun s => H' i j s ω := fun i j ω =>
    (hφc i j).comp (hXc ω)
  have hH'meas : ∀ i j s, Measurable[Fl s] (H' i j s) := fun i j s =>
    (hφc i j).measurable.comp (hadF s)
  choose K hK using fun i j => ito1 j (H' i j) (hH'meas i j) (hH'cont i j)
  have hKbd : ∀ i j s ω, |H' i j s ω| ≤ Lg * |M.σ i j| := by
    intro i j s ω
    simp only [hH']
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have := (fderiv ℝ f (X x s ω)).le_opNorm (EuclideanSpace.single i 1)
    rw [EuclideanSpace.norm_single, norm_one, mul_one] at this
    rw [← Real.norm_eq_abs]
    exact this.trans (hLg _)
  have hKint : ∀ i j, Integrable (K i j t) P ∧ ∫ ω, K i j t ω ∂P = 0 := by
    intro i j
    obtain ⟨h1, -, h3⟩ := ito2 j (H' i j) (K i j) (hH'meas i j) (hH'cont i j) _ (hKbd i j)
      (hK i j) t
    exact ⟨h1.integrable one_le_two, h3⟩
  -- the semimartingale decomposition of `X` coordinatewise
  set H : Fin d → Fin d → ℝ≥0 → Ω → ℝ := fun i j _ _ => M.σ i j with hH
  set J : Fin d → Fin d → ℝ≥0 → Ω → ℝ := fun i j s ω => M.σ i j * (B s ω j - B 0 ω j) with hJ
  set b : Fin d → ℝ≥0 → Ω → ℝ := fun i s ω => M.g (X x s ω) i with hb
  have hgc : Continuous M.g := hlip.continuous
  have hgi : ∀ i, Continuous fun y : E d => M.g y i := fun i =>
    (continuous_apply i |>.comp (PiLp.continuous_ofLp 2 _)).comp hgc
  have hbc : ∀ i ω, Continuous fun s => b i s ω := fun i ω => (hgi i).comp (hXc ω)
  have hbm : ∀ i s, Measurable[Fl s] (b i s) := fun i s => (hgi i).measurable.comp (hadF s)
  have hJ' : ∀ i j, EthierKurtz.HasBrownianItoIntegral P Fl (fun s ω => B s ω j) (H i j) (J i j) :=
    fun i j => P37.ito_const P Fl (fun s ω => B s ω j) (M.σ i j)
  have hrep : ∀ᵐ ω ∂P, ∀ (s : ℝ≥0) (i : Fin d), X x s ω i = X x 0 ω i + (∑ j, J i j s ω) +
      ∫ u in (0 : ℝ)..s.val, b i u.toNNReal ω := by
    refine Eventually.of_forall fun ω s i => ?_
    have hs := (hsol x ω).2 s
    have h0 := (hsol x ω).2 0
    have hint : IntervalIntegrable (fun u : ℝ => M.g (X x u.toNNReal ω)) volume 0 s.val :=
      (hgc.comp ((hXc ω).comp continuous_real_toNNReal)).intervalIntegrable _ _
    have hcomm : ∫ u in (0 : ℝ)..s.val, M.g (X x u.toNNReal ω) i =
        (∫ u in (0 : ℝ)..s.val, M.g (X x u.toNNReal ω)) i :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).intervalIntegral_comp_comm hint
    rw [hs, h0]
    simp only [NNReal.coe_zero, intervalIntegral.integral_same, add_zero, hJ, hb]
    rw [PiLp.add_apply, PiLp.add_apply, PiLp.add_apply, mat_apply, mat_apply, hcomm]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring_nf
    exact add_right_comm _ _ _
  have hito := ito3 d (fun s => X x s) hmeasX hXc hadF H J b (fun _ _ _ => measurable_const)
    (fun _ _ _ => continuous_const) hJ' hbm hbc hrep f hf K hK t
  -- the generator term
  have hgen := gen_cont M f hf
  obtain ⟨Lφ, hLφ⟩ := bdd_of_supp (M.gen f) hgen r (gen_supp M f r hsupp)
  have hd2 := fderiv2_cont f hf
  have hpath : ∀ ω, (∑ i, ∫ u in (0 : ℝ)..t.val,
        fderiv ℝ f (X x u.toNNReal ω) (EuclideanSpace.single i 1) * b i u.toNNReal ω) +
      (1 / 2) * ∑ i, ∑ i', ∑ j, ∫ u in (0 : ℝ)..t.val,
        fderiv ℝ (fderiv ℝ f) (X x u.toNNReal ω) (EuclideanSpace.single i 1)
          (EuclideanSpace.single i' 1) * H i j u.toNNReal ω * H i' j u.toNNReal ω =
      ∫ u in (0 : ℝ)..t.val, M.gen f (X x u.toNNReal ω) := by
    intro ω
    have hcX : Continuous fun u : ℝ => X x u.toNNReal ω := (hXc ω).comp continuous_real_toNNReal
    have hA : ∀ i, Continuous fun u : ℝ =>
        fderiv ℝ f (X x u.toNNReal ω) (EuclideanSpace.single i 1) * b i u.toNNReal ω := fun i =>
      ((hfd.comp hcX).clm_apply continuous_const).mul ((hgi i).comp hcX)
    have hBc : ∀ i i' j, Continuous fun u : ℝ =>
        fderiv ℝ (fderiv ℝ f) (X x u.toNNReal ω) (EuclideanSpace.single i 1)
          (EuclideanSpace.single i' 1) * H i j u.toNNReal ω * H i' j u.toNNReal ω :=
      fun i i' j => ((((hd2.comp hcX).clm_apply continuous_const).clm_apply
        continuous_const).mul continuous_const).mul continuous_const
    have e1 : ∀ u : ℝ, M.gen f (X x u.toNNReal ω) =
        (∑ i, fderiv ℝ f (X x u.toNNReal ω) (EuclideanSpace.single i 1) * b i u.toNNReal ω) +
        (1 / 2) * ∑ i, ∑ i', ∑ j,
          fderiv ℝ (fderiv ℝ f) (X x u.toNNReal ω) (EuclideanSpace.single i 1)
            (EuclideanSpace.single i' 1) * H i j u.toNNReal ω * H i' j u.toNNReal ω := by
      intro u
      simp only [Model.gen, hb, hH]
      rw [clm_expand (fderiv ℝ f _) (M.g _)]
      congr 1
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    simp_rw [e1]
    have hS1 : Continuous fun u : ℝ => ∑ i,
        fderiv ℝ f (X x u.toNNReal ω) (EuclideanSpace.single i 1) * b i u.toNNReal ω :=
      continuous_finsetSum _ fun i _ => hA i
    have hS2 : Continuous fun u : ℝ => ∑ i, ∑ i', ∑ j,
        fderiv ℝ (fderiv ℝ f) (X x u.toNNReal ω) (EuclideanSpace.single i 1)
          (EuclideanSpace.single i' 1) * H i j u.toNNReal ω * H i' j u.toNNReal ω :=
      continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun i' _ =>
        continuous_finsetSum _ fun j _ => hBc i i' j
    have hS2' : Continuous fun u : ℝ => (1 / 2 : ℝ) * ∑ i, ∑ i', ∑ j,
        fderiv ℝ (fderiv ℝ f) (X x u.toNNReal ω) (EuclideanSpace.single i 1)
          (EuclideanSpace.single i' 1) * H i j u.toNNReal ω * H i' j u.toNNReal ω :=
      continuous_const.mul hS2
    rw [intervalIntegral.integral_add (hS1.intervalIntegrable _ _)
      (hS2'.intervalIntegrable _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finset_sum (fun i _ => (hA i).intervalIntegrable _ _),
      intervalIntegral.integral_finset_sum (fun i _ => (continuous_finsetSum _ fun i' _ =>
        continuous_finsetSum _ fun j _ => hBc i i' j).intervalIntegrable _ _)]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_finset_sum (fun i' _ => (continuous_finsetSum _ fun j _ =>
      hBc i i' j).intervalIntegrable _ _)]
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [intervalIntegral.integral_finset_sum (fun j _ => (hBc i i' j).intervalIntegrable _ _)]
  -- the a.s. identity
  set T : Ω → ℝ := fun ω => ∫ u in (0 : ℝ)..t.val, M.gen f (X x u.toNNReal ω) with hT
  have hae : ∀ᵐ ω ∂P, f (X x t ω) = f x + (∑ i, ∑ j, K i j t ω) + T ω := by
    filter_upwards [hito, B0_ae P B hB] with ω hω hB0
    have hX0 : X x 0 ω = x := by
      have := (hsol x ω).2 0
      rw [this, hB0]; simp
    rw [hω, hX0, add_assoc, hpath ω]
  -- measurability and boundedness of `T`
  have hjm : Measurable (Function.uncurry fun (u : ℝ) (ω : Ω) => M.gen f (X x u.toNNReal ω)) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun ω => hgen.comp ((hXc ω).comp continuous_real_toNNReal))
      (fun u => hgen.measurable.comp (hmeasX u.toNNReal))
  have hTm : Measurable T := by
    have hjm' : Measurable (fun q : Ω × ℝ => M.gen f (X x q.2.toNNReal q.1)) := by
      have h2 := hjm.comp (measurable_swap (α := Ω) (β := ℝ))
      exact h2
    have h := hjm'.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Set.Ioc 0 t.val))
    have : T = fun ω => ∫ u in Set.Ioc 0 t.val, M.gen f (X x u.toNNReal ω) := by
      ext ω; simp only [hT]; rw [intervalIntegral.integral_of_le ht0]
    rw [this]; exact h.measurable
  have hTb : ∀ ω, ‖T ω‖ ≤ Lφ * t.val := by
    intro ω
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t.val)
      (f := fun u => M.gen f (X x u.toNNReal ω)) (C := Lφ) (fun u _ => hLφ _)
    simp only [hT]
    simpa [abs_of_nonneg ht0, mul_comm] using this
  have hTint : Integrable T P := Integrable.of_bound hTm.aestronglyMeasurable _
    (Eventually.of_forall hTb)
  -- Fubini
  have : IsFiniteMeasure (volume.restrict (Set.uIoc (0 : ℝ) t.val)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hswap : ∫ u in (0 : ℝ)..t.val, ∫ ω, M.gen f (X x u.toNNReal ω) ∂P = ∫ ω, T ω ∂P := by
    rw [hT]
    refine intervalIntegral_integral_swap ?_
    exact Integrable.of_bound hjm.aestronglyMeasurable Lφ (Eventually.of_forall fun q => hLφ _)
  rw [hswap, integral_congr_ae hae, integral_add, integral_add, integral_const,
    integral_finsetSum]
  · simp only [probReal_univ, one_smul]
    rw [Finset.sum_eq_zero fun i _ => ?_]
    · ring
    · rw [integral_finsetSum _ fun j _ => (hKint i j).1]
      exact Finset.sum_eq_zero fun j _ => (hKint i j).2
  · exact fun i _ => integrable_finsetSum _ fun j _ => (hKint i j).1
  · exact integrable_const _
  · exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hKint i j).1
  · exact (integrable_const _).add
      (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hKint i j).1)
  · exact hTint

end GPhNGIDiffusion.OccupationCLT.Lyap


open MeasureTheory Filter Topology

namespace GPhNGIDiffusion.OccupationCLT.Lyap

open GPhNGIDiffusion.OccupationCLT

variable {d : ℕ}

/-- The truncation `f_N = N ψ(W/N)` of a Lyapunov function `W`. -/
noncomputable def fN (W : E d → ℝ) (N : ℝ) (y : E d) : ℝ := N * psi (N⁻¹ * W y)

lemma fN_hasFDerivAt (W : E d → ℝ) (hW : ContDiff ℝ 2 W) (N : ℝ) (hN : N ≠ 0) (y : E d) :
    HasFDerivAt (fN W N) (chi (N⁻¹ * W y) • fderiv ℝ W y) y := by
  have hW' : HasFDerivAt W (fderiv ℝ W y) y := (hW.differentiable (by norm_num) y).hasFDerivAt
  have h := ((psi_hasDerivAt (N⁻¹ * W y)).comp_hasFDerivAt y (hW'.const_mul N⁻¹)).const_mul N
  refine h.congr_fderiv ?_
  rw [smul_smul, smul_smul]
  congr 1
  field_simp

lemma fN_fderiv (W : E d → ℝ) (hW : ContDiff ℝ 2 W) (N : ℝ) (hN : N ≠ 0) :
    fderiv ℝ (fN W N) = fun y => chi (N⁻¹ * W y) • fderiv ℝ W y :=
  funext fun y => (fN_hasFDerivAt W hW N hN y).fderiv

lemma fN_contDiff (W : E d → ℝ) (hW : ContDiff ℝ 2 W) (N : ℝ) : ContDiff ℝ 2 (fN W N) :=
  contDiff_const.mul (psi_contDiff.comp (contDiff_const.mul hW))

lemma fN_fderiv2 (W : E d → ℝ) (hW : ContDiff ℝ 2 W) (N : ℝ) (hN : N ≠ 0) (y v w : E d) :
    fderiv ℝ (fderiv ℝ (fN W N)) y v w =
      deriv chi (N⁻¹ * W y) * (N⁻¹ * fderiv ℝ W y v) * fderiv ℝ W y w +
        chi (N⁻¹ * W y) * fderiv ℝ (fderiv ℝ W) y v w := by
  rw [fN_fderiv W hW N hN]
  have hW' : HasFDerivAt W (fderiv ℝ W y) y := (hW.differentiable (by norm_num) y).hasFDerivAt
  have hc := (chi_hasDerivAt (N⁻¹ * W y)).comp_hasFDerivAt y (hW'.const_mul N⁻¹)
  have hD : HasFDerivAt (fderiv ℝ W) (fderiv ℝ (fderiv ℝ W) y) y :=
    ((hW.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) y).hasFDerivAt
  have h : HasFDerivAt (fun z => chi (N⁻¹ * W z) • fderiv ℝ W z)
      (chi (N⁻¹ * W y) • fderiv ℝ (fderiv ℝ W) y +
        (deriv chi (N⁻¹ * W y) • (N⁻¹ • fderiv ℝ W y)).smulRight (fderiv ℝ W y)) y :=
    hc.smul hD
  rw [h.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply,
    smul_eq_mul, ContinuousLinearMap.smulRight_apply]
  ring

lemma fN_le (W : E d → ℝ) (hW0 : ∀ y, 0 ≤ W y) (N : ℝ) (hN : 0 < N) (y : E d) :
    fN W N y ≤ W y := by
  have hv : 0 ≤ N⁻¹ * W y := mul_nonneg (inv_nonneg.2 hN.le) (hW0 y)
  have := psi_le hv
  unfold fN
  calc N * psi (N⁻¹ * W y) ≤ N * (N⁻¹ * W y) := mul_le_mul_of_nonneg_left this hN.le
    _ = W y := by field_simp

lemma fN_nonneg (W : E d → ℝ) (hW0 : ∀ y, 0 ≤ W y) (N : ℝ) (hN : 0 < N) (y : E d) :
    0 ≤ fN W N y :=
  mul_nonneg hN.le (psi_nonneg (mul_nonneg (inv_nonneg.2 hN.le) (hW0 y)))

lemma fN_abs_le (W : E d → ℝ) (hW0 : ∀ y, 0 ≤ W y) (N : ℝ) (hN : 0 < N) (y : E d) :
    |fN W N y| ≤ 2 * N := by
  rw [abs_of_nonneg (fN_nonneg W hW0 N hN y)]
  have := psi_le_two (mul_nonneg (inv_nonneg.2 hN.le) (hW0 y))
  unfold fN; nlinarith

lemma fN_ge (W : E d → ℝ) (hW0 : ∀ y, 0 ≤ W y) (N : ℝ) (hN : 0 < N) (y : E d) :
    W y - W y ^ 2 / N ≤ fN W N y := by
  have hv : 0 ≤ N⁻¹ * W y := mul_nonneg (inv_nonneg.2 hN.le) (hW0 y)
  have := psi_ge hv
  unfold fN
  have h2 : W y - W y ^ 2 / N = N * (N⁻¹ * W y - (N⁻¹ * W y) ^ 2) := by field_simp
  rw [h2]
  exact mul_le_mul_of_nonneg_left this hN.le

lemma fN_supp (W : E d → ℝ) (hW : ContDiff ℝ 2 W)
    (hcoer : ∀ R : ℝ, ∃ r : ℝ, ∀ y, W y ≤ R → ‖y‖ ≤ r) (N : ℝ) (hN : 0 < N) :
    ∃ r, ∀ y, r < ‖y‖ → fderiv ℝ (fN W N) y = 0 := by
  obtain ⟨r, hr⟩ := hcoer (2 * N)
  refine ⟨r, fun y hy => ?_⟩
  rw [fN_fderiv W hW N hN.ne']
  have hW2 : 2 * N < W y := by
    by_contra h; push Not at h; exact absurd (hr y h) (not_le.2 hy)
  have : 2 ≤ N⁻¹ * W y := by
    rw [le_inv_mul_iff₀ hN]; linarith
  simp [chi_of_ge this]

lemma sum_sq_form (a : Fin d → ℝ) (σ : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ ∑ i, ∑ i', ∑ j, a i * a i' * σ i j * σ i' j := by
  have h : ∑ i, ∑ i', ∑ j, a i * a i' * σ i j * σ i' j = ∑ j, (∑ i, a i * σ i j) ^ 2 := by
    calc ∑ i, ∑ i', ∑ j, a i * a i' * σ i j * σ i' j
        = ∑ i, ∑ j, ∑ i', a i * a i' * σ i j * σ i' j :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ j, ∑ i, ∑ i', a i * a i' * σ i j * σ i' j := Finset.sum_comm
      _ = ∑ j, (∑ i, a i * σ i j) ^ 2 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [sq, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
          ring
  rw [h]
  exact Finset.sum_nonneg fun j _ => sq_nonneg _

lemma gen_fN_eq (M : Model d) (W : E d → ℝ) (hW : ContDiff ℝ 2 W) (N : ℝ) (hN : N ≠ 0)
    (y : E d) :
    M.gen (fN W N) y = chi (N⁻¹ * W y) * M.gen W y +
      (1 / 2) * (deriv chi (N⁻¹ * W y) * N⁻¹) * ∑ i, ∑ i', ∑ j,
        fderiv ℝ W y (EuclideanSpace.single i 1) * fderiv ℝ W y (EuclideanSpace.single i' 1) *
          M.σ i j * M.σ i' j := by
  unfold Model.gen
  simp only [fN_fderiv2 W hW N hN]
  simp only [fN_fderiv W hW N hN, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  set χ := chi (N⁻¹ * W y)
  set χ' := deriv chi (N⁻¹ * W y)
  have e : ∀ i i' j, (χ' * (N⁻¹ * fderiv ℝ W y (EuclideanSpace.single i 1)) *
        fderiv ℝ W y (EuclideanSpace.single i' 1) +
      χ * fderiv ℝ (fderiv ℝ W) y (EuclideanSpace.single i 1) (EuclideanSpace.single i' 1)) *
        M.σ i j * M.σ i' j =
      χ * (fderiv ℝ (fderiv ℝ W) y (EuclideanSpace.single i 1) (EuclideanSpace.single i' 1) *
        M.σ i j * M.σ i' j) +
      χ' * N⁻¹ * (fderiv ℝ W y (EuclideanSpace.single i 1) *
        fderiv ℝ W y (EuclideanSpace.single i' 1) * M.σ i j * M.σ i' j) := by
    intro i i' j; ring
  simp_rw [e, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

lemma gen_fN_le (M : Model d) (W : E d → ℝ) (hW : ContDiff ℝ 2 W) (hW0 : ∀ y, 0 ≤ W y)
    (N : ℝ) (hN : 0 < N) (c k : ℝ) (hc : 0 ≤ c) (hk : 0 ≤ k)
    (hgen : ∀ y, M.gen W y ≤ -c * W y + k) (y : E d) :
    M.gen (fN W N) y ≤ k - c * fN W N y + c * (W y ^ 2 / N) := by
  rw [gen_fN_eq M W hW N hN.ne']
  set v := N⁻¹ * W y with hv
  have hv0 : 0 ≤ v := mul_nonneg (inv_nonneg.2 hN.le) (hW0 y)
  have hS := sum_sq_form (fun i => fderiv ℝ W y (EuclideanSpace.single i 1)) M.σ
  have h2 : (1 / 2) * (deriv chi v * N⁻¹) * ∑ i, ∑ i', ∑ j,
        fderiv ℝ W y (EuclideanSpace.single i 1) * fderiv ℝ W y (EuclideanSpace.single i' 1) *
          M.σ i j * M.σ i' j ≤ 0 := by
    have : deriv chi v * N⁻¹ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (deriv_chi_nonpos v) (inv_nonneg.2 hN.le)
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hS
  have h1 : chi v * M.gen W y ≤ chi v * (-c * W y + k) :=
    mul_le_mul_of_nonneg_left (hgen y) (chi_nonneg v)
  have h3 : chi v * k ≤ k := mul_le_of_le_one_left hk (chi_le_one v)
  have h4 : fN W N y - chi v * W y ≤ W y ^ 2 / N := by
    have := psi_sub_le hv0
    have e1 : fN W N y - chi v * W y = N * (psi v - chi v * v) := by
      simp only [fN, hv]; field_simp
    have e2 : W y ^ 2 / N = N * v ^ 2 := by simp only [hv]; field_simp
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left this hN.le
  nlinarith [mul_le_mul_of_nonneg_left h4 hc]

end GPhNGIDiffusion.OccupationCLT.Lyap


open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace GPhNGIDiffusion.OccupationCLT.Lyap

open GPhNGIDiffusion.OccupationCLT

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

lemma Cop_nonneg (M : Model d) : 0 ≤ M.Cop := by unfold Model.Cop; positivity

lemma g_growth (M : Model d) (y : E d) : ‖M.g y‖ ≤ ‖M.g 0‖ + M.Cop * ‖y‖ := by
  have h := (drift_lipschitz M).1.norm_sub_le y 0
  rw [Real.coe_toNNReal _ (Cop_nonneg M), sub_zero] at h
  have := norm_sub_norm_le (M.g y) (M.g 0)
  linarith

lemma exp_cont (P : Measure Ω) [IsProbabilityMeasure P] (X : E d → ℝ≥0 → Ω → E d) (x : E d)
    (hXm : ∀ s, Measurable (X x s)) (hXc : ∀ ω, Continuous fun s => X x s ω)
    (φ : E d → ℝ) (hφ : Continuous φ) (L : ℝ) (hL : ∀ y, |φ y| ≤ L) :
    Continuous fun r : ℝ => ∫ ω, φ (X x r.toNNReal ω) ∂P :=
  continuous_of_dominated (bound := fun _ => L)
    (fun r => (hφ.measurable.comp (hXm _)).aestronglyMeasurable)
    (fun r => Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hL _)
    (integrable_const L)
    (Eventually.of_forall fun ω => hφ.comp ((hXc ω).comp continuous_real_toNNReal))

lemma W2_bound (M : Model d) (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → E d)
    (hB : EthierKurtz.IsStandardBrownian P B) (X : E d → ℝ≥0 → Ω → E d)
    (hsol : IsSolution M.g M.σ B X) (hXm : ∀ x s, Measurable (X x s))
    (W : E d → ℝ) (hWc : Continuous W) (hW0 : ∀ y, 0 ≤ W y)
    (m : ℕ) (hm : 1 ≤ m) (Cw : ℝ) (hpoly : ∀ y, W y ≤ Cw * (1 + ‖y‖ ^ m)) (x : E d) (T : ℝ) :
    ∃ CT, 0 ≤ CT ∧ ∀ s : ℝ≥0, (s : ℝ) ≤ T →
      Integrable (fun ω => W (X x s ω) ^ 2) P ∧ ∫ ω, W (X x s ω) ^ 2 ∂P ≤ CT := by
  obtain ⟨Cm, hCm, hmom⟩ := solution_moments P B hB M.g ‖M.g 0‖ M.Cop (norm_nonneg _)
    (Cop_nonneg M) (g_growth M) M.σ X hsol (2 * m) (by omega)
  set CT := 2 * Cw ^ 2 * (1 + Real.exp (Cm * |T|) * (‖x‖ ^ (2 * m) + 1)) with hCTdef
  refine ⟨CT, by positivity, fun s hs => ?_⟩
  have hY : Measurable (X x s) := hXm x s
  set Y := fun ω => ‖X x s ω‖ ^ (2 * m) with hYdef
  have hYm : Measurable Y := hY.norm.pow_const _
  have hlin : ∫⁻ ω, ENNReal.ofReal (Y ω) ∂P ≤
      ENNReal.ofReal (Real.exp (Cm * s) * (‖x‖ ^ (2 * m) + 1)) := by
    have : ∀ ω, ENNReal.ofReal (Y ω) = ‖X x s ω‖ₑ ^ (2 * m) := by
      intro ω
      rw [hYdef]; simp only
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm_eq_enorm]
    simp_rw [this]
    exact hmom x s
  have hYint : Integrable Y P := by
    refine ⟨hYm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ω => by positivity)]
    exact lt_of_le_of_lt hlin ENNReal.ofReal_lt_top
  have hYle : ∫ ω, Y ω ∂P ≤ Real.exp (Cm * |T|) * (‖x‖ ^ (2 * m) + 1) := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω => by positivity)
      hYm.aestronglyMeasurable]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (hlin.trans ?_)
    refine ENNReal.ofReal_le_ofReal ?_
    have : Cm * s ≤ Cm * |T| := mul_le_mul_of_nonneg_left (hs.trans (le_abs_self T)) hCm.le
    gcongr
  have hpt : ∀ ω, W (X x s ω) ^ 2 ≤ 2 * Cw ^ 2 * (1 + Y ω) := by
    intro ω
    set y := X x s ω
    have h1 := hpoly y
    have h0 := hW0 y
    have h2 : W y ^ 2 ≤ (Cw * (1 + ‖y‖ ^ m)) ^ 2 := pow_le_pow_left₀ h0 h1 2
    have h3 : (Cw * (1 + ‖y‖ ^ m)) ^ 2 ≤ 2 * Cw ^ 2 * (1 + ‖y‖ ^ (2 * m)) := by
      have e : ‖y‖ ^ (2 * m) = (‖y‖ ^ m) ^ 2 := by rw [← pow_mul, mul_comm]
      rw [e]
      nlinarith [sq_nonneg (‖y‖ ^ m - 1), sq_nonneg Cw, mul_nonneg (sq_nonneg Cw)
        (sq_nonneg (‖y‖ ^ m - 1))]
    exact h2.trans h3
  have hdom : Integrable (fun ω => 2 * Cw ^ 2 * (1 + Y ω)) P :=
    ((integrable_const 1).add hYint).const_mul _
  have hW2m : Measurable fun ω => W (X x s ω) ^ 2 := (hWc.measurable.comp hY).pow_const 2
  have hint : Integrable (fun ω => W (X x s ω) ^ 2) P :=
    hdom.mono' hW2m.aestronglyMeasurable (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt ω)
  refine ⟨hint, ?_⟩
  calc ∫ ω, W (X x s ω) ^ 2 ∂P ≤ ∫ ω, 2 * Cw ^ 2 * (1 + Y ω) ∂P :=
        integral_mono hint hdom hpt
    _ = 2 * Cw ^ 2 * (1 + ∫ ω, Y ω ∂P) := by
        rw [integral_const_mul, integral_add (integrable_const 1) hYint, integral_const]
        simp
    _ ≤ CT := by
        rw [hCTdef]
        gcongr

end GPhNGIDiffusion.OccupationCLT.Lyap


open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace GPhNGIDiffusion.OccupationCLT.Lyap

open GPhNGIDiffusion.OccupationCLT

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- The bound for the truncation `f_N` at a fixed level `N`. -/
lemma key_N (M : Model d) (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → E d)
    (hB : EthierKurtz.IsStandardBrownian P B) (X : E d → ℝ≥0 → Ω → E d)
    (hsol : IsSolution M.g M.σ B X) (hXm : ∀ x s, Measurable (X x s))
    (W : E d → ℝ) (hW : ContDiff ℝ 2 W) (hW0 : ∀ y, 0 ≤ W y)
    (hcoer : ∀ R : ℝ, ∃ r : ℝ, ∀ y, W y ≤ R → ‖y‖ ≤ r)
    (c k : ℝ) (hc : 0 < c) (hk : 0 ≤ k) (hgen : ∀ y, M.gen W y ≤ -c * W y + k)
    (x : E d) (T : ℝ) (hT : 0 ≤ T) (CT : ℝ) (hCT0 : 0 ≤ CT)
    (hCT : ∀ s : ℝ≥0, (s : ℝ) ≤ T →
      Integrable (fun ω => W (X x s ω) ^ 2) P ∧ ∫ ω, W (X x s ω) ^ 2 ∂P ≤ CT)
    (N : ℝ) (hN : 0 < N) :
    ∫ ω, fN W N (X x T.toNNReal ω) ∂P ≤ wsol c k (W x) T + c * CT / N * T := by
  have hXc : ∀ ω, Continuous fun s => X x s ω := fun ω => (hsol x ω).1
  set f := fN W N with hfdef
  have hf : ContDiff ℝ 2 f := fN_contDiff W hW N
  have hfc : Continuous f := hf.continuous
  obtain ⟨r, hr⟩ := fN_supp W hW hcoer N hN
  have hgc := gen_cont M f hf
  obtain ⟨Lg, hLg⟩ := bdd_of_supp (M.gen f) hgc r (gen_supp M f r hr)
  set u : ℝ → ℝ := fun s => ∫ ω, f (X x s.toNNReal ω) ∂P with hu
  set G : ℝ → ℝ := fun s => ∫ ω, M.gen f (X x s.toNNReal ω) ∂P with hG
  have hucont : Continuous u :=
    exp_cont P X x (hXm x) hXc f hfc (2 * N) (fN_abs_le W hW0 N hN)
  have hGcont : Continuous G :=
    exp_cont P X x (hXm x) hXc (M.gen f) hgc Lg (fun y => by
      rw [← Real.norm_eq_abs]; exact hLg y)
  have hdyn : ∀ s, 0 ≤ s → u s = f x + ∫ q in (0 : ℝ)..s, G q := by
    intro s hs
    have h := dynkin_cs M P B hB X hsol f hf (2 * N) (fN_abs_le W hW0 N hN) r hr x s.toNNReal
    have hv : (s.toNNReal).val = s := Real.coe_toNNReal s hs
    rw [hv] at h
    exact h
  have hdiff : ∀ s t, 0 ≤ s → s ≤ t → u t - u s = ∫ q in s..t, G q := by
    intro s t hs hst
    rw [hdyn t (hs.trans hst), hdyn s hs]
    rw [add_sub_add_left_eq_sub, intervalIntegral.integral_interval_sub_left
      (hGcont.intervalIntegrable _ _) (hGcont.intervalIntegrable _ _)]
  set δ := c * CT / N with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hGle : ∀ s, 0 ≤ s → s ≤ T → G s ≤ k - c * u s + δ := by
    intro s hs hsT
    have hsT' : ((s.toNNReal : ℝ≥0) : ℝ) ≤ T := by rw [Real.coe_toNNReal s hs]; exact hsT
    obtain ⟨hW2i, hW2b⟩ := hCT s.toNNReal hsT'
    have hfi : Integrable (fun ω => f (X x s.toNNReal ω)) P :=
      Integrable.of_bound (hfc.measurable.comp (hXm x _)).aestronglyMeasurable (2 * N)
        (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs]; exact fN_abs_le W hW0 N hN _)
    have hgi : Integrable (fun ω => M.gen f (X x s.toNNReal ω)) P :=
      Integrable.of_bound (hgc.measurable.comp (hXm x _)).aestronglyMeasurable Lg
        (Eventually.of_forall fun ω => hLg _)
    have hRi : Integrable (fun ω => k + (-c) * f (X x s.toNNReal ω) +
        (c / N) * W (X x s.toNNReal ω) ^ 2) P :=
      ((integrable_const k).add (hfi.const_mul _)).add (hW2i.const_mul _)
    have hmono : G s ≤ ∫ ω, (k + (-c) * f (X x s.toNNReal ω) +
        (c / N) * W (X x s.toNNReal ω) ^ 2) ∂P := by
      refine integral_mono hgi hRi fun ω => ?_
      have := gen_fN_le M W hW hW0 N hN c k hc.le hk hgen (X x s.toNNReal ω)
      simp only [hfdef]
      have e : c * (W (X x s.toNNReal ω) ^ 2 / N) = c / N * W (X x s.toNNReal ω) ^ 2 := by ring
      linarith
    have hA1 : Integrable (fun ω => (-c) * f (X x s.toNNReal ω)) P := hfi.const_mul _
    have hA : Integrable (fun ω => k + (-c) * f (X x s.toNNReal ω)) P :=
      (integrable_const k).add hA1
    have hC : Integrable (fun ω => (c / N) * W (X x s.toNNReal ω) ^ 2) P := hW2i.const_mul _
    rw [integral_add hA hC, integral_add (integrable_const k) hA1, integral_const,
      integral_const_mul, integral_const_mul] at hmono
    simp only [probReal_univ, one_smul] at hmono
    have : c / N * ∫ ω, W (X x s.toNNReal ω) ^ 2 ∂P ≤ δ := by
      rw [hδ, mul_div_right_comm]
      exact mul_le_mul_of_nonneg_left hW2b (by positivity)
    simp only [hu]
    linarith
  set w := wsol c k (W x) with hw
  set z : ℝ → ℝ := fun s => u s - w s with hz
  have hwc : Continuous w := wsol_cont c k (W x)
  have hzc : Continuous z := hucont.sub hwc
  have hcomp : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
      z t - z s ≤ -c * (∫ q in s..t, z q) + δ * (t - s) := by
    intro s t hs hst htT
    have h1 : z t - z s = (∫ q in s..t, G q) - ∫ q in s..t, (k - c * w q) := by
      simp only [hz]
      rw [← hdiff s t hs hst, ← wsol_sub c k (W x) hc.ne' s t]
      ring
    have h2 : (∫ q in s..t, G q) ≤ ∫ q in s..t, (k - c * u q + δ) :=
      intervalIntegral.integral_mono_on hst (hGcont.intervalIntegrable _ _)
        ((continuous_const.sub (continuous_const.mul hucont)).add continuous_const
          |>.intervalIntegrable _ _)
        (fun q hq => hGle q (hs.trans hq.1) (hq.2.trans htT))
    have h3 : (∫ q in s..t, (k - c * u q + δ)) - ∫ q in s..t, (k - c * w q) =
        -c * (∫ q in s..t, z q) + δ * (t - s) := by
      have hi1 : IntervalIntegrable (fun q => k - c * u q + δ) MeasureTheory.volume s t :=
        ((continuous_const.sub (continuous_const.mul hucont)).add continuous_const)
          |>.intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun q => k - c * w q) MeasureTheory.volume s t :=
        (continuous_const.sub (continuous_const.mul hwc)).intervalIntegrable _ _
      rw [← intervalIntegral.integral_sub hi1 hi2]
      have e : (fun q => k - c * u q + δ - (k - c * w q)) = fun q => -c * z q + δ := by
        funext q; simp only [hz]; ring
      have hi3 : IntervalIntegrable (fun q => -c * z q) MeasureTheory.volume s t :=
        (continuous_const.mul hzc).intervalIntegrable _ _
      rw [e, intervalIntegral.integral_add hi3 intervalIntegrable_const,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const]
      simp only [smul_eq_mul]
      ring
    linarith
  have hcmp := comparison z c δ T hc.le hδ0 hT hzc.continuousOn hcomp
  have hz0 : z 0 ≤ 0 := by
    have hu0 : u 0 = f x := by
      rw [hdyn 0 le_rfl, intervalIntegral.integral_same, add_zero]
    have hw0 : w 0 = W x := by simp [hw, wsol]
    simp only [hz]
    rw [hu0, hw0]
    exact sub_nonpos.2 (fN_le W hW0 N hN x)
  rw [max_eq_right hz0] at hcmp
  simp only [hz] at hcmp
  have : u T ≤ w T + δ * T := by linarith
  simpa [hu, hδ] using this

/-- **Lyapunov moment bound** (Lemma A.2, (A.10)): if `W ≥ 0` is `C²`, coercive, of polynomial
growth and `𝒜W ≤ −cW + k`, then `E W(X^x_t) ≤ e^{−ct} W(x) + (k/c)(1 − e^{−ct})`. -/
theorem lyapunov_moment (M : Model d) (P : Measure Ω) (B : ℝ≥0 → Ω → E d)
    (X : E d → ℝ≥0 → Ω → E d) (hX : IsDiffusion M P B X)
    (W : E d → ℝ) (hW : ContDiff ℝ 2 W) (hW0 : ∀ y, 0 ≤ W y)
    (hcoer : ∀ R : ℝ, ∃ r : ℝ, ∀ y, W y ≤ R → ‖y‖ ≤ r)
    (m : ℕ) (hm : 1 ≤ m) (Cw : ℝ) (hpoly : ∀ y, W y ≤ Cw * (1 + ‖y‖ ^ m))
    (c k : ℝ) (hc : 0 < c) (hk : 0 ≤ k) (hgen : ∀ y, M.gen W y ≤ -c * W y + k)
    (x : E d) (t : ℝ≥0) :
    Integrable (fun ω => W (X x t ω)) P ∧
      ∫ ω, W (X x t ω) ∂P ≤
        Real.exp (-c * t) * W x + k / c * (1 - Real.exp (-c * t)) := by
  obtain ⟨hP, hB, hsol⟩ := hX
  have hXm : ∀ x s, Measurable (X x s) := fun x =>
    (solution_adapted M.g M.Cop.toNNReal (drift_lipschitz M).1 M.σ B hB.1 X hsol x).2.1
  set T : ℝ := (t : ℝ) with hTdef
  have hT : 0 ≤ T := t.2
  have hWc : Continuous W := hW.continuous
  obtain ⟨CT, hCT0, hCT⟩ := W2_bound M P B hB X hsol hXm W hWc hW0 m hm Cw hpoly x T
  have htT : ((t : ℝ≥0) : ℝ) ≤ T := le_rfl
  obtain ⟨hW2i, hW2b⟩ := hCT t htT
  have hWm : Measurable fun ω => W (X x t ω) := hWc.measurable.comp (hXm x t)
  have hWint : Integrable (fun ω => W (X x t ω)) P :=
    ((integrable_const (1 : ℝ)).add hW2i).mono' hWm.aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hW0 _)]
        show W (X x t ω) ≤ 1 + W (X x t ω) ^ 2
        nlinarith [sq_nonneg (W (X x t ω) - 1)])
  refine ⟨hWint, ?_⟩
  have htN : T.toNNReal = t := by rw [hTdef]; exact Real.toNNReal_coe
  have key : ∀ n : ℕ, ∫ ω, W (X x t ω) ∂P ≤
      wsol c k (W x) T + (c * CT * T + CT) * (1 / ((n : ℝ) + 1)) := by
    intro n
    set N : ℝ := (n : ℝ) + 1 with hNdef
    have hN : 0 < N := by positivity
    have h1 := key_N M P B hB X hsol hXm W hW hW0 hcoer c k hc hk hgen x T hT CT hCT0 hCT N hN
    rw [htN] at h1
    have hfi : Integrable (fun ω => fN W N (X x t ω)) P :=
      Integrable.of_bound ((fN_contDiff W hW N).continuous.measurable.comp (hXm x t)).aestronglyMeasurable
        (2 * N) (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs]; exact fN_abs_le W hW0 N hN _)
    have h2 : ∫ ω, W (X x t ω) ∂P ≤ ∫ ω, (fN W N (X x t ω) + (1 / N) * W (X x t ω) ^ 2) ∂P := by
      refine integral_mono hWint (hfi.add (hW2i.const_mul _)) fun ω => ?_
      have := fN_ge W hW0 N hN (X x t ω)
      have e : W (X x t ω) ^ 2 / N = 1 / N * W (X x t ω) ^ 2 := by ring
      simp only
      linarith
    rw [integral_add hfi (hW2i.const_mul _), integral_const_mul] at h2
    have h3 : 1 / N * ∫ ω, W (X x t ω) ^ 2 ∂P ≤ 1 / N * CT :=
      mul_le_mul_of_nonneg_left hW2b (by positivity)
    have e : c * CT / N * T + 1 / N * CT = (c * CT * T + CT) * (1 / N) := by
      field_simp
    linarith
  have hlim : Tendsto (fun n : ℕ => wsol c k (W x) T + (c * CT * T + CT) * (1 / ((n : ℝ) + 1)))
      atTop (𝓝 (wsol c k (W x) T)) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (c * CT * T + CT)
    rw [mul_zero] at this
    simpa using tendsto_const_nhds.add this
  have := ge_of_tendsto' hlim key
  simpa [wsol, hTdef] using this

end GPhNGIDiffusion.OccupationCLT.Lyap

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

theorem solution {d : ℕ} (M : GPhNGIDiffusion.OccupationCLT.Model d) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (B : ℝ≥0 → Ω → GPhNGIDiffusion.OccupationCLT.E d)
    (X : GPhNGIDiffusion.OccupationCLT.E d → ℝ≥0 → Ω → GPhNGIDiffusion.OccupationCLT.E d)
    (hX : GPhNGIDiffusion.OccupationCLT.IsDiffusion M P B X)
    (W : GPhNGIDiffusion.OccupationCLT.E d → ℝ) (hW : ContDiff ℝ 2 W) (hW0 : ∀ y, 0 ≤ W y)
    (hcoer : ∀ R : ℝ, ∃ r : ℝ, ∀ y, W y ≤ R → ‖y‖ ≤ r)
    (m : ℕ) (hm : 1 ≤ m) (Cw : ℝ) (hpoly : ∀ y, W y ≤ Cw * (1 + ‖y‖ ^ m))
    (c k : ℝ) (hc : 0 < c) (hk : 0 ≤ k) (hgen : ∀ y, M.gen W y ≤ -c * W y + k)
    (x : GPhNGIDiffusion.OccupationCLT.E d) (t : ℝ≥0) :
    Integrable (fun ω => W (X x t ω)) P ∧
      ∫ ω, W (X x t ω) ∂P ≤
        Real.exp (-c * t) * W x + k / c * (1 - Real.exp (-c * t)) :=
  GPhNGIDiffusion.OccupationCLT.Lyap.lyapunov_moment M P B X hX W hW hW0 hcoer m hm Cw hpoly c k hc hk hgen x t
