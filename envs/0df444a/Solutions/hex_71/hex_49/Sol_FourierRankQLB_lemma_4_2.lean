-- Prove2me | solution 1 for FourierRankQLB.lemma_4_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T06:45:38.393877+00:00
-- url     : https://prove2.me/submissions/696097b2-739e-4697-b1d8-5c9ddfdb8e53

import Mathlib
import Definitions.hex_44.hex_5d.Def_FourierRankQLB_phase
import Definitions.hex_c9.hex_cf.Def_FourierRankQLB_Vr

open MeasureTheory Filter Matrix Finset
open scoped Topology

open FourierRankQLB

namespace StepApprox

/-- the clipped ramp, `-1` on `(-∞,0]`, `1` on `[1/(k+1), ∞)` -/
noncomputable def ramp (k : ℕ) (u : ℝ) : ℝ := max (-1) (min 1 (2 * ((k : ℝ) + 1) * u - 1))

lemma ramp_continuous (k : ℕ) : Continuous (ramp k) := by
  unfold ramp; fun_prop

lemma abs_ramp_le (k : ℕ) (u : ℝ) : |ramp k u| ≤ 1 := by
  unfold ramp; rw [abs_le]; constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_left _ _)

/-- a trigonometric polynomial with frequencies `ω j`, `|j| ≤ N` -/
noncomputable def trig (N : ℕ) (c : ℤ → ℂ) (ω : ℝ) (u : ℝ) : ℂ :=
  ∑ j ∈ Icc (-(N : ℤ)) N, c j * Complex.exp (Complex.I * ((ω * j : ℝ) : ℂ) * (u : ℂ))

lemma trig_continuous (N : ℕ) (c : ℤ → ℂ) (ω : ℝ) : Continuous (trig N c ω) := by
  unfold trig; fun_prop

lemma trig_extend {N M : ℕ} (hNM : N ≤ M) {c : ℤ → ℂ} (hc : ∀ j, j ∉ Icc (-(N : ℤ)) N → c j = 0)
    (ω u : ℝ) : trig M c ω u = trig N c ω u := by
  unfold trig
  symm
  apply Finset.sum_subset
  · intro j hj
    simp only [Finset.mem_Icc] at hj ⊢
    constructor <;> omega
  · intro j _ hj
    rw [hc j hj, zero_mul]

lemma base (k : ℕ) : ∃ (N : ℕ) (c : ℤ → ℂ), (∀ j, j ∉ Icc (-(N : ℤ)) N → c j = 0) ∧
    (∀ u, ‖trig N c (2 * Real.pi / (4 * ((k : ℝ) + 2))) u‖ ≤ 1) ∧
    ∀ u, |u| ≤ (k : ℝ) + 1 →
      ‖trig N c (2 * Real.pi / (4 * ((k : ℝ) + 2))) u - (ramp k u : ℂ)‖ ≤ 2 / ((k : ℝ) + 1) := by
  set T : ℝ := 4 * ((k : ℝ) + 2) with hT
  have hTpos : 0 < T := by positivity
  have : Fact (0 < T) := ⟨hTpos⟩
  set ε : ℝ := 1 / ((k : ℝ) + 1) with hε
  have hεpos : 0 < ε := by positivity
  let g : C(AddCircle T, ℂ) :=
    ⟨fun y => ((ramp k (T / (2 * Real.pi) * Real.arcsin ((fourier 1 y).im)) : ℝ) : ℂ), by
      have h1 : Continuous fun y : AddCircle T => (fourier 1 y).im :=
        Complex.continuous_im.comp (fourier 1).continuous
      exact Complex.continuous_ofReal.comp ((ramp_continuous k).comp
        (continuous_const.mul (Real.continuous_arcsin.comp h1)))⟩
  have hg_norm : ∀ y, ‖g y‖ ≤ 1 := by
    intro y
    change ‖((ramp k _ : ℝ) : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_ramp_le _ _
  have hg_coe : ∀ u : ℝ, |u| ≤ (k : ℝ) + 1 → g (u : AddCircle T) = (ramp k u : ℂ) := by
    intro u hu
    change ((ramp k (T / (2 * Real.pi) * Real.arcsin ((fourier 1 (u : AddCircle T)).im)) : ℝ) : ℂ)
      = (ramp k u : ℂ)
    congr 2
    have him : (fourier 1 (u : AddCircle T)).im = Real.sin (2 * Real.pi * u / T) := by
      rw [fourier_coe_apply]
      have : (2 * ↑Real.pi * Complex.I * ((1 : ℤ) : ℂ) * (u : ℂ) / (T : ℂ)) =
          ((2 * Real.pi * u / T : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.exp_ofReal_mul_I_im]
    rw [him]
    have hpi : 0 < Real.pi := Real.pi_pos
    have hb : |2 * Real.pi * u / T| ≤ Real.pi / 2 := by
      rw [abs_div, abs_of_pos hTpos, div_le_iff₀ hTpos, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi)]
      have : |u| ≤ T / 4 := by rw [hT]; linarith
      nlinarith
    rw [abs_le] at hb
    rw [Real.arcsin_sin hb.1 hb.2]
    field_simp
  -- approximate g by a trigonometric polynomial
  have hmem : g ∈ (Submodule.span ℂ (Set.range (@fourier T))).topologicalClosure := by
    rw [span_fourier_closure_eq_top]; trivial
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hmem
  obtain ⟨h, hh, hgh⟩ := Metric.mem_closure_iff.1 hmem ε hεpos
  obtain ⟨l, hl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 (SetLike.mem_coe.1 hh)
  set N : ℕ := l.support.sup Int.natAbs with hN
  have hsupp : ∀ j, j ∉ Icc (-(N : ℤ)) N → l j = 0 := by
    intro j hj
    by_contra hne
    apply hj
    have : j.natAbs ≤ N := Finset.le_sup (f := Int.natAbs) (Finsupp.mem_support_iff.2 hne)
    simp only [Finset.mem_Icc]
    constructor <;> omega
  have hnorm1 : ‖(1 + (ε : ℂ))‖ = 1 + ε := by
    rw [show (1 + (ε : ℂ)) = ((1 + ε : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hne : (1 + (ε : ℂ)) ≠ 0 := by
    intro h0; have := congrArg norm h0; rw [hnorm1, norm_zero] at this; linarith
  -- the polynomial equals `h / (1 + ε)` on the line
  have htrig : ∀ u : ℝ, trig N (fun j => l j / (1 + ε)) (2 * Real.pi / T) u
      = h (u : AddCircle T) / (1 + ε) := by
    intro u
    rw [← hl]
    simp only [trig, Finsupp.sum, ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.coe_smul,
      Pi.smul_apply, smul_eq_mul, Finset.sum_div]
    have hterm : ∀ j : ℤ, l j / (1 + (ε : ℂ)) *
        Complex.exp (Complex.I * ((2 * Real.pi / T * j : ℝ) : ℂ) * (u : ℂ))
        = l j * (fourier j) (u : AddCircle T) / (1 + ε) := by
      intro j
      rw [fourier_coe_apply]
      have : Complex.I * ((2 * Real.pi / T * j : ℝ) : ℂ) * (u : ℂ)
          = 2 * ↑Real.pi * Complex.I * (j : ℂ) * u / T := by
        push_cast; ring
      rw [this]; ring
    simp_rw [hterm]
    symm
    apply Finset.sum_subset
    · intro j hj
      by_contra hj'
      exact (Finsupp.mem_support_iff.1 hj) (hsupp j hj')
    · intro j _ hj
      rw [Finsupp.notMem_support_iff.1 hj]; simp
  have hh_norm : ∀ y, ‖h y‖ ≤ 1 + ε := by
    intro y
    have h1 : dist (g y) (h y) ≤ dist g h := ContinuousMap.dist_apply_le_dist y
    rw [dist_eq_norm] at h1
    have h2 : ‖h y‖ ≤ ‖g y‖ + ‖g y - h y‖ := by
      calc ‖h y‖ = ‖g y - (g y - h y)‖ := by congr 1; abel
        _ ≤ ‖g y‖ + ‖g y - h y‖ := norm_sub_le _ _
    linarith [hg_norm y]
  refine ⟨N, fun j => l j / (1 + ε), ?_, ?_, ?_⟩
  · intro j hj
    show l j / (1 + (ε : ℂ)) = 0
    rw [hsupp j hj, zero_div]
  · intro u
    rw [htrig u, norm_div, hnorm1, div_le_one (by linarith)]
    exact hh_norm _
  · intro u hu
    rw [htrig u, ← hg_coe u hu]
    have hd : ‖h (u : AddCircle T) - g u‖ < ε := by
      rw [← dist_eq_norm, dist_comm]; exact lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist _) hgh
    have hgn := hg_norm (u : AddCircle T)
    have key : h (u : AddCircle T) / (1 + ε) - g u = ((h u - g u) - (ε : ℂ) * g u) / (1 + ε) := by
      field_simp
      ring
    rw [key, norm_div, hnorm1, div_le_iff₀ (by linarith)]
    have h3 : ‖h (u : AddCircle T) - g u - (ε : ℂ) * g u‖ ≤ ‖h (u : AddCircle T) - g u‖ + ε * ‖g u‖ := by
      calc _ ≤ ‖h (u : AddCircle T) - g u‖ + ‖(ε : ℂ) * g u‖ := norm_sub_le _ _
        _ = _ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hεpos]
    have h4 : 2 / ((k : ℝ) + 1) = 2 * ε := by rw [hε]; ring
    rw [h4]
    nlinarith


theorem universal : ∃ (c : ℕ → ℤ → ℂ) (ω : ℕ → ℝ),
    (∀ a u, ‖trig a (c a) (ω a) u‖ ≤ 1) ∧
    ∀ u, Tendsto (fun a => trig a (c a) (ω a) u) atTop (𝓝 (if u ≤ 0 then (-1 : ℂ) else 1)) := by
  choose N c hc hb ha using base
  set ω₀ : ℕ → ℝ := fun k => 2 * Real.pi / (4 * ((k : ℝ) + 2)) with hω₀
  have hconv : ∀ u, Tendsto (fun k => trig (N k) (c k) (ω₀ k) u) atTop
      (𝓝 (if u ≤ 0 then (-1 : ℂ) else 1)) := by
    intro u
    rw [tendsto_iff_norm_sub_tendsto_zero]
    obtain ⟨K, hK⟩ := exists_nat_gt (max |u| (if u ≤ 0 then 0 else 1 / u))
    have hev : ∀ᶠ k in atTop, ‖trig (N k) (c k) (ω₀ k) u - (if u ≤ 0 then (-1 : ℂ) else 1)‖
        ≤ 2 / ((k : ℝ) + 1) := by
      filter_upwards [eventually_ge_atTop K] with k hk
      have hkK : (K : ℝ) ≤ k := by exact_mod_cast hk
      have hu : |u| ≤ (k : ℝ) + 1 := by
        have := le_max_left |u| (if u ≤ 0 then 0 else 1 / u); linarith
      have hramp : (ramp k u : ℂ) = (if u ≤ 0 then (-1 : ℂ) else 1) := by
        split_ifs with h0
        · have : ramp k u = -1 := by
            unfold ramp
            have : 2 * ((k : ℝ) + 1) * u - 1 ≤ -1 := by
              nlinarith [(by positivity : (0 : ℝ) ≤ k)]
            rw [max_eq_left]; exact le_trans (min_le_right _ _) this
          rw [this]; push_cast; ring
        · have hpos : 0 < u := lt_of_not_ge h0
          have : ramp k u = 1 := by
            unfold ramp
            have h1u : 1 / u < K := by
              have := lt_of_le_of_lt (le_max_right _ _) hK
              rw [if_neg h0] at this; exact this
            have : 1 ≤ 2 * ((k : ℝ) + 1) * u - 1 := by
              rw [div_lt_iff₀ hpos] at h1u
              nlinarith
            rw [min_eq_left this, max_eq_right (by norm_num)]
          rw [this]; push_cast; ring
      rw [← hramp]
      exact ha k u hu
    have h0 : Tendsto (fun k : ℕ => 2 / ((k : ℝ) + 1)) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
      rw [mul_zero] at this
      refine this.congr fun k => ?_
      ring
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hev h0
  let κ : ℕ → ℕ := fun a => Nat.findGreatest (fun k => N k ≤ a) a
  have hκ : Tendsto κ atTop atTop := by
    rw [tendsto_atTop]
    intro K
    rw [eventually_atTop]
    exact ⟨max K (N K), fun a ha =>
      Nat.le_findGreatest (le_of_max_le_left ha) (le_of_max_le_right ha)⟩
  have hκN : ∀ a, N 0 ≤ a → N (κ a) ≤ a := fun a ha =>
    Nat.findGreatest_spec (P := fun k => N k ≤ a) (Nat.zero_le a) ha
  refine ⟨fun a => if N (κ a) ≤ a then c (κ a) else 0, fun a => ω₀ (κ a), ?_, ?_⟩
  · intro a u
    by_cases h : N (κ a) ≤ a
    · simp only [h, if_true]
      rw [trig_extend h (hc (κ a))]
      exact hb _ u
    · simp only [h, if_false]
      simp [trig]
  · intro u
    refine Tendsto.congr' ?_ ((hconv u).comp hκ)
    filter_upwards [eventually_ge_atTop (N 0)] with a ha
    have h := hκN a ha
    simp only [Function.comp_apply, h, if_true]
    rw [trig_extend h (hc (κ a))]

end StepApprox

namespace L42Aux

lemma coe_continuous (d : ℕ) : Continuous fun Q : Od d => (Q : Matrix (Fin d) (Fin d) ℝ) :=
  continuous_subtype_val

lemma quadForm_continuous {d : ℕ} (q : Fin d → ℝ) :
    Continuous fun Q : Od d => q ⬝ᵥ ((Q : Matrix (Fin d) (Fin d) ℝ) *ᵥ q) :=
  continuous_const.dotProduct ((coe_continuous d).matrix_mulVec continuous_const)

lemma chi_continuous {d : ℕ} (Ξ : Matrix (Fin d) (Fin d) ℝ) : Continuous (chi Ξ) := by
  unfold chi
  have h2 : Continuous fun Q : Od d => (Ξᵀ * (Q : Matrix (Fin d) (Fin d) ℝ)).trace :=
    (continuous_const.matrix_mul (coe_continuous d)).matrix_trace
  exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp h2))

lemma trace_vecMulVec_mul {d : ℕ} (q : Fin d → ℝ) (M : Matrix (Fin d) (Fin d) ℝ) :
    (vecMulVec q q * M).trace = q ⬝ᵥ (M *ᵥ q) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, vecMulVec_apply, dotProduct, mulVec,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma chi_smul_vecMulVec {d : ℕ} (q : Fin d → ℝ) (t : ℝ) (Q : Od d) :
    chi (t • vecMulVec q q) Q = Complex.exp (Complex.I * (t : ℂ) *
      ((q ⬝ᵥ ((Q : Matrix (Fin d) (Fin d) ℝ) *ᵥ q) : ℝ) : ℂ)) := by
  unfold chi
  rw [Matrix.transpose_smul, Matrix.transpose_vecMulVec, Matrix.smul_mul, Matrix.trace_smul,
    trace_vecMulVec_mul, smul_eq_mul]
  push_cast; ring_nf

lemma rank_smul_vecMulVec_le {d : ℕ} (q : Fin d → ℝ) (t : ℝ) : (t • vecMulVec q q).rank ≤ 1 := by
  have : t • vecMulVec q q = vecMulVec (t • q) q := by
    ext i j; simp [vecMulVec_apply, mul_assoc]
  rw [this]; exact Matrix.rank_vecMulVec_le _ _

lemma phase_measurable {d : ℕ} (q : Fin d → ℝ) (τ : ℝ) : Measurable (phase q τ) := by
  unfold phase
  exact Measurable.ite (measurableSet_le (quadForm_continuous q).measurable measurable_const)
    measurable_const measurable_const

lemma norm_phase_le {d : ℕ} (q : Fin d → ℝ) (τ : ℝ) (Q : Od d) : ‖phase q τ Q‖ ≤ 1 := by
  unfold phase; split_ifs <;> simp

lemma tendsto_eLpNorm_bdd {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {F : ℕ → α → ℂ} {f : α → ℂ} (hF : ∀ n, AEStronglyMeasurable (F n) μ)
    (hf : AEStronglyMeasurable f μ) (B : ℝ) (hFB : ∀ n x, ‖F n x‖ ≤ B) (hfB : ∀ x, ‖f x‖ ≤ B)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    Tendsto (fun n => eLpNorm (F n - f) 2 μ) atTop (𝓝 0) := by
  have hmem : MemLp f 2 μ := MemLp.of_bound hf B (ae_of_all _ hfB)
  refine tendsto_Lp_finite_of_tendsto_ae (by norm_num) (by norm_num) hF hmem ?_ hlim
  refine unifIntegrable_of (by norm_num) (by norm_num) hF fun ε hε =>
    ⟨Real.toNNReal (|B| + 1), fun n => ?_⟩
  have : {x | Real.toNNReal (|B| + 1) ≤ ‖F n x‖₊}.indicator (F n) = 0 := by
    ext x
    simp only [Set.indicator_apply_eq_zero, Set.mem_ofPred_eq, Pi.zero_apply]
    intro hx
    exfalso
    have h1 := hFB n x
    have hx' : |B| + 1 ≤ ‖F n x‖ := by
      have := NNReal.coe_le_coe.2 hx
      rwa [Real.coe_toNNReal _ (by positivity), coe_nnnorm] at this
    linarith [le_abs_self B]
  rw [this, eLpNorm_zero]; exact zero_le

end L42Aux

open L42Aux in
theorem solution {d : ℕ} (hd : 2 ≤ d) (hev : Even d) (q : Fin d → ℝ) (τ : ℝ) :
    (∃ f ∈ Vr d 1, f =ᵐ[haarO d] phase q τ) ∧
    ∃ (c : ℕ → ℤ → ℂ) (t : ℕ → ℤ → ℝ) (p : ℕ → Od d → ℂ),
      (∀ a Q, p a Q = ∑ j ∈ Finset.Icc (-(a : ℤ)) a, c a j * Complex.exp (Complex.I * (t a j : ℂ) *
        ((q ⬝ᵥ ((Q : Matrix (Fin d) (Fin d) ℝ) *ᵥ q) : ℝ) : ℂ))) ∧
      (∀ a Q, p a Q = ∑ j ∈ Finset.Icc (-(a : ℤ)) a, c a j * chi (t a j • vecMulVec q q) Q) ∧
      (∀ a Q, ‖p a Q‖ ≤ 1) ∧
      (∀ᵐ Q ∂haarO d, Tendsto (fun a => p a Q) atTop (𝓝 (phase q τ Q))) ∧
      Tendsto (fun a => eLpNorm (fun Q => p a Q - phase q τ Q) 2 (haarO d)) atTop (𝓝 0) := by
  obtain ⟨c, ω, hb, hlim⟩ := StepApprox.universal
  let x : Od d → ℝ := fun Q => q ⬝ᵥ ((Q : Matrix (Fin d) (Fin d) ℝ) *ᵥ q)
  have hxc : Continuous x := quadForm_continuous q
  let c4 : ℕ → ℤ → ℂ := fun a j =>
    c a j * Complex.exp (-(Complex.I * ((ω a * j : ℝ) : ℂ) * (τ : ℂ)))
  let t4 : ℕ → ℤ → ℝ := fun a j => ω a * j
  let p : ℕ → Od d → ℂ := fun a Q => StepApprox.trig a (c a) (ω a) (x Q - τ)
  have hp1 : ∀ a Q, p a Q = ∑ j ∈ Finset.Icc (-(a : ℤ)) a,
      c4 a j * Complex.exp (Complex.I * (t4 a j : ℂ) * ((x Q : ℝ) : ℂ)) := by
    intro a Q
    simp only [p, c4, t4, StepApprox.trig]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc (c a j), ← Complex.exp_add]
    congr 2
    push_cast; ring
  have hp2 : ∀ a Q, p a Q = ∑ j ∈ Finset.Icc (-(a : ℤ)) a,
      c4 a j * chi (t4 a j • vecMulVec q q) Q := by
    intro a Q; rw [hp1]; simp only [chi_smul_vecMulVec, x]
  have hpb : ∀ a Q, ‖p a Q‖ ≤ 1 := fun a Q => hb a _
  have hpl : ∀ Q, Tendsto (fun a => p a Q) atTop (𝓝 (phase q τ Q)) := by
    intro Q
    have h := hlim (x Q - τ)
    have he : (if x Q - τ ≤ 0 then (-1 : ℂ) else 1) = phase q τ Q := by
      unfold phase; simp only [sub_nonpos, x]
    rw [he] at h; exact h
  have hpc : ∀ a, Continuous (p a) := fun a =>
    (StepApprox.trig_continuous _ _ _).comp (hxc.sub continuous_const)
  have hL2 : Tendsto (fun a => eLpNorm (fun Q => p a Q - phase q τ Q) 2 (haarO d)) atTop (𝓝 0) :=
    tendsto_eLpNorm_bdd (fun a => (hpc a).aestronglyMeasurable)
      (phase_measurable q τ).aestronglyMeasurable 1 hpb (norm_phase_le q τ) (ae_of_all _ hpl)
  refine ⟨?_, c4, t4, p, hp1, hp2, hpb, ae_of_all _ hpl, hL2⟩
  have hmemφ : MemLp (phase q τ) 2 (haarO d) :=
    MemLp.of_bound (phase_measurable q τ).aestronglyMeasurable 1 (ae_of_all _ (norm_phase_le q τ))
  refine ⟨hmemφ.toLp _, ?_, hmemφ.coeFn_toLp⟩
  let pC : ℕ → C(Od d, ℂ) := fun a => ⟨p a, hpc a⟩
  let F : ℕ → Lp ℂ 2 (haarO d) := fun a => ContinuousMap.toLp 2 (haarO d) ℂ (pC a)
  have hFmem : ∀ a, F a ∈ Submodule.span ℂ {f : Lp ℂ 2 (haarO d) |
      ∃ Ξ : Matrix (Fin d) (Fin d) ℝ, Ξ.rank ≤ 1 ∧ f =ᵐ[haarO d] chi Ξ} := by
    intro a
    have : pC a = ∑ j ∈ Finset.Icc (-(a : ℤ)) a,
        c4 a j • (⟨chi (t4 a j • vecMulVec q q), chi_continuous _⟩ : C(Od d, ℂ)) := by
      ext Q
      simp only [pC, ContinuousMap.coe_mk, ContinuousMap.coe_sum, Finset.sum_apply,
        ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul]
      exact hp2 a Q
    simp only [F, this, map_sum, map_smul]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨_, rank_smul_vecMulVec_le q (t4 a j), ContinuousMap.coeFn_toLp _ _⟩
  have hFt : Tendsto F atTop (𝓝 (hmemφ.toLp _)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    refine hL2.congr' (Eventually.of_forall fun a => ?_)
    apply eLpNorm_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (haarO d) (𝕜 := ℂ) (pC a),
      hmemφ.coeFn_toLp] with Q h1 h2
    simp only [Pi.sub_apply, F, h1, h2]
    rfl
  unfold Vr
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
  exact mem_closure_of_tendsto hFt (Eventually.of_forall hFmem)
