-- Prove2me | solution 1 for GPhNGIDiffusion.OccupationCLT.solution_adapted
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:46:06.378561+00:00
-- url     : https://prove2.me/submissions/95c8f363-493b-41ae-ad9d-967641fdd24e

import Mathlib
import Definitions.hex_de.hex_7b.Def_GPhNGIDiffusion_OccupationCLT_Diffusion

open MeasureTheory Filter Topology
open scoped NNReal

namespace GPhNGIDiffusion.OccupationCLT.AdaptedWork

open GPhNGIDiffusion.OccupationCLT

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Grid times `t_k = k t / N`. -/
noncomputable def tk (t : ℝ≥0) (N k : ℕ) : ℝ≥0 := (k : ℝ≥0) * t / (N : ℝ≥0)

/-- The Euler scheme on the grid `t_k = k t/N`. -/
noncomputable def euler (b : E d → E d) (σ : Matrix (Fin d) (Fin d) ℝ) (B : ℝ≥0 → Ω → E d)
    (x : E d) (t : ℝ≥0) (N : ℕ) : ℕ → Ω → E d
  | 0 => fun ω => x + mat σ (B 0 ω)
  | k + 1 => fun ω => euler b σ B x t N k ω + ((t : ℝ) / N) • b (euler b σ B x t N k ω)
      + mat σ (B (tk t N (k + 1)) ω - B (tk t N k) ω)

lemma tk_le (t : ℝ≥0) (N k : ℕ) (hk : k ≤ N) : tk t N k ≤ t := by
  unfold tk
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; simp
  · rw [div_le_iff₀ (by exact_mod_cast hN)]
    calc (k : ℝ≥0) * t ≤ (N : ℝ≥0) * t := by gcongr
      _ = t * N := mul_comm _ _

lemma coe_tk (t : ℝ≥0) (N k : ℕ) : ((tk t N k : ℝ≥0) : ℝ) = k * (t : ℝ) / N := by
  simp [tk]

/-- The natural past σ-algebra. -/
abbrev past (B : ℝ≥0 → Ω → E d) (t : ℝ≥0) : MeasurableSpace Ω :=
  ⨆ r : Set.Iic t, MeasurableSpace.comap (B r.1) inferInstance

lemma measurable_B_past (B : ℝ≥0 → Ω → E d) (t r : ℝ≥0) (hr : r ≤ t) :
    Measurable[past B t] (B r) := by
  rw [measurable_iff_comap_le]
  exact le_iSup (fun r : Set.Iic t => MeasurableSpace.comap (B r.1) inferInstance) ⟨r, hr⟩

lemma measurable_euler (b : E d → E d) (hb : Continuous b) (σ : Matrix (Fin d) (Fin d) ℝ)
    (B : ℝ≥0 → Ω → E d) (x : E d) (t : ℝ≥0) (N : ℕ) :
    ∀ k, k ≤ N → Measurable[past B t] (euler b σ B x t N k) := by
  intro k
  induction k with
  | zero =>
    intro _
    exact measurable_const.add ((mat σ).continuous.measurable.comp
      (measurable_B_past B t 0 (by positivity)))
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    have hB1 := measurable_B_past B t _ (tk_le t N (k + 1) hk)
    have hB0 := measurable_B_past B t _ (tk_le t N k (by omega))
    have hbm : Measurable b := hb.measurable
    have hσ : Measurable (mat σ) := (mat σ).continuous.measurable
    have h2 : Measurable[past B t] (fun ω => b (euler b σ B x t N k ω)) := hbm.comp h1
    have h3 : Measurable[past B t] (fun ω => ((t : ℝ) / N) • b (euler b σ B x t N k ω)) :=
      (continuous_const_smul ((t : ℝ) / N)).measurable.comp h2
    have h4 : Measurable[past B t] (fun ω => B (tk t N (k + 1)) ω - B (tk t N k) ω) :=
      hB1.sub hB0
    have h5 : Measurable[past B t] (fun ω => mat σ (B (tk t N (k + 1)) ω - B (tk t N k) ω)) :=
      hσ.comp h4
    have h6 := (h1.add h3).add h5
    exact h6

lemma lip_cont (b : E d → E d) (L : ℝ) (hb : ∀ y z, ‖b y - b z‖ ≤ L * ‖y - z‖) :
    Continuous b := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
  refine squeeze_zero (fun _ => norm_nonneg _) (fun z => hb z y) ?_
  have : Tendsto (fun z : E d => L * ‖z - y‖) (𝓝 y) (𝓝 (L * ‖y - y‖)) :=
    (continuous_const.mul (continuous_norm.comp (continuous_id.sub continuous_const))).tendsto y
  simpa using this

/-- Error bound for the Euler scheme in terms of the modulus of continuity of the path. -/
lemma euler_error (b : E d → E d) (L : ℝ) (hL : 0 ≤ L) (hb : ∀ y z, ‖b y - b z‖ ≤ L * ‖y - z‖)
    (σ : Matrix (Fin d) (Fin d) ℝ) (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d)
    (hX : IsSolution b σ B X) (x : E d) (ω : Ω) (t : ℝ≥0) (N : ℕ) (hN : 0 < N) (ε : ℝ)
    (hε : 0 ≤ ε)
    (hmod : ∀ r : ℝ, ∀ k : ℕ, k < N → (k : ℝ) * t / N ≤ r → r ≤ (k + 1) * t / N →
      ‖X x r.toNNReal ω - X x (tk t N k) ω‖ ≤ ε) :
    ∀ k, k ≤ N → ‖X x (tk t N k) ω - euler b σ B x t N k ω‖ ≤
      ε * ((1 + L * ((t : ℝ) / N)) ^ k - 1) := by
  obtain ⟨hXc, hXe⟩ := hX x ω
  have hbc : Continuous b := lip_cont b L hb
  have hgX : Continuous (fun s : ℝ => b (X x s.toNNReal ω)) :=
    hbc.comp (hXc.comp continuous_real_toNNReal)
  set h : ℝ := (t : ℝ) / N with hh
  have hh0 : 0 ≤ h := by positivity
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  intro k
  induction k with
  | zero =>
    intro _
    have h0 : tk t N 0 = 0 := by simp [tk]
    have := hXe 0
    simp only [NNReal.coe_zero, intervalIntegral.integral_same, add_zero] at this
    rw [h0, this]
    simp [euler]
  | succ k ih =>
    intro hk
    have hek := ih (by omega)
    set e := X x (tk t N k) ω - euler b σ B x t N k ω with he
    set Y := euler b σ B x t N k ω with hY
    have hτk : ((tk t N k : ℝ≥0) : ℝ) = k * t / N := coe_tk t N k
    have hτk1 : ((tk t N (k + 1) : ℝ≥0) : ℝ) = (k + 1) * t / N := by
      rw [coe_tk]; push_cast; ring
    have hlen : (k + 1 : ℝ) * t / N - k * t / N = h := by rw [hh]; field_simp; ring
    -- increment of X
    have hinc : X x (tk t N (k + 1)) ω - X x (tk t N k) ω =
        (∫ r in ((k : ℝ) * t / N)..((k + 1) * t / N), b (X x r.toNNReal ω)) +
          mat σ (B (tk t N (k + 1)) ω - B (tk t N k) ω) := by
      have key := intervalIntegral.integral_interval_sub_left (μ := volume) (a := 0)
        (b := (k + 1 : ℝ) * t / N) (c := (k : ℝ) * t / N) (hgX.intervalIntegrable _ _)
        (hgX.intervalIntegrable _ _)
      rw [hXe (tk t N (k + 1)), hXe (tk t N k), hτk, hτk1, map_sub, ← key]
      abel
    have hconst : (∫ r in ((k : ℝ) * t / N)..((k + 1) * t / N), b Y) = h • b Y := by
      rw [intervalIntegral.integral_const, hlen]
    have heq : X x (tk t N (k + 1)) ω - euler b σ B x t N (k + 1) ω =
        e + ∫ r in ((k : ℝ) * t / N)..((k + 1) * t / N), (b (X x r.toNNReal ω) - b Y) := by
      rw [intervalIntegral.integral_sub (hgX.intervalIntegrable _ _) intervalIntegrable_const,
        hconst]
      have : X x (tk t N (k + 1)) ω = X x (tk t N k) ω +
          ((∫ r in ((k : ℝ) * t / N)..((k + 1) * t / N), b (X x r.toNNReal ω)) +
            mat σ (B (tk t N (k + 1)) ω - B (tk t N k) ω)) := by rw [← hinc]; abel
      rw [this]
      simp only [euler, he, hY, hh]
      abel
    have hint : ‖∫ r in ((k : ℝ) * t / N)..((k + 1) * t / N), (b (X x r.toNNReal ω) - b Y)‖
        ≤ L * (ε + ‖e‖) * |((k + 1 : ℝ) * t / N) - k * t / N| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro r hr
      have hab : (k : ℝ) * t / N ≤ (k + 1) * t / N := by
        have : (k : ℝ) * t ≤ (k + 1) * t := by nlinarith [t.2]
        exact div_le_div_of_nonneg_right this hNr.le
      rw [Set.uIoc_of_le hab] at hr
      have hm := hmod r k (by omega) hr.1.le hr.2
      calc ‖b (X x r.toNNReal ω) - b Y‖ ≤ L * ‖X x r.toNNReal ω - Y‖ := hb _ _
        _ ≤ L * (ε + ‖e‖) := by
            gcongr
            calc ‖X x r.toNNReal ω - Y‖ = ‖(X x r.toNNReal ω - X x (tk t N k) ω) + e‖ := by
                  rw [he]; abel_nf
              _ ≤ ‖X x r.toNNReal ω - X x (tk t N k) ω‖ + ‖e‖ := norm_add_le _ _
              _ ≤ ε + ‖e‖ := by linarith
    rw [hlen, abs_of_nonneg hh0] at hint
    rw [heq]
    have hpow : (1 : ℝ) ≤ (1 + L * h) ^ k := one_le_pow₀ (by nlinarith)
    calc ‖e + ∫ r in ((k : ℝ) * t / N)..((k + 1) * t / N), (b (X x r.toNNReal ω) - b Y)‖
        ≤ ‖e‖ + L * (ε + ‖e‖) * h := (norm_add_le _ _).trans (by linarith)
      _ = (1 + L * h) * ‖e‖ + L * h * ε := by ring
      _ ≤ (1 + L * h) * (ε * ((1 + L * h) ^ k - 1)) + L * h * ε := by
          gcongr
      _ = ε * ((1 + L * h) ^ (k + 1) - 1) := by ring

/-- The Euler scheme converges pathwise to the solution. -/
lemma euler_tendsto (b : E d → E d) (L : ℝ) (hL : 0 ≤ L)
    (hb : ∀ y z, ‖b y - b z‖ ≤ L * ‖y - z‖)
    (σ : Matrix (Fin d) (Fin d) ℝ) (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d)
    (hX : IsSolution b σ B X) (x : E d) (ω : Ω) (t : ℝ≥0) :
    Tendsto (fun N : ℕ => euler b σ B x t N N ω) atTop (𝓝 (X x t ω)) := by
  obtain ⟨hXc, -⟩ := hX x ω
  have hc : ContinuousOn (fun s : ℝ => X x s.toNNReal ω) (Set.Icc 0 (t : ℝ)) :=
    (hXc.comp continuous_real_toNNReal).continuousOn
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous hc
  rw [Metric.uniformContinuousOn_iff_le] at huc
  rw [tendsto_iff_norm_sub_tendsto_zero]
  rw [Metric.tendsto_atTop]
  intro δ hδ
  set K := Real.exp (L * t) with hK
  have hK1 : 1 ≤ K := Real.one_le_exp (by positivity)
  set ε := δ / (2 * K) with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨η, hη, hηu⟩ := huc ε hε0
  obtain ⟨N0, hN0⟩ := exists_nat_gt ((t : ℝ) / η)
  refine ⟨N0 + 1, fun N hN => ?_⟩
  have hNpos : 0 < N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hstep : (t : ℝ) / N ≤ η := by
    rw [div_le_iff₀ hNr]
    have : (t : ℝ) / η < N := lt_of_lt_of_le hN0 (by exact_mod_cast (by omega : N0 ≤ N))
    rw [div_lt_iff₀ hη] at this
    linarith
  have hmod : ∀ r : ℝ, ∀ k : ℕ, k < N → (k : ℝ) * t / N ≤ r → r ≤ (k + 1) * t / N →
      ‖X x r.toNNReal ω - X x (tk t N k) ω‖ ≤ ε := by
    intro r k hk h1 h2
    have hk0 : (0 : ℝ) ≤ k * t / N := by positivity
    have hk1 : (k + 1 : ℝ) * t / N ≤ t := by
      rw [div_le_iff₀ hNr]
      have : (k + 1 : ℝ) ≤ N := by exact_mod_cast hk
      nlinarith [t.2]
    have hτ : X x (tk t N k) ω = X x ((k * (t : ℝ) / N).toNNReal) ω := by
      congr 1; rw [← coe_tk, Real.toNNReal_coe]
    rw [hτ, ← dist_eq_norm]
    apply hηu
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨hk0, by linarith⟩
    · rw [Real.dist_eq, abs_of_nonneg (by linarith)]
      calc r - k * t / N ≤ (k + 1) * t / N - k * t / N := by linarith
        _ = (t : ℝ) / N := by field_simp; ring
        _ ≤ η := hstep
  have herr := euler_error b L hL hb σ B X hX x ω t N hNpos ε hε0.le hmod N le_rfl
  have htN : tk t N N = t := by
    unfold tk; field_simp
  rw [htN] at herr
  have hpow : (1 + L * ((t : ℝ) / N)) ^ N ≤ K := by
    calc (1 + L * ((t : ℝ) / N)) ^ N ≤ (Real.exp (L * ((t : ℝ) / N))) ^ N := by
          apply pow_le_pow_left₀
          · have : (0:ℝ) ≤ L * ((t : ℝ) / N) := by positivity
            linarith
          · linarith [Real.add_one_le_exp (L * ((t : ℝ) / N))]
      _ = K := by rw [← Real.exp_nat_mul]; congr 1; field_simp
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_sub_rev]
  calc ‖X x t ω - euler b σ B x t N N ω‖ ≤ ε * ((1 + L * ((t : ℝ) / N)) ^ N - 1) := herr
    _ ≤ ε * K := by gcongr; linarith
    _ = δ / 2 := by rw [hε]; field_simp
    _ < δ := by linarith

/-- Adaptedness: `X^x_t` is measurable with respect to the natural past `σ(B_r : r ≤ t)`. -/
theorem solution_adapted (b : E d → E d) (K : ℝ≥0) (hb : LipschitzWith K b)
    (σ : Matrix (Fin d) (Fin d) ℝ) (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d)
    (hX : IsSolution b σ B X) (x : E d) (t : ℝ≥0) :
    Measurable[past B t] (X x t) := by
  have hb' : ∀ y z, ‖b y - b z‖ ≤ (K : ℝ) * ‖y - z‖ := fun y z => hb.norm_sub_le y z
  letI : MeasurableSpace Ω := past B t
  refine measurable_of_tendsto_metrizable (f := fun N => euler b σ B x t N N) (g := X x t)
    (fun N => ?_) ?_
  · exact measurable_euler b hb.continuous σ B x t N N le_rfl
  · rw [tendsto_pi_nhds]
    intro ω
    exact euler_tendsto b K K.2 hb' σ B X hX x ω t

end GPhNGIDiffusion.OccupationCLT.AdaptedWork

open MeasureTheory GPhNGIDiffusion.OccupationCLT in
theorem solution {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (b : E d → E d) (K : ℝ≥0)
    (hb : LipschitzWith K b) (σ : Matrix (Fin d) (Fin d) ℝ) (B : ℝ≥0 → Ω → E d)
    (hB : ∀ t, Measurable (B t)) (X : E d → ℝ≥0 → Ω → E d) (hX : IsSolution b σ B X)
    (x : E d) :
    (∀ t : ℝ≥0, Measurable[⨆ r : Set.Iic t, MeasurableSpace.comap (B r.1) inferInstance] (X x t)) ∧
    (∀ t : ℝ≥0, Measurable (X x t)) ∧
    Measurable (fun p : ℝ≥0 × Ω => X x p.1 p.2) := by
  have h1 : ∀ t : ℝ≥0, Measurable[⨆ r : Set.Iic t, MeasurableSpace.comap (B r.1) inferInstance]
      (X x t) := fun t => AdaptedWork.solution_adapted b K hb σ B X hX x t
  have hle : ∀ t : ℝ≥0, (⨆ r : Set.Iic t, MeasurableSpace.comap (B r.1) inferInstance) ≤
      (inferInstance : MeasurableSpace Ω) :=
    fun t => iSup_le fun r => (hB r.1).comap_le
  have h2 : ∀ t, Measurable (X x t) := fun t => (h1 t).mono (hle t) le_rfl
  refine ⟨h1, h2, ?_⟩
  have := measurable_uncurry_of_continuous_of_measurable (u := fun t ω => X x t ω)
    (fun ω => (hX x ω).1) h2
  exact this
