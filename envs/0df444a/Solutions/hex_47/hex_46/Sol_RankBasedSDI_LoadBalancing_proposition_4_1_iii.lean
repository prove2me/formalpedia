-- Prove2me | solution 1 for RankBasedSDI.LoadBalancing.proposition_4_1_iii
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T07:52:41.081885+00:00
-- url     : https://prove2.me/submissions/3f3a95ba-383e-4e92-9761-c4c75a37284a
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_ce.hex_24.Def_BellWilliams2001_ThresholdPolicy_Paths
import Definitions.hex_00.hex_66.Def_RankBasedSDI_LoadBalancing_Rank
import Definitions.hex_3e.hex_bc.Def_RankBasedSDI_LoadBalancing_PoissonProcess
import Definitions.hex_81.hex_d4.Def_RankBasedSDI_LoadBalancing_StochasticBasis
import Definitions.hex_c5.hex_dc.Def_RankBasedSDI_LoadBalancing_Reflection
import Definitions.hex_3d.hex_fe.Def_RankBasedSDI_LoadBalancing_CTight
import Definitions.hex_5f.hex_c4.Def_RankBasedSDI_LoadBalancing_RankBasedEquations
import Definitions.hex_47.hex_bd.Def_RankBasedSDI_LoadBalancing_Model
import Definitions.hex_4b.hex_aa.Def_RankBasedSDI_LoadBalancing_ScaledProcesses
import Theorems.hex_f6.hex_04.Thm_RankBasedSDI_LoadBalancing_proposition_4_1_i
import Theorems.hex_e0.hex_af.Thm_RankBasedSDI_LoadBalancing_proposition_4_1_ii
import Theorems.hex_e2.hex_f3.Thm_RankBasedSDI_LoadBalancing_proposition_3_1
import Theorems.hex_c4.hex_26.Thm_RankBasedSDI_LoadBalancing_scaled_tuple_regular
import Theorems.hex_01.hex_47.Thm_RankBasedSDI_LoadBalancing_xhat_initial_jump
import Theorems.hex_28.hex_04.Thm_RankBasedSDI_LoadBalancing_ctight_subseq_coupling
import Theorems.hex_6a.hex_eb.Thm_RankBasedSDI_LoadBalancing_yamada_watanabe_SDIR
import Theorems.hex_ae.hex_9e.Thm_RankBasedSDI_LoadBalancing_coupling_of_subseq
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open BellWilliams2001.ThresholdPolicy

namespace Aux_RankBasedSDI_p41iii
open RankBasedSDI.LoadBalancing

variable {N : ℕ}

/-- Block projections of `ℝ^{5N} = ℝ^N × ℝ^N × ℝ^N × ℝ^N × ℝ^N`. -/
def xp (v : Fin (N + N + N + N + N) → ℝ) : Fin N → ℝ :=
  fun i => v (Fin.castAdd N (Fin.castAdd N (Fin.castAdd N (Fin.castAdd N i))))
def lp (v : Fin (N + N + N + N + N) → ℝ) : Fin N → ℝ :=
  fun i => v (Fin.castAdd N (Fin.castAdd N (Fin.castAdd N (Fin.natAdd N i))))
def ep (v : Fin (N + N + N + N + N) → ℝ) : Fin N → ℝ :=
  fun i => v (Fin.castAdd N (Fin.castAdd N (Fin.natAdd (N + N) i)))
def sp (v : Fin (N + N + N + N + N) → ℝ) : Fin N → ℝ :=
  fun i => v (Fin.castAdd N (Fin.natAdd (N + N + N) i))
def pp (v : Fin (N + N + N + N + N) → ℝ) : Fin N → ℝ :=
  fun i => v (Fin.natAdd (N + N + N + N) i)

theorem recon (v : Fin (N + N + N + N + N) → ℝ) :
    Fin.append (Fin.append (Fin.append (Fin.append (xp v) (lp v)) (ep v)) (sp v)) (pp v) = v := by
  funext j
  refine Fin.addCases (fun a => ?_) (fun p => ?_) j
  · simp only [Fin.append_left]
    refine Fin.addCases (fun a => ?_) (fun s => ?_) a
    · simp only [Fin.append_left]
      refine Fin.addCases (fun a => ?_) (fun e => ?_) a
      · simp only [Fin.append_left]
        refine Fin.addCases (fun x => ?_) (fun l => ?_) a
        · simp only [Fin.append_left]; rfl
        · simp only [Fin.append_right]; rfl
      · simp only [Fin.append_right]; rfl
    · simp only [Fin.append_right]; rfl
  · simp only [Fin.append_right]; rfl

section
variable (x l e s p : Fin N → ℝ)
theorem xp_app : xp (Fin.append (Fin.append (Fin.append (Fin.append x l) e) s) p) = x := by
  funext i; simp only [xp, Fin.append_left]
theorem lp_app : lp (Fin.append (Fin.append (Fin.append (Fin.append x l) e) s) p) = l := by
  funext i; simp only [lp, Fin.append_left, Fin.append_right]
theorem ep_app : ep (Fin.append (Fin.append (Fin.append (Fin.append x l) e) s) p) = e := by
  funext i; simp only [ep, Fin.append_left, Fin.append_right]
theorem sp_app : sp (Fin.append (Fin.append (Fin.append (Fin.append x l) e) s) p) = s := by
  funext i; simp only [sp, Fin.append_left, Fin.append_right]
theorem pp_app : pp (Fin.append (Fin.append (Fin.append (Fin.append x l) e) s) p) = p := by
  funext i; simp only [pp, Fin.append_right]
end

/-- The map `(x, l, e, s, p) ↦ (x, l, (e − s)/σ)`. -/
noncomputable def G (σ : Fin N → ℝ) (v : Fin (N + N + N + N + N) → ℝ) : Fin (N + N + N) → ℝ :=
  Fin.append (Fin.append (xp v) (lp v)) (fun i => (ep v i - sp v i) / σ i)

theorem G_cont (σ : Fin N → ℝ) : Continuous (G σ) := by
  refine continuous_pi fun j => ?_
  refine Fin.addCases (fun a => ?_) (fun i => ?_) j
  · simp only [G, Fin.append_left]
    refine Fin.addCases (fun x => ?_) (fun l => ?_) a
    · simp only [Fin.append_left, xp]; fun_prop
    · simp only [Fin.append_right, lp]; fun_prop
  · simp only [G, Fin.append_right, ep, sp]
    fun_prop

theorem G_lip (σ : Fin N → ℝ) (v w : Fin (N + N + N + N + N) → ℝ) :
    ∑ j, |G σ v j - G σ w j| ≤ (1 + ∑ i, |(σ i)⁻¹|) * ∑ k, |v k - w k| := by
  set c := 1 + ∑ i, |(σ i)⁻¹| with hc
  have hc1 : 1 ≤ c := by
    have : 0 ≤ ∑ i, |(σ i)⁻¹| := Finset.sum_nonneg fun i _ => abs_nonneg _
    linarith
  have hci : ∀ i, |(σ i)⁻¹| ≤ c := by
    intro i
    have := Finset.single_le_sum (f := fun i => |(σ i)⁻¹|) (fun i _ => abs_nonneg _)
      (Finset.mem_univ i)
    linarith
  have hL : ∑ j, |G σ v j - G σ w j| = ∑ i, |xp v i - xp w i| + ∑ i, |lp v i - lp w i| +
      ∑ i, |(ep v i - sp v i) / σ i - (ep w i - sp w i) / σ i| := by
    rw [Fin.sum_univ_add, Fin.sum_univ_add]
    simp only [G, Fin.append_left, Fin.append_right]
  have hR : ∑ k, |v k - w k| = ∑ i, |xp v i - xp w i| + ∑ i, |lp v i - lp w i| +
      ∑ i, |ep v i - ep w i| + ∑ i, |sp v i - sp w i| + ∑ i, |pp v i - pp w i| := by
    rw [Fin.sum_univ_add, Fin.sum_univ_add, Fin.sum_univ_add, Fin.sum_univ_add]
    rfl
  rw [hL, hR]
  have h1 : ∀ i, |(ep v i - sp v i) / σ i - (ep w i - sp w i) / σ i| ≤
      c * (|ep v i - ep w i| + |sp v i - sp w i|) := by
    intro i
    rw [← sub_div, div_eq_mul_inv, abs_mul, mul_comm]
    have : |ep v i - sp v i - (ep w i - sp w i)| ≤ |ep v i - ep w i| + |sp v i - sp w i| := by
      have := abs_sub (ep v i - ep w i) (sp v i - sp w i)
      calc |ep v i - sp v i - (ep w i - sp w i)| = |(ep v i - ep w i) - (sp v i - sp w i)| := by
            ring_nf
        _ ≤ _ := this
    exact mul_le_mul (hci i) this (abs_nonneg _) (by linarith)
  have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h1 i
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hs
  have hp : 0 ≤ ∑ i, |pp v i - pp w i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hx : 0 ≤ ∑ i, |xp v i - xp w i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hl : 0 ≤ ∑ i, |lp v i - lp w i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have he : 0 ≤ ∑ i, |ep v i - ep w i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hs' : 0 ≤ ∑ i, |sp v i - sp w i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  nlinarith

theorem cadlag_sub' {f g : ℝ → ℝ} (hf : IsCadlag f) (hg : IsCadlag g) : IsCadlag (fun t => f t - g t) :=
  ⟨fun t ht => (hf.1 t ht).sub (hg.1 t ht), fun t ht => by
    obtain ⟨a, ha⟩ := hf.2 t ht; obtain ⟨b, hb⟩ := hg.2 t ht; exact ⟨a - b, ha.sub hb⟩⟩

theorem cadlag_div_const' {f : ℝ → ℝ} (hf : IsCadlag f) (c : ℝ) : IsCadlag (fun t => f t / c) :=
  ⟨fun t ht => (hf.1 t ht).div_const c, fun t ht => by
    obtain ⟨a, ha⟩ := hf.2 t ht; exact ⟨a / c, ha.div_const c⟩⟩

theorem G_cadlag (σ : Fin N → ℝ) (f : ℝ → Fin (N + N + N + N + N) → ℝ)
    (hf : ∀ i, IsCadlag (fun t => f t i)) : ∀ j, IsCadlag (fun t => G σ (f t) j) := by
  intro j
  refine Fin.addCases (fun a => ?_) (fun i => ?_) j
  · simp only [G, Fin.append_left]
    refine Fin.addCases (fun x => ?_) (fun l => ?_) a
    · simp only [Fin.append_left, xp]; exact hf _
    · simp only [Fin.append_right, lp]; exact hf _
  · simp only [G, Fin.append_right, ep, sp]
    exact cadlag_div_const' (cadlag_sub' (hf _) (hf _)) _

theorem pathmap_meas (σ : Fin N → ℝ) :
    Measurable (fun F : ℝ≥0 → Fin (N + N + N + N + N) → ℝ => fun t => G σ (F t)) :=
  measurable_pi_lambda _ fun t => (G_cont σ).measurable.comp (measurable_pi_apply t)

theorem supDist_G (σ : Fin N → ℝ) (f g : ℝ → Fin (N + N + N + N + N) → ℝ) (t : ℝ) :
    supDist (fun s => G σ (f s)) (fun s => G σ (g s)) t ≤
      ENNReal.ofReal (1 + ∑ i, |(σ i)⁻¹|) * supDist f g t := by
  unfold supDist
  refine iSup₂_le fun s hs => ?_
  calc ENNReal.ofReal (∑ j, |G σ (f s) j - G σ (g s) j|)
      ≤ ENNReal.ofReal ((1 + ∑ i, |(σ i)⁻¹|) * ∑ k, |f s k - g s k|) :=
        ENNReal.ofReal_le_ofReal (G_lip σ _ _)
    _ = ENNReal.ofReal (1 + ∑ i, |(σ i)⁻¹|) * ENNReal.ofReal (∑ k, |f s k - g s k|) :=
        ENNReal.ofReal_mul (by positivity)
    _ ≤ _ := by
        gcongr
        exact le_iSup₂_of_le (f := fun r (_ : r ∈ Set.Icc 0 t) =>
          ENNReal.ofReal (∑ k, |f r k - g r k|)) s hs le_rfl

theorem coupling_map {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (P' : Measure Ω') (σ : Fin N → ℝ)
    (Z : ℕ → Ω → ℝ → Fin (N + N + N + N + N) → ℝ) (W : Ω' → ℝ → Fin (N + N + N + N + N) → ℝ)
    (h : CouplingConverges P P' Z W) :
    CouplingConverges P P' (fun n ω t => G σ (Z n ω t)) (fun ω t => G σ (W ω t)) := by
  obtain ⟨Ω'', m'', P'', Y, Ylim, hP, hYn, hYl, hcad, hconv⟩ := h
  refine ⟨Ω'', m'', P'', fun n ω t => G σ (Y n ω t), fun ω t => G σ (Ylim ω t), hP,
    hYn.mono fun n hn => hn.comp (pathmap_meas σ), hYl.comp (pathmap_meas σ),
    fun n ω => G_cadlag σ (Y n ω) (hcad n ω), ?_⟩
  filter_upwards [hconv] with ω hω t ht
  have h0 : Tendsto (fun n => ENNReal.ofReal (1 + ∑ i, |(σ i)⁻¹|) * supDist (Y n ω) (Ylim ω) t)
      atTop (𝓝 (ENNReal.ofReal (1 + ∑ i, |(σ i)⁻¹|) * 0)) :=
    ENNReal.Tendsto.const_mul (hω t ht) (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at h0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun n => zero_le)
    fun n => supDist_G σ _ _ t

theorem coupling_congr_lim {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (P' : Measure Ω') {m : ℕ} (Z : ℕ → Ω → ℝ → Fin m → ℝ)
    (W W' : Ω' → ℝ → Fin m → ℝ) (h : CouplingConverges P P' Z W)
    (heq : ∀ᵐ ω ∂P', ∀ t : ℝ, 0 ≤ t → W ω t = W' ω t) : CouplingConverges P P' Z W' := by
  obtain ⟨Ω'', m'', P'', Y, Ylim, hP, hYn, hYl, hcad, hconv⟩ := h
  have hWW : IdentDistrib (fun ω (t : ℝ≥0) => W ω t) (fun ω (t : ℝ≥0) => W' ω t) P' P' := by
    refine IdentDistrib.of_ae_eq hYl.aemeasurable_snd ?_
    filter_upwards [heq] with ω hω
    funext t
    exact hω t t.2
  exact ⟨Ω'', m'', P'', Y, Ylim, hP, hYn, hYl.trans hWW, hcad, hconv⟩

theorem ctight_comp {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {m : ℕ}
    (Z : ℕ → Ω → ℝ → Fin m → ℝ) (hZ : IsCTight P Z) (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    IsCTight P (fun k => Z (φ k)) := by
  constructor
  · intro t ht η hη
    obtain ⟨K, hK⟩ := hZ.1 t ht η hη
    exact ⟨K, hφ.tendsto_atTop.eventually hK⟩
  · intro t ht ε hε η hη
    obtain ⟨δ, hδ, hK⟩ := hZ.2 t ht ε hε η hη
    exact ⟨δ, hδ, hφ.tendsto_atTop.eventually hK⟩

theorem tendsto_zero_of_supDist {m : ℕ} {f : ℕ → ℝ → Fin m → ℝ} {g : ℝ → Fin m → ℝ}
    (h : Tendsto (fun n => supDist (f n) g 0) atTop (𝓝 0)) :
    Tendsto (fun n => f n 0) atTop (𝓝 (g 0)) := by
  rw [tendsto_pi_nhds]
  intro j
  have hle : ∀ n, ENNReal.ofReal |f n 0 j - g 0 j| ≤ supDist (f n) g 0 := by
    intro n
    unfold supDist
    refine le_trans ?_ (le_iSup₂_of_le (f := fun s (_ : s ∈ Set.Icc (0:ℝ) 0) =>
      ENNReal.ofReal (∑ i, |f n s i - g s i|)) 0 ⟨le_rfl, le_rfl⟩ le_rfl)
    exact ENNReal.ofReal_le_ofReal (Finset.single_le_sum (f := fun i => |f n 0 i - g 0 i|)
      (fun i _ => abs_nonneg _) (Finset.mem_univ j))
  have h2 : Tendsto (fun n => ENNReal.ofReal |f n 0 j - g 0 j|) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun n => zero_le) hle
  have h3 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h2
  simp only [Function.comp_def, ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_zero] at h3
  rw [tendsto_iff_dist_tendsto_zero]
  simpa [Real.dist_eq] using h3

theorem xp_cont : Continuous (xp (N := N)) := by
  unfold xp
  exact continuous_pi fun i => continuous_apply _

theorem xp_meas : Measurable (xp (N := N)) := by
  unfold xp
  exact measurable_pi_lambda _ fun i => measurable_pi_apply _

theorem xhat0_meas {Ω : Type*} [MeasurableSpace Ω] (S : LoadBalancingSequence Ω N) (n : ℕ) :
    Measurable (Xhat0 S n) := by
  unfold Xhat0
  exact measurable_pi_lambda _ fun i =>
    (measurable_from_nat.comp (S.X0m_measurable n i)).div_const _

/-- The law of `X(0)` for any coupling limit of the scaled 5-tuple along a subsequence is `μ₀`. -/
theorem init_law {Ω : Type*} [MeasurableSpace Ω] (S : LoadBalancingSequence Ω N)
    (H : HeavyTraffic S) (μ₀ : ProbabilityMeasure (Fin N → ℝ)) (hIC : IC0 S μ₀)
    (χ : ℕ → ℕ) (hχ : StrictMono χ)
    {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (Zlim : Ω' → ℝ → Fin (N + N + N + N + N) → ℝ)
    (h : CouplingConverges S.P P' (fun k ω t => Fin.append (Fin.append (Fin.append (Fin.append
      (Xhat S (χ k) ω t) (Lhat S (χ k) ω t)) (Ehat S (χ k) ω t)) (Shat S (χ k) ω t))
      (PhatSharp H (χ k) ω t)) Zlim) :
    P'.map (fun ω => xp (Zlim ω 0)) = (μ₀ : Measure (Fin N → ℝ)) := by
  have := S.isProbability
  obtain ⟨Ω'', m'', P'', Y, Ylim, hP, hYn, hYl, hcad, hconv⟩ := h
  have he0 : Measurable (fun F : ℝ≥0 → Fin (N + N + N + N + N) → ℝ => xp (F 0)) :=
    xp_meas.comp (measurable_pi_apply 0)
  have hlimlaw : IdentDistrib (fun ω => xp (Ylim ω 0)) (fun ω => xp (Zlim ω 0)) P'' P' := by
    have := hYl.comp he0
    simpa [Function.comp_def] using this
  obtain ⟨k0, hk0⟩ := eventually_atTop.1 hYn
  have hXs_law : ∀ k, IdentDistrib (fun ω => xp (Y (k + k0) ω 0))
      (fun ω => Xhat S (χ (k + k0)) ω 0) P'' S.P := by
    intro k
    have := (hk0 (k + k0) (by omega)).comp he0
    simpa [Function.comp_def, xp_app] using this
  -- convergence in distribution on the coupling space
  have hTD1 : TendstoInDistribution (fun k ω => xp (Y (k + k0) ω 0)) atTop
      (fun ω => xp (Ylim ω 0)) (fun _ => P'') P'' := by
    refine tendstoInDistribution_of_ae_tendsto (fun k => (hXs_law k).aemeasurable_fst)
      hlimlaw.aemeasurable_fst ?_
    filter_upwards [hconv] with ω hω
    have h1 := tendsto_zero_of_supDist (hω 0 le_rfl)
    exact ((xp_cont (N := N)).tendsto _).comp
      ((tendsto_zero_of_supDist (hω 0 le_rfl)).comp (tendsto_add_atTop_nat k0))
  -- convergence in distribution of the prelimit initial states (IC₀ + Slutsky)
  obtain ⟨ν, hν, hνt⟩ := hIC
  have hYm : ∀ n, AEMeasurable (fun ω => Xhat S n ω 0) S.P := by
    intro n
    have := (scaled_tuple_regular S H n).1 0
    have h2 := (xp_meas (N := N)).comp this
    simpa [Function.comp_def, xp_app] using h2.aemeasurable
  have hTD0 : TendstoInDistribution (fun n => Xhat0 S n) atTop id (fun _ => S.P)
      (μ₀ : Measure (Fin N → ℝ)) := by
    refine ⟨fun n => (xhat0_meas S n).aemeasurable, aemeasurable_id, ?_⟩
    have e1 : (fun n => (⟨S.P.map (Xhat0 S n), Measure.isProbabilityMeasure_map
        (xhat0_meas S n).aemeasurable⟩ : ProbabilityMeasure (Fin N → ℝ))) = ν :=
      funext fun n => Subtype.ext (hν n).symm
    have e2 : (⟨(μ₀ : Measure (Fin N → ℝ)).map id, Measure.isProbabilityMeasure_map
        aemeasurable_id⟩ : ProbabilityMeasure (Fin N → ℝ)) = μ₀ :=
      Subtype.ext (by simp)
    rw [e1, e2]
    exact hνt
  have hdiff : TendstoInMeasure S.P ((fun n ω => Xhat S n ω 0) - fun n => Xhat0 S n) atTop 0 := by
    refine tendstoInMeasure_of_ne_top fun ε hε hεt => ?_
    have hεr : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεt
    have hsq : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹) atTop (𝓝 0) := by
      exact tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have hev : ∀ᶠ n : ℕ in atTop, (Real.sqrt n)⁻¹ < ε.toReal :=
      (tendsto_order.1 hsq).2 _ hεr
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with n hn
    symm
    refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 (xhat_initial_jump S n))
    simp only [Set.mem_ofPred_eq, Pi.sub_apply, Pi.zero_apply] at hω ⊢
    intro hall
    refine absurd hω (not_le.2 ?_)
    refine lt_of_le_of_lt ?_ ((ENNReal.ofReal_lt_ofReal_iff hεr).2 hn |>.trans_le
      (le_of_eq (ENNReal.ofReal_toReal hεt)))
    rw [edist_pi_le_iff]
    intro i
    rw [edist_dist, Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal (by simpa using hall i)
  have hSl := tendstoInDistribution_of_tendstoInMeasure_sub _ _ hTD0 hdiff hYm
  have hB : Tendsto (β := ProbabilityMeasure (Fin N → ℝ)) (fun n => (⟨S.P.map (fun ω => Xhat S n ω 0),
      Measure.isProbabilityMeasure_map (hYm n)⟩ : ProbabilityMeasure (Fin N → ℝ))) atTop (𝓝 μ₀) := by
    have e2 : (⟨(μ₀ : Measure (Fin N → ℝ)).map id, Measure.isProbabilityMeasure_map
        aemeasurable_id⟩ : ProbabilityMeasure (Fin N → ℝ)) = μ₀ :=
      Subtype.ext (by simp)
    have := hSl.tendsto
    rw [e2] at this
    exact this
  have hχk : Tendsto (fun k => χ (k + k0)) atTop atTop :=
    hχ.tendsto_atTop.comp (tendsto_add_atTop_nat k0)
  have hC := hB.comp hχk
  have hA := hTD1.tendsto
  have hA' := hC.congr (fun k => (Subtype.ext (hXs_law k).map_eq).symm :
    ∀ k, (⟨S.P.map (fun ω => Xhat S (χ (k + k0)) ω 0), Measure.isProbabilityMeasure_map
      (hYm _)⟩ : ProbabilityMeasure (Fin N → ℝ)) = ⟨P''.map (fun ω => xp (Y (k + k0) ω 0)),
      Measure.isProbabilityMeasure_map ((hXs_law k).aemeasurable_fst)⟩)
  have hu := congrArg Subtype.val (tendsto_nhds_unique (X := ProbabilityMeasure (Fin N → ℝ)) hA hA')
  simp only at hu
  rw [← hlimlaw.map_eq]
  exact hu

theorem G_app (σ : Fin N → ℝ) (x l e s p : Fin N → ℝ) :
    G σ (Fin.append (Fin.append (Fin.append (Fin.append x l) e) s) p) =
      Fin.append (Fin.append x l) (fun i => (e i - s i) / σ i) := by
  simp only [G, xp_app, lp_app, ep_app, sp_app]

theorem G_Z5 {Ω : Type*} [MeasurableSpace Ω] (S : LoadBalancingSequence Ω N)
    (H : HeavyTraffic S) (n : ℕ) (ω : Ω) (t : ℝ) :
    G (diffSigma H) (Fin.append (Fin.append (Fin.append (Fin.append
      (Xhat S n ω t) (Lhat S n ω t)) (Ehat S n ω t)) (Shat S n ω t)) (PhatSharp H n ω t)) =
    Fin.append (Fin.append (Xhat S n ω t) (Lhat S n ω t)) (Bhat H n ω t) := by
  rw [G_app]; rfl

theorem limit_solution {Ω : Type*} [MeasurableSpace Ω] (S : LoadBalancingSequence Ω N)
    (H : HeavyTraffic S) (μ₀ : ProbabilityMeasure (Fin N → ℝ)) (hIC : IC0 S μ₀)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ (Ω' : Type) (m' : MeasurableSpace Ω') (P' : Measure Ω')
      (F : Filtration ℝ≥0 m') (X L B β : Ω' → ℝ → Fin N → ℝ),
      IsWeakSolutionSDIR (driftB H) (driftM H) (diffSigma H) P' F X L B β ∧
      HasLaw (fun ω => X ω 0) (μ₀ : Measure (Fin N → ℝ)) P' ∧
      CouplingConverges S.P P'
        (fun k ω t => Fin.append (Fin.append (Xhat S (φ (ψ k)) ω t) (Lhat S (φ (ψ k)) ω t))
          (Bhat H (φ (ψ k)) ω t))
        (fun ω t => Fin.append (Fin.append (X ω t) (L ω t)) (B ω t)) := by
  have := S.isProbability
  have hct := ctight_comp S.P _ (proposition_4_1_i S H μ₀ hIC) φ hφ
  obtain ⟨ψ, hψ, Ω', m', P', Zlim, hP', hcontZ, hcc⟩ := ctight_subseq_coupling S.P _
    (fun k t => ((scaled_tuple_regular S H (φ k)).1 t).aemeasurable)
    (fun k => (scaled_tuple_regular S H (φ k)).2) hct
  have hcc' : CouplingConverges S.P P'
      (fun k ω t => Fin.append (Fin.append (Fin.append (Fin.append
        (Xhat S ((φ ∘ ψ) k) ω t) (Lhat S ((φ ∘ ψ) k) ω t)) (Ehat S ((φ ∘ ψ) k) ω t))
        (Shat S ((φ ∘ ψ) k) ω t)) (PhatSharp H ((φ ∘ ψ) k) ω t))
      (fun ω t => Fin.append (Fin.append (Fin.append (Fin.append
        (xp (Zlim ω t)) (lp (Zlim ω t))) (ep (Zlim ω t))) (sp (Zlim ω t))) (pp (Zlim ω t))) := by
    have e : (fun ω t => Fin.append (Fin.append (Fin.append (Fin.append
        (xp (Zlim ω t)) (lp (Zlim ω t))) (ep (Zlim ω t))) (sp (Zlim ω t))) (pp (Zlim ω t))) =
        Zlim := funext fun ω => funext fun t => recon _
    rw [e]
    exact hcc
  obtain ⟨F, Xv, Lv, Bv, β, hae, -, hsol⟩ := proposition_4_1_ii S H μ₀ hIC (φ ∘ ψ) (hφ.comp hψ)
    Ω' P' (fun ω t => xp (Zlim ω t)) (fun ω t => lp (Zlim ω t)) (fun ω t => ep (Zlim ω t))
    (fun ω t => sp (Zlim ω t)) (fun ω t => pp (Zlim ω t))
    (Eventually.of_forall fun ω i => ⟨hcontZ ω _, hcontZ ω _, hcontZ ω _, hcontZ ω _,
      hcontZ ω _⟩) hcc'
  refine ⟨ψ, hψ, Ω', m', P', F, Xv, Lv, Bv, β, hsol, ?_, ?_⟩
  · have hlaw := init_law S H μ₀ hIC (φ ∘ ψ) (hφ.comp hψ) P' Zlim hcc
    have hm0 : AEMeasurable (fun ω => xp (Zlim ω 0)) P' := by
      by_contra hne
      rw [Measure.map_of_not_aemeasurable hne] at hlaw
      have h1 := congrArg (fun μ : Measure (Fin N → ℝ) => μ Set.univ) hlaw
      simp at h1
    have heq : (fun ω => xp (Zlim ω 0)) =ᵐ[P'] (fun ω => Xv ω 0) := by
      filter_upwards [hae] with ω hω
      exact ((hω 0 le_rfl).1).symm
    exact ⟨hm0.congr heq, by rw [← Measure.map_congr heq]; exact hlaw⟩
  · have h1 := coupling_map S.P P' (diffSigma H) _ _ hcc
    simp only [G_Z5] at h1
    refine coupling_congr_lim S.P P' _ _ _ h1 ?_
    filter_upwards [hae] with ω hω t ht
    obtain ⟨h1, h2, h3⟩ := hω t ht
    rw [h1, h2, h3]
    rfl

end Aux_RankBasedSDI_p41iii

open Aux_RankBasedSDI_p41iii in
theorem solution {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (S : RankBasedSDI.LoadBalancing.LoadBalancingSequence Ω N)
    (H : RankBasedSDI.LoadBalancing.HeavyTraffic S) (μ₀ : ProbabilityMeasure (Fin N → ℝ))
    (hIC : RankBasedSDI.LoadBalancing.IC0 S μ₀) :
    ∃ (Ω' : Type) (mΩ' : MeasurableSpace Ω') (P' : Measure Ω') (F : Filtration ℝ≥0 mΩ')
      (X L B β : Ω' → ℝ → Fin N → ℝ),
      RankBasedSDI.LoadBalancing.IsWeakSolutionSDIR (RankBasedSDI.LoadBalancing.driftB H)
        (RankBasedSDI.LoadBalancing.driftM H) (RankBasedSDI.LoadBalancing.diffSigma H)
        P' F X L B β ∧
      HasLaw (fun ω => X ω 0) (μ₀ : Measure (Fin N → ℝ)) P' ∧
      CouplingConverges S.P P'
        (fun n ω t => Fin.append (Fin.append (RankBasedSDI.LoadBalancing.Xhat S n ω t)
          (RankBasedSDI.LoadBalancing.Lhat S n ω t)) (RankBasedSDI.LoadBalancing.Bhat H n ω t))
        (fun ω t => Fin.append (Fin.append (X ω t) (L ω t)) (B ω t)) := by
  open RankBasedSDI.LoadBalancing in
  obtain ⟨ψ0, -, Ω', m', P', F, X, L, B, β, hsol, hlaw, -⟩ :=
    limit_solution S H μ₀ hIC id strictMono_id
  refine ⟨Ω', m', P', F, X, L, B, β, hsol, hlaw, ?_⟩
  have := S.isProbability
  have := hsol.isProbability
  have hb : Antitone (driftB H) := fun a b hab =>
    mul_le_mul_of_nonneg_left (S.p_antitone hab) H.lam0_pos.le
  have hσ : ∀ i, 0 < diffSigma H i := fun i => Real.sqrt_pos.2
    (add_pos_of_pos_of_nonneg (H.lam_pos i) (mul_nonneg (H.mu_pos i).le (sq_nonneg _)))
  have hpu := (proposition_3_1 (driftB H) (driftM H) (diffSigma H) hb hσ).1
  refine coupling_of_subseq S.P P' _ _ (fun n t => ?_) (fun n => ?_) ?_ (fun φ hφ => ?_)
  · have := ((G_cont (diffSigma H)).measurable.comp ((scaled_tuple_regular S H n).1 t))
    simp only [Function.comp_def, G_Z5] at this
    exact this.aemeasurable
  · filter_upwards [(scaled_tuple_regular S H n).2] with ω hω
    have := G_cadlag (diffSigma H) _ hω
    simpa only [G_Z5] using this
  · refine Eventually.of_forall fun ω j => ?_
    refine Fin.addCases (fun a => ?_) (fun i => ?_) j
    · simp only [Fin.append_left]
      refine Fin.addCases (fun x => ?_) (fun l => ?_) a
      · simpa only [Fin.append_left] using hsol.continuous_X ω x
      · simpa only [Fin.append_right] using (hsol.regulator_L ω l).1
    · simpa only [Fin.append_right] using hsol.brownian.1.1 ω i
  · obtain ⟨ψ, hψ, Ω'', m'', P'', F'', X'', L'', B'', β'', hsol'', hlaw'', hcc''⟩ :=
      limit_solution S H μ₀ hIC φ hφ
    refine ⟨ψ, hψ, Ω'', m'', P'', _, hsol''.isProbability, ?_, hcc''⟩
    exact yamada_watanabe_SDIR _ _ _ hpu P'' P' F'' F X'' L'' B'' β'' X L B β hsol'' hsol
      (hlaw''.map_eq.trans hlaw.map_eq.symm)
