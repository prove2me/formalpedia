-- Prove2me | solution 1 for RankBasedSDI.LoadBalancing.coupling_of_subseq
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T16:25:36.224998+00:00
-- url     : https://prove2.me/submissions/c5669c5e-26de-4245-bc1a-e0ddef3e0ca9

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
import Theorems.hex_0a.hex_e5.Thm_EthierKurtz_cadlag_subsequence_coupling
import Theorems.hex_5d.hex_6e.Thm_EthierKurtz_cadlag_coupling_of_fdd_and_modulus
import Theorems.hex_86.hex_34.Thm_RankBasedSDI_LoadBalancing_ctight_of_couplingConverges
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Aux_RankBasedSDI_ct
open RankBasedSDI.LoadBalancing BellWilliams2001.ThresholdPolicy

variable {m : ℕ}

theorem eucl_le_l1 (x : Fin m → ℝ) :
    ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin m))‖ ≤ ∑ i, |x i| := by
  rw [EuclideanSpace.norm_eq]
  have h1 : ∑ i, ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin m)) i‖ ^ 2 ≤ (∑ i, |x i|) ^ 2 := by
    have := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun i => |x i|)
      (fun i _ => abs_nonneg _)
    simpa [Real.norm_eq_abs] using this
  calc √(∑ i, ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin m)) i‖ ^ 2)
      ≤ √((∑ i, |x i|) ^ 2) := Real.sqrt_le_sqrt h1
    _ = ∑ i, |x i| := Real.sqrt_sq (Finset.sum_nonneg fun i _ => abs_nonneg _)

theorem coord_le_eucl (x : EuclideanSpace ℝ (Fin m)) (i : Fin m) : |WithLp.ofLp x i| ≤ ‖x‖ := by
  have := PiLp.norm_apply_le x i
  rwa [Real.norm_eq_abs] at this

/-- Dyadic times `j / 2ᵏ`. -/
noncomputable def dy (k j : ℕ) : ℝ≥0 := ⟨(j : ℝ) / 2 ^ k, by positivity⟩

/-- The dyadic upper approximation `⌈t 2ᵏ⌉ / 2ᵏ` of `t`. -/
noncomputable def qk (k : ℕ) (t : ℝ≥0) : ℝ≥0 := dy k ⌈(t : ℝ) * 2 ^ k⌉₊

theorem qk_ge (k : ℕ) (t : ℝ≥0) : (t : ℝ) ≤ qk k t := by
  show (t : ℝ) ≤ (⌈(t : ℝ) * 2 ^ k⌉₊ : ℝ) / 2 ^ k
  rw [le_div_iff₀ (by positivity)]
  exact Nat.le_ceil _

theorem qk_le (k : ℕ) (t : ℝ≥0) : (qk k t : ℝ) ≤ t + 1 / 2 ^ k := by
  show (⌈(t : ℝ) * 2 ^ k⌉₊ : ℝ) / 2 ^ k ≤ t + 1 / 2 ^ k
  rw [div_le_iff₀ (by positivity), add_mul, one_div, inv_mul_cancel₀ (by positivity)]
  exact (Nat.ceil_lt_add_one (by positivity)).le

theorem qk_tendsto (t : ℝ≥0) :
    Tendsto (fun k => (qk k t : ℝ)) atTop (𝓝[≥] (t : ℝ)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => qk_ge k t⟩
  have h2 : Tendsto (fun k : ℕ => (t : ℝ) + 1 / 2 ^ k) atTop (𝓝 ((t : ℝ) + 0)) := by
    refine tendsto_const_nhds.add ?_
    simp only [one_div, ← inv_pow]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  rw [add_zero] at h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (qk_ge · t) (qk_le · t)

/-- From real-time càdlàg coordinates to an `ℝ≥0`-indexed càdlàg Euclidean path. -/
theorem path_cadlag {f : ℝ → Fin m → ℝ} (hf : ∀ i, IsCadlag (fun t => f t i)) :
    (∀ t : ℝ≥0, ContinuousWithinAt
      (fun s : ℝ≥0 => (WithLp.toLp 2 (f s) : EuclideanSpace ℝ (Fin m))) (Ici t) t) ∧
    ∀ t : ℝ≥0, 0 < t → ∃ a : EuclideanSpace ℝ (Fin m),
      Tendsto (fun s : ℝ≥0 => (WithLp.toLp 2 (f s) : EuclideanSpace ℝ (Fin m))) (𝓝[<] t) (𝓝 a) := by
  have hT : Continuous (WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m)) :=
    PiLp.continuous_toLp 2 _
  refine ⟨fun t => ?_, fun t ht => ?_⟩
  · have hc : ContinuousWithinAt (fun s : ℝ≥0 => f s) (Ici t) t :=
      continuousWithinAt_pi.2 fun i => ((hf i).1 t t.2).comp
        NNReal.continuous_coe.continuousWithinAt (fun s hs => (NNReal.coe_le_coe.2 hs))
    exact hT.continuousAt.comp_continuousWithinAt hc
  · have ht' : (0 : ℝ) < t := ht
    choose l hl using fun i => (hf i).2 t ht'
    have htc : Tendsto (fun s : ℝ≥0 => (s : ℝ)) (𝓝[<] t) (𝓝[<] (t : ℝ)) :=
      NNReal.continuous_coe.continuousWithinAt.tendsto_nhdsWithin
        (fun s hs => NNReal.coe_lt_coe.2 hs)
    refine ⟨WithLp.toLp 2 l, (hT.tendsto _).comp (tendsto_pi_nhds.2 fun i => (hl i).comp htc)⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}


variable (Z : ℕ → Ω → ℝ → Fin m → ℝ)

/-- Measurable representatives at the dyadic times. -/
noncomputable def gq (hmeas : ∀ n (t : ℝ≥0), AEMeasurable (fun ω => Z n ω t) P) (n k j : ℕ) :
    Ω → Fin m → ℝ :=
  (hmeas n (dy k j)).mk _

def Bad (hmeas : ∀ n (t : ℝ≥0), AEMeasurable (fun ω => Z n ω t) P) (n : ℕ) : Set Ω :=
  {ω | ¬ ((∀ i, IsCadlag (fun t => Z n ω t i)) ∧ ∀ k j, Z n ω (dy k j) = gq Z hmeas n k j ω)}

def Gd (hmeas : ∀ n (t : ℝ≥0), AEMeasurable (fun ω => Z n ω t) P) (n : ℕ) : Set Ω :=
  (toMeasurable P (Bad Z hmeas n))ᶜ

/-- The measurable càdlàg version. -/
noncomputable def Zv (hmeas : ∀ n (t : ℝ≥0), AEMeasurable (fun ω => Z n ω t) P) (n : ℕ)
    (t : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ (Fin m) :=
  (Gd Z hmeas n).indicator (fun ω => (WithLp.toLp 2 (Z n ω t) : EuclideanSpace ℝ (Fin m))) ω

variable {Z}

theorem Gd_meas (hmeas : ∀ n (t : ℝ≥0), AEMeasurable (fun ω => Z n ω t) P) (n : ℕ) :
    MeasurableSet (Gd Z hmeas n) :=
  (measurableSet_toMeasurable _ _).compl

theorem Gd_compl_null (hmeas : ∀ n (t : ℝ≥0), AEMeasurable (fun ω => Z n ω t) P)
    (hcad : ∀ n, ∀ᵐ ω ∂P, ∀ i : Fin m, IsCadlag (fun t => Z n ω t i)) (n : ℕ) :
    P (Gd Z hmeas n)ᶜ = 0 := by
  rw [Gd, compl_compl, measure_toMeasurable]
  have h : ∀ᵐ ω ∂P, (∀ i, IsCadlag (fun t => Z n ω t i)) ∧
      ∀ k j, Z n ω (dy k j) = gq Z hmeas n k j ω :=
    (hcad n).and (ae_all_iff.2 fun k => ae_all_iff.2 fun j => (hmeas n (dy k j)).ae_eq_mk)
  rw [ae_iff] at h
  exact h

theorem mem_Gd {hmeas : ∀ n (t : ℝ≥0), AEMeasurable (fun ω => Z n ω t) P} {n : ℕ} {ω : Ω}
    (hω : ω ∈ Gd Z hmeas n) :
    (∀ i, IsCadlag (fun t => Z n ω t i)) ∧ ∀ k j, Z n ω (dy k j) = gq Z hmeas n k j ω := by
  by_contra h
  exact hω (subset_toMeasurable P _ h)

theorem Zv_meas (hmeas : ∀ n (t : ℝ≥0), AEMeasurable (fun ω => Z n ω t) P) (n : ℕ) (t : ℝ≥0) :
    Measurable (Zv Z hmeas n t) := by
  have hT : Continuous (WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m)) :=
    PiLp.continuous_toLp 2 _
  refine measurable_of_tendsto_metrizable (f := fun k ω => (Gd Z hmeas n).indicator
    (fun ω => (WithLp.toLp 2 (gq Z hmeas n k ⌈(t : ℝ) * 2 ^ k⌉₊ ω) : EuclideanSpace ℝ (Fin m))) ω)
    (fun k => ((WithLp.measurable_toLp 2 (Fin m → ℝ)).comp
      (AEMeasurable.measurable_mk _)).indicator (Gd_meas hmeas n)) ?_
  refine tendsto_pi_nhds.2 fun ω => ?_
  by_cases hω : ω ∈ Gd Z hmeas n
  · simp only [Zv, Set.indicator_of_mem hω]
    have hg := mem_Gd hω
    have : (fun k => (WithLp.toLp 2 (gq Z hmeas n k ⌈(t : ℝ) * 2 ^ k⌉₊ ω) :
        EuclideanSpace ℝ (Fin m))) =
        fun k => (WithLp.toLp 2 (Z n ω (qk k t)) : EuclideanSpace ℝ (Fin m)) := by
      funext k; rw [← hg.2]; rfl
    rw [this]
    exact (hT.tendsto _).comp (tendsto_pi_nhds.2 fun i =>
      ((hg.1 i).1 t t.2).tendsto.comp (qk_tendsto t))
  · simp only [Zv, Set.indicator_of_notMem hω]
    exact tendsto_const_nhds

theorem Zv_cadlag (hmeas : ∀ n (t : ℝ≥0), AEMeasurable (fun ω => Z n ω t) P) (n : ℕ) :
    EthierKurtz.HasCadlagPaths (Zv Z hmeas n) := by
  intro ω
  by_cases hω : ω ∈ Gd Z hmeas n
  · simp only [Zv, Set.indicator_of_mem hω]
    exact path_cadlag (mem_Gd hω).1
  · simp only [Zv, Set.indicator_of_notMem hω]
    exact ⟨fun t => continuousWithinAt_const, fun t _ => ⟨0, tendsto_const_nhds⟩⟩

theorem Zv_ae (hmeas : ∀ n (t : ℝ≥0), AEMeasurable (fun ω => Z n ω t) P)
    (hcad : ∀ n, ∀ᵐ ω ∂P, ∀ i : Fin m, IsCadlag (fun t => Z n ω t i)) (n : ℕ) :
    ∀ᵐ ω ∂P, ∀ t, Zv Z hmeas n t ω = WithLp.toLp 2 (Z n ω t) := by
  have : ∀ᵐ ω ∂P, ω ∈ Gd Z hmeas n := by
    rw [ae_iff]; exact Gd_compl_null hmeas hcad n
  filter_upwards [this] with ω hω t
  simp only [Zv, Set.indicator_of_mem hω]


abbrev CPath (m : ℕ) := {x : ℝ≥0 → EuclideanSpace ℝ (Fin m) // Continuous x}
abbrev DPath (m : ℕ) := {x : ℝ≥0 → EuclideanSpace ℝ (Fin m) //
  (∀ t, ContinuousWithinAt x (Set.Ici t) t) ∧ ∀ t : ℝ≥0, 0 < t → ∃ v, Tendsto x (𝓝[<] t) (𝓝 v)}

theorem ctight_main (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℕ → Ω → ℝ → Fin m → ℝ)
    (hmeas : ∀ n (t : ℝ≥0), AEMeasurable (fun ω => Z n ω t) P)
    (hcad : ∀ n, ∀ᵐ ω ∂P, ∀ i : Fin m, IsCadlag (fun t => Z n ω t i))
    (hct : IsCTight P Z) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω')
      (Zlim : Ω' → ℝ → Fin m → ℝ), IsProbabilityMeasure P' ∧
      (∀ ω (i : Fin m), ContinuousOn (fun t => Zlim ω t i) (Set.Ici 0)) ∧
      CouplingConverges P P' (fun k => Z (ψ k)) Zlim := by
  -- compact containment
  have hB : ∀ T : ℝ≥0, ∀ η : ℝ, 0 < η → ∃ R : ℝ, ∀ᶠ n in atTop,
      P {w | ∃ t : ℝ≥0, t ≤ T ∧ R < ‖Zv Z hmeas n t w‖} ≤ ENNReal.ofReal η := by
    intro T η hη
    obtain ⟨K, hK⟩ := hct.1 T T.2 η hη
    refine ⟨max K 0, ?_⟩
    filter_upwards [hK] with n hn
    have hsub : {w | ∃ t : ℝ≥0, t ≤ T ∧ max K 0 < ‖Zv Z hmeas n t w‖} ⊆
        (Gd Z hmeas n)ᶜ ∪ {ω | ENNReal.ofReal K < supDist (Z n ω) (fun _ _ => 0) T} := by
      rintro w ⟨t, htT, hR⟩
      by_cases hw : w ∈ Gd Z hmeas n
      · right
        simp only [Zv, Set.indicator_of_mem hw] at hR
        have hx : max K 0 < ∑ i, |Z n w t i| := lt_of_lt_of_le hR (eucl_le_l1 _)
        have h2 : ENNReal.ofReal (∑ i, |Z n w t i|) ≤ supDist (Z n w) (fun _ _ => 0) T := by
          unfold supDist
          exact le_iSup₂_of_le (t : ℝ) ⟨t.2, htT⟩ (by simp)
        exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff
          (by linarith [le_max_right K 0])).2 (lt_of_le_of_lt (le_max_left _ _) hx)) h2
      · left; exact hw
    calc _ ≤ P ((Gd Z hmeas n)ᶜ ∪ {ω | ENNReal.ofReal K < supDist (Z n ω) (fun _ _ => 0) T}) :=
          measure_mono hsub
      _ ≤ P (Gd Z hmeas n)ᶜ + P {ω | ENNReal.ofReal K < supDist (Z n ω) (fun _ _ => 0) T} :=
          measure_union_le _ _
      _ ≤ 0 + ENNReal.ofReal η := by rw [Gd_compl_null hmeas hcad n]; exact add_le_add le_rfl hn
      _ = _ := zero_add _
  -- modulus
  have hmod : ∀ T : ℝ≥0, ∀ ε η : ℝ, 0 < ε → 0 < η →
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
        P {w | ∃ s t : ℝ≥0, s ≤ T ∧ t ≤ T ∧ dist s t ≤ δ ∧
          ε ≤ ‖Zv Z hmeas n s w - Zv Z hmeas n t w‖} ≤ ENNReal.ofReal η := by
    intro T ε η hε hη
    obtain ⟨δ, hδ, hev⟩ := hct.2 T T.2 (ε / 2) (by linarith) η hη
    refine ⟨δ, hδ, ?_⟩
    filter_upwards [hev] with n hn
    have hsub : {w | ∃ s t : ℝ≥0, s ≤ T ∧ t ≤ T ∧ dist s t ≤ δ ∧
        ε ≤ ‖Zv Z hmeas n s w - Zv Z hmeas n t w‖} ⊆
        (Gd Z hmeas n)ᶜ ∪ {ω | ENNReal.ofReal (ε / 2) < modulus (Z n ω) T δ} := by
      rintro w ⟨s, t, hsT, htT, hst, hX⟩
      by_cases hw : w ∈ Gd Z hmeas n
      · right
        simp only [Zv, Set.indicator_of_mem hw, ← WithLp.toLp_sub] at hX
        have hx : ε ≤ ∑ i, |Z n w s i - Z n w t i| := by
          have := eucl_le_l1 (Z n w s - Z n w t)
          simp only [Pi.sub_apply] at this
          linarith
        have h2 : ENNReal.ofReal (∑ i, |Z n w s i - Z n w t i|) ≤ modulus (Z n w) T δ := by
          unfold modulus
          refine le_iSup_of_le (s : ℝ) (le_iSup_of_le (t : ℝ) (le_iSup_of_le
            ⟨⟨s.2, hsT⟩, ⟨t.2, htT⟩, ?_⟩ le_rfl))
          rw [NNReal.dist_eq] at hst; exact hst
        refine lt_of_lt_of_le ?_ ((ENNReal.ofReal_le_ofReal hx).trans h2)
        exact (ENNReal.ofReal_lt_ofReal_iff hε).2 (by linarith)
      · left; exact hw
    calc _ ≤ P ((Gd Z hmeas n)ᶜ ∪ {ω | ENNReal.ofReal (ε / 2) < modulus (Z n ω) T δ}) :=
          measure_mono hsub
      _ ≤ P (Gd Z hmeas n)ᶜ + P {ω | ENNReal.ofReal (ε / 2) < modulus (Z n ω) T δ} :=
          measure_union_le _ _
      _ ≤ 0 + ENNReal.ofReal η := by rw [Gd_compl_null hmeas hcad n]; exact add_le_add le_rfl hn
      _ = _ := zero_add _
  obtain ⟨ψ, hψ, Q, hQ, hlaw, hconv⟩ := EthierKurtz.cadlag_subsequence_coupling
    (Ω := fun _ => Ω) (fun _ => P) (fun n => Zv Z hmeas n) (fun n t => Zv_meas hmeas n t)
    (fun n => Zv_cadlag hmeas n) hB hmod
  have hcoord : ∀ i : Fin m, Continuous fun v : EuclideanSpace ℝ (Fin m) => WithLp.ofLp v i :=
    fun i => (continuous_apply i).comp (PiLp.continuous_ofLp 2 _)
  let Ylim : CPath m × (ℕ → DPath m) → ℝ → Fin m → ℝ := fun z t => WithLp.ofLp (z.1.val t.toNNReal)
  let Y : ℕ → CPath m × (ℕ → DPath m) → ℝ → Fin m → ℝ := fun k z t => WithLp.ofLp ((z.2 k).val t.toNNReal)
  have hΦ : Measurable fun (x : ℝ≥0 → EuclideanSpace ℝ (Fin m)) (t : ℝ≥0) => WithLp.ofLp (x t) :=
    measurable_pi_lambda _ fun t => (WithLp.measurable_ofLp 2 _).comp (measurable_pi_apply t)
  have hYlim_meas : Measurable fun z (t : ℝ≥0) => Ylim z t := by
    have : (fun z (t : ℝ≥0) => Ylim z t) = (fun (x : ℝ≥0 → EuclideanSpace ℝ (Fin m)) (t : ℝ≥0) =>
        WithLp.ofLp (x t)) ∘ (fun z => z.1.val) := by
      funext z t; simp [Ylim]
    rw [this]
    exact hΦ.comp (measurable_subtype_coe.comp measurable_fst)
  refine ⟨ψ, hψ, _, inferInstance, Q, Ylim, hQ, fun z i => ?_, _, inferInstance, Q, Y, Ylim, hQ,
    Eventually.of_forall fun k => ?_, IdentDistrib.refl hYlim_meas.aemeasurable,
    fun k z i => ?_, ?_⟩
  · exact ((hcoord i).comp (z.1.2.comp continuous_real_toNNReal)).continuousOn
  · have hg : Measurable fun z : CPath m × (ℕ → DPath m) => ((z.2 k).val : ℝ≥0 → EuclideanSpace ℝ (Fin m)) :=
      measurable_subtype_coe.comp ((measurable_pi_apply k).comp measurable_snd)
    have hh : Measurable fun w (t : ℝ≥0) => Zv Z hmeas (ψ k) t w :=
      measurable_pi_lambda _ fun t => Zv_meas hmeas (ψ k) t
    have hid : IdentDistrib (fun z : CPath m × (ℕ → DPath m) => ((z.2 k).val : ℝ≥0 → EuclideanSpace ℝ (Fin m)))
        (fun w (t : ℝ≥0) => Zv Z hmeas (ψ k) t w) Q P :=
      ⟨hg.aemeasurable, hh.aemeasurable, hlaw k⟩
    have h1 := hid.comp hΦ
    have hae : ((fun (x : ℝ≥0 → EuclideanSpace ℝ (Fin m)) (t : ℝ≥0) => WithLp.ofLp (x t)) ∘
        fun w (t : ℝ≥0) => Zv Z hmeas (ψ k) t w) =ᵐ[P] fun ω (t : ℝ≥0) => Z (ψ k) ω t := by
      filter_upwards [Zv_ae hmeas hcad (ψ k)] with ω hω
      funext t
      simp only [Function.comp_apply, hω t]
    have h2 := h1.trans (IdentDistrib.of_ae_eq (hΦ.comp hh).aemeasurable hae)
    have : (fun z (t : ℝ≥0) => Y k z t) = (fun (x : ℝ≥0 → EuclideanSpace ℝ (Fin m)) (t : ℝ≥0) =>
        WithLp.ofLp (x t)) ∘ (fun z : CPath m × (ℕ → DPath m) => ((z.2 k).val : ℝ≥0 → EuclideanSpace ℝ (Fin m))) := by
      funext z t; simp [Y]
    rw [this]
    exact h2
  · have hx := (z.2 k).2
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · exact (hcoord i).continuousAt.comp_continuousWithinAt ((hx.1 t.toNNReal).comp
        continuous_real_toNNReal.continuousWithinAt
        (fun r hr => Set.mem_Ici.2 (Real.toNNReal_le_toNNReal (Set.mem_Ici.1 hr))))
    · obtain ⟨v, hv⟩ := hx.2 t.toNNReal (Real.toNNReal_pos.2 ht)
      have htn : Tendsto Real.toNNReal (𝓝[<] t) (𝓝[<] t.toNNReal) :=
        continuous_real_toNNReal.continuousWithinAt.tendsto_nhdsWithin
          (fun r hr => (Real.toNNReal_lt_toNNReal_iff ht).2 hr)
      exact ⟨WithLp.ofLp v i, ((hcoord i).tendsto v).comp (hv.comp htn)⟩
  · filter_upwards [hconv] with z hz t ht
    refine ENNReal.tendsto_nhds_zero.2 fun e he => ?_
    rcases eq_or_ne e ⊤ with rfl | hne
    · exact Eventually.of_forall fun _ => le_top
    have he' : 0 < e.toReal := ENNReal.toReal_pos he.ne' hne
    set ε := e.toReal / (m + 1) with hεdef
    have hε : 0 < ε := by positivity
    filter_upwards [hz t.toNNReal ε hε] with n hn
    unfold supDist
    refine iSup₂_le fun s hs => ?_
    have h := hn s.toNNReal (Real.toNNReal_le_toNNReal hs.2)
    have hsum : ∑ i, |Y n z s i - Ylim z s i| ≤ ∑ _i : Fin m, ε := by
      refine Finset.sum_le_sum fun i _ => ?_
      have := coord_le_eucl ((z.2 n).val s.toNNReal - z.1.val s.toNNReal) i
      simp only [WithLp.ofLp_sub, Pi.sub_apply] at this
      exact this.trans h.le
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hme : (m : ℝ) * ε ≤ e.toReal := by
      rw [hεdef, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith
    calc ENNReal.ofReal (∑ i, |Y n z s i - Ylim z s i|) ≤ ENNReal.ofReal e.toReal :=
          ENNReal.ofReal_le_ofReal (hsum.trans hme)
      _ = e := ENNReal.ofReal_toReal hne

end Aux_RankBasedSDI_ct

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Aux_RankBasedSDI_cs
open RankBasedSDI.LoadBalancing BellWilliams2001.ThresholdPolicy Aux_RankBasedSDI_ct

variable {m : ℕ}

theorem subseq_principle {X : Type*} [TopologicalSpace X] (x : ℕ → X) (a : X)
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Tendsto (fun k => x (φ (ψ k))) atTop (𝓝 a)) : Tendsto x atTop (𝓝 a) := by
  by_contra hne
  obtain ⟨s, hs, hfr⟩ := not_tendsto_iff_exists_frequently_notMem.1 hne
  obtain ⟨φ, hφ, hφs⟩ := extraction_of_frequently_atTop hfr
  obtain ⟨ψ, -, hψ⟩ := h φ hφ
  obtain ⟨k, hk⟩ := (hψ.eventually (show ∀ᶠ y in 𝓝 a, y ∈ s from hs)).exists
  exact hφs (ψ k) hk

theorem modulus_mono (f : ℝ → Fin m → ℝ) (t : ℝ) {δ δ' : ℝ} (h : δ ≤ δ') :
    modulus f t δ ≤ modulus f t δ' := by
  unfold modulus
  exact iSup₂_mono fun u s => iSup_mono' fun hc => ⟨⟨hc.1, hc.2.1, hc.2.2.trans h⟩, le_rfl⟩

theorem ct2_of_subseq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z : ℕ → Ω → ℝ → Fin m → ℝ)
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      IsCTight P (fun k => Z (φ (ψ k)))) :
    ∀ t : ℝ, 0 ≤ t → ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      P {ω | ENNReal.ofReal ε < modulus (Z n ω) t δ} ≤ ENNReal.ofReal η := by
  intro t ht ε hε η hη
  by_contra hne
  push Not at hne
  have hfr : ∀ j : ℕ, ∃ᶠ n in atTop, ENNReal.ofReal η <
      P {ω | ENNReal.ofReal ε < modulus (Z n ω) t (1 / ((j : ℝ) + 1))} :=
    fun j => hne _ (by positivity)
  obtain ⟨φ, hφ, hφP⟩ := extraction_forall_of_frequently hfr
  obtain ⟨ψ, hψ, hct⟩ := h φ hφ
  obtain ⟨δ, hδ, hev⟩ := hct.2 t ht ε hε η hη
  obtain ⟨J, hJ⟩ := exists_nat_one_div_lt hδ
  obtain ⟨k, hk1, hk2⟩ := (hev.and (hψ.tendsto_atTop.eventually_ge_atTop J)).exists
  have hsub : {ω | ENNReal.ofReal ε < modulus (Z (φ (ψ k)) ω) t (1 / ((ψ k : ℝ) + 1))} ⊆
      {ω | ENNReal.ofReal ε < modulus (Z (φ (ψ k)) ω) t δ} := by
    intro ω hω
    refine lt_of_lt_of_le hω (modulus_mono _ _ ?_)
    have hJk : (J : ℝ) ≤ ψ k := by exact_mod_cast hk2
    have : 1 / ((ψ k : ℝ) + 1) ≤ 1 / ((J : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity); linarith
    linarith
  exact absurd (lt_of_lt_of_le (hφP (ψ k)) ((measure_mono hsub).trans hk1)) (lt_irrefl _)

/-! Dyadic uniform-continuity event. -/

def UCD (T j i : ℕ) : Set (ℝ≥0 → Fin m → ℝ) :=
  ⋂ k : ℕ, ⋂ a : ℕ, ⋂ b : ℕ, {f | dy k a ≤ T → dy k b ≤ T →
    dist (dy k a) (dy k b) ≤ 1 / ((i : ℝ) + 1) → dist (f (dy k a)) (f (dy k b)) ≤ 1 / ((j : ℝ) + 1)}

def SC : Set (ℝ≥0 → Fin m → ℝ) := ⋂ T : ℕ, ⋂ j : ℕ, ⋃ i : ℕ, UCD T j i

theorem SC_meas : MeasurableSet (SC (m := m)) := by
  refine MeasurableSet.iInter fun T => MeasurableSet.iInter fun j => MeasurableSet.iUnion fun i =>
    MeasurableSet.iInter fun k => MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => ?_
  by_cases h : dy k a ≤ T ∧ dy k b ≤ T ∧ dist (dy k a) (dy k b) ≤ 1 / ((i : ℝ) + 1)
  · have : {f : ℝ≥0 → Fin m → ℝ | dy k a ≤ T → dy k b ≤ T →
        dist (dy k a) (dy k b) ≤ 1 / ((i : ℝ) + 1) →
        dist (f (dy k a)) (f (dy k b)) ≤ 1 / ((j : ℝ) + 1)} =
        {f | dist (f (dy k a)) (f (dy k b)) ≤ 1 / ((j : ℝ) + 1)} := by
      ext f; simp only [mem_setOf_eq, h.1, h.2.1, h.2.2, forall_const]
    rw [this]
    exact measurableSet_le ((measurable_pi_apply _).dist (measurable_pi_apply _)) measurable_const
  · have : {f : ℝ≥0 → Fin m → ℝ | dy k a ≤ T → dy k b ≤ T →
        dist (dy k a) (dy k b) ≤ 1 / ((i : ℝ) + 1) →
        dist (f (dy k a)) (f (dy k b)) ≤ 1 / ((j : ℝ) + 1)} = univ := by
      ext f; simp only [mem_setOf_eq, mem_univ, iff_true]
      intro h1 h2 h3; exact absurd ⟨h1, h2, h3⟩ h
    rw [this]; exact MeasurableSet.univ

theorem mem_SC_of_continuous {f : ℝ≥0 → Fin m → ℝ} (hf : Continuous f) : f ∈ SC := by
  simp only [SC, UCD, mem_iInter, mem_iUnion, mem_setOf_eq]
  intro T j
  have hu : UniformContinuousOn f (Icc 0 (T : ℝ≥0)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf.continuousOn
  obtain ⟨δ, hδ, hδf⟩ := Metric.uniformContinuousOn_iff.1 hu (1 / ((j : ℝ) + 1)) (by positivity)
  obtain ⟨i, hi⟩ := exists_nat_one_div_lt hδ
  exact ⟨i, fun k a b ha hb hab =>
    (hδf _ ⟨zero_le, ha⟩ _ ⟨zero_le, hb⟩ (lt_of_le_of_lt hab hi)).le⟩

theorem qk_tendsto' (x : ℝ≥0) : Tendsto (fun k => qk k x) atTop (𝓝[≥] x) := by
  have h := qk_tendsto x
  have h1 : Tendsto (fun k => qk k x) atTop (𝓝 x) :=
    NNReal.tendsto_coe.1 (h.mono_right nhdsWithin_le_nhds)
  exact tendsto_nhdsWithin_iff.2 ⟨h1, Eventually.of_forall fun k => NNReal.coe_le_coe.1 (qk_ge k x)⟩

theorem continuous_of_SC {f : ℝ≥0 → Fin m → ℝ} (hS : f ∈ SC)
    (hr : ∀ t, ContinuousWithinAt f (Ici t) t) : Continuous f := by
  have key : ∀ (T j i : ℕ), f ∈ UCD T j i → ∀ x y : ℝ≥0, x < T → y < T →
      dist x y < 1 / ((i : ℝ) + 1) → dist (f x) (f y) ≤ 1 / ((j : ℝ) + 1) := by
    intro T j i hU x y hx hy hxy
    have hfx : Tendsto (fun k => f (qk k x)) atTop (𝓝 (f x)) := (hr x).tendsto.comp (qk_tendsto' x)
    have hfy : Tendsto (fun k => f (qk k y)) atTop (𝓝 (f y)) := (hr y).tendsto.comp (qk_tendsto' y)
    have hqx := (qk_tendsto' x).mono_right nhdsWithin_le_nhds
    have hqy := (qk_tendsto' y).mono_right nhdsWithin_le_nhds
    have hd : Tendsto (fun k => dist (qk k x) (qk k y)) atTop (𝓝 (dist x y)) := hqx.dist hqy
    have hev : ∀ᶠ k in atTop, dist (f (qk k x)) (f (qk k y)) ≤ 1 / ((j : ℝ) + 1) := by
      filter_upwards [hqx.eventually (gt_mem_nhds hx), hqy.eventually (gt_mem_nhds hy),
        hd.eventually (gt_mem_nhds hxy)] with k h1 h2 h3
      simp only [UCD, mem_iInter, mem_setOf_eq] at hU
      exact hU k _ _ h1.le h2.le h3.le
    exact le_of_tendsto (hfx.dist hfy) hev
  rw [Metric.continuous_iff]
  intro t ε hε
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
  obtain ⟨T, hT⟩ := exists_nat_gt ((t : ℝ) + 1)
  simp only [SC, mem_iInter, mem_iUnion] at hS
  obtain ⟨i, hi⟩ := hS T j
  refine ⟨min (1 / ((i : ℝ) + 1)) 1, by positivity, fun y hy => ?_⟩
  have hy1 := lt_of_lt_of_le hy (min_le_right _ _)
  have hyi := lt_of_lt_of_le hy (min_le_left _ _)
  have htT : t < (T : ℝ≥0) := by
    rw [← NNReal.coe_lt_coe]; push_cast; linarith
  have hyT : y < (T : ℝ≥0) := by
    rw [NNReal.dist_eq] at hy1
    rw [← NNReal.coe_lt_coe]; push_cast
    have := (abs_lt.1 hy1).2; linarith
  exact lt_of_le_of_lt (key T j i hi y t hyT htT hyi) hj

theorem dist_lt_of_supDist {f g : ℝ → Fin m → ℝ} {T s ε : ℝ} (hε : 0 < ε) (hs0 : 0 ≤ s)
    (hsT : s ≤ T) (h : supDist f g T < ENNReal.ofReal ε) : dist (f s) (g s) < ε := by
  have h2 : ENNReal.ofReal (∑ i, |f s i - g s i|) ≤ supDist f g T := by
    unfold supDist; exact le_iSup₂_of_le s ⟨hs0, hsT⟩ le_rfl
  have h3 : ∑ i, |f s i - g s i| < ε :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _)).1
      (lt_of_le_of_lt h2 h)
  refine (dist_pi_lt_iff hε).2 fun i => ?_
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (Finset.single_le_sum (f := fun i => |f s i - g s i|)
    (fun i _ => abs_nonneg _) (Finset.mem_univ i)) h3

theorem tendsto_of_supDist {Y : ℕ → ℝ → Fin m → ℝ} {g : ℝ → Fin m → ℝ} {T t : ℝ} (ht0 : 0 ≤ t)
    (htT : t ≤ T) (hc : Tendsto (fun n => supDist (Y n) g T) atTop (𝓝 0)) :
    Tendsto (fun n => Y n t) atTop (𝓝 (g t)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hc.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))] with n hn
  exact dist_lt_of_supDist hε ht0 htT hn

theorem rc_of_supDist {Y : ℕ → ℝ → Fin m → ℝ} {g : ℝ → Fin m → ℝ}
    (hY : ∀ n i, IsCadlag (fun t => Y n t i))
    (hc : ∀ t : ℝ, 0 ≤ t → Tendsto (fun n => supDist (Y n) g t) atTop (𝓝 0)) :
    ∀ t : ℝ≥0, ContinuousWithinAt (fun s : ℝ≥0 => g s) (Ici t) t := by
  intro t
  have hx : (0 : ℝ) ≤ t := t.2
  have hreal : ContinuousWithinAt g (Ici (t : ℝ)) t := by
    refine continuousWithinAt_of_locally_uniform_approx_of_continuousWithinAt
      (Set.self_mem_Ici) fun u hu => ?_
    obtain ⟨ε, hε, hεu⟩ := Metric.mem_uniformity_dist.1 hu
    obtain ⟨n, hn⟩ := ((hc ((t : ℝ) + 1) (by linarith)).eventually
      (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))).exists
    refine ⟨Icc (t : ℝ) ((t : ℝ) + 1), Icc_mem_nhdsGE (by linarith), Y n,
      continuousWithinAt_pi.2 fun i => (hY n i).1 t hx, fun y hy => hεu ?_⟩
    rw [dist_comm]
    exact dist_lt_of_supDist hε (hx.trans hy.1) hy.2 hn
  exact hreal.comp NNReal.continuous_coe.continuousWithinAt
    (fun s hs => NNReal.coe_le_coe.2 hs)


/-! The continuous version of the limit and its law. -/

section limit
variable {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') (Zlim : Ω' → ℝ → Fin m → ℝ)
  (hZm : AEMeasurable (fun ω (t : ℝ≥0) => Zlim ω t) P')

def BadL : Set Ω' := {ω | ¬ ((∀ i : Fin m, ContinuousOn (fun t => Zlim ω t i) (Ici 0)) ∧
  hZm.mk _ ω = fun t : ℝ≥0 => Zlim ω t)}

def GoodL : Set Ω' := (toMeasurable P' (BadL P' Zlim hZm))ᶜ

noncomputable def vL (ω : Ω') : ℝ≥0 → EuclideanSpace ℝ (Fin m) :=
  (GoodL P' Zlim hZm).indicator (fun ω t => WithLp.toLp 2 (hZm.mk _ ω t)) ω

theorem path_cont {Zlim : Ω' → ℝ → Fin m → ℝ} {ω : Ω'}
    (h : ∀ i : Fin m, ContinuousOn (fun t => Zlim ω t i) (Ici 0)) :
    Continuous fun t : ℝ≥0 => Zlim ω t :=
  continuous_pi fun i => (h i).comp_continuous NNReal.continuous_coe (fun t => t.2)

theorem vL_cont (ω : Ω') : Continuous (vL P' Zlim hZm ω) := by
  by_cases hω : ω ∈ GoodL P' Zlim hZm
  · have hb : ω ∉ BadL P' Zlim hZm := fun hb => hω (subset_toMeasurable _ _ hb)
    simp only [BadL, mem_setOf_eq, not_not] at hb
    have : vL P' Zlim hZm ω = fun t : ℝ≥0 => WithLp.toLp 2 (Zlim ω t) := by
      simp only [vL, indicator_of_mem hω, hb.2]
    rw [this]
    exact (PiLp.continuous_toLp 2 _).comp (path_cont hb.1)
  · simp only [vL, indicator_of_notMem hω]
    exact continuous_const

theorem vL_meas : Measurable (vL P' Zlim hZm) := by
  refine Measurable.indicator ?_ (measurableSet_toMeasurable _ _).compl
  exact measurable_pi_lambda _ fun t =>
    (WithLp.measurable_toLp 2 _).comp ((measurable_pi_apply t).comp hZm.measurable_mk)

theorem vL_ae (hlim : ∀ᵐ ω ∂P', ∀ i : Fin m, ContinuousOn (fun t => Zlim ω t i) (Ici 0)) :
    ∀ᵐ ω ∂P', vL P' Zlim hZm ω = fun t : ℝ≥0 => WithLp.toLp 2 (Zlim ω t) := by
  have hae : ∀ᵐ ω ∂P', ω ∉ BadL P' Zlim hZm := by
    filter_upwards [hlim, hZm.ae_eq_mk] with ω h1 h2
    simp only [BadL, mem_setOf_eq, not_not]
    exact ⟨h1, h2.symm⟩
  have hnull : P' (BadL P' Zlim hZm) = 0 := by
    rw [ae_iff] at hae; simpa using hae
  have hG : ∀ᵐ ω ∂P', ω ∈ GoodL P' Zlim hZm := by
    rw [ae_iff]
    simp only [GoodL, mem_compl_iff, not_not, setOf_mem_eq, measure_toMeasurable]
    exact hnull
  filter_upwards [hG, hae] with ω hω hb
  simp only [BadL, mem_setOf_eq, not_not] at hb
  simp only [vL, indicator_of_mem hω, hb.2]

noncomputable def gC (ω : Ω') : CPath m := ⟨vL P' Zlim hZm ω, vL_cont P' Zlim hZm ω⟩

theorem gC_meas : Measurable (gC P' Zlim hZm) := (vL_meas P' Zlim hZm).subtype_mk

end limit


theorem hmod_of_ct2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : ℕ → Ω → ℝ → Fin m → ℝ}
    (hmeas : ∀ n (t : ℝ≥0), AEMeasurable (fun ω => Z n ω t) P)
    (hcad : ∀ n, ∀ᵐ ω ∂P, ∀ i : Fin m, IsCadlag (fun t => Z n ω t i))
    (h2 : ∀ t : ℝ, 0 ≤ t → ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      P {ω | ENNReal.ofReal ε < modulus (Z n ω) t δ} ≤ ENNReal.ofReal η) :
    ∀ T : ℝ≥0, ∀ ε η : ℝ, 0 < ε → 0 < η →
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
        P {w | ∃ s t : ℝ≥0, s ≤ T ∧ t ≤ T ∧ dist s t ≤ δ ∧
          ε ≤ ‖Zv Z hmeas n s w - Zv Z hmeas n t w‖} ≤ ENNReal.ofReal η := by
  intro T ε η hε hη
  obtain ⟨δ, hδ, hev⟩ := h2 T T.2 (ε / 2) (by linarith) η hη
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hev] with n hn
  have hsub : {w | ∃ s t : ℝ≥0, s ≤ T ∧ t ≤ T ∧ dist s t ≤ δ ∧
      ε ≤ ‖Zv Z hmeas n s w - Zv Z hmeas n t w‖} ⊆
      (Gd Z hmeas n)ᶜ ∪ {ω | ENNReal.ofReal (ε / 2) < modulus (Z n ω) T δ} := by
    rintro w ⟨s, t, hsT, htT, hst, hX⟩
    by_cases hw : w ∈ Gd Z hmeas n
    · right
      simp only [Zv, Set.indicator_of_mem hw, ← WithLp.toLp_sub] at hX
      have hx : ε ≤ ∑ i, |Z n w s i - Z n w t i| := by
        have := eucl_le_l1 (Z n w s - Z n w t)
        simp only [Pi.sub_apply] at this
        linarith
      have h2 : ENNReal.ofReal (∑ i, |Z n w s i - Z n w t i|) ≤ modulus (Z n w) T δ := by
        unfold modulus
        refine le_iSup_of_le (s : ℝ) (le_iSup_of_le (t : ℝ) (le_iSup_of_le
          ⟨⟨s.2, hsT⟩, ⟨t.2, htT⟩, ?_⟩ le_rfl))
        rw [NNReal.dist_eq] at hst; exact hst
      refine lt_of_lt_of_le ?_ ((ENNReal.ofReal_le_ofReal hx).trans h2)
      exact (ENNReal.ofReal_lt_ofReal_iff hε).2 (by linarith)
    · left; exact hw
  calc _ ≤ P ((Gd Z hmeas n)ᶜ ∪ {ω | ENNReal.ofReal (ε / 2) < modulus (Z n ω) T δ}) :=
        measure_mono hsub
    _ ≤ P (Gd Z hmeas n)ᶜ + P {ω | ENNReal.ofReal (ε / 2) < modulus (Z n ω) T δ} :=
        measure_union_le _ _
    _ ≤ 0 + ENNReal.ofReal η := by rw [Gd_compl_null hmeas hcad n]; exact add_le_add le_rfl hn
    _ = _ := zero_add _

theorem ctight_sub {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
    {P' : Measure Ω'} {Z : ℕ → Ω → ℝ → Fin m → ℝ} {Zlim : Ω' → ℝ → Fin m → ℝ}
    (hcad : ∀ n, ∀ᵐ ω ∂P, ∀ i : Fin m, IsCadlag (fun t => Z n ω t i))
    (hlim : ∀ᵐ ω ∂P', ∀ i : Fin m, ContinuousOn (fun t => Zlim ω t i) (Ici 0))
    {Ω'' : Type} [MeasurableSpace Ω''] {P'' : Measure Ω''} {W : Ω'' → ℝ → Fin m → ℝ}
    (hW : IdentDistrib (fun ω (t : ℝ≥0) => W ω t) (fun ω (t : ℝ≥0) => Zlim ω t) P'' P')
    (φ : ℕ → ℕ) (hc : CouplingConverges P P'' (fun k => Z (φ k)) W) :
    IsCTight P (fun k => Z (φ k)) := by
  obtain ⟨Ω3, _, P3, Y, Ylim, hP3, hYid, hYlimid, hYcad, hconv⟩ := hc
  have hid := hYlimid.trans hW
  have hS : ∀ᵐ ω ∂P3, (fun t : ℝ≥0 => Ylim ω t) ∈ SC :=
    hid.symm.ae_mem_snd SC_meas (by
      filter_upwards [hlim] with ω hω using mem_SC_of_continuous (path_cont hω))
  have hcont : ∀ᵐ ω ∂P3, ∀ i : Fin m, ContinuousOn (fun t => Ylim ω t i) (Ici 0) := by
    filter_upwards [hS, hconv] with ω hω hc
    have hg := continuous_of_SC hω (rc_of_supDist (fun n => hYcad n ω) hc)
    intro i
    refine ((continuous_apply i).comp (hg.comp continuous_real_toNNReal)).continuousOn.congr
      fun t ht => ?_
    simp only [Function.comp_apply, Real.coe_toNNReal t ht]
  haveI := hP3
  exact ctight_of_couplingConverges P P3 _ Ylim
    (fun n => by filter_upwards [hcad (φ n)] with ω hω i t ht using (hω i).1 t ht) hcont
    ⟨Ω3, _, P3, Y, Ylim, hP3, hYid, IdentDistrib.refl hYlimid.aemeasurable_fst, hYcad, hconv⟩


theorem cos_main {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) [IsProbabilityMeasure P] (P' : Measure Ω') [IsProbabilityMeasure P']
    (Z : ℕ → Ω → ℝ → Fin m → ℝ) (Zlim : Ω' → ℝ → Fin m → ℝ)
    (hmeas : ∀ n (t : ℝ≥0), AEMeasurable (fun ω => Z n ω t) P)
    (hcad : ∀ n, ∀ᵐ ω ∂P, ∀ i : Fin m, IsCadlag (fun t => Z n ω t i))
    (hlim : ∀ᵐ ω ∂P', ∀ i : Fin m, ContinuousOn (fun t => Zlim ω t i) (Set.Ici 0))
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∃ (Ω'' : Type) (_ : MeasurableSpace Ω'') (P'' : Measure Ω'') (W : Ω'' → ℝ → Fin m → ℝ),
        IsProbabilityMeasure P'' ∧
        IdentDistrib (fun ω (t : ℝ≥0) => W ω t) (fun ω (t : ℝ≥0) => Zlim ω t) P'' P' ∧
        CouplingConverges P P'' (fun k => Z (φ (ψ k))) W) :
    CouplingConverges P P' Z Zlim := by
  obtain ⟨-, -, Ω0, _, P0, W0, -, hW0, -⟩ := h id strictMono_id
  have hZm : AEMeasurable (fun ω (t : ℝ≥0) => Zlim ω t) P' := hW0.aemeasurable_snd
  haveI hLp : IsProbabilityMeasure (P'.map (gC P' Zlim hZm)) :=
    Measure.isProbabilityMeasure_map (gC_meas P' Zlim hZm).aemeasurable
  let L : ProbabilityMeasure (CPath m) := ⟨P'.map (gC P' Zlim hZm), hLp⟩
  have hT : Measurable fun (f : ℝ≥0 → Fin m → ℝ) (t : ℝ≥0) =>
      (WithLp.toLp 2 (f t) : EuclideanSpace ℝ (Fin m)) :=
    measurable_pi_lambda _ fun t => (WithLp.measurable_toLp 2 _).comp (measurable_pi_apply t)
  have idL : IdentDistrib (fun x : CPath m => x.val)
      (fun ω (t : ℝ≥0) => (WithLp.toLp 2 (Zlim ω t) : EuclideanSpace ℝ (Fin m)))
      (L : Measure (CPath m)) P' := by
    refine ⟨measurable_subtype_coe.aemeasurable, hT.comp_aemeasurable hZm, ?_⟩
    show Measure.map _ (P'.map (gC P' Zlim hZm)) = _
    rw [Measure.map_map measurable_subtype_coe (gC_meas P' Zlim hZm)]
    exact Measure.map_congr (vL_ae P' Zlim hZm hlim)
  have hct2 := ct2_of_subseq P Z (fun φ hφ => by
    obtain ⟨ψ, hψ, Ω'', _, P'', W, -, hW, hc⟩ := h φ hφ
    exact ⟨ψ, hψ, ctight_sub hcad hlim hW (fun k => φ (ψ k)) hc⟩)
  have hmod := hmod_of_ct2 hmeas hcad hct2
  have hfdd : ∀ (m' : ℕ) (τ : Fin m' → ℝ≥0),
      TendstoInDistribution (fun n w i => Zv Z hmeas n (τ i) w) atTop
        (fun (x : CPath m) i => x.val (τ i)) (fun _ => P) (L : Measure (CPath m)) := by
    intro m' τ
    have hXm : ∀ n, Measurable fun w (i : Fin m') => Zv Z hmeas n (τ i) w :=
      fun n => measurable_pi_lambda _ fun i => Zv_meas hmeas n (τ i)
    have hG : Measurable fun (x : CPath m) (i : Fin m') => x.val (τ i) :=
      measurable_pi_lambda _ fun i => (measurable_pi_apply (τ i)).comp measurable_subtype_coe
    refine ⟨fun n => (hXm n).aemeasurable, hG.aemeasurable, ?_⟩
    apply subseq_principle
    intro φ hφ
    obtain ⟨ψ, hψ, Ω'', _, P'', W, -, hW, hc⟩ := h φ hφ
    obtain ⟨Ω3, _, P3, Y, Ylim, hP3, hYid, hYlimid, hYcad, hconv⟩ := hc
    obtain ⟨N, hN⟩ := eventually_atTop.1 hYid
    refine ⟨ψ, hψ, ?_⟩
    let F : (ℝ≥0 → Fin m → ℝ) → (Fin m' → EuclideanSpace ℝ (Fin m)) :=
      fun f i => WithLp.toLp 2 (f (τ i))
    have hF : Measurable F := measurable_pi_lambda _ fun i =>
      (WithLp.measurable_toLp 2 _).comp (measurable_pi_apply (τ i))
    haveI := hP3
    have hYm : ∀ k, AEMeasurable (fun ω => F (fun t : ℝ≥0 => Y (k + N) ω t)) P3 :=
      fun k => hF.comp_aemeasurable (hN (k + N) (by omega)).aemeasurable_fst
    have hYlm : AEMeasurable (fun ω => F (fun t : ℝ≥0 => Ylim ω t)) P3 :=
      hF.comp_aemeasurable hYlimid.aemeasurable_fst
    have hae : ∀ᵐ ω ∂P3, Tendsto (fun k => F (fun t : ℝ≥0 => Y (k + N) ω t)) atTop
        (𝓝 (F (fun t : ℝ≥0 => Ylim ω t))) := by
      filter_upwards [hconv] with ω hω
      refine tendsto_pi_nhds.2 fun i => ((PiLp.continuous_toLp 2 _).tendsto _).comp ?_
      exact (tendsto_of_supDist (τ i).2 le_rfl (hω (τ i) (τ i).2)).comp (tendsto_add_atTop_nat N)
    have hTD := (tendstoInMeasure_of_tendsto_ae (fun k => (hYm k).aestronglyMeasurable)
      hae).tendstoInDistribution_of_aemeasurable hYm hYlm
    have h1 := hTD.tendsto
    have e1 : ∀ k, P3.map (fun ω => F (fun t : ℝ≥0 => Y (k + N) ω t)) =
        P.map (fun w (i : Fin m') => Zv Z hmeas (φ (ψ (k + N))) (τ i) w) := by
      intro k
      have hA := (hN (k + N) (by omega)).comp hF
      have hB : IdentDistrib (fun w (i : Fin m') => Zv Z hmeas (φ (ψ (k + N))) (τ i) w)
          (F ∘ fun ω (t : ℝ≥0) => Z (φ (ψ (k + N))) ω t) P P :=
        IdentDistrib.of_ae_eq (hXm _).aemeasurable (by
          filter_upwards [Zv_ae hmeas hcad (φ (ψ (k + N)))] with ω hω
          funext i; simp only [Function.comp_apply, F, hω])
      exact (hA.trans hB.symm).map_eq
    have e2 : P3.map (fun ω => F (fun t : ℝ≥0 => Ylim ω t)) =
        (L : Measure (CPath m)).map (fun x i => x.val (τ i)) := by
      have hA := (hYlimid.trans hW).comp hF
      have hB := idL.comp (u := fun (x : ℝ≥0 → EuclideanSpace ℝ (Fin m)) (i : Fin m') => x (τ i))
        (measurable_pi_lambda _ fun i => measurable_pi_apply (τ i))
      exact (hA.trans hB.symm).map_eq
    refine (tendsto_add_atTop_iff_nat N).1 ?_
    have key : ∀ k, (⟨P3.map (fun ω => F (fun t : ℝ≥0 => Y (k + N) ω t)),
        Measure.isProbabilityMeasure_map (hYm k)⟩ :
          ProbabilityMeasure (Fin m' → EuclideanSpace ℝ (Fin m))) =
        ⟨P.map (fun w (i : Fin m') => Zv Z hmeas (φ (ψ (k + N))) (τ i) w),
          Measure.isProbabilityMeasure_map (hXm _).aemeasurable⟩ := fun k => Subtype.ext (e1 k)
    have keyL : (⟨P3.map (fun ω => F (fun t : ℝ≥0 => Ylim ω t)),
        Measure.isProbabilityMeasure_map hYlm⟩ :
          ProbabilityMeasure (Fin m' → EuclideanSpace ℝ (Fin m))) =
        ⟨(L : Measure (CPath m)).map (fun x (i : Fin m') => x.val (τ i)),
          Measure.isProbabilityMeasure_map hG.aemeasurable⟩ := Subtype.ext e2
    have h2 := h1.congr key
    rw [keyL] at h2
    exact h2
  obtain ⟨Q, hQ, hlaw, hlimlaw, hconv⟩ := EthierKurtz.cadlag_coupling_of_fdd_and_modulus
    (Ω := fun _ => Ω) (fun _ => P) (fun n => Zv Z hmeas n) (fun n t => Zv_meas hmeas n t)
    (fun n => Zv_cadlag hmeas n) L hfdd hmod
  have hcoord : ∀ i : Fin m, Continuous fun v : EuclideanSpace ℝ (Fin m) => WithLp.ofLp v i :=
    fun i => (continuous_apply i).comp (PiLp.continuous_ofLp 2 _)
  let Ylim : CPath m × (ℕ → DPath m) → ℝ → Fin m → ℝ := fun z t => WithLp.ofLp (z.1.val t.toNNReal)
  let Y : ℕ → CPath m × (ℕ → DPath m) → ℝ → Fin m → ℝ := fun k z t => WithLp.ofLp ((z.2 k).val t.toNNReal)
  have hΦ : Measurable fun (x : ℝ≥0 → EuclideanSpace ℝ (Fin m)) (t : ℝ≥0) => WithLp.ofLp (x t) :=
    measurable_pi_lambda _ fun t => (WithLp.measurable_ofLp 2 _).comp (measurable_pi_apply t)
  have hYlim_meas : Measurable fun z (t : ℝ≥0) => Ylim z t := by
    have : (fun z (t : ℝ≥0) => Ylim z t) = (fun (x : ℝ≥0 → EuclideanSpace ℝ (Fin m)) (t : ℝ≥0) =>
        WithLp.ofLp (x t)) ∘ (fun z => z.1.val) := by
      funext z t; simp [Ylim]
    rw [this]
    exact hΦ.comp (measurable_subtype_coe.comp measurable_fst)
  refine ⟨_, inferInstance, Q, Y, Ylim, hQ, Eventually.of_forall fun k => ?_, ?_,
    fun k z i => ?_, ?_⟩
  · have hg : Measurable fun z : CPath m × (ℕ → DPath m) => ((z.2 k).val : ℝ≥0 → EuclideanSpace ℝ (Fin m)) :=
      measurable_subtype_coe.comp ((measurable_pi_apply k).comp measurable_snd)
    have hh : Measurable fun w (t : ℝ≥0) => Zv Z hmeas k t w :=
      measurable_pi_lambda _ fun t => Zv_meas hmeas k t
    have hid : IdentDistrib (fun z : CPath m × (ℕ → DPath m) => ((z.2 k).val : ℝ≥0 → EuclideanSpace ℝ (Fin m)))
        (fun w (t : ℝ≥0) => Zv Z hmeas k t w) Q P :=
      ⟨hg.aemeasurable, hh.aemeasurable, hlaw k⟩
    have h1 := hid.comp hΦ
    have hae : ((fun (x : ℝ≥0 → EuclideanSpace ℝ (Fin m)) (t : ℝ≥0) => WithLp.ofLp (x t)) ∘
        fun w (t : ℝ≥0) => Zv Z hmeas k t w) =ᵐ[P] fun ω (t : ℝ≥0) => Z k ω t := by
      filter_upwards [Zv_ae hmeas hcad k] with ω hω
      funext t
      simp only [Function.comp_apply, hω t]
    have h2 := h1.trans (IdentDistrib.of_ae_eq (hΦ.comp hh).aemeasurable hae)
    have : (fun z (t : ℝ≥0) => Y k z t) = (fun (x : ℝ≥0 → EuclideanSpace ℝ (Fin m)) (t : ℝ≥0) =>
        WithLp.ofLp (x t)) ∘ (fun z : CPath m × (ℕ → DPath m) => ((z.2 k).val : ℝ≥0 → EuclideanSpace ℝ (Fin m))) := by
      funext z t; simp [Y]
    rw [this]
    exact h2
  · have hv : Measurable fun z : CPath m × (ℕ → DPath m) =>
        (z.1.val : ℝ≥0 → EuclideanSpace ℝ (Fin m)) := measurable_subtype_coe.comp measurable_fst
    have hid : IdentDistrib (fun z : CPath m × (ℕ → DPath m) =>
        (z.1.val : ℝ≥0 → EuclideanSpace ℝ (Fin m)))
        (fun ω (t : ℝ≥0) => (WithLp.toLp 2 (Zlim ω t) : EuclideanSpace ℝ (Fin m))) Q P' := by
      refine ⟨hv.aemeasurable, idL.aemeasurable_snd, ?_⟩
      show Measure.map (Subtype.val ∘ Prod.fst) Q = _
      rw [← Measure.map_map measurable_subtype_coe measurable_fst, hlimlaw]
      exact idL.map_eq
    have h2 := hid.comp hΦ
    have : (fun z (t : ℝ≥0) => Ylim z t) = (fun (x : ℝ≥0 → EuclideanSpace ℝ (Fin m)) (t : ℝ≥0) =>
        WithLp.ofLp (x t)) ∘ (fun z : CPath m × (ℕ → DPath m) => z.1.val) := by
      funext z t; simp [Ylim]
    rw [this]
    exact h2
  · have hx := (z.2 k).2
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · exact (hcoord i).continuousAt.comp_continuousWithinAt ((hx.1 t.toNNReal).comp
        continuous_real_toNNReal.continuousWithinAt
        (fun r hr => Set.mem_Ici.2 (Real.toNNReal_le_toNNReal (Set.mem_Ici.1 hr))))
    · obtain ⟨v, hv⟩ := hx.2 t.toNNReal (Real.toNNReal_pos.2 ht)
      have htn : Tendsto Real.toNNReal (𝓝[<] t) (𝓝[<] t.toNNReal) :=
        continuous_real_toNNReal.continuousWithinAt.tendsto_nhdsWithin
          (fun r hr => (Real.toNNReal_lt_toNNReal_iff ht).2 hr)
      exact ⟨WithLp.ofLp v i, ((hcoord i).tendsto v).comp (hv.comp htn)⟩
  · filter_upwards [hconv] with z hz t ht
    refine ENNReal.tendsto_nhds_zero.2 fun e he => ?_
    rcases eq_or_ne e ⊤ with rfl | hne
    · exact Eventually.of_forall fun _ => le_top
    have he' : 0 < e.toReal := ENNReal.toReal_pos he.ne' hne
    set ε := e.toReal / (m + 1) with hεdef
    have hε : 0 < ε := by positivity
    filter_upwards [hz t.toNNReal ε hε] with n hn
    unfold supDist
    refine iSup₂_le fun s hs => ?_
    have h := hn s.toNNReal (Real.toNNReal_le_toNNReal hs.2)
    have hsum : ∑ i, |Y n z s i - Ylim z s i| ≤ ∑ _i : Fin m, ε := by
      refine Finset.sum_le_sum fun i _ => ?_
      have := coord_le_eucl ((z.2 n).val s.toNNReal - z.1.val s.toNNReal) i
      simp only [WithLp.ofLp_sub, Pi.sub_apply] at this
      exact this.trans h.le
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hme : (m : ℝ) * ε ≤ e.toReal := by
      rw [hεdef, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith
    calc ENNReal.ofReal (∑ i, |Y n z s i - Ylim z s i|) ≤ ENNReal.ofReal e.toReal :=
          ENNReal.ofReal_le_ofReal (hsum.trans hme)
      _ = e := ENNReal.ofReal_toReal hne

end Aux_RankBasedSDI_cs

open RankBasedSDI.LoadBalancing BellWilliams2001.ThresholdPolicy in
theorem solution {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) [IsProbabilityMeasure P] (P' : Measure Ω') [IsProbabilityMeasure P']
    {m : ℕ} (Z : ℕ → Ω → ℝ → Fin m → ℝ) (Zlim : Ω' → ℝ → Fin m → ℝ)
    (hmeas : ∀ n (t : ℝ≥0), AEMeasurable (fun ω => Z n ω t) P)
    (hcad : ∀ n, ∀ᵐ ω ∂P, ∀ i : Fin m, IsCadlag (fun t => Z n ω t i))
    (hlim : ∀ᵐ ω ∂P', ∀ i : Fin m, ContinuousOn (fun t => Zlim ω t i) (Set.Ici 0))
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∃ (Ω'' : Type) (_ : MeasurableSpace Ω'') (P'' : Measure Ω'') (W : Ω'' → ℝ → Fin m → ℝ),
        IsProbabilityMeasure P'' ∧
        IdentDistrib (fun ω (t : ℝ≥0) => W ω t) (fun ω (t : ℝ≥0) => Zlim ω t) P'' P' ∧
        CouplingConverges P P'' (fun k => Z (φ (ψ k))) W) :
    CouplingConverges P P' Z Zlim :=
  Aux_RankBasedSDI_cs.cos_main P P' Z Zlim hmeas hcad hlim h
