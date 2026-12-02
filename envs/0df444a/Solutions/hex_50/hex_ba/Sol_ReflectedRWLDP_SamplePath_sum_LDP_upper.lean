-- Prove2me | solution 1 for ReflectedRWLDP.SamplePath.sum_LDP_upper
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T14:27:41.30016+00:00
-- url     : https://prove2.me/submissions/d3bc3098-348f-4665-a41f-3fb7273ed069
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_8f.hex_cc.Def_MFGLimit_LDP_LDP
import Definitions.hex_21.hex_1a.Def_ReflectedRWLDP_SamplePath_PathSpace
import Definitions.hex_d1.hex_c6.Def_ReflectedRWLDP_SamplePath_LDP
import Definitions.hex_90.hex_0c.Def_ReflectedRWLDP_SamplePath_Model
import Definitions.hex_fd.hex_1c.Def_ReflectedRWLDP_SamplePath_RateFunction
import Theorems.hex_e7.hex_24.Thm_ReflectedRWLDP_SamplePath_lemma_3_3_strict
import Theorems.hex_db.hex_f6.Thm_ReflectedRWLDP_SamplePath_proposition_4_1
import Theorems.hex_7d.hex_5e.Thm_ReflectedRWLDP_SamplePath_monotone_M1_subseq
import Theorems.hex_06.hex_8e.Thm_ReflectedRWLDP_SamplePath_lemma_3_5
import Theorems.hex_e8.hex_c9.Thm_ReflectedRWLDP_SamplePath_blocks_V_joint_upper

open MeasureTheory Filter Topology Set
open scoped ENNReal


section Sec_ParamCore

open Set Filter Topology

namespace ReflectedRWLDP.SamplePath

/-- Hypotheses on a "clock" `G` (with left limits `Gm`) for building a parametrization. -/
structure GoodClock {T : ℝ} (ξ : DPath T) (G Gm : ℝ → ℝ) : Prop where
  Gm0 : Gm 0 = 0
  G0 : 0 ≤ G 0
  grow : ∀ s ∈ Icc (0:ℝ) T, ∀ t ∈ Icc (0:ℝ) T, s ≤ t → G s + (t - s) ≤ G t
  rc : ∀ t ∈ Ico (0:ℝ) T, ContinuousWithinAt G (Ici t) t
  Gm_ge : ∀ t ∈ Ioc (0:ℝ) T, ∀ s ∈ Ico (0:ℝ) t, G s ≤ Gm t
  Gm_approx : ∀ t ∈ Ioc (0:ℝ) T, ∀ ε > 0, ∃ s ∈ Ico (0:ℝ) t, Gm t - ε < G s
  jump_iff : ∀ t ∈ Icc (0:ℝ) T, Gm t < G t ↔ jump ξ t ≠ 0

namespace GoodClock

variable {T : ℝ} {ξ : DPath T} {G Gm : ℝ → ℝ}

/-- The time coordinate of the clock parametrization. -/
noncomputable def tau (T : ℝ) (G : ℝ → ℝ) (σ : ℝ) : ℝ := sInf {t ∈ Icc (0:ℝ) T | σ ≤ G t}

/-- The fraction of the jump at time `tau σ` reached at clock value `σ`. -/
noncomputable def frac (T : ℝ) (G Gm : ℝ → ℝ) (σ : ℝ) : ℝ :=
  (σ - Gm (tau T G σ)) / (G (tau T G σ) - Gm (tau T G σ))

/-- The space coordinate of the clock parametrization. -/
noncomputable def uP {T : ℝ} (ξ : DPath T) (G Gm : ℝ → ℝ) (σ : ℝ) : ℝ :=
  leftLim0 ξ (tau T G σ) + frac T G Gm σ * jump ξ (tau T G σ)

lemma Gm_le_G (h : GoodClock ξ G Gm) (hT : 0 ≤ T) : ∀ t ∈ Icc (0:ℝ) T, Gm t ≤ G t := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with h0 | hpos
  · subst h0; rw [h.Gm0]; exact h.G0
  · by_contra hlt
    push Not at hlt
    obtain ⟨s, hs, hs2⟩ := h.Gm_approx t ⟨hpos, ht.2⟩ (Gm t - G t) (by linarith)
    have := h.grow s ⟨hs.1, by linarith [hs.2, ht.2]⟩ t ht hs.2.le
    linarith [hs.2]

lemma G_mono (h : GoodClock ξ G Gm) {s t : ℝ} (hs : s ∈ Icc (0:ℝ) T) (ht : t ∈ Icc (0:ℝ) T)
    (hst : s ≤ t) : G s ≤ G t := by
  have := h.grow s hs t ht hst; linarith

lemma G_strictMono (h : GoodClock ξ G Gm) {s t : ℝ} (hs : s ∈ Icc (0:ℝ) T)
    (ht : t ∈ Icc (0:ℝ) T) (hst : s < t) : G s < G t := by
  have := h.grow s hs t ht hst.le; linarith

section tau

variable (h : GoodClock ξ G Gm) (hT : 0 ≤ T)
include h hT

lemma tau_set_nonempty {σ : ℝ} (hσ : σ ≤ G T) : {t ∈ Icc (0:ℝ) T | σ ≤ G t}.Nonempty :=
  ⟨T, ⟨⟨hT, le_rfl⟩, hσ⟩⟩

lemma tau_mem {σ : ℝ} (hσ : σ ≤ G T) : tau T G σ ∈ Icc (0:ℝ) T := by
  have hne := tau_set_nonempty h hT hσ
  have hbdd : BddBelow {t ∈ Icc (0:ℝ) T | σ ≤ G t} := ⟨0, fun x hx => hx.1.1⟩
  constructor
  · exact le_csInf hne (fun x hx => hx.1.1)
  · exact csInf_le hbdd ⟨⟨hT, le_rfl⟩, hσ⟩

lemma tau_le {σ t : ℝ} (ht : t ∈ Icc (0:ℝ) T) (hσt : σ ≤ G t) : tau T G σ ≤ t :=
  csInf_le ⟨0, fun x hx => hx.1.1⟩ ⟨ht, hσt⟩

lemma G_lt_of_lt_tau {σ s : ℝ} (hσ : σ ≤ G T) (hs : s ∈ Icc (0:ℝ) T) (hlt : s < tau T G σ) :
    G s < σ := by
  by_contra hc
  push Not at hc
  have := tau_le h hT hs hc
  linarith

lemma le_G_tau {σ : ℝ} (hσ : σ ≤ G T) : σ ≤ G (tau T G σ) := by
  have hmem := tau_mem h hT hσ
  rcases eq_or_lt_of_le hmem.2 with heq | hlt
  · rw [heq]; exact hσ
  · -- right-continuity of `G` at `tau σ`
    by_contra hc
    push Not at hc
    have hrc := h.rc _ ⟨hmem.1, hlt⟩
    have hev : ∀ᶠ t in 𝓝[Ici (tau T G σ)] (tau T G σ), G t < σ :=
      hrc.eventually (gt_mem_nhds hc)
    rw [Filter.Eventually, mem_nhdsWithin] at hev
    obtain ⟨U, hU, hxU, hUs⟩ := hev
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU _ hxU
    set t0 := tau T G σ
    set t1 := min (t0 + ε / 2) T
    have ht1 : t0 < t1 := lt_min (by linarith) hlt
    have ht1mem : t1 ∈ Icc (0:ℝ) T := ⟨by linarith [hmem.1], min_le_right _ _⟩
    -- every `t ∈ (t0, t1]` has `G t < σ`
    have hGt1 : G t1 < σ := by
      apply hUs
      refine ⟨hball ?_, ht1.le⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> [linarith; linarith [min_le_left (t0 + ε / 2) T]]
    -- but the infimum is approximated from above
    obtain ⟨t, ⟨htmem, hσt⟩, htlt⟩ := (csInf_lt_iff ⟨0, fun x hx => hx.1.1⟩
      (tau_set_nonempty h hT hσ)).mp (show t0 < t1 from ht1)
    have := G_mono h htmem ht1mem htlt.le
    linarith

lemma Gm_tau_le {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ : σ ≤ G T) : Gm (tau T G σ) ≤ σ := by
  have hmem := tau_mem h hT hσ
  rcases eq_or_lt_of_le hmem.1 with h0 | hpos
  · rw [← h0, h.Gm0]; exact hσ0
  · by_contra hc
    push Not at hc
    obtain ⟨s, hs, hs2⟩ := h.Gm_approx _ ⟨hpos, hmem.2⟩ (Gm (tau T G σ) - σ) (by linarith)
    have := G_lt_of_lt_tau h hT hσ ⟨hs.1, by linarith [hs.2, hmem.2]⟩ hs.2
    linarith

lemma tau_mono {σ σ' : ℝ} (hσ' : σ' ≤ G T) (hle : σ ≤ σ') : tau T G σ ≤ tau T G σ' :=
  by
  have hmem := tau_mem h hT hσ'
  exact tau_le h hT hmem (le_trans hle (le_G_tau h hT hσ'))

lemma tau_lip {σ σ' : ℝ} (hσ' : σ' ≤ G T) (hle : σ ≤ σ') :
    tau T G σ' ≤ tau T G σ + (σ' - σ) := by
  have hσ : σ ≤ G T := le_trans hle hσ'
  have hmem := tau_mem h hT hσ
  set t' := tau T G σ + (σ' - σ)
  by_cases ht' : T ≤ t'
  · exact le_trans (tau_mem h hT hσ').2 ht'
  · push Not at ht'
    have ht'mem : t' ∈ Icc (0:ℝ) T := ⟨by linarith [hmem.1], ht'.le⟩
    apply tau_le h hT ht'mem
    have := h.grow _ hmem t' ht'mem (by linarith)
    have := le_G_tau h hT hσ
    linarith

lemma frac_mem {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ : σ ≤ G T) : frac T G Gm σ ∈ Icc (0:ℝ) 1 := by
  unfold frac
  have h1 := Gm_tau_le h hT hσ0 hσ
  have h2 := le_G_tau h hT hσ
  rcases eq_or_lt_of_le (Gm_le_G h hT _ (tau_mem h hT hσ)) with heq | hlt
  · rw [heq, sub_self, div_zero]; exact ⟨le_rfl, zero_le_one⟩
  · constructor
    · apply div_nonneg <;> linarith
    · rw [div_le_one (by linarith)]; linarith


end tau

/-- `uP σ` in terms of the clock value: `uP σ = L + (σ - Gm) * c` where `c = jump/(G - Gm)`. -/
lemma uP_eq (σ : ℝ) :
    uP ξ G Gm σ = leftLim0 ξ (tau T G σ) +
      (σ - Gm (tau T G σ)) * (jump ξ (tau T G σ) / (G (tau T G σ) - Gm (tau T G σ))) := by
  unfold uP frac; ring

/-- At the top of the flat piece the space coordinate is `ξ(tau σ)`. -/
lemma xi_eq (hT : 0 ≤ T) (h : GoodClock ξ G Gm) {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) :
    ξ t = leftLim0 ξ t + (G t - Gm t) * (jump ξ t / (G t - Gm t)) := by
  rcases eq_or_lt_of_le (Gm_le_G h hT t ht) with heq | hlt
  · have hj : jump ξ t = 0 := by
      by_contra hj; exact absurd heq (ne_of_lt ((h.jump_iff t ht).mpr hj))
    rw [heq, sub_self, zero_mul, add_zero]
    have : ξ t = leftLim0 ξ t + jump ξ t := by unfold jump; ring
    rw [this, hj, add_zero]
  · rw [mul_div_cancel₀ _ (by linarith : G t - Gm t ≠ 0)]
    unfold jump; ring

lemma abs_convex_le {a b c e θ : ℝ} (hθ : θ ∈ Icc (0:ℝ) 1) (ha : |a - c| ≤ e) (hb : |b - c| ≤ e) :
    |a + θ * (b - a) - c| ≤ e := by
  have : a + θ * (b - a) - c = (1 - θ) * (a - c) + θ * (b - c) := by ring
  rw [this]
  calc |(1 - θ) * (a - c) + θ * (b - c)| ≤ |(1 - θ) * (a - c)| + |θ * (b - c)| := abs_add_le _ _
    _ = (1 - θ) * |a - c| + θ * |b - c| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [hθ.2]), abs_of_nonneg hθ.1]
    _ ≤ (1 - θ) * e + θ * e := by
        gcongr
        · linarith [hθ.2]
        · exact hθ.1
    _ = e := by ring

/-- Right side control of a càdlàg path. -/
lemma right_ctrl (ξ : DPath T) {t0 : ℝ} (ht0 : t0 ∈ Icc (0:ℝ) T) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s ∈ Ioc t0 T, s < t0 + δ →
      |leftLim0 ξ s - ξ t0| ≤ ε ∧ |ξ s - ξ t0| ≤ ε := by
  rcases eq_or_lt_of_le ht0.2 with heq | hlt
  · refine ⟨1, one_pos, fun s hs _ => ?_⟩
    exfalso; rw [heq] at hs; exact absurd hs.2 (not_le.mpr hs.1)
  · have hrc := ξ.2.1 t0 ⟨ht0.1, hlt⟩
    rw [Metric.continuousWithinAt_iff] at hrc
    obtain ⟨δ, hδ, hδ'⟩ := hrc ε hε
    have key : ∀ r, t0 ≤ r → r < t0 + δ → |ξ r - ξ t0| < ε := by
      intro r hr1 hr2
      have := hδ' (x := r) hr1 (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
      rwa [Real.dist_eq] at this
    refine ⟨δ, hδ, fun s hs hsδ => ⟨?_, (key s hs.1.le hsδ).le⟩⟩
    have hs0 : s ≠ 0 := by linarith [hs.1, ht0.1]
    have hspos : 0 < s := by linarith [hs.1, ht0.1]
    unfold leftLim0; rw [if_neg hs0]
    obtain ⟨l, hl⟩ := ξ.2.2.1 s ⟨hspos, hs.2⟩
    rw [leftLim_eq_of_tendsto hl]
    have hev : ∀ᶠ r in 𝓝[<] s, ξ r ∈ Icc (ξ t0 - ε) (ξ t0 + ε) := by
      have : Ioo t0 s ∈ 𝓝[<] s := Ioo_mem_nhdsLT hs.1
      filter_upwards [this] with r hr
      have := key r hr.1.le (by linarith [hr.2])
      rw [abs_lt] at this
      exact ⟨by linarith, by linarith⟩
    have hmem := isClosed_Icc.mem_of_tendsto hl hev
    rw [abs_le]; constructor <;> linarith [hmem.1, hmem.2]

/-- Left side control of a càdlàg path. -/
lemma left_ctrl (ξ : DPath T) {t0 : ℝ} (ht0 : t0 ∈ Icc (0:ℝ) T) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s ∈ Ico 0 t0, t0 - δ < s →
      |leftLim0 ξ s - leftLim0 ξ t0| ≤ ε ∧ |ξ s - leftLim0 ξ t0| ≤ ε := by
  rcases eq_or_lt_of_le ht0.1 with heq | hpos
  · refine ⟨1, one_pos, fun s hs _ => ?_⟩
    exfalso; rw [← heq] at hs; exact absurd hs.2 (not_lt.mpr hs.1)
  · obtain ⟨l, hl⟩ := ξ.2.2.1 t0 ⟨hpos, ht0.2⟩
    have hL : leftLim0 ξ t0 = l := by
      unfold leftLim0; rw [if_neg (ne_of_gt hpos)]; exact leftLim_eq_of_tendsto hl
    rw [hL]
    rw [Metric.tendsto_nhdsWithin_nhds] at hl
    obtain ⟨δ, hδ, hδ'⟩ := hl ε hε
    have key : ∀ r, t0 - δ < r → r < t0 → |ξ r - l| < ε := by
      intro r hr1 hr2
      have := hδ' (x := r) hr2 (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
      rwa [Real.dist_eq] at this
    refine ⟨min δ t0, lt_min hδ hpos, fun s hs hsδ => ⟨?_, (key s (by linarith [min_le_left δ t0]) hs.2).le⟩⟩
    have hspos : 0 < s := by linarith [min_le_right δ t0]
    unfold leftLim0; rw [if_neg (ne_of_gt hspos)]
    obtain ⟨m, hm⟩ := ξ.2.2.1 s ⟨hspos, by linarith [hs.2, ht0.2]⟩
    rw [leftLim_eq_of_tendsto hm]
    have hev : ∀ᶠ r in 𝓝[<] s, ξ r ∈ Icc (l - ε) (l + ε) := by
      have : Ioo (t0 - min δ t0) s ∈ 𝓝[<] s := Ioo_mem_nhdsLT hsδ
      filter_upwards [this] with r hr
      have := key r (by linarith [hr.1, min_le_left δ t0]) (by linarith [hr.2, hs.2])
      rw [abs_lt] at this
      exact ⟨by linarith, by linarith⟩
    have hmem := isClosed_Icc.mem_of_tendsto hm hev
    rw [abs_le]; constructor <;> linarith [hmem.1, hmem.2]

section cont

variable (h : GoodClock ξ G Gm) (hT : 0 ≤ T)
include h hT

lemma uP_mem_seg {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ : σ ≤ G T) {c e : ℝ}
    (ha : |leftLim0 ξ (tau T G σ) - c| ≤ e) (hb : |ξ (tau T G σ) - c| ≤ e) :
    |uP ξ G Gm σ - c| ≤ e := by
  unfold uP jump
  exact abs_convex_le (frac_mem h hT hσ0 hσ) ha hb

lemma continuousOn_uP : ContinuousOn (uP ξ G Gm) (Icc 0 (G T)) := by
  intro σ0 hσ0
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  set t0 := tau T G σ0 with ht0def
  have ht0 : t0 ∈ Icc 0 T := tau_mem h hT hσ0.2
  set c := jump ξ t0 / (G t0 - Gm t0)
  obtain ⟨δr, hδr, hR⟩ := right_ctrl ξ ht0 (by positivity : (0:ℝ) < ε / 4)
  obtain ⟨δl, hδl, hL⟩ := left_ctrl ξ ht0 (by positivity : (0:ℝ) < ε / 4)
  refine ⟨min (min δr δl) (ε / 2 / (|c| + 1)), lt_min (lt_min hδr hδl)
    (div_pos (half_pos hε) (by positivity)), ?_⟩
  intro σ hσ hdist
  rw [Real.dist_eq] at hdist ⊢
  have hd1 : |σ - σ0| < δr := lt_of_lt_of_le hdist (le_trans (min_le_left _ _) (min_le_left _ _))
  have hd2 : |σ - σ0| < δl := lt_of_lt_of_le hdist (le_trans (min_le_left _ _) (min_le_right _ _))
  have hd3 : |σ - σ0| * |c| ≤ ε / 2 := by
    have h3 : |σ - σ0| < ε / 2 / (|c| + 1) := lt_of_lt_of_le hdist (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h3
    nlinarith [abs_nonneg (σ - σ0), abs_nonneg c]
  have hu0 : uP ξ G Gm σ0 = leftLim0 ξ t0 + (σ0 - Gm t0) * c := uP_eq σ0
  have hξ0 : ξ t0 = leftLim0 ξ t0 + (G t0 - Gm t0) * c := xi_eq hT h ht0
  set t := tau T G σ with htdef
  have ht : t ∈ Icc 0 T := tau_mem h hT hσ.2
  rcases lt_trichotomy t t0 with hlt | heq | hgt
  · -- left case
    have hσσ0 : σ ≤ σ0 := by
      by_contra hc; push Not at hc
      have : t0 ≤ t := tau_mono h hT hσ.2 hc.le
      linarith
    have ht0pos : 0 < t0 := lt_of_le_of_lt ht.1 hlt
    have hσGm : σ ≤ Gm t0 := le_trans (le_G_tau h hT hσ.2) (h.Gm_ge t0 ⟨ht0pos, ht0.2⟩ t ⟨ht.1, hlt⟩)
    have hGmσ0 : Gm t0 ≤ σ0 := Gm_tau_le h hT hσ0.1 hσ0.2
    have hlip : t0 ≤ t + (σ0 - σ) := tau_lip h hT hσ0.2 hσσ0
    have habs : |σ - σ0| = σ0 - σ := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    obtain ⟨hA, hB⟩ := hL t ⟨ht.1, hlt⟩ (by linarith)
    have hmain := uP_mem_seg h hT hσ.1 hσ.2 hA hB
    have hx : |uP ξ G Gm σ0 - leftLim0 ξ t0| ≤ ε / 2 := by
      rw [hu0, add_sub_cancel_left, abs_mul, abs_of_nonneg (by linarith)]
      calc (σ0 - Gm t0) * |c| ≤ |σ - σ0| * |c| := by
            rw [habs]; gcongr <;> linarith
        _ ≤ ε / 2 := hd3
    calc |uP ξ G Gm σ - uP ξ G Gm σ0|
        ≤ |uP ξ G Gm σ - leftLim0 ξ t0| + |uP ξ G Gm σ0 - leftLim0 ξ t0| := by
          rw [abs_sub_comm (uP ξ G Gm σ0)]; exact abs_sub_le _ _ _
      _ < ε := by linarith
  · -- same time
    have hu : uP ξ G Gm σ = leftLim0 ξ t0 + (σ - Gm t0) * c := by rw [uP_eq σ, ← htdef, heq]
    rw [hu, hu0]
    have : leftLim0 ξ t0 + (σ - Gm t0) * c - (leftLim0 ξ t0 + (σ0 - Gm t0) * c)
        = (σ - σ0) * c := by ring
    rw [this, abs_mul]; linarith
  · -- right case
    have hσσ0 : σ0 ≤ σ := by
      by_contra hc; push Not at hc
      have : t ≤ t0 := tau_mono h hT hσ0.2 hc.le
      linarith
    have hGσ : G t0 < σ := by
      by_contra hc; push Not at hc
      have : t ≤ t0 := tau_le h hT ht0 hc
      linarith
    have hσ0G : σ0 ≤ G t0 := le_G_tau h hT hσ0.2
    have hlip : t ≤ t0 + (σ - σ0) := tau_lip h hT hσ.2 hσσ0
    have habs : |σ - σ0| = σ - σ0 := abs_of_nonneg (by linarith)
    obtain ⟨hA, hB⟩ := hR t ⟨hgt, ht.2⟩ (by linarith)
    have hmain := uP_mem_seg h hT hσ.1 hσ.2 hA hB
    have hx : |uP ξ G Gm σ0 - ξ t0| ≤ ε / 2 := by
      rw [hu0, hξ0]
      have : leftLim0 ξ t0 + (σ0 - Gm t0) * c - (leftLim0 ξ t0 + (G t0 - Gm t0) * c)
          = -((G t0 - σ0) * c) := by ring
      rw [this, abs_neg, abs_mul, abs_of_nonneg (by linarith)]
      calc (G t0 - σ0) * |c| ≤ |σ - σ0| * |c| := by
            rw [habs]; gcongr <;> linarith
        _ ≤ ε / 2 := hd3
    calc |uP ξ G Gm σ - uP ξ G Gm σ0|
        ≤ |uP ξ G Gm σ - ξ t0| + |uP ξ G Gm σ0 - ξ t0| := by
          rw [abs_sub_comm (uP ξ G Gm σ0)]; exact abs_sub_le _ _ _
      _ < ε := by linarith

lemma continuousOn_tau : ContinuousOn (tau T G) (Icc 0 (G T)) := by
  intro σ0 hσ0
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  refine ⟨ε, hε, fun σ hσ hd => ?_⟩
  rw [Real.dist_eq] at hd ⊢
  rcases le_total σ σ0 with hle | hle
  · have h1 := tau_mono h hT hσ0.2 hle
    have h2 := tau_lip h hT hσ0.2 hle
    rw [abs_lt] ; rw [abs_lt] at hd; constructor <;> linarith
  · have h1 := tau_mono h hT hσ.2 hle
    have h2 := tau_lip h hT hσ.2 hle
    rw [abs_lt] ; rw [abs_lt] at hd; constructor <;> linarith


lemma Gm_nonneg {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) : 0 ≤ Gm t := by
  rcases eq_or_lt_of_le ht.1 with h0 | hpos
  · rw [← h0, h.Gm0]
  · exact le_trans h.G0 (h.Gm_ge t ⟨hpos, ht.2⟩ 0 ⟨le_rfl, hpos⟩)

lemma G_lt_Gm {s t : ℝ} (hs : s ∈ Icc (0:ℝ) T) (ht : t ∈ Icc (0:ℝ) T) (hst : s < t) :
    G s < Gm t := by
  have htpos : 0 < t := lt_of_le_of_lt hs.1 hst
  have h1 := G_strictMono h hs ⟨by linarith [hs.1], by linarith [ht.2]⟩
    (show s < (s + t) / 2 by linarith)
  have h2 := h.Gm_ge t ⟨htpos, ht.2⟩ ((s + t) / 2) ⟨by linarith [hs.1], by linarith⟩
  linarith

lemma mem_extGraph {σ : ℝ} (hσ : σ ∈ Icc 0 (G T)) :
    (uP ξ G Gm σ, tau T G σ) ∈ extGraph ξ := by
  refine ⟨tau_mem h hT hσ.2, ?_⟩
  show uP ξ G Gm σ ∈ _
  have hθ := frac_mem h hT hσ.1 hσ.2
  unfold uP jump
  set a := leftLim0 ξ (tau T G σ)
  set b := ξ (tau T G σ)
  set θ := frac T G Gm σ
  rcases le_total a b with hab | hab
  · rw [min_eq_left hab, max_eq_right hab]
    constructor <;> nlinarith [hθ.1, hθ.2]
  · rw [min_eq_right hab, max_eq_left hab]
    constructor <;> nlinarith [hθ.1, hθ.2]

lemma surj_extGraph {q : ℝ × ℝ} (hq : q ∈ extGraph ξ) :
    ∃ σ ∈ Icc 0 (G T), (uP ξ G Gm σ, tau T G σ) = q := by
  obtain ⟨u, t⟩ := q
  obtain ⟨ht, hu⟩ := hq
  simp only at ht hu
  set L := leftLim0 ξ t
  set θ := (u - L) / jump ξ t
  have hGmG := Gm_le_G h hT t ht
  have hjb : jump ξ t = ξ t - L := rfl
  have hθ : θ ∈ Icc (0:ℝ) 1 := by
    rcases eq_or_ne (jump ξ t) 0 with hj | hj
    · simp only [θ, hj, div_zero]; exact ⟨le_rfl, zero_le_one⟩
    · rcases lt_or_gt_of_ne hj with hneg | hpos
      · have hlt : ξ t < L := by linarith
        rw [min_eq_right hlt.le, max_eq_left hlt.le] at hu
        constructor
        · exact div_nonneg_of_nonpos (by linarith [hu.2]) hneg.le
        · rw [div_le_one_of_neg hneg]; linarith [hu.1]
      · have hlt : L < ξ t := by linarith
        rw [min_eq_left hlt.le, max_eq_right hlt.le] at hu
        constructor
        · exact div_nonneg (by linarith [hu.1]) hpos.le
        · rw [div_le_one hpos]; linarith [hu.2]
  set σ := Gm t + (G t - Gm t) * θ with hσdef
  have hσ1 : Gm t ≤ σ := by nlinarith [hθ.1]
  have hσ2 : σ ≤ G t := by nlinarith [hθ.2]
  have hσmem : σ ∈ Icc 0 (G T) :=
    ⟨le_trans (Gm_nonneg h hT ht) hσ1, le_trans hσ2 (G_mono h ht ⟨hT, le_rfl⟩ ht.2)⟩
  have htau : tau T G σ = t := by
    apply le_antisymm (tau_le h hT ht hσ2)
    by_contra hc
    push Not at hc
    have hm := tau_mem h hT hσmem.2
    have h1 := G_lt_Gm h hT hm ht hc
    have h2 := le_G_tau h hT hσmem.2
    linarith
  refine ⟨σ, hσmem, ?_⟩
  have hu' : uP ξ G Gm σ = u := by
    unfold uP frac
    rw [htau]
    rcases eq_or_lt_of_le hGmG with heq | hlt
    · have hj : jump ξ t = 0 := by
        by_contra hj; exact absurd heq (ne_of_lt ((h.jump_iff t ht).mpr hj))
      have hξL : ξ t = L := by linarith
      rw [hξL, min_self, max_self] at hu
      rw [hj, mul_zero, add_zero]; exact le_antisymm hu.1 hu.2
    · have hj : jump ξ t ≠ 0 := (h.jump_iff t ht).mp hlt
      have : (σ - Gm t) / (G t - Gm t) = θ := by
        rw [hσdef]; field_simp; ring
      rw [this]
      simp only [θ]
      field_simp
      ring
  rw [hu', htau]

lemma strict {σ σ' : ℝ} (hσ : σ ∈ Icc 0 (G T)) (hσ' : σ' ∈ Icc 0 (G T)) (hlt : σ < σ') :
    graphLT ξ (uP ξ G Gm σ, tau T G σ) (uP ξ G Gm σ', tau T G σ') := by
  have hmono := tau_mono h hT hσ'.2 hlt.le
  rcases eq_or_lt_of_le hmono with heq | hlt'
  · right
    refine ⟨heq, ?_⟩
    simp only
    set t := tau T G σ
    have ht : t ∈ Icc 0 T := tau_mem h hT hσ.2
    have hGmσ : Gm t ≤ σ := Gm_tau_le h hT hσ.1 hσ.2
    have hσ'G : σ' ≤ G t := by rw [heq]; exact le_G_tau h hT hσ'.2
    have hGG : Gm t < G t := by linarith
    have hj : jump ξ t ≠ 0 := (h.jump_iff t ht).mp hGG
    have e1 : leftLim0 ξ t - uP ξ G Gm σ = -(frac T G Gm σ * jump ξ t) := by unfold uP; ring
    have e2 : leftLim0 ξ t - uP ξ G Gm σ' = -(frac T G Gm σ' * jump ξ t) := by
      unfold uP; rw [← heq]; ring
    rw [← heq, e1, e2, abs_neg, abs_neg, abs_mul, abs_mul]
    have hf1 := frac_mem h hT hσ.1 hσ.2
    have hf2 := frac_mem h hT hσ'.1 hσ'.2
    rw [abs_of_nonneg hf1.1, abs_of_nonneg hf2.1]
    apply mul_lt_mul_of_pos_right _ (abs_pos.mpr hj)
    unfold frac
    rw [← heq]
    exact div_lt_div_of_pos_right (by linarith) (by linarith)
  · left; exact hlt'

end cont

/-- The rescaled clock parametrization on `[0,T]`. -/
noncomputable def Pu {T : ℝ} (ξ : DPath T) (G Gm : ℝ → ℝ) (s : ℝ) : ℝ :=
  uP ξ G Gm (s * (G T / T))

/-- The rescaled clock parametrization on `[0,T]` (time coordinate). -/
noncomputable def Pt (T : ℝ) (G : ℝ → ℝ) (s : ℝ) : ℝ := tau T G (s * (G T / T))

lemma clock_param (h : GoodClock ξ G Gm) (hT : 0 < T) :
    IsParam ξ (Pu ξ G Gm) (Pt T G) ∧
      ∀ s₁ ∈ Icc (0:ℝ) T, ∀ s₂ ∈ Icc (0:ℝ) T, s₁ < s₂ →
        graphLT ξ (Pu ξ G Gm s₁, Pt T G s₁) (Pu ξ G Gm s₂, Pt T G s₂) := by
  have hGT : T ≤ G T := by
    have := h.grow 0 ⟨le_rfl, hT.le⟩ T ⟨hT.le, le_rfl⟩ hT.le
    linarith [h.G0]
  have hc : 0 < G T / T := div_pos (by linarith) hT
  have hmaps : MapsTo (fun s => s * (G T / T)) (Icc 0 T) (Icc 0 (G T)) := by
    intro s hs
    refine ⟨mul_nonneg hs.1 hc.le, ?_⟩
    calc s * (G T / T) ≤ T * (G T / T) := mul_le_mul_of_nonneg_right hs.2 hc.le
      _ = G T := by field_simp
  have hcont : Continuous (fun s : ℝ => s * (G T / T)) := continuous_id.mul continuous_const
  have hstrict : ∀ s₁ ∈ Icc (0:ℝ) T, ∀ s₂ ∈ Icc (0:ℝ) T, s₁ < s₂ →
      graphLT ξ (Pu ξ G Gm s₁, Pt T G s₁) (Pu ξ G Gm s₂, Pt T G s₂) := by
    intro s₁ hs₁ s₂ hs₂ hlt
    exact strict h hT.le (hmaps hs₁) (hmaps hs₂) (mul_lt_mul_of_pos_right hlt hc)
  refine ⟨⟨(continuousOn_uP h hT.le).comp hcont.continuousOn hmaps,
    (continuousOn_tau h hT.le).comp hcont.continuousOn hmaps, ?_, ?_⟩, hstrict⟩
  · apply Subset.antisymm
    · rintro _ ⟨s, hs, rfl⟩
      exact mem_extGraph h hT.le (hmaps hs)
    · intro q hq
      obtain ⟨σ, hσ, hσq⟩ := surj_extGraph h hT.le hq
      refine ⟨σ / (G T / T), ⟨div_nonneg hσ.1 hc.le, ?_⟩, ?_⟩
      · rw [div_le_iff₀ hc]
        calc σ ≤ G T := hσ.2
          _ = T * (G T / T) := by field_simp
      · simp only [Pu, Pt]
        rw [div_mul_cancel₀ _ hc.ne']
        exact hσq
  · intro s₁ hs₁ s₂ hs₂ hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · left; rw [heq]
    · right; exact hstrict s₁ hs₁ s₂ hs₂ hlt

end GoodClock

end ReflectedRWLDP.SamplePath

end Sec_ParamCore

section Sec_ParamTri

open Set Filter Topology
open scoped ENNReal

namespace ReflectedRWLDP.SamplePath

variable {T : ℝ}

lemma graphLT_irrefl (ξ : DPath T) (q : ℝ × ℝ) : ¬ graphLT ξ q q := by
  rintro (h | ⟨_, h⟩) <;> exact lt_irrefl _ h

lemma graphLT_trans (ξ : DPath T) {a b c : ℝ × ℝ} (hab : graphLT ξ a b) (hbc : graphLT ξ b c) :
    graphLT ξ a c := by
  rcases hab with h1 | ⟨h1, h1'⟩ <;> rcases hbc with h2 | ⟨h2, h2'⟩
  · exact Or.inl (h1.trans h2)
  · exact Or.inl (h2 ▸ h1)
  · exact Or.inl (h1 ▸ h2)
  · exact Or.inr ⟨h1.trans h2, by rw [h1] at h1' ⊢; rw [h2] at h1' ⊢; exact h1'.trans (h2 ▸ h2')⟩

lemma graphLE_not_LT (ξ : DPath T) {a b : ℝ × ℝ} (hab : graphLE ξ a b) (hba : graphLT ξ b a) :
    False := by
  rcases hab with rfl | hab
  · exact graphLT_irrefl ξ a hba
  · exact graphLT_irrefl ξ a (graphLT_trans ξ hab hba)

/-- A continuous nondecreasing self-map of `[0,T]` fixing the endpoints. -/
structure IsReparam (T : ℝ) (f : ℝ → ℝ) : Prop where
  cont : ContinuousOn f (Icc 0 T)
  mono : MonotoneOn f (Icc 0 T)
  zero : f 0 = 0
  top : f T = T

lemma IsReparam.mapsTo {f : ℝ → ℝ} (hf : IsReparam T f) (hT : 0 ≤ T) :
    MapsTo f (Icc 0 T) (Icc 0 T) := by
  intro s hs
  constructor
  · rw [← hf.zero]; exact hf.mono ⟨le_rfl, hT⟩ hs hs.1
  · rw [← hf.top]; exact hf.mono hs ⟨hT, le_rfl⟩ hs.2

lemma IsReparam.image_eq {f : ℝ → ℝ} (hf : IsReparam T f) (hT : 0 ≤ T) :
    f '' Icc 0 T = Icc 0 T := by
  apply Subset.antisymm
  · rintro _ ⟨s, hs, rfl⟩; exact hf.mapsTo hT hs
  · have := intermediate_value_Icc hT hf.cont
    rwa [hf.zero, hf.top] at this

/-- Precomposing a parametrization with a reparametrization gives a parametrization. -/
lemma IsParam.comp {ξ : DPath T} {u t f : ℝ → ℝ} (hp : IsParam ξ u t) (hf : IsReparam T f)
    (hT : 0 ≤ T) : IsParam ξ (u ∘ f) (t ∘ f) := by
  obtain ⟨hu, ht, him, hmono⟩ := hp
  refine ⟨hu.comp hf.cont (hf.mapsTo hT), ht.comp hf.cont (hf.mapsTo hT), ?_, ?_⟩
  · rw [← him]; conv_rhs => rw [← hf.image_eq hT]
    rw [image_image]; rfl
  · intro s₁ hs₁ s₂ hs₂ hle
    exact hmono _ (hf.mapsTo hT hs₁) _ (hf.mapsTo hT hs₂) (hf.mono hs₁ hs₂ hle)

lemma supDist_comp_le {f u v : ℝ → ℝ} (hf : MapsTo f (Icc 0 T) (Icc 0 T)) :
    supDist T (u ∘ f) (v ∘ f) ≤ supDist T u v := by
  unfold supDist
  refine iSup₂_le fun s hs => ?_
  exact le_iSup₂ (f := fun s (_ : s ∈ Icc (0:ℝ) T) => ENNReal.ofReal |u s - v s|) (f s) (hf hs)

lemma supDist_triangle (f g k : ℝ → ℝ) :
    supDist T f k ≤ supDist T f g + supDist T g k := by
  unfold supDist
  refine iSup₂_le fun s hs => ?_
  calc ENNReal.ofReal |f s - k s| ≤ ENNReal.ofReal |f s - g s| + ENNReal.ofReal |g s - k s| := by
        rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (abs_sub_le _ _ _)
    _ ≤ _ := add_le_add
        (le_iSup₂ (f := fun s (_ : s ∈ Icc (0:ℝ) T) => ENNReal.ofReal |f s - g s|) s hs)
        (le_iSup₂ (f := fun s (_ : s ∈ Icc (0:ℝ) T) => ENNReal.ofReal |g s - k s|) s hs)

lemma supDist_congr {f f' g g' : ℝ → ℝ} (hf : ∀ s ∈ Icc (0:ℝ) T, f s = f' s)
    (hg : ∀ s ∈ Icc (0:ℝ) T, g s = g' s) : supDist T f g = supDist T f' g' := by
  unfold supDist
  refine iSup_congr fun s => iSup_congr fun hs => ?_
  rw [hf s hs, hg s hs]

lemma supDist_self (f : ℝ → ℝ) : supDist T f f = 0 := by
  unfold supDist; simp

/-- Factorization of any parametrization through a strictly increasing one. -/
lemma factor_through {ζ : DPath T} (hT : 0 < T) {Pu Pt : ℝ → ℝ} (hP : IsParam ζ Pu Pt)
    (hstrict : ∀ s₁ ∈ Icc (0:ℝ) T, ∀ s₂ ∈ Icc (0:ℝ) T, s₁ < s₂ →
      graphLT ζ (Pu s₁, Pt s₁) (Pu s₂, Pt s₂))
    {v r : ℝ → ℝ} (hp : IsParam ζ v r) :
    ∃ f : ℝ → ℝ, IsReparam T f ∧ ∀ s ∈ Icc (0:ℝ) T, v s = Pu (f s) ∧ r s = Pt (f s) := by
  have hinj : ∀ σ₁ ∈ Icc (0:ℝ) T, ∀ σ₂ ∈ Icc (0:ℝ) T,
      (Pu σ₁, Pt σ₁) = (Pu σ₂, Pt σ₂) → σ₁ = σ₂ := by
    intro σ₁ h₁ σ₂ h₂ heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := hstrict σ₁ h₁ σ₂ h₂ hlt; rw [heq] at this; exact graphLT_irrefl ζ _ this
    · have := hstrict σ₂ h₂ σ₁ h₁ hlt; rw [heq] at this; exact graphLT_irrefl ζ _ this
  -- every point of `p` is hit by `P`
  have hex : ∀ s ∈ Icc (0:ℝ) T, ∃ σ ∈ Icc (0:ℝ) T, (Pu σ, Pt σ) = (v s, r s) := by
    intro s hs
    have : (v s, r s) ∈ extGraph ζ := by rw [← hp.2.2.1]; exact ⟨s, hs, rfl⟩
    rw [← hP.2.2.1] at this
    obtain ⟨σ, hσ, he⟩ := this
    exact ⟨σ, hσ, he⟩
  classical
  let f : ℝ → ℝ := fun s => if hs : s ∈ Icc (0:ℝ) T then (hex s hs).choose else 0
  have hfmem : ∀ s ∈ Icc (0:ℝ) T, f s ∈ Icc (0:ℝ) T := by
    intro s hs; simp only [f, dif_pos hs]; exact (hex s hs).choose_spec.1
  have hfeq : ∀ s ∈ Icc (0:ℝ) T, (Pu (f s), Pt (f s)) = (v s, r s) := by
    intro s hs; simp only [f, dif_pos hs]; exact (hex s hs).choose_spec.2
  have hsurj : ∀ σ ∈ Icc (0:ℝ) T, ∃ s ∈ Icc (0:ℝ) T, f s = σ := by
    intro σ hσ
    have : (Pu σ, Pt σ) ∈ extGraph ζ := by rw [← hP.2.2.1]; exact ⟨σ, hσ, rfl⟩
    rw [← hp.2.2.1] at this
    obtain ⟨s, hs, he⟩ := this
    exact ⟨s, hs, hinj _ (hfmem s hs) _ hσ (by rw [hfeq s hs]; exact he)⟩
  have hmono : MonotoneOn f (Icc 0 T) := by
    intro s₁ hs₁ s₂ hs₂ hle
    by_contra hc
    push Not at hc
    have h1 := hstrict _ (hfmem s₂ hs₂) _ (hfmem s₁ hs₁) hc
    rw [hfeq s₁ hs₁, hfeq s₂ hs₂] at h1
    exact graphLE_not_LT ζ (hp.2.2.2 s₁ hs₁ s₂ hs₂ hle) h1
  have hT0 : (0:ℝ) ∈ Icc (0:ℝ) T := ⟨le_rfl, hT.le⟩
  have hTT : T ∈ Icc (0:ℝ) T := ⟨hT.le, le_rfl⟩
  have hzero : f 0 = 0 := by
    obtain ⟨s, hs, hfs⟩ := hsurj 0 hT0
    have := hmono hT0 hs hs.1
    exact le_antisymm (hfs ▸ this) (hfmem 0 hT0).1
  have htop : f T = T := by
    obtain ⟨s, hs, hfs⟩ := hsurj T hTT
    have := hmono hs hTT hs.2
    exact le_antisymm (hfmem T hTT).2 (hfs ▸ this)
  -- continuity via the closed embedding `P|[0,T]`
  have hcont : ContinuousOn f (Icc 0 T) := by
    let K := Icc (0:ℝ) T
    let e : K → ℝ × ℝ := fun σ => (Pu σ, Pt σ)
    have he : Continuous e :=
      (hP.1.prodMk hP.2.1).restrict
    have heinj : Function.Injective e := fun a b hab => Subtype.ext (hinj a a.2 b b.2 hab)
    have hemb := he.isClosedEmbedding heinj
    let g : K → K := fun s => ⟨f s, hfmem s s.2⟩
    have hg : Continuous g := by
      rw [hemb.isInducing.continuous_iff]
      have : e ∘ g = fun s : K => (v s, r s) := by
        funext s; exact hfeq s s.2
      rw [this]
      exact (hp.1.prodMk hp.2.1).restrict
    rw [continuousOn_iff_continuous_restrict]
    exact continuous_subtype_val.comp hg
  refine ⟨f, ⟨hcont, hmono, hzero, htop⟩, fun s hs => ?_⟩
  have := hfeq s hs
  simp only [Prod.mk.injEq] at this
  exact ⟨this.1.symm, this.2.symm⟩

section matching

variable {f f' : ℝ → ℝ}

/-- The matching set at level `y`. -/
def matchSet (T : ℝ) (f f' : ℝ → ℝ) (y : ℝ) : Set ℝ :=
  {s ∈ Icc (max 0 (y - T)) (min T y) | f s ≤ f' (y - s)}

/-- The matching function `μ(y) = sup A_y`. -/
noncomputable def mu (T : ℝ) (f f' : ℝ → ℝ) (y : ℝ) : ℝ := sSup (matchSet T f f' y)

variable (hT : 0 < T) (hf : IsReparam T f) (hf' : IsReparam T f')
include hT hf hf'

lemma lo_mem {y : ℝ} (hy : y ∈ Icc 0 (2 * T)) : max 0 (y - T) ∈ matchSet T f f' y := by
  have hy1 := hy.1; have hy2 := hy.2
  have hmf := hf.mapsTo hT.le
  have hmf' := hf'.mapsTo hT.le
  refine ⟨⟨le_rfl, max_le (le_min hT.le hy.1) (le_min (by linarith) (by linarith))⟩, ?_⟩
  rcases le_total y T with hyT | hyT
  · rw [max_eq_left (by linarith), sub_zero, hf.zero]
    exact (hmf' ⟨hy.1, hyT⟩).1
  · rw [max_eq_right (by linarith), show y - (y - T) = T by ring, hf'.top]
    exact (hmf ⟨by linarith, by linarith [hy.2]⟩).2

lemma mu_mem_Icc {y : ℝ} (hy : y ∈ Icc 0 (2 * T)) :
    mu T f f' y ∈ Icc (max 0 (y - T)) (min T y) := by
  have hne : (matchSet T f f' y).Nonempty := ⟨_, lo_mem hT hf hf' hy⟩
  constructor
  · exact le_csSup ⟨min T y, fun x hx => hx.1.2⟩ (lo_mem hT hf hf' hy)
  · exact csSup_le hne (fun x hx => hx.1.2)

lemma mu_ge {y s : ℝ} (hy : y ∈ Icc 0 (2 * T)) (hs : s ∈ matchSet T f f' y) :
    s ≤ mu T f f' y :=
  le_csSup ⟨min T y, fun x hx => hx.1.2⟩ hs

lemma mu_eq {y : ℝ} (hy : y ∈ Icc 0 (2 * T)) : f (mu T f f' y) = f' (y - mu T f f' y) := by
  have hy1 := hy.1; have hy2 := hy.2
  have hmf := hf.mapsTo hT.le
  have hmf' := hf'.mapsTo hT.le
  set a := max 0 (y - T)
  set b := min T y
  have hab : a ≤ b := max_le (le_min hT.le hy.1) (le_min (by linarith) (by linarith))
  have hsub : ∀ s ∈ Icc a b, s ∈ Icc 0 T ∧ y - s ∈ Icc 0 T := by
    intro s hs
    refine ⟨⟨le_trans (le_max_left _ _) hs.1, le_trans hs.2 (min_le_left _ _)⟩,
      ⟨by linarith [hs.2, min_le_right T y], by linarith [hs.1, le_max_right 0 (y - T)]⟩⟩
  -- `g s = f' (y - s) - f s` is continuous and antitone on `[a,b]`
  set g : ℝ → ℝ := fun s => f' (y - s) - f s
  have hgc : ContinuousOn g (Icc a b) := by
    apply ContinuousOn.sub
    · exact hf'.cont.comp (continuous_const.sub continuous_id).continuousOn
        (fun s hs => (hsub s hs).2)
    · exact hf.cont.mono (fun s hs => (hsub s hs).1)
  have hganti : ∀ s ∈ Icc a b, ∀ s' ∈ Icc a b, s ≤ s' → g s' ≤ g s := by
    intro s hs s' hs' hle
    have h1 := hf.mono (hsub s hs).1 (hsub s' hs').1 hle
    have h2 := hf'.mono (hsub s' hs').2 (hsub s hs).2 (by linarith)
    simp only [g]; linarith
  have hga : 0 ≤ g a := by
    have := (lo_mem hT hf hf' hy).2; simp only [g]; linarith
  have hgb : g b ≤ 0 := by
    simp only [g]
    rcases le_total T y with hTy | hTy
    · rw [show b = T from min_eq_left hTy, hf.top]
      have hyT : y - T ∈ Icc (0:ℝ) T := ⟨by linarith, by linarith⟩
      have := (hmf' hyT).2; linarith
    · rw [show b = y from min_eq_right hTy, sub_self, hf'.zero]
      have := (hmf ⟨hy.1, hTy⟩).1; linarith
  obtain ⟨c, hc, hgc0⟩ := intermediate_value_Icc' hab hgc ⟨hgb, hga⟩
  have hμ := mu_mem_Icc hT hf hf' hy
  have hcmem : c ∈ matchSet T f f' y := ⟨hc, by simp only [g] at hgc0; linarith⟩
  have hcμ := mu_ge hT hf hf' hy hcmem
  -- `μ` belongs to the (closed) matching set
  have hclosed : IsClosed (matchSet T f f' y) := by
    have : matchSet T f f' y = Icc a b ∩ g ⁻¹' (Ici 0) := by
      ext s; simp only [matchSet, mem_setOf_eq, mem_inter_iff, mem_preimage, mem_Ici, g]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩
    rw [this]; exact hgc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hμmem : mu T f f' y ∈ matchSet T f f' y :=
    hclosed.csSup_mem ⟨_, lo_mem hT hf hf' hy⟩ ⟨min T y, fun x hx => hx.1.2⟩
  have h1 := hganti c hc _ hμ hcμ
  have h2 := hμmem.2
  simp only [g] at h1 hgc0
  linarith

lemma mu_mono {y y' : ℝ} (hy : y ∈ Icc 0 (2 * T)) (hy' : y' ∈ Icc 0 (2 * T)) (hle : y ≤ y') :
    mu T f f' y ≤ mu T f f' y' := by
  have hμ := mu_mem_Icc hT hf hf' hy
  have hμ' := mu_mem_Icc hT hf hf' hy'
  by_cases hc : y' - T ≤ mu T f f' y
  · apply mu_ge hT hf hf' hy'
    refine ⟨⟨max_le (le_trans (le_max_left _ _) hμ.1) hc,
      le_min (le_trans hμ.2 (min_le_left _ _)) (le_trans hμ.2 (le_trans (min_le_right _ _) hle))⟩, ?_⟩
    have hs : mu T f f' y ∈ Icc 0 T :=
      ⟨le_trans (le_max_left _ _) hμ.1, le_trans hμ.2 (min_le_left _ _)⟩
    rw [mu_eq hT hf hf' hy]
    apply hf'.mono ⟨by linarith [hμ.2, min_le_right T y], by linarith [hμ.1, le_max_right 0 (y - T)]⟩
      ⟨by linarith [hμ.2, min_le_right T y], by linarith⟩ (by linarith)
  · push Not at hc
    linarith [hμ'.1, le_max_right 0 (y' - T)]

lemma mu_lip {y y' : ℝ} (hy : y ∈ Icc 0 (2 * T)) (hy' : y' ∈ Icc 0 (2 * T)) (hle : y ≤ y') :
    mu T f f' y' ≤ mu T f f' y + (y' - y) := by
  have hμ := mu_mem_Icc hT hf hf' hy
  have hμ' := mu_mem_Icc hT hf hf' hy'
  set s := mu T f f' y' - (y' - y)
  by_cases hs0 : s < 0
  · linarith [hμ.1, le_max_left 0 (y - T)]
  push Not at hs0
  have hsT : y - T ≤ s := by linarith [hμ'.1, le_max_right 0 (y' - T)]
  have hsb : s ≤ min T y := le_min (by linarith [hμ'.2, min_le_left T y'])
    (by linarith [hμ'.2, min_le_right T y'])
  have hsmem : s ∈ matchSet T f f' y := by
    refine ⟨⟨max_le hs0 hsT, hsb⟩, ?_⟩
    have hμ'01 : mu T f f' y' ∈ Icc 0 T :=
      ⟨le_trans (le_max_left _ _) hμ'.1, le_trans hμ'.2 (min_le_left _ _)⟩
    have h1 := hf.mono ⟨hs0, le_trans hsb (min_le_left _ _)⟩ hμ'01 (by linarith)
    have h2 := mu_eq hT hf hf' hy'
    have : y - s = y' - mu T f f' y' := by ring
    rw [this]; linarith
  have := mu_ge hT hf hf' hy hsmem
  linarith

/-- Two reparametrizations can be matched by two further reparametrizations. -/
lemma match_reparam :
    ∃ l₁ l₂ : ℝ → ℝ, IsReparam T l₁ ∧ IsReparam T l₂ ∧
      ∀ x ∈ Icc (0:ℝ) T, f (l₁ x) = f' (l₂ x) := by
  have h2 : ∀ x ∈ Icc (0:ℝ) T, 2 * x ∈ Icc 0 (2 * T) :=
    fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hlipabs : ∀ x ∈ Icc (0:ℝ) T, ∀ x' ∈ Icc (0:ℝ) T,
      |mu T f f' (2 * x') - mu T f f' (2 * x)| ≤ 2 * |x' - x| := by
    intro x hx x' hx'
    rcases le_total x x' with hle | hle
    · have a1 := mu_mono hT hf hf' (h2 x hx) (h2 x' hx') (by linarith)
      have a2 := mu_lip hT hf hf' (h2 x hx) (h2 x' hx') (by linarith)
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    · have a1 := mu_mono hT hf hf' (h2 x' hx') (h2 x hx) (by linarith)
      have a2 := mu_lip hT hf hf' (h2 x' hx') (h2 x hx) (by linarith)
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  have hcont : ContinuousOn (fun x => mu T f f' (2 * x)) (Icc 0 T) := by
    intro x hx
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨ε / 2, half_pos hε, fun x' hx' hd => ?_⟩
    rw [Real.dist_eq] at hd ⊢
    have := hlipabs x hx x' hx'
    linarith
  have hT0 : (0:ℝ) ∈ Icc 0 (2 * T) := ⟨le_rfl, by linarith⟩
  have h2T : 2 * T ∈ Icc 0 (2 * T) := ⟨by linarith, le_rfl⟩
  have hμ0 : mu T f f' (2 * 0) = 0 := by
    have := mu_mem_Icc hT hf hf' (show 2 * (0:ℝ) ∈ Icc 0 (2 * T) by simpa using hT0)
    have h1 : max 0 (2 * (0:ℝ) - T) = 0 := by rw [max_eq_left]; linarith
    have h2 : min T (2 * (0:ℝ)) = 0 := by rw [min_eq_right] <;> linarith
    rw [h1, h2] at this; exact le_antisymm this.2 this.1
  have hμT : mu T f f' (2 * T) = T := by
    have := mu_mem_Icc hT hf hf' h2T
    have h1 : max 0 (2 * T - T) = T := by rw [max_eq_right] <;> linarith
    have h2 : min T (2 * T) = T := by rw [min_eq_left]; linarith
    rw [h1, h2] at this; exact le_antisymm this.2 this.1
  refine ⟨fun x => mu T f f' (2 * x), fun x => 2 * x - mu T f f' (2 * x), ⟨hcont, ?_, hμ0, hμT⟩,
    ⟨(continuousOn_const.mul continuousOn_id).sub hcont, ?_, ?_, ?_⟩, ?_⟩
  · intro x hx x' hx' hle
    exact mu_mono hT hf hf' (h2 x hx) (h2 x' hx') (by linarith)
  · intro x hx x' hx' hle
    have := mu_lip hT hf hf' (h2 x hx) (h2 x' hx') (by linarith)
    linarith
  · show 2 * 0 - mu T f f' (2 * 0) = 0
    rw [hμ0]; ring
  · show 2 * T - mu T f f' (2 * T) = T
    rw [hμT]; ring
  · intro x hx
    exact mu_eq hT hf hf' (h2 x hx)

end matching

lemma dM1_le_of_param {ξ ζ : DPath T} {u t v r : ℝ → ℝ} (hp : IsParam ξ u t) (hq : IsParam ζ v r) :
    dM1 ξ ζ ≤ supDist T u v + supDist T t r := by
  unfold dM1
  exact iInf_le_of_le u <| iInf_le_of_le t <| iInf_le_of_le v <| iInf_le_of_le r <|
    iInf_le_of_le hp <| iInf_le_of_le hq le_rfl

/-- `d(ξ,ξ) = 0` as soon as `ξ` has a parametrization. -/
lemma dM1_self_of_param {ξ : DPath T} {u t : ℝ → ℝ} (hp : IsParam ξ u t) : dM1 ξ ξ = 0 :=
  le_antisymm (by simpa [supDist_self] using dM1_le_of_param hp hp) (zero_le)

/-- The triangle inequality, as soon as the middle path has a strictly increasing
parametrization. -/
lemma dM1_triangle_of_strict (hT : 0 < T) {ξ ζ η : DPath T} {Pu Pt : ℝ → ℝ}
    (hP : IsParam ζ Pu Pt)
    (hstrict : ∀ s₁ ∈ Icc (0:ℝ) T, ∀ s₂ ∈ Icc (0:ℝ) T, s₁ < s₂ →
      graphLT ζ (Pu s₁, Pt s₁) (Pu s₂, Pt s₂)) :
    dM1 ξ η ≤ dM1 ξ ζ + dM1 ζ η := by
  have core : ∀ u1 t1 v1 r1 v2 r2 w2 q2 : ℝ → ℝ, IsParam ξ u1 t1 → IsParam ζ v1 r1 →
      IsParam ζ v2 r2 → IsParam η w2 q2 →
      dM1 ξ η ≤ (supDist T u1 v1 + supDist T t1 r1) + (supDist T v2 w2 + supDist T r2 q2) := by
    intro u1 t1 v1 r1 v2 r2 w2 q2 hp1 hq1 hq2 hp2
    obtain ⟨f1, hf1, hf1e⟩ := factor_through hT hP hstrict hq1
    obtain ⟨f2, hf2, hf2e⟩ := factor_through hT hP hstrict hq2
    obtain ⟨l1, l2, hl1, hl2, hl⟩ := match_reparam hT hf1 hf2
    have hm1 := hl1.mapsTo hT.le
    have hm2 := hl2.mapsTo hT.le
    have hv : ∀ x ∈ Icc (0:ℝ) T, (v1 ∘ l1) x = (v2 ∘ l2) x := by
      intro x hx
      simp only [Function.comp]
      rw [(hf1e _ (hm1 hx)).1, (hf2e _ (hm2 hx)).1, hl x hx]
    have hr : ∀ x ∈ Icc (0:ℝ) T, (r1 ∘ l1) x = (r2 ∘ l2) x := by
      intro x hx
      simp only [Function.comp]
      rw [(hf1e _ (hm1 hx)).2, (hf2e _ (hm2 hx)).2, hl x hx]
    have hcomp := dM1_le_of_param (hp1.comp hl1 hT.le) (hp2.comp hl2 hT.le)
    have e1 : supDist T (u1 ∘ l1) (w2 ∘ l2) ≤ supDist T u1 v1 + supDist T v2 w2 := by
      calc supDist T (u1 ∘ l1) (w2 ∘ l2)
          ≤ supDist T (u1 ∘ l1) (v1 ∘ l1) + supDist T (v1 ∘ l1) (w2 ∘ l2) := supDist_triangle _ _ _
        _ = supDist T (u1 ∘ l1) (v1 ∘ l1) + supDist T (v2 ∘ l2) (w2 ∘ l2) := by
            rw [supDist_congr hv (fun _ _ => rfl)]
        _ ≤ _ := add_le_add (supDist_comp_le hm1) (supDist_comp_le hm2)
    have e2 : supDist T (t1 ∘ l1) (q2 ∘ l2) ≤ supDist T t1 r1 + supDist T r2 q2 := by
      calc supDist T (t1 ∘ l1) (q2 ∘ l2)
          ≤ supDist T (t1 ∘ l1) (r1 ∘ l1) + supDist T (r1 ∘ l1) (q2 ∘ l2) := supDist_triangle _ _ _
        _ = supDist T (t1 ∘ l1) (r1 ∘ l1) + supDist T (r2 ∘ l2) (q2 ∘ l2) := by
            rw [supDist_congr hr (fun _ _ => rfl)]
        _ ≤ _ := add_le_add (supDist_comp_le hm1) (supDist_comp_le hm2)
    calc dM1 ξ η ≤ _ := hcomp
      _ ≤ (supDist T u1 v1 + supDist T v2 w2) + (supDist T t1 r1 + supDist T r2 q2) :=
          add_le_add e1 e2
      _ = _ := by ring
  unfold dM1
  simp only [ENNReal.iInf_add, ENNReal.add_iInf, le_iInf_iff]
  intro v2 r2 w2 q2 hq2 hp2 u1 t1 v1 r1 hp1 hq1
  have := core u1 t1 v1 r1 v2 r2 w2 q2 hp1 hq1 hq2 hp2
  unfold dM1 at this
  exact this

end ReflectedRWLDP.SamplePath

end Sec_ParamTri

section Sec_ParamExist

open Set Filter Topology
open scoped ENNReal

namespace ReflectedRWLDP.SamplePath

variable {T : ℝ}

/-- Small jumps near any time. -/
lemma jump_small_near (ξ : DPath T) {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s ∈ Icc (0:ℝ) T, s ≠ t → |s - t| < δ → |jump ξ s| < ε := by
  obtain ⟨δr, hδr, hR⟩ := GoodClock.right_ctrl ξ ht (by positivity : (0:ℝ) < ε / 3)
  obtain ⟨δl, hδl, hL⟩ := GoodClock.left_ctrl ξ ht (by positivity : (0:ℝ) < ε / 3)
  refine ⟨min δr δl, lt_min hδr hδl, fun s hs hne hd => ?_⟩
  have hd1 : |s - t| < δr := lt_of_lt_of_le hd (min_le_left _ _)
  have hd2 : |s - t| < δl := lt_of_lt_of_le hd (min_le_right _ _)
  rw [abs_lt] at hd1 hd2
  unfold jump
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨h1, h2⟩ := hL s ⟨hs.1, hlt⟩ (by linarith)
    calc |ξ s - leftLim0 ξ s| ≤ |ξ s - leftLim0 ξ t| + |leftLim0 ξ s - leftLim0 ξ t| := by
          rw [abs_sub_comm (leftLim0 ξ s)]; exact abs_sub_le _ _ _
      _ < ε := by linarith
  · obtain ⟨h1, h2⟩ := hR s ⟨hgt, hs.2⟩ (by linarith)
    calc |ξ s - leftLim0 ξ s| ≤ |ξ s - ξ t| + |leftLim0 ξ s - ξ t| := by
          rw [abs_sub_comm (leftLim0 ξ s)]; exact abs_sub_le _ _ _
      _ < ε := by linarith

lemma countable_bigJumps (ξ : DPath T) {ε : ℝ} (hε : 0 < ε) :
    {t ∈ Icc (0:ℝ) T | ε ≤ |jump ξ t|}.Countable := by
  set S := {t ∈ Icc (0:ℝ) T | ε ≤ |jump ξ t|}
  have hδ : ∀ t ∈ S, ∃ δ > 0, ∀ s ∈ Icc (0:ℝ) T, s ≠ t → |s - t| < δ → |jump ξ s| < ε :=
    fun t ht => jump_small_near ξ ht.1 hε
  choose! δ hδpos hδprop using hδ
  have hq : ∀ t ∈ S, ∃ q : ℚ, t - δ t < q ∧ (q : ℝ) < t := by
    intro t ht
    exact exists_rat_btwn (by linarith [hδpos t ht])
  choose! q hq1 using hq
  refine MapsTo.countable_of_injOn (mapsTo_univ q S) ?_ countable_univ
  intro t ht t' ht' heq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 := hq1 t ht
    have h2 := hq1 t' ht'
    rw [heq] at h1
    have := hδprop t' ht' t ht.1 hne (by rw [abs_lt]; constructor <;> linarith [h1.2, h2.1])
    linarith [ht.2]
  · have h1 := hq1 t ht
    have h2 := hq1 t' ht'
    rw [heq] at h1
    have := hδprop t ht t' ht'.1 (Ne.symm hne) (by rw [abs_lt]; constructor <;> linarith [h1.1, h2.2])
    linarith [ht'.2]

lemma countable_jumps (ξ : DPath T) : {t ∈ Icc (0:ℝ) T | jump ξ t ≠ 0}.Countable := by
  have : {t ∈ Icc (0:ℝ) T | jump ξ t ≠ 0} =
      ⋃ n : ℕ, {t ∈ Icc (0:ℝ) T | 1 / ((n:ℝ) + 1) ≤ |jump ξ t|} := by
    ext t
    simp only [mem_setOf_eq, mem_iUnion]
    constructor
    · rintro ⟨ht, hj⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.mpr hj)
      exact ⟨n, ht, hn.le⟩
    · rintro ⟨n, ht, hn⟩
      refine ⟨ht, fun hj => ?_⟩
      rw [hj, abs_zero] at hn
      have : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
      linarith
  rw [this]
  exact countable_iUnion fun n => countable_bigJumps ξ (by positivity)

/-- Summable positive weights on the jump set. -/
lemma exists_weight (ξ : DPath T) :
    ∃ w : ℝ → ℝ, Summable w ∧ (∀ t, 0 ≤ w t) ∧
      ∀ t, (0 < w t ↔ t ∈ Icc (0:ℝ) T ∧ jump ξ t ≠ 0) := by
  set J := {t ∈ Icc (0:ℝ) T | jump ξ t ≠ 0}
  have hJ := countable_jumps ξ
  letI : Encodable J := hJ.toEncodable
  classical
  let w0 : ℝ → ℝ := fun t => if h : t ∈ J then (1 / 2 : ℝ) ^ (Encodable.encode (⟨t, h⟩ : J)) else 0
  refine ⟨J.indicator w0, ?_, ?_, ?_⟩
  · rw [← summable_subtype_iff_indicator]
    have : (w0 ∘ Subtype.val : J → ℝ) = fun j : J => (1 / 2 : ℝ) ^ (Encodable.encode j) := by
      funext j; simp only [Function.comp, w0, dif_pos j.2]
    rw [this]
    exact summable_geometric_two.comp_injective Encodable.encode_injective
  · intro t
    by_cases h : t ∈ J
    · rw [indicator_of_mem h]; simp only [w0, dif_pos h]; positivity
    · rw [indicator_of_notMem h]
  · intro t
    by_cases h : t ∈ J
    · rw [indicator_of_mem h]; simp only [w0, dif_pos h]
      exact ⟨fun _ => h, fun _ => by positivity⟩
    · rw [indicator_of_notMem h]
      exact ⟨fun h' => absurd h' (lt_irrefl 0), fun h' => absurd h' h⟩

/-- The weighted clock `G(t) = t + ∑_{j ≤ t} w(j)`. -/
noncomputable def wClock (w : ℝ → ℝ) (t : ℝ) : ℝ := t + ∑' j, (Iic t).indicator w j

/-- Its left limit `G(t-) = t + ∑_{j < t} w(j)`. -/
noncomputable def wClockLeft (w : ℝ → ℝ) (t : ℝ) : ℝ := t + ∑' j, (Iio t).indicator w j

lemma goodClock_of_weight (ξ : DPath T) (hT : 0 < T) {w : ℝ → ℝ} (hw : Summable w)
    (hw0 : ∀ t, 0 ≤ w t) (hwpos : ∀ t, (0 < w t ↔ t ∈ Icc (0:ℝ) T ∧ jump ξ t ≠ 0)) :
    GoodClock ξ (wClock w) (wClockLeft w) := by
  have hsum : ∀ A : Set ℝ, Summable (A.indicator w) := fun A => hw.indicator A
  have hind0 : ∀ A : Set ℝ, ∀ j, 0 ≤ A.indicator w j := fun A j => indicator_nonneg (fun j _ => hw0 j) j
  have hmonoind : ∀ A B : Set ℝ, A ⊆ B → ∑' j, A.indicator w j ≤ ∑' j, B.indicator w j :=
    fun A B hAB => (hsum A).tsum_le_tsum (fun j => indicator_le_indicator_of_subset hAB
      (fun j => hw0 j) j) (hsum B)
  have hbound : ∀ A : Set ℝ, ∀ j, ‖A.indicator w j‖ ≤ w j := by
    intro A j
    rw [Real.norm_eq_abs, abs_of_nonneg (hind0 A j)]
    exact indicator_le_self' (fun j _ => hw0 j) j
  -- right-continuity of the sum
  have hrc : ∀ t, Tendsto (fun s => ∑' j, (Iic s).indicator w j) (𝓝[Ici t] t)
      (𝓝 (∑' j, (Iic t).indicator w j)) := by
    intro t
    refine tendsto_tsum_of_dominated_convergence hw (fun k => ?_)
      (Eventually.of_forall fun s k => hbound _ k)
    rcases le_or_gt k t with hkt | hkt
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [indicator_of_mem (show k ∈ Iic t from hkt),
        indicator_of_mem (show k ∈ Iic s from le_trans hkt hs)]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hkt)] with s hs
      rw [indicator_of_notMem (fun h => (not_le.mpr hkt) (mem_Iic.mp h)),
        indicator_of_notMem (fun h => (not_le.mpr hs) (mem_Iic.mp h))]
  have hlc : ∀ t, Tendsto (fun s => ∑' j, (Iic s).indicator w j) (𝓝[<] t)
      (𝓝 (∑' j, (Iio t).indicator w j)) := by
    intro t
    refine tendsto_tsum_of_dominated_convergence hw (fun k => ?_)
      (Eventually.of_forall fun s k => hbound _ k)
    rcases lt_or_ge k t with hkt | hkt
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT hkt] with s hs
      rw [indicator_of_mem (show k ∈ Iio t from hkt),
        indicator_of_mem (show k ∈ Iic s from hs.1.le)]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [indicator_of_notMem (fun h => (not_lt.mpr hkt) (mem_Iio.mp h)),
        indicator_of_notMem (fun h => (not_le.mpr (lt_of_lt_of_le hs hkt)) (mem_Iic.mp h))]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Gm0
    unfold wClockLeft
    rw [zero_add]
    have : ∀ j, (Iio (0:ℝ)).indicator w j = 0 := by
      intro j
      by_cases hj : j < 0
      · rw [indicator_of_mem (mem_Iio.mpr hj)]
        by_contra hne
        have := (hwpos j).mp (lt_of_le_of_ne (hw0 j) (Ne.symm hne))
        linarith [this.1.1]
      · rw [indicator_of_notMem (fun h => hj (mem_Iio.mp h))]
    simp [this]
  · -- G0
    unfold wClock; rw [zero_add]; exact tsum_nonneg (hind0 _)
  · -- grow
    intro s hs t ht hst
    unfold wClock
    have := hmonoind (Iic s) (Iic t) (Iic_subset_Iic.mpr hst)
    linarith
  · -- rc
    intro t ht
    unfold wClock
    exact (continuousWithinAt_id).add (hrc t)
  · -- Gm_ge
    intro t ht s hs
    unfold wClock wClockLeft
    have := hmonoind (Iic s) (Iio t) (Iic_subset_Iio.mpr hs.2)
    linarith [hs.2]
  · -- Gm_approx
    intro t ht ε hε
    have hlim : Tendsto (wClock w) (𝓝[<] t) (𝓝 (wClockLeft w t)) := by
      unfold wClock wClockLeft
      exact (tendsto_id.mono_left nhdsWithin_le_nhds).add (hlc t)
    have hev : ∀ᶠ s in 𝓝[<] t, wClockLeft w t - ε < wClock w s ∧ s ∈ Ico 0 t := by
      refine (hlim.eventually (lt_mem_nhds (by linarith))).and ?_
      filter_upwards [Ioo_mem_nhdsLT ht.1] with s hs
      exact ⟨hs.1.le, hs.2⟩
    obtain ⟨s, hs1, hs2⟩ := hev.exists
    exact ⟨s, hs2, hs1⟩
  · -- jump_iff
    intro t ht
    have hsplit : ∀ j, (Iic t).indicator w j = (Iio t).indicator w j + (if j = t then w t else 0) := by
      intro j
      rcases lt_trichotomy j t with hjt | hjt | hjt
      · rw [indicator_of_mem (show j ∈ Iic t from hjt.le), indicator_of_mem (show j ∈ Iio t from hjt),
          if_neg hjt.ne, add_zero]
      · subst hjt
        rw [indicator_of_mem (mem_Iic.mpr le_rfl),
          indicator_of_notMem (fun h => lt_irrefl j (mem_Iio.mp h)), if_pos rfl, zero_add]
      · rw [indicator_of_notMem (fun h => (not_le.mpr hjt) (mem_Iic.mp h)),
          indicator_of_notMem (fun h => (not_lt.mpr hjt.le) (mem_Iio.mp h)), if_neg hjt.ne', add_zero]
    have hsumeq : ∑' j, (Iic t).indicator w j = ∑' j, (Iio t).indicator w j + w t := by
      rw [tsum_congr hsplit, (hsum _).tsum_add (summable_of_ne_finset_zero (s := {t})
        (fun j hj => by rw [Finset.mem_singleton] at hj; rw [if_neg hj])), tsum_ite_eq]
    unfold wClock wClockLeft
    rw [hsumeq]
    constructor
    · intro h; have := (hwpos t).mp (by linarith); exact this.2
    · intro h; have := (hwpos t).mpr ⟨ht, h⟩; linarith

/-- Every path of `𝔻[0,T]` has a strictly increasing parametrization. -/
lemma exists_strict_param (ξ : DPath T) (hT : 0 < T) :
    ∃ Pu Pt : ℝ → ℝ, IsParam ξ Pu Pt ∧
      ∀ s₁ ∈ Icc (0:ℝ) T, ∀ s₂ ∈ Icc (0:ℝ) T, s₁ < s₂ →
        graphLT ξ (Pu s₁, Pt s₁) (Pu s₂, Pt s₂) := by
  obtain ⟨w, hw, hw0, hwpos⟩ := exists_weight ξ
  exact ⟨_, _, GoodClock.clock_param (goodClock_of_weight ξ hT hw hw0 hwpos) hT⟩

theorem dM1_pseudoMetric' (T : ℝ) (hT : 0 < T) :
    (∀ ξ : DPath T, dM1 ξ ξ = 0) ∧
      ∀ ξ ζ η : DPath T, dM1 ξ η ≤ dM1 ξ ζ + dM1 ζ η := by
  refine ⟨fun ξ => ?_, fun ξ ζ η => ?_⟩
  · obtain ⟨Pu, Pt, hP, -⟩ := exists_strict_param ξ hT
    exact dM1_self_of_param hP
  · obtain ⟨Pu, Pt, hP, hs⟩ := exists_strict_param ζ hT
    exact dM1_triangle_of_strict hT hP hs

end ReflectedRWLDP.SamplePath

end Sec_ParamExist

section Sec_MonoGrid

open Set Filter Topology
open scoped ENNReal

namespace ReflectedRWLDP.SamplePath

variable {T : ℝ}

lemma leftLim0_mono_bounds (ξ : DPath T) (hmono : MonotoneOn ξ (Icc 0 T)) {t : ℝ}
    (ht : t ∈ Ioc (0:ℝ) T) :
    (∀ s ∈ Ico (0:ℝ) t, ξ s ≤ leftLim0 ξ t) ∧ leftLim0 ξ t ≤ ξ t ∧
      Tendsto ξ (𝓝[<] t) (𝓝 (leftLim0 ξ t)) := by
  obtain ⟨l, hl⟩ := ξ.2.2.1 t ht
  have hL : leftLim0 ξ t = l := by
    unfold leftLim0; rw [if_neg (ne_of_gt ht.1)]; exact leftLim_eq_of_tendsto hl
  rw [hL]
  refine ⟨fun s hs => ?_, ?_, hl⟩
  · apply ge_of_tendsto hl
    filter_upwards [Ioo_mem_nhdsLT hs.2] with r hr
    exact hmono ⟨hs.1, by linarith [hs.2, ht.2]⟩ ⟨by linarith [hs.1, hr.1], by linarith [hr.2, ht.2]⟩
      hr.1.le
  · apply le_of_tendsto hl
    filter_upwards [Ioo_mem_nhdsLT ht.1] with r hr
    exact hmono ⟨hr.1.le, by linarith [hr.2, ht.2]⟩ ⟨ht.1.le, ht.2⟩ hr.2.le

/-- The clock `G(t) = t + ξ(t)` of a nondecreasing path with `ξ(0) ≥ 0`. -/
lemma goodClock_mono (ξ : DPath T) (hmono : MonotoneOn ξ (Icc 0 T)) (h0 : 0 ≤ ξ 0) :
    GoodClock ξ (fun t => t + ξ t) (fun t => t + leftLim0 ξ t) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [leftLim0]
  · simpa using h0
  · intro s hs t ht hst
    have := hmono hs ht hst
    linarith
  · intro t ht
    exact (continuousWithinAt_id).add (ξ.2.1 t ht)
  · intro t ht s hs
    have := (leftLim0_mono_bounds ξ hmono ht).1 s hs
    linarith [hs.2]
  · intro t ht ε hε
    have hlim := (leftLim0_mono_bounds ξ hmono ht).2.2
    have hev : ∀ᶠ s in 𝓝[<] t, leftLim0 ξ t - ε / 2 < ξ s ∧ s ∈ Ioo (max 0 (t - ε / 2)) t := by
      refine (hlim.eventually (lt_mem_nhds (by linarith))).and ?_
      exact Ioo_mem_nhdsLT (max_lt ht.1 (by linarith))
    obtain ⟨s, hs1, hs2⟩ := hev.exists
    refine ⟨s, ⟨le_trans (le_max_left _ _) hs2.1.le, hs2.2⟩, ?_⟩
    linarith [le_max_right 0 (t - ε / 2), hs2.1]
  · intro t ht
    have hle : leftLim0 ξ t ≤ ξ t := by
      rcases eq_or_lt_of_le ht.1 with h | h
      · subst h; simpa [leftLim0] using h0
      · exact (leftLim0_mono_bounds ξ hmono ⟨h, ht.2⟩).2.1
    simp only [jump]
    constructor
    · intro h; intro h'; linarith
    · intro h
      rcases eq_or_lt_of_le hle with h' | h'
      · exact absurd (by linarith) h
      · linarith

/-- For the monotone clock, the space and time coordinates add up to the clock value. -/
lemma mono_uP_add_tau (ξ : DPath T) (hT : 0 ≤ T) (hmono : MonotoneOn ξ (Icc 0 T))
    (h0 : 0 ≤ ξ 0) {σ : ℝ} (hσ : σ ∈ Icc 0 (T + ξ T)) :
    GoodClock.uP ξ (fun t => t + ξ t) (fun t => t + leftLim0 ξ t) σ +
      GoodClock.tau T (fun t => t + ξ t) σ = σ := by
  have h := goodClock_mono ξ hmono h0
  set τ := GoodClock.tau T (fun t => t + ξ t) σ
  have h1 : τ + leftLim0 ξ τ ≤ σ := GoodClock.Gm_tau_le h hT hσ.1 hσ.2
  have h2 : σ ≤ τ + ξ τ := GoodClock.le_G_tau h hT hσ.2
  unfold GoodClock.uP GoodClock.frac jump
  rw [← show τ = GoodClock.tau T (fun t => t + ξ t) σ from rfl]
  simp only
  rcases eq_or_ne (ξ τ - leftLim0 ξ τ) 0 with h3 | h3
  · have : (τ + ξ τ - (τ + leftLim0 ξ τ)) = 0 := by linarith
    rw [this, div_zero, zero_mul]
    linarith
  · have : (τ + ξ τ - (τ + leftLim0 ξ τ)) = ξ τ - leftLim0 ξ τ := by ring
    rw [this, div_mul_cancel₀ _ h3]
    ring

/-- Two nondecreasing paths that agree at `0` and, to the right of every time `t`, at some time
within distance `h`, are within `M₁′` distance `2h`. -/
theorem dM1_le_of_grid (ξ ζ : DPath T) (hT : 0 < T) (hξm : MonotoneOn ξ (Icc 0 T))
    (hζm : MonotoneOn ζ (Icc 0 T)) (hξ0 : 0 ≤ ξ 0) (hζ0 : 0 ≤ ζ 0) {h : ℝ} (hh : 0 ≤ h)
    (h00 : ξ 0 = ζ 0)
    (hbr : ∀ t ∈ Ioc (0:ℝ) T, ∃ b ∈ Icc t T, b ≤ t + h ∧ ξ b = ζ b) :
    dM1 ξ ζ ≤ ENNReal.ofReal (2 * h) := by
  set Gξ : ℝ → ℝ := fun t => t + ξ t
  set Gζ : ℝ → ℝ := fun t => t + ζ t
  have cξ := goodClock_mono ξ hξm hξ0
  have cζ := goodClock_mono ζ hζm hζ0
  have hTT : ξ T = ζ T := by
    obtain ⟨b, hb, -, hbe⟩ := hbr T ⟨hT, le_rfl⟩
    rwa [le_antisymm hb.2 hb.1] at hbe
  have hGT : Gξ T = Gζ T := by simp only [Gξ, Gζ, hTT]
  -- comparison of the two time changes
  have key : ∀ (α β : DPath T), MonotoneOn α (Icc 0 T) → MonotoneOn β (Icc 0 T) → 0 ≤ α 0 →
      0 ≤ β 0 → α 0 = β 0 → (∀ t ∈ Ioc (0:ℝ) T, ∃ b ∈ Icc t T, b ≤ t + h ∧ α b = β b) →
      ∀ σ ∈ Icc 0 (T + α T),
        GoodClock.tau T (fun t => t + β t) σ ≤ GoodClock.tau T (fun t => t + α t) σ + h := by
    intro α β hαm hβm hα0 hβ0 hab0 hbrab σ hσ
    have cα := goodClock_mono α hαm hα0
    have cβ := goodClock_mono β hβm hβ0
    set t := GoodClock.tau T (fun t => t + α t) σ
    have htmem : t ∈ Icc 0 T := GoodClock.tau_mem cα hT.le hσ.2
    have hσt : σ ≤ t + α t := GoodClock.le_G_tau cα hT.le hσ.2
    rcases eq_or_lt_of_le htmem.1 with h0 | hpos
    · have : σ ≤ 0 + β 0 := by rw [← hab0]; rw [← h0] at hσt; exact hσt
      have := GoodClock.tau_le cβ hT.le ⟨le_rfl, hT.le⟩ this
      rw [← h0]; linarith
    · obtain ⟨b, hb, hbt, hbe⟩ := hbrab t ⟨hpos, htmem.2⟩
      have h1 : σ ≤ b + β b := by
        have := GoodClock.G_mono cα htmem ⟨by linarith [hb.1], hb.2⟩ hb.1
        rw [← hbe]; linarith
      have := GoodClock.tau_le cβ hT.le ⟨by linarith [hb.1], hb.2⟩ h1
      linarith
  have hbr' : ∀ t ∈ Ioc (0:ℝ) T, ∃ b ∈ Icc t T, b ≤ t + h ∧ ζ b = ξ b := by
    intro t ht; obtain ⟨b, hb, h1, h2⟩ := hbr t ht; exact ⟨b, hb, h1, h2.symm⟩
  have hτ : ∀ σ ∈ Icc 0 (T + ξ T),
      |GoodClock.tau T Gξ σ - GoodClock.tau T Gζ σ| ≤ h := by
    intro σ hσ
    have e1 := key ξ ζ hξm hζm hξ0 hζ0 h00 hbr σ hσ
    have e2 := key ζ ξ hζm hξm hζ0 hξ0 h00.symm hbr' σ (by rw [← hTT]; exact hσ)
    rw [abs_le]; constructor <;> linarith
  -- the two clock parametrizations
  obtain ⟨pξ, -⟩ := GoodClock.clock_param cξ hT
  obtain ⟨pζ, -⟩ := GoodClock.clock_param cζ hT
  have hc : 0 < (T + ξ T) / T :=
    div_pos (by linarith [hξm ⟨le_rfl, hT.le⟩ ⟨hT.le, le_rfl⟩ hT.le]) hT
  have hσmem : ∀ s ∈ Icc (0:ℝ) T, s * ((T + ξ T) / T) ∈ Icc 0 (T + ξ T) := by
    intro s hs
    refine ⟨mul_nonneg hs.1 hc.le, ?_⟩
    calc s * ((T + ξ T) / T) ≤ T * ((T + ξ T) / T) := mul_le_mul_of_nonneg_right hs.2 hc.le
      _ = T + ξ T := by field_simp
  have hle := dM1_le_of_param pξ pζ
  refine le_trans hle ?_
  rw [two_mul, ENNReal.ofReal_add hh hh]
  apply add_le_add
  · unfold supDist
    refine iSup₂_le fun s hs => ENNReal.ofReal_le_ofReal ?_
    simp only [GoodClock.Pu]
    rw [← hTT]
    have a1 := mono_uP_add_tau ξ hT.le hξm hξ0 (hσmem s hs)
    have a2 := mono_uP_add_tau ζ hT.le hζm hζ0 (show s * ((T + ξ T) / T) ∈ Icc 0 (T + ζ T) by
      rw [← hTT]; exact hσmem s hs)
    have a3 := hτ _ (hσmem s hs)
    rw [abs_le] at a3 ⊢
    constructor <;> linarith [a3.1, a3.2]
  · unfold supDist
    refine iSup₂_le fun s hs => ENNReal.ofReal_le_ofReal ?_
    simp only [GoodClock.Pt]
    rw [← hTT]
    exact hτ _ (hσmem s hs)

end ReflectedRWLDP.SamplePath

end Sec_MonoGrid

section Sec_ChainProb

open MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped ENNReal

namespace ReflectedRWLDP.SamplePath

variable {Ω : Type*} [MeasurableSpace Ω]

lemma integrable_exp_of_expMoment {P : Measure Ω} {V : Ω → ℝ} (hV : Measurable V) {θ : ℝ}
    (h : expMoment P V θ < ⊤) : Integrable (fun ω => Real.exp (θ * V ω)) P := by
  refine ⟨(measurable_exp.comp (hV.const_mul θ)).aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  have : ∀ ω, ‖Real.exp (θ * V ω)‖ₑ = ENNReal.ofReal (Real.exp (θ * V ω)) := fun ω =>
    Real.enorm_of_nonneg (Real.exp_pos _).le
  simp_rw [this]
  exact h

/-- Under the standing assumptions there is `θ > 0` with `E e^{θ U} < 1`. -/
lemma exists_mgf_lt_one {P : Measure Ω} {U : ℕ → Ω → ℝ} {p : ℝ} (h : Standing P U p) :
    ∃ θ > 0, Integrable (fun ω => Real.exp (θ * U 0 ω)) P ∧ mgf (U 0) P θ < 1 := by
  haveI := h.isProbability
  obtain ⟨hm, hp⟩ := h.assumption_2_1
  -- a positive exponent with finite moment
  obtain ⟨θ0, hθ0⟩ : ∃ θ0 : ℝ, 0 < θ0 ∧ expMoment P (U 0) θ0 < ⊤ := by
    unfold thetaPlus at hp
    obtain ⟨θ, hθ⟩ := lt_iSup_iff.mp hp
    obtain ⟨hfin, hθ'⟩ := lt_iSup_iff.mp hθ
    exact ⟨θ, by exact_mod_cast hθ', hfin⟩
  obtain ⟨θ1, hθ1⟩ : ∃ θ1 : ℝ, θ1 < 0 ∧ expMoment P (U 0) θ1 < ⊤ := by
    unfold thetaMinus at hm
    obtain ⟨θ, hθ⟩ := iInf_lt_iff.mp hm
    obtain ⟨hfin, hθ'⟩ := iInf_lt_iff.mp hθ
    exact ⟨θ, by exact_mod_cast hθ', hfin⟩
  have hU := h.measurable 0
  have hi0 := integrable_exp_of_expMoment hU hθ0.2
  have hi1 := integrable_exp_of_expMoment hU hθ1.2
  have hsub : Icc θ1 θ0 ⊆ integrableExpSet (U 0) P := by
    intro t ht
    exact (convex_integrableExpSet (X := U 0) (μ := P)).segment_subset hi1 hi0
      (by rw [segment_eq_Icc (by linarith [hθ0.1, hθ1.1])]; exact ht)
  have hint : (0:ℝ) ∈ interior (integrableExpSet (U 0) P) :=
    mem_interior.mpr ⟨Ioo θ1 θ0, fun t ht => hsub (Ioo_subset_Icc_self ht), isOpen_Ioo,
      ⟨hθ1.1, hθ0.1⟩⟩
  have hd : HasDerivAt (mgf (U 0) P) (∫ ω, U 0 ω ∂P) 0 := by
    have := hasDerivAt_mgf hint
    simpa using this
  rw [hasDerivAt_iff_tendsto_slope] at hd
  have hev : ∀ᶠ θ in 𝓝[>] (0:ℝ), slope (mgf (U 0) P) 0 θ < 0 ∧ θ ∈ Ioo 0 θ0 := by
    refine ((hd.mono_left (nhdsWithin_mono _ (fun x hx => ne_of_gt hx))).eventually
      (gt_mem_nhds h.mean_neg)).and (Ioo_mem_nhdsGT hθ0.1)
  obtain ⟨θ, hs, hθ⟩ := hev.exists
  refine ⟨θ, hθ.1, hsub ⟨by linarith [hθ1.1, hθ.1], hθ.2.le⟩, ?_⟩
  rw [slope_def_field, sub_zero, mgf_zero] at hs
  have := (div_neg_iff.mp hs)
  rcases this with ⟨_, h2⟩ | ⟨h1, _⟩
  · linarith [hθ.1]
  · linarith

/-- Chernoff bound for a block of `m` consecutive increments. -/
lemma exists_rho {P : Measure Ω} {U : ℕ → Ω → ℝ} {p : ℝ} (h : Standing P U p) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ a m : ℕ,
      P {ω | 0 < ∑ i ∈ Finset.range m, U (a + i) ω} ≤ ENNReal.ofReal (ρ ^ m) := by
  haveI := h.isProbability
  obtain ⟨θ, hθ, hint, hlt⟩ := exists_mgf_lt_one h
  refine ⟨mgf (U 0) P θ, mgf_pos hint, hlt, fun a m => ?_⟩
  set s : Finset ℕ := (Finset.range m).map ⟨(a + ·), add_right_injective a⟩
  have hsum : ∀ ω, ∑ i ∈ Finset.range m, U (a + i) ω = (∑ j ∈ s, U j) ω := by
    intro ω
    simp [s, Finset.sum_apply, Finset.sum_map]
  have hintU : ∀ i, Integrable (fun ω => Real.exp (θ * U i ω)) P := by
    intro i
    have hid := h.identDistrib i
    have hcomp := hid.comp (measurable_exp.comp (measurable_const_mul θ))
    exact (hcomp.integrable_iff).mpr hint
  have hmgf : ∀ i, mgf (U i) P θ = mgf (U 0) P θ := fun i =>
    by rw [mgf_congr_identDistrib (h.identDistrib i)]
  calc P {ω | 0 < ∑ i ∈ Finset.range m, U (a + i) ω}
      ≤ P {ω | 0 ≤ (∑ j ∈ s, U j) ω} := by
        apply measure_mono
        intro ω hω
        simp only [mem_setOf_eq] at hω ⊢
        rw [← hsum]; exact hω.le
    _ = ENNReal.ofReal (P.real {ω | 0 ≤ (∑ j ∈ s, U j) ω}) := by
        rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    _ ≤ ENNReal.ofReal (Real.exp (-θ * 0) * mgf (∑ j ∈ s, U j) P θ) := by
        apply ENNReal.ofReal_le_ofReal
        exact measure_ge_le_exp_mul_mgf 0 hθ.le
          (h.indep.integrable_exp_mul_sum h.measurable (fun i _ => hintU i))
    _ = ENNReal.ofReal (mgf (U 0) P θ ^ m) := by
        rw [mul_zero, Real.exp_zero, one_mul, h.indep.mgf_sum h.measurable s]
        simp only [s, Finset.prod_map, hmgf, Finset.prod_const, Finset.card_map, Finset.card_range]

/-- The chain started at `0` is nonnegative. -/
lemma chain_nonneg (U : ℕ → Ω → ℝ) (ω : Ω) (k : ℕ) : 0 ≤ chain U ω k := by
  cases k with
  | zero => simp [chain, lindley]
  | succ k => simp only [chain, lindley]; exact le_max_right _ _

lemma chain_succ (U : ℕ → Ω → ℝ) (ω : Ω) (k : ℕ) :
    chain U ω (k + 1) = max (chain U ω k + U k ω) 0 := rfl

/-- After a zero, as long as the chain stays positive it equals the partial sums. -/
lemma chain_run (U : ℕ → Ω → ℝ) (ω : Ω) {a : ℕ} (ha : chain U ω a = 0) :
    ∀ m : ℕ, (∀ j, 1 ≤ j → j ≤ m → 0 < chain U ω (a + j)) →
      chain U ω (a + m) = ∑ i ∈ Finset.range m, U (a + i) ω := by
  intro m
  induction m with
  | zero => intro _; simp [ha]
  | succ m ih =>
    intro hpos
    have ih' := ih (fun j h1 h2 => hpos j h1 (by omega))
    have hp := hpos (m + 1) (by omega) le_rfl
    rw [show a + (m + 1) = (a + m) + 1 by ring, chain_succ] at hp ⊢
    rw [Finset.sum_range_succ, ← ih']
    rcases le_total (chain U ω (a + m) + U (a + m) ω) 0 with hle | hle
    · rw [max_eq_right hle] at hp; exact absurd hp (lt_irrefl 0)
    · rw [max_eq_left hle]

end ReflectedRWLDP.SamplePath

end Sec_ChainProb

section Sec_Renewal

open Set Filter
open scoped ENNReal

namespace ReflectedRWLDP.SamplePath

variable (x : ℕ → ℝ)

lemma retTime_succ_le_iff (j k : ℕ) :
    retTime x (j + 1) ≤ (k : ℕ∞) ↔ ∃ m : ℕ, m ≤ k ∧ retTime x j < (m : ℕ∞) ∧ x m = 0 := by
  have hk : (k : ℕ∞) ≠ ⊤ := ENat.coe_ne_top k
  rw [← ENat.lt_add_one_iff hk]
  show (⨅ (m : ℕ) (_ : retTime x j < (m : ℕ∞)) (_ : x m = 0), (m : ℕ∞)) < (k : ℕ∞) + 1 ↔ _
  simp only [iInf_lt_iff]
  constructor
  · rintro ⟨m, h1, h2, h3⟩
    refine ⟨m, ?_, h1, h2⟩
    have : (m : ℕ∞) < ((k + 1 : ℕ) : ℕ∞) := by exact_mod_cast h3
    exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast this)
  · rintro ⟨m, h1, h2, h3⟩
    refine ⟨m, h2, h3, ?_⟩
    have : (m : ℕ∞) < ((k + 1 : ℕ) : ℕ∞) := by exact_mod_cast Nat.lt_succ_of_le h1
    exact_mod_cast this

lemma retTime_succ_le_of_zero {j m : ℕ} (hjm : retTime x j < (m : ℕ∞)) (hm : x m = 0) :
    retTime x (j + 1) ≤ (m : ℕ∞) :=
  (retTime_succ_le_iff x j m).mpr ⟨m, le_rfl, hjm, hm⟩

lemma le_of_retTime_le : ∀ (j k : ℕ), retTime x j ≤ (k : ℕ∞) → j ≤ k
  | 0, _, _ => Nat.zero_le _
  | j + 1, k, h => by
    obtain ⟨m, hmk, hjm, -⟩ := (retTime_succ_le_iff x j k).mp h
    have hm1 : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · subst h0; simp at hjm
      · exact h0
    have hj : retTime x j ≤ ((m - 1 : ℕ) : ℕ∞) := by
      have : retTime x j < ((m - 1 + 1 : ℕ) : ℕ∞) := by rwa [Nat.sub_add_cancel hm1]
      exact (ENat.lt_add_one_iff (ENat.coe_ne_top _)).mp (by exact_mod_cast this)
    have := le_of_retTime_le j (m - 1) hj
    omega

lemma retTime_lt_of_succ_le {j k : ℕ} (h : retTime x (j + 1) ≤ (k : ℕ∞)) :
    retTime x j < (k : ℕ∞) := by
  obtain ⟨m, hmk, hjm, -⟩ := (retTime_succ_le_iff x j k).mp h
  exact lt_of_lt_of_le hjm (by exact_mod_cast hmk)

lemma Nset_bdd (k : ℕ) : BddAbove {j : ℕ | retTime x j ≤ (k : ℕ∞)} :=
  ⟨k, fun j hj => le_of_retTime_le x j k hj⟩

lemma Ncount_mem (k : ℕ) : retTime x (NcountNat x k) ≤ (k : ℕ∞) :=
  Nat.sSup_mem ⟨0, by simp [retTime]⟩ (Nset_bdd x k)

lemma Ncount_succ_not (k : ℕ) : ¬ retTime x (NcountNat x k + 1) ≤ (k : ℕ∞) := by
  intro h
  have := le_csSup (Nset_bdd x k) h
  unfold NcountNat at this
  omega

/-- The last return time up to `k`, as a natural number. -/
noncomputable def lastZero (k : ℕ) : ℕ := (retTime x (NcountNat x k)).toNat

lemma retTime_N_eq (k : ℕ) : retTime x (NcountNat x k) = (lastZero x k : ℕ∞) := by
  unfold lastZero
  rw [ENat.coe_toNat]
  exact ne_top_of_le_ne_top (ENat.coe_ne_top k) (Ncount_mem x k)

lemma lastZero_le (k : ℕ) : lastZero x k ≤ k := by
  have := Ncount_mem x k
  rw [retTime_N_eq] at this
  exact_mod_cast this

/-- A finite return time is a zero of the path (or `0`). -/
lemma zero_of_retTime (hx0 : x 0 = 0) : ∀ (j r : ℕ), retTime x j = (r : ℕ∞) → x r = 0
  | 0, r, h => by
    have : r = 0 := by simp [retTime] at h; exact_mod_cast h.symm
    rw [this, hx0]
  | j + 1, r, h => by
    obtain ⟨m, hmr, hjm, hm⟩ := (retTime_succ_le_iff x j r).mp (le_of_eq h)
    have h2 := retTime_succ_le_of_zero x hjm hm
    rw [h] at h2
    have : r = m := le_antisymm (by exact_mod_cast h2) hmr
    rw [this]; exact hm

lemma lastZero_zero (hx0 : x 0 = 0) (k : ℕ) : x (lastZero x k) = 0 :=
  zero_of_retTime x hx0 _ _ (retTime_N_eq x k)

lemma no_zero_after_lastZero (k : ℕ) {m : ℕ} (h1 : lastZero x k < m) (h2 : m ≤ k) : x m ≠ 0 := by
  intro hm
  apply Ncount_succ_not x k
  have := retTime_succ_le_of_zero x (j := NcountNat x k) (m := m)
    (by rw [retTime_N_eq]; exact_mod_cast h1) hm
  exact le_trans this (by exact_mod_cast h2)

lemma lastZero_eq_of_zero (hx0 : x 0 = 0) {k : ℕ} (hk : x k = 0) : lastZero x k = k := by
  rcases lt_or_eq_of_le (lastZero_le x k) with h | h
  · exact absurd hk (no_zero_after_lastZero x k h le_rfl)
  · exact h

lemma lastZero_mono (hx0 : x 0 = 0) {k k' : ℕ} (hkk : k ≤ k') : lastZero x k ≤ lastZero x k' := by
  by_contra hc
  push Not at hc
  exact no_zero_after_lastZero x k' hc (le_trans (lastZero_le x k) hkk) (lastZero_zero x hx0 k)

/-- Sum of the busy-period areas up to the `J`-th return. -/
lemma sum_W_eq (p : ℝ) : ∀ (J r : ℕ), retTime x J = (r : ℕ∞) →
    ∑ j ∈ Finset.Icc 1 J, W x p j = ∑ i ∈ Finset.Icc 1 r, ENNReal.ofReal (x i ^ p)
  | 0, r, h => by
    have : r = 0 := by simp [retTime] at h; exact_mod_cast h.symm
    subst this; simp
  | J + 1, r, h => by
    have hlt := retTime_lt_of_succ_le x (le_of_eq h)
    obtain ⟨r0, hr0⟩ : ∃ r0 : ℕ, retTime x J = (r0 : ℕ∞) :=
      ⟨(retTime x J).toNat, (ENat.coe_toNat (ne_top_of_lt hlt)).symm⟩
    have hr0r : r0 < r := by rw [hr0] at hlt; exact_mod_cast hlt
    rw [Finset.sum_Icc_succ_top (by omega), sum_W_eq p J r0 hr0]
    have hW : W x p (J + 1) = ∑ i ∈ Finset.Ioc r0 r, ENNReal.ofReal (x i ^ p) := by
      unfold W
      rw [show J + 1 - 1 = J by omega, hr0, h]
      rw [tsum_eq_sum (s := Finset.Ioc r0 r)]
      · apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mem_Ioc] at hi
        rw [indicator_of_mem]
        simp only [mem_setOf_eq]
        exact ⟨by exact_mod_cast hi.1, by exact_mod_cast hi.2⟩
      · intro i hi
        rw [Finset.mem_Ioc] at hi
        rw [indicator_of_notMem]
        simp only [mem_setOf_eq, not_and]
        intro h1 h2
        exact hi ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    rw [hW]
    have : Finset.Icc 1 r = Finset.Icc 1 r0 ∪ Finset.Ioc r0 r := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    rw [this, Finset.sum_union]
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2
    omega

lemma sum_W_N (p : ℝ) (k : ℕ) :
    ∑ j ∈ Finset.Icc 1 (NcountNat x k), W x p j =
      ∑ i ∈ Finset.Icc 1 (lastZero x k), ENNReal.ofReal (x i ^ p) :=
  sum_W_eq x p _ _ (retTime_N_eq x k)

lemma sum_W_N_toReal (p : ℝ) (hx : ∀ i, 0 ≤ x i) (k : ℕ) :
    (∑ j ∈ Finset.Icc 1 (NcountNat x k), W x p j).toReal =
      ∑ i ∈ Finset.Icc 1 (lastZero x k), x i ^ p := by
  rw [sum_W_N, ENNReal.toReal_sum (fun i _ => ENNReal.ofReal_ne_top)]
  exact Finset.sum_congr rfl fun i _ => ENNReal.toReal_ofReal (Real.rpow_nonneg (hx i) p)

lemma V_eq (p : ℝ) (n : ℕ) :
    V x p n = ∑ i ∈ Finset.Ioc (lastZero x n) n, x i ^ p := by
  classical
  unfold V
  apply Finset.sum_congr
  · ext i
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, retTime_N_eq x n, Nat.cast_lt]
    omega
  · intro _ _; rfl

end ReflectedRWLDP.SamplePath

end Sec_Renewal

section Sec_Lemma38

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace ReflectedRWLDP.SamplePath

/-! ### Step paths -/

lemma stepPath_apply (n : ℕ) (h : ℕ → ℝ) (t : ℝ) :
    (stepPath n h : ℝ → ℝ) t = h ⌊(n : ℝ) * clamp01 t⌋₊ := rfl

lemma clamp01_of_mem {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : clamp01 t = t := by
  unfold clamp01; rw [min_eq_left ht.2, max_eq_right ht.1]

lemma floor_grid {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    ⌊(n : ℝ) * clamp01 ((k : ℝ) / n)⌋₊ = k := by
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn
  have hmem : (k : ℝ) / n ∈ Icc (0:ℝ) 1 :=
    ⟨by positivity, by rw [div_le_one hnpos]; exact_mod_cast hk⟩
  rw [clamp01_of_mem hmem, mul_div_cancel₀ _ hnpos.ne', Nat.floor_natCast]

lemma floor_le_n {n : ℕ} {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : ⌊(n : ℝ) * clamp01 t⌋₊ ≤ n := by
  rw [clamp01_of_mem ht]
  apply Nat.floor_le_of_le
  calc (n:ℝ) * t ≤ n * 1 := mul_le_mul_of_nonneg_left ht.2 (Nat.cast_nonneg n)
    _ = n := mul_one _

lemma stepPath_monotoneOn {n : ℕ} {h : ℕ → ℝ} (hmono : ∀ a b, a ≤ b → b ≤ n → h a ≤ h b) :
    MonotoneOn (stepPath n h : ℝ → ℝ) (Icc 0 1) := by
  intro s hs t ht hst
  rw [stepPath_apply, stepPath_apply]
  apply hmono _ _ _ (floor_le_n ht)
  apply Nat.floor_le_floor
  rw [clamp01_of_mem hs, clamp01_of_mem ht]
  exact mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg n)

/-! ### The deterministic estimate -/

variable {Ω : Type*} [MeasurableSpace Ω]

lemma sum_rpow_mono {x : ℕ → ℝ} (hx : ∀ i, 0 ≤ x i) (p : ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ i ∈ Finset.Icc 1 a, x i ^ p ≤ ∑ i ∈ Finset.Icc 1 b, x i ^ p :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl hab)
    (fun i _ _ => Real.rpow_nonneg (hx i) p)

/-- On the event that no excursion of the chain started at a zero in `[0,n]` stays positive for
`M` steps, the `M₁′` distance between `Ȳ_n` and `Z̄_n + S̄_n` is at most `2M/n`. -/
theorem dM1_Ybar_ZS_le (U : ℕ → Ω → ℝ) (p : ℝ) (ω : Ω) {n M : ℕ} (hn : 1 ≤ n)
    (hgood : ∀ a ≤ n, chain U ω a = 0 → ¬ ∀ j, 1 ≤ j → j ≤ M → 0 < chain U ω (a + j)) :
    dM1 (Ybar U p n ω) (Zbar U p n ω + Sbar U p n ω) ≤ ENNReal.ofReal (2 * ((M : ℝ) / n)) := by
  set x := chain U ω with hxdef
  have hx0 : x 0 = 0 := rfl
  have hxnn : ∀ i, 0 ≤ x i := chain_nonneg U ω
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn
  set Yf : ℕ → ℝ := fun k => (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 k, x i ^ p with hYf
  set Zf : ℕ → ℝ := fun k =>
    (n : ℝ)⁻¹ * (∑ j ∈ Finset.Icc 1 (NcountNat x k), W x p j).toReal with hZf
  set Sf : ℕ → ℝ := fun k => if k = n then (n : ℝ)⁻¹ * V x p n else 0 with hSf
  have hZf' : ∀ k, Zf k = (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 (lastZero x k), x i ^ p := by
    intro k; simp only [hZf]; rw [sum_W_N_toReal x p hxnn k]
  have hYn : Yf n = Zf n + Sf n := by
    simp only [hYf, hSf, if_pos rfl]
    rw [hZf', V_eq, ← mul_add]
    congr 1
    have : Finset.Icc 1 n = Finset.Icc 1 (lastZero x n) ∪ Finset.Ioc (lastZero x n) n := by
      ext i; have := lastZero_le x n
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    rw [this, Finset.sum_union]
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
  have hagree : ∀ k ≤ n, (x k = 0 ∨ k = n) → Yf k = Zf k + Sf k := by
    intro k hk hk'
    rcases hk' with hz | rfl
    · by_cases hkn : k = n
      · subst hkn; exact hYn
      · simp only [hSf, if_neg hkn, add_zero]
        rw [hZf', lastZero_eq_of_zero x hx0 hz]
    · exact hYn
  -- the two paths
  set ξ := Ybar U p n ω
  set ζ := Zbar U p n ω + Sbar U p n ω
  have hξ : ∀ t, (ξ : ℝ → ℝ) t = Yf ⌊(n : ℝ) * clamp01 t⌋₊ := fun t => rfl
  have hζ : ∀ t, (ζ : ℝ → ℝ) t = Zf ⌊(n : ℝ) * clamp01 t⌋₊ + Sf ⌊(n : ℝ) * clamp01 t⌋₊ :=
    fun t => rfl
  have hYmono : ∀ a b, a ≤ b → b ≤ n → Yf a ≤ Yf b := by
    intro a b hab _
    simp only [hYf]
    exact mul_le_mul_of_nonneg_left (sum_rpow_mono hxnn p hab) (by positivity)
  have hWmono : ∀ a b, a ≤ b → b ≤ n → Zf a + Sf a ≤ Zf b + Sf b := by
    intro a b hab hbn
    rcases eq_or_lt_of_le hbn with hb | hb
    · rw [hb, ← hYn]
      rcases eq_or_lt_of_le (hb ▸ hab : a ≤ n) with ha | ha
      · rw [ha, ← hYn]
      · simp only [hSf, if_neg ha.ne, add_zero]
        rw [hZf']
        simp only [hYf]
        exact mul_le_mul_of_nonneg_left
          (sum_rpow_mono hxnn p (le_trans (lastZero_le x a) ha.le)) (by positivity)
    · simp only [hSf, if_neg (show a ≠ n by omega), if_neg hb.ne, add_zero]
      rw [hZf', hZf']
      exact mul_le_mul_of_nonneg_left (sum_rpow_mono hxnn p (lastZero_mono x hx0 hab))
        (by positivity)
  have hξm : MonotoneOn (ξ : ℝ → ℝ) (Icc 0 1) := stepPath_monotoneOn hYmono
  have hζm : MonotoneOn (ζ : ℝ → ℝ) (Icc 0 1) := by
    intro s hs t ht hst
    rw [hζ, hζ]
    apply hWmono _ _ _ (floor_le_n ht)
    apply Nat.floor_le_floor
    rw [clamp01_of_mem hs, clamp01_of_mem ht]
    exact mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg n)
  have hfl0 : ⌊(n : ℝ) * clamp01 0⌋₊ = 0 := by
    simp [clamp01]
  have hY0 : Yf 0 = 0 := by simp [hYf]
  have hW0 : Zf 0 + Sf 0 = 0 := by
    rw [hZf']
    have : lastZero x 0 = 0 := Nat.le_zero.mp (lastZero_le x 0)
    simp only [hSf, this, if_neg (show (0:ℕ) ≠ n by omega)]
    simp
  have h00 : (ξ : ℝ → ℝ) 0 = (ζ : ℝ → ℝ) 0 := by rw [hξ, hζ, hfl0, hY0, hW0]
  have hξ0 : 0 ≤ (ξ : ℝ → ℝ) 0 := by rw [hξ, hfl0, hY0]
  have hζ0 : 0 ≤ (ζ : ℝ → ℝ) 0 := by rw [hζ, hfl0, hW0]
  -- brackets
  have hbr : ∀ t ∈ Ioc (0:ℝ) 1, ∃ b ∈ Icc t 1, b ≤ t + (M : ℝ) / n ∧
      (ξ : ℝ → ℝ) b = (ζ : ℝ → ℝ) b := by
    intro t ht
    set c := ⌈(n : ℝ) * t⌉₊ with hc
    have hc1 : 1 ≤ c := by
      rw [hc, Nat.one_le_ceil_iff]; exact mul_pos hnpos ht.1
    have hcn : c ≤ n := by
      rw [hc, Nat.ceil_le]
      calc (n:ℝ) * t ≤ n * 1 := mul_le_mul_of_nonneg_left ht.2 hnpos.le
        _ = n := mul_one _
    have hcge : (n : ℝ) * t ≤ c := Nat.le_ceil _
    have hclt : (c : ℝ) < n * t + 1 := Nat.ceil_lt_add_one (mul_pos hnpos ht.1).le
    classical
    have hex : ∃ k, c ≤ k ∧ (x k = 0 ∨ k = n) := ⟨n, hcn, Or.inr rfl⟩
    set bi := Nat.find hex with hbi
    obtain ⟨hbic, hbiz⟩ := Nat.find_spec hex
    have hbin : bi ≤ n := Nat.find_min' hex ⟨hcn, Or.inr rfl⟩
    set a := lastZero x (c - 1)
    have ha : a ≤ c - 1 := lastZero_le x (c - 1)
    have hbiM : bi ≤ a + M := by
      by_contra hcon
      push Not at hcon
      apply hgood a (by omega) (lastZero_zero x hx0 _)
      intro j hj1 hjM
      rcases lt_or_eq_of_le (hxnn (a + j)) with hpos | hzero
      · exact hpos
      · exfalso
        by_cases hajc : a + j ≤ c - 1
        · exact no_zero_after_lastZero x (c - 1) (by omega) hajc hzero.symm
        · have hlt : a + j < bi := by omega
          exact Nat.find_min hex hlt ⟨by omega, Or.inl hzero.symm⟩
    refine ⟨(bi : ℝ) / n, ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [le_div_iff₀ hnpos]
      have : (c : ℝ) ≤ bi := by exact_mod_cast hbic
      linarith
    · rw [div_le_one hnpos]; exact_mod_cast hbin
    · rw [div_le_iff₀ hnpos, add_mul, div_mul_cancel₀ _ hnpos.ne']
      have h1 : (bi : ℝ) ≤ a + M := by exact_mod_cast hbiM
      have h2 : (a : ℝ) ≤ c - 1 := by
        have : a + 1 ≤ c := by omega
        have : (a : ℝ) + 1 ≤ c := by exact_mod_cast this
        linarith
      linarith
    · rw [hξ, hζ, floor_grid hn hbin]
      exact hagree bi hbin hbiz
  have hM : 0 ≤ (M : ℝ) / n := by positivity
  exact dM1_le_of_grid ξ ζ one_pos hξm hζm hξ0 hζ0 hM h00 hbr

/-! ### Asymptotics -/

lemma log_bound_eventually {ρ δ α C : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hδ : 0 < δ) (hα1 : α < 1) :
    ∀ᶠ n : ℕ in atTop,
      Real.log (((n : ℝ) + 1) * ρ ^ ⌊(n : ℝ) * δ / 2⌋₊) ≤ C * (n : ℝ) ^ α := by
  set c := -Real.log ρ with hcdef
  have hc : 0 < c := by rw [hcdef, neg_pos]; exact Real.log_neg hρ0 hρ1
  set β := max α (1 / 2) with hβ
  have hβ1 : β < 1 := max_lt hα1 (by norm_num)
  set K := 4 + c + |C|
  have hK : 0 < K := by positivity
  have htend : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 - β)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  filter_upwards [htend.eventually_ge_atTop (2 * K / (c * δ)), eventually_ge_atTop 1] with n hn hn1
  have hn1' : (1:ℝ) ≤ n := by exact_mod_cast hn1
  have hnpos : (0:ℝ) < n := by linarith
  set M := ⌊(n : ℝ) * δ / 2⌋₊
  have hM : (n : ℝ) * δ / 2 - 1 < M := by
    have := Nat.lt_floor_add_one ((n : ℝ) * δ / 2); linarith
  have hlog : Real.log (((n : ℝ) + 1) * ρ ^ M) = Real.log ((n : ℝ) + 1) - c * M := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; ring
  -- `log (n+1) ≤ 4 n^β`
  have hnβ : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) ^ β :=
    Real.rpow_le_rpow_of_exponent_le hn1' (le_max_right _ _)
  have hnα : (n : ℝ) ^ α ≤ (n : ℝ) ^ β :=
    Real.rpow_le_rpow_of_exponent_le hn1' (le_max_left _ _)
  have hβge : (1:ℝ) ≤ (n : ℝ) ^ β := Real.one_le_rpow hn1' (by positivity)
  have hl1 : Real.log ((n : ℝ) + 1) ≤ 4 * (n : ℝ) ^ β := by
    have h1 := Real.log_le_rpow_div (x := (n : ℝ) + 1) (by positivity)
      (by norm_num : (0:ℝ) < 1 / 2)
    have h2 : ((n : ℝ) + 1) ^ (1 / 2 : ℝ) ≤ (4 * n) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    have h3 : (4 * (n : ℝ)) ^ (1 / 2 : ℝ) = 2 * (n : ℝ) ^ (1 / 2 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) hnpos.le]
      congr 1
      rw [show (4:ℝ) = 2 ^ (2:ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [h3] at h2
    have : ((n : ℝ) + 1) ^ (1 / 2 : ℝ) / (1 / 2) = 2 * ((n : ℝ) + 1) ^ (1 / 2 : ℝ) := by ring
    linarith
  have hsplit : c * δ / 2 * (n : ℝ) = c * δ / 2 * ((n : ℝ) ^ (1 - β) * (n : ℝ) ^ β) := by
    rw [← Real.rpow_add hnpos]; simp
  have hbig : K * (n : ℝ) ^ β ≤ c * δ / 2 * n := by
    have h1 : 2 * K / (c * δ) * (n : ℝ) ^ β ≤ (n : ℝ) ^ (1 - β) * (n : ℝ) ^ β :=
      mul_le_mul_of_nonneg_right hn (by positivity)
    rw [hsplit]
    have h2 : K * (n : ℝ) ^ β = c * δ / 2 * (2 * K / (c * δ) * (n : ℝ) ^ β) := by
      field_simp
    rw [h2]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith
  have hCα : -(|C| * (n : ℝ) ^ α) ≤ C * (n : ℝ) ^ α := by
    have := neg_abs_le C
    nlinarith [Real.rpow_nonneg hnpos.le α]
  rw [hlog]
  have hcM : c * ((n : ℝ) * δ / 2 - 1) ≤ c * M := mul_le_mul_of_nonneg_left hM.le hc.le
  nlinarith [abs_nonneg C]

lemma speedLog_le_of_le {s q : ℝ} {Q : ℝ≥0∞} (hs : 0 < s) (hq : 0 < q) (hQ : Q ≤ ENNReal.ofReal q)
    {C : ℝ} (hC : Real.log q ≤ C * s) : speedLog s Q ≤ (C : EReal) := by
  unfold speedLog
  calc ((s⁻¹ : ℝ) : EReal) * ENNReal.log Q ≤ ((s⁻¹ : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal q) :=
        mul_le_mul_of_nonneg_left (ENNReal.log_le_log hQ) (by exact_mod_cast (inv_pos.mpr hs).le)
    _ = ((s⁻¹ * Real.log q : ℝ) : EReal) := by
        rw [ENNReal.log_ofReal_of_pos hq, EReal.coe_mul]
    _ ≤ (C : EReal) := by
        apply EReal.coe_le_coe_iff.mpr
        rw [inv_mul_le_iff₀ hs]; linarith

/-- **Lemma 3.8.** `Ȳ_n` and `Z̄_n + S̄_n` are exponentially equivalent at speed `n^α`. -/
theorem lemma_3_8' {P : Measure Ω} {U : ℕ → Ω → ℝ} {p : ℝ} (h : Standing P U p) :
    ExpEquivalent P (Ybar U p) (fun n ω => Zbar U p n ω + Sbar U p n ω) dM1
      (fun n => (n : ℝ) ^ alpha p) := by
  intro δ hδ
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := exists_rho h
  have hα0 : 0 < alpha p := by unfold alpha; have := h.p_pos; positivity
  have hα1 : alpha p < 1 := by
    unfold alpha; have := h.p_pos; rw [div_lt_one (by linarith)]; linarith
  -- the probability bound
  have hprob : ∀ n : ℕ, 1 ≤ n → 1 ≤ ⌊(n : ℝ) * δ / 2⌋₊ →
      P {ω | ENNReal.ofReal δ < dM1 (Ybar U p n ω) (Zbar U p n ω + Sbar U p n ω)} ≤
        ENNReal.ofReal (((n : ℝ) + 1) * ρ ^ ⌊(n : ℝ) * δ / 2⌋₊) := by
    intro n hn hM
    set M := ⌊(n : ℝ) * δ / 2⌋₊
    have hnpos : (0:ℝ) < n := by exact_mod_cast hn
    have h2M : 2 * ((M : ℝ) / n) ≤ δ := by
      have : (M : ℝ) ≤ n * δ / 2 := Nat.floor_le (by positivity)
      rw [mul_div_assoc', div_le_iff₀ hnpos]; linarith
    have hsub : {ω | ENNReal.ofReal δ < dM1 (Ybar U p n ω) (Zbar U p n ω + Sbar U p n ω)} ⊆
        ⋃ a ∈ Finset.range (n + 1), {ω | 0 < ∑ i ∈ Finset.range M, U (a + i) ω} := by
      intro ω hω
      simp only [mem_setOf_eq] at hω
      by_contra hcon
      simp only [mem_iUnion, mem_setOf_eq, Finset.mem_range, not_exists, not_lt] at hcon
      have hgood : ∀ a ≤ n, chain U ω a = 0 →
          ¬ ∀ j, 1 ≤ j → j ≤ M → 0 < chain U ω (a + j) := by
        intro a ha hza hrun
        have := chain_run U ω hza M hrun
        have hpos := hrun M hM le_rfl
        rw [this] at hpos
        exact absurd (hcon a (by omega)) (not_le.mpr hpos)
      have := dM1_Ybar_ZS_le U p ω hn hgood
      exact absurd (lt_of_lt_of_le hω (le_trans this (ENNReal.ofReal_le_ofReal h2M)))
        (lt_irrefl _)
    calc P _ ≤ P (⋃ a ∈ Finset.range (n + 1), {ω | 0 < ∑ i ∈ Finset.range M, U (a + i) ω}) :=
          measure_mono hsub
      _ ≤ ∑ a ∈ Finset.range (n + 1), P {ω | 0 < ∑ i ∈ Finset.range M, U (a + i) ω} :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ a ∈ Finset.range (n + 1), ENNReal.ofReal (ρ ^ M) :=
          Finset.sum_le_sum fun a _ => hρ a M
      _ = ENNReal.ofReal (((n : ℝ) + 1) * ρ ^ M) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [ENNReal.ofReal_add (by positivity) zero_le_one]
          simp
  -- conclusion
  rw [EReal.eq_bot_iff_forall_lt]
  intro y
  have hev : ∀ᶠ n : ℕ in atTop,
      speedLog ((n : ℝ) ^ alpha p)
        (P {ω | ENNReal.ofReal δ < dM1 (Ybar U p n ω) (Zbar U p n ω + Sbar U p n ω)}) ≤
        ((y - 1 : ℝ) : EReal) := by
    have hMlarge : ∀ᶠ n : ℕ in atTop, 1 ≤ ⌊(n : ℝ) * δ / 2⌋₊ := by
      have : Tendsto (fun n : ℕ => ⌊(n : ℝ) * δ / 2⌋₊) atTop atTop := by
        apply tendsto_nat_floor_atTop.comp
        exact (tendsto_natCast_atTop_atTop.atTop_mul_const hδ).atTop_div_const (by norm_num)
      exact this.eventually_ge_atTop 1
    filter_upwards [log_bound_eventually (C := y - 1) hρ0 hρ1 hδ hα1, hMlarge,
      eventually_ge_atTop 1] with n hlog hM hn
    have hnpos : (0:ℝ) < n := by exact_mod_cast hn
    exact speedLog_le_of_le (Real.rpow_pos_of_pos hnpos _) (by positivity) (hprob n hn hM) hlog
  calc limsup (fun n : ℕ => speedLog ((n : ℝ) ^ alpha p)
        (P {ω | ENNReal.ofReal δ < dM1 (Ybar U p n ω) (Zbar U p n ω + Sbar U p n ω)})) atTop
      ≤ ((y - 1 : ℝ) : EReal) := limsup_le_of_le (by isBoundedDefault) hev
    _ < (y : EReal) := by exact_mod_cast (show y - 1 < y by linarith)

end ReflectedRWLDP.SamplePath

end Sec_Lemma38

section Sec_Lemma31

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace ReflectedRWLDP.SamplePath

/-! ### `speedLog` asymptotics -/

lemma speedLog_eq_real {s : ℝ} {q : ℝ≥0∞} (hq0 : q ≠ 0) (hqt : q ≠ ⊤) :
    speedLog s q = ((Real.log q.toReal / s : ℝ) : EReal) := by
  unfold speedLog
  rw [ENNReal.log_pos_real hq0 hqt, ← EReal.coe_mul]
  congr 1
  ring

lemma speedLog_zero {s : ℝ} (hs : 0 < s) : speedLog s 0 = ⊥ := by
  unfold speedLog
  rw [ENNReal.log_zero]
  exact EReal.coe_mul_bot_of_pos (inv_pos.mpr hs)

lemma speedLog_mono {s : ℝ} (hs : 0 < s) {q q' : ℝ≥0∞} (h : q ≤ q') :
    speedLog s q ≤ speedLog s q' := by
  unfold speedLog
  exact mul_le_mul_of_nonneg_left (ENNReal.log_le_log h)
    (by exact_mod_cast (inv_pos.mpr hs).le)

lemma real_of_tendsto_speedLog {s : ℕ → ℝ} (hs : ∀ᶠ n in atTop, 0 < s n) {a : ℕ → ℝ≥0∞}
    (hat : ∀ n, a n ≠ ⊤) {A : ℝ}
    (ha : Tendsto (fun n => speedLog (s n) (a n)) atTop (𝓝 (A : EReal))) :
    (∀ᶠ n in atTop, a n ≠ 0) ∧
      Tendsto (fun n => Real.log (a n).toReal / s n) atTop (𝓝 A) := by
  have hne : ∀ᶠ n in atTop, speedLog (s n) (a n) ≠ ⊥ :=
    ha.eventually (eventually_ne_nhds (EReal.coe_ne_bot A))
  have h0 : ∀ᶠ n in atTop, a n ≠ 0 := by
    filter_upwards [hne, hs] with n h1 h2 h3
    rw [h3, speedLog_zero h2] at h1
    exact h1 rfl
  refine ⟨h0, ?_⟩
  apply EReal.tendsto_coe.mp
  refine ha.congr' ?_
  filter_upwards [h0] with n hn
  exact speedLog_eq_real hn (hat n)

/-- If `s_n⁻¹ log a_n → A` and `s_n⁻¹ log b_n → B` with `B < A`, then any `d_n` with
`a_n ≤ d_n + b_n` satisfies `liminf s_n⁻¹ log d_n ≥ A`. -/
theorem le_liminf_speedLog_of_diff {s : ℕ → ℝ} (hs : Tendsto s atTop atTop)
    {a b d : ℕ → ℝ≥0∞} (hat : ∀ n, a n ≠ ⊤) (hbt : ∀ n, b n ≠ ⊤) {A B : ℝ} (hBA : B < A)
    (ha : Tendsto (fun n => speedLog (s n) (a n)) atTop (𝓝 (A : EReal)))
    (hb : Tendsto (fun n => speedLog (s n) (b n)) atTop (𝓝 (B : EReal)))
    (hd : ∀ᶠ n in atTop, a n ≤ d n + b n) :
    (A : EReal) ≤ liminf (fun n => speedLog (s n) (d n)) atTop := by
  have hs0 : ∀ᶠ n in atTop, 0 < s n := hs.eventually_gt_atTop 0
  obtain ⟨ha0, har⟩ := real_of_tendsto_speedLog hs0 hat ha
  obtain ⟨hb0, hbr⟩ := real_of_tendsto_speedLog hs0 hbt hb
  have h1 : ∀ᶠ n in atTop,
      Real.log (b n).toReal / s n - Real.log (a n).toReal / s n < (B - A) / 2 :=
    (hbr.sub har).eventually (gt_mem_nhds (by linarith))
  have h2 : ∀ᶠ n in atTop, s n * ((B - A) / 2) < -Real.log 2 :=
    (hs.atTop_mul_const_of_neg (by linarith : (B - A) / 2 < 0)).eventually
      (eventually_lt_atBot _)
  -- eventually `2 b_n ≤ a_n`, hence `a_n / 2 ≤ d_n`
  have key : ∀ᶠ n in atTop, ENNReal.ofReal ((a n).toReal / 2) ≤ d n := by
    filter_upwards [h1, h2, hs0, ha0, hb0, hd] with n e1 e2 e3 e4 e5 e6
    have hapos : 0 < (a n).toReal := ENNReal.toReal_pos e4 (hat n)
    have hbpos : 0 < (b n).toReal := ENNReal.toReal_pos e5 (hbt n)
    have hlog : Real.log (b n).toReal - Real.log (a n).toReal < -Real.log 2 := by
      have : (Real.log (b n).toReal - Real.log (a n).toReal) =
          s n * (Real.log (b n).toReal / s n - Real.log (a n).toReal / s n) := by
        field_simp
      rw [this]
      calc s n * (Real.log (b n).toReal / s n - Real.log (a n).toReal / s n)
          ≤ s n * ((B - A) / 2) := mul_le_mul_of_nonneg_left e1.le e3.le
        _ < -Real.log 2 := e2
    have h2b : 2 * (b n).toReal < (a n).toReal := by
      have : Real.log (2 * (b n).toReal) < Real.log (a n).toReal := by
        rw [Real.log_mul (by norm_num) hbpos.ne']; linarith
      exact (Real.log_lt_log_iff (by positivity) hapos).mp this
    rcases eq_or_ne (d n) ⊤ with hdt | hdt
    · rw [hdt]; exact le_top
    rw [ENNReal.ofReal_le_iff_le_toReal hdt]
    have : (a n).toReal ≤ (d n).toReal + (b n).toReal := by
      rw [← ENNReal.toReal_add hdt (hbt n)]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hdt, hbt n⟩) e6
    linarith
  have hlim : Tendsto (fun n => ((Real.log (a n).toReal / s n - Real.log 2 / s n : ℝ) : EReal))
      atTop (𝓝 (A : EReal)) := by
    apply EReal.tendsto_coe.mpr
    simpa using har.sub (tendsto_const_nhds.div_atTop hs)
  rw [← hlim.liminf_eq]
  refine liminf_le_liminf ?_ (by isBoundedDefault) (by isBoundedDefault)
  filter_upwards [key, hs0, ha0] with n e1 e2 e3
  have hapos : 0 < (a n).toReal := ENNReal.toReal_pos e3 (hat n)
  calc ((Real.log (a n).toReal / s n - Real.log 2 / s n : ℝ) : EReal)
      = speedLog (s n) (ENNReal.ofReal ((a n).toReal / 2)) := by
        rw [speedLog_eq_real (by simp; positivity) ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal (by positivity), Real.log_div hapos.ne' (by norm_num)]
        congr 1; ring
    _ ≤ speedLog (s n) (d n) := speedLog_mono e2 e1


/-! ### The map `Υ(x) = x 𝟙_{{1}}` -/

/-- `Υ(x) = x 𝟙_{{1}}` as an element of `𝔻[0,1]`. -/
noncomputable def Ups (x : ℝ) : DPath 1 := stepPath 1 (fun k => if k = 1 then x else 0)

lemma clamp01_eq_one_iff {t : ℝ} : clamp01 t = 1 ↔ 1 ≤ t := by
  unfold clamp01
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have : max 0 (min t 1) < 1 := max_lt (by norm_num) (min_lt_iff.mpr (Or.inl hc))
    linarith
  · intro h; rw [min_eq_right h]; norm_num

lemma clamp01_mem (t : ℝ) : clamp01 t ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩

lemma floor_mul_clamp_eq_iff {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    ⌊(n : ℝ) * clamp01 t⌋₊ = n ↔ 1 ≤ t := by
  rw [← clamp01_eq_one_iff]
  have hc := clamp01_mem t
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn
  constructor
  · intro h
    by_contra hc1
    have hlt : clamp01 t < 1 := lt_of_le_of_ne hc.2 hc1
    have : (n : ℝ) * clamp01 t < n := by nlinarith
    have := (Nat.floor_lt (mul_nonneg hnpos.le hc.1)).mpr this
    omega
  · intro h; rw [h, mul_one, Nat.floor_natCast]

lemma Ups_apply (x t : ℝ) : (Ups x : ℝ → ℝ) t = if 1 ≤ t then x else 0 := by
  show (fun k => if k = 1 then x else 0) ⌊((1:ℕ) : ℝ) * clamp01 t⌋₊ = _
  simp only
  by_cases h : 1 ≤ t
  · rw [if_pos ((floor_mul_clamp_eq_iff le_rfl t).mpr h), if_pos h]
  · rw [if_neg (fun h' => h ((floor_mul_clamp_eq_iff le_rfl t).mp h')), if_neg h]

lemma Sbar_eq_Ups {Ω : Type*} (U : ℕ → Ω → ℝ) (p : ℝ) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    Sbar U p n ω = Ups ((n : ℝ)⁻¹ * V (chain U ω) p n) := by
  apply Subtype.ext
  funext t
  show (fun k => if k = n then (n : ℝ)⁻¹ * V (chain U ω) p n else 0) ⌊(n : ℝ) * clamp01 t⌋₊ =
    (Ups ((n : ℝ)⁻¹ * V (chain U ω) p n) : ℝ → ℝ) t
  rw [Ups_apply]
  simp only
  by_cases h : 1 ≤ t
  · rw [if_pos ((floor_mul_clamp_eq_iff hn t).mpr h), if_pos h]
  · rw [if_neg (fun h' => h ((floor_mul_clamp_eq_iff hn t).mp h')), if_neg h]

lemma leftLim0_Ups (x : ℝ) {t : ℝ} (ht : t ≤ 1) : leftLim0 (Ups x) t = 0 := by
  unfold leftLim0
  split_ifs with h0
  · rfl
  · apply leftLim_eq_of_tendsto
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [Ups_apply, if_neg (by intro h; exact absurd (lt_of_lt_of_le (mem_Iio.mp hs) ht) (not_lt.mpr h))]

/-- The parametrization of `Γ′(x 𝟙_{{1}})`. -/
lemma isParam_Ups (x : ℝ) :
    IsParam (Ups x) (fun s => x * max 0 (2 * s - 1)) (fun s => min (2 * s) 1) := by
  refine ⟨by fun_prop, by fun_prop, ?_, ?_⟩
  · ext ⟨u, t⟩
    simp only [mem_image, extGraph, mem_setOf_eq, Prod.mk.injEq, mem_Icc]
    constructor
    · rintro ⟨s, hs, rfl, rfl⟩
      have ht0 : 0 ≤ min (2 * s) 1 := le_min (by linarith [hs.1]) (by norm_num)
      refine ⟨⟨ht0, min_le_right _ _⟩, ?_⟩
      rw [leftLim0_Ups x (min_le_right _ _), Ups_apply]
      by_cases h : 2 * s ≤ 1
      · have : max 0 (2 * s - 1) = 0 := max_eq_left (by linarith)
        rw [this, mul_zero]
        split_ifs <;> simp [le_max_left, min_le_left]
      · push Not at h
        rw [min_eq_right h.le, if_pos le_rfl, max_eq_right (by linarith)]
        have h1 : 0 ≤ 2 * s - 1 := by linarith
        have h2 : 2 * s - 1 ≤ 1 := by linarith [hs.2]
        rcases le_total 0 x with hx | hx
        · rw [min_eq_left hx, max_eq_right hx]
          exact ⟨mul_nonneg hx h1, by nlinarith⟩
        · rw [min_eq_right hx, max_eq_left hx]
          exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨⟨ht0, ht1⟩, hu⟩
      rw [leftLim0_Ups x ht1, Ups_apply] at hu
      rcases lt_or_eq_of_le ht1 with ht1 | rfl
      · rw [if_neg (not_le.mpr ht1), min_self, max_self] at hu
        have hu0 : u = 0 := le_antisymm hu.2 hu.1
        refine ⟨t / 2, ⟨by linarith, by linarith⟩, ?_, ?_⟩
        · rw [hu0, max_eq_left (by linarith), mul_zero]
        · rw [min_eq_left (by linarith)]; ring
      · rw [if_pos le_rfl] at hu
        rcases eq_or_ne x 0 with hx | hx
        · subst hx
          simp only [min_self, max_self] at hu
          refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
          · rw [zero_mul]; exact le_antisymm hu.1 hu.2
          · norm_num
        · have hr : u / x ∈ Icc (0:ℝ) 1 := by
            rcases lt_or_gt_of_ne hx with hx | hx
            · rw [min_eq_right hx.le, max_eq_left hx.le] at hu
              exact ⟨div_nonneg_of_nonpos hu.2 hx.le, (div_le_one_of_neg hx).mpr hu.1⟩
            · rw [min_eq_left hx.le, max_eq_right hx.le] at hu
              exact ⟨div_nonneg hu.1 hx.le, (div_le_one hx).mpr hu.2⟩
          refine ⟨(u / x + 1) / 2, ⟨by linarith [hr.1], by linarith [hr.2]⟩, ?_, ?_⟩
          · rw [max_eq_right (by linarith [hr.1])]
            field_simp
            ring
          · rw [min_eq_right (by linarith [hr.1])]
  · intro s₁ hs₁ s₂ hs₂ h12
    rcases eq_or_lt_of_le h12 with h | h
    · left; rw [h]
    by_cases hc : 2 * s₁ < 1
    · right; left
      simp only
      rw [min_eq_left hc.le]
      exact lt_min (by linarith) hc
    · push Not at hc
      have e1 : min (2 * s₁) 1 = 1 := min_eq_right hc
      have e2 : min (2 * s₂) 1 = 1 := min_eq_right (by linarith)
      rcases eq_or_ne x 0 with hx | hx
      · left; simp [hx, e1, e2]
      · right; right
        simp only [e1, e2, leftLim0_Ups x le_rfl, zero_sub, abs_neg, true_and]
        rw [max_eq_right (by linarith), max_eq_right (by linarith), abs_mul, abs_mul,
          abs_of_nonneg (by linarith : (0:ℝ) ≤ 2 * s₁ - 1),
          abs_of_nonneg (by linarith : (0:ℝ) ≤ 2 * s₂ - 1)]
        exact mul_lt_mul_of_pos_left (by linarith) (abs_pos.mpr hx)

lemma dM1_le_of_param' {T : ℝ} {ξ ζ : DPath T} {u t v r : ℝ → ℝ} (hp : IsParam ξ u t)
    (hq : IsParam ζ v r) : dM1 ξ ζ ≤ supDist T u v + supDist T t r := by
  unfold dM1
  exact iInf_le_of_le u <| iInf_le_of_le t <| iInf_le_of_le v <| iInf_le_of_le r <|
    iInf_le_of_le hp <| iInf_le_of_le hq le_rfl

/-- `Υ` is `1`-Lipschitz into `(𝔻[0,1], d_{M₁′})`. -/
theorem dM1_Ups_le (x y : ℝ) : dM1 (Ups x) (Ups y) ≤ ENNReal.ofReal |x - y| := by
  refine le_trans (dM1_le_of_param' (isParam_Ups x) (isParam_Ups y)) ?_
  have h0 : supDist 1 (fun s => min (2 * s) 1) (fun s => min (2 * s) 1) = 0 := by
    unfold supDist; simp
  rw [h0, add_zero]
  unfold supDist
  refine iSup₂_le fun s hs => ENNReal.ofReal_le_ofReal ?_
  rw [← sub_mul, abs_mul, abs_of_nonneg (le_max_left 0 (2 * s - 1))]
  have : max 0 (2 * s - 1) ≤ 1 := max_le (by norm_num) (by linarith [hs.2])
  nlinarith [abs_nonneg (x - y)]


/-! ### Lemma 3.1 from Theorem 2.3 -/

lemma alpha_pos' {p : ℝ} (hp : 0 < p) : 0 < alpha p := by
  unfold alpha; positivity

lemma chain_nonneg' {Ω : Type*} (U : ℕ → Ω → ℝ) (ω : Ω) (k : ℕ) : 0 ≤ chain U ω k := by
  cases k with
  | zero => simp [chain, lindley]
  | succ k => simp only [chain, lindley]; exact le_max_right _ _

lemma V_chain_nonneg {Ω : Type*} (U : ℕ → Ω → ℝ) (p : ℝ) (ω : Ω) (n : ℕ) :
    0 ≤ V (chain U ω) p n :=
  Finset.sum_nonneg fun i _ => Real.rpow_nonneg (chain_nonneg' U ω i) p

lemma Ups_mem_DOne {x : ℝ} (hx : 0 ≤ x) : Ups x ∈ DOne := by
  refine ⟨x, hx, fun t ht => ?_⟩
  rw [Ups_apply]
  by_cases h : 1 ≤ t
  · have : t = 1 := le_antisymm ht.2 h
    rw [if_pos h, this, indicator_of_mem (mem_singleton 1), mul_one]
  · rw [if_neg h, indicator_of_notMem (fun h' => h (le_of_eq (mem_singleton_iff.mp h').symm)),
      mul_zero]

lemma eq_Ups_of_mem_DOne {ζ : DPath 1} (hζ : ζ ∈ DOne) : ∃ x : ℝ, 0 ≤ x ∧ ζ = Ups x := by
  obtain ⟨x, hx, hval⟩ := hζ
  refine ⟨x, hx, Subtype.ext (funext fun t => ?_)⟩
  show ζ t = (Ups x : ℝ → ℝ) t
  rw [Ups_apply]
  rcases lt_or_ge t 0 with h0 | h0
  · rw [ζ.2.2.2.1 t h0, hval 0 ⟨le_rfl, by norm_num⟩, if_neg (by linarith),
      indicator_of_notMem (by simp), mul_zero]
  rcases le_or_gt t 1 with h1 | h1
  · rw [hval t ⟨h0, h1⟩]
    by_cases h : 1 ≤ t
    · have : t = 1 := le_antisymm h1 h
      rw [if_pos h, this, indicator_of_mem (mem_singleton 1), mul_one]
    · rw [if_neg h, indicator_of_notMem (fun h' => h (le_of_eq (mem_singleton_iff.mp h').symm)),
        mul_zero]
  · rw [ζ.2.2.2.2 t h1, hval 1 ⟨by norm_num, le_rfl⟩, if_pos h1.le,
      indicator_of_mem (mem_singleton 1), mul_one]

lemma rateS_Ups {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (U : ℕ → Ω → ℝ) (p : ℝ)
    {x : ℝ} (hx : 0 ≤ x) :
    rateS P U p (Ups x) = Bstar P U p 0 * ENNReal.ofReal (x ^ alpha p) := by
  unfold rateS
  rw [if_pos (Ups_mem_DOne hx)]
  have h1 : (Ups x : ℝ → ℝ) 1 = x := by rw [Ups_apply, if_pos le_rfl]
  have h2 : Function.leftLim (Ups x : ℝ → ℝ) 1 = 0 := by
    have := leftLim0_Ups x (le_refl (1:ℝ))
    unfold leftLim0 at this
    rwa [if_neg one_ne_zero] at this
  rw [h1, h2, sub_zero]

lemma neg_coe_iInf_le {ι : Type*} {s : Set ι} {f : ι → ℝ≥0∞} {L : EReal}
    (h : ∀ i ∈ s, -((f i : ℝ≥0∞) : EReal) ≤ L) :
    -(((⨅ i ∈ s, f i : ℝ≥0∞)) : EReal) ≤ L := by
  rw [EReal.neg_le]
  have h' : ∀ i ∈ s, -L ≤ ((f i : ℝ≥0∞) : EReal) := fun i hi => EReal.neg_le.mp (h i hi)
  generalize -L = m at h' ⊢
  induction m using EReal.rec with
  | bot => exact bot_le
  | top =>
    have : ∀ i ∈ s, f i = ⊤ := fun i hi => by
      have := h' i hi
      rw [top_le_iff] at this
      exact EReal.coe_ennreal_eq_top_iff.mp this
    have : (⨅ i ∈ s, f i) = ⊤ := by simp only [iInf_eq_top]; exact this
    rw [this]; simp
  | coe r =>
    rcases le_or_gt r 0 with hr | hr
    · exact le_trans (by exact_mod_cast hr) (EReal.coe_ennreal_nonneg _)
    · have hr' : ((r : ℝ) : EReal) = ((ENNReal.ofReal r : ℝ≥0∞) : EReal) := by
        rw [EReal.coe_ennreal_ofReal, max_eq_left hr.le]
      rw [hr'] at h' ⊢
      exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr
        (le_iInf₂ fun i hi => EReal.coe_ennreal_le_coe_ennreal_iff.mp (h' i hi))

/-- **Lemma 3.1** from **Theorem 2.3** and `B*₀ ∈ (0,∞)` (proof on pp. 9–10). -/
theorem lemma_3_1_of {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : ℕ → Ω → ℝ} {p : ℝ}
    (h : Standing P U p)
    (h23 : ∀ b : ℝ, 0 ≤ b → Tendsto (fun n : ℕ => speedLog ((n : ℝ) ^ alpha p)
        (P {ω | (n : ℝ) * b ≤ V (chain U ω) p n}))
      atTop (𝓝 (-((Bstar P U p 0 * ENNReal.ofReal (b ^ alpha p) : ℝ≥0∞) : EReal))))
    (hB0 : 0 < Bstar P U p 0) (hBt : Bstar P U p 0 < ⊤) :
    SatisfiesLDP P (Sbar U p) dM1 (fun n => (n : ℝ) ^ alpha p) (rateS P U p) := by
  haveI := h.isProbability
  have hα := alpha_pos' h.p_pos
  have hs : Tendsto (fun n : ℕ => (n : ℝ) ^ alpha p) atTop atTop :=
    (tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop
  have hs0 : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) ^ alpha p := hs.eventually_gt_atTop 0
  set X : ℕ → Ω → ℝ := fun n ω => (n : ℝ)⁻¹ * V (chain U ω) p n with hXdef
  have hX0 : ∀ n ω, 0 ≤ X n ω := fun n ω =>
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (V_chain_nonneg U p ω n)
  have hSX : ∀ n : ℕ, 1 ≤ n → ∀ ω, Sbar U p n ω = Ups (X n ω) := fun n hn ω =>
    Sbar_eq_Ups U p hn ω
  have hge1 : ∀ᶠ n : ℕ in atTop, 1 ≤ n := eventually_ge_atTop 1
  -- a small real radius inside a positive `ε`
  have hrad : ∀ ε : ℝ≥0∞, 0 < ε → ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r < ε := by
    intro ε hε
    obtain ⟨r, -, hr0, hr⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
    exact ⟨r, ENNReal.ofReal_pos.mp hr0, hr⟩
  constructor
  · -- lower bound
    intro G hG
    apply neg_coe_iInf_le
    intro ζ hζ
    by_cases hD : ζ ∈ DOne
    swap
    · have : rateS P U p ζ = ⊤ := by unfold rateS; rw [if_neg hD]
      rw [this]; simp
    obtain ⟨x, hx0, rfl⟩ := eq_Ups_of_mem_DOne hD
    rw [rateS_Ups P U p hx0]
    obtain ⟨ε, hε, hball⟩ := hG _ hζ
    obtain ⟨r, hr, hrε⟩ := hrad ε hε
    have hfin : ∀ y : ℝ, Bstar P U p 0 * ENNReal.ofReal (y ^ alpha p) ≠ ⊤ := fun y =>
      ENNReal.mul_ne_top hBt.ne ENNReal.ofReal_ne_top
    set A := (Bstar P U p 0 * ENNReal.ofReal (x ^ alpha p)).toReal
    set B := (Bstar P U p 0 * ENNReal.ofReal ((x + r) ^ alpha p)).toReal
    have hconv : ∀ y : ℝ, (-((Bstar P U p 0 * ENNReal.ofReal (y ^ alpha p) : ℝ≥0∞) : EReal)) =
        ((-(Bstar P U p 0 * ENNReal.ofReal (y ^ alpha p)).toReal : ℝ) : EReal) := by
      intro y
      rw [EReal.coe_neg, EReal.coe_ennreal_toReal (hfin y)]
    have hAB : -B < -A := by
      simp only [A, B, neg_lt_neg_iff, ENNReal.toReal_mul]
      rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hx0 _),
        ENNReal.toReal_ofReal (Real.rpow_nonneg (by linarith) _)]
      exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hx0 (by linarith) hα)
        (ENNReal.toReal_pos hB0.ne' hBt.ne)
    rw [hconv x]
    have ha := h23 x hx0
    rw [hconv x] at ha
    have hb := h23 (x + r) (by linarith)
    rw [hconv (x + r)] at hb
    refine le_liminf_speedLog_of_diff hs (fun n => measure_ne_top P _)
      (fun n => measure_ne_top P _) hAB ha hb ?_
    filter_upwards [hge1] with n hn
    have hnpos : (0:ℝ) < n := by exact_mod_cast hn
    refine le_trans (measure_mono ?_) (measure_union_le _ _)
    intro ω hω
    simp only [mem_setOf_eq] at hω
    simp only [mem_union, mem_setOf_eq]
    by_cases hc : (n : ℝ) * (x + r) ≤ V (chain U ω) p n
    · exact Or.inr hc
    · left
      push Not at hc
      rw [hSX n hn ω]
      apply hball
      simp only [mem_setOf_eq]
      have e1 : x ≤ X n ω := (le_inv_mul_iff₀ hnpos).mpr hω
      have e2 : X n ω < x + r := (inv_mul_lt_iff₀ hnpos).mpr hc
      calc dM1 (Ups x) (Ups (X n ω)) ≤ ENNReal.ofReal |x - X n ω| := dM1_Ups_le _ _
        _ ≤ ENNReal.ofReal r := by
          apply ENNReal.ofReal_le_ofReal
          rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
        _ < ε := hrε
  · -- upper bound
    intro F hF
    set Aset : Set ℝ := {x | 0 ≤ x ∧ Ups x ∈ F}
    by_cases hA : Aset.Nonempty
    swap
    · refine limsup_le_of_le (by isBoundedDefault) ?_
      filter_upwards [hge1, hs0] with n hn hsn
      have : {ω | Sbar U p n ω ∈ F} = ∅ := by
        ext ω
        simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
        intro hω
        rw [hSX n hn ω] at hω
        exact hA ⟨X n ω, hX0 n ω, hω⟩
      rw [this, measure_empty, speedLog_zero hsn]
      exact bot_le
    set a := sInf Aset
    have hbdd : BddBelow Aset := ⟨0, fun y hy => hy.1⟩
    have ha0 : 0 ≤ a := le_csInf hA (fun y hy => hy.1)
    have haA : Ups a ∈ F := by
      by_contra hc
      obtain ⟨ε, hε, hball⟩ := hF (Ups a) hc
      obtain ⟨r, hr, hrε⟩ := hrad ε hε
      obtain ⟨x, hxA, hxlt⟩ := Real.lt_sInf_add_pos hA hr
      have hax : a ≤ x := csInf_le hbdd hxA
      have : Ups x ∈ Fᶜ := by
        apply hball
        simp only [mem_setOf_eq]
        calc dM1 (Ups a) (Ups x) ≤ ENNReal.ofReal |a - x| := dM1_Ups_le _ _
          _ ≤ ENNReal.ofReal r := by
            apply ENNReal.ofReal_le_ofReal
            rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
          _ < ε := hrε
      exact this hxA.2
    calc limsup (fun n : ℕ => speedLog ((n : ℝ) ^ alpha p) (P {ω | Sbar U p n ω ∈ F})) atTop
        ≤ limsup (fun n : ℕ => speedLog ((n : ℝ) ^ alpha p)
            (P {ω | (n : ℝ) * a ≤ V (chain U ω) p n})) atTop := by
          refine limsup_le_limsup ?_ (by isBoundedDefault) (by isBoundedDefault)
          filter_upwards [hge1, hs0] with n hn hsn
          apply speedLog_mono hsn
          apply measure_mono
          intro ω hω
          simp only [mem_setOf_eq] at hω ⊢
          rw [hSX n hn ω] at hω
          have hle : a ≤ X n ω := csInf_le hbdd ⟨hX0 n ω, hω⟩
          exact (le_inv_mul_iff₀ (by exact_mod_cast hn : (0:ℝ) < n)).mp hle
      _ = -((Bstar P U p 0 * ENNReal.ofReal (a ^ alpha p) : ℝ≥0∞) : EReal) :=
          (h23 a ha0).limsup_eq
      _ ≤ -(((⨅ ζ ∈ F, rateS P U p ζ : ℝ≥0∞)) : EReal) := by
          rw [EReal.neg_le_neg_iff]
          apply EReal.coe_ennreal_le_coe_ennreal_iff.mpr
          rw [← rateS_Ups P U p ha0]
          exact iInf₂_le _ haA

end ReflectedRWLDP.SamplePath

end Sec_Lemma31

section Sec_LDPfin

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace ReflectedRWLDP.SamplePath

/-! ### Exponential bounds and `speedLog` -/

lemma le_exp_of_speedLog_le {s : ℝ} (hs : 0 < s) {q : ℝ≥0∞} {C : ℝ} (h : speedLog s q ≤ C) :
    q ≤ ENNReal.ofReal (Real.exp (s * C)) := by
  rcases eq_or_ne q 0 with h0 | h0
  · rw [h0]; exact zero_le
  rcases eq_or_ne q ⊤ with ht | ht
  · exfalso
    rw [ht] at h
    unfold speedLog at h
    rw [ENNReal.log_top, EReal.coe_mul_top_of_pos (inv_pos.mpr hs)] at h
    exact absurd h (by simp)
  rw [speedLog_eq_real h0 ht, EReal.coe_le_coe_iff, div_le_iff₀ hs] at h
  rw [← ENNReal.ofReal_toReal ht]
  apply ENNReal.ofReal_le_ofReal
  have hpos : 0 < q.toReal := ENNReal.toReal_pos h0 ht
  calc q.toReal = Real.exp (Real.log q.toReal) := (Real.exp_log hpos).symm
    _ ≤ Real.exp (s * C) := Real.exp_le_exp.mpr (by linarith)

lemma speedLog_le_of_le_exp {s : ℝ} (hs : 0 < s) {q : ℝ≥0∞} {C K : ℝ} (hK : 1 ≤ K)
    (h : q ≤ ENNReal.ofReal (K * Real.exp (s * C))) :
    speedLog s q ≤ ((C + Real.log K / s : ℝ) : EReal) := by
  apply speedLog_le_of_le hs (by positivity) h
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
  field_simp
  linarith

/-- A finite sum of quantities that are eventually `≤ e^{s C}` is eventually `≤ e^{s C'}` for any
`C' > C`. -/
lemma speedLog_sum_le {ι : Type*} (S : Finset ι) {s : ℕ → ℝ} (hs : Tendsto s atTop atTop)
    {b : ι → ℕ → ℝ≥0∞} {C : ℝ} (hb : ∀ l ∈ S, ∀ᶠ n in atTop, speedLog (s n) (b l n) ≤ C)
    {C' : ℝ} (hCC : C < C') :
    ∀ᶠ n in atTop, speedLog (s n) (∑ l ∈ S, b l n) ≤ C' := by
  have hs0 : ∀ᶠ n in atTop, 0 < s n := hs.eventually_gt_atTop 0
  have hall : ∀ᶠ n in atTop, ∀ l ∈ S, speedLog (s n) (b l n) ≤ C :=
    (Finset.eventually_all S).mpr hb
  set K : ℝ := (S.card : ℝ) + 1
  have hK : 1 ≤ K := by simp [K]
  have hlarge : ∀ᶠ n in atTop, Real.log K / (C' - C) ≤ s n := hs.eventually_ge_atTop _
  filter_upwards [hall, hs0, hlarge] with n h1 h2 h3
  have hsum : ∑ l ∈ S, b l n ≤ ENNReal.ofReal (K * Real.exp (s n * C)) := by
    calc ∑ l ∈ S, b l n ≤ ∑ l ∈ S, ENNReal.ofReal (Real.exp (s n * C)) :=
          Finset.sum_le_sum fun l hl => le_exp_of_speedLog_le h2 (h1 l hl)
      _ = ENNReal.ofReal (S.card * Real.exp (s n * C)) := by
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (K * Real.exp (s n * C)) := by
          apply ENNReal.ofReal_le_ofReal
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          simp [K]
  refine le_trans (speedLog_le_of_le_exp h2 hK hsum) ?_
  apply EReal.coe_le_coe_iff.mpr
  have : Real.log K / s n ≤ C' - C := by
    rw [div_le_iff₀ h2]
    rw [div_le_iff₀ (by linarith)] at h3
    linarith
  linarith

/-- If `s_n⁻¹ log a_n → A` and eventually `s_n⁻¹ log b_n ≤ B < A`, then any `d_n` with
`a_n ≤ d_n + b_n` satisfies `liminf s_n⁻¹ log d_n ≥ A`. -/
theorem le_liminf_speedLog_of_diff' {s : ℕ → ℝ} (hs : Tendsto s atTop atTop)
    {a b d : ℕ → ℝ≥0∞} (hat : ∀ n, a n ≠ ⊤) {A B : ℝ} (hBA : B < A)
    (ha : Tendsto (fun n => speedLog (s n) (a n)) atTop (𝓝 (A : EReal)))
    (hb : ∀ᶠ n in atTop, speedLog (s n) (b n) ≤ B)
    (hd : ∀ᶠ n in atTop, a n ≤ d n + b n) :
    (A : EReal) ≤ liminf (fun n => speedLog (s n) (d n)) atTop := by
  have hs0 : ∀ᶠ n in atTop, 0 < s n := hs.eventually_gt_atTop 0
  obtain ⟨ha0, har⟩ := real_of_tendsto_speedLog hs0 hat ha
  have h1 : ∀ᶠ n in atTop, (A + B) / 2 < Real.log (a n).toReal / s n :=
    har.eventually (lt_mem_nhds (by linarith))
  have h2 : ∀ᶠ n in atTop, Real.log 2 ≤ s n * ((A - B) / 2) :=
    (hs.atTop_mul_const (by linarith : 0 < (A - B) / 2)).eventually (eventually_ge_atTop _)
  have key : ∀ᶠ n in atTop, ENNReal.ofReal ((a n).toReal / 2) ≤ d n := by
    filter_upwards [h1, h2, hs0, ha0, hb, hd] with n e1 e2 e3 e4 e5 e6
    have hapos : 0 < (a n).toReal := ENNReal.toReal_pos e4 (hat n)
    have hbe := le_exp_of_speedLog_le e3 e5
    have hbt : b n ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbe
    have hbr : (b n).toReal ≤ Real.exp (s n * B) := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbe
      rwa [ENNReal.toReal_ofReal (Real.exp_pos _).le] at this
    have hla : s n * ((A + B) / 2) < Real.log (a n).toReal := by
      rw [lt_div_iff₀ e3] at e1; linarith
    have h2b : 2 * (b n).toReal ≤ (a n).toReal := by
      calc 2 * (b n).toReal ≤ 2 * Real.exp (s n * B) := by linarith
        _ = Real.exp (Real.log 2 + s n * B) := by
            rw [Real.exp_add, Real.exp_log (by norm_num)]
        _ ≤ Real.exp (s n * ((A + B) / 2)) := Real.exp_le_exp.mpr (by nlinarith)
        _ ≤ Real.exp (Real.log (a n).toReal) := Real.exp_le_exp.mpr hla.le
        _ = (a n).toReal := Real.exp_log hapos
    rcases eq_or_ne (d n) ⊤ with hdt | hdt
    · rw [hdt]; exact le_top
    rw [ENNReal.ofReal_le_iff_le_toReal hdt]
    have : (a n).toReal ≤ (d n).toReal + (b n).toReal := by
      rw [← ENNReal.toReal_add hdt hbt]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hdt, hbt⟩) e6
    linarith
  have hlim : Tendsto (fun n => ((Real.log (a n).toReal / s n - Real.log 2 / s n : ℝ) : EReal))
      atTop (𝓝 (A : EReal)) := by
    apply EReal.tendsto_coe.mpr
    simpa using har.sub (tendsto_const_nhds.div_atTop hs)
  rw [← hlim.liminf_eq]
  refine liminf_le_liminf ?_ (by isBoundedDefault) (by isBoundedDefault)
  filter_upwards [key, hs0, ha0] with n e1 e2 e3
  have hapos : 0 < (a n).toReal := ENNReal.toReal_pos e3 (hat n)
  calc ((Real.log (a n).toReal / s n - Real.log 2 / s n : ℝ) : EReal)
      = speedLog (s n) (ENNReal.ofReal ((a n).toReal / 2)) := by
        rw [speedLog_eq_real (by simp; positivity) ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal (by positivity), Real.log_div hapos.ne' (by norm_num)]
        congr 1; ring
    _ ≤ speedLog (s n) (d n) := speedLog_mono e2 e1

/-- Upper bounds `x ≤ −↑L` (for `x ≤ 0`) follow from `x ≤ −c` for all reals `c ≥ 0` below `L`. -/
lemma le_neg_coe_of_forall {x : EReal} {L : ℝ≥0∞} (hx : x ≤ 0)
    (h : ∀ c : ℝ, 0 ≤ c → ENNReal.ofReal c < L → x ≤ ((-c : ℝ) : EReal)) :
    x ≤ -((L : ℝ≥0∞) : EReal) := by
  rcases eq_or_ne L ⊤ with hL | hL
  · rw [hL]
    simp only [EReal.coe_ennreal_top, EReal.neg_top, le_bot_iff]
    apply (EReal.eq_bot_iff_forall_lt x).mpr
    intro y
    have := h (max (-y + 1) 0) (le_max_right _ _) (by rw [hL]; exact ENNReal.ofReal_lt_top)
    calc x ≤ ((-(max (-y + 1) 0) : ℝ) : EReal) := this
      _ < (y : EReal) := by
        apply EReal.coe_lt_coe_iff.mpr
        have := le_max_left (-y + 1) 0
        linarith
  · rw [← EReal.coe_ennreal_toReal hL]
    by_contra hc
    push Not at hc
    rw [← EReal.coe_neg] at hc
    obtain ⟨c, hc1, hc2⟩ := EReal.lt_iff_exists_real_btwn.mp hc
    have hcL : -c < L.toReal := by
      have := EReal.coe_lt_coe_iff.mp hc1; linarith
    by_cases hc0 : 0 ≤ -c
    · have := h (-c) hc0 (by
        rw [← ENNReal.ofReal_toReal hL]
        exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hcL)
      rw [neg_neg] at this
      exact absurd (lt_of_le_of_lt this hc2) (lt_irrefl _)
    · push Not at hc0
      have : (0 : EReal) < c := by exact_mod_cast (by linarith : (0:ℝ) < c)
      exact absurd (lt_of_le_of_lt hx (lt_trans this hc2)) (lt_irrefl _)

/-- `speedLog` of a probability is `≤ 0`. -/
lemma speedLog_le_zero {s : ℝ} (hs : 0 ≤ s) {q : ℝ≥0∞} (hq : q ≤ 1) : speedLog s q ≤ 0 := by
  unfold speedLog
  apply mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast inv_nonneg.mpr hs)
  calc ENNReal.log q ≤ ENNReal.log 1 := ENNReal.log_le_log hq
    _ = 0 := ENNReal.log_one

end ReflectedRWLDP.SamplePath

end Sec_LDPfin

section Sec_MonoApprox

open Set Filter Topology
open scoped ENNReal

namespace ReflectedRWLDP.SamplePath

variable {T : ℝ}

/-- Comparison of the monotone time changes of two nondecreasing paths that are `η`-close at a
time within `h` to the right of every time. -/
lemma tau_le_of_approx (hT : 0 < T) (α β : DPath T) (hαm : MonotoneOn α (Icc 0 T))
    (hβm : MonotoneOn β (Icc 0 T)) (hα0 : 0 ≤ α 0) (hβ0 : 0 ≤ β 0) {h η : ℝ}
    (hbr : ∀ t ∈ Icc (0:ℝ) T, ∃ b ∈ Icc t T, b ≤ t + h ∧ |α b - β b| ≤ η)
    {σ : ℝ} (hσ : σ ∈ Icc 0 (T + α T)) (hσ' : σ ≤ T + β T) :
    GoodClock.tau T (fun t => t + β t) σ ≤ GoodClock.tau T (fun t => t + α t) σ + h + η := by
  have cα := goodClock_mono α hαm hα0
  have cβ := goodClock_mono β hβm hβ0
  set t := GoodClock.tau T (fun t => t + α t) σ
  have htmem : t ∈ Icc 0 T := GoodClock.tau_mem cα hT.le hσ.2
  have hσt : σ ≤ t + α t := GoodClock.le_G_tau cα hT.le hσ.2
  obtain ⟨b, hb, hbt, hbe⟩ := hbr t htmem
  have hbmem : b ∈ Icc 0 T := ⟨le_trans htmem.1 hb.1, hb.2⟩
  have h1 : σ ≤ b + β b + η := by
    have : t + α t ≤ b + α b := GoodClock.G_mono cα htmem hbmem hb.1
    have := (abs_le.mp hbe).2
    linarith
  by_cases hbη : b + η ≤ T
  · have hη0 : 0 ≤ η := le_trans (abs_nonneg _) hbe
    have hmem2 : b + η ∈ Icc 0 T := ⟨by linarith [hbmem.1], hbη⟩
    have := hβm hbmem hmem2 (by linarith)
    have := GoodClock.tau_le cβ hT.le hmem2 (show σ ≤ (b + η) + β (b + η) by linarith)
    linarith
  · push Not at hbη
    have := (GoodClock.tau_mem cβ hT.le hσ').2
    linarith

/-- Two nondecreasing paths that are `η`-close at the end and, to the right of every time `t`, at
some time within distance `h`, are within `M₁′` distance `2h + 7η`. -/
theorem dM1_le_of_approx_grid (ξ ζ : DPath T) (hT : 0 < T) (hξm : MonotoneOn ξ (Icc 0 T))
    (hζm : MonotoneOn ζ (Icc 0 T)) (hξ0 : 0 ≤ ξ 0) (hζ0 : 0 ≤ ζ 0) {h η : ℝ} (hh : 0 ≤ h)
    (hη : 0 ≤ η) (hTT : |ξ T - ζ T| ≤ η)
    (hbr : ∀ t ∈ Icc (0:ℝ) T, ∃ b ∈ Icc t T, b ≤ t + h ∧ |ξ b - ζ b| ≤ η) :
    dM1 ξ ζ ≤ ENNReal.ofReal (2 * h + 7 * η) := by
  have cξ := goodClock_mono ξ hξm hξ0
  have cζ := goodClock_mono ζ hζm hζ0
  have hbr' : ∀ t ∈ Icc (0:ℝ) T, ∃ b ∈ Icc t T, b ≤ t + h ∧ |ζ b - ξ b| ≤ η := by
    intro t ht; obtain ⟨b, hb, h1, h2⟩ := hbr t ht; exact ⟨b, hb, h1, by rwa [abs_sub_comm]⟩
  set τ1 := GoodClock.tau T (fun t => t + ξ t)
  set τ2 := GoodClock.tau T (fun t => t + ζ t)
  have hξT : 0 ≤ ξ T := le_trans hξ0 (hξm ⟨le_rfl, hT.le⟩ ⟨hT.le, le_rfl⟩ hT.le)
  have hζT : 0 ≤ ζ T := le_trans hζ0 (hζm ⟨le_rfl, hT.le⟩ ⟨hT.le, le_rfl⟩ hT.le)
  -- the comparison of the time changes at the same clock value
  have hcomp : ∀ σ, 0 ≤ σ → σ ≤ T + ξ T → σ ≤ T + ζ T → |τ1 σ - τ2 σ| ≤ h + η := by
    intro σ h0 h1 h2
    have e1 := tau_le_of_approx hT ξ ζ hξm hζm hξ0 hζ0 hbr ⟨h0, h1⟩ h2
    have e2 := tau_le_of_approx hT ζ ξ hζm hξm hζ0 hξ0 hbr' ⟨h0, h2⟩ h1
    rw [abs_le]; constructor <;> linarith
  -- Lipschitz bounds for each time change
  have hlip1 : ∀ σ σ', 0 ≤ σ → σ ≤ σ' → σ' ≤ T + ξ T → |τ1 σ' - τ1 σ| ≤ σ' - σ := by
    intro σ σ' h0 hle h1
    have a := GoodClock.tau_lip cξ hT.le h1 hle
    have b := GoodClock.tau_mono cξ hT.le h1 hle
    rw [abs_le]; constructor <;> linarith
  have hlip2 : ∀ σ σ', 0 ≤ σ → σ ≤ σ' → σ' ≤ T + ζ T → |τ2 σ' - τ2 σ| ≤ σ' - σ := by
    intro σ σ' h0 hle h1
    have a := GoodClock.tau_lip cζ hT.le h1 hle
    have b := GoodClock.tau_mono cζ hT.le h1 hle
    rw [abs_le]; constructor <;> linarith
  -- the two clock parametrizations
  obtain ⟨pξ, -⟩ := GoodClock.clock_param cξ hT
  obtain ⟨pζ, -⟩ := GoodClock.clock_param cζ hT
  have hc1 : 0 < (T + ξ T) / T := div_pos (by linarith) hT
  have hc2 : 0 < (T + ζ T) / T := div_pos (by linarith) hT
  have hσmem1 : ∀ s ∈ Icc (0:ℝ) T, 0 ≤ s * ((T + ξ T) / T) ∧ s * ((T + ξ T) / T) ≤ T + ξ T := by
    intro s hs
    refine ⟨mul_nonneg hs.1 hc1.le, ?_⟩
    calc s * ((T + ξ T) / T) ≤ T * ((T + ξ T) / T) := mul_le_mul_of_nonneg_right hs.2 hc1.le
      _ = T + ξ T := by field_simp
  have hσmem2 : ∀ s ∈ Icc (0:ℝ) T, 0 ≤ s * ((T + ζ T) / T) ∧ s * ((T + ζ T) / T) ≤ T + ζ T := by
    intro s hs
    refine ⟨mul_nonneg hs.1 hc2.le, ?_⟩
    calc s * ((T + ζ T) / T) ≤ T * ((T + ζ T) / T) := mul_le_mul_of_nonneg_right hs.2 hc2.le
      _ = T + ζ T := by field_simp
  have hdiff : ∀ s ∈ Icc (0:ℝ) T, |s * ((T + ξ T) / T) - s * ((T + ζ T) / T)| ≤ η := by
    intro s hs
    have : s * ((T + ξ T) / T) - s * ((T + ζ T) / T) = (s / T) * (ξ T - ζ T) := by
      field_simp; ring
    rw [this, abs_mul, abs_of_nonneg (div_nonneg hs.1 hT.le)]
    have : s / T ≤ 1 := (div_le_one hT).mpr hs.2
    calc s / T * |ξ T - ζ T| ≤ 1 * η :=
          mul_le_mul this hTT (abs_nonneg _) zero_le_one
      _ = η := one_mul η
  -- time coordinates are `h + 3η`-close
  have htime : ∀ s ∈ Icc (0:ℝ) T,
      |τ1 (s * ((T + ξ T) / T)) - τ2 (s * ((T + ζ T) / T))| ≤ h + 3 * η := by
    intro s hs
    set σ1 := s * ((T + ξ T) / T)
    set σ2 := s * ((T + ζ T) / T)
    obtain ⟨a1, b1⟩ := hσmem1 s hs
    obtain ⟨a2, b2⟩ := hσmem2 s hs
    have hd := hdiff s hs
    rcases le_total σ1 σ2 with hle | hle
    · have e1 := hcomp σ1 a1 b1 (le_trans hle b2)
      have e2 := hlip2 σ1 σ2 a1 hle b2
      have : σ2 - σ1 ≤ η := by rw [abs_sub_comm] at hd; exact le_trans (le_abs_self _) hd
      calc |τ1 σ1 - τ2 σ2| ≤ |τ1 σ1 - τ2 σ1| + |τ2 σ2 - τ2 σ1| := by
            rw [abs_sub_comm (τ2 σ2)]; exact abs_sub_le _ _ _
        _ ≤ h + 3 * η := by linarith
    · have e1 := hcomp σ2 a2 (le_trans hle b1) b2
      have e2 := hlip1 σ2 σ1 a2 hle b1
      have : σ1 - σ2 ≤ η := le_trans (le_abs_self _) hd
      calc |τ1 σ1 - τ2 σ2| ≤ |τ1 σ1 - τ1 σ2| + |τ1 σ2 - τ2 σ2| := abs_sub_le _ _ _
        _ ≤ h + 3 * η := by linarith
  have hle := dM1_le_of_param pξ pζ
  refine le_trans hle ?_
  rw [show 2 * h + 7 * η = (h + 4 * η) + (h + 3 * η) by ring,
    ENNReal.ofReal_add (by linarith) (by linarith)]
  apply add_le_add
  · unfold supDist
    refine iSup₂_le fun s hs => ENNReal.ofReal_le_ofReal ?_
    simp only [GoodClock.Pu]
    have a1 := mono_uP_add_tau ξ hT.le hξm hξ0 (hσmem1 s hs)
    have a2 := mono_uP_add_tau ζ hT.le hζm hζ0 (hσmem2 s hs)
    have a3 := htime s hs
    have a4 := hdiff s hs
    simp only [τ1, τ2] at a3
    rw [abs_le] at a3 a4 ⊢
    constructor <;> linarith [a3.1, a3.2, a4.1, a4.2]
  · unfold supDist
    refine iSup₂_le fun s hs => ENNReal.ofReal_le_ofReal ?_
    simp only [GoodClock.Pt]
    exact htime s hs

end ReflectedRWLDP.SamplePath

end Sec_MonoApprox

section Sec_JumpSum

open Set Filter Topology
open scoped ENNReal

namespace ReflectedRWLDP.SamplePath

variable {T : ℝ}

/-- Concavity of `x ↦ x^α` (`0 < α ≤ 1`) for countable sums in `[0,∞]`. -/
lemma tsum_rpow_le {ι : Type*} (g : ι → ℝ≥0∞) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    (∑' i, g i) ^ α ≤ ∑' i, g i ^ α := by
  classical
  set X := ∑' i, g i ^ α
  have hX : X = (X ^ α⁻¹) ^ α := (ENNReal.rpow_inv_rpow hα0.ne' X).symm
  rw [hX]
  apply ENNReal.rpow_le_rpow _ hα0.le
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  have key : (∑ i ∈ s, g i) ^ α ≤ X := by
    have h1 : (∑ i ∈ s, g i) ^ α ≤ ∑ i ∈ s, g i ^ α := by
      induction s using Finset.induction_on with
      | empty => simp [ENNReal.zero_rpow_of_pos hα0]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact le_trans (ENNReal.rpow_add_le_add_rpow _ _ hα0.le hα1) (add_le_add le_rfl ih)
    exact le_trans h1 (ENNReal.sum_le_tsum s)
  calc ∑ i ∈ s, g i = ((∑ i ∈ s, g i) ^ α) ^ α⁻¹ := by
        rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hα0.ne', ENNReal.rpow_one]
    _ ≤ X ^ α⁻¹ := ENNReal.rpow_le_rpow key (inv_nonneg.mpr hα0.le)

/-- The jump function in `[0,∞]`. -/
noncomputable def jumpE (ζ : DPath T) (s : ℝ) : ℝ≥0∞ := ENNReal.ofReal (jump ζ s)

lemma pureJump_indicator {ζ : DPath T} (hζ : IsNondecPureJump ζ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ENNReal.ofReal (ζ t) = ∑' s, (Icc 0 t).indicator (jumpE ζ) s := by
  rw [hζ.2.2 t ht]
  rw [show (∑' s : {s : ℝ // s ∈ Icc 0 t ∧ jump ζ s ≠ 0}, ENNReal.ofReal (jump ζ s)) =
      ∑' s : ({s : ℝ | s ∈ Icc 0 t ∧ jump ζ s ≠ 0} : Set ℝ), jumpE ζ s from rfl, tsum_subtype]
  congr 1
  funext s
  by_cases h1 : s ∈ Icc 0 t
  · by_cases h2 : jump ζ s = 0
    · rw [indicator_of_notMem (s := {s : ℝ | s ∈ Icc 0 t ∧ jump ζ s ≠ 0}) (fun h => h.2 h2),
        indicator_of_mem h1]
      simp [jumpE, h2]
    · rw [indicator_of_mem (s := {s : ℝ | s ∈ Icc 0 t ∧ jump ζ s ≠ 0}) ⟨h1, h2⟩,
        indicator_of_mem h1]
  · rw [indicator_of_notMem (s := {s : ℝ | s ∈ Icc 0 t ∧ jump ζ s ≠ 0}) (fun h => h1 h.1),
      indicator_of_notMem h1]

lemma pureJump_incr {ζ : DPath T} (hζ : IsNondecPureJump ζ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ T) :
    ENNReal.ofReal (ζ b - ζ a) = ∑' s, (Ioc a b).indicator (jumpE ζ) s := by
  have hza : 0 ≤ ζ a := le_trans hζ.2.1 (hζ.1 ⟨le_rfl, by linarith⟩ ⟨ha, by linarith⟩ ha)
  have e1 := pureJump_indicator hζ (t := b) ⟨by linarith, hb⟩
  have e2 := pureJump_indicator hζ (t := a) ⟨ha, by linarith⟩
  have hsplit : ∀ s, (Icc 0 b).indicator (jumpE ζ) s =
      (Icc 0 a).indicator (jumpE ζ) s + (Ioc a b).indicator (jumpE ζ) s := by
    intro s
    have hset : Icc 0 b = Icc 0 a ∪ Ioc a b := by
      ext x; simp only [mem_Icc, mem_union, mem_Ioc]
      constructor
      · intro h; by_cases hx : x ≤ a
        · exact Or.inl ⟨h.1, hx⟩
        · exact Or.inr ⟨lt_of_not_ge hx, h.2⟩
      · rintro (h | h)
        · exact ⟨h.1, by linarith [h.2]⟩
        · exact ⟨by linarith [h.1], h.2⟩
    have hdisj : Disjoint (Icc 0 a) (Ioc a b) := by
      rw [Set.disjoint_left]
      intro x h1 h2
      exact absurd h1.2 (not_le.mpr h2.1)
    rw [hset, indicator_union_of_disjoint hdisj]
  simp_rw [hsplit] at e1
  rw [ENNReal.tsum_add, ← e2] at e1
  rw [ENNReal.ofReal_sub _ hza, e1, ENNReal.add_sub_cancel_left ENNReal.ofReal_ne_top]

/-- Jumps of a nondecreasing path are nonnegative on `[0,T]`. -/
lemma jump_nonneg_of_mono {ζ : DPath T} (hm : MonotoneOn ζ (Icc 0 T)) (h0 : 0 ≤ ζ 0) {s : ℝ}
    (hs : s ∈ Icc 0 T) : 0 ≤ jump ζ s := by
  unfold jump
  rcases eq_or_lt_of_le hs.1 with h | h
  · subst h; simp [leftLim0, h0]
  · linarith [(leftLim0_mono_bounds ζ hm ⟨h, hs.2⟩).2.1]

lemma indicator_rpow {s : Set ℝ} {f : ℝ → ℝ≥0∞} {α : ℝ} (hα : 0 < α) (x : ℝ) :
    (s.indicator f x) ^ α = s.indicator (fun y => f y ^ α) x := by
  by_cases h : x ∈ s
  · rw [indicator_of_mem h, indicator_of_mem h]
  · rw [indicator_of_notMem h, indicator_of_notMem h, ENNReal.zero_rpow_of_pos hα]

/-- `H(s) = (ζ(s) − ζ(s−))^α` in `[0,∞]`. -/
noncomputable def jumpH (ζ : DPath T) (α : ℝ) (s : ℝ) : ℝ≥0∞ := jumpE ζ s ^ α

lemma split_Icc_Ioc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (f : ℝ → ℝ≥0∞) (s : ℝ) :
    (Icc 0 b).indicator f s = (Icc 0 a).indicator f s + (Ioc a b).indicator f s := by
  have hset : Icc 0 b = Icc 0 a ∪ Ioc a b := by
    ext x; simp only [mem_Icc, mem_union, mem_Ioc]
    constructor
    · intro h; by_cases hx : x ≤ a
      · exact Or.inl ⟨h.1, hx⟩
      · exact Or.inr ⟨lt_of_not_ge hx, h.2⟩
    · rintro (h | h)
      · exact ⟨h.1, by linarith [h.2]⟩
      · exact ⟨by linarith [h.1], h.2⟩
  have hdisj : Disjoint (Icc 0 a) (Ioc a b) := by
    rw [Set.disjoint_left]
    intro x h1 h2
    exact absurd h1.2 (not_le.mpr h2.1)
  rw [hset, indicator_union_of_disjoint hdisj]

lemma incr_rpow_le {ζ : DPath T} (hζ : IsNondecPureJump ζ) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    ENNReal.ofReal ((ζ b - ζ a) ^ α) ≤ ∑' s, (Ioc a b).indicator (jumpH ζ α) s := by
  rw [← ENNReal.ofReal_rpow_of_nonneg (by linarith [hζ.1 ⟨ha, by linarith⟩ ⟨by linarith, hb⟩ hab])
    hα0.le, pureJump_incr hζ ha hab hb]
  refine le_trans (tsum_rpow_le _ hα0 hα1) (le_of_eq ?_)
  congr 1; funext s; exact indicator_rpow hα0 s

lemma init_rpow_le {ζ : DPath T} (hζ : IsNondecPureJump ζ) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {b : ℝ} (hb : b ∈ Icc 0 T) :
    ENNReal.ofReal (ζ b ^ α) ≤ ∑' s, (Icc 0 b).indicator (jumpH ζ α) s := by
  have hzb : 0 ≤ ζ b := le_trans hζ.2.1 (hζ.1 ⟨le_rfl, le_trans hb.1 hb.2⟩ hb hb.1)
  rw [← ENNReal.ofReal_rpow_of_nonneg hzb hα0.le, pureJump_indicator hζ hb]
  refine le_trans (tsum_rpow_le _ hα0 hα1) (le_of_eq ?_)
  congr 1; funext s; exact indicator_rpow hα0 s

lemma tsum_Icc_jumpH_le {ζ : DPath T} (hζ : IsNondecPureJump ζ) {α : ℝ} (hα0 : 0 < α)
    {b : ℝ} (hb : b ≤ T) :
    ∑' s, (Icc 0 b).indicator (jumpH ζ α) s ≤ jumpPowSum ζ α := by
  unfold jumpPowSum
  refine le_trans ?_ (tsum_subtype ({t : ℝ | t ∈ Icc 0 T ∧ ζ t ≠ leftLim0 ζ t})
    (fun t => ENNReal.ofReal (jump ζ t ^ α))).ge
  apply ENNReal.tsum_le_tsum
  intro s
  by_cases h1 : s ∈ Icc 0 b
  · have hsT : s ∈ Icc 0 T := ⟨h1.1, le_trans h1.2 hb⟩
    rw [indicator_of_mem h1]
    have hj := jump_nonneg_of_mono hζ.1 hζ.2.1 hsT
    by_cases h2 : ζ s = leftLim0 ζ s
    · have : jump ζ s = 0 := by unfold jump; rw [h2, sub_self]
      simp [jumpH, jumpE, this, ENNReal.zero_rpow_of_pos hα0]
    · rw [indicator_of_mem (show s ∈ {t : ℝ | t ∈ Icc 0 T ∧ ζ t ≠ leftLim0 ζ t} from ⟨hsT, h2⟩)]
      simp only [jumpH, jumpE]
      rw [ENNReal.ofReal_rpow_of_nonneg hj hα0.le]
  · rw [indicator_of_notMem h1]; exact zero_le

/-- Cumulative form: the `α`-th powers of the grid increments up to `g k` are bounded by the
`α`-th powers of the jumps in `[0, g k]`. -/
lemma sum_grid_rpow_le_cum {ζ : DPath T} (hζ : IsNondecPureJump ζ) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) (g : ℕ → ℝ) (hgm : Monotone g) (hg : ∀ i, g i ∈ Icc 0 T) (k : ℕ) :
    ∑ i ∈ Finset.range k,
        ENNReal.ofReal ((ζ (g (i + 1)) - (if i = 0 then 0 else ζ (g i))) ^ α) ≤
      ∑' s, (Icc 0 (g k)).indicator (jumpH ζ α) s := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      rw [Finset.range_zero, Finset.sum_empty, zero_add, if_pos rfl, sub_zero]
      exact init_rpow_le hζ hα0 hα1 (hg 1)
    · rw [if_neg hk.ne']
      have hle : g k ≤ g (k + 1) := hgm (Nat.le_succ k)
      simp_rw [split_Icc_Ioc (hg k).1 hle]
      rw [ENNReal.tsum_add]
      exact add_le_add ih (incr_rpow_le hζ hα0 hα1 (hg k).1 hle (hg (k + 1)).2)

/-- The `α`-th powers of the increments over a grid are bounded by the sum of the `α`-th powers
of the jumps (`0 < α ≤ 1`). The first increment is taken from `ζ(0−) = 0`. -/
theorem sum_grid_rpow_le {ζ : DPath T} (hζ : IsNondecPureJump ζ) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) (g : ℕ → ℝ) (hgm : Monotone g) (hg : ∀ i, g i ∈ Icc 0 T) (k : ℕ) :
    ∑ i ∈ Finset.range k,
        ENNReal.ofReal ((ζ (g (i + 1)) - (if i = 0 then 0 else ζ (g i))) ^ α) ≤
      jumpPowSum ζ α :=
  le_trans (sum_grid_rpow_le_cum hζ hα0 hα1 g hgm hg k) (tsum_Icc_jumpH_le hζ hα0 (hg k).2)

/-- The last cell `(a, b]` split into `(a, b)` and the jump at `b`. -/
lemma last_split_rpow_le {ζ : DPath T} (hζ : IsNondecPureJump ζ) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T) :
    ENNReal.ofReal ((ζ b - ζ a - jump ζ b) ^ α) + ENNReal.ofReal (jump ζ b ^ α) ≤
      ∑' s, (Ioc a b).indicator (jumpH ζ α) s := by
  have hbpos : 0 < b := lt_of_le_of_lt ha hab
  have hsplit : ∀ (f : ℝ → ℝ≥0∞) (s : ℝ),
      (Ioc a b).indicator f s = (Ioo a b).indicator f s + ({b} : Set ℝ).indicator f s := by
    intro f s
    have hset : Ioc a b = Ioo a b ∪ {b} := (Ioo_union_right hab).symm
    have hdisj : Disjoint (Ioo a b) {b} := by
      rw [Set.disjoint_left]; intro x h1 h2; rw [mem_singleton_iff] at h2; subst h2
      exact lt_irrefl _ h1.2
    rw [hset, indicator_union_of_disjoint hdisj]
  have hsing : ∀ f : ℝ → ℝ≥0∞, ∑' s, ({b} : Set ℝ).indicator f s = f b := by
    intro f
    calc ∑' s, ({b} : Set ℝ).indicator f s = ∑' s, (if s = b then f b else 0) := by
          congr 1; funext s; by_cases hs : s = b <;> simp [hs]
      _ = f b := tsum_ite_eq b (fun _ => f b)
  have hjb : 0 ≤ jump ζ b := jump_nonneg_of_mono hζ.1 hζ.2.1 ⟨hbpos.le, hb⟩
  have hL : ζ a ≤ leftLim0 ζ b :=
    (leftLim0_mono_bounds ζ hζ.1 ⟨hbpos, hb⟩).1 a ⟨ha, hab⟩
  have hnn : 0 ≤ ζ b - ζ a - jump ζ b := by unfold jump; linarith
  have e1 := pureJump_incr hζ ha hab.le hb
  simp_rw [hsplit (jumpE ζ)] at e1
  rw [ENNReal.tsum_add, hsing] at e1
  have e2 : ENNReal.ofReal (ζ b - ζ a - jump ζ b) = ∑' s, (Ioo a b).indicator (jumpE ζ) s := by
    rw [ENNReal.ofReal_sub _ hjb, e1]
    exact ENNReal.add_sub_cancel_right (by simp [jumpE])
  simp_rw [hsplit (jumpH ζ α)]
  rw [ENNReal.tsum_add, hsing]
  apply add_le_add
  · rw [← ENNReal.ofReal_rpow_of_nonneg hnn hα0.le, e2]
    refine le_trans (tsum_rpow_le _ hα0 hα1) (le_of_eq ?_)
    congr 1; funext s; exact indicator_rpow hα0 s
  · simp only [jumpH, jumpE]
    rw [ENNReal.ofReal_rpow_of_nonneg hjb hα0.le]

end ReflectedRWLDP.SamplePath

end Sec_JumpSum

section Sec_ZbarLower

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace ReflectedRWLDP.SamplePath

/-! ### Renewal counts -/

lemma NcountNat_zero (x : ℕ → ℝ) : NcountNat x 0 = 0 :=
  Nat.le_zero.mp (le_of_retTime_le x _ 0 (Ncount_mem x 0))

lemma NcountNat_mono (x : ℕ → ℝ) {m m' : ℕ} (h : m ≤ m') : NcountNat x m ≤ NcountNat x m' :=
  le_csSup (Nset_bdd x m') (le_trans (Ncount_mem x m) (by exact_mod_cast h))

lemma sumW_ne_top (x : ℕ → ℝ) (p : ℝ) (m : ℕ) :
    ∑ j ∈ Finset.Icc 1 (NcountNat x m), W x p j ≠ ⊤ := by
  rw [sum_W_N]
  exact ENNReal.sum_ne_top.mpr (fun _ _ => ENNReal.ofReal_ne_top)

/-- Telescoping of the blocks `∑_{j=N_l+1}^{N_{l+1}} W_j` along a nondecreasing sequence of
times `m_0 = 0 ≤ m_1 ≤ ⋯`. -/
lemma sum_blocks (x : ℕ → ℝ) (p : ℝ) (m : ℕ → ℕ) (hm0 : m 0 = 0) (hmono : Monotone m) (i : ℕ) :
    ∑ l ∈ Finset.range i,
        (∑ j ∈ Finset.Ioc (NcountNat x (m l)) (NcountNat x (m (l + 1))), W x p j).toReal =
      (∑ j ∈ Finset.Icc 1 (NcountNat x (m i)), W x p j).toReal := by
  induction i with
  | zero => simp [hm0, NcountNat_zero]
  | succ i ih =>
    rw [Finset.sum_range_succ, ih]
    have hle : NcountNat x (m i) ≤ NcountNat x (m (i + 1)) :=
      NcountNat_mono x (hmono (Nat.le_succ i))
    have hsplit : Finset.Icc 1 (NcountNat x (m (i + 1))) =
        Finset.Icc 1 (NcountNat x (m i)) ∪ Finset.Ioc (NcountNat x (m i)) (NcountNat x (m (i + 1))) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Icc 1 (NcountNat x (m i)))
        (Finset.Ioc (NcountNat x (m i)) (NcountNat x (m (i + 1)))) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
    have hfin := sumW_ne_top x p (m (i + 1))
    rw [hsplit, Finset.sum_union hdisj] at hfin ⊢
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mp hfin).1 (ENNReal.add_ne_top.mp hfin).2]

/-! ### `Z̄_n` as a nondecreasing path -/

variable {Ω : Type*} [MeasurableSpace Ω]

lemma Zbar_apply (U : ℕ → Ω → ℝ) (p : ℝ) (n : ℕ) (ω : Ω) (t : ℝ) :
    (Zbar U p n ω : ℝ → ℝ) t = (n : ℝ)⁻¹ *
      (∑ j ∈ Finset.Icc 1 (NcountNat (chain U ω) ⌊(n : ℝ) * clamp01 t⌋₊),
        W (chain U ω) p j).toReal := rfl

lemma Zbar_monotoneOn (U : ℕ → Ω → ℝ) (p : ℝ) (n : ℕ) (ω : Ω) :
    MonotoneOn (Zbar U p n ω : ℝ → ℝ) (Icc 0 1) := by
  apply stepPath_monotoneOn
  intro a b hab _
  have hxnn := chain_nonneg U ω
  rw [sum_W_N_toReal _ p hxnn, sum_W_N_toReal _ p hxnn]
  exact mul_le_mul_of_nonneg_left (sum_rpow_mono hxnn p (lastZero_mono _ rfl hab))
    (by positivity)

lemma Zbar_nonneg (U : ℕ → Ω → ℝ) (p : ℝ) (n : ℕ) (ω : Ω) (t : ℝ) :
    0 ≤ (Zbar U p n ω : ℝ → ℝ) t :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) ENNReal.toReal_nonneg

/-! ### Grid comparison -/

/-- The uniform grid point `i/k`. -/
noncomputable def gridPt (k i : ℕ) : ℝ := (i : ℝ) / k

lemma gridPt_mem {k i : ℕ} (hk : 1 ≤ k) (hi : i ≤ k) : gridPt k i ∈ Icc (0:ℝ) 1 := by
  have hkpos : (0:ℝ) < k := by exact_mod_cast hk
  exact ⟨by unfold gridPt; positivity, by
    unfold gridPt; rw [div_le_one hkpos]; exact_mod_cast hi⟩

/-- The increments of a path over the uniform grid, the first one taken from `0`. -/
noncomputable def gridIncr (ξ : ℝ → ℝ) (k l : ℕ) : ℝ :=
  ξ (gridPt k (l + 1)) - (if l = 0 then 0 else ξ (gridPt k l))

lemma sum_gridIncr (ξ : ℝ → ℝ) (k : ℕ) {i : ℕ} (hi : 1 ≤ i) :
    ∑ l ∈ Finset.range i, gridIncr ξ k l = ξ (gridPt k i) := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [Finset.sum_range_succ]
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0; simp [gridIncr]
    · rw [ih hpos]; unfold gridIncr; rw [if_neg hpos.ne']; ring

/-- The `l`-th block of `Z̄_n` over the uniform grid (`l = 0, …, k-1`). -/
noncomputable def zblock (U : ℕ → Ω → ℝ) (p : ℝ) (n k : ℕ) (ω : Ω) (l : ℕ) : ℝ :=
  (n : ℝ)⁻¹ * (∑ j ∈ Finset.Ioc (NcountNat (chain U ω) ⌊(n : ℝ) * gridPt k l⌋₊)
      (NcountNat (chain U ω) ⌊(n : ℝ) * gridPt k (l + 1)⌋₊), W (chain U ω) p j).toReal

lemma sum_zblock (U : ℕ → Ω → ℝ) (p : ℝ) (n k : ℕ) (ω : Ω) {i : ℕ} (hk : 1 ≤ k) (hi : i ≤ k) :
    ∑ l ∈ Finset.range i, zblock U p n k ω l = (Zbar U p n ω : ℝ → ℝ) (gridPt k i) := by
  rw [Zbar_apply, clamp01_of_mem (gridPt_mem hk hi)]
  unfold zblock
  rw [← Finset.mul_sum]
  congr 1
  have hkpos : (0:ℝ) < k := by exact_mod_cast hk
  exact sum_blocks (chain U ω) p (fun l => ⌊(n : ℝ) * gridPt k l⌋₊) (by simp [gridPt])
    (fun a b hab => Nat.floor_le_floor (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (by exact_mod_cast hab) hkpos.le) (Nat.cast_nonneg n))) i

/-- If the blocks of `Z̄_n` are within `η/k` of the grid increments of a nondecreasing path `ξ`,
then `d_{M₁′}(ξ, Z̄_n) ≤ 2/k + 7η`. -/
theorem dM1_Zbar_le (U : ℕ → Ω → ℝ) (p : ℝ) (n k : ℕ) (ω : Ω) (hk : 1 ≤ k) (ξ : DPath 1)
    (hξm : MonotoneOn ξ (Icc 0 1)) (hξ0 : 0 ≤ ξ 0) {η : ℝ} (hη : 0 ≤ η)
    (hclose : ∀ l < k, |gridIncr ξ k l - zblock U p n k ω l| ≤ η / k) :
    dM1 ξ (Zbar U p n ω) ≤ ENNReal.ofReal (2 * (1 / k) + 7 * η) := by
  have hkpos : (0:ℝ) < k := by exact_mod_cast hk
  have hgrid : ∀ i, 1 ≤ i → i ≤ k →
      |ξ (gridPt k i) - (Zbar U p n ω : ℝ → ℝ) (gridPt k i)| ≤ η := by
    intro i hi1 hik
    rw [← sum_gridIncr ξ k hi1, ← sum_zblock U p n k ω hk hik, ← Finset.sum_sub_distrib]
    calc |∑ l ∈ Finset.range i, (gridIncr ξ k l - zblock U p n k ω l)|
        ≤ ∑ l ∈ Finset.range i, |gridIncr ξ k l - zblock U p n k ω l| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ l ∈ Finset.range i, η / k :=
          Finset.sum_le_sum fun l hl => hclose l (by simp at hl; omega)
      _ = i * (η / k) := by simp
      _ ≤ k * (η / k) := mul_le_mul_of_nonneg_right (by exact_mod_cast hik) (by positivity)
      _ = η := by field_simp
  apply dM1_le_of_approx_grid ξ (Zbar U p n ω) one_pos hξm (Zbar_monotoneOn U p n ω) hξ0
    (Zbar_nonneg U p n ω 0) (by positivity) hη
  · have := hgrid k hk le_rfl
    rwa [show gridPt k k = 1 by unfold gridPt; field_simp] at this
  · intro t ht
    set i := max 1 ⌈(k : ℝ) * t⌉₊
    have hceil_le : ⌈(k : ℝ) * t⌉₊ ≤ k := by
      apply Nat.ceil_le.mpr
      calc (k : ℝ) * t ≤ k * 1 := mul_le_mul_of_nonneg_left ht.2 hkpos.le
        _ = k := mul_one _
    have hik : i ≤ k := max_le hk hceil_le
    have hi1 : 1 ≤ i := le_max_left _ _
    refine ⟨gridPt k i, ⟨?_, (gridPt_mem hk hik).2⟩, ?_, hgrid i hi1 hik⟩
    · unfold gridPt
      rw [le_div_iff₀ hkpos]
      calc t * k = k * t := mul_comm _ _
        _ ≤ ⌈(k : ℝ) * t⌉₊ := Nat.le_ceil _
        _ ≤ i := by exact_mod_cast le_max_right _ _
    · unfold gridPt
      rw [div_le_iff₀ hkpos]
      rcases Nat.eq_zero_or_pos ⌈(k : ℝ) * t⌉₊ with h0 | hpos
      · have : i = 1 := by simp [i, h0]
        rw [this]
        have : (0:ℝ) ≤ t * k := mul_nonneg ht.1 hkpos.le
        field_simp
        push_cast
        linarith
      · have : i = ⌈(k : ℝ) * t⌉₊ := max_eq_right hpos
        rw [this]
        have := Nat.ceil_lt_add_one (mul_nonneg hkpos.le ht.1)
        field_simp
        linarith


/-! ### Jumps of a path of `𝔻^{(λ)}` -/

lemma jump_eq_of_lin {ξ ζ : DPath 1} {c : ℝ} (hξζ : ∀ t ∈ Icc (0:ℝ) 1, ξ t = c * t + ζ t)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : jump ξ t = jump ζ t := by
  unfold jump leftLim0
  rcases eq_or_lt_of_le ht.1 with h0 | hpos
  · subst h0
    rw [if_pos rfl, if_pos rfl, hξζ 0 ht]; ring
  rw [if_neg hpos.ne', if_neg hpos.ne']
  obtain ⟨l, hl⟩ := ζ.2.2.1 t ⟨hpos, ht.2⟩
  have hl' : Tendsto (ξ : ℝ → ℝ) (𝓝[<] t) (𝓝 (c * t + l)) := by
    have hc : Tendsto (fun s : ℝ => c * s) (𝓝[<] t) (𝓝 (c * t)) :=
      ((continuous_const.mul continuous_id).tendsto t).mono_left nhdsWithin_le_nhds
    refine (hc.add hl).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hpos] with s hs
    exact (hξζ s ⟨hs.1.le, by linarith [hs.2, ht.2]⟩).symm
  rw [leftLim_eq_of_tendsto hl', leftLim_eq_of_tendsto hl, hξζ t ht]
  ring

lemma jumpPowSum_congr {T : ℝ} {ξ ζ : DPath T} (h : ∀ t ∈ Icc (0:ℝ) T, jump ξ t = jump ζ t)
    (α : ℝ) : jumpPowSum ξ α = jumpPowSum ζ α := by
  unfold jumpPowSum
  refine (tsum_subtype ({t : ℝ | t ∈ Icc 0 T ∧ ξ t ≠ leftLim0 ξ t})
    (fun t => ENNReal.ofReal (jump ξ t ^ α))).trans
    (Eq.trans ?_ (tsum_subtype ({t : ℝ | t ∈ Icc 0 T ∧ ζ t ≠ leftLim0 ζ t})
      (fun t => ENNReal.ofReal (jump ζ t ^ α))).symm)
  congr 1
  funext t
  by_cases ht : t ∈ Icc 0 T
  · have hj := h t ht
    have e1 : (ξ t ≠ leftLim0 ξ t) ↔ jump ξ t ≠ 0 := by unfold jump; rw [sub_ne_zero]
    have e2 : (ζ t ≠ leftLim0 ζ t) ↔ jump ζ t ≠ 0 := by unfold jump; rw [sub_ne_zero]
    by_cases hz : jump ξ t = 0
    · rw [indicator_of_notMem (s := {t : ℝ | t ∈ Icc 0 T ∧ ξ t ≠ leftLim0 ξ t})
          (fun hm => e1.mp hm.2 hz),
        indicator_of_notMem (s := {t : ℝ | t ∈ Icc 0 T ∧ ζ t ≠ leftLim0 ζ t})
          (fun hm => e2.mp hm.2 (hj ▸ hz))]
    · rw [indicator_of_mem (s := {t : ℝ | t ∈ Icc 0 T ∧ ξ t ≠ leftLim0 ξ t}) ⟨ht, e1.mpr hz⟩,
        indicator_of_mem (s := {t : ℝ | t ∈ Icc 0 T ∧ ζ t ≠ leftLim0 ζ t})
          ⟨ht, e2.mpr (hj ▸ hz)⟩, hj]
  · rw [indicator_of_notMem (s := {t : ℝ | t ∈ Icc 0 T ∧ ξ t ≠ leftLim0 ξ t}) (fun hm => ht hm.1),
      indicator_of_notMem (s := {t : ℝ | t ∈ Icc 0 T ∧ ζ t ≠ leftLim0 ζ t}) (fun hm => ht hm.1)]

/-! ### The lower bound of Lemma 3.7 -/

lemma lam_nonneg (P : Measure Ω) (U : ℕ → Ω → ℝ) (p : ℝ) : 0 ≤ lam P U p :=
  ENNReal.toReal_nonneg

/-- **Lemma 3.7, lower bound** (p. 15–16), from the finite-dimensional LDP of Lemma 3.3 on uniform
grids. -/
theorem zbar_lower_of {P : Measure Ω} {U : ℕ → Ω → ℝ} {p : ℝ} (h : Standing P U p)
    (h33 : ∀ (k : ℕ), 0 < k → ∀ (t : Fin (k + 1) → ℝ), t 0 = 0 → StrictMono t → t (Fin.last k) ≤ 1 →
      SatisfiesLDP P (blockVec U p t) edist (fun n => (n : ℝ) ^ alpha p) (rateBlock P U p t)) :
    ∀ G : Set (DPath 1), MFGLimit.LDP.IsOpenD dM1 G →
      -(((⨅ ξ ∈ G, rateY P U p ξ : ℝ≥0∞)) : EReal) ≤
        liminf (fun n : ℕ => speedLog ((n : ℝ) ^ alpha p) (P {ω | Zbar U p n ω ∈ G})) atTop := by
  have hα := alpha_pos' h.p_pos
  have hα1 : alpha p ≤ 1 := by
    unfold alpha; rw [div_le_one (by linarith [h.p_pos])]; linarith [h.p_pos]
  intro G hG
  apply neg_coe_iInf_le
  intro ξ hξG
  by_cases hD : ξ ∈ DLambda 1 (lam P U p)
  swap
  · have : rateY P U p ξ = ⊤ := by unfold rateY; rw [if_neg hD]
    rw [this]; simp
  have hrY : rateY P U p ξ = Bstar P U p 0 * jumpPowSum ξ (alpha p) := by
    unfold rateY; rw [if_pos hD]
  rw [hrY]
  obtain ⟨ζ, hζ, hξζ⟩ := hD
  set c := lam P U p
  have hc : 0 ≤ c := lam_nonneg P U p
  have hjeq : jumpPowSum ξ (alpha p) = jumpPowSum ζ (alpha p) :=
    jumpPowSum_congr (fun t ht => jump_eq_of_lin hξζ ht) _
  have hξm : MonotoneOn (ξ : ℝ → ℝ) (Icc 0 1) := by
    intro s hs t ht hst
    rw [hξζ s hs, hξζ t ht]
    have := hζ.1 hs ht hst
    nlinarith
  have hξ0 : 0 ≤ ξ 0 := by rw [hξζ 0 ⟨le_rfl, zero_le_one⟩]; linarith [hζ.2.1]
  -- the radius
  obtain ⟨ε, hε, hball⟩ := hG ξ hξG
  obtain ⟨r, -, hr0, hrε⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
  have hr : 0 < r := ENNReal.ofReal_pos.mp hr0
  set k : ℕ := ⌈9 / r⌉₊ + 1
  have hk : 1 ≤ k := Nat.le_add_left 1 _
  have hkpos : (0:ℝ) < k := by exact_mod_cast hk
  have h9 : 9 / (k : ℝ) < r := by
    rw [div_lt_iff₀ hkpos]
    have : 9 / r < k := by
      calc 9 / r ≤ ⌈9 / r⌉₊ := Nat.le_ceil _
        _ < k := by simp [k]
    rwa [div_lt_iff₀ hr, mul_comm] at this
  set η : ℝ := 1 / k
  have hη : 0 < η := by positivity
  -- the grid and the target vector
  set t : Fin (k + 1) → ℝ := fun i => gridPt k i
  have hincr_nn : ∀ l, l < k → 0 ≤ gridIncr ξ k l := by
    intro l hl
    unfold gridIncr
    split_ifs with h0
    · rw [sub_zero]
      exact le_trans hξ0 (hξm ⟨le_rfl, zero_le_one⟩ (gridPt_mem hk (by omega))
        (gridPt_mem hk (by omega)).1)
    · rw [sub_nonneg]
      apply hξm (gridPt_mem hk (by omega)) (gridPt_mem hk (by omega))
      unfold gridPt
      exact div_le_div_of_nonneg_right (by push_cast; linarith) hkpos.le
  set y : NonnegVec k := ⟨fun i => gridIncr ξ k i, fun i => hincr_nn i i.2⟩
  set box : Set (NonnegVec k) := {x | edist y x < ENNReal.ofReal (η / k)}
  have hbox : MFGLimit.LDP.IsOpenD edist box := by
    intro x hx
    refine ⟨ENNReal.ofReal (η / k) - edist y x, tsub_pos_of_lt hx, fun z hz => ?_⟩
    simp only [box, mem_setOf_eq] at hz ⊢
    calc edist y z ≤ edist y x + edist x z := edist_triangle _ _ _
      _ < ENNReal.ofReal (η / k) := lt_tsub_iff_left.mp hz
  have hyb : y ∈ box := by
    simp only [box, mem_setOf_eq, edist_self]
    exact ENNReal.ofReal_pos.mpr (by positivity)
  -- Lemma 3.3 on the uniform grid
  have hLDP := h33 k (by omega) t (by simp [t, gridPt])
    (fun i j hij => by
      simp only [t, gridPt]
      exact div_lt_div_of_pos_right (by exact_mod_cast hij) hkpos)
    (by simp [t, gridPt])
  have hlow := hLDP.1 box hbox
  -- the rate of the target vector
  have hrate : rateBlock P U p t y ≤ Bstar P U p 0 * jumpPowSum ζ (alpha p) := by
    have hdiff : ∀ i : Fin k, y.1 i - c * (t i.succ - t i.castSucc) =
        ζ (gridPt k (min ((i : ℕ) + 1) k)) -
          (if (i : ℕ) = 0 then 0 else ζ (gridPt k (min (i : ℕ) k))) := by
      intro i
      have hi := i.2
      rw [min_eq_left (by omega), min_eq_left (by omega)]
      simp only [y, t, Fin.val_succ, Fin.coe_castSucc, gridIncr]
      have m1 := gridPt_mem hk (show (i : ℕ) + 1 ≤ k by omega)
      have m0 := gridPt_mem hk (show (i : ℕ) ≤ k by omega)
      rw [hξζ _ m1]
      split_ifs with h0
      · rw [h0]; simp [gridPt]
      · rw [hξζ _ m0]; push_cast; ring
    unfold rateBlock
    rw [if_pos]
    · gcongr
      rw [Finset.sum_congr rfl (fun i _ => by rw [hdiff i])]
      rw [Fin.sum_univ_eq_sum_range (fun l => ENNReal.ofReal ((ζ (gridPt k (min (l + 1) k)) -
          (if l = 0 then 0 else ζ (gridPt k (min l k)))) ^ alpha p)) k]
      exact sum_grid_rpow_le hζ hα hα1 (fun l => gridPt k (min l k))
        (fun a b hab => by
          unfold gridPt
          exact div_le_div_of_nonneg_right (by exact_mod_cast min_le_min_right k hab) hkpos.le)
        (fun l => gridPt_mem hk (min_le_right _ _)) k
    · intro i
      have := hdiff i
      have hnn : 0 ≤ ζ (gridPt k (min ((i : ℕ) + 1) k)) -
          (if (i : ℕ) = 0 then 0 else ζ (gridPt k (min (i : ℕ) k))) := by
        split_ifs with h0
        · rw [sub_zero]
          exact le_trans hζ.2.1 (hζ.1 ⟨le_rfl, zero_le_one⟩ (gridPt_mem hk (min_le_right _ _))
            (gridPt_mem hk (min_le_right _ _)).1)
        · rw [sub_nonneg]
          apply hζ.1 (gridPt_mem hk (min_le_right _ _)) (gridPt_mem hk (min_le_right _ _))
          unfold gridPt
          exact div_le_div_of_nonneg_right (by exact_mod_cast min_le_min_right k (Nat.le_succ _))
            hkpos.le
      linarith
  -- the event inclusion
  have hincl : ∀ n ω, blockVec U p t n ω ∈ box → Zbar U p n ω ∈ G := by
    intro n ω hω
    apply hball
    simp only [mem_setOf_eq]
    have hclose : ∀ l < k, |gridIncr ξ k l - zblock U p n k ω l| ≤ η / k := by
      intro l hl
      have he : edist (y.1 ⟨l, hl⟩) ((blockVec U p t n ω).1 ⟨l, hl⟩) < ENNReal.ofReal (η / k) :=
        lt_of_le_of_lt (edist_le_pi_edist y.1 _ _) hω
      rw [edist_dist, Real.dist_eq, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at he
      have hb : (blockVec U p t n ω).1 ⟨l, hl⟩ = zblock U p n k ω l := by
        simp only [blockVec, zblock, Ncount, t, Fin.val_succ, Fin.coe_castSucc]
      rw [hb] at he
      exact he.le
    calc dM1 ξ (Zbar U p n ω) ≤ ENNReal.ofReal (2 * (1 / k) + 7 * η) :=
          dM1_Zbar_le U p n k ω hk ξ hξm hξ0 hη.le hclose
      _ ≤ ENNReal.ofReal r := by
          apply ENNReal.ofReal_le_ofReal
          have : 2 * (1 / (k : ℝ)) + 7 * η = 9 / k := by simp only [η]; ring
          linarith
      _ < ε := hrε
  calc -((Bstar P U p 0 * jumpPowSum ξ (alpha p) : ℝ≥0∞) : EReal)
      ≤ -((rateBlock P U p t y : ℝ≥0∞) : EReal) := by
        rw [EReal.neg_le_neg_iff, hjeq]
        exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr hrate
    _ ≤ -(((⨅ x ∈ box, rateBlock P U p t x : ℝ≥0∞)) : EReal) := by
        rw [EReal.neg_le_neg_iff]
        exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr (iInf₂_le y hyb)
    _ ≤ liminf (fun n : ℕ => speedLog ((n : ℝ) ^ alpha p) (P {ω | blockVec U p t n ω ∈ box}))
          atTop := hlow
    _ ≤ liminf (fun n : ℕ => speedLog ((n : ℝ) ^ alpha p) (P {ω | Zbar U p n ω ∈ G})) atTop := by
        refine liminf_le_liminf ?_ (by isBoundedDefault) (by isBoundedDefault)
        filter_upwards [eventually_ge_atTop 1] with n hn
        exact speedLog_mono (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _)
          (measure_mono fun ω hω => hincl n ω hω)

end ReflectedRWLDP.SamplePath

end Sec_ZbarLower

section Sec_Lemma33

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace ReflectedRWLDP.SamplePath

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The `i`-th block sum `∑_{j=N(nt_{i})+1}^{N(nt_{i+1})} W_j` (in `[0,∞]`). -/
noncomputable def blockSum (U : ℕ → Ω → ℝ) (p : ℝ) {k : ℕ} (t : Fin (k + 1) → ℝ) (n : ℕ)
    (ω : Ω) (i : Fin k) : ℝ≥0∞ :=
  ∑ j ∈ Finset.Ioc (Ncount (chain U ω) (n * t i.castSucc)) (Ncount (chain U ω) (n * t i.succ)),
    W (chain U ω) p j

lemma blockVec_apply (U : ℕ → Ω → ℝ) (p : ℝ) {k : ℕ} (t : Fin (k + 1) → ℝ) (n : ℕ) (ω : Ω)
    (i : Fin k) : (blockVec U p t n ω).1 i = (n : ℝ)⁻¹ * (blockSum U p t n ω i).toReal := rfl

lemma blockSum_ne_top (U : ℕ → Ω → ℝ) (p : ℝ) {k : ℕ} (t : Fin (k + 1) → ℝ) (n : ℕ) (ω : Ω)
    (i : Fin k) : blockSum U p t n ω i ≠ ⊤ := by
  unfold blockSum Ncount
  set a := NcountNat (chain U ω) ⌊(n : ℝ) * t i.castSucc⌋₊
  set b := NcountNat (chain U ω) ⌊(n : ℝ) * t i.succ⌋₊
  have hsub : Finset.Ioc a b ⊆ Finset.Icc 1 b := by
    intro j hj; simp only [Finset.mem_Ioc, Finset.mem_Icc] at hj ⊢; omega
  exact ne_top_of_le_ne_top (sumW_ne_top (chain U ω) p _)
    (Finset.sum_le_sum_of_subset hsub)

lemma ofReal_le_blockSum_iff (U : ℕ → Ω → ℝ) (p : ℝ) {k : ℕ} (t : Fin (k + 1) → ℝ) {n : ℕ}
    (hn : 1 ≤ n) (ω : Ω) (i : Fin k) (a : ℝ) :
    ENNReal.ofReal (n * a) ≤ blockSum U p t n ω i ↔ a ≤ (blockVec U p t n ω).1 i := by
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn
  rw [blockVec_apply]
  rcases le_or_gt a 0 with ha | ha
  · have h1 : ENNReal.ofReal (n * a) = 0 := ENNReal.ofReal_of_nonpos (by nlinarith)
    rw [h1]
    exact ⟨fun _ => le_trans ha (mul_nonneg (inv_nonneg.mpr hnpos.le) ENNReal.toReal_nonneg),
      fun _ => zero_le⟩
  · rw [ENNReal.ofReal_le_iff_le_toReal (blockSum_ne_top U p t n ω i), le_inv_mul_iff₀ hnpos]

lemma blockSum_le_of_lt (U : ℕ → Ω → ℝ) (p : ℝ) {k : ℕ} (t : Fin (k + 1) → ℝ) {n : ℕ}
    (hn : 1 ≤ n) (ω : Ω) (i : Fin k) {b : ℝ} (h : (blockVec U p t n ω).1 i < b) :
    blockSum U p t n ω i ≤ ENNReal.ofReal (n * b) := by
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn
  rw [blockVec_apply, inv_mul_lt_iff₀ hnpos] at h
  rw [← ENNReal.ofReal_toReal (blockSum_ne_top U p t n ω i)]
  exact ENNReal.ofReal_le_ofReal h.le

lemma blockSum_lt_of_lt (U : ℕ → Ω → ℝ) (p : ℝ) {k : ℕ} (t : Fin (k + 1) → ℝ) {n : ℕ}
    (hn : 1 ≤ n) (ω : Ω) (i : Fin k) {b : ℝ} (h : (blockVec U p t n ω).1 i < b) :
    blockSum U p t n ω i < ENNReal.ofReal (n * b) := by
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn
  rw [blockVec_apply, inv_mul_lt_iff₀ hnpos] at h
  rw [← ENNReal.ofReal_toReal (blockSum_ne_top U p t n ω i)]
  exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ENNReal.toReal_nonneg h)).mpr h

/-- The exponent `B*₀ ∑_i ((a_i − λΔt_i)_+)^α` of Lemma 3.2. -/
noncomputable def rate32 (P : Measure Ω) (U : ℕ → Ω → ℝ) (p : ℝ) {k : ℕ} (t : Fin (k + 1) → ℝ)
    (a : Fin k → ℝ) : ℝ≥0∞ :=
  Bstar P U p 0 * ∑ i : Fin k,
    ENNReal.ofReal ((max (a i - lam P U p * (t i.succ - t i.castSucc)) 0) ^ alpha p)

lemma rate32_toReal (P : Measure Ω) (U : ℕ → Ω → ℝ) (p : ℝ) {k : ℕ} (t : Fin (k + 1) → ℝ)
    (a : Fin k → ℝ) :
    (rate32 P U p t a).toReal = (Bstar P U p 0).toReal * ∑ i : Fin k,
      (max (a i - lam P U p * (t i.succ - t i.castSucc)) 0) ^ alpha p := by
  unfold rate32
  rw [ENNReal.toReal_mul, ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)]
  congr 1
  exact Finset.sum_congr rfl fun i _ =>
    ENNReal.toReal_ofReal (Real.rpow_nonneg (le_max_right _ _) _)

lemma rate32_ne_top (P : Measure Ω) (U : ℕ → Ω → ℝ) (p : ℝ) {k : ℕ} (t : Fin (k + 1) → ℝ)
    (hBt : Bstar P U p 0 < ⊤) (a : Fin k → ℝ) : rate32 P U p t a ≠ ⊤ :=
  ENNReal.mul_ne_top hBt.ne (ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.ofReal_ne_top)

lemma rateBlock_eq_rate32 (P : Measure Ω) (U : ℕ → Ω → ℝ) (p : ℝ) {k : ℕ} (t : Fin (k + 1) → ℝ)
    (x : NonnegVec k) (hx : ∀ i : Fin k, lam P U p * (t i.succ - t i.castSucc) ≤ x.1 i) :
    rateBlock P U p t x = rate32 P U p t x.1 := by
  unfold rateBlock rate32
  rw [if_pos hx]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [max_eq_left (by linarith [hx i])]

lemma rate32_le_rateBlock (P : Measure Ω) (U : ℕ → Ω → ℝ) (p : ℝ) {k : ℕ}
    (t : Fin (k + 1) → ℝ) (x : NonnegVec k) : rate32 P U p t x.1 ≤ rateBlock P U p t x := by
  by_cases hx : ∀ i : Fin k, lam P U p * (t i.succ - t i.castSucc) ≤ x.1 i
  · rw [rateBlock_eq_rate32 P U p t x hx]
  · unfold rateBlock; rw [if_neg hx]; exact le_top

/-- Coordinates of a point in an `edist`-ball of `ℝ^k_+`. -/
lemma coord_lt_of_edist_lt {k : ℕ} {x y : NonnegVec k} {r : ℝ} (h : edist x y < ENNReal.ofReal r)
    (i : Fin k) : |x.1 i - y.1 i| < r := by
  have he : edist (x.1 i) (y.1 i) < ENNReal.ofReal r :=
    lt_of_le_of_lt (edist_le_pi_edist x.1 y.1 i) h
  rw [edist_dist, Real.dist_eq] at he
  have hr : 0 < r := by
    by_contra hr; push Not at hr
    rw [ENNReal.ofReal_of_nonpos hr] at he; exact absurd he (not_lt.mpr zero_le)
  exact (ENNReal.ofReal_lt_ofReal_iff hr).mp he

lemma edist_le_of_coord_le {k : ℕ} {x y : NonnegVec k} {r : ℝ}
    (h : ∀ i : Fin k, |x.1 i - y.1 i| ≤ r) : edist x y ≤ ENNReal.ofReal r := by
  show edist x.1 y.1 ≤ _
  refine edist_pi_le_iff.mpr fun i => ?_
  rw [edist_dist, Real.dist_eq]
  exact ENNReal.ofReal_le_ofReal (h i)


/-- The events `{∀ i, n a_i ≤ ∑ blocks}` of Lemma 3.2. -/
def ev32 (U : ℕ → Ω → ℝ) (p : ℝ) {k : ℕ} (t : Fin (k + 1) → ℝ) (n : ℕ) (a : Fin k → ℝ) :
    Set Ω :=
  {ω | ∀ i : Fin k, ENNReal.ofReal (n * a i) ≤ blockSum U p t n ω i}

/-- **Lemma 3.3, lower bound**, from (3.2)–(3.3) of Lemma 3.2 (proof on pp. 12–13). -/
theorem lemma33_lower {P : Measure Ω} {U : ℕ → Ω → ℝ} {p : ℝ} (h : Standing P U p) {k : ℕ}
    (hk : 0 < k) (t : Fin (k + 1) → ℝ)
    (h32 : ∀ a : Fin k → ℝ,
      limsup (fun n : ℕ => speedLog ((n : ℝ) ^ alpha p) (P (ev32 U p t n a))) atTop ≤
          -((rate32 P U p t a : ℝ≥0∞) : EReal) ∧
        -((rate32 P U p t a : ℝ≥0∞) : EReal) ≤
          liminf (fun n : ℕ => speedLog ((n : ℝ) ^ alpha p) (P (ev32 U p t n a))) atTop)
    (hB0 : 0 < Bstar P U p 0) (hBt : Bstar P U p 0 < ⊤) :
    ∀ O : Set (NonnegVec k), MFGLimit.LDP.IsOpenD edist O →
      -(((⨅ x ∈ O, rateBlock P U p t x : ℝ≥0∞)) : EReal) ≤
        liminf (fun n : ℕ => speedLog ((n : ℝ) ^ alpha p)
          (P {ω | blockVec U p t n ω ∈ O})) atTop := by
  haveI := h.isProbability
  have hα := alpha_pos' h.p_pos
  have hs : Tendsto (fun n : ℕ => (n : ℝ) ^ alpha p) atTop atTop :=
    (tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop
  intro O hO
  apply neg_coe_iInf_le
  intro x hxO
  set c := lam P U p
  by_cases hreg : ∀ i : Fin k, c * (t i.succ - t i.castSucc) ≤ x.1 i
  swap
  · have : rateBlock P U p t x = ⊤ := by unfold rateBlock; rw [if_neg hreg]
    rw [this]; simp
  rw [rateBlock_eq_rate32 P U p t x hreg]
  obtain ⟨ε, hε, hball⟩ := hO x hxO
  obtain ⟨r, -, hr0, hrε⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
  have hr : 0 < r := ENNReal.ofReal_pos.mp hr0
  set η := r / 2
  have hη : 0 < η := by positivity
  set A := -(rate32 P U p t x.1).toReal
  set xl : Fin k → Fin k → ℝ := fun l => Function.update x.1 l (x.1 l + η)
  have hBr : 0 < (Bstar P U p 0).toReal := ENNReal.toReal_pos hB0.ne' hBt.ne
  have hgap : ∀ l, (rate32 P U p t x.1).toReal < (rate32 P U p t (xl l)).toReal := by
    intro l
    rw [rate32_toReal, rate32_toReal]
    apply mul_lt_mul_of_pos_left _ hBr
    apply Finset.sum_lt_sum
    · intro i _
      by_cases hil : i = l
      · subst hil
        simp only [xl, Function.update_self]
        exact Real.rpow_le_rpow (le_max_right _ _) (max_le_max (by linarith) le_rfl) hα.le
      · simp only [xl, Function.update_of_ne hil]; exact le_rfl
    · refine ⟨l, Finset.mem_univ _, ?_⟩
      simp only [xl, Function.update_self]
      have h1 := hreg l
      rw [max_eq_left (by linarith), max_eq_left (by linarith)]
      exact Real.rpow_lt_rpow (by linarith) (by linarith) hα
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  set dmin := (Finset.univ : Finset (Fin k)).inf' hne
    (fun l => (rate32 P U p t (xl l)).toReal - (rate32 P U p t x.1).toReal)
  have hdmin : 0 < dmin := by
    rw [Finset.lt_inf'_iff]
    intro l _; linarith [hgap l]
  have hdl : ∀ l, A - dmin ≥ -(rate32 P U p t (xl l)).toReal := by
    intro l
    have : dmin ≤ (rate32 P U p t (xl l)).toReal - (rate32 P U p t x.1).toReal :=
      Finset.inf'_le _ (Finset.mem_univ l)
    simp only [A]; linarith
  have hconv : ∀ a : Fin k → ℝ, -((rate32 P U p t a : ℝ≥0∞) : EReal) =
      ((-(rate32 P U p t a).toReal : ℝ) : EReal) := by
    intro a
    rw [EReal.coe_neg, EReal.coe_ennreal_toReal (rate32_ne_top P U p t hBt a)]
  have ha : Tendsto (fun n : ℕ => speedLog ((n : ℝ) ^ alpha p) (P (ev32 U p t n x.1))) atTop
      (𝓝 (A : EReal)) := by
    obtain ⟨h1, h2⟩ := h32 x.1
    rw [hconv] at h1 h2
    exact tendsto_of_le_liminf_of_limsup_le h2 h1
  have hb : ∀ l ∈ (Finset.univ : Finset (Fin k)), ∀ᶠ n : ℕ in atTop,
      speedLog ((n : ℝ) ^ alpha p) (P (ev32 U p t n (xl l))) ≤ A - dmin / 2 := by
    intro l _
    have h1 := (h32 (xl l)).1
    rw [hconv] at h1
    have h2 : limsup (fun n : ℕ => speedLog ((n : ℝ) ^ alpha p) (P (ev32 U p t n (xl l)))) atTop
        < ((A - dmin / 2 : ℝ) : EReal) :=
      lt_of_le_of_lt h1 (EReal.coe_lt_coe_iff.mpr (by linarith [hdl l]))
    filter_upwards [eventually_lt_of_limsup_lt h2] with n hn using hn.le
  have hsum := speedLog_sum_le Finset.univ hs hb (C' := A - dmin / 4) (by linarith)
  refine le_trans (le_of_eq (hconv x.1)) ?_
  refine le_liminf_speedLog_of_diff' hs (fun n => measure_ne_top P _) (by linarith : A - dmin / 4 < A)
    ha hsum ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  calc P (ev32 U p t n x.1)
      ≤ P ({ω | blockVec U p t n ω ∈ O} ∪ ⋃ l, ev32 U p t n (xl l)) := by
        apply measure_mono
        intro ω hω
        by_cases hω' : ∃ l, ω ∈ ev32 U p t n (xl l)
        · right; exact mem_iUnion.mpr hω'
        left
        simp only [ev32, mem_setOf_eq] at hω hω'
        push Not at hω'
        apply hball
        simp only [mem_setOf_eq]
        have hcoord : ∀ i, |x.1 i - (blockVec U p t n ω).1 i| ≤ η := by
          intro i
          have hlo := (ofReal_le_blockSum_iff U p t hn ω i (x.1 i)).mp (hω i)
          obtain ⟨j, hj⟩ := hω' i
          by_cases hji : j = i
          · subst hji
            simp only [xl, Function.update_self] at hj
            have := (not_congr (ofReal_le_blockSum_iff U p t hn ω j _)).mp (not_le.mpr hj)
            push Not at this
            rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
          · simp only [xl, Function.update_of_ne hji] at hj
            exact absurd (hω j) (not_le.mpr hj)
        calc edist x (blockVec U p t n ω) ≤ ENNReal.ofReal η := edist_le_of_coord_le hcoord
          _ < ENNReal.ofReal r := (ENNReal.ofReal_lt_ofReal_iff hr).mpr (by simp only [η]; linarith)
          _ < ε := hrε
    _ ≤ P {ω | blockVec U p t n ω ∈ O} + P (⋃ l, ev32 U p t n (xl l)) := measure_union_le _ _
    _ ≤ P {ω | blockVec U p t n ω ∈ O} + ∑ l, P (ev32 U p t n (xl l)) :=
        add_le_add le_rfl (measure_iUnion_fintype_le P _)


/-- `{y : |y_i| ≤ M}` is sequentially compact in `ℝ^k_+` (Bolzano–Weierstrass). -/
lemma exists_subseq_of_bdd {k : ℕ} {M : ℝ} (u : ℕ → NonnegVec k) (hu : ∀ n i, (u n).1 i ≤ M) :
    ∃ x : NonnegVec k, (∀ i, x.1 i ≤ M) ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => edist (u (φ n)) x) atTop (𝓝 0) := by
  set S : Set (Fin k → ℝ) := Set.pi univ (fun _ => Icc 0 M)
  have hS : IsCompact S := isCompact_univ_pi fun _ => isCompact_Icc
  have hmem : ∀ n, (u n).1 ∈ S := fun n i _ => ⟨(u n).2 i, hu n i⟩
  obtain ⟨a, ha, φ, hφ, hlim⟩ := tendsto_subseq_of_bounded hS.isBounded hmem
  rw [hS.isClosed.closure_eq] at ha
  refine ⟨⟨a, fun i => (ha i (mem_univ i)).1⟩, fun i => (ha i (mem_univ i)).2, φ, hφ, ?_⟩
  have := (tendsto_iff_edist_tendsto_0.mp hlim)
  exact this

/-- **Lemma 3.3, upper bound**, from (3.2) of Lemma 3.2 (exponential tightness and the local
estimates) and the lower-tail estimate of the blocks (Case 2, via Result B.1). -/
theorem lemma33_upper {P : Measure Ω} {U : ℕ → Ω → ℝ} {p : ℝ} (h : Standing P U p) {k : ℕ}
    (t : Fin (k + 1) → ℝ) (ht : StrictMono t)
    (h32 : ∀ a : Fin k → ℝ,
      limsup (fun n : ℕ => speedLog ((n : ℝ) ^ alpha p) (P (ev32 U p t n a))) atTop ≤
          -((rate32 P U p t a : ℝ≥0∞) : EReal))
    (htail : ∀ i : Fin k, ∀ b : ℝ, b < lam P U p * (t i.succ - t i.castSucc) →
      limsup (fun n : ℕ => speedLog ((n : ℝ) ^ alpha p)
        (P {ω | blockSum U p t n ω i < ENNReal.ofReal (n * b)})) atTop = ⊥)
    (hB0 : 0 < Bstar P U p 0) (hBt : Bstar P U p 0 < ⊤) :
    ∀ F : Set (NonnegVec k), MFGLimit.LDP.IsClosedD edist F →
      limsup (fun n : ℕ => speedLog ((n : ℝ) ^ alpha p) (P {ω | blockVec U p t n ω ∈ F})) atTop ≤
        -(((⨅ x ∈ F, rateBlock P U p t x : ℝ≥0∞)) : EReal) := by
  haveI := h.isProbability
  have hα := alpha_pos' h.p_pos
  have hs : Tendsto (fun n : ℕ => (n : ℝ) ^ alpha p) atTop atTop :=
    (tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop
  have hs0 : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) ^ alpha p := hs.eventually_gt_atTop 0
  set c := lam P U p
  have hc : 0 ≤ c := lam_nonneg P U p
  have hΔ : ∀ i : Fin k, 0 ≤ t i.succ - t i.castSucc := fun i =>
    sub_nonneg.mpr (ht.monotone (Fin.castSucc_le_succ i))
  have hBr : 0 < (Bstar P U p 0).toReal := ENNReal.toReal_pos hB0.ne' hBt.ne
  intro F hF
  have hle0 : limsup (fun n : ℕ => speedLog ((n : ℝ) ^ alpha p)
      (P {ω | blockVec U p t n ω ∈ F})) atTop ≤ 0 := by
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards with n
    exact speedLog_le_zero (Real.rpow_nonneg (Nat.cast_nonneg n) _) prob_le_one
  apply le_neg_coe_of_forall hle0
  intro c0 hc0 hcL
  apply EReal.le_of_forall_lt_iff_le.mp
  intro z hz
  have hδ : 0 < z + c0 := by have := EReal.coe_lt_coe_iff.mp hz; linarith
  set δ := z + c0
  -- exponential tightness
  set Y := ((c0 + 1) / (Bstar P U p 0).toReal) ^ (alpha p)⁻¹
  have hY : 0 ≤ Y := Real.rpow_nonneg (by positivity) _
  set M := ∑ j : Fin k, c * (t j.succ - t j.castSucc) + Y + 1
  have hcΔM : ∀ i : Fin k, c * (t i.succ - t i.castSucc) + Y ≤ M := by
    intro i
    have := Finset.single_le_sum (f := fun j : Fin k => c * (t j.succ - t j.castSucc))
      (fun j _ => mul_nonneg hc (hΔ j)) (Finset.mem_univ i)
    simp only [M]; linarith
  set aM : Fin k → Fin k → ℝ := fun i => Function.update 0 i M
  have hrateM : ∀ i, c0 + 1 ≤ (rate32 P U p t (aM i)).toReal := by
    intro i
    rw [rate32_toReal]
    have hterm : Y ^ alpha p ≤ (max (aM i i - c * (t i.succ - t i.castSucc)) 0) ^ alpha p := by
      apply Real.rpow_le_rpow hY _ hα.le
      simp only [aM, Function.update_self]
      exact le_max_of_le_left (by linarith [hcΔM i])
    have hY' : Y ^ alpha p = (c0 + 1) / (Bstar P U p 0).toReal :=
      Real.rpow_inv_rpow (by positivity) hα.ne'
    have hsum := Finset.single_le_sum (f := fun j : Fin k =>
      (max (aM i j - c * (t j.succ - t j.castSucc)) 0) ^ alpha p)
      (fun j _ => Real.rpow_nonneg (le_max_right _ _) _) (Finset.mem_univ i)
    calc c0 + 1 = (Bstar P U p 0).toReal * Y ^ alpha p := by rw [hY']; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_trans hterm hsum) hBr.le
  have hconv : ∀ a : Fin k → ℝ, -((rate32 P U p t a : ℝ≥0∞) : EReal) =
      ((-(rate32 P U p t a).toReal : ℝ) : EReal) := by
    intro a
    rw [EReal.coe_neg, EReal.coe_ennreal_toReal (rate32_ne_top P U p t hBt a)]
  have htight : ∀ i ∈ (Finset.univ : Finset (Fin k)), ∀ᶠ n : ℕ in atTop,
      speedLog ((n : ℝ) ^ alpha p) (P (ev32 U p t n (aM i))) ≤ -c0 := by
    intro i _
    have h1 := h32 (aM i)
    rw [hconv] at h1
    have h2 : limsup (fun n : ℕ => speedLog ((n : ℝ) ^ alpha p) (P (ev32 U p t n (aM i)))) atTop
        < ((-c0 : ℝ) : EReal) :=
      lt_of_le_of_lt h1 (EReal.coe_lt_coe_iff.mpr (by linarith [hrateM i]))
    filter_upwards [eventually_lt_of_limsup_lt h2] with n hn using hn.le
  -- the compact part
  set K : Set (NonnegVec k) := F ∩ {x | ∀ i, x.1 i ≤ M}
  have hKc : IsCompact K := by
    apply IsSeqCompact.isCompact
    intro u hu
    obtain ⟨x, hxM, φ, hφ, hlim⟩ := exists_subseq_of_bdd u (fun n i => (hu n).2 i)
    refine ⟨x, ⟨?_, hxM⟩, φ, hφ, tendsto_iff_edist_tendsto_0.mpr hlim⟩
    by_contra hx
    obtain ⟨ε, hε, hball⟩ := hF x hx
    obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
    exact hball (show edist x (u (φ n)) < ε by rwa [edist_comm]) (hu (φ n)).1
  -- local estimates
  have hloc : ∀ x ∈ K, ∃ r : ℝ, 0 < r ∧ ∀ᶠ n : ℕ in atTop,
      speedLog ((n : ℝ) ^ alpha p) (P {ω | edist x (blockVec U p t n ω) < ENNReal.ofReal r}) ≤
        -c0 := by
    intro x hxK
    have hIx : ENNReal.ofReal c0 < rateBlock P U p t x :=
      lt_of_lt_of_le hcL (iInf₂_le x hxK.1)
    by_cases hreg : ∀ i : Fin k, c * (t i.succ - t i.castSucc) ≤ x.1 i
    · rw [rateBlock_eq_rate32 P U p t x hreg] at hIx
      have hI0 : c0 < (rate32 P U p t x.1).toReal :=
        (ENNReal.ofReal_lt_iff_lt_toReal hc0 (rate32_ne_top P U p t hBt _)).mp hIx
      set g : ℝ → ℝ := fun r => (Bstar P U p 0).toReal * ∑ i : Fin k,
        (max (x.1 i - r - c * (t i.succ - t i.castSucc)) 0) ^ alpha p
      have hg : ∀ r, g r = (rate32 P U p t (fun i => x.1 i - r)).toReal := fun r => by
        rw [rate32_toReal]
      have hgc : Continuous g := by
        apply continuous_const.mul
        apply continuous_finset_sum _ fun i _ => ?_
        exact (Real.continuous_rpow_const hα.le).comp
          (((continuous_const.sub continuous_id).sub continuous_const).max continuous_const)
      set c' := ((rate32 P U p t x.1).toReal + c0) / 2
      have hg0 : c' < g 0 := by rw [hg]; simp only [sub_zero, c']; linarith
      obtain ⟨r0, hr0, hr0b⟩ := Metric.eventually_nhds_iff.mp
        ((hgc.tendsto 0).eventually (lt_mem_nhds hg0))
      refine ⟨r0 / 2, by positivity, ?_⟩
      have hgr : c' < g (r0 / 2) := hr0b (by rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith)
      have h1 := h32 (fun i => x.1 i - r0 / 2)
      rw [hconv, ← hg] at h1
      have h2 : limsup (fun n : ℕ => speedLog ((n : ℝ) ^ alpha p)
          (P (ev32 U p t n (fun i => x.1 i - r0 / 2)))) atTop < ((-c0 : ℝ) : EReal) :=
        lt_of_le_of_lt h1 (EReal.coe_lt_coe_iff.mpr (by simp only [c'] at hgr; linarith))
      filter_upwards [eventually_lt_of_limsup_lt h2, eventually_ge_atTop 1, hs0] with n hn hn1 hsn
      refine le_trans (speedLog_mono hsn (measure_mono ?_)) hn.le
      intro ω hω
      simp only [mem_setOf_eq] at hω
      simp only [ev32, mem_setOf_eq]
      intro i
      rw [ofReal_le_blockSum_iff U p t hn1 ω i]
      have := coord_lt_of_edist_lt hω i
      rw [abs_lt] at this
      linarith
    · push Not at hreg
      obtain ⟨i, hi⟩ := hreg
      set b := (x.1 i + c * (t i.succ - t i.castSucc)) / 2
      refine ⟨c * (t i.succ - t i.castSucc) - b, by simp only [b]; linarith, ?_⟩
      have h1 := htail i b (by simp only [b]; linarith)
      have h2 : limsup (fun n : ℕ => speedLog ((n : ℝ) ^ alpha p)
          (P {ω | blockSum U p t n ω i < ENNReal.ofReal (n * b)})) atTop < ((-c0 : ℝ) : EReal) := by
        rw [h1]; exact EReal.bot_lt_coe _
      filter_upwards [eventually_lt_of_limsup_lt h2, eventually_ge_atTop 1, hs0] with n hn hn1 hsn
      refine le_trans (speedLog_mono hsn (measure_mono ?_)) hn.le
      intro ω hω
      simp only [mem_setOf_eq] at hω ⊢
      apply blockSum_lt_of_lt U p t hn1 ω i
      have := coord_lt_of_edist_lt hω i
      rw [abs_lt] at this
      simp only [b] at this ⊢
      linarith
  choose! r hr hrb using hloc
  obtain ⟨T, hTK, hcover⟩ := hKc.elim_nhds_subcover
    (fun x => EMetric.ball x (ENNReal.ofReal (r x)))
    (fun x hx => EMetric.ball_mem_nhds x (ENNReal.ofReal_pos.mpr (hr x hx)))
  have hA := speedLog_sum_le T hs (fun x hx => hrb x (hTK x hx)) (C' := -c0 + δ / 2)
    (by linarith)
  have hB := speedLog_sum_le Finset.univ hs htight (C' := -c0 + δ / 2) (by linarith)
  have hAB := speedLog_sum_le (Finset.univ : Finset (Fin 2)) hs
    (b := ![fun n : ℕ => ∑ x ∈ T, P {ω | edist x (blockVec U p t n ω) < ENNReal.ofReal (r x)},
      fun n : ℕ => ∑ i, P (ev32 U p t n (aM i))])
    (C := -c0 + δ / 2) (fun j _ => by
      fin_cases j
      · simpa using hA
      · simpa using hB) (C' := -c0 + δ) (by linarith)
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [hAB, eventually_ge_atTop 1, hs0] with n hn hn1 hsn
  refine le_trans (speedLog_mono hsn ?_) (le_trans hn (le_of_eq (by simp only [δ]; ring_nf)))
  rw [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  calc P {ω | blockVec U p t n ω ∈ F}
      ≤ P ((⋃ x ∈ T, {ω | edist x (blockVec U p t n ω) < ENNReal.ofReal (r x)}) ∪
          ⋃ i, ev32 U p t n (aM i)) := by
        apply measure_mono
        intro ω hω
        simp only [mem_setOf_eq] at hω
        by_cases hMω : ∀ i, (blockVec U p t n ω).1 i ≤ M
        · left
          have := hcover ⟨hω, hMω⟩
          simp only [mem_iUnion, EMetric.mem_ball] at this
          simp only [mem_iUnion, mem_setOf_eq]
          obtain ⟨x, hxT, hx⟩ := this
          exact ⟨x, hxT, by rwa [edist_comm]⟩
        · right
          push Not at hMω
          obtain ⟨i, hi⟩ := hMω
          simp only [mem_iUnion, ev32, mem_setOf_eq]
          refine ⟨i, fun j => ?_⟩
          by_cases hji : j = i
          · subst hji
            simp only [aM, Function.update_self]
            exact (ofReal_le_blockSum_iff U p t hn1 ω j M).mpr hi.le
          · simp only [aM, Function.update_of_ne hji, Pi.zero_apply, mul_zero,
              ENNReal.ofReal_zero]
            exact zero_le
    _ ≤ P (⋃ x ∈ T, {ω | edist x (blockVec U p t n ω) < ENNReal.ofReal (r x)}) +
          P (⋃ i, ev32 U p t n (aM i)) := measure_union_le _ _
    _ ≤ _ := add_le_add (measure_biUnion_finset_le _ _) (measure_iUnion_fintype_le P _)


lemma rate32_continuous (P : Measure Ω) (U : ℕ → Ω → ℝ) (p : ℝ) {k : ℕ} (t : Fin (k + 1) → ℝ)
    (hα : 0 < alpha p) (hBt : Bstar P U p 0 < ⊤) : Continuous (rate32 P U p t) := by
  unfold rate32
  apply (ENNReal.continuous_const_mul hBt.ne).comp
  apply continuous_finset_sum _ fun i _ => ?_
  exact ENNReal.continuous_ofReal.comp ((Real.continuous_rpow_const hα.le).comp
    (((continuous_apply i).sub continuous_const).max continuous_const))

lemma tendsto_val_of_edist {k : ℕ} {x : NonnegVec k} {u : ℕ → NonnegVec k}
    (hu : Tendsto (fun n => edist (u n) x) atTop (𝓝 0)) :
    Tendsto (fun n => (u n).1) atTop (𝓝 x.1) :=
  tendsto_iff_edist_tendsto_0.mpr hu

/-- `I_𝐭` of (3.7) is lower semicontinuous. -/
lemma rateBlock_lsc (P : Measure Ω) (U : ℕ → Ω → ℝ) (p : ℝ) {k : ℕ} (t : Fin (k + 1) → ℝ)
    (hα : 0 < alpha p) (hBt : Bstar P U p 0 < ⊤) (x : NonnegVec k) (u : ℕ → NonnegVec k)
    (hu : Tendsto (fun n => edist (u n) x) atTop (𝓝 0)) :
    rateBlock P U p t x ≤ liminf (fun n => rateBlock P U p t (u n)) atTop := by
  have hc := tendsto_val_of_edist hu
  by_cases hreg : ∀ i : Fin k, lam P U p * (t i.succ - t i.castSucc) ≤ x.1 i
  · rw [rateBlock_eq_rate32 P U p t x hreg,
      ← (((rate32_continuous P U p t hα hBt).tendsto x.1).comp hc).liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall fun n => rate32_le_rateBlock P U p t (u n))
  · push Not at hreg
    obtain ⟨i, hi⟩ := hreg
    have hev : ∀ᶠ n in atTop, (u n).1 i < lam P U p * (t i.succ - t i.castSucc) :=
      (((continuous_apply i).tendsto x.1).comp hc).eventually (gt_mem_nhds hi)
    have hev' : (fun n => rateBlock P U p t (u n)) =ᶠ[atTop] fun _ => ⊤ := by
      filter_upwards [hev] with n hn
      unfold rateBlock
      rw [if_neg (by push Not; exact ⟨i, hn⟩)]
    rw [liminf_congr hev', liminf_const]
    exact le_top

/-- `I_𝐭` of (3.7) is a good rate function (Lemma 3.3). -/
theorem rateBlock_good (P : Measure Ω) (U : ℕ → Ω → ℝ) (p : ℝ) {k : ℕ} (t : Fin (k + 1) → ℝ)
    (hα : 0 < alpha p) (hB0 : 0 < Bstar P U p 0) (hBt : Bstar P U p 0 < ⊤)
    (hc : 0 ≤ lam P U p) (hΔ : ∀ i : Fin k, 0 ≤ t i.succ - t i.castSucc) :
    MFGLimit.LDP.IsGoodRate edist (rateBlock P U p t) := by
  refine ⟨fun x u hu => rateBlock_lsc P U p t hα hBt x u hu, fun a u hu => ?_⟩
  have hBr : 0 < (Bstar P U p 0).toReal := ENNReal.toReal_pos hB0.ne' hBt.ne
  set c := lam P U p
  set Y := ((a : ℝ) / (Bstar P U p 0).toReal) ^ (alpha p)⁻¹
  have hY : 0 ≤ Y := Real.rpow_nonneg (by positivity) _
  set M := ∑ j : Fin k, c * (t j.succ - t j.castSucc) + Y + 1
  have hbd : ∀ n i, (u n).1 i ≤ M := by
    intro n i
    by_contra hgt
    push Not at hgt
    have hci := Finset.single_le_sum (f := fun j : Fin k => c * (t j.succ - t j.castSucc))
      (fun j _ => mul_nonneg hc (hΔ j)) (Finset.mem_univ i)
    have h1 : rate32 P U p t (u n).1 ≤ (a : ℝ≥0∞) :=
      (rate32_le_rateBlock P U p t (u n)).trans (hu n)
    have h2 : (rate32 P U p t (u n).1).toReal ≤ a := by
      have := ENNReal.toReal_mono ENNReal.coe_ne_top h1
      simpa using this
    rw [rate32_toReal] at h2
    have hterm : Y ^ alpha p < (max ((u n).1 i - c * (t i.succ - t i.castSucc)) 0) ^ alpha p := by
      apply Real.rpow_lt_rpow hY _ hα
      exact lt_max_of_lt_left (by simp only [M] at hgt; linarith)
    have hY' : Y ^ alpha p = (a : ℝ) / (Bstar P U p 0).toReal :=
      Real.rpow_inv_rpow (by positivity) hα.ne'
    have hsum := Finset.single_le_sum (f := fun j : Fin k =>
      (max ((u n).1 j - c * (t j.succ - t j.castSucc)) 0) ^ alpha p)
      (fun j _ => Real.rpow_nonneg (le_max_right _ _) _) (Finset.mem_univ i)
    have : (a : ℝ) < (Bstar P U p 0).toReal * ∑ j : Fin k,
        (max ((u n).1 j - c * (t j.succ - t j.castSucc)) 0) ^ alpha p := by
      calc (a : ℝ) = (Bstar P U p 0).toReal * Y ^ alpha p := by rw [hY']; field_simp
        _ < _ := mul_lt_mul_of_pos_left (lt_of_lt_of_le hterm hsum) hBr
    linarith
  obtain ⟨x, -, φ, hφ, hlim⟩ := exists_subseq_of_bdd u hbd
  refine ⟨x, ?_, φ, hφ, hlim⟩
  have := rateBlock_lsc P U p t hα hBt x (u ∘ φ) hlim
  refine this.trans ?_
  exact liminf_le_of_frequently_le' (Frequently.of_forall fun n => hu (φ n))

end ReflectedRWLDP.SamplePath

end Sec_Lemma33

section Sec_Closed37

open Set Filter Topology
open scoped ENNReal

namespace ReflectedRWLDP.SamplePath

variable {T : ℝ}

/-- Parametrizations realizing `d_{M₁′}(ξ, ζ) < δ`. -/
lemma exists_param_of_dM1_lt {ξ ζ : DPath T} {δ : ℝ} (h : dM1 ξ ζ < ENNReal.ofReal δ) :
    ∃ u t v r : ℝ → ℝ, IsParam ξ u t ∧ IsParam ζ v r ∧
      ∀ s ∈ Icc (0:ℝ) T, |u s - v s| < δ ∧ |t s - r s| < δ := by
  unfold dM1 at h
  simp only [iInf_lt_iff] at h
  obtain ⟨u, t, v, r, hp, hq, hlt⟩ := h
  refine ⟨u, t, v, r, hp, hq, fun s hs => ?_⟩
  have h1 : ENNReal.ofReal |u s - v s| ≤ supDist T u v :=
    le_iSup₂ (f := fun s (_ : s ∈ Icc (0:ℝ) T) => ENNReal.ofReal |u s - v s|) s hs
  have h2 : ENNReal.ofReal |t s - r s| ≤ supDist T t r :=
    le_iSup₂ (f := fun s (_ : s ∈ Icc (0:ℝ) T) => ENNReal.ofReal |t s - r s|) s hs
  have hδ : 0 < δ := by
    by_contra hδ; push Not at hδ
    rw [ENNReal.ofReal_of_nonpos hδ] at hlt; exact absurd hlt (not_lt.mpr zero_le)
  constructor
  · have := lt_of_le_of_lt (le_trans h1 le_self_add) hlt
    exact (ENNReal.ofReal_lt_ofReal_iff hδ).mp this
  · have := lt_of_le_of_lt (le_trans h2 le_add_self) hlt
    exact (ENNReal.ofReal_lt_ofReal_iff hδ).mp this

lemma IsParam.mem {ξ : DPath T} {u t : ℝ → ℝ} (hp : IsParam ξ u t) {s : ℝ} (hs : s ∈ Icc (0:ℝ) T) :
    (u s, t s) ∈ extGraph ξ := by
  rw [← hp.2.2.1]; exact ⟨s, hs, rfl⟩

lemma IsParam.surj {ξ : DPath T} {u t : ℝ → ℝ} (hp : IsParam ξ u t) {q : ℝ × ℝ}
    (hq : q ∈ extGraph ξ) : ∃ s ∈ Icc (0:ℝ) T, u s = q.1 ∧ t s = q.2 := by
  rw [← hp.2.2.1] at hq
  obtain ⟨s, hs, he⟩ := hq
  exact ⟨s, hs, by rw [← he], by rw [← he]⟩

lemma IsParam.t_mono {ξ : DPath T} {u t : ℝ → ℝ} (hp : IsParam ξ u t) {s₁ s₂ : ℝ}
    (h1 : s₁ ∈ Icc (0:ℝ) T) (h2 : s₂ ∈ Icc (0:ℝ) T) (h12 : s₁ ≤ s₂) : t s₁ ≤ t s₂ := by
  rcases hp.2.2.2 s₁ h1 s₂ h2 h12 with he | hlt | ⟨heq, -⟩
  · exact le_of_eq (congrArg Prod.snd he)
  · exact hlt.le
  · exact heq.le

lemma self_mem_extGraph (ξ : DPath T) {τ : ℝ} (hτ : τ ∈ Icc (0:ℝ) T) : (ξ τ, τ) ∈ extGraph ξ :=
  ⟨hτ, min_le_right _ _, le_max_right _ _⟩

/-- For a nondecreasing path with `ξ(0) ≥ 0`, `ξ(t−) ≤ ξ(t)`. -/
lemma leftLim0_le_self {ξ : DPath T} (hm : MonotoneOn ξ (Icc 0 T)) (h0 : 0 ≤ ξ 0) {τ : ℝ}
    (hτ : τ ∈ Icc (0:ℝ) T) : leftLim0 ξ τ ≤ ξ τ := by
  rcases eq_or_lt_of_le hτ.1 with h | h
  · subst h; simp [leftLim0, h0]
  · exact (leftLim0_mono_bounds ξ hm ⟨h, hτ.2⟩).2.1

lemma leftLim0_nonneg {ξ : DPath T} (hm : MonotoneOn ξ (Icc 0 T)) (h0 : 0 ≤ ξ 0) {τ : ℝ}
    (hτ : τ ∈ Icc (0:ℝ) T) : 0 ≤ leftLim0 ξ τ := by
  rcases eq_or_lt_of_le hτ.1 with h | h
  · subst h; simp [leftLim0]
  · exact le_trans h0 ((leftLim0_mono_bounds ξ hm ⟨h, hτ.2⟩).1 0 ⟨le_rfl, h⟩)

/-- Points of the completed graph of a nondecreasing path. -/
lemma mem_extGraph_mono {ξ : DPath T} (hm : MonotoneOn ξ (Icc 0 T)) (h0 : 0 ≤ ξ 0) {q : ℝ × ℝ}
    (hq : q ∈ extGraph ξ) : q.2 ∈ Icc (0:ℝ) T ∧ leftLim0 ξ q.2 ≤ q.1 ∧ q.1 ≤ ξ q.2 := by
  obtain ⟨h1, h2, h3⟩ := hq
  have hle := leftLim0_le_self hm h0 h1
  rw [min_eq_left hle] at h2; rw [max_eq_right hle] at h3
  exact ⟨h1, h2, h3⟩

/-- The space component of a parametrization of a nondecreasing path is nondecreasing. -/
lemma IsParam.u_mono {ξ : DPath T} (hm : MonotoneOn ξ (Icc 0 T)) (h0 : 0 ≤ ξ 0) {u t : ℝ → ℝ}
    (hp : IsParam ξ u t) {s₁ s₂ : ℝ} (h1 : s₁ ∈ Icc (0:ℝ) T) (h2 : s₂ ∈ Icc (0:ℝ) T)
    (h12 : s₁ ≤ s₂) : u s₁ ≤ u s₂ := by
  obtain ⟨a1, b1, c1⟩ := mem_extGraph_mono hm h0 (hp.mem h1)
  obtain ⟨a2, b2, c2⟩ := mem_extGraph_mono hm h0 (hp.mem h2)
  simp only at a1 b1 c1 a2 b2 c2
  rcases hp.2.2.2 s₁ h1 s₂ h2 h12 with he | hlt | ⟨heq, habs⟩
  · exact le_of_eq (congrArg Prod.fst he)
  · simp only at hlt
    have : ξ (t s₁) ≤ leftLim0 ξ (t s₂) :=
      (leftLim0_mono_bounds ξ hm ⟨lt_of_le_of_lt a1.1 hlt, a2.2⟩).1 _ ⟨a1.1, hlt⟩
    linarith
  · simp only at heq habs
    rw [heq] at habs b1
    rw [abs_sub_comm, abs_of_nonneg (by linarith), abs_sub_comm, abs_of_nonneg (by linarith)]
      at habs
    linarith

/-- The parametrization of a nondecreasing path ends at `(ξ(T), T)`. -/
lemma IsParam.u_end {ξ : DPath T} (hT : 0 ≤ T) (hm : MonotoneOn ξ (Icc 0 T)) (h0 : 0 ≤ ξ 0)
    {u t : ℝ → ℝ} (hp : IsParam ξ u t) : u T = ξ T := by
  have hTm : T ∈ Icc (0:ℝ) T := ⟨hT, le_rfl⟩
  obtain ⟨s, hs, hus, hts⟩ := hp.surj (self_mem_extGraph ξ hTm)
  simp only at hus hts
  obtain ⟨a, b, c⟩ := mem_extGraph_mono hm h0 (hp.mem hTm)
  simp only at a b c
  have := hp.u_mono hm h0 hs hTm hs.2
  rcases hp.2.2.2 s hs T hTm hs.2 with he | hlt | ⟨heq, habs⟩
  · simp only [Prod.mk.injEq] at he; rw [← he.1, hus]
  · simp only at hlt; linarith [a.2]
  · simp only at heq habs
    rw [← heq, hts] at c
    linarith

/-- An `M₁′` limit of nondecreasing paths starting nonnegative is nondecreasing and starts
nonnegative. -/
lemma mono_of_dM1_approx {ξ : DPath T} (hT : 0 ≤ T)
    (happ : ∀ δ > 0, ∃ ζ : DPath T, MonotoneOn ζ (Icc 0 T) ∧ 0 ≤ ζ 0 ∧ dM1 ζ ξ < ENNReal.ofReal δ) :
    MonotoneOn ξ (Icc 0 T) ∧ 0 ≤ ξ 0 := by
  constructor
  · intro t1 ht1 t2 ht2 h12
    rcases eq_or_lt_of_le h12 with he | hlt
    · rw [he]
    apply le_of_forall_pos_lt_add
    intro ε hε
    obtain ⟨ζ, hζm, hζ0, hd⟩ := happ (ε / 2) (by positivity)
    obtain ⟨u, t, v, r, hp, hq, hc⟩ := exists_param_of_dM1_lt hd
    obtain ⟨s1, hs1, hv1, hr1⟩ := hq.surj (self_mem_extGraph ξ ht1)
    obtain ⟨s2, hs2, hv2, hr2⟩ := hq.surj (self_mem_extGraph ξ ht2)
    simp only at hv1 hr1 hv2 hr2
    have hs12 : s1 ≤ s2 := by
      by_contra hc'; push Not at hc'
      have := hq.t_mono hs2 hs1 hc'.le
      rw [hr1, hr2] at this; linarith
    have hu := hp.u_mono hζm hζ0 hs1 hs2 hs12
    have e1 := (abs_lt.mp (hc s1 hs1).1)
    have e2 := (abs_lt.mp (hc s2 hs2).1)
    linarith
  · apply le_of_forall_pos_lt_add
    intro ε hε
    obtain ⟨ζ, hζm, hζ0, hd⟩ := happ ε hε
    obtain ⟨u, t, v, r, hp, hq, hc⟩ := exists_param_of_dM1_lt hd
    obtain ⟨s, hs, hvs, hrs⟩ := hq.surj (self_mem_extGraph ξ ⟨le_rfl, hT⟩)
    simp only at hvs hrs
    obtain ⟨a, b, c⟩ := mem_extGraph_mono hζm hζ0 (hp.mem hs)
    simp only at a b c
    have := leftLim0_nonneg hζm hζ0 a
    have e := abs_lt.mp (hc s hs).1
    linarith

/-- Pointwise comparison of a nondecreasing path with an `M₁′`-close nondecreasing path. -/
lemma bounds_of_dM1_lt {ζ ξ : DPath T} (hT : 0 ≤ T) (hζm : MonotoneOn ζ (Icc 0 T)) (hζ0 : 0 ≤ ζ 0)
    (hξm : MonotoneOn ξ (Icc 0 T)) (hξ0 : 0 ≤ ξ 0) {δ : ℝ} (hd : dM1 ζ ξ < ENNReal.ofReal δ) :
    (∀ τ ∈ Icc (0:ℝ) T, ζ τ ≤ ξ (τ + δ) + δ) ∧
    (∀ τ ∈ Icc (0:ℝ) T, δ ≤ τ → ξ (τ - δ) - δ ≤ ζ τ) ∧ |ζ T - ξ T| < δ := by
  obtain ⟨u, t, v, r, hp, hq, hc⟩ := exists_param_of_dM1_lt hd
  have hTm : T ∈ Icc (0:ℝ) T := ⟨hT, le_rfl⟩
  refine ⟨fun τ hτ => ?_, fun τ hτ hδτ => ?_, ?_⟩
  · obtain ⟨s, hs, hus, hts⟩ := hp.surj (self_mem_extGraph ζ hτ)
    simp only at hus hts
    obtain ⟨a, b, c⟩ := mem_extGraph_mono hξm hξ0 (hq.mem hs)
    simp only at a b c
    have e1 := abs_lt.mp (hc s hs).1
    have e2 := abs_lt.mp (hc s hs).2
    have hmono : ξ (r s) ≤ ξ (τ + δ) := by
      by_cases hle : τ + δ ≤ T
      · exact hξm a ⟨by linarith [a.1], hle⟩ (by linarith)
      · push Not at hle
        rw [ξ.2.2.2.2 _ hle]; exact hξm a hTm a.2
    linarith
  · obtain ⟨s, hs, hus, hts⟩ := hp.surj (self_mem_extGraph ζ hτ)
    simp only at hus hts
    obtain ⟨a, b, c⟩ := mem_extGraph_mono hξm hξ0 (hq.mem hs)
    simp only at a b c
    have e1 := abs_lt.mp (hc s hs).1
    have e2 := abs_lt.mp (hc s hs).2
    have hpos : τ - δ < r s := by linarith
    have : ξ (τ - δ) ≤ leftLim0 ξ (r s) :=
      (leftLim0_mono_bounds ξ hξm ⟨by linarith, a.2⟩).1 _ ⟨by linarith, hpos⟩
    linarith
  · have h1 := hp.u_end hT hζm hζ0
    have h2 := hq.u_end hT hξm hξ0
    have := (hc T hTm).1
    rwa [h1, h2] at this

end ReflectedRWLDP.SamplePath

end Sec_Closed37

section Sec_Good37

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace ReflectedRWLDP.SamplePath

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Paths of `𝔻^{(λ)}[0,1]` with `∑ (jumps)^α ≤ C` are nondecreasing, start nonnegative, and are
bounded at `1` by `λ + C^{1/α}` (concavity of `x ↦ x^α`). -/
lemma DLambda_bound {lam α : ℝ} (hlam : 0 ≤ lam) (hα0 : 0 < α) (hα1 : α ≤ 1) {C : ℝ≥0∞}
    (hC : C ≠ ⊤) {ξ : DPath 1} (hξ : ξ ∈ DLambda 1 lam) (hξC : jumpPowSum ξ α ≤ C) :
    MonotoneOn (ξ : ℝ → ℝ) (Icc 0 1) ∧ 0 ≤ ξ 0 ∧ ξ 1 ≤ lam + (C ^ α⁻¹).toReal := by
  obtain ⟨ζ, hζ, hξζ⟩ := hξ
  refine ⟨?_, ?_, ?_⟩
  · intro s hs t ht hst
    rw [hξζ s hs, hξζ t ht]
    have := hζ.1 hs ht hst
    nlinarith
  · rw [hξζ 0 ⟨le_rfl, zero_le_one⟩]; linarith [hζ.2.1]
  · have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    rw [hξζ 1 h1, mul_one]
    have hjeq : jumpPowSum ξ α = jumpPowSum ζ α :=
      jumpPowSum_congr (fun t ht => jump_eq_of_lin hξζ ht) _
    have hpow : ENNReal.ofReal (ζ 1) ^ α ≤ C := by
      rw [pureJump_indicator hζ h1]
      refine le_trans (tsum_rpow_le _ hα0 hα1) ?_
      simp_rw [indicator_rpow hα0]
      refine le_trans (le_of_eq ?_) (le_trans (tsum_Icc_jumpH_le hζ hα0 le_rfl) (hjeq ▸ hξC))
      rfl
    have hle : ENNReal.ofReal (ζ 1) ≤ C ^ α⁻¹ := by
      have := ENNReal.rpow_le_rpow hpow (inv_pos.mpr hα0).le
      rwa [ENNReal.rpow_rpow_inv hα0.ne'] at this
    have := (ENNReal.ofReal_le_iff_le_toReal (ENNReal.rpow_ne_top_of_nonneg
      (inv_pos.mpr hα0).le hC)).mp hle
    linarith

/-- **Lemma 3.7, goodness of `I_Z`**, from relative compactness of bounded monotone paths in `M₁′`
and the closedness of the sublevel sets of `∑ (jumps)^α` in `𝔻^{(λ)}[0,1]`. -/
theorem lemma37_good_of {P : Measure Ω} {U : ℕ → Ω → ℝ} {p : ℝ} (h : Standing P U p)
    (hK1 : ∀ (u : ℕ → DPath 1) (M : ℝ), (∀ n, MonotoneOn (u n) (Icc 0 1)) → (∀ n, 0 ≤ u n 0) →
      (∀ n, u n 1 ≤ M) →
      ∃ ζ : DPath 1, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n => dM1 (u (φ n)) ζ) atTop (𝓝 0))
    (hK2 : ∀ (C : ℝ≥0∞), C ≠ ⊤ → ∀ (u : ℕ → DPath 1) (ξ : DPath 1),
      (∀ n, u n ∈ DLambda 1 (lam P U p)) → (∀ n, jumpPowSum (u n) (alpha p) ≤ C) →
      Tendsto (fun n => dM1 (u n) ξ) atTop (𝓝 0) →
      ξ ∈ DLambda 1 (lam P U p) ∧ jumpPowSum ξ (alpha p) ≤ C)
    (hB0 : 0 < Bstar P U p 0) (hBt : Bstar P U p 0 < ⊤) :
    MFGLimit.LDP.IsGoodRate dM1 (rateY P U p) := by
  set B := Bstar P U p 0
  have hα0 := alpha_pos' h.p_pos
  have hα1 : alpha p ≤ 1 := by
    unfold alpha; rw [div_le_one (by linarith [h.p_pos])]; linarith [h.p_pos]
  -- membership and bound from a finite value of `rateY`
  have hmem : ∀ ζ : DPath 1, ∀ c : ℝ≥0∞, c ≠ ⊤ → rateY P U p ζ ≤ c →
      ζ ∈ DLambda 1 (lam P U p) ∧ jumpPowSum ζ (alpha p) ≤ c / B := by
    intro ζ c hc hle
    unfold rateY at hle
    split_ifs at hle with hζ
    · refine ⟨hζ, ?_⟩
      rw [ENNReal.le_div_iff_mul_le (Or.inl hB0.ne') (Or.inl hBt.ne), mul_comm]
      exact hle
    · exact absurd (top_le_iff.mp hle) hc
  have hrate : ∀ ζ : DPath 1, ∀ c : ℝ≥0∞, ζ ∈ DLambda 1 (lam P U p) →
      jumpPowSum ζ (alpha p) ≤ c / B → rateY P U p ζ ≤ c := by
    intro ζ c hζ hle
    unfold rateY
    rw [if_pos hζ]
    calc B * jumpPowSum ζ (alpha p) ≤ B * (c / B) := by gcongr
      _ = c := ENNReal.mul_div_cancel hB0.ne' hBt.ne
  refine ⟨fun x u hu => ?_, fun a u hu => ?_⟩
  · apply le_of_forall_gt_imp_ge_of_dense
    intro c hc
    rcases eq_or_ne c ⊤ with hct | hct
    · rw [hct]; exact le_top
    obtain ⟨ψ, hψ, hψc⟩ := extraction_of_frequently_atTop (frequently_lt_of_liminf_lt
      (by isBoundedDefault) hc)
    have hsub := fun k => hmem (u (ψ k)) c hct (hψc k).le
    obtain ⟨hx, hxC⟩ := hK2 (c / B) (ENNReal.div_ne_top hct hB0.ne') (u ∘ ψ) x
      (fun k => (hsub k).1) (fun k => (hsub k).2) (hu.comp hψ.tendsto_atTop)
    exact hrate x c hx hxC
  · have hat : ((a : ℝ≥0∞)) ≠ ⊤ := ENNReal.coe_ne_top
    have hsub := fun k => hmem (u k) a hat (hu k)
    have hCt : (a : ℝ≥0∞) / B ≠ ⊤ := ENNReal.div_ne_top hat hB0.ne'
    have hb := fun k => DLambda_bound (lam_nonneg P U p) hα0 hα1 hCt (hsub k).1 (hsub k).2
    obtain ⟨ζ, φ, hφ, hlim⟩ := hK1 u _ (fun k => (hb k).1) (fun k => (hb k).2.1)
      (fun k => (hb k).2.2)
    obtain ⟨hζ, hζC⟩ := hK2 _ hCt (u ∘ φ) ζ (fun k => (hsub (φ k)).1) (fun k => (hsub (φ k)).2)
      hlim
    exact ⟨ζ, hrate ζ a hζ hζC, φ, hφ, hlim⟩

end ReflectedRWLDP.SamplePath

end Sec_Good37

section Sec_Window37

open Set Filter Topology
open scoped ENNReal

namespace ReflectedRWLDP.SamplePath

lemma continuous_clamp01 : Continuous clamp01 :=
  continuous_const.max (continuous_id.min continuous_const)

/-- `ξ(t) − λt` as a path of `𝔻[0,1]`. -/
noncomputable def subLin (ξ : DPath 1) (lam : ℝ) : DPath 1 :=
  ⟨fun t => ξ t - lam * clamp01 t, by
    obtain ⟨h1, h2, h3, h4⟩ := ξ.2
    have hc : Continuous fun t => lam * clamp01 t := continuous_const.mul continuous_clamp01
    refine ⟨fun t ht => (h1 t ht).sub hc.continuousWithinAt, fun t ht => ?_, fun t ht => ?_,
      fun t ht => ?_⟩
    · obtain ⟨l, hl⟩ := h2 t ht
      exact ⟨l - lam * clamp01 t, hl.sub ((hc.tendsto t).mono_left nhdsWithin_le_nhds)⟩
    · show ξ.1 t - lam * clamp01 t = ξ.1 0 - lam * clamp01 0
      rw [h3 t ht]; congr 2; unfold clamp01
      rw [min_eq_left (by linarith), max_eq_left ht.le, min_eq_left zero_le_one, max_self]
    · show ξ.1 t - lam * clamp01 t = ξ.1 1 - lam * clamp01 1
      rw [h4 t ht]; congr 2; unfold clamp01
      rw [min_eq_right ht.le, min_self, max_eq_right zero_le_one]⟩

lemma subLin_apply (ξ : DPath 1) (lam : ℝ) (t : ℝ) : subLin ξ lam t = ξ t - lam * clamp01 t := rfl

lemma subLin_eq (ξ : DPath 1) (lam : ℝ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ξ t = lam * t + subLin ξ lam t := by
  rw [subLin_apply, clamp01_of_mem ht]; ring

/-- **Disjoint windows.** For a nondecreasing pure-jump path, the `α`-th powers of its increments
over pairwise disjoint windows `(xᵢ, yᵢ]` (a window with `xᵢ < 0` starts at `0−`, where the path
is `0`) sum to at most `∑ (jumps)^α`. -/
lemma window_sum_le {ζ : DPath 1} (hζ : IsNondecPureJump ζ) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {ι : Type*} (S : Finset ι) (x y : ι → ℝ) (hxy : ∀ i ∈ S, x i < y i) (hy0 : ∀ i ∈ S, 0 < y i)
    (hy1 : ∀ i ∈ S, y i ≤ 1)
    (hdisj : (S : Set ι).PairwiseDisjoint fun i => Ioc (x i) (y i)) :
    ∑ i ∈ S, ENNReal.ofReal ((ζ (y i) - (if x i < 0 then 0 else ζ (x i))) ^ α) ≤
      jumpPowSum ζ α := by
  classical
  set A : ι → Set ℝ := fun i => Ioc (x i) (y i) ∩ Icc 0 1
  have hA : (S : Set ι).PairwiseDisjoint A := by
    intro i hi j hj hij
    exact Disjoint.mono inter_subset_left inter_subset_left (hdisj hi hj hij)
  have hterm : ∀ i ∈ S, ENNReal.ofReal ((ζ (y i) - (if x i < 0 then 0 else ζ (x i))) ^ α) ≤
      ∑' s, (A i).indicator (jumpH ζ α) s := by
    intro i hi
    by_cases hx : x i < 0
    · rw [if_pos hx, sub_zero]
      have hset : A i = Icc 0 (y i) := by
        ext s; simp only [A, mem_inter_iff, mem_Ioc, mem_Icc]
        constructor
        · rintro ⟨⟨_, h2⟩, h3, _⟩; exact ⟨h3, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨by linarith, h2⟩, h1, by linarith [hy1 i hi]⟩
      rw [hset]
      exact init_rpow_le hζ hα0 hα1 ⟨(hy0 i hi).le, hy1 i hi⟩
    · push Not at hx
      rw [if_neg (not_lt.mpr hx)]
      have hset : A i = Ioc (x i) (y i) := by
        ext s; simp only [A, mem_inter_iff, mem_Ioc, mem_Icc]
        constructor
        · rintro ⟨h, _⟩; exact h
        · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2⟩, by linarith, by linarith [hy1 i hi]⟩
      rw [hset]
      exact incr_rpow_le hζ hα0 hα1 hx (hxy i hi).le (hy1 i hi)
  calc ∑ i ∈ S, ENNReal.ofReal ((ζ (y i) - (if x i < 0 then 0 else ζ (x i))) ^ α)
      ≤ ∑ i ∈ S, ∑' s, (A i).indicator (jumpH ζ α) s := Finset.sum_le_sum hterm
    _ = ∑' s, ∑ i ∈ S, (A i).indicator (jumpH ζ α) s :=
        (Summable.tsum_finsetSum (fun i _ => ENNReal.summable)).symm
    _ = ∑' s, (⋃ i ∈ S, A i).indicator (jumpH ζ α) s := by
        rw [Finset.indicator_biUnion S A hA]
    _ ≤ ∑' s, (Icc 0 1).indicator (jumpH ζ α) s := by
        apply ENNReal.tsum_le_tsum
        intro s
        apply indicator_le_indicator_of_subset _ (fun _ => zero_le)
        intro z hz
        simp only [mem_iUnion] at hz
        obtain ⟨i, -, hz⟩ := hz
        exact hz.2
    _ ≤ jumpPowSum ζ α := tsum_Icc_jumpH_le hζ hα0 le_rfl

end ReflectedRWLDP.SamplePath

end Sec_Window37

section Sec_Limit37

open Set Filter Topology
open scoped ENNReal

namespace ReflectedRWLDP.SamplePath

lemma tendsto_right_shift (ξ : DPath 1) {b : ℝ} (hb : b ∈ Icc (0:ℝ) 1) :
    Tendsto (fun δ => ξ (b + δ)) (𝓝[>] 0) (𝓝 (ξ b)) := by
  rcases eq_or_lt_of_le hb.2 with h1 | h1
  · subst h1
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact (ξ.2.2.2.2 _ (by simp only [mem_Ioi] at hδ; linarith)).symm
  · have hc : Tendsto ξ (𝓝[≥] b) (𝓝 (ξ b)) := ξ.2.1 b ⟨hb.1, h1⟩
    refine hc.comp ?_
    have : Tendsto (fun δ : ℝ => b + δ) (𝓝[>] 0) (𝓝[>] (b + 0)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuous_const.add continuous_id).tendsto' 0 (b + 0) rfl |>.mono_left
          nhdsWithin_le_nhds)
        (by filter_upwards [self_mem_nhdsWithin] with δ hδ
            simp only [mem_Ioi] at hδ ⊢; linarith)
    rw [add_zero] at this
    exact this.mono_right (nhdsWithin_mono _ Ioi_subset_Ici_self)

lemma tendsto_left_shift (ξ : DPath 1) {y : ℝ} (hy : y ∈ Ioc (0:ℝ) 1) :
    Tendsto (fun δ => ξ (y - δ)) (𝓝[>] 0) (𝓝 (Function.leftLim ξ y)) := by
  obtain ⟨l, hl⟩ := ξ.2.2.1 y hy
  rw [leftLim_eq_of_tendsto hl]
  refine hl.comp ?_
  have : Tendsto (fun δ : ℝ => y - δ) (𝓝[>] 0) (𝓝[<] (y - 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuous_const.sub continuous_id).tendsto' 0 (y - 0) rfl |>.mono_left
        nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with δ hδ
          simp only [mem_Ioi] at hδ; simp only [mem_Iio]; linarith)
  rwa [sub_zero] at this

lemma eventually_small_pos {ε : ℝ} (hε : 0 < ε) : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ < ε :=
  (nhdsWithin_le_nhds (s := Ioi 0)) (gt_mem_nhds hε)

lemma eventually_pos : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ := self_mem_nhdsWithin

variable {lam α : ℝ} {C : ℝ≥0∞} {ξ : DPath 1}

/-- Data of an approximating path of `𝔻^{(λ)}`. -/
lemma approx_data {ζ : DPath 1} (hlam : 0 ≤ lam) (hα0 : 0 < α) (hα1 : α ≤ 1) (hC : C ≠ ⊤)
    (hζ : ζ ∈ DLambda 1 lam) (hζC : jumpPowSum ζ α ≤ C) :
    ∃ ζ' : DPath 1, IsNondecPureJump ζ' ∧ (∀ t ∈ Icc (0:ℝ) 1, ζ t = lam * t + ζ' t) ∧
      jumpPowSum ζ' α ≤ C ∧ MonotoneOn ζ (Icc 0 1) ∧ 0 ≤ ζ 0 := by
  obtain ⟨hm, h0, -⟩ := DLambda_bound hlam hα0 hα1 hC hζ hζC
  obtain ⟨ζ', hζ', heq⟩ := hζ
  refine ⟨ζ', hζ', heq, ?_, hm, h0⟩
  rwa [← jumpPowSum_congr (fun t ht => jump_eq_of_lin heq ht)]

/-- The `M₁′` limit grows at least at rate `λ`. -/
lemma lin_growth (hlam : 0 ≤ lam) (hα0 : 0 < α) (hα1 : α ≤ 1) (hC : C ≠ ⊤)
    (happ : ∀ δ > 0, ∃ ζ : DPath 1, (ζ ∈ DLambda 1 lam ∧ jumpPowSum ζ α ≤ C) ∧
      dM1 ζ ξ < ENNReal.ofReal δ)
    (hξm : MonotoneOn ξ (Icc 0 1)) (hξ0 : 0 ≤ ξ 0) {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1)
    (hb : b ∈ Icc (0:ℝ) 1) (hab : a ≤ b) : lam * (b - a) ≤ ξ b - ξ a := by
  rcases eq_or_lt_of_le hab with he | hlt
  · subst he; simp
  have hlim : Tendsto (fun δ => ξ (b + δ) - ξ a + 2 * δ + lam * δ) (𝓝[>] 0)
      (𝓝 (ξ b - ξ a + 2 * 0 + lam * 0)) := by
    have hδ : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    exact (((tendsto_right_shift ξ hb).sub tendsto_const_nhds).add (hδ.const_mul 2)).add
      (hδ.const_mul lam)
  simp only [mul_zero, add_zero] at hlim
  apply ge_of_tendsto hlim
  filter_upwards [eventually_pos, eventually_small_pos (sub_pos.mpr hlt)] with δ hδ hδb
  obtain ⟨ζ, ⟨hζ, hζC⟩, hd⟩ := happ δ hδ
  obtain ⟨ζ', hζ', heq, -, hζm, hζ0⟩ := approx_data hlam hα0 hα1 hC hζ hζC
  obtain ⟨hup, hlow, -⟩ := bounds_of_dM1_lt zero_le_one hζm hζ0 hξm hξ0 hd
  have hamem : a + δ ∈ Icc (0:ℝ) 1 := ⟨by linarith [ha.1], by linarith [hb.2]⟩
  have e1 := hup b hb
  have e2 := hlow (a + δ) hamem (by linarith [ha.1])
  rw [add_sub_cancel_right] at e2
  have e3 : lam * (b - (a + δ)) ≤ ζ b - ζ (a + δ) := by
    rw [heq b hb, heq _ hamem]
    have := hζ'.1 hamem hb (by linarith)
    nlinarith
  nlinarith

/-- **Window bound for the limit.** For pairwise disjoint windows `(xᵢ, yᵢ]` (`yᵢ ∈ (0,1]`), the
increments of `g = ξ − λt` from `g(xᵢ)` (or `0` if `xᵢ < 0`) to `g(yᵢ−)` (or `g(1)` if `yᵢ = 1`)
satisfy `∑ (incrᵢ)₊^α ≤ C`. -/
lemma window_limit (hlam : 0 ≤ lam) (hα0 : 0 < α) (hα1 : α ≤ 1) (hC : C ≠ ⊤)
    (happ : ∀ δ > 0, ∃ ζ : DPath 1, (ζ ∈ DLambda 1 lam ∧ jumpPowSum ζ α ≤ C) ∧
      dM1 ζ ξ < ENNReal.ofReal δ)
    (hξm : MonotoneOn ξ (Icc 0 1)) (hξ0 : 0 ≤ ξ 0)
    {ι : Type*} (S : Finset ι) (x y : ι → ℝ) (hxy : ∀ i ∈ S, x i < y i) (hy0 : ∀ i ∈ S, 0 < y i)
    (hy1 : ∀ i ∈ S, y i ≤ 1)
    (hdisj : (S : Set ι).PairwiseDisjoint fun i => Ioc (x i) (y i)) :
    ∑ i ∈ S, ENNReal.ofReal ((max ((if y i = 1 then ξ 1 - lam else
        Function.leftLim ξ (y i) - lam * y i) - (if x i < 0 then 0 else ξ (x i) - lam * x i))
          0) ^ α) ≤ C := by
  set YU : ℝ → ι → ℝ := fun δ i =>
    if y i = 1 then ξ 1 - δ - lam else ξ (y i - δ) - δ - lam * y i
  set XL : ℝ → ι → ℝ := fun δ i => if x i < 0 then 0 else ξ (x i + δ) + δ - lam * x i
  have hlimi : ∀ i ∈ S, Tendsto (fun δ => YU δ i - XL δ i) (𝓝[>] 0)
      (𝓝 ((if y i = 1 then ξ 1 - lam else Function.leftLim ξ (y i) - lam * y i) -
        (if x i < 0 then 0 else ξ (x i) - lam * x i))) := by
    intro i hi
    have hδ : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    apply Tendsto.sub
    · simp only [YU]
      by_cases h1 : y i = 1
      · simp only [h1, if_true]
        have := ((tendsto_const_nhds (x := ξ 1)).sub hδ).sub (tendsto_const_nhds (x := lam))
        simpa using this
      · simp only [h1, if_false]
        have := ((tendsto_left_shift ξ ⟨hy0 i hi, hy1 i hi⟩).sub hδ).sub
          (tendsto_const_nhds (x := lam * y i))
        simpa using this
    · simp only [XL]
      by_cases h1 : x i < 0
      · simp only [h1, if_true]; exact tendsto_const_nhds
      · simp only [h1, if_false]
        push Not at h1
        have hxm : x i ∈ Icc (0:ℝ) 1 := ⟨h1, by linarith [hxy i hi, hy1 i hi]⟩
        have := ((tendsto_right_shift ξ hxm).add hδ).sub (tendsto_const_nhds (x := lam * x i))
        simpa using this
  have hlim : Tendsto (fun δ => ∑ i ∈ S, ENNReal.ofReal ((max (YU δ i - XL δ i) 0) ^ α))
      (𝓝[>] 0) (𝓝 (∑ i ∈ S, ENNReal.ofReal ((max ((if y i = 1 then ξ 1 - lam else
        Function.leftLim ξ (y i) - lam * y i) - (if x i < 0 then 0 else ξ (x i) - lam * x i))
          0) ^ α))) := by
    apply tendsto_finset_sum
    intro i hi
    apply (ENNReal.continuous_ofReal.tendsto _).comp
    apply ((Real.continuous_rpow_const hα0.le).tendsto _).comp
    exact ((continuous_id.max continuous_const).tendsto _).comp (hlimi i hi)
  apply le_of_tendsto hlim
  have hall : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ i ∈ S, δ < y i :=
    (Finset.eventually_all S).mpr fun i hi => eventually_small_pos (hy0 i hi)
  filter_upwards [eventually_pos, hall] with δ hδ hδy
  obtain ⟨ζ, ⟨hζ, hζC⟩, hd⟩ := happ δ hδ
  obtain ⟨ζ', hζ', heq, hζ'C, hζm, hζ0⟩ := approx_data hlam hα0 hα1 hC hζ hζC
  obtain ⟨hup, hlow, hend⟩ := bounds_of_dM1_lt zero_le_one hζm hζ0 hξm hξ0 hd
  refine le_trans ?_ (le_trans (window_sum_le hζ' hα0 hα1 S x y hxy hy0 hy1 hdisj) hζ'C)
  apply Finset.sum_le_sum
  intro i hi
  apply ENNReal.ofReal_le_ofReal
  have hym : y i ∈ Icc (0:ℝ) 1 := ⟨(hy0 i hi).le, hy1 i hi⟩
  -- the increment of `ζ'` is nonnegative
  have hζ'0 : 0 ≤ ζ' 0 := hζ'.2.1
  have hinc0 : 0 ≤ ζ' (y i) - (if x i < 0 then 0 else ζ' (x i)) := by
    split_ifs with hx
    · linarith [hζ'.1 ⟨le_rfl, zero_le_one⟩ hym hym.1]
    · push Not at hx
      linarith [hζ'.1 ⟨hx, by linarith [hxy i hi, hy1 i hi]⟩ hym (hxy i hi).le]
  apply Real.rpow_le_rpow (le_max_right _ _) _ hα0.le
  apply max_le _ hinc0
  -- the comparison
  have hyU : YU δ i ≤ ζ' (y i) := by
    simp only [YU]
    have e := heq (y i) hym
    split_ifs with h1
    · rw [h1] at e ⊢
      have := (abs_lt.mp hend).1
      linarith
    · have := hlow (y i) hym (hδy i hi).le
      linarith
  have hxL : (if x i < 0 then 0 else ζ' (x i)) ≤ XL δ i := by
    simp only [XL]
    split_ifs with hx
    · exact le_rfl
    · push Not at hx
      have hxm : x i ∈ Icc (0:ℝ) 1 := ⟨hx, by linarith [hxy i hi, hy1 i hi]⟩
      have e := heq (x i) hxm
      have := hup (x i) hxm
      linarith
  linarith

end ReflectedRWLDP.SamplePath

end Sec_Limit37

section Sec_Pure37

open Set Filter Topology
open scoped ENNReal

namespace ReflectedRWLDP.SamplePath

variable {g : DPath 1}

/-- Finitely many jumps strictly inside `(a, c)` add up to at most `g(c−) − g(a)`. -/
lemma finset_jump_le (hm : MonotoneOn g (Icc 0 1)) (h0 : 0 ≤ g 0) {a : ℝ} (ha : 0 ≤ a)
    (F : Finset ℝ) : ∀ c, a < c → c ≤ 1 → (∀ s ∈ F, a < s ∧ s < c) →
      ∑ s ∈ F, jump g s ≤ leftLim0 g c - g a := by
  induction F using Finset.induction_on_max with
  | empty =>
    intro c hac hc1 _
    simp only [Finset.sum_empty, sub_nonneg]
    exact (leftLim0_mono_bounds g hm ⟨by linarith, hc1⟩).1 a ⟨ha, hac⟩
  | insert m F hlt ih =>
    intro c hac hc1 hF
    have hmF : m ∉ F := fun h => lt_irrefl _ (hlt m h)
    rw [Finset.sum_insert hmF]
    obtain ⟨ham, hmc⟩ := hF m (Finset.mem_insert_self m F)
    have h1 := ih m ham (by linarith) fun s hs =>
      ⟨(hF s (Finset.mem_insert_of_mem hs)).1, hlt s hs⟩
    have h2 : g m ≤ leftLim0 g c :=
      (leftLim0_mono_bounds g hm ⟨by linarith, hc1⟩).1 m ⟨by linarith, hmc⟩
    have hj : jump g m = g m - leftLim0 g m := rfl
    linarith

lemma finset_jump_le_Ioc (hm : MonotoneOn g (Icc 0 1)) (h0 : 0 ≤ g 0) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a < b) (hb : b ≤ 1) (F : Finset ℝ) (hF : ∀ s ∈ F, s ∈ Ioc a b) :
    ∑ s ∈ F, jump g s ≤ g b - g a := by
  have hsub : F ⊆ insert b (F.erase b) := by
    intro s hs
    by_cases h : s = b
    · rw [h]; exact Finset.mem_insert_self b _
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h, hs⟩)
  have hnn : ∀ s ∈ insert b (F.erase b), 0 ≤ jump g s := by
    intro s hs
    rcases Finset.mem_insert.mp hs with h | h
    · subst h; exact jump_nonneg_of_mono hm h0 ⟨by linarith, hb⟩
    · have := hF s (Finset.mem_of_mem_erase h)
      exact jump_nonneg_of_mono hm h0 ⟨by linarith [this.1], by linarith [this.2]⟩
  calc ∑ s ∈ F, jump g s ≤ ∑ s ∈ insert b (F.erase b), jump g s :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun s hs _ => hnn s hs
    _ = jump g b + ∑ s ∈ F.erase b, jump g s :=
        Finset.sum_insert (Finset.notMem_erase b F)
    _ ≤ jump g b + (leftLim0 g b - g a) := by
        gcongr
        apply finset_jump_le hm h0 ha _ b hab hb
        intro s hs
        have h1 := hF s (Finset.mem_of_mem_erase hs)
        exact ⟨h1.1, lt_of_le_of_ne h1.2 (Finset.ne_of_mem_erase hs)⟩
    _ = g b - g a := by unfold jump; ring

lemma tsum_Ioc_jumpE_le (hm : MonotoneOn g (Icc 0 1)) (h0 : 0 ≤ g 0) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b ≤ 1) :
    ∑' s, (Ioc a b).indicator (jumpE g) s ≤ ENNReal.ofReal (g b - g a) := by
  classical
  rcases eq_or_lt_of_le hab with he | hlt
  · subst he; simp
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro F
  rw [← Finset.sum_filter_add_sum_filter_not F (· ∈ Ioc a b)]
  have h2 : ∑ s ∈ F.filter (· ∉ Ioc a b), (Ioc a b).indicator (jumpE g) s = 0 :=
    Finset.sum_eq_zero fun s hs => indicator_of_notMem (Finset.mem_filter.mp hs).2 _
  rw [h2, add_zero]
  have h1 : ∑ s ∈ F.filter (· ∈ Ioc a b), (Ioc a b).indicator (jumpE g) s =
      ENNReal.ofReal (∑ s ∈ F.filter (· ∈ Ioc a b), jump g s) := by
    rw [ENNReal.ofReal_sum_of_nonneg]
    · exact Finset.sum_congr rfl fun s hs => indicator_of_mem (Finset.mem_filter.mp hs).2 _
    · intro s hs
      have := (Finset.mem_filter.mp hs).2
      exact jump_nonneg_of_mono hm h0 ⟨by linarith [this.1], by linarith [this.2]⟩
  rw [h1]
  exact ENNReal.ofReal_le_ofReal (finset_jump_le_Ioc hm h0 ha hlt hb _
    fun s hs => (Finset.mem_filter.mp hs).2)

lemma tsum_Icc0_jumpE (g : DPath 1) : ∑' s, (Icc 0 0).indicator (jumpE g) s =
    ENNReal.ofReal (g 0) := by
  have hs : ∀ s : ℝ, s ≠ 0 → (Icc (0:ℝ) 0).indicator (jumpE g) s = 0 := fun s hs =>
    indicator_of_notMem (by rw [Icc_self]; exact hs) _
  rw [tsum_eq_single (0:ℝ) hs, indicator_of_mem (by simp)]
  simp [jumpE, jump, leftLim0]

lemma tsum_Icc_jumpE_le (hm : MonotoneOn g (Icc 0 1)) (h0 : 0 ≤ g 0) {b : ℝ} (hb : b ∈ Icc (0:ℝ) 1) :
    ∑' s, (Icc 0 b).indicator (jumpE g) s ≤ ENNReal.ofReal (g b) := by
  simp_rw [split_Icc_Ioc le_rfl hb.1 (jumpE g)]
  rw [ENNReal.tsum_add, tsum_Icc0_jumpE]
  calc ENNReal.ofReal (g 0) + ∑' s, (Ioc 0 b).indicator (jumpE g) s
      ≤ ENNReal.ofReal (g 0) + ENNReal.ofReal (g b - g 0) := by
        gcongr; exact tsum_Ioc_jumpE_le hm h0 le_rfl hb.1 hb.2
    _ = ENNReal.ofReal (g b) := by
        rw [← ENNReal.ofReal_add h0 (by linarith [hm ⟨le_rfl, zero_le_one⟩ hb hb.1])]; ring_nf

end ReflectedRWLDP.SamplePath

end Sec_Pure37

section Sec_JumpLim37

open Set Filter Topology
open scoped ENNReal

namespace ReflectedRWLDP.SamplePath

/-- A finite set of reals has a positive minimal gap, also below the distances to `1`. -/
lemma exists_gap (S : Finset ℝ) : ∃ ρ : ℝ, 0 < ρ ∧ (∀ a ∈ S, ∀ b ∈ S, a ≠ b → ρ ≤ |a - b|) ∧
    ∀ a ∈ S, a < 1 → ρ ≤ 1 - a := by
  classical
  set P : Finset ℝ := ((S ×ˢ S).filter (fun q => q.1 ≠ q.2)).image (fun q => |q.1 - q.2|) ∪
    (S.filter (· < 1)).image (fun a => 1 - a)
  have hP : ∀ p ∈ P, 0 < p := by
    intro p hp
    simp only [P, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_product] at hp
    rcases hp with ⟨q, ⟨-, hq⟩, rfl⟩ | ⟨a, ⟨-, ha⟩, rfl⟩
    · exact abs_pos.mpr (sub_ne_zero.mpr hq)
    · linarith
  by_cases hne : P.Nonempty
  · refine ⟨P.min' hne, hP _ (P.min'_mem hne), fun a ha b hb hab => ?_, fun a ha ha1 => ?_⟩
    · apply P.min'_le
      simp only [P, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_product]
      exact Or.inl ⟨(a, b), ⟨⟨ha, hb⟩, hab⟩, rfl⟩
    · apply P.min'_le
      simp only [P, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
      exact Or.inr ⟨a, ⟨ha, ha1⟩, rfl⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine ⟨1, one_pos, fun a ha b hb hab => ?_, fun a ha ha1 => ?_⟩
    · have : |a - b| ∈ P := by
        simp only [P, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_product]
        exact Or.inl ⟨(a, b), ⟨⟨ha, hb⟩, hab⟩, rfl⟩
      rw [hne] at this; simp at this
    · have : 1 - a ∈ P := by
        simp only [P, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
        exact Or.inr ⟨a, ⟨ha, ha1⟩, rfl⟩
      rw [hne] at this; simp at this

variable {lam α : ℝ} {C : ℝ≥0∞} {ξ : DPath 1}

/-- Finite sums of `(jumps)^α` of the limit are at most `C`. -/
lemma finset_jumpPow_le (hlam : 0 ≤ lam) (hα0 : 0 < α) (hα1 : α ≤ 1) (hC : C ≠ ⊤)
    (happ : ∀ δ > 0, ∃ ζ : DPath 1, (ζ ∈ DLambda 1 lam ∧ jumpPowSum ζ α ≤ C) ∧
      dM1 ζ ξ < ENNReal.ofReal δ)
    (hξm : MonotoneOn ξ (Icc 0 1)) (hξ0 : 0 ≤ ξ 0) (S : Finset ℝ)
    (hS : ∀ a ∈ S, a ∈ Icc (0:ℝ) 1) :
    ∑ a ∈ S, ENNReal.ofReal (jump ξ a ^ α) ≤ C := by
  obtain ⟨ρ0, hρ0, hgap, hend⟩ := exists_gap S
  have hlim : Tendsto (fun ρ => ∑ a ∈ S, ENNReal.ofReal ((max (jump ξ a - 2 * lam * ρ) 0) ^ α))
      (𝓝[>] 0) (𝓝 (∑ a ∈ S, ENNReal.ofReal ((max (jump ξ a - 2 * lam * 0) 0) ^ α))) := by
    apply tendsto_finset_sum
    intro a _
    apply (ENNReal.continuous_ofReal.tendsto _).comp
    apply ((Real.continuous_rpow_const hα0.le).tendsto _).comp
    apply ((continuous_id.max continuous_const).tendsto _).comp
    exact tendsto_const_nhds.sub ((tendsto_const_nhds.mul tendsto_id).mono_left nhdsWithin_le_nhds)
  have hfin : ∑ a ∈ S, ENNReal.ofReal ((max (jump ξ a - 2 * lam * 0) 0) ^ α) =
      ∑ a ∈ S, ENNReal.ofReal (jump ξ a ^ α) := by
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [mul_zero, sub_zero, max_eq_left (jump_nonneg_of_mono hξm hξ0 (hS a ha))]
  rw [← hfin]
  apply le_of_tendsto hlim
  filter_upwards [eventually_pos, eventually_small_pos (half_pos hρ0)] with ρ hρ hρs
  set x : ℝ → ℝ := fun a => if a = 0 then -1 else a - ρ
  set y : ℝ → ℝ := fun a => if a = 1 then 1 else a + ρ
  have hxa : ∀ a ∈ S, x a < y a := by
    intro a ha
    simp only [x, y]
    split_ifs <;> linarith [(hS a ha).1]
  have hy0 : ∀ a ∈ S, 0 < y a := by
    intro a ha; simp only [y]; split_ifs <;> linarith [(hS a ha).1]
  have hy1 : ∀ a ∈ S, y a < 1 ∨ y a = 1 := by
    intro a ha; simp only [y]
    split_ifs with h
    · right; rfl
    · left
      have := hend a ha (lt_of_le_of_ne (hS a ha).2 h)
      linarith
  have hy1' : ∀ a ∈ S, y a ≤ 1 := fun a ha => (hy1 a ha).elim le_of_lt le_of_eq
  have hdisj : (S : Set ℝ).PairwiseDisjoint fun a => Ioc (x a) (y a) := by
    intro a ha b hb hab
    simp only [Function.onFun]
    rw [Set.disjoint_left]
    intro z hza hzb
    have hya : ∀ c ∈ S, ∀ w ∈ Ioc (x c) (y c), w ≤ c + ρ ∧ (c ≠ 0 → c - ρ < w) := by
      intro c hc w hw
      simp only [x, y, mem_Ioc] at hw
      constructor
      · have := hw.2; split_ifs at this with h
        · rw [h]; linarith
        · exact this
      · intro hc0; have := hw.1; rwa [if_neg hc0] at this
    have hg := hgap a ha b hb hab
    rcases lt_or_gt_of_ne hab with hlt | hlt
    · have e1 := (hya a ha z hza).1
      have e2 := (hya b hb z hzb).2 (by linarith [(hS a ha).1])
      rw [abs_sub_comm, abs_of_pos (by linarith)] at hg
      linarith
    · have e1 := (hya b hb z hzb).1
      have e2 := (hya a ha z hza).2 (by linarith [(hS b hb).1])
      rw [abs_of_pos (by linarith)] at hg
      linarith
  refine le_trans (Finset.sum_le_sum fun a ha => ?_) (window_limit hlam hα0 hα1 hC happ hξm hξ0 S
    x y hxa hy0 hy1' hdisj)
  apply ENNReal.ofReal_le_ofReal
  apply Real.rpow_le_rpow (le_max_right _ _) _ hα0.le
  apply max_le_max_right
  have ham := hS a ha
  -- lower bound of the window value by the jump
  have hU : ξ a - lam * (a + ρ) ≤ (if y a = 1 then ξ 1 - lam else
      Function.leftLim ξ (y a) - lam * y a) := by
    simp only [y]
    by_cases h1 : a = 1
    · subst h1; simp only [if_true]; nlinarith
    · simp only [h1, if_false]
      have hlt : a + ρ < 1 := by
        rcases hy1 a ha with h | h
        · simpa [y, h1] using h
        · simp only [y, h1, if_false] at h; exfalso
          have := hend a ha (lt_of_le_of_ne ham.2 h1); linarith
      split_ifs with h2
      · exact absurd h2 hlt.ne
      · have hb := leftLim0_mono_bounds ξ hξm ⟨by linarith [ham.1], hlt.le⟩
        have e := hb.1 a ⟨ham.1, by linarith⟩
        unfold leftLim0 at e; rw [if_neg (by linarith [ham.1])] at e
        linarith
  have hL : (if x a < 0 then 0 else ξ (x a) - lam * x a) ≤ leftLim0 ξ a - lam * (a - ρ) := by
    simp only [x]
    by_cases h0 : a = 0
    · subst h0; simp only [if_true]; norm_num [leftLim0]; nlinarith
    · simp only [h0, if_false]
      have hapos : 0 < a := lt_of_le_of_ne ham.1 (Ne.symm h0)
      split_ifs with h2
      · have := leftLim0_nonneg hξm hξ0 ham
        nlinarith
      · push Not at h2
        have := (leftLim0_mono_bounds ξ hξm ⟨hapos, ham.2⟩).1 (a - ρ) ⟨h2, by linarith⟩
        linarith
  have hj : jump ξ a = ξ a - leftLim0 ξ a := rfl
  by_cases h1 : a = 1
  · -- at `a = 1` the right end contributes only `λ`
    have : (if y a = 1 then ξ 1 - lam else Function.leftLim ξ (y a) - lam * y a) = ξ 1 - lam := by
      simp [y, h1]
    rw [this]
    subst h1
    nlinarith
  · nlinarith

end ReflectedRWLDP.SamplePath

end Sec_JumpLim37

section Sec_Upper37a

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace ReflectedRWLDP.SamplePath

lemma supDist_comm {T : ℝ} (f g : ℝ → ℝ) : supDist T f g = supDist T g f := by
  unfold supDist; simp_rw [abs_sub_comm]

lemma dM1_comm_le {T : ℝ} (ξ ζ : DPath T) : dM1 ξ ζ ≤ dM1 ζ ξ := by
  unfold dM1
  simp only [le_iInf_iff]
  intro v r u t hq hp
  refine iInf_le_of_le u (iInf_le_of_le t (iInf_le_of_le v (iInf_le_of_le r
    (iInf_le_of_le hp (iInf_le_of_le hq ?_)))))
  rw [supDist_comm u v, supDist_comm t r]

lemma dM1_comm {T : ℝ} (ξ ζ : DPath T) : dM1 ξ ζ = dM1 ζ ξ :=
  le_antisymm (dM1_comm_le ξ ζ) (dM1_comm_le ζ ξ)

/-- `(𝔻[0,1], d_{M₁′})` as a pseudo-emetric space. -/
noncomputable def dM1Space : PseudoEMetricSpace (DPath 1) where
  edist := dM1
  edist_self := (dM1_pseudoMetric' 1 one_pos).1
  edist_comm := dM1_comm
  edist_triangle := (dM1_pseudoMetric' 1 one_pos).2

/-! ### Partial sums of block vectors -/

/-- The `ℕ`-indexed coordinates of `x ∈ ℝ^k` (zero beyond `k`). -/
noncomputable def coordN {k : ℕ} (x : NonnegVec k) (l : ℕ) : ℝ :=
  if h : l < k then x.1 ⟨l, h⟩ else 0

/-- The partial sum `x₀ + ⋯ + x_i`. -/
noncomputable def psum {k : ℕ} (x : NonnegVec k) (i : ℕ) : ℝ :=
  ∑ l ∈ Finset.range (i + 1), coordN x l

lemma abs_psum_sub_le {k : ℕ} {x y : NonnegVec k} {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ j : Fin k, |x.1 j - y.1 j| ≤ d) (i : ℕ) :
    |psum x i - psum y i| ≤ (i + 1) * d := by
  unfold psum
  rw [← Finset.sum_sub_distrib]
  calc |∑ l ∈ Finset.range (i + 1), (coordN x l - coordN y l)|
      ≤ ∑ l ∈ Finset.range (i + 1), |coordN x l - coordN y l| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l ∈ Finset.range (i + 1), d := by
        apply Finset.sum_le_sum; intro l _
        unfold coordN; split_ifs with hl
        · exact h _
        · simpa using hd
    _ = (i + 1) * d := by simp

/-- A box condition on partial sums defines an `edist`-closed set. -/
lemma isClosedD_psum_box {k : ℕ} (lo hi : ℕ → ℝ) :
    MFGLimit.LDP.IsClosedD edist {x : NonnegVec k | ∀ i < k, psum x i ∈ Icc (lo i) (hi i)} := by
  intro x hx
  simp only [mem_compl_iff, mem_setOf_eq, not_forall] at hx
  obtain ⟨i, hik, hx⟩ := hx
  simp only [mem_Icc, not_and_or, not_le] at hx
  have key : ∀ g > 0, ∀ y : NonnegVec k, edist x y < ENNReal.ofReal (g / (i + 2)) →
      |psum x i - psum y i| < g := by
    intro g hg y hy
    have hc : ∀ j : Fin k, |x.1 j - y.1 j| ≤ g / (i + 2) := fun j =>
      (coord_lt_of_edist_lt hy j).le
    have := abs_psum_sub_le (by positivity) hc i
    calc |psum x i - psum y i| ≤ (i + 1) * (g / (i + 2)) := this
      _ < g := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  rcases hx with hlo | hhi
  · refine ⟨ENNReal.ofReal ((lo i - psum x i) / (i + 2)), ENNReal.ofReal_pos.mpr
      (div_pos (sub_pos.mpr hlo) (by positivity)), fun y hy => ?_⟩
    simp only [mem_setOf_eq] at hy
    simp only [mem_compl_iff, mem_setOf_eq, not_forall]
    refine ⟨i, hik, fun hmem => ?_⟩
    have := key _ (sub_pos.mpr hlo) y hy
    rw [abs_lt] at this
    linarith [hmem.1]
  · refine ⟨ENNReal.ofReal ((psum x i - hi i) / (i + 2)), ENNReal.ofReal_pos.mpr
      (div_pos (sub_pos.mpr hhi) (by positivity)), fun y hy => ?_⟩
    simp only [mem_setOf_eq] at hy
    simp only [mem_compl_iff, mem_setOf_eq, not_forall]
    refine ⟨i, hik, fun hmem => ?_⟩
    have := key _ (sub_pos.mpr hhi) y hy
    rw [abs_lt] at this
    linarith [hmem.2]

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Partial sums of the block vector are values of `Z̄_n`. -/
lemma psum_blockVec (U : ℕ → Ω → ℝ) (p : ℝ) {k : ℕ} (t : Fin (k + 1) → ℝ) (ht0 : t 0 = 0)
    (ht : Monotone t) (hlast : t (Fin.last k) ≤ 1) (n : ℕ) (ω : Ω) (i : ℕ) (hi : i < k) :
    psum (blockVec U p t n ω) i = (Zbar U p n ω : ℝ → ℝ) (t ⟨i + 1, by omega⟩) := by
  set tN : ℕ → ℝ := fun l => if h : l ≤ k then t ⟨l, by omega⟩ else t (Fin.last k)
  have htN : ∀ l (h : l ≤ k), tN l = t ⟨l, by omega⟩ := fun l h => by simp [tN, h]
  have htNm : Monotone tN := by
    intro a b hab
    simp only [tN]
    split_ifs with ha hb hb
    · exact ht (Fin.mk_le_mk.mpr hab)
    · exact ht (Fin.le_last _)
    · omega
    · exact le_rfl
  have hmem : ∀ l, tN l ∈ Icc (0:ℝ) 1 := by
    intro l
    have h0 : tN 0 = 0 := by rw [htN 0 (Nat.zero_le _)]; exact ht0
    refine ⟨h0 ▸ htNm (Nat.zero_le l), ?_⟩
    by_cases hl : l ≤ k
    · rw [htN l hl]; exact le_trans (ht (Fin.le_last _)) hlast
    · have : tN l = t (Fin.last k) := by simp [tN, hl]
      rw [this]; exact hlast
  have hcoord : ∀ l < k, coordN (blockVec U p t n ω) l = (n : ℝ)⁻¹ *
      (∑ j ∈ Finset.Ioc (NcountNat (chain U ω) ⌊(n : ℝ) * tN l⌋₊)
        (NcountNat (chain U ω) ⌊(n : ℝ) * tN (l + 1)⌋₊), W (chain U ω) p j).toReal := by
    intro l hl
    simp only [coordN, dif_pos hl, blockVec_apply, blockSum, Ncount]
    rw [htN l hl.le, htN (l + 1) hl]
    rfl
  unfold psum
  rw [Finset.sum_congr rfl fun l hl => hcoord l (by simp at hl; omega), ← Finset.mul_sum,
    sum_blocks (chain U ω) p (fun l => ⌊(n : ℝ) * tN l⌋₊)
      (by show ⌊(n : ℝ) * tN 0⌋₊ = 0; rw [htN 0 (Nat.zero_le _)]; simp [ht0])
      (fun a b hab => Nat.floor_le_floor (mul_le_mul_of_nonneg_left (htNm hab) (Nat.cast_nonneg n)))
      (i + 1), Zbar_apply, clamp01_of_mem (by rw [← htN (i + 1) hi]; exact hmem _), htN (i + 1) hi]

end ReflectedRWLDP.SamplePath

end Sec_Upper37a

section Sec_Upper37b

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace ReflectedRWLDP.SamplePath

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The rate `Ĩ_𝐭(Y(t₁), …, Y(t_k))` of (3.12), with `Y(t₀)` replaced by `0`. -/
noncomputable def rateCumY (P : Measure Ω) (U : ℕ → Ω → ℝ) (p : ℝ) {k : ℕ}
    (t Y : Fin (k + 1) → ℝ) : ℝ≥0∞ :=
  if ∀ i : Fin k, lam P U p * (t i.succ - t i.castSucc) ≤
      Y i.succ - (if i.val = 0 then 0 else Y i.castSucc) then
    Bstar P U p 0 * ∑ i : Fin k, ENNReal.ofReal ((Y i.succ -
      (if i.val = 0 then 0 else Y i.castSucc) - lam P U p * (t i.succ - t i.castSucc)) ^ alpha p)
  else ⊤

/-- Joint lower semicontinuity of the finite-dimensional rates. -/
lemma rateCumY_le_of_tendsto (P : Measure Ω) (U : ℕ → Ω → ℝ) (p : ℝ) (hα : 0 < alpha p)
    (hBt : Bstar P U p 0 < ⊤) {k : ℕ} (t Y : Fin (k + 1) → ℝ) (tm : ℕ → Fin (k + 1) → ℝ)
    (xm : ℕ → NonnegVec k) (htm : ∀ j, Tendsto (fun m => tm m j) atTop (𝓝 (t j)))
    (hxm : ∀ i : Fin k, Tendsto (fun m => (xm m).1 i) atTop
      (𝓝 (Y i.succ - (if i.val = 0 then 0 else Y i.castSucc))))
    {c : ℝ≥0∞} (hle : ∀ m, rateBlock P U p (tm m) (xm m) ≤ c) :
    rateCumY P U p t Y ≤ c := by
  rcases eq_or_ne c ⊤ with hct | hct
  · rw [hct]; exact le_top
  set L := lam P U p
  set D : Fin k → ℝ := fun i => Y i.succ - (if i.val = 0 then 0 else Y i.castSucc)
  have hreg : ∀ m, ∀ i : Fin k, L * (tm m i.succ - tm m i.castSucc) ≤ (xm m).1 i := by
    intro m
    by_contra hc
    have := hle m
    unfold rateBlock at this
    rw [if_neg hc] at this
    exact hct (top_le_iff.mp this)
  have hΔ : ∀ i : Fin k, Tendsto (fun m => L * (tm m i.succ - tm m i.castSucc)) atTop
      (𝓝 (L * (t i.succ - t i.castSucc))) :=
    fun i => ((htm i.succ).sub (htm i.castSucc)).const_mul L
  have hregY : ∀ i : Fin k, L * (t i.succ - t i.castSucc) ≤ D i := fun i =>
    le_of_tendsto_of_tendsto' (hΔ i) (hxm i) fun m => hreg m i
  have hval : ∀ m, rateBlock P U p (tm m) (xm m) = Bstar P U p 0 * ∑ i : Fin k,
      ENNReal.ofReal ((max ((xm m).1 i - L * (tm m i.succ - tm m i.castSucc)) 0) ^ alpha p) := by
    intro m
    unfold rateBlock
    rw [if_pos (hreg m)]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [max_eq_left (by linarith [hreg m i])]
  have hY : rateCumY P U p t Y = Bstar P U p 0 * ∑ i : Fin k,
      ENNReal.ofReal ((max (D i - L * (t i.succ - t i.castSucc)) 0) ^ alpha p) := by
    unfold rateCumY
    rw [if_pos hregY]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [max_eq_left (by linarith [hregY i])]
  have hlim : Tendsto (fun m => rateBlock P U p (tm m) (xm m)) atTop
      (𝓝 (rateCumY P U p t Y)) := by
    simp_rw [hval]
    rw [hY]
    apply ENNReal.Tendsto.const_mul _ (Or.inr hBt.ne)
    apply tendsto_finset_sum
    intro i _
    apply (ENNReal.continuous_ofReal.tendsto _).comp
    apply ((Real.continuous_rpow_const hα.le).tendsto _).comp
    exact ((continuous_id.max continuous_const).tendsto _).comp ((hxm i).sub (hΔ i))
  exact le_of_tendsto' hlim hle

lemma coord_eq_psum_sub {k : ℕ} (x : NonnegVec k) (i : Fin k) :
    x.1 i = psum x i - (if i.val = 0 then 0 else psum x (i.val - 1)) := by
  have hc : coordN x i = x.1 i := by simp [coordN]
  split_ifs with h0
  · simp only [psum, h0, zero_add, Finset.sum_range_one, sub_zero]
    rw [← hc, h0]
  · have hs : ∑ l ∈ Finset.range (i.val + 1), coordN x l =
        ∑ l ∈ Finset.range (i.val - 1 + 1), coordN x l + coordN x i := by
      rw [Nat.sub_add_cancel (by omega : 1 ≤ i.val)]; exact Finset.sum_range_succ _ _
    unfold psum; rw [hs, hc]; ring

/-- The upper bound hypothesis (from Lemma 3.3) for a fixed grid. -/
def UpperFD (P : Measure Ω) (U : ℕ → Ω → ℝ) (p : ℝ) : Prop :=
  ∀ (k : ℕ), 0 < k → ∀ (t : Fin (k + 1) → ℝ), t 0 = 0 → StrictMono t → t (Fin.last k) ≤ 1 →
    ∀ F : Set (NonnegVec k), MFGLimit.LDP.IsClosedD edist F →
      limsup (fun n : ℕ => speedLog ((n : ℝ) ^ alpha p) (P {ω | blockVec U p t n ω ∈ F})) atTop ≤
        -(((⨅ x ∈ F, rateBlock P U p t x : ℝ≥0∞)) : EReal)

/-- **Local estimate** for `Z̄_n` near a nondecreasing path `ξ` at which some finite-dimensional
rate exceeds `c' > c₀`. -/
theorem local_est {P : Measure Ω} {U : ℕ → Ω → ℝ} {p : ℝ} (h : Standing P U p)
    (hUp : UpperFD P U p) (hBt : Bstar P U p 0 < ⊤) (ξ : DPath 1)
    (hξm : MonotoneOn ξ (Icc 0 1)) (hξ0 : 0 ≤ ξ 0) {k : ℕ} (hk : 0 < k) (t : Fin (k + 1) → ℝ)
    (ht0 : t 0 = 0) (ht : StrictMono t) (hlast : t (Fin.last k) ≤ 1) {c0 c' : ℝ}
    (hcc : c0 < c') (hrate : ENNReal.ofReal c' < rateCumY P U p t (fun j => ξ (t j))) :
    ∃ r > 0, ∀ᶠ n : ℕ in atTop,
      speedLog ((n : ℝ) ^ alpha p) (P {ω | dM1 (Zbar U p n ω) ξ < ENNReal.ofReal r}) ≤
        ((-c0 : ℝ) : EReal) := by
  have hα := alpha_pos' h.p_pos
  have hs : Tendsto (fun n : ℕ => (n : ℝ) ^ alpha p) atTop atTop :=
    (tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop
  have hs0 : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) ^ alpha p := hs.eventually_gt_atTop 0
  have htm : ∀ j : Fin (k + 1), t j ∈ Icc (0:ℝ) 1 := fun j =>
    ⟨ht0 ▸ ht.monotone (Fin.zero_le j), le_trans (ht.monotone (Fin.le_last j)) hlast⟩
  obtain ⟨ρ, hρ, hgap, hend⟩ := exists_gap (Finset.univ.image t)
  -- the shifted grids
  set τ : ℝ → Fin (k + 1) → ℝ := fun r j => if j = 0 then 0 else if t j = 1 then 1 else t j + r
  have hτpos : ∀ r, 0 < r → ∀ j : Fin (k + 1), j ≠ 0 → t j < τ r j ∨ t j = 1 ∧ τ r j = 1 := by
    intro r hr j hj
    simp only [τ, if_neg hj]
    split_ifs with h1
    · right; exact ⟨h1, rfl⟩
    · left; linarith
  have hτlt1 : ∀ r, 0 < r → r < ρ → ∀ j : Fin (k + 1), t j < 1 → t j + r < 1 := by
    intro r hr hrρ j hj
    have := hend (t j) (Finset.mem_image_of_mem t (Finset.mem_univ j)) hj
    linarith
  have hτmono : ∀ r, 0 < r → r < ρ → StrictMono (τ r) := by
    intro r hr hrρ j j' hjj'
    have htt := ht hjj'
    have hj' : j' ≠ 0 := by intro h; rw [h] at hjj'; exact absurd hjj' (Fin.not_lt_zero _)
    simp only [τ, if_neg hj']
    by_cases hj : j = 0
    · simp only [hj, if_true]
      split_ifs with h1
      · exact one_pos
      · rw [hj] at htt; rw [ht0] at htt; linarith
    · simp only [if_neg hj]
      have htj1 : t j < 1 := lt_of_lt_of_le htt (htm j').2
      rw [if_neg htj1.ne]
      split_ifs with h1
      · exact hτlt1 r hr hrρ j htj1
      · linarith
  have hτ0 : ∀ r, τ r 0 = 0 := fun r => by simp [τ]
  have hτlast : ∀ r, 0 < r → r < ρ → τ r (Fin.last k) ≤ 1 := by
    intro r hr hrρ
    have hl0 : Fin.last k ≠ 0 := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    simp only [τ, if_neg hl0]
    split_ifs with h1
    · exact le_rfl
    · exact (hτlt1 r hr hrρ _ (lt_of_le_of_ne hlast h1)).le
  -- the closed sets
  set tN : ℕ → ℝ := fun l => if hl : l ≤ k then t ⟨l, by omega⟩ else 1
  have htN : ∀ l (hl : l ≤ k), tN l = t ⟨l, by omega⟩ := fun l hl => by simp [tN, hl]
  set lo : ℝ → ℕ → ℝ := fun r i => ξ (tN (i + 1)) - r
  set hi : ℝ → ℕ → ℝ := fun r i => if tN (i + 1) = 1 then ξ 1 + r else ξ (tN (i + 1) + 2 * r) + r
  set G : ℝ → Set (NonnegVec k) := fun r => {x | ∀ i < k, psum x i ∈ Icc (lo r i) (hi r i)}
  -- the rate is large on `G r` for small `r`
  have hbig : ∃ r, 0 < r ∧ r < ρ ∧ ∀ x ∈ G r, ENNReal.ofReal c' ≤ rateBlock P U p (τ r) x := by
    by_contra hcon
    push Not at hcon
    set rm : ℕ → ℝ := fun m => ρ / (2 * (m + 2))
    have hrm : ∀ m, 0 < rm m ∧ rm m < ρ := fun m => by
      constructor
      · positivity
      · simp only [rm]; rw [div_lt_iff₀ (by positivity)]; nlinarith
    have hrm0 : Tendsto rm atTop (𝓝 0) := tendsto_const_nhds.div_atTop (by
      have : Tendsto (fun m : ℕ => ((m : ℝ) + 2)) atTop atTop :=
        tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
      exact this.const_mul_atTop (by norm_num))
    have hrm0' : Tendsto rm atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hrm0
        (Eventually.of_forall fun m => (hrm m).1)
    choose xm hxmG hxmlt using fun m => hcon (rm m) (hrm m).1 (hrm m).2
    have hps : ∀ i < k, Tendsto (fun m => psum (xm m) i) atTop (𝓝 (ξ (tN (i + 1)))) := by
      intro i hik
      have hlo : Tendsto (fun m => lo (rm m) i) atTop (𝓝 (ξ (tN (i + 1)))) := by
        have := (tendsto_const_nhds (x := ξ (tN (i + 1)))).sub hrm0
        simpa [lo] using this
      have hhi : Tendsto (fun m => hi (rm m) i) atTop (𝓝 (ξ (tN (i + 1)))) := by
        simp only [hi]
        by_cases h1 : tN (i + 1) = 1
        · simp only [h1, if_true]
          have := (tendsto_const_nhds (x := ξ 1)).add hrm0
          simpa using this
        · simp only [h1, if_false]
          have hmem : tN (i + 1) ∈ Icc (0:ℝ) 1 := by rw [htN (i + 1) hik]; exact htm _
          have h2 : Tendsto (fun m => 2 * rm m) atTop (𝓝[>] 0) := by
            have := (hrm0.const_mul 2)
            rw [mul_zero] at this
            exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ this
              (Eventually.of_forall fun m => by have := (hrm m).1; simp only [mem_Ioi]; linarith)
          have := ((tendsto_right_shift ξ hmem).comp h2).add hrm0
          simpa using this
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi
        (fun m => (hxmG m i hik).1) (fun m => (hxmG m i hik).2)
    have hle := rateCumY_le_of_tendsto P U p hα hBt t (fun j => ξ (t j)) (fun m => τ (rm m)) xm
      (fun j => by
        simp only [τ]
        by_cases hj : j = 0
        · simp only [hj, if_true, ht0]; exact tendsto_const_nhds
        · simp only [if_neg hj]
          by_cases h1 : t j = 1
          · simp only [h1, if_true]; exact tendsto_const_nhds
          · simp only [h1, if_false]
            have := (tendsto_const_nhds (x := t j)).add hrm0
            simpa using this)
      (fun i => by
        simp_rw [coord_eq_psum_sub]
        have e1 := hps i.val i.2
        rw [htN _ (by omega)] at e1
        have e1' : Tendsto (fun m => psum (xm m) i.val) atTop (𝓝 (ξ (t i.succ))) := by
          exact e1
        split_ifs with h0
        · simpa using e1'
        · have e2 := hps (i.val - 1) (by omega)
          rw [htN _ (by omega)] at e2
          have e2' : Tendsto (fun m => psum (xm m) (i.val - 1)) atTop (𝓝 (ξ (t i.castSucc))) := by
            have hfe : (⟨i.val - 1 + 1, by omega⟩ : Fin (k + 1)) = i.castSucc :=
              Fin.ext (by simp only [Fin.val_castSucc]; omega)
            rw [hfe] at e2; exact e2
          exact e1'.sub e2')
      (fun m => (hxmlt m).le)
    exact absurd hle (not_le.mpr hrate)
  obtain ⟨r, hr, hrρ, hrG⟩ := hbig
  refine ⟨r, hr, ?_⟩
  have hup := hUp k hk (τ r) (hτ0 r) (hτmono r hr hrρ) (hτlast r hr hrρ) (G r)
    (isClosedD_psum_box (lo r) (hi r))
  have hinf : ENNReal.ofReal c' ≤ ⨅ x ∈ G r, rateBlock P U p (τ r) x := le_iInf₂ hrG
  have hlt : limsup (fun n : ℕ => speedLog ((n : ℝ) ^ alpha p)
      (P {ω | blockVec U p (τ r) n ω ∈ G r})) atTop < ((-c0 : ℝ) : EReal) := by
    refine lt_of_le_of_lt hup (lt_of_le_of_lt (EReal.neg_le_neg_iff.mpr
      (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hinf)) ?_)
    rcases le_or_gt 0 c' with hc | hc
    · rw [EReal.coe_ennreal_ofReal, max_eq_left hc, ← EReal.coe_neg]
      exact EReal.coe_lt_coe_iff.mpr (by linarith)
    · rw [ENNReal.ofReal_of_nonpos hc.le]
      simp only [EReal.coe_ennreal_zero, neg_zero]
      exact_mod_cast (by linarith : (0:ℝ) < -c0)
  filter_upwards [eventually_lt_of_limsup_lt hlt, eventually_ge_atTop 1, hs0] with n hn hn1 hsn
  refine le_trans (speedLog_mono hsn (measure_mono ?_)) hn.le
  intro ω hω
  simp only [mem_setOf_eq] at hω ⊢
  intro i hik
  rw [psum_blockVec U p (τ r) (hτ0 r) (hτmono r hr hrρ).monotone (hτlast r hr hrρ) n ω i hik]
  obtain ⟨hb1, hb2, hb3⟩ := bounds_of_dM1_lt zero_le_one (Zbar_monotoneOn U p n ω)
    (Zbar_nonneg U p n ω 0) hξm hξ0 hω
  have hj0 : (⟨i + 1, by omega⟩ : Fin (k + 1)) ≠ 0 := by
    intro h; have := congrArg Fin.val h; simp at this
  have htj := htm ⟨i + 1, by omega⟩
  simp only [lo, hi, htN (i + 1) (by omega)]
  simp only [τ, if_neg hj0]
  split_ifs with h1
  · rw [abs_lt] at hb3; exact ⟨by rw [h1]; linarith, by linarith⟩
  · have hmem : t ⟨i + 1, by omega⟩ + r ∈ Icc (0:ℝ) 1 :=
      ⟨by linarith [htj.1], (hτlt1 r hr hrρ _ (lt_of_le_of_ne htj.2 h1)).le⟩
    have e1 := hb2 _ hmem (by linarith [htj.1])
    have e2 := hb1 _ hmem
    rw [add_sub_cancel_right] at e1
    rw [show t ⟨i + 1, by omega⟩ + r + r = t ⟨i + 1, by omega⟩ + 2 * r by ring] at e2
    exact ⟨e1, e2⟩

end ReflectedRWLDP.SamplePath

end Sec_Upper37b

section Sec_Upper37c

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace ReflectedRWLDP.SamplePath

variable {Ω : Type*} [MeasurableSpace Ω]

lemma psum_zero {k : ℕ} (x : NonnegVec k) (hk : 0 < k) : psum x 0 = x.1 ⟨0, hk⟩ := by
  simp [psum, coordN, hk]

/-- **Upper bound of Lemma 3.7** from the finite-dimensional upper bounds (Lemma 3.3), Helly
compactness, the variational formula of Lemma 3.5 and `0 < B*₀ < ∞`. -/
theorem zbar_upper_of {P : Measure Ω} {U : ℕ → Ω → ℝ} {p : ℝ} (h : Standing P U p)
    (hUp : UpperFD P U p) (hB0 : 0 < Bstar P U p 0) (hBt : Bstar P U p 0 < ⊤)
    (hK1 : ∀ (u : ℕ → DPath 1) (M : ℝ), (∀ n, MonotoneOn (u n) (Icc 0 1)) → (∀ n, 0 ≤ u n 0) →
      (∀ n, u n 1 ≤ M) →
      ∃ ζ : DPath 1, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n => dM1 (u (φ n)) ζ) atTop (𝓝 0))
    (h35 : ∀ ξ : DPath 1, rateY P U p ξ ≤
      ⨆ (k : ℕ) (t : Fin (k + 1) → ℝ) (_ : 0 < k ∧ t 0 = 0 ∧ StrictMono t ∧ t (Fin.last k) ≤ 1),
        rateCumY P U p t (fun j => ξ (t j)))
    (F : Set (DPath 1)) (hF : MFGLimit.LDP.IsClosedD dM1 F) :
    limsup (fun n : ℕ => speedLog ((n : ℝ) ^ alpha p) (P {ω | Zbar U p n ω ∈ F})) atTop ≤
      -(((⨅ ξ ∈ F, rateY P U p ξ : ℝ≥0∞)) : EReal) := by
  haveI := h.isProbability
  have hα := alpha_pos' h.p_pos
  have hs : Tendsto (fun n : ℕ => (n : ℝ) ^ alpha p) atTop atTop :=
    (tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop
  have hs0 : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) ^ alpha p := hs.eventually_gt_atTop 0
  have hBr : 0 < (Bstar P U p 0).toReal := ENNReal.toReal_pos hB0.ne' hBt.ne
  have hle0 : limsup (fun n : ℕ => speedLog ((n : ℝ) ^ alpha p)
      (P {ω | Zbar U p n ω ∈ F})) atTop ≤ 0 := by
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards with n
    exact speedLog_le_zero (Real.rpow_nonneg (Nat.cast_nonneg n) _) prob_le_one
  apply le_neg_coe_of_forall hle0
  intro c0 hc0 hcL
  apply EReal.le_of_forall_lt_iff_le.mp
  intro z hz
  have hδ : 0 < z + c0 := by have := EReal.coe_lt_coe_iff.mp hz; linarith
  set δ := z + c0
  -- exponential tightness through the one-block vector `Z̄_n(1)`
  set L := lam P U p
  have hL : 0 ≤ L := lam_nonneg P U p
  set Y := ((c0 + 1) / (Bstar P U p 0).toReal) ^ (alpha p)⁻¹
  have hY : 0 ≤ Y := Real.rpow_nonneg (by positivity) _
  set M := L + Y + 1
  set t1 : Fin 2 → ℝ := ![0, 1]
  have ht1 : StrictMono t1 := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [t1]
  set Ft : Set (NonnegVec 1) := {x | M ≤ x.1 0}
  have hFt : MFGLimit.LDP.IsClosedD edist Ft := by
    intro x hx
    simp only [Ft, mem_compl_iff, mem_setOf_eq, not_le] at hx
    refine ⟨ENNReal.ofReal (M - x.1 0), ENNReal.ofReal_pos.mpr (sub_pos.mpr hx), fun y hy => ?_⟩
    simp only [mem_setOf_eq] at hy
    simp only [Ft, mem_compl_iff, mem_setOf_eq, not_le]
    have := coord_lt_of_edist_lt hy 0
    rw [abs_lt] at this
    linarith
  have hrateFt : ∀ x ∈ Ft, ENNReal.ofReal (c0 + 1) ≤ rateBlock P U p t1 x := by
    intro x hx
    simp only [Ft, mem_setOf_eq] at hx
    have hΔ : ∀ i : Fin 1, t1 i.succ - t1 i.castSucc = 1 := fun i => by
      fin_cases i; simp [t1]
    have hreg : ∀ i : Fin 1, L * (t1 i.succ - t1 i.castSucc) ≤ x.1 i := fun i => by
      fin_cases i; rw [hΔ]; simp only [mul_one, Fin.zero_eta]; linarith
    rw [rateBlock_eq_rate32 P U p t1 x hreg, ← ENNReal.ofReal_toReal (rate32_ne_top P U p t1 hBt _)]
    apply ENNReal.ofReal_le_ofReal
    rw [rate32_toReal, Fin.sum_univ_one, hΔ]
    have hY' : Y ^ alpha p = (c0 + 1) / (Bstar P U p 0).toReal :=
      Real.rpow_inv_rpow (by positivity) hα.ne'
    have hterm : Y ^ alpha p ≤ (max (x.1 0 - L * 1) 0) ^ alpha p :=
      Real.rpow_le_rpow hY (le_max_of_le_left (by linarith)) hα.le
    calc c0 + 1 = (Bstar P U p 0).toReal * Y ^ alpha p := by rw [hY']; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hterm hBr.le
  have htight : ∀ᶠ n : ℕ in atTop,
      speedLog ((n : ℝ) ^ alpha p) (P {ω | blockVec U p t1 n ω ∈ Ft}) ≤ ((-c0 : ℝ) : EReal) := by
    have h1 := hUp 1 one_pos t1 (by simp [t1]) ht1 (by simp [t1]) Ft hFt
    have hinf : ENNReal.ofReal (c0 + 1) ≤ ⨅ x ∈ Ft, rateBlock P U p t1 x := le_iInf₂ hrateFt
    have h2 : limsup (fun n : ℕ => speedLog ((n : ℝ) ^ alpha p)
        (P {ω | blockVec U p t1 n ω ∈ Ft})) atTop < ((-c0 : ℝ) : EReal) := by
      refine lt_of_le_of_lt h1 (lt_of_le_of_lt (EReal.neg_le_neg_iff.mpr
        (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hinf)) ?_)
      rw [EReal.coe_ennreal_ofReal, max_eq_left (by linarith), ← EReal.coe_neg]
      exact EReal.coe_lt_coe_iff.mpr (by linarith)
    filter_upwards [eventually_lt_of_limsup_lt h2] with n hn using hn.le
  -- the compact part
  letI := dM1Space
  set K : Set (DPath 1) := F ∩ {ξ | MonotoneOn ξ (Icc 0 1) ∧ 0 ≤ ξ 0 ∧ ξ 1 ≤ M}
  have hKc : IsCompact K := by
    apply IsSeqCompact.isCompact
    intro u hu
    obtain ⟨ζ, φ, hφ, hlim⟩ := hK1 u M (fun n => (hu n).2.1) (fun n => (hu n).2.2.1)
      (fun n => (hu n).2.2.2)
    have hev : ∀ ε > (0 : ℝ≥0∞), ∃ n, dM1 (u (φ n)) ζ < ε := fun ε hε =>
      (hlim.eventually (gt_mem_nhds hε)).exists
    have hmono := mono_of_dM1_approx zero_le_one (fun d hd => by
      obtain ⟨n, hn⟩ := hev _ (ENNReal.ofReal_pos.mpr hd)
      exact ⟨u (φ n), (hu (φ n)).2.1, (hu (φ n)).2.2.1, hn⟩)
    refine ⟨ζ, ⟨?_, hmono.1, hmono.2, ?_⟩, φ, hφ, tendsto_iff_edist_tendsto_0.mpr hlim⟩
    · by_contra hx
      obtain ⟨ε, hε, hball⟩ := hF ζ hx
      obtain ⟨n, hn⟩ := hev ε hε
      exact hball (show dM1 ζ (u (φ n)) < ε by rwa [dM1_comm]) (hu (φ n)).1
    · apply le_of_forall_pos_lt_add
      intro d hd
      obtain ⟨n, hn⟩ := hev _ (ENNReal.ofReal_pos.mpr hd)
      have hb := (bounds_of_dM1_lt zero_le_one (hu (φ n)).2.1 (hu (φ n)).2.2.1 hmono.1 hmono.2
        hn).2.2
      rw [abs_lt] at hb
      linarith [(hu (φ n)).2.2.2]
  -- local estimates
  have hloc : ∀ ξ ∈ K, ∃ r : ℝ, 0 < r ∧ ∀ᶠ n : ℕ in atTop,
      speedLog ((n : ℝ) ^ alpha p) (P {ω | dM1 (Zbar U p n ω) ξ < ENNReal.ofReal r}) ≤
        ((-c0 : ℝ) : EReal) := by
    intro ξ hξK
    have hIx : ENNReal.ofReal c0 < rateY P U p ξ := lt_of_lt_of_le hcL (iInf₂_le ξ hξK.1)
    obtain ⟨c', hc'0, hc0c', hc'⟩ := ENNReal.lt_iff_exists_real_btwn.mp hIx
    have hcc : c0 < c' := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hc0).mp hc0c'
    obtain ⟨k, hk⟩ := lt_iSup_iff.mp (lt_of_lt_of_le hc' (h35 ξ))
    obtain ⟨t, ht⟩ := lt_iSup_iff.mp hk
    obtain ⟨⟨hk0, ht0, htm, hlast⟩, hlt⟩ := lt_iSup_iff.mp ht
    obtain ⟨r, hr, hev⟩ := local_est h hUp hBt ξ hξK.2.1 hξK.2.2.1 hk0 t ht0 htm hlast hcc hlt
    exact ⟨r, hr, hev⟩
  choose! r hr hrb using hloc
  obtain ⟨T, hTK, hcover⟩ := hKc.elim_nhds_subcover
    (fun ξ => EMetric.ball ξ (ENNReal.ofReal (r ξ)))
    (fun ξ hξ => EMetric.ball_mem_nhds ξ (ENNReal.ofReal_pos.mpr (hr ξ hξ)))
  have hA := speedLog_sum_le T hs (fun ξ hξ => hrb ξ (hTK ξ hξ)) (C' := -c0 + δ / 2)
    (by linarith)
  have hB := speedLog_sum_le (Finset.univ : Finset (Fin 1)) hs (fun _ _ => htight)
    (C' := -c0 + δ / 2) (by linarith)
  have hAB := speedLog_sum_le (Finset.univ : Finset (Fin 2)) hs
    (b := ![fun n : ℕ => ∑ ξ ∈ T, P {ω | dM1 (Zbar U p n ω) ξ < ENNReal.ofReal (r ξ)},
      fun n : ℕ => ∑ _i : Fin 1, P {ω | blockVec U p t1 n ω ∈ Ft}])
    (C := -c0 + δ / 2) (fun j _ => by
      fin_cases j
      · simpa using hA
      · simpa using hB) (C' := -c0 + δ) (by linarith)
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [hAB, eventually_ge_atTop 1, hs0] with n hn hn1 hsn
  refine le_trans (speedLog_mono hsn ?_) (le_trans hn (le_of_eq (by simp only [δ]; ring_nf)))
  rw [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Finset.univ_unique,
    Finset.sum_singleton]
  calc P {ω | Zbar U p n ω ∈ F}
      ≤ P ((⋃ ξ ∈ T, {ω | dM1 (Zbar U p n ω) ξ < ENNReal.ofReal (r ξ)}) ∪
          {ω | blockVec U p t1 n ω ∈ Ft}) := by
        apply measure_mono
        intro ω hω
        simp only [mem_setOf_eq] at hω
        by_cases hMω : (Zbar U p n ω : ℝ → ℝ) 1 ≤ M
        · left
          have := hcover ⟨hω, Zbar_monotoneOn U p n ω, Zbar_nonneg U p n ω 0, hMω⟩
          simp only [mem_iUnion, EMetric.mem_ball] at this
          simp only [mem_iUnion, mem_setOf_eq]
          obtain ⟨ξ, hξT, hξ⟩ := this
          exact ⟨ξ, hξT, hξ⟩
        · right
          push Not at hMω
          simp only [Ft, mem_setOf_eq]
          have := psum_blockVec U p t1 (by simp [t1]) ht1.monotone (by simp [t1]) n ω 0 one_pos
          rw [psum_zero _ one_pos] at this
          show M ≤ (blockVec U p t1 n ω).1 ⟨0, one_pos⟩
          rw [this]
          have h1 : t1 ⟨0 + 1, by omega⟩ = 1 := by simp [t1]
          rw [h1]; exact hMω.le
    _ ≤ P (⋃ ξ ∈ T, {ω | dM1 (Zbar U p n ω) ξ < ENNReal.ofReal (r ξ)}) +
          P {ω | blockVec U p t1 n ω ∈ Ft} := measure_union_le _ _
    _ ≤ _ := add_le_add (measure_biUnion_finset_le _ _) le_rfl

end ReflectedRWLDP.SamplePath

end Sec_Upper37c

section Sec_Upper37d

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace ReflectedRWLDP.SamplePath

variable {Ω : Type*} [MeasurableSpace Ω]

/-- `vec k τ n ω` is the increment vector of the path `Y n ω` along the grid `τ`: its partial sums
are the values of `Y n ω` at the grid points (for `n ≥ 1`). -/
def GridVec (Y : ℕ → Ω → DPath 1) (vec : (k : ℕ) → (Fin (k + 1) → ℝ) → ℕ → Ω → NonnegVec k) :
    Prop :=
  ∀ (k : ℕ) (τ : Fin (k + 1) → ℝ), τ 0 = 0 → StrictMono τ → τ (Fin.last k) ≤ 1 →
    ∀ n, 1 ≤ n → ∀ ω (i : ℕ) (hi : i < k), psum (vec k τ n ω) i = (Y n ω : ℝ → ℝ) (τ ⟨i + 1, by omega⟩)

/-- Finite-dimensional upper bounds for the increment vectors. -/
def UpperFDg (P : Measure Ω) (U : ℕ → Ω → ℝ) (p : ℝ)
    (vec : (k : ℕ) → (Fin (k + 1) → ℝ) → ℕ → Ω → NonnegVec k) : Prop :=
  ∀ (k : ℕ), 0 < k → ∀ (t : Fin (k + 1) → ℝ), t 0 = 0 → StrictMono t → t (Fin.last k) ≤ 1 →
    ∀ F : Set (NonnegVec k), MFGLimit.LDP.IsClosedD edist F →
      limsup (fun n : ℕ => speedLog ((n : ℝ) ^ alpha p) (P {ω | vec k t n ω ∈ F})) atTop ≤
        -(((⨅ x ∈ F, rateBlock P U p t x : ℝ≥0∞)) : EReal)

/-- **Local estimate** for a nondecreasing process `Y_n` near a nondecreasing path `ξ` at which some finite-dimensional
rate exceeds `c' > c₀`. -/
theorem local_est_gen {P : Measure Ω} {U : ℕ → Ω → ℝ} {p : ℝ} (h : Standing P U p)
    {Y : ℕ → Ω → DPath 1} {vec : (k : ℕ) → (Fin (k + 1) → ℝ) → ℕ → Ω → NonnegVec k}
    (hYm : ∀ n, 1 ≤ n → ∀ ω, MonotoneOn (Y n ω) (Icc 0 1)) (hY0 : ∀ n, 1 ≤ n → ∀ ω, 0 ≤ Y n ω 0)
    (hvec : GridVec Y vec) (hUp : UpperFDg P U p vec) (hBt : Bstar P U p 0 < ⊤) (ξ : DPath 1)
    (hξm : MonotoneOn ξ (Icc 0 1)) (hξ0 : 0 ≤ ξ 0) {k : ℕ} (hk : 0 < k) (t : Fin (k + 1) → ℝ)
    (ht0 : t 0 = 0) (ht : StrictMono t) (hlast : t (Fin.last k) ≤ 1) {c0 c' : ℝ}
    (hcc : c0 < c') (hrate : ENNReal.ofReal c' < rateCumY P U p t (fun j => ξ (t j))) :
    ∃ r > 0, ∀ᶠ n : ℕ in atTop,
      speedLog ((n : ℝ) ^ alpha p) (P {ω | dM1 (Y n ω) ξ < ENNReal.ofReal r}) ≤
        ((-c0 : ℝ) : EReal) := by
  have hα := alpha_pos' h.p_pos
  have hs : Tendsto (fun n : ℕ => (n : ℝ) ^ alpha p) atTop atTop :=
    (tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop
  have hs0 : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) ^ alpha p := hs.eventually_gt_atTop 0
  have htm : ∀ j : Fin (k + 1), t j ∈ Icc (0:ℝ) 1 := fun j =>
    ⟨ht0 ▸ ht.monotone (Fin.zero_le j), le_trans (ht.monotone (Fin.le_last j)) hlast⟩
  obtain ⟨ρ, hρ, hgap, hend⟩ := exists_gap (Finset.univ.image t)
  -- the shifted grids
  set τ : ℝ → Fin (k + 1) → ℝ := fun r j => if j = 0 then 0 else if t j = 1 then 1 else t j + r
  have hτpos : ∀ r, 0 < r → ∀ j : Fin (k + 1), j ≠ 0 → t j < τ r j ∨ t j = 1 ∧ τ r j = 1 := by
    intro r hr j hj
    simp only [τ, if_neg hj]
    split_ifs with h1
    · right; exact ⟨h1, rfl⟩
    · left; linarith
  have hτlt1 : ∀ r, 0 < r → r < ρ → ∀ j : Fin (k + 1), t j < 1 → t j + r < 1 := by
    intro r hr hrρ j hj
    have := hend (t j) (Finset.mem_image_of_mem t (Finset.mem_univ j)) hj
    linarith
  have hτmono : ∀ r, 0 < r → r < ρ → StrictMono (τ r) := by
    intro r hr hrρ j j' hjj'
    have htt := ht hjj'
    have hj' : j' ≠ 0 := by intro h; rw [h] at hjj'; exact absurd hjj' (Fin.not_lt_zero _)
    simp only [τ, if_neg hj']
    by_cases hj : j = 0
    · simp only [hj, if_true]
      split_ifs with h1
      · exact one_pos
      · rw [hj] at htt; rw [ht0] at htt; linarith
    · simp only [if_neg hj]
      have htj1 : t j < 1 := lt_of_lt_of_le htt (htm j').2
      rw [if_neg htj1.ne]
      split_ifs with h1
      · exact hτlt1 r hr hrρ j htj1
      · linarith
  have hτ0 : ∀ r, τ r 0 = 0 := fun r => by simp [τ]
  have hτlast : ∀ r, 0 < r → r < ρ → τ r (Fin.last k) ≤ 1 := by
    intro r hr hrρ
    have hl0 : Fin.last k ≠ 0 := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    simp only [τ, if_neg hl0]
    split_ifs with h1
    · exact le_rfl
    · exact (hτlt1 r hr hrρ _ (lt_of_le_of_ne hlast h1)).le
  -- the closed sets
  set tN : ℕ → ℝ := fun l => if hl : l ≤ k then t ⟨l, by omega⟩ else 1
  have htN : ∀ l (hl : l ≤ k), tN l = t ⟨l, by omega⟩ := fun l hl => by simp [tN, hl]
  set lo : ℝ → ℕ → ℝ := fun r i => ξ (tN (i + 1)) - r
  set hi : ℝ → ℕ → ℝ := fun r i => if tN (i + 1) = 1 then ξ 1 + r else ξ (tN (i + 1) + 2 * r) + r
  set G : ℝ → Set (NonnegVec k) := fun r => {x | ∀ i < k, psum x i ∈ Icc (lo r i) (hi r i)}
  -- the rate is large on `G r` for small `r`
  have hbig : ∃ r, 0 < r ∧ r < ρ ∧ ∀ x ∈ G r, ENNReal.ofReal c' ≤ rateBlock P U p (τ r) x := by
    by_contra hcon
    push Not at hcon
    set rm : ℕ → ℝ := fun m => ρ / (2 * (m + 2))
    have hrm : ∀ m, 0 < rm m ∧ rm m < ρ := fun m => by
      constructor
      · positivity
      · simp only [rm]; rw [div_lt_iff₀ (by positivity)]; nlinarith
    have hrm0 : Tendsto rm atTop (𝓝 0) := tendsto_const_nhds.div_atTop (by
      have : Tendsto (fun m : ℕ => ((m : ℝ) + 2)) atTop atTop :=
        tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
      exact this.const_mul_atTop (by norm_num))
    have hrm0' : Tendsto rm atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hrm0
        (Eventually.of_forall fun m => (hrm m).1)
    choose xm hxmG hxmlt using fun m => hcon (rm m) (hrm m).1 (hrm m).2
    have hps : ∀ i < k, Tendsto (fun m => psum (xm m) i) atTop (𝓝 (ξ (tN (i + 1)))) := by
      intro i hik
      have hlo : Tendsto (fun m => lo (rm m) i) atTop (𝓝 (ξ (tN (i + 1)))) := by
        have := (tendsto_const_nhds (x := ξ (tN (i + 1)))).sub hrm0
        simpa [lo] using this
      have hhi : Tendsto (fun m => hi (rm m) i) atTop (𝓝 (ξ (tN (i + 1)))) := by
        simp only [hi]
        by_cases h1 : tN (i + 1) = 1
        · simp only [h1, if_true]
          have := (tendsto_const_nhds (x := ξ 1)).add hrm0
          simpa using this
        · simp only [h1, if_false]
          have hmem : tN (i + 1) ∈ Icc (0:ℝ) 1 := by rw [htN (i + 1) hik]; exact htm _
          have h2 : Tendsto (fun m => 2 * rm m) atTop (𝓝[>] 0) := by
            have := (hrm0.const_mul 2)
            rw [mul_zero] at this
            exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ this
              (Eventually.of_forall fun m => by have := (hrm m).1; simp only [mem_Ioi]; linarith)
          have := ((tendsto_right_shift ξ hmem).comp h2).add hrm0
          simpa using this
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi
        (fun m => (hxmG m i hik).1) (fun m => (hxmG m i hik).2)
    have hle := rateCumY_le_of_tendsto P U p hα hBt t (fun j => ξ (t j)) (fun m => τ (rm m)) xm
      (fun j => by
        simp only [τ]
        by_cases hj : j = 0
        · simp only [hj, if_true, ht0]; exact tendsto_const_nhds
        · simp only [if_neg hj]
          by_cases h1 : t j = 1
          · simp only [h1, if_true]; exact tendsto_const_nhds
          · simp only [h1, if_false]
            have := (tendsto_const_nhds (x := t j)).add hrm0
            simpa using this)
      (fun i => by
        simp_rw [coord_eq_psum_sub]
        have e1 := hps i.val i.2
        rw [htN _ (by omega)] at e1
        have e1' : Tendsto (fun m => psum (xm m) i.val) atTop (𝓝 (ξ (t i.succ))) := by
          exact e1
        split_ifs with h0
        · simpa using e1'
        · have e2 := hps (i.val - 1) (by omega)
          rw [htN _ (by omega)] at e2
          have e2' : Tendsto (fun m => psum (xm m) (i.val - 1)) atTop (𝓝 (ξ (t i.castSucc))) := by
            have hfe : (⟨i.val - 1 + 1, by omega⟩ : Fin (k + 1)) = i.castSucc :=
              Fin.ext (by simp only [Fin.val_castSucc]; omega)
            rw [hfe] at e2; exact e2
          exact e1'.sub e2')
      (fun m => (hxmlt m).le)
    exact absurd hle (not_le.mpr hrate)
  obtain ⟨r, hr, hrρ, hrG⟩ := hbig
  refine ⟨r, hr, ?_⟩
  have hup := hUp k hk (τ r) (hτ0 r) (hτmono r hr hrρ) (hτlast r hr hrρ) (G r)
    (isClosedD_psum_box (lo r) (hi r))
  have hinf : ENNReal.ofReal c' ≤ ⨅ x ∈ G r, rateBlock P U p (τ r) x := le_iInf₂ hrG
  have hlt : limsup (fun n : ℕ => speedLog ((n : ℝ) ^ alpha p)
      (P {ω | vec k (τ r) n ω ∈ G r})) atTop < ((-c0 : ℝ) : EReal) := by
    refine lt_of_le_of_lt hup (lt_of_le_of_lt (EReal.neg_le_neg_iff.mpr
      (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hinf)) ?_)
    rcases le_or_gt 0 c' with hc | hc
    · rw [EReal.coe_ennreal_ofReal, max_eq_left hc, ← EReal.coe_neg]
      exact EReal.coe_lt_coe_iff.mpr (by linarith)
    · rw [ENNReal.ofReal_of_nonpos hc.le]
      simp only [EReal.coe_ennreal_zero, neg_zero]
      exact_mod_cast (by linarith : (0:ℝ) < -c0)
  filter_upwards [eventually_lt_of_limsup_lt hlt, eventually_ge_atTop 1, hs0] with n hn hn1 hsn
  refine le_trans (speedLog_mono hsn (measure_mono ?_)) hn.le
  intro ω hω
  simp only [mem_setOf_eq] at hω ⊢
  intro i hik
  rw [hvec k (τ r) (hτ0 r) (hτmono r hr hrρ) (hτlast r hr hrρ) n hn1 ω i hik]
  obtain ⟨hb1, hb2, hb3⟩ := bounds_of_dM1_lt zero_le_one (hYm n hn1 ω)
    (hY0 n hn1 ω) hξm hξ0 hω
  have hj0 : (⟨i + 1, by omega⟩ : Fin (k + 1)) ≠ 0 := by
    intro h; have := congrArg Fin.val h; simp at this
  have htj := htm ⟨i + 1, by omega⟩
  simp only [lo, hi, htN (i + 1) (by omega)]
  simp only [τ, if_neg hj0]
  split_ifs with h1
  · rw [abs_lt] at hb3; exact ⟨by rw [h1]; linarith, by linarith⟩
  · have hmem : t ⟨i + 1, by omega⟩ + r ∈ Icc (0:ℝ) 1 :=
      ⟨by linarith [htj.1], (hτlt1 r hr hrρ _ (lt_of_le_of_ne htj.2 h1)).le⟩
    have e1 := hb2 _ hmem (by linarith [htj.1])
    have e2 := hb1 _ hmem
    rw [add_sub_cancel_right] at e1
    rw [show t ⟨i + 1, by omega⟩ + r + r = t ⟨i + 1, by omega⟩ + 2 * r by ring] at e2
    exact ⟨e1, e2⟩


/-- **Upper bound of Lemma 3.7** from the finite-dimensional upper bounds (Lemma 3.3), Helly
compactness, the variational formula of Lemma 3.5 and `0 < B*₀ < ∞`. -/
theorem upper_gen {P : Measure Ω} {U : ℕ → Ω → ℝ} {p : ℝ} (h : Standing P U p)
    {Y : ℕ → Ω → DPath 1} {vec : (k : ℕ) → (Fin (k + 1) → ℝ) → ℕ → Ω → NonnegVec k}
    (hYm : ∀ n, 1 ≤ n → ∀ ω, MonotoneOn (Y n ω) (Icc 0 1)) (hY0 : ∀ n, 1 ≤ n → ∀ ω, 0 ≤ Y n ω 0)
    (hvec : GridVec Y vec) (hUp : UpperFDg P U p vec) (hB0 : 0 < Bstar P U p 0) (hBt : Bstar P U p 0 < ⊤)
    (hK1 : ∀ (u : ℕ → DPath 1) (M : ℝ), (∀ n, MonotoneOn (u n) (Icc 0 1)) → (∀ n, 0 ≤ u n 0) →
      (∀ n, u n 1 ≤ M) →
      ∃ ζ : DPath 1, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n => dM1 (u (φ n)) ζ) atTop (𝓝 0))
    (h35 : ∀ ξ : DPath 1, rateY P U p ξ ≤
      ⨆ (k : ℕ) (t : Fin (k + 1) → ℝ) (_ : 0 < k ∧ t 0 = 0 ∧ StrictMono t ∧ t (Fin.last k) ≤ 1),
        rateCumY P U p t (fun j => ξ (t j)))
    (F : Set (DPath 1)) (hF : MFGLimit.LDP.IsClosedD dM1 F) :
    limsup (fun n : ℕ => speedLog ((n : ℝ) ^ alpha p) (P {ω | Y n ω ∈ F})) atTop ≤
      -(((⨅ ξ ∈ F, rateY P U p ξ : ℝ≥0∞)) : EReal) := by
  haveI := h.isProbability
  have hα := alpha_pos' h.p_pos
  have hs : Tendsto (fun n : ℕ => (n : ℝ) ^ alpha p) atTop atTop :=
    (tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop
  have hs0 : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) ^ alpha p := hs.eventually_gt_atTop 0
  have hBr : 0 < (Bstar P U p 0).toReal := ENNReal.toReal_pos hB0.ne' hBt.ne
  have hle0 : limsup (fun n : ℕ => speedLog ((n : ℝ) ^ alpha p)
      (P {ω | Y n ω ∈ F})) atTop ≤ 0 := by
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards with n
    exact speedLog_le_zero (Real.rpow_nonneg (Nat.cast_nonneg n) _) prob_le_one
  apply le_neg_coe_of_forall hle0
  intro c0 hc0 hcL
  apply EReal.le_of_forall_lt_iff_le.mp
  intro z hz
  have hδ : 0 < z + c0 := by have := EReal.coe_lt_coe_iff.mp hz; linarith
  set δ := z + c0
  -- exponential tightness through the one-block vector `Z̄_n(1)`
  set L := lam P U p
  have hL : 0 ≤ L := lam_nonneg P U p
  set Yc := ((c0 + 1) / (Bstar P U p 0).toReal) ^ (alpha p)⁻¹
  have hYc : 0 ≤ Yc := Real.rpow_nonneg (by positivity) _
  set M := L + Yc + 1
  set t1 : Fin 2 → ℝ := ![0, 1]
  have ht1 : StrictMono t1 := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [t1]
  set Ft : Set (NonnegVec 1) := {x | M ≤ x.1 0}
  have hFt : MFGLimit.LDP.IsClosedD edist Ft := by
    intro x hx
    simp only [Ft, mem_compl_iff, mem_setOf_eq, not_le] at hx
    refine ⟨ENNReal.ofReal (M - x.1 0), ENNReal.ofReal_pos.mpr (sub_pos.mpr hx), fun y hy => ?_⟩
    simp only [mem_setOf_eq] at hy
    simp only [Ft, mem_compl_iff, mem_setOf_eq, not_le]
    have := coord_lt_of_edist_lt hy 0
    rw [abs_lt] at this
    linarith
  have hrateFt : ∀ x ∈ Ft, ENNReal.ofReal (c0 + 1) ≤ rateBlock P U p t1 x := by
    intro x hx
    simp only [Ft, mem_setOf_eq] at hx
    have hΔ : ∀ i : Fin 1, t1 i.succ - t1 i.castSucc = 1 := fun i => by
      fin_cases i; simp [t1]
    have hreg : ∀ i : Fin 1, L * (t1 i.succ - t1 i.castSucc) ≤ x.1 i := fun i => by
      fin_cases i; rw [hΔ]; simp only [mul_one, Fin.zero_eta]; linarith
    rw [rateBlock_eq_rate32 P U p t1 x hreg, ← ENNReal.ofReal_toReal (rate32_ne_top P U p t1 hBt _)]
    apply ENNReal.ofReal_le_ofReal
    rw [rate32_toReal, Fin.sum_univ_one, hΔ]
    have hY' : Yc ^ alpha p = (c0 + 1) / (Bstar P U p 0).toReal :=
      Real.rpow_inv_rpow (by positivity) hα.ne'
    have hterm : Yc ^ alpha p ≤ (max (x.1 0 - L * 1) 0) ^ alpha p :=
      Real.rpow_le_rpow hYc (le_max_of_le_left (by linarith)) hα.le
    calc c0 + 1 = (Bstar P U p 0).toReal * Yc ^ alpha p := by rw [hY']; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hterm hBr.le
  have htight : ∀ᶠ n : ℕ in atTop,
      speedLog ((n : ℝ) ^ alpha p) (P {ω | vec 1 t1 n ω ∈ Ft}) ≤ ((-c0 : ℝ) : EReal) := by
    have h1 := hUp 1 one_pos t1 (by simp [t1]) ht1 (by simp [t1]) Ft hFt
    have hinf : ENNReal.ofReal (c0 + 1) ≤ ⨅ x ∈ Ft, rateBlock P U p t1 x := le_iInf₂ hrateFt
    have h2 : limsup (fun n : ℕ => speedLog ((n : ℝ) ^ alpha p)
        (P {ω | vec 1 t1 n ω ∈ Ft})) atTop < ((-c0 : ℝ) : EReal) := by
      refine lt_of_le_of_lt h1 (lt_of_le_of_lt (EReal.neg_le_neg_iff.mpr
        (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hinf)) ?_)
      rw [EReal.coe_ennreal_ofReal, max_eq_left (by linarith), ← EReal.coe_neg]
      exact EReal.coe_lt_coe_iff.mpr (by linarith)
    filter_upwards [eventually_lt_of_limsup_lt h2] with n hn using hn.le
  -- the compact part
  letI := dM1Space
  set K : Set (DPath 1) := F ∩ {ξ | MonotoneOn ξ (Icc 0 1) ∧ 0 ≤ ξ 0 ∧ ξ 1 ≤ M}
  have hKc : IsCompact K := by
    apply IsSeqCompact.isCompact
    intro u hu
    obtain ⟨ζ, φ, hφ, hlim⟩ := hK1 u M (fun n => (hu n).2.1) (fun n => (hu n).2.2.1)
      (fun n => (hu n).2.2.2)
    have hev : ∀ ε > (0 : ℝ≥0∞), ∃ n, dM1 (u (φ n)) ζ < ε := fun ε hε =>
      (hlim.eventually (gt_mem_nhds hε)).exists
    have hmono := mono_of_dM1_approx zero_le_one (fun d hd => by
      obtain ⟨n, hn⟩ := hev _ (ENNReal.ofReal_pos.mpr hd)
      exact ⟨u (φ n), (hu (φ n)).2.1, (hu (φ n)).2.2.1, hn⟩)
    refine ⟨ζ, ⟨?_, hmono.1, hmono.2, ?_⟩, φ, hφ, tendsto_iff_edist_tendsto_0.mpr hlim⟩
    · by_contra hx
      obtain ⟨ε, hε, hball⟩ := hF ζ hx
      obtain ⟨n, hn⟩ := hev ε hε
      exact hball (show dM1 ζ (u (φ n)) < ε by rwa [dM1_comm]) (hu (φ n)).1
    · apply le_of_forall_pos_lt_add
      intro d hd
      obtain ⟨n, hn⟩ := hev _ (ENNReal.ofReal_pos.mpr hd)
      have hb := (bounds_of_dM1_lt zero_le_one (hu (φ n)).2.1 (hu (φ n)).2.2.1 hmono.1 hmono.2
        hn).2.2
      rw [abs_lt] at hb
      linarith [(hu (φ n)).2.2.2]
  -- local estimates
  have hloc : ∀ ξ ∈ K, ∃ r : ℝ, 0 < r ∧ ∀ᶠ n : ℕ in atTop,
      speedLog ((n : ℝ) ^ alpha p) (P {ω | dM1 (Y n ω) ξ < ENNReal.ofReal r}) ≤
        ((-c0 : ℝ) : EReal) := by
    intro ξ hξK
    have hIx : ENNReal.ofReal c0 < rateY P U p ξ := lt_of_lt_of_le hcL (iInf₂_le ξ hξK.1)
    obtain ⟨c', hc'0, hc0c', hc'⟩ := ENNReal.lt_iff_exists_real_btwn.mp hIx
    have hcc : c0 < c' := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hc0).mp hc0c'
    obtain ⟨k, hk⟩ := lt_iSup_iff.mp (lt_of_lt_of_le hc' (h35 ξ))
    obtain ⟨t, ht⟩ := lt_iSup_iff.mp hk
    obtain ⟨⟨hk0, ht0, htm, hlast⟩, hlt⟩ := lt_iSup_iff.mp ht
    obtain ⟨r, hr, hev⟩ := local_est_gen h hYm hY0 hvec hUp hBt ξ hξK.2.1 hξK.2.2.1 hk0 t ht0 htm hlast hcc hlt
    exact ⟨r, hr, hev⟩
  choose! r hr hrb using hloc
  obtain ⟨T, hTK, hcover⟩ := hKc.elim_nhds_subcover
    (fun ξ => EMetric.ball ξ (ENNReal.ofReal (r ξ)))
    (fun ξ hξ => EMetric.ball_mem_nhds ξ (ENNReal.ofReal_pos.mpr (hr ξ hξ)))
  have hA := speedLog_sum_le T hs (fun ξ hξ => hrb ξ (hTK ξ hξ)) (C' := -c0 + δ / 2)
    (by linarith)
  have hB := speedLog_sum_le (Finset.univ : Finset (Fin 1)) hs (fun _ _ => htight)
    (C' := -c0 + δ / 2) (by linarith)
  have hAB := speedLog_sum_le (Finset.univ : Finset (Fin 2)) hs
    (b := ![fun n : ℕ => ∑ ξ ∈ T, P {ω | dM1 (Y n ω) ξ < ENNReal.ofReal (r ξ)},
      fun n : ℕ => ∑ _i : Fin 1, P {ω | vec 1 t1 n ω ∈ Ft}])
    (C := -c0 + δ / 2) (fun j _ => by
      fin_cases j
      · simpa using hA
      · simpa using hB) (C' := -c0 + δ) (by linarith)
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [hAB, eventually_ge_atTop 1, hs0] with n hn hn1 hsn
  refine le_trans (speedLog_mono hsn ?_) (le_trans hn (le_of_eq (by simp only [δ]; ring_nf)))
  rw [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Finset.univ_unique,
    Finset.sum_singleton]
  calc P {ω | Y n ω ∈ F}
      ≤ P ((⋃ ξ ∈ T, {ω | dM1 (Y n ω) ξ < ENNReal.ofReal (r ξ)}) ∪
          {ω | vec 1 t1 n ω ∈ Ft}) := by
        apply measure_mono
        intro ω hω
        simp only [mem_setOf_eq] at hω
        by_cases hMω : (Y n ω : ℝ → ℝ) 1 ≤ M
        · left
          have := hcover ⟨hω, hYm n hn1 ω, hY0 n hn1 ω, hMω⟩
          simp only [mem_iUnion, EMetric.mem_ball] at this
          simp only [mem_iUnion, mem_setOf_eq]
          obtain ⟨ξ, hξT, hξ⟩ := this
          exact ⟨ξ, hξT, hξ⟩
        · right
          push Not at hMω
          simp only [Ft, mem_setOf_eq]
          have := hvec 1 t1 (by simp [t1]) ht1 (by simp [t1]) n hn1 ω 0 one_pos
          rw [psum_zero _ one_pos] at this
          show M ≤ (vec 1 t1 n ω).1 ⟨0, one_pos⟩
          rw [this]
          have h1 : t1 ⟨0 + 1, by omega⟩ = 1 := by simp [t1]
          rw [h1]; exact hMω.le
    _ ≤ P (⋃ ξ ∈ T, {ω | dM1 (Y n ω) ξ < ENNReal.ofReal (r ξ)}) +
          P {ω | vec 1 t1 n ω ∈ Ft} := measure_union_le _ _
    _ ≤ _ := add_le_add (measure_biUnion_finset_le _ _) le_rfl


end ReflectedRWLDP.SamplePath

end Sec_Upper37d

section Sec_SumLower

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace ReflectedRWLDP.SamplePath

/-- Two nondecreasing paths of `𝔻[0,1]` that are `η`-close at the grid points `i/k`,
`i = 1, …, k`, are within `M₁′` distance `2/k + 7η`. -/
theorem dM1_le_of_gridvals (ξ ζ : DPath 1) (hξm : MonotoneOn ξ (Icc 0 1))
    (hζm : MonotoneOn ζ (Icc 0 1)) (hξ0 : 0 ≤ ξ 0) (hζ0 : 0 ≤ ζ 0) {k : ℕ} (hk : 1 ≤ k)
    {η : ℝ} (hη : 0 ≤ η)
    (hgrid : ∀ i, 1 ≤ i → i ≤ k → |ξ (gridPt k i) - ζ (gridPt k i)| ≤ η) :
    dM1 ξ ζ ≤ ENNReal.ofReal (2 * (1 / k) + 7 * η) := by
  have hkpos : (0:ℝ) < k := by exact_mod_cast hk
  apply dM1_le_of_approx_grid ξ ζ one_pos hξm hζm hξ0 hζ0 (by positivity) hη
  · have := hgrid k hk le_rfl
    rwa [show gridPt k k = 1 by unfold gridPt; field_simp] at this
  · intro t ht
    set i := max 1 ⌈(k : ℝ) * t⌉₊
    have hceil_le : ⌈(k : ℝ) * t⌉₊ ≤ k := by
      apply Nat.ceil_le.mpr
      calc (k : ℝ) * t ≤ k * 1 := mul_le_mul_of_nonneg_left ht.2 hkpos.le
        _ = k := mul_one _
    have hik : i ≤ k := max_le hk hceil_le
    have hi1 : 1 ≤ i := le_max_left _ _
    refine ⟨gridPt k i, ⟨?_, (gridPt_mem hk hik).2⟩, ?_, hgrid i hi1 hik⟩
    · unfold gridPt
      rw [le_div_iff₀ hkpos]
      calc t * k = k * t := mul_comm _ _
        _ ≤ ⌈(k : ℝ) * t⌉₊ := Nat.le_ceil _
        _ ≤ i := by exact_mod_cast le_max_right _ _
    · unfold gridPt
      rw [div_le_iff₀ hkpos]
      rcases Nat.eq_zero_or_pos ⌈(k : ℝ) * t⌉₊ with h0 | hpos
      · have : i = 1 := by simp [i, h0]
        rw [this]
        have : (0:ℝ) ≤ t * k := mul_nonneg ht.1 hkpos.le
        field_simp
        push_cast
        linarith
      · have : i = ⌈(k : ℝ) * t⌉₊ := max_eq_right hpos
        rw [this]
        have := Nat.ceil_lt_add_one (mul_nonneg hkpos.le ht.1)
        field_simp
        linarith

variable {Ω : Type*} [MeasurableSpace Ω]

lemma ZS_apply (U : ℕ → Ω → ℝ) (p : ℝ) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) (t : ℝ) :
    ((Zbar U p n ω + Sbar U p n ω : DPath 1) : ℝ → ℝ) t =
      (Zbar U p n ω : ℝ → ℝ) t + (if 1 ≤ t then (n : ℝ)⁻¹ * V (chain U ω) p n else 0) := by
  show (Zbar U p n ω : ℝ → ℝ) t + (Sbar U p n ω : ℝ → ℝ) t = _
  rw [Sbar_eq_Ups U p hn ω, Ups_apply]

lemma ZS_monotoneOn (U : ℕ → Ω → ℝ) (p : ℝ) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    MonotoneOn ((Zbar U p n ω + Sbar U p n ω : DPath 1) : ℝ → ℝ) (Icc 0 1) := by
  intro s hs t ht hst
  rw [ZS_apply U p hn ω, ZS_apply U p hn ω]
  apply add_le_add (Zbar_monotoneOn U p n ω hs ht hst)
  have hV : 0 ≤ (n : ℝ)⁻¹ * V (chain U ω) p n :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (V_chain_nonneg U p ω n)
  by_cases h1 : 1 ≤ s
  · rw [if_pos h1, if_pos (le_trans h1 hst)]
  · rw [if_neg h1]; split_ifs <;> linarith

lemma ZS_zero_nonneg (U : ℕ → Ω → ℝ) (p : ℝ) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    0 ≤ ((Zbar U p n ω + Sbar U p n ω : DPath 1) : ℝ → ℝ) 0 := by
  rw [ZS_apply U p hn ω, if_neg (by norm_num), add_zero]
  exact Zbar_nonneg U p n ω 0

/-- The lower bound of the LDP of `Z̄_n + S̄_n` (proof of Theorem 2.1, p. 17), from the joint
lower bound for the grid blocks of `Z̄_n` and `V_n / n`. -/
theorem sum_lower_of {P : Measure Ω} {U : ℕ → Ω → ℝ} {p : ℝ} (h : Standing P U p)
    (hJ : ∀ (k : ℕ), 0 < k → ∀ (t : Fin (k + 1) → ℝ), t 0 = 0 → StrictMono t → t (Fin.last k) ≤ 1 →
      ∀ (O : Set (NonnegVec k)), MFGLimit.LDP.IsOpenD edist O → ∀ (a b : ℝ), 0 < b → a < b →
      -(((⨅ x ∈ O, rateBlock P U p t x) +
          Bstar P U p 0 * ENNReal.ofReal ((max a 0) ^ alpha p) : ℝ≥0∞) : EReal) ≤
        liminf (fun n : ℕ => speedLog ((n : ℝ) ^ alpha p)
          (P {ω | blockVec U p t n ω ∈ O ∧ (n : ℝ)⁻¹ * V (chain U ω) p n ∈ Ioo a b})) atTop) :
    ∀ G : Set (DPath 1), MFGLimit.LDP.IsOpenD dM1 G →
      -(((⨅ ξ ∈ G, rateY P U p ξ : ℝ≥0∞)) : EReal) ≤
        liminf (fun n : ℕ => speedLog ((n : ℝ) ^ alpha p)
          (P {ω | Zbar U p n ω + Sbar U p n ω ∈ G})) atTop := by
  have hα := alpha_pos' h.p_pos
  have hα1 : alpha p ≤ 1 := by
    unfold alpha; rw [div_le_one (by linarith [h.p_pos])]; linarith [h.p_pos]
  intro G hG
  apply neg_coe_iInf_le
  intro ξ hξG
  by_cases hD : ξ ∈ DLambda 1 (lam P U p)
  swap
  · have : rateY P U p ξ = ⊤ := by unfold rateY; rw [if_neg hD]
    rw [this]; simp
  have hrY : rateY P U p ξ = Bstar P U p 0 * jumpPowSum ξ (alpha p) := by
    unfold rateY; rw [if_pos hD]
  rw [hrY]
  obtain ⟨ζ, hζ, hξζ⟩ := hD
  set c := lam P U p
  have hc : 0 ≤ c := lam_nonneg P U p
  have hjeq : jumpPowSum ξ (alpha p) = jumpPowSum ζ (alpha p) :=
    jumpPowSum_congr (fun t ht => jump_eq_of_lin hξζ ht) _
  have hξm : MonotoneOn (ξ : ℝ → ℝ) (Icc 0 1) := by
    intro s hs t ht hst
    rw [hξζ s hs, hξζ t ht]
    have := hζ.1 hs ht hst
    nlinarith
  have hξ0 : 0 ≤ ξ 0 := by rw [hξζ 0 ⟨le_rfl, zero_le_one⟩]; linarith [hζ.2.1]
  -- the radius
  obtain ⟨ε, hε, hball⟩ := hG ξ hξG
  obtain ⟨r, -, hr0, hrε⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
  have hr : 0 < r := ENNReal.ofReal_pos.mp hr0
  set k : ℕ := ⌈16 / r⌉₊ + 2
  have hk : 2 ≤ k := Nat.le_add_left 2 _
  have hk1 : 1 ≤ k := by omega
  have hkpos : (0:ℝ) < k := by exact_mod_cast hk1
  have h16 : 16 / (k : ℝ) < r := by
    rw [div_lt_iff₀ hkpos]
    have : 16 / r < k := by
      calc 16 / r ≤ ⌈16 / r⌉₊ := Nat.le_ceil _
        _ < k := by simp [k]
    rwa [div_lt_iff₀ hr, mul_comm] at this
  set η : ℝ := 1 / k
  have hη : 0 < η := by positivity
  -- the jump at time `1`
  set J := jump ζ 1
  have hJ0 : 0 ≤ J := jump_nonneg_of_mono hζ.1 hζ.2.1 ⟨zero_le_one, le_rfl⟩
  have hJξ : jump ξ 1 = J := jump_eq_of_lin hξζ ⟨zero_le_one, le_rfl⟩
  -- the grid
  set t : Fin (k + 1) → ℝ := fun i => gridPt k i
  have hgk1 : gridPt k (k - 1) < 1 := by
    unfold gridPt; rw [div_lt_one hkpos]; push_cast [show 1 ≤ k by omega]; linarith
  have hlast_nn : 0 ≤ ζ 1 - ζ (gridPt k (k - 1)) - J := by
    have := (leftLim0_mono_bounds ζ hζ.1 ⟨one_pos, le_rfl⟩).1 (gridPt k (k - 1))
      ⟨(gridPt_mem hk1 (by omega)).1, hgk1⟩
    simp only [J, jump]; linarith
  have hincr : ∀ l, l < k → gridIncr ξ k l - c * (gridPt k (l + 1) - gridPt k l) =
      ζ (gridPt k (l + 1)) - (if l = 0 then 0 else ζ (gridPt k l)) := by
    intro l hl
    have m1 := gridPt_mem hk1 (show l + 1 ≤ k by omega)
    have m0 := gridPt_mem hk1 (show l ≤ k by omega)
    unfold gridIncr
    rw [hξζ _ m1]
    split_ifs with h0
    · rw [h0]; simp [gridPt]
    · rw [hξζ _ m0]; ring
  set yf : ℕ → ℝ := fun l => if l = k - 1 then gridIncr ξ k l - J else gridIncr ξ k l
  have hyf_rate : ∀ l, l < k → yf l - c * (gridPt k (l + 1) - gridPt k l) =
      if l = k - 1 then ζ 1 - ζ (gridPt k (k - 1)) - J
      else ζ (gridPt k (l + 1)) - (if l = 0 then 0 else ζ (gridPt k l)) := by
    intro l hl
    have e := hincr l hl
    simp only [yf]
    by_cases h1 : l = k - 1
    · rw [if_pos h1, if_pos h1]
      rw [h1] at e ⊢
      rw [if_neg (by omega), show k - 1 + 1 = k by omega,
        show gridPt k k = 1 by unfold gridPt; field_simp] at e
      rw [show k - 1 + 1 = k by omega, show gridPt k k = 1 by unfold gridPt; field_simp]
      linarith
    · rw [if_neg h1, if_neg h1]; exact e
  have hyf_rate_nn : ∀ l, l < k → 0 ≤ yf l - c * (gridPt k (l + 1) - gridPt k l) := by
    intro l hl
    rw [hyf_rate l hl]
    split_ifs with h1 h0
    · exact hlast_nn
    · rw [sub_zero]
      exact le_trans hζ.2.1 (hζ.1 ⟨le_rfl, zero_le_one⟩ (gridPt_mem hk1 (by omega))
        (gridPt_mem hk1 (by omega)).1)
    · rw [sub_nonneg]
      apply hζ.1 (gridPt_mem hk1 (by omega)) (gridPt_mem hk1 (by omega))
      unfold gridPt
      exact div_le_div_of_nonneg_right (by push_cast; linarith) hkpos.le
  have hyf_nn : ∀ l, l < k → 0 ≤ yf l := by
    intro l hl
    have h1 := hyf_rate_nn l hl
    have h2 : 0 ≤ c * (gridPt k (l + 1) - gridPt k l) := by
      apply mul_nonneg hc
      unfold gridPt
      rw [sub_nonneg]
      exact div_le_div_of_nonneg_right (by push_cast; linarith) hkpos.le
    linarith
  set y : NonnegVec k := ⟨fun i => yf i, fun i => hyf_nn i i.2⟩
  set box : Set (NonnegVec k) := {x | edist y x < ENNReal.ofReal (η / k)}
  have hbox : MFGLimit.LDP.IsOpenD edist box := by
    intro x hx
    refine ⟨ENNReal.ofReal (η / k) - edist y x, tsub_pos_of_lt hx, fun z hz => ?_⟩
    simp only [box, mem_setOf_eq] at hz ⊢
    calc edist y z ≤ edist y x + edist x z := edist_triangle _ _ _
      _ < ENNReal.ofReal (η / k) := lt_tsub_iff_left.mp hz
  have hyb : y ∈ box := by
    simp only [box, mem_setOf_eq, edist_self]
    exact ENNReal.ofReal_pos.mpr (by positivity)
  have hlow := hJ k (by omega) t (by simp [t, gridPt])
    (fun i j hij => by
      simp only [t, gridPt]
      exact div_lt_div_of_pos_right (by exact_mod_cast hij) hkpos)
    (by simp [t, gridPt]) box hbox (J - η / k) (J + η / k) (by positivity) (by
      have : 0 < η / k := by positivity
      linarith)
  -- the rate of the target
  have hrate : rateBlock P U p t y + Bstar P U p 0 * ENNReal.ofReal (J ^ alpha p) ≤
      Bstar P U p 0 * jumpPowSum ζ (alpha p) := by
    unfold rateBlock
    rw [if_pos]
    swap
    · intro i
      have := hyf_rate_nn i i.2
      simp only [y, t, Fin.val_succ, Fin.coe_castSucc]
      linarith
    rw [← mul_add]
    gcongr
    have hterm : ∀ i : Fin k,
        ENNReal.ofReal ((y.1 i - c * (t i.succ - t i.castSucc)) ^ alpha p) =
          ENNReal.ofReal ((if (i : ℕ) = k - 1 then ζ 1 - ζ (gridPt k (k - 1)) - J
            else ζ (gridPt k (min ((i : ℕ) + 1) (k - 1))) -
              (if (i : ℕ) = 0 then 0 else ζ (gridPt k (min (i : ℕ) (k - 1))))) ^ alpha p) := by
      intro i
      have hi := i.2
      have e : y.1 i - c * (t i.succ - t i.castSucc) =
          yf i - c * (gridPt k ((i : ℕ) + 1) - gridPt k i) := rfl
      rw [e, hyf_rate i i.2]
      by_cases h1 : (i : ℕ) = k - 1
      · rw [if_pos h1, if_pos h1]
      · rw [if_neg h1, if_neg h1, min_eq_left (by omega), min_eq_left (by omega)]
    rw [Finset.sum_congr rfl (fun i _ => hterm i)]
    rw [Fin.sum_univ_eq_sum_range (fun l => ENNReal.ofReal ((if l = k - 1 then
        ζ 1 - ζ (gridPt k (k - 1)) - J else ζ (gridPt k (min (l + 1) (k - 1))) -
          (if l = 0 then 0 else ζ (gridPt k (min l (k - 1))))) ^ alpha p)) k]
    have hrk : Finset.range k = Finset.range (k - 1 + 1) := by rw [Nat.sub_add_cancel hk1]
    rw [hrk, Finset.sum_range_succ, if_pos rfl]
    have hfirst : ∑ l ∈ Finset.range (k - 1), ENNReal.ofReal ((if l = k - 1 then
        ζ 1 - ζ (gridPt k (k - 1)) - J else ζ (gridPt k (min (l + 1) (k - 1))) -
          (if l = 0 then 0 else ζ (gridPt k (min l (k - 1))))) ^ alpha p) =
        ∑ l ∈ Finset.range (k - 1), ENNReal.ofReal ((ζ (gridPt k (min (l + 1) (k - 1))) -
          (if l = 0 then 0 else ζ (gridPt k (min l (k - 1))))) ^ alpha p) := by
      apply Finset.sum_congr rfl
      intro l hl
      rw [Finset.mem_range] at hl
      rw [if_neg (by omega)]
    rw [hfirst, add_assoc]
    have hg : ∀ l, gridPt k (min l (k - 1)) ∈ Icc (0:ℝ) 1 := fun l =>
      gridPt_mem hk1 (by omega)
    have hcum := sum_grid_rpow_le_cum hζ hα hα1 (fun l => gridPt k (min l (k - 1)))
      (fun a b hab => by
        unfold gridPt
        exact div_le_div_of_nonneg_right (by exact_mod_cast min_le_min_right _ hab) hkpos.le)
      hg (k - 1)
    simp only [min_self] at hcum
    have hlast := last_split_rpow_le hζ hα hα1 (hg (k - 1)).1 (by simpa using hgk1)
      (le_refl (1:ℝ))
    simp only [min_self] at hlast
    calc _ ≤ ∑' s, (Icc 0 (gridPt k (k - 1))).indicator (jumpH ζ (alpha p)) s +
          ∑' s, (Ioc (gridPt k (k - 1)) 1).indicator (jumpH ζ (alpha p)) s :=
          add_le_add hcum hlast
      _ = ∑' s, (Icc 0 1).indicator (jumpH ζ (alpha p)) s := by
          rw [← ENNReal.tsum_add]
          congr 1; funext s
          exact (split_Icc_Ioc (gridPt_mem hk1 (by omega)).1 hgk1.le _ s).symm
      _ ≤ jumpPowSum ζ (alpha p) := tsum_Icc_jumpH_le hζ hα le_rfl
  -- the event inclusion
  have hincl : ∀ n : ℕ, 1 ≤ n → ∀ ω, blockVec U p t n ω ∈ box ∧
      (n : ℝ)⁻¹ * V (chain U ω) p n ∈ Ioo (J - η / k) (J + η / k) →
      Zbar U p n ω + Sbar U p n ω ∈ G := by
    intro n hn ω ⟨hω, hV⟩
    apply hball
    simp only [mem_setOf_eq]
    have hclose : ∀ l < k, |yf l - zblock U p n k ω l| ≤ η / k := by
      intro l hl
      have he : edist (y.1 ⟨l, hl⟩) ((blockVec U p t n ω).1 ⟨l, hl⟩) < ENNReal.ofReal (η / k) :=
        lt_of_le_of_lt (edist_le_pi_edist y.1 _ _) hω
      rw [edist_dist, Real.dist_eq, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at he
      have hb : (blockVec U p t n ω).1 ⟨l, hl⟩ = zblock U p n k ω l := by
        simp only [blockVec, zblock, Ncount, t, Fin.val_succ, Fin.coe_castSucc]
      rw [hb] at he
      exact he.le
    have hsum : ∀ i, i ≤ k → |∑ l ∈ Finset.range i, (yf l - zblock U p n k ω l)| ≤ η := by
      intro i hik
      calc |∑ l ∈ Finset.range i, (yf l - zblock U p n k ω l)|
          ≤ ∑ l ∈ Finset.range i, |yf l - zblock U p n k ω l| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ l ∈ Finset.range i, η / k :=
            Finset.sum_le_sum fun l hl => hclose l (by simp at hl; omega)
        _ = i * (η / k) := by simp
        _ ≤ k * (η / k) := mul_le_mul_of_nonneg_right (by exact_mod_cast hik) (by positivity)
        _ = η := by field_simp
    have hgrid : ∀ i, 1 ≤ i → i ≤ k →
        |ξ (gridPt k i) - ((Zbar U p n ω + Sbar U p n ω : DPath 1) : ℝ → ℝ) (gridPt k i)| ≤
          2 * η := by
      intro i hi1 hik
      rw [ZS_apply U p hn ω, ← sum_gridIncr ξ k hi1, ← sum_zblock U p n k ω hk1 hik]
      rcases lt_or_eq_of_le hik with hlt | heq
      · have hlt1 : ¬ 1 ≤ gridPt k i := by
          unfold gridPt; rw [le_div_iff₀ hkpos]; intro h'
          have : (k : ℝ) ≤ i := by linarith
          exact absurd (by exact_mod_cast this : k ≤ i) (by omega)
        rw [if_neg hlt1, add_zero]
        have : ∑ l ∈ Finset.range i, gridIncr ξ k l = ∑ l ∈ Finset.range i, yf l := by
          apply Finset.sum_congr rfl; intro l hl; rw [Finset.mem_range] at hl
          simp only [yf]; rw [if_neg (by omega)]
        rw [this, ← Finset.sum_sub_distrib]
        linarith [hsum i hik]
      · rw [heq]
        have h1 : 1 ≤ gridPt k k := by unfold gridPt; rw [div_self hkpos.ne']
        rw [if_pos h1]
        have : ∑ l ∈ Finset.range k, gridIncr ξ k l = ∑ l ∈ Finset.range k, yf l + J := by
          have hrk : Finset.range k = Finset.range (k - 1 + 1) := by rw [Nat.sub_add_cancel hk1]
          rw [hrk, Finset.sum_range_succ, Finset.sum_range_succ]
          simp only [yf, if_true]
          have : ∑ l ∈ Finset.range (k - 1), gridIncr ξ k l =
              ∑ l ∈ Finset.range (k - 1), (if l = k - 1 then gridIncr ξ k l - J
                else gridIncr ξ k l) := by
            apply Finset.sum_congr rfl; intro l hl; rw [Finset.mem_range] at hl
            rw [if_neg (by omega)]
          rw [this]
          ring
        rw [this]
        have e1 := hsum k le_rfl
        have e2 : |J - (n : ℝ)⁻¹ * V (chain U ω) p n| ≤ η := by
          rw [abs_le]
          have : η / k ≤ η := div_le_self hη.le (by exact_mod_cast hk1)
          constructor <;> linarith [hV.1, hV.2]
        calc |∑ l ∈ Finset.range k, yf l + J -
              (∑ l ∈ Finset.range k, zblock U p n k ω l + (n : ℝ)⁻¹ * V (chain U ω) p n)|
            = |∑ l ∈ Finset.range k, (yf l - zblock U p n k ω l) +
                (J - (n : ℝ)⁻¹ * V (chain U ω) p n)| := by
              rw [Finset.sum_sub_distrib]; ring_nf
          _ ≤ |∑ l ∈ Finset.range k, (yf l - zblock U p n k ω l)| +
                |J - (n : ℝ)⁻¹ * V (chain U ω) p n| := abs_add_le _ _
          _ ≤ η + η := add_le_add e1 e2
          _ = 2 * η := by ring
    calc dM1 ξ (Zbar U p n ω + Sbar U p n ω) ≤ ENNReal.ofReal (2 * (1 / k) + 7 * (2 * η)) :=
          dM1_le_of_gridvals ξ _ hξm (ZS_monotoneOn U p hn ω) hξ0 (ZS_zero_nonneg U p hn ω) hk1
            (by positivity) hgrid
      _ ≤ ENNReal.ofReal r := by
          apply ENNReal.ofReal_le_ofReal
          have : 2 * (1 / (k : ℝ)) + 7 * (2 * η) = 16 / k := by simp only [η]; ring
          linarith
      _ < ε := hrε
  calc -((Bstar P U p 0 * jumpPowSum ξ (alpha p) : ℝ≥0∞) : EReal)
      ≤ -((rateBlock P U p t y + Bstar P U p 0 * ENNReal.ofReal (J ^ alpha p) : ℝ≥0∞) :
          EReal) := by
        rw [EReal.neg_le_neg_iff, hjeq]
        exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr hrate
    _ ≤ -(((⨅ x ∈ box, rateBlock P U p t x) +
          Bstar P U p 0 * ENNReal.ofReal ((max (J - η / k) 0) ^ alpha p) : ℝ≥0∞) : EReal) := by
        rw [EReal.neg_le_neg_iff]
        apply EReal.coe_ennreal_le_coe_ennreal_iff.mpr
        gcongr
        · exact iInf₂_le y hyb
        · exact max_le (by linarith [show 0 < η / k by positivity]) hJ0
    _ ≤ _ := hlow
    _ ≤ liminf (fun n : ℕ => speedLog ((n : ℝ) ^ alpha p)
          (P {ω | Zbar U p n ω + Sbar U p n ω ∈ G})) atTop := by
        refine liminf_le_liminf ?_ (by isBoundedDefault) (by isBoundedDefault)
        filter_upwards [eventually_ge_atTop 1] with n hn
        exact speedLog_mono (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _)
          (measure_mono fun ω hω => hincl n hn ω hω)

end ReflectedRWLDP.SamplePath

end Sec_SumLower

section Sec_Upper37e

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace ReflectedRWLDP.SamplePath

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The block vector of `Z̄_n` with `V_n / n` added to its last coordinate. -/
noncomputable def addLastV (U : ℕ → Ω → ℝ) (p : ℝ) (k : ℕ) (t : Fin (k + 1) → ℝ) (n : ℕ)
    (ω : Ω) : NonnegVec k :=
  ⟨fun i => (blockVec U p t n ω).1 i +
      (if (i : ℕ) + 1 = k then (n : ℝ)⁻¹ * V (chain U ω) p n else 0),
    fun i => add_nonneg ((blockVec U p t n ω).2 i) (by
      split_ifs
      · exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (V_chain_nonneg U p ω n)
      · exact le_rfl)⟩

/-- The grid increments of `Z̄_n + S̄_n`: the block vector of `Z̄_n`, with `V_n / n` added to the
last block when the grid ends at `1`. -/
noncomputable def vecZS (U : ℕ → Ω → ℝ) (p : ℝ) (k : ℕ) (t : Fin (k + 1) → ℝ) (n : ℕ) (ω : Ω) :
    NonnegVec k :=
  if t (Fin.last k) = 1 then addLastV U p k t n ω else blockVec U p t n ω

lemma vecZS_one (U : ℕ → Ω → ℝ) (p : ℝ) {k : ℕ} {t : Fin (k + 1) → ℝ} (h : t (Fin.last k) = 1)
    (n : ℕ) (ω : Ω) (i : Fin k) :
    (vecZS U p k t n ω).1 i = (blockVec U p t n ω).1 i +
      (if (i : ℕ) + 1 = k then (n : ℝ)⁻¹ * V (chain U ω) p n else 0) := by
  unfold vecZS; rw [if_pos h]; rfl

lemma vecZS_ne (U : ℕ → Ω → ℝ) (p : ℝ) {k : ℕ} {t : Fin (k + 1) → ℝ} (h : t (Fin.last k) ≠ 1)
    (n : ℕ) (ω : Ω) : vecZS U p k t n ω = blockVec U p t n ω := by
  unfold vecZS; rw [if_neg h]

lemma psum_add_last {k : ℕ} (x y : NonnegVec k) (v : ℝ)
    (hxy : ∀ i : Fin k, y.1 i = x.1 i + (if (i : ℕ) + 1 = k then v else 0)) (i : ℕ) (hi : i < k) :
    psum y i = psum x i + (if i + 1 = k then v else 0) := by
  have hc : ∀ l ∈ Finset.range (i + 1), coordN y l = coordN x l + (if l + 1 = k then v else 0) := by
    intro l hl
    have hlk : l < k := by simp at hl; omega
    simp only [coordN, dif_pos hlk]
    exact hxy ⟨l, hlk⟩
  unfold psum
  rw [Finset.sum_congr rfl hc, Finset.sum_add_distrib]
  congr 1
  by_cases hik : i + 1 = k
  · rw [if_pos hik, Finset.sum_eq_single i]
    · rw [if_pos hik]
    · intro l hl hli
      simp at hl
      rw [if_neg (by omega)]
    · intro h; simp at h
  · rw [if_neg hik]
    apply Finset.sum_eq_zero
    intro l hl
    simp at hl
    rw [if_neg (by omega)]

lemma gridVec_ZS (U : ℕ → Ω → ℝ) (p : ℝ) :
    GridVec (fun n ω => Zbar U p n ω + Sbar U p n ω) (vecZS U p) := by
  intro k τ hτ0 hτ hτl n hn ω i hi
  have hZ := psum_blockVec U p τ hτ0 hτ.monotone hτl n ω i hi
  simp only
  rw [ZS_apply U p hn ω]
  have hlt1 : ∀ j : Fin (k + 1), j ≠ Fin.last k → τ j < 1 := fun j hj =>
    lt_of_lt_of_le (hτ (lt_of_le_of_ne (Fin.le_last j) hj)) hτl
  by_cases h1 : τ (Fin.last k) = 1
  · rw [psum_add_last (blockVec U p τ n ω) _ ((n : ℝ)⁻¹ * V (chain U ω) p n)
      (vecZS_one U p h1 n ω) i hi, hZ]
    congr 1
    by_cases hil : i + 1 = k
    · rw [if_pos hil, if_pos]
      have : (⟨i + 1, by omega⟩ : Fin (k + 1)) = Fin.last k := Fin.ext (by simp [hil])
      rw [this, h1]
    · rw [if_neg hil, if_neg]
      have := hlt1 ⟨i + 1, by omega⟩ (fun h => hil (by simpa using congrArg Fin.val h))
      linarith
  · rw [vecZS_ne U p h1, hZ, if_neg, add_zero]
    intro h2
    have hne : (⟨i + 1, by omega⟩ : Fin (k + 1)) = Fin.last k := by
      by_contra hne
      have := hlt1 _ hne
      linarith
    rw [hne] at h2
    exact h1 (le_antisymm hτl h2)

/-- The finite-dimensional upper bounds for the grid increments of `Z̄_n + S̄_n`. -/
lemma upperFD_ZS {P : Measure Ω} {U : ℕ → Ω → ℝ} {p : ℝ} (hUp : UpperFD P U p)
    (hJ : ∀ (k : ℕ), 0 < k → ∀ (t : Fin (k + 1) → ℝ), t 0 = 0 → StrictMono t →
      t (Fin.last k) = 1 → ∀ F : Set (NonnegVec k), MFGLimit.LDP.IsClosedD edist F →
      limsup (fun n : ℕ => speedLog ((n : ℝ) ^ alpha p)
          (P {ω | ∃ x ∈ F, ∀ i : Fin k, x.1 i = (blockVec U p t n ω).1 i +
            (if (i : ℕ) + 1 = k then (n : ℝ)⁻¹ * V (chain U ω) p n else 0)})) atTop ≤
        -(((⨅ x ∈ F, rateBlock P U p t x : ℝ≥0∞)) : EReal)) :
    UpperFDg P U p (vecZS U p) := by
  intro k hk t ht0 ht hlast F hF
  by_cases h1 : t (Fin.last k) = 1
  · have hset : ∀ n : ℕ, {ω | vecZS U p k t n ω ∈ F} = {ω | ∃ x ∈ F, ∀ i : Fin k,
        x.1 i = (blockVec U p t n ω).1 i +
          (if (i : ℕ) + 1 = k then (n : ℝ)⁻¹ * V (chain U ω) p n else 0)} := by
      intro n
      ext ω
      simp only [mem_setOf_eq]
      constructor
      · intro hm
        exact ⟨_, hm, vecZS_one U p h1 n ω⟩
      · rintro ⟨x, hx, hxe⟩
        convert hx using 1
        exact Subtype.ext (funext fun i => (vecZS_one U p h1 n ω i).trans (hxe i).symm)
    simp_rw [hset]
    exact hJ k hk t ht0 ht h1 F hF
  · have hset : ∀ n : ℕ, {ω | vecZS U p k t n ω ∈ F} = {ω | blockVec U p t n ω ∈ F} := by
      intro n
      ext ω
      simp only [mem_setOf_eq, vecZS_ne U p h1]
    simp_rw [hset]
    exact hUp k hk t ht0 ht hlast F hF

end ReflectedRWLDP.SamplePath

end Sec_Upper37e

open MeasureTheory Filter ReflectedRWLDP.SamplePath in
theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (U : ℕ → Ω → ℝ) (p : ℝ)
    (h : Standing P U p) (F : Set (DPath 1)) (hF : MFGLimit.LDP.IsClosedD dM1 F) :
    limsup (fun n : ℕ => speedLog ((n : ℝ) ^ alpha p)
        (P {ω | Zbar U p n ω + Sbar U p n ω ∈ F})) atTop ≤
      -(((⨅ ξ ∈ F, rateY P U p ξ : ℝ≥0∞)) : EReal) := by
  have hy : (0:ℝ) < ybar P U p := by
    unfold ybar
    apply Real.rpow_pos_of_pos
    have h1 : 0 < |∫ ω, U 0 ω ∂P| := abs_pos.mpr h.mean_neg.ne
    have h2 : 0 < p + 1 := by linarith [h.p_pos]
    positivity
  obtain ⟨hB0, hBt⟩ := (proposition_4_1 P U p h).2.2 0 ⟨le_rfl, hy⟩
  exact upper_gen h (Y := fun n ω => Zbar U p n ω + Sbar U p n ω) (vec := vecZS U p)
    (fun n hn ω => ZS_monotoneOn U p hn ω) (fun n hn ω => ZS_zero_nonneg U p hn ω)
    (gridVec_ZS U p)
    (upperFD_ZS (fun k hk t ht0 ht hlast => (lemma_3_3_strict P U p h k hk t ht0 ht hlast).1.2)
      (fun k hk t ht0 ht hlast F hF => blocks_V_joint_upper P U p h k hk t ht0 ht hlast F hF))
    hB0 hBt (fun u M hm h0 hM => monotone_M1_subseq u M hm h0 hM)
    (fun ξ => le_of_eq (lemma_3_5 P U p h ξ).symm) F hF
