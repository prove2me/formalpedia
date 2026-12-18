-- Prove2me | solution 1 for RenyiNonaddAllP.lemma_C_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T09:41:35.298635+00:00
-- url     : https://prove2.me/submissions/54b3a4de-b7a1-4597-bf5c-80796815df73

import Mathlib
import Definitions.hex_2d.hex_da.Def_SuperaddPerm_QuantumBasics
import Definitions.hex_98.hex_ef.Def_QAdvFew_PoQOracle_Supplement_haarU
import Definitions.hex_3a.hex_64.Def_QFairEx_kronMap
import Definitions.hex_ed.hex_6f.Def_RenyiNonaddAllP_Basic
import Definitions.hex_ab.hex_d4.Def_RenyiNonaddAllP_RandomModel
import Definitions.hex_60.hex_ea.Def_RenyiNonaddAllP_Bodies
import Definitions.hex_60.hex_ff.Def_RenyiNonaddAllP_Antisym
import Definitions.hex_c4.hex_63.Def_RenyiNonaddAllP_FreeProb
import Definitions.hex_a6.hex_73.Def_RenyiNonaddAllP_Certificate

open Filter Topology

namespace C1Aux

/-- first-order decrease -/
lemma T1 {A : ℝ → ℝ} {α β : ℝ} (hA : HasDerivAt A α 0) (h0 : A 0 = 0) (hβ : α < β) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), A ε < β * ε := by
  have h := hA.tendsto_slope_zero_right
  have hev : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε⁻¹ • (A (0 + ε) - A 0) < β :=
    h.eventually (gt_mem_nhds hβ)
  filter_upwards [hev, self_mem_nhdsWithin] with ε hε hpos
  simp only [zero_add, h0, sub_zero, smul_eq_mul] at hε
  have hp : (0:ℝ) < ε := hpos
  rw [inv_mul_lt_iff₀ hp] at hε
  linarith

/-- second-order decrease -/
lemma T2 {A A' : ℝ → ℝ} {α β : ℝ} (hA : ∀ᶠ ε in 𝓝 (0:ℝ), HasDerivAt A (A' ε) ε)
    (h0 : A 0 = 0) (h1 : A' 0 = 0) (hA' : HasDerivAt A' α 0) (hβ : α < 2 * β) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), A ε ≤ β * ε ^ 2 := by
  have hlt : ∀ᶠ ε in 𝓝[>] (0:ℝ), A' ε < (2 * β) * ε := by
    have := T1 hA' h1 hβ; exact this
  -- get a uniform interval
  have hA2 : ∀ᶠ ε in 𝓝[>] (0:ℝ), HasDerivAt A (A' ε) ε := nhdsWithin_le_nhds hA
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hA
  have hcomb := hlt.and hA2
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hcomb
  obtain ⟨δ', hδ', hb'⟩ := hcomb
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨min δ δ', lt_min hδ hδ', fun ε hε hεpos => ?_⟩
  have hεpos' : (0:ℝ) < ε := hεpos
  have hεlt : ε < min δ δ' := by
    simpa [Real.dist_eq, abs_of_pos hεpos'] using hε
  -- g(x) = A x - β x^2 is antitone on [0, ε]
  let g : ℝ → ℝ := fun x => A x - β * x ^ 2
  have hgd : ∀ x ∈ Set.Icc (0:ℝ) ε, HasDerivAt g (A' x - β * (2 * x)) x := by
    intro x hx
    have hxδ : dist x 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hx.1]; exact lt_of_le_of_lt hx.2 (lt_of_lt_of_le hεlt (min_le_left _ _))
    have := hball hxδ
    have h2 : HasDerivAt (fun x : ℝ => β * x ^ 2) (β * (2 * x)) x := by
      have := (hasDerivAt_pow 2 x).const_mul β
      simpa using this
    exact this.sub h2
  have hcont : ContinuousOn g (Set.Icc 0 ε) := fun x hx => (hgd x hx).continuousAt.continuousWithinAt
  have hanti : AntitoneOn g (Set.Icc 0 ε) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 ε) hcont
    · intro x hx
      rw [interior_Icc] at hx
      exact (hgd x ⟨hx.1.le, hx.2.le⟩).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hgd x ⟨hx.1.le, hx.2.le⟩).deriv]
      have hxδ' : dist x 0 < δ' := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hx.1]; exact lt_trans hx.2 (lt_of_lt_of_le hεlt (min_le_right _ _))
      have := (hb' hxδ' hx.1).1
      nlinarith
  have := hanti ⟨le_refl 0, hεpos'.le⟩ ⟨hεpos'.le, le_refl ε⟩ hεpos'.le
  simp only [g, h0] at this
  linarith


/-! derivatives -/

noncomputable def pp (v : ℝ) : ℝ := Real.sqrt (v * (1 - v))
noncomputable def c1 (t v : ℝ) : ℝ := (1 - 2 * t) - Real.sqrt (t * (1 - t)) * (1 - 2 * v) / pp v
noncomputable def c2 (t v : ℝ) : ℝ := Real.sqrt (t * (1 - t)) / (2 * pp v ^ 3)
noncomputable def f1 (v : ℝ) : ℝ := -Real.log v - 1
noncomputable def f2 (v : ℝ) : ℝ := -v⁻¹

lemma pp_pos {v : ℝ} (hv : v ∈ Set.Ioo (0:ℝ) 1) : 0 < pp v := by
  unfold pp; apply Real.sqrt_pos.mpr; nlinarith [hv.1, hv.2]

lemma pp_sq {v : ℝ} (hv : v ∈ Set.Ioo (0:ℝ) 1) : pp v ^ 2 = v * (1 - v) := by
  unfold pp; rw [Real.sq_sqrt]; nlinarith [hv.1, hv.2]

lemma hasDerivAt_pp {v : ℝ} (hv : v ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt pp ((1 - 2 * v) / (2 * pp v)) v := by
  have h1 : HasDerivAt (fun w : ℝ => w * (1 - w)) (1 * (1 - v) + v * (-1)) v :=
    (hasDerivAt_id' v).mul ((hasDerivAt_id' v).const_sub 1) |>.congr_deriv (by simp)
  have h2 := h1.sqrt (by nlinarith [hv.1, hv.2])
  exact h2.congr_deriv (by unfold pp; ring)

lemma ct_eq_on {t v : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    RenyiNonaddAllP.ct t v = t + (1 - 2 * t) * v - 2 * Real.sqrt (t * (1 - t)) * pp v := by
  unfold RenyiNonaddAllP.ct pp
  have ha : 0 ≤ t * (1 - v) := by nlinarith
  have hb : 0 ≤ (1 - t) * v := by nlinarith
  have hmul : Real.sqrt (t * (1 - v)) * Real.sqrt ((1 - t) * v) =
      Real.sqrt (t * (1 - t)) * Real.sqrt (v * (1 - v)) := by
    rw [← Real.sqrt_mul ha, ← Real.sqrt_mul (by nlinarith)]
    congr 1; ring
  have e : (Real.sqrt (t * (1 - v)) - Real.sqrt ((1 - t) * v)) ^ 2 =
      Real.sqrt (t * (1 - v)) ^ 2 + Real.sqrt ((1 - t) * v) ^ 2 -
        2 * (Real.sqrt (t * (1 - v)) * Real.sqrt ((1 - t) * v)) := by ring
  rw [e, Real.sq_sqrt ha, Real.sq_sqrt hb, hmul]
  ring

lemma hasDerivAt_ct {t v : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hv : v ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt (RenyiNonaddAllP.ct t) (c1 t v) v := by
  have hev : (fun w => t + (1 - 2 * t) * w - 2 * Real.sqrt (t * (1 - t)) * pp w) =ᶠ[𝓝 v]
      RenyiNonaddAllP.ct t := by
    filter_upwards [Ioo_mem_nhds hv.1 hv.2] with w hw
    rw [ct_eq_on ht0 ht1 hw.1.le hw.2.le]
  apply HasDerivAt.congr_of_eventuallyEq _ hev.symm
  have hp := hasDerivAt_pp hv
  have h3 : HasDerivAt (fun w => t + (1 - 2 * t) * w - 2 * Real.sqrt (t * (1 - t)) * pp w)
      ((1 - 2 * t) * 1 - 2 * Real.sqrt (t * (1 - t)) * ((1 - 2 * v) / (2 * pp v))) v :=
    (((hasDerivAt_id' v).const_mul (1 - 2 * t)).const_add t).sub
      (hp.const_mul (2 * Real.sqrt (t * (1 - t))))
  refine h3.congr_deriv ?_
  unfold c1
  have := pp_pos hv
  field_simp

lemma hasDerivAt_c1 {t v : ℝ} (hv : v ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt (c1 t) (c2 t v) v := by
  have hp := hasDerivAt_pp hv
  have hpos := pp_pos hv
  have h1 : HasDerivAt (fun w : ℝ => 1 - 2 * w) (-2) v :=
    ((hasDerivAt_id' v).const_mul 2).const_sub 1 |>.congr_deriv (by ring)
  have hq := h1.div hp hpos.ne'
  have h4 := (hq.const_mul (Real.sqrt (t * (1 - t)))).const_sub (1 - 2 * t)
  have hfun : c1 t = fun w => (1 - 2 * t) - Real.sqrt (t * (1 - t)) * ((1 - 2 * w) / pp w) := by
    funext w; unfold c1; ring
  rw [hfun]
  refine h4.congr_deriv ?_
  unfold c2
  have hs := pp_sq hv
  field_simp
  rw [hs]; ring

lemma hasDerivAt_f (v : ℝ) (hv : v ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt Real.negMulLog (f1 v) v :=
  Real.hasDerivAt_negMulLog hv.1.ne'

lemma hasDerivAt_f1 (v : ℝ) (hv : v ∈ Set.Ioo (0:ℝ) 1) : HasDerivAt f1 (f2 v) v := by
  have := ((Real.hasDerivAt_log hv.1.ne').neg).sub_const 1
  exact this.congr_deriv (by unfold f2; ring)

/-- curve derivative lemma -/
lemma curve_deriv {k : ℕ} (g g1 g2 : ℝ → ℝ) (u d w : Fin k → ℝ)
    (hg : ∀ x ∈ Set.Ioo (0:ℝ) 1, HasDerivAt g (g1 x) x)
    (hg1 : ∀ x ∈ Set.Ioo (0:ℝ) 1, HasDerivAt g1 (g2 x) x)
    (hu : ∀ r, u r ∈ Set.Ioo (0:ℝ) 1) :
    (∀ᶠ ε in 𝓝 (0:ℝ), HasDerivAt (fun ε => ∑ r, g (u r + ε * d r + ε ^ 2 * w r))
        (∑ r, g1 (u r + ε * d r + ε ^ 2 * w r) * (d r + 2 * ε * w r)) ε) ∧
    HasDerivAt (fun ε => ∑ r, g1 (u r + ε * d r + ε ^ 2 * w r) * (d r + 2 * ε * w r))
        (∑ r, (g2 (u r) * d r ^ 2 + 2 * g1 (u r) * w r)) 0 := by
  have hin : ∀ r (ε : ℝ), HasDerivAt (fun ε => u r + ε * d r + ε ^ 2 * w r)
      (d r + 2 * ε * w r) ε := by
    intro r ε
    have h1 := ((hasDerivAt_id' ε).mul_const (d r)).const_add (u r)
    have h2 := (hasDerivAt_pow 2 ε).mul_const (w r)
    exact (h1.add h2).congr_deriv (by push_cast; ring)
  have hev : ∀ᶠ ε in 𝓝 (0:ℝ), ∀ r, u r + ε * d r + ε ^ 2 * w r ∈ Set.Ioo (0:ℝ) 1 := by
    rw [Filter.eventually_all]
    intro r
    have hc : ContinuousAt (fun ε : ℝ => u r + ε * d r + ε ^ 2 * w r) 0 :=
      (hin r 0).continuousAt
    exact hc.eventually (Ioo_mem_nhds (by simpa using (hu r).1) (by simpa using (hu r).2))
  constructor
  · filter_upwards [hev] with ε hε
    apply HasDerivAt.fun_sum
    intro r _
    exact (hg _ (hε r)).comp ε (hin r ε)
  · apply HasDerivAt.fun_sum
    intro r _
    have hu0 : u r + 0 * d r + (0:ℝ) ^ 2 * w r ∈ Set.Ioo (0:ℝ) 1 := by simpa using hu r
    have hA : HasDerivAt (fun ε => g1 (u r + ε * d r + ε ^ 2 * w r))
        (g2 (u r) * d r) 0 :=
      ((hg1 _ hu0).comp (0:ℝ) (hin r 0)).congr_deriv (by simp)
    have hB : HasDerivAt (fun ε : ℝ => d r + 2 * ε * w r) (2 * w r) 0 :=
      (((hasDerivAt_id' (0:ℝ)).const_mul 2).mul_const (w r)).const_add (d r) |>.congr_deriv
        (by ring)
    exact (hA.mul hB).congr_deriv (by simp; ring)


open RenyiNonaddAllP in
lemma ev_coords {k : ℕ} (u d w : Fin k → ℝ) (hu : ∀ r, u r ∈ Set.Ioo (0:ℝ) 1) :
    ∀ᶠ ε in 𝓝 (0:ℝ), ∀ r, u r + ε * d r + ε ^ 2 * w r ∈ Set.Ioo (0:ℝ) 1 := by
  rw [Filter.eventually_all]
  intro r
  have hc : ContinuousAt (fun ε : ℝ => u r + ε * d r + ε ^ 2 * w r) 0 := by fun_prop
  exact hc.eventually (Ioo_mem_nhds (by simpa using (hu r).1) (by simpa using (hu r).2))

open RenyiNonaddAllP in
lemma no_descent {k : ℕ} {t : ℝ} (u : Fin k → ℝ) (hu : ∀ r, u r ∈ Set.Ioo (0:ℝ) 1)
    (hmin : ∀ v : Fin k → ℝ, v ∈ Dkt k t → ∑ r, v r = ∑ r, u r →
        ∑ r, Real.negMulLog (u r) ≤ ∑ r, Real.negMulLog (v r))
    (d w : Fin k → ℝ) (hd : ∑ r, d r = 0) (hw : ∑ r, w r = 0)
    (hF : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∑ r, Real.negMulLog (u r + ε * d r + ε ^ 2 * w r) <
        ∑ r, Real.negMulLog (u r))
    (hC : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∑ r, ct t (u r + ε * d r + ε ^ 2 * w r) ≤ 1 / (k : ℝ)) :
    False := by
  have hco := nhdsWithin_le_nhds (ev_coords u d w hu) (s := Set.Ioi 0)
  obtain ⟨ε, hε1, hε2, hε3⟩ := (hF.and (hC.and hco)).exists
  have hmem : (fun r => u r + ε * d r + ε ^ 2 * w r) ∈ Dkt k t := by
    refine ⟨fun i => ⟨(hε3 i).1.le, (hε3 i).2.le⟩, ?_⟩
    simpa using hε2
  have hsum : ∑ r, (u r + ε * d r + ε ^ 2 * w r) = ∑ r, u r := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hd, hw]
    ring
  have := hmin _ hmem hsum
  linarith

open RenyiNonaddAllP in
lemma FO {k : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (u : Fin k → ℝ)
    (hu : ∀ r, u r ∈ Set.Ioo (0:ℝ) 1)
    (hmin : ∀ v : Fin k → ℝ, v ∈ Dkt k t → ∑ r, v r = ∑ r, u r →
        ∑ r, Real.negMulLog (u r) ≤ ∑ r, Real.negMulLog (v r))
    (hCu : ∑ r, ct t (u r) ≤ 1 / (k : ℝ))
    (d : Fin k → ℝ) (hd : ∑ r, d r = 0)
    (hcond : ∑ r, ct t (u r) < 1 / (k : ℝ) ∨ ∑ r, c1 t (u r) * d r < 0) :
    0 ≤ ∑ r, f1 (u r) * d r := by
  by_contra hneg
  push Not at hneg
  have hF := (curve_deriv Real.negMulLog f1 f2 u d (fun _ => 0) hasDerivAt_f hasDerivAt_f1 hu).1
  have hF0 : HasDerivAt (fun ε => ∑ r, Real.negMulLog (u r + ε * d r + ε ^ 2 * 0) -
      ∑ r, Real.negMulLog (u r)) (∑ r, f1 (u r) * d r) 0 := by
    have := (hF.self_of_nhds).sub_const (∑ r, Real.negMulLog (u r))
    exact this.congr_deriv (by simp)
  have hT := T1 hF0 (by simp) hneg
  apply no_descent u hu hmin d (fun _ => 0) hd (by simp)
  · filter_upwards [hT] with ε hε
    simp only [zero_mul] at hε
    linarith
  · rcases hcond with hlt | hlt
    · have hc : ContinuousAt (fun ε : ℝ => ∑ r, ct t (u r + ε * d r + ε ^ 2 * 0)) 0 := by
        unfold ct; fun_prop
      have := hc.eventually (gt_mem_nhds (by simpa using hlt))
      filter_upwards [nhdsWithin_le_nhds this] with ε hε
      have := hε.le
      simpa [one_div] using this
    · have hCd := (curve_deriv (ct t) (c1 t) (c2 t) u d (fun _ => 0)
        (fun x hx => hasDerivAt_ct ht0 ht1 hx) (fun x hx => hasDerivAt_c1 hx) hu).1
      have hC0 : HasDerivAt (fun ε => ∑ r, ct t (u r + ε * d r + ε ^ 2 * 0) -
          ∑ r, ct t (u r)) (∑ r, c1 t (u r) * d r) 0 := by
        have := (hCd.self_of_nhds).sub_const (∑ r, ct t (u r))
        exact this.congr_deriv (by simp)
      have hT2 := T1 hC0 (by simp) hlt
      filter_upwards [hT2] with ε hε
      simp only [zero_mul] at hε
      linarith


open RenyiNonaddAllP in
lemma SO {k : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (u : Fin k → ℝ)
    (hu : ∀ r, u r ∈ Set.Ioo (0:ℝ) 1)
    (hmin : ∀ v : Fin k → ℝ, v ∈ Dkt k t → ∑ r, v r = ∑ r, u r →
        ∑ r, Real.negMulLog (u r) ≤ ∑ r, Real.negMulLog (v r))
    (hCu : ∑ r, ct t (u r) ≤ 1 / (k : ℝ))
    (d w : Fin k → ℝ) (hd : ∑ r, d r = 0) (hw : ∑ r, w r = 0)
    (hf1 : ∑ r, f1 (u r) * d r = 0) (hc1 : ∑ r, c1 t (u r) * d r = 0)
    (hf2 : ∑ r, (f2 (u r) * d r ^ 2 + 2 * f1 (u r) * w r) < 0)
    (hc2 : ∑ r, (c2 t (u r) * d r ^ 2 + 2 * c1 t (u r) * w r) < 0) : False := by
  obtain ⟨hFd, hFd2⟩ := curve_deriv Real.negMulLog f1 f2 u d w hasDerivAt_f hasDerivAt_f1 hu
  obtain ⟨hCd, hCd2⟩ := curve_deriv (ct t) (c1 t) (c2 t) u d w
    (fun x hx => hasDerivAt_ct ht0 ht1 hx) (fun x hx => hasDerivAt_c1 hx) hu
  set α := ∑ r, (f2 (u r) * d r ^ 2 + 2 * f1 (u r) * w r) with hα
  set β := ∑ r, (c2 t (u r) * d r ^ 2 + 2 * c1 t (u r) * w r) with hβ
  have hA := hFd.mono (fun ε h => h.sub_const (∑ r, Real.negMulLog (u r)))
  have hB := hCd.mono (fun ε h => h.sub_const (∑ r, ct t (u r)))
  have hTA := T2 hA (by simp) (by simpa using hf1) hFd2 (show α < 2 * (α / 4) by linarith)
  have hTB := T2 hB (by simp) (by simpa using hc1) hCd2 (show β < 2 * (β / 4) by linarith)
  apply no_descent u hu hmin d w hd hw
  · filter_upwards [hTA, self_mem_nhdsWithin] with ε hε hpos
    have hp : (0:ℝ) < ε := hpos
    have : α / 4 * ε ^ 2 < 0 := by
      have : 0 < ε ^ 2 := by positivity
      nlinarith
    linarith
  · filter_upwards [hTB, self_mem_nhdsWithin] with ε hε hpos
    have hp : (0:ℝ) < ε := hpos
    have : β / 4 * ε ^ 2 < 0 := by
      have : 0 < ε ^ 2 := by positivity
      nlinarith
    linarith

lemma sum_ind3 {k : ℕ} (x : Fin k → ℝ) (i p m : Fin k) (a b c : ℝ) :
    ∑ r, x r * (a * (if r = i then 1 else 0) + b * (if r = p then 1 else 0) +
      c * (if r = m then 1 else 0)) = a * x i + b * x p + c * x m := by
  simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero]
  simp [Finset.sum_ite_eq']
  ring

lemma sum_ind3' {k : ℕ} (i p m : Fin k) (a b c : ℝ) :
    ∑ r : Fin k, (a * (if r = i then 1 else 0) + b * (if r = p then 1 else 0) +
      c * (if r = m then 1 else 0)) = a + b + c := by
  have := sum_ind3 (fun _ => (1:ℝ)) i p m a b c
  simp only [one_mul, mul_one] at this
  simpa [Finset.sum_add_distrib] using this

open RenyiNonaddAllP in
lemma lagrange {k : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (u : Fin k → ℝ)
    (hu : ∀ r, u r ∈ Set.Ioo (0:ℝ) 1)
    (hmin : ∀ v : Fin k → ℝ, v ∈ Dkt k t → ∑ r, v r = ∑ r, u r →
        ∑ r, Real.negMulLog (u r) ≤ ∑ r, Real.negMulLog (v r))
    (hCu : ∑ r, ct t (u r) ≤ 1 / (k : ℝ))
    (p m : Fin k) (hpm : c1 t (u p) < c1 t (u m)) (i : Fin k) :
    f1 (u i) * (c1 t (u m) - c1 t (u p)) =
      f1 (u p) * (c1 t (u m) - c1 t (u i)) + f1 (u m) * (c1 t (u i) - c1 t (u p)) := by
  set hp := c1 t (u p); set hm := c1 t (u m); set hi := c1 t (u i)
  set lp := f1 (u p); set lm := f1 (u m); set li := f1 (u i)
  have key : ∀ σ : ℝ, ∀ η : ℝ, 0 < η →
      0 ≤ σ * (hm - hp) * li + (σ * (hi - hm) + η) * lp + (σ * (hp - hi) - η) * lm := by
    intro σ η hη
    have := FO ht0 ht1 u hu hmin hCu
      (fun r => σ * (hm - hp) * (if r = i then 1 else 0) + (σ * (hi - hm) + η) *
        (if r = p then 1 else 0) + (σ * (hp - hi) - η) * (if r = m then 1 else 0))
      (by
        have := sum_ind3 (fun _ => (1:ℝ)) i p m (σ * (hm - hp)) (σ * (hi - hm) + η)
          (σ * (hp - hi) - η)
        simp only [one_mul] at this
        rw [this]; ring)
      (Or.inr (by
        rw [sum_ind3 (fun r => c1 t (u r)) i p m]
        nlinarith))
    rw [sum_ind3 (fun r => f1 (u r)) i p m] at this
    linarith
  have L := li * (hm - hp) - (lp * (hm - hi) + lm * (hi - hp))
  by_contra hne
  have hne' : li * (hm - hp) - (lp * (hm - hi) + lm * (hi - hp)) ≠ 0 := by
    intro h; apply hne; linarith
  rcases lt_or_gt_of_ne hne' with hlt | hgt
  · -- use σ = 1
    set D := li * (hm - hp) - (lp * (hm - hi) + lm * (hi - hp))
    have hη : 0 < -D / (2 * (|lp - lm| + 1)) := by
      apply div_pos (by linarith); positivity
    have := key 1 _ hη
    have hb : -D / (2 * (|lp - lm| + 1)) * (lp - lm) ≤ -D / 2 := by
      have h1 : -D / (2 * (|lp - lm| + 1)) * (lp - lm) ≤ -D / (2 * (|lp - lm| + 1)) * |lp - lm| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) hη.le
      have h2 : -D / (2 * (|lp - lm| + 1)) * |lp - lm| ≤ -D / 2 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [abs_nonneg (lp - lm)]
      linarith
    nlinarith
  · set D := li * (hm - hp) - (lp * (hm - hi) + lm * (hi - hp))
    have hη : 0 < D / (2 * (|lp - lm| + 1)) := by
      apply div_pos (by linarith); positivity
    have := key (-1) _ hη
    have hb : D / (2 * (|lp - lm| + 1)) * (lp - lm) ≤ D / 2 := by
      have h1 : D / (2 * (|lp - lm| + 1)) * (lp - lm) ≤ D / (2 * (|lp - lm| + 1)) * |lp - lm| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) hη.le
      have h2 : D / (2 * (|lp - lm| + 1)) * |lp - lm| ≤ D / 2 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [abs_nonneg (lp - lm)]
      linarith
    nlinarith


lemma c2_pos {t v : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) (hv : v ∈ Set.Ioo (0:ℝ) 1) : 0 < c2 t v := by
  unfold c2
  have : 0 < Real.sqrt (t * (1 - t)) := Real.sqrt_pos.mpr (by nlinarith [ht.1, ht.2])
  have := pp_pos hv
  positivity

lemma c1_strictMono {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) : StrictMonoOn (c1 t) (Set.Ioo 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo 0 1)
  · intro x hx; exact (hasDerivAt_c1 hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    rw [(hasDerivAt_c1 hx).deriv]
    exact c2_pos ht hx

lemma g_strictMono : StrictMonoOn (fun v : ℝ => v * (1 - v) ^ 3) (Set.Icc 0 (1/4)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 (1/4))
  · exact Continuous.continuousOn (by fun_prop)
  · intro x hx
    rw [interior_Icc] at hx
    have hd : HasDerivAt (fun v : ℝ => v * (1 - v) ^ 3) (1 * (1 - x) ^ 3 + x * (3 * (1 - x) ^ 2 * (-1))) x := by
      have h1 := (hasDerivAt_id' x).mul (((hasDerivAt_id' x).const_sub 1).pow 3)
      exact h1.congr_deriv (by simp)
    rw [hd.deriv]
    have h1 : 0 < 1 - x := by linarith [hx.2]
    have h2 : 0 < 1 - 4 * x := by linarith [hx.2]
    have : 1 * (1 - x) ^ 3 + x * (3 * (1 - x) ^ 2 * (-1)) = (1 - x) ^ 2 * (1 - 4 * x) := by ring
    rw [this]; positivity

/-- `v * c2 t v` is strictly decreasing on `(0, 1/4]` -/
lemma q_anti {t x y : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) (hx : 0 < x) (hxy : x < y) (hy : y ≤ 1/4) :
    y * c2 t y < x * c2 t x := by
  have hxI : x ∈ Set.Ioo (0:ℝ) 1 := ⟨hx, by linarith⟩
  have hyI : y ∈ Set.Ioo (0:ℝ) 1 := ⟨by linarith, by linarith⟩
  have hK : 0 < Real.sqrt (t * (1 - t)) := Real.sqrt_pos.mpr (by nlinarith [ht.1, ht.2])
  have hpx := pp_pos hxI
  have hpy := pp_pos hyI
  have hsx := pp_sq hxI
  have hsy := pp_sq hyI
  have hg := g_strictMono ⟨hx.le, by linarith⟩ ⟨by linarith, hy⟩ hxy
  simp only at hg
  -- y * pp x ^ 3 < x * pp y ^ 3
  have hsq : (y * pp x ^ 3) ^ 2 < (x * pp y ^ 3) ^ 2 := by
    have e1 : (y * pp x ^ 3) ^ 2 = y ^ 2 * (x * (1 - x)) ^ 3 := by
      rw [show (y * pp x ^ 3) ^ 2 = y ^ 2 * (pp x ^ 2) ^ 3 by ring, hsx]
    have e2 : (x * pp y ^ 3) ^ 2 = x ^ 2 * (y * (1 - y)) ^ 3 := by
      rw [show (x * pp y ^ 3) ^ 2 = x ^ 2 * (pp y ^ 2) ^ 3 by ring, hsy]
    rw [e1, e2]
    have hy0 : 0 < y := by linarith
    have hxy0 : 0 < x ^ 2 * y ^ 2 := by positivity
    have : y ^ 2 * (x * (1 - x)) ^ 3 = (x ^ 2 * y ^ 2) * (x * (1 - x) ^ 3) := by ring
    have h2 : x ^ 2 * (y * (1 - y)) ^ 3 = (x ^ 2 * y ^ 2) * (y * (1 - y) ^ 3) := by ring
    rw [this, h2]
    exact mul_lt_mul_of_pos_left hg hxy0
  have hlt : y * pp x ^ 3 < x * pp y ^ 3 := lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
  unfold c2
  rw [show y * (Real.sqrt (t * (1 - t)) / (2 * pp y ^ 3)) = Real.sqrt (t * (1 - t)) * y / (2 * pp y ^ 3) by ring,
    show x * (Real.sqrt (t * (1 - t)) / (2 * pp x ^ 3)) = Real.sqrt (t * (1 - t)) * x / (2 * pp x ^ 3) by ring,
    div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

lemma hasDerivAt_fmu {t μ v : ℝ} (hv : v ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt (fun w => Real.log w - μ * c1 t w) (v⁻¹ - μ * c2 t v) v :=
  (Real.hasDerivAt_log hv.1.ne').sub ((hasDerivAt_c1 hv).const_mul μ)

lemma fmu_eq_imp {t μ x y : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) (hx : 0 < x) (hxy : x < y)
    (hy : y ≤ 1/4) (heq : Real.log x - μ * c1 t x = Real.log y - μ * c1 t y) :
    μ * (y * c2 t y) < 1 ∧ 1 < μ * (x * c2 t x) := by
  have hsub : Set.Icc x y ⊆ Set.Ioo (0:ℝ) 1 := fun v hv => ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have hcont : ContinuousOn (fun w => Real.log w - μ * c1 t w) (Set.Icc x y) :=
    fun v hv => (hasDerivAt_fmu (μ := μ) (t := t) (hsub hv)).continuousAt.continuousWithinAt
  constructor
  · by_contra hcon
    push Not at hcon
    have hyc : 0 < y * c2 t y := mul_pos (by linarith) (c2_pos ht ⟨by linarith, by linarith⟩)
    have hμ : 0 < μ := by
      by_contra h; push Not at h; nlinarith
    have hanti : StrictAntiOn (fun w => Real.log w - μ * c1 t w) (Set.Icc x y) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc x y) hcont
      intro v hv
      rw [interior_Icc] at hv
      have hvI : v ∈ Set.Ioo (0:ℝ) 1 := hsub ⟨hv.1.le, hv.2.le⟩
      rw [(hasDerivAt_fmu (μ := μ) (t := t) hvI).deriv]
      have hq := q_anti ht (by linarith [hv.1]) hv.2 hy
      have hv0 : 0 < v := by linarith [hv.1]
      have : 1 < μ * (v * c2 t v) := by nlinarith
      have h2 : v⁻¹ - μ * c2 t v = (1 - μ * (v * c2 t v)) / v := by field_simp
      rw [h2]
      exact div_neg_of_neg_of_pos (by linarith) hv0
    have := hanti ⟨le_refl x, hxy.le⟩ ⟨hxy.le, le_refl y⟩ hxy
    simp only at this
    linarith
  · by_contra hcon
    push Not at hcon
    have hmono : StrictMonoOn (fun w => Real.log w - μ * c1 t w) (Set.Icc x y) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc x y) hcont
      intro v hv
      rw [interior_Icc] at hv
      have hvI : v ∈ Set.Ioo (0:ℝ) 1 := hsub ⟨hv.1.le, hv.2.le⟩
      rw [(hasDerivAt_fmu (μ := μ) (t := t) hvI).deriv]
      have hv0 : 0 < v := by linarith [hv.1]
      have hq := q_anti ht hx hv.1 (by linarith [hv.2])
      have hvc : 0 < v * c2 t v := mul_pos hv0 (c2_pos ht hvI)
      have : μ * (v * c2 t v) < 1 := by
        rcases lt_trichotomy μ 0 with h | h | h
        · nlinarith
        · rw [h]; norm_num
        · nlinarith
      have h2 : v⁻¹ - μ * c2 t v = (1 - μ * (v * c2 t v)) / v := by field_simp
      rw [h2]
      exact div_pos (by linarith) hv0
    have := hmono ⟨le_refl x, hxy.le⟩ ⟨hxy.le, le_refl y⟩ hxy
    simp only at this
    linarith


open RenyiNonaddAllP in
lemma step4 {k : ℕ} {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) (u : Fin k → ℝ)
    (hu : ∀ r, u r ∈ Set.Ioo (0:ℝ) (1/4))
    (hmin : ∀ v : Fin k → ℝ, v ∈ Dkt k t → ∑ r, v r = ∑ r, u r →
        ∑ r, Real.negMulLog (u r) ≤ ∑ r, Real.negMulLog (v r))
    (hCu : ∑ r, ct t (u r) ≤ 1 / (k : ℝ))
    (p m : Fin k) (hpm : u p < u m) :
    ∃ j0, ∀ i, i ≠ j0 → u i = u p ∧ u p < u j0 := by
  have hu1 : ∀ r, u r ∈ Set.Ioo (0:ℝ) 1 := fun r => ⟨(hu r).1, by linarith [(hu r).2]⟩
  have ht0 : 0 ≤ t := ht.1.le
  have ht1 : t ≤ 1 := ht.2.le
  have hcpm : c1 t (u p) < c1 t (u m) := c1_strictMono ht (hu1 p) (hu1 m) hpm
  have hne : c1 t (u m) - c1 t (u p) ≠ 0 := by linarith
  set μ := (Real.log (u m) - Real.log (u p)) / (c1 t (u m) - c1 t (u p)) with hμ
  have hμm : μ * (c1 t (u m) - c1 t (u p)) = Real.log (u m) - Real.log (u p) :=
    div_mul_cancel₀ _ hne
  have hlag : ∀ i, Real.log (u i) - μ * c1 t (u i) = Real.log (u p) - μ * c1 t (u p) := by
    intro i
    have h := lagrange ht0 ht1 u hu1 hmin hCu p m hcpm i
    unfold f1 at h
    have hz : (Real.log (u i) - μ * c1 t (u i) - (Real.log (u p) - μ * c1 t (u p))) *
        (c1 t (u m) - c1 t (u p)) = 0 := by
      linear_combination (-1:ℝ) * h - (c1 t (u i) - c1 t (u p)) * hμm
    rcases mul_eq_zero.mp hz with h1 | h1
    · linarith
    · exact absurd h1 hne
  obtain ⟨j0, -, hj0⟩ := Finset.exists_max_image Finset.univ u ⟨p, Finset.mem_univ p⟩
  have hj0' : ∀ i, u i ≤ u j0 := fun i => hj0 i (Finset.mem_univ i)
  have hpb : u p < u j0 := lt_of_lt_of_le hpm (hj0' m)
  have hval : ∀ i, u i ≠ u j0 → u i = u p := by
    intro i hi
    have hib : u i < u j0 := lt_of_le_of_ne (hj0' i) hi
    by_contra hip
    rcases lt_or_gt_of_ne hip with h | h
    · have e1 := (fmu_eq_imp ht (hu1 i).1 h (hu p).2.le (by rw [hlag i, hlag p])).1
      have e2 := (fmu_eq_imp ht (hu1 p).1 hpb (hu j0).2.le (by rw [hlag p, hlag j0])).2
      linarith
    · have e1 := (fmu_eq_imp ht (hu1 p).1 h (hu i).2.le (by rw [hlag p, hlag i])).1
      have e2 := (fmu_eq_imp ht (hu1 i).1 hib (hu j0).2.le (by rw [hlag i, hlag j0])).2
      linarith
  have honce : ∀ i, i ≠ j0 → u i ≠ u j0 := by
    intro i hij hieq
    have hpj : p ≠ j0 := by intro h; rw [h] at hpb; linarith
    have hpi : p ≠ i := by intro h; rw [h] at hpb; linarith
    set a := u p with ha
    set bb := u j0 with hb
    have hb0 : 0 < bb := (hu1 j0).1
    have hΔ : 0 < c1 t bb - c1 t a := by
      have := c1_strictMono ht (hu1 p) (hu1 j0) hpb; linarith
    have hab := (fmu_eq_imp ht (hu1 p).1 hpb (hu j0).2.le (by rw [hlag p, hlag j0])).1
    have hc2b : 0 < c2 t bb := c2_pos ht (hu1 j0)
    have hgap : 0 < 1 / bb - μ * c2 t bb := by
      have : μ * c2 t bb < 1 / bb := by
        rw [lt_div_iff₀ hb0]
        have e : μ * c2 t bb * bb = μ * (bb * c2 t bb) := by ring
        rw [e]; exact hab
      linarith
    set ε0 := (1 / bb - μ * c2 t bb) / (2 * (|μ| + 1)) with hε0
    have hε0pos : 0 < ε0 := by rw [hε0]; positivity
    have hμε : μ * (c2 t bb + ε0) < 1 / bb := by
      have h1 : μ * ε0 ≤ |μ| * ε0 := mul_le_mul_of_nonneg_right (le_abs_self μ) hε0pos.le
      have h2 : |μ| * ε0 < (1 / bb - μ * c2 t bb) / 2 := by
        rw [hε0, mul_div_assoc']
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [abs_nonneg μ]
      nlinarith
    set τ := (c2 t bb + ε0) / (c1 t bb - c1 t a) with hτ
    have hτΔ : τ * (c1 t bb - c1 t a) = c2 t bb + ε0 := div_mul_cancel₀ _ hΔ.ne'
    have hlogab : Real.log bb - Real.log a = μ * (c1 t bb - c1 t a) := by
      have := hlag j0; linarith
    let d : Fin k → ℝ := fun r => 1 * (if r = i then 1 else 0) + 0 * (if r = p then 1 else 0) +
      (-1) * (if r = j0 then 1 else 0)
    let w : Fin k → ℝ := fun r => 0 * (if r = i then 1 else 0) + τ * (if r = p then 1 else 0) +
      (-τ) * (if r = j0 then 1 else 0)
    have hd2 : ∀ r, d r ^ 2 = 1 * (if r = i then 1 else 0) + 0 * (if r = p then 1 else 0) +
        1 * (if r = j0 then 1 else 0) := by
      intro r
      by_cases h1 : r = i
      · subst h1; simp [d, hij]
      · by_cases h2 : r = j0
        · subst h2; simp [d, h1]
        · simp [d, h1, h2]
    have hsplit : ∀ (g1 g2 : ℝ → ℝ), ∑ r, (g2 (u r) * d r ^ 2 + 2 * g1 (u r) * w r) =
        ∑ r, g2 (u r) * (1 * (if r = i then 1 else 0) + 0 * (if r = p then 1 else 0) +
          1 * (if r = j0 then 1 else 0)) +
        ∑ r, g1 (u r) * (0 * (if r = i then 1 else 0) + (2 * τ) * (if r = p then 1 else 0) +
          (-(2 * τ)) * (if r = j0 then 1 else 0)) := by
      intro g1 g2
      rw [← Finset.sum_add_distrib]
      congr 1; ext r; rw [hd2 r]; simp only [w]; ring
    apply SO ht0 ht1 u hu1 hmin hCu d w
    · simp only [d]; rw [sum_ind3']; ring
    · simp only [w]; rw [sum_ind3']; ring
    · simp only [d]; rw [sum_ind3 (fun r => f1 (u r)) i p j0, hieq]; ring
    · simp only [d]; rw [sum_ind3 (fun r => c1 t (u r)) i p j0, hieq]; ring
    · rw [hsplit, sum_ind3 (fun r => f2 (u r)) i p j0, sum_ind3 (fun r => f1 (u r)) i p j0, hieq]
      simp only [f1, f2]
      have : (1:ℝ) * -bb⁻¹ + 0 * -a⁻¹ + 1 * -bb⁻¹ +
          (0 * (-Real.log bb - 1) + 2 * τ * (-Real.log a - 1) + -(2 * τ) * (-Real.log bb - 1)) =
          -2 / bb + 2 * (τ * (Real.log bb - Real.log a)) := by ring
      rw [this, hlogab]
      have : τ * (μ * (c1 t bb - c1 t a)) = μ * (c2 t bb + ε0) := by rw [← hτΔ]; ring
      rw [this]
      have : -2 / bb = -2 * (1 / bb) := by ring
      rw [this]; linarith
    · rw [hsplit, sum_ind3 (fun r => c2 t (u r)) i p j0, sum_ind3 (fun r => c1 t (u r)) i p j0,
        hieq]
      have : (1:ℝ) * c2 t bb + 0 * c2 t a + 1 * c2 t bb +
          (0 * c1 t bb + 2 * τ * c1 t a + -(2 * τ) * c1 t bb) =
          2 * c2 t bb - 2 * (τ * (c1 t bb - c1 t a)) := by ring
      rw [this, hτΔ]; linarith
  exact ⟨j0, fun i hi => ⟨hval i (honce i hi), hpb⟩⟩


/-- Step 1a: coordinates of `D_{k,t}` are at most `ū_{k,t}` -/
lemma le_ubar {k : ℕ} {t v : ℝ} (hk : 2 ≤ k) (ht0 : 0 < t) (ht2 : t < 1 - 1 / (k : ℝ))
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hc : RenyiNonaddAllP.ct t v ≤ 1 / (k : ℝ)) :
    v ≤ RenyiNonaddAllP.ubar k t := by
  have hk2 : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (0:ℝ) < k := by linarith
  have hk1 : 1 / (k : ℝ) < 1 := by rw [div_lt_one hkpos]; linarith
  have hk0 : 0 < 1 / (k:ℝ) := by positivity
  have ht1 : t < 1 := by linarith
  set a := Real.sqrt t with ha_def
  set bq := Real.sqrt (1 - t) with hb_def
  set p := Real.sqrt (1 - v) with hp_def
  set q := Real.sqrt v with hq_def
  set δ := Real.sqrt (1 / (k : ℝ)) with hδ_def
  set W := Real.sqrt (1 - 1 / (k : ℝ)) with hW_def
  have ha2 : a ^ 2 = t := Real.sq_sqrt ht0.le
  have hb2 : bq ^ 2 = 1 - t := Real.sq_sqrt (by linarith)
  have hp2 : p ^ 2 = 1 - v := Real.sq_sqrt (by linarith)
  have hq2 : q ^ 2 = v := Real.sq_sqrt hv0
  have hδ2 : δ ^ 2 = 1 / (k : ℝ) := Real.sq_sqrt (by positivity)
  have hW2 : W ^ 2 = 1 - 1 / (k : ℝ) := Real.sq_sqrt (by linarith)
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hb0 : 0 ≤ bq := Real.sqrt_nonneg _
  have hp0 : 0 ≤ p := Real.sqrt_nonneg _
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hδ0 : 0 ≤ δ := Real.sqrt_nonneg _
  have hW0 : 0 < W := Real.sqrt_pos.mpr (by linarith)
  -- ct in terms of a, b, p, q
  have hct : RenyiNonaddAllP.ct t v = (a * p - bq * q) ^ 2 := by
    unfold RenyiNonaddAllP.ct
    rw [Real.sqrt_mul ht0.le, Real.sqrt_mul (by linarith : (0:ℝ) ≤ 1 - t)]
  set e := a * p - bq * q with he
  set w := a * q + bq * p with hw
  have hw0 : 0 ≤ w := by positivity
  have hsum : e ^ 2 + w ^ 2 = 1 := by
    have : e ^ 2 + w ^ 2 = (a ^ 2 + bq ^ 2) * (p ^ 2 + q ^ 2) := by rw [he, hw]; ring
    rw [this, ha2, hb2, hp2, hq2]; ring
  have hqid : q = a * w - bq * e := by
    have : a * w - bq * e = q * (a ^ 2 + bq ^ 2) := by rw [hw, he]; ring
    rw [this, ha2, hb2]; ring
  have he2 : e ^ 2 ≤ δ ^ 2 := by rw [hδ2, ← hct]; exact hc
  have heabs : |e| ≤ δ := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hδ0]; exact Real.sqrt_le_sqrt he2
  have hel : -δ ≤ e := by linarith [neg_abs_le e]
  have heu : e ≤ δ := by linarith [le_abs_self e]
  have hwW : W ≤ w := by
    have : W ^ 2 ≤ w ^ 2 := by rw [hW2]; nlinarith
    exact (pow_le_pow_iff_left₀ hW0.le hw0 (by norm_num)).mp this
  have haδ : a * δ ≤ bq * W := by
    have h1 : (a * δ) ^ 2 ≤ (bq * W) ^ 2 := by
      rw [mul_pow, mul_pow, ha2, hb2, hδ2, hW2]
      have : t * (1 / (k:ℝ)) ≤ (1 - t) * (1 - 1 / (k:ℝ)) := by nlinarith
      linarith
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp h1
  have hmain : q ≤ a * W + bq * δ := by
    have hprod : (w - W) * (w + W) = (δ - e) * (δ + e) := by
      linear_combination hsum - hW2 - hδ2
    have hde : 0 ≤ δ + e := by linarith
    have hkey : (w + W) * (a * (w - W) - bq * (δ + e)) ≤ 0 := by
      have h1 : a * ((w - W) * (w + W)) ≤ 2 * (a * δ) * (δ + e) := by
        rw [hprod]
        have : a * ((δ - e) * (δ + e)) - 2 * (a * δ) * (δ + e) = -(a * (δ + e) ^ 2) := by ring
        have := mul_nonneg ha0 (sq_nonneg (δ + e))
        linarith
      have h2 : 2 * (a * δ) * (δ + e) ≤ 2 * (bq * W) * (δ + e) := by
        have := mul_le_mul_of_nonneg_right haδ hde
        linarith
      have h3 : 2 * (bq * W) * (δ + e) ≤ bq * (w + W) * (δ + e) := by
        have := mul_le_mul_of_nonneg_left (show 2 * W ≤ w + W by linarith) (mul_nonneg hb0 hde)
        have e3 : 2 * (bq * W) * (δ + e) = bq * (δ + e) * (2 * W) := by ring
        have e4 : bq * (w + W) * (δ + e) = bq * (δ + e) * (w + W) := by ring
        linarith
      have e5 : (w + W) * (a * (w - W) - bq * (δ + e)) =
          a * ((w - W) * (w + W)) - bq * (w + W) * (δ + e) := by ring
      linarith
    have hpos : 0 < w + W := by linarith
    have : a * (w - W) - bq * (δ + e) ≤ 0 := by
      by_contra hh; push Not at hh
      have := mul_pos hpos hh; linarith
    rw [hqid]; linarith
  have hubar : RenyiNonaddAllP.ubar k t = (a * W + bq * δ) ^ 2 := by
    unfold RenyiNonaddAllP.ubar
    rw [Real.sqrt_mul ht0.le, show (1 - t) / (k:ℝ) = (1 - t) * (1 / (k:ℝ)) by ring,
      Real.sqrt_mul (by linarith : (0:ℝ) ≤ 1 - t)]
  rw [hubar, ← hq2]
  exact pow_le_pow_left₀ hq0 hmain 2


lemma sum_three {k : ℕ} (h : Fin k → ℝ) (i j l : Fin k) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (hz : ∀ r, r ≠ i → r ≠ j → r ≠ l → h r = 0) : ∑ r, h r = h i + h j + h l := by
  have hsub : ({i, j, l} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub (fun r _ hr => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
    exact hz r hr.1 hr.2.1 hr.2.2)]
  rw [Finset.sum_insert (by simp [hij, hil]), Finset.sum_insert (by simp [hjl]),
    Finset.sum_singleton]
  ring

open RenyiNonaddAllP in
lemma step2_final {k : ℕ} {t : ℝ} (u : Fin k → ℝ)
    (hD : u ∈ Dkt k t)
    (hmin : ∀ v ∈ Dkt k t, ∑ r, v r = ∑ r, u r →
      ∑ r, Real.negMulLog (u r) ≤ ∑ r, Real.negMulLog (v r))
    (i j l : Fin k) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (hz : u l = 0)
    (ρ : ℝ → ℝ)
    (hF : ∀ᶠ ε in 𝓝[>] (0:ℝ), Real.negMulLog (u i - ε) + Real.negMulLog (u j + ε - ρ ε) -
      Real.negMulLog (u i) - Real.negMulLog (u j) + Real.negMulLog (ρ ε) < 0)
    (hC : ∀ᶠ ε in 𝓝[>] (0:ℝ), ct t (u i - ε) + ct t (u j + ε - ρ ε) - ct t (u i) - ct t (u j) +
      (ct t (ρ ε) - ct t 0) < 0)
    (hR : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 ≤ u i - ε ∧ u i - ε ≤ 1 ∧ 0 ≤ u j + ε - ρ ε ∧
      u j + ε - ρ ε ≤ 1 ∧ 0 ≤ ρ ε ∧ ρ ε ≤ 1) : False := by
  obtain ⟨ε, hFε, hCε, hRε⟩ := (hF.and (hC.and hR)).exists
  let v : Fin k → ℝ := fun r => if r = i then u i - ε else if r = j then u j + ε - ρ ε else
    if r = l then ρ ε else u r
  have hvi : v i = u i - ε := by simp [v]
  have hvj : v j = u j + ε - ρ ε := by simp [v, hij.symm]
  have hvl : v l = ρ ε := by simp [v, hil.symm, hjl.symm]
  have hvo : ∀ r, r ≠ i → r ≠ j → r ≠ l → v r = u r := by
    intro r h1 h2 h3; simp [v, h1, h2, h3]
  have hsum3 : ∀ g : ℝ → ℝ, ∑ r, g (v r) = ∑ r, g (u r) + (g (v i) - g (u i)) +
      (g (v j) - g (u j)) + (g (v l) - g (u l)) := by
    intro g
    have := sum_three (fun r => g (v r) - g (u r)) i j l hij hil hjl
      (fun r h1 h2 h3 => by show g (v r) - g (u r) = 0; rw [hvo r h1 h2 h3]; ring)
    rw [Finset.sum_sub_distrib] at this
    linarith
  have hmem : v ∈ Dkt k t := by
    refine ⟨fun r => ?_, ?_⟩
    · by_cases h1 : r = i
      · subst h1; rw [hvi]; exact ⟨hRε.1, hRε.2.1⟩
      · by_cases h2 : r = j
        · subst h2; rw [hvj]; exact ⟨hRε.2.2.1, hRε.2.2.2.1⟩
        · by_cases h3 : r = l
          · subst h3; rw [hvl]; exact ⟨hRε.2.2.2.2.1, hRε.2.2.2.2.2⟩
          · rw [hvo r h1 h2 h3]; exact hD.1 r
    · have h := hsum3 (ct t)
      rw [hvi, hvj, hvl, hz] at h
      have := hD.2
      linarith
  have hsumv : ∑ r, v r = ∑ r, u r := by
    have h := hsum3 id
    simp only [id] at h
    rw [h, hvi, hvj, hvl, hz]; ring
  have h1 := hmin v hmem hsumv
  have h2 := hsum3 Real.negMulLog
  rw [hvi, hvj, hvl, hz, Real.negMulLog_zero] at h2
  linarith

lemma negMulLog_sq (y : ℝ) : Real.negMulLog (y ^ 2) = 2 * y * Real.negMulLog y := by
  unfold Real.negMulLog
  rw [Real.log_pow]; push_cast; ring

/-- `negMulLog (M ε^(2q)) ≤ η ε^q` eventually -/
lemma small_f (M η : ℝ) (hM : 0 < M) (hη : 0 < η) (q : ℕ) (hq : 0 < q) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), Real.negMulLog (M * ε ^ (2 * q)) ≤ η * ε ^ q := by
  have hc : ContinuousAt (fun ε : ℝ => Real.negMulLog (Real.sqrt M * ε ^ q)) 0 := by
    apply Real.continuous_negMulLog.continuousAt.comp; fun_prop
  have hlim : Tendsto (fun ε : ℝ => Real.negMulLog (Real.sqrt M * ε ^ q)) (𝓝 0)
      (𝓝 (Real.negMulLog (Real.sqrt M * (0:ℝ) ^ q))) := hc
  have hsM : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM
  have hbound : ∀ᶠ ε in 𝓝 (0:ℝ), Real.negMulLog (Real.sqrt M * ε ^ q) <
      Real.negMulLog (Real.sqrt M * (0:ℝ) ^ q) + η / (2 * Real.sqrt M) :=
    hlim.eventually (gt_mem_nhds (by have : 0 < η / (2 * Real.sqrt M) := by positivity
                                     linarith))
  filter_upwards [nhdsWithin_le_nhds hbound, self_mem_nhdsWithin] with ε hε hpos
  have hp : (0:ℝ) < ε := hpos
  have h0 : Real.sqrt M * (0:ℝ) ^ q = 0 := by rw [zero_pow hq.ne']; ring
  rw [h0, Real.negMulLog_zero, zero_add] at hε
  have e : M * ε ^ (2 * q) = (Real.sqrt M * ε ^ q) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hM.le, ← pow_mul, mul_comm q 2]
  rw [e, negMulLog_sq]
  have hεq : 0 < ε ^ q := pow_pos hp q
  have : 2 * (Real.sqrt M * ε ^ q) * Real.negMulLog (Real.sqrt M * ε ^ q) ≤
      2 * (Real.sqrt M * ε ^ q) * (η / (2 * Real.sqrt M)) :=
    mul_le_mul_of_nonneg_left hε.le (by positivity)
  have e2 : 2 * (Real.sqrt M * ε ^ q) * (η / (2 * Real.sqrt M)) = η * ε ^ q := by
    field_simp
  linarith


lemma small_c_pt {t y : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hy : 0 ≤ y) (hy2 : y ^ 2 ≤ 3 / 4) :
    RenyiNonaddAllP.ct t (y ^ 2) - RenyiNonaddAllP.ct t 0 ≤ y ^ 2 - Real.sqrt (t * (1 - t)) * y := by
  rw [ct_eq_on ht0 ht1 (sq_nonneg y) (by linarith), ct_eq_on ht0 ht1 le_rfl zero_le_one]
  have hp0 : pp 0 = 0 := by simp [pp]
  have hpy : pp (y ^ 2) = y * Real.sqrt (1 - y ^ 2) := by
    unfold pp
    rw [Real.sqrt_mul (sq_nonneg y), Real.sqrt_sq hy]
  have hs : 1 / 2 ≤ Real.sqrt (1 - y ^ 2) := by
    rw [show (1:ℝ) / 2 = Real.sqrt ((1/2) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by nlinarith)
  rw [hp0, hpy]
  have hK : 0 ≤ Real.sqrt (t * (1 - t)) := Real.sqrt_nonneg _
  have h1 : Real.sqrt (t * (1 - t)) * y * (1 / 2) ≤ Real.sqrt (t * (1 - t)) * y * Real.sqrt (1 - y ^ 2) :=
    mul_le_mul_of_nonneg_left hs (mul_nonneg hK hy)
  nlinarith [sq_nonneg y]

lemma small_c {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (M : ℝ) (hM : 0 < M) (q : ℕ) (hq : 0 < q) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), RenyiNonaddAllP.ct t (M * ε ^ (2 * q)) - RenyiNonaddAllP.ct t 0 ≤
      M * ε ^ (2 * q) - Real.sqrt (t * (1 - t)) * Real.sqrt M * ε ^ q := by
  have hc : ContinuousAt (fun ε : ℝ => (Real.sqrt M * ε ^ q) ^ 2) 0 := by fun_prop
  have h0 : (Real.sqrt M * (0:ℝ) ^ q) ^ 2 = 0 := by rw [zero_pow hq.ne']; ring
  have hev : ∀ᶠ ε in 𝓝 (0:ℝ), (Real.sqrt M * ε ^ q) ^ 2 < 3 / 4 := by
    have := hc.eventually (gt_mem_nhds (show (Real.sqrt M * (0:ℝ) ^ q) ^ 2 < 3 / 4 by
      rw [h0]; norm_num))
    exact this
  filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with ε hε hpos
  have hp : (0:ℝ) < ε := hpos
  have e : M * ε ^ (2 * q) = (Real.sqrt M * ε ^ q) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hM.le, ← pow_mul, mul_comm q 2]
  rw [e]
  have := small_c_pt ht0 ht1 (by positivity : 0 ≤ Real.sqrt M * ε ^ q) hε.le
  linarith

lemma two_coord (g g1 g2 : ℝ → ℝ) (hg : ∀ x ∈ Set.Ioo (0:ℝ) 1, HasDerivAt g (g1 x) x)
    (hg1 : ∀ x ∈ Set.Ioo (0:ℝ) 1, HasDerivAt g1 (g2 x) x)
    (x y : ℝ) (hx : x ∈ Set.Ioo (0:ℝ) 1) (hy : y ∈ Set.Ioo (0:ℝ) 1) (ρ ρ1 : ℝ → ℝ) (ρ2 : ℝ)
    (hρ : ∀ ε, HasDerivAt ρ (ρ1 ε) ε) (hρ1 : HasDerivAt ρ1 ρ2 0) (hρ0 : ρ 0 = 0)
    (hρ10 : ρ1 0 = 0) :
    (∀ᶠ ε in 𝓝 (0:ℝ), HasDerivAt (fun ε => g (x - ε) + g (y + ε - ρ ε) - g x - g y)
      (g1 (x - ε) * (-1) + g1 (y + ε - ρ ε) * (1 - ρ1 ε)) ε) ∧
    HasDerivAt (fun ε => g1 (x - ε) * (-1) + g1 (y + ε - ρ ε) * (1 - ρ1 ε))
      (g2 x + g2 y - g1 y * ρ2) 0 := by
  have hin1 : ∀ ε : ℝ, HasDerivAt (fun ε => x - ε) (-1) ε := fun ε =>
    ((hasDerivAt_id' ε).const_sub x).congr_deriv (by ring)
  have hin2 : ∀ ε : ℝ, HasDerivAt (fun ε => y + ε - ρ ε) (1 - ρ1 ε) ε := fun ε =>
    (((hasDerivAt_id' ε).const_add y).sub (hρ ε)).congr_deriv (by ring)
  have hc1 : ContinuousAt (fun ε : ℝ => x - ε) 0 := (hin1 0).continuousAt
  have hc2 : ContinuousAt (fun ε : ℝ => y + ε - ρ ε) 0 := (hin2 0).continuousAt
  have hev1 := hc1.eventually (Ioo_mem_nhds (by simpa using hx.1) (by simpa using hx.2))
  have hev2 := hc2.eventually (Ioo_mem_nhds (by simpa [hρ0] using hy.1) (by simpa [hρ0] using hy.2))
  constructor
  · filter_upwards [hev1, hev2] with ε h1 h2
    have := (((hg _ h1).comp ε (hin1 ε)).add ((hg _ h2).comp ε (hin2 ε))).sub_const (g x)
      |>.sub_const (g y)
    exact this
  · have hx0 : x - 0 ∈ Set.Ioo (0:ℝ) 1 := by simpa using hx
    have hy0 : y + 0 - ρ 0 ∈ Set.Ioo (0:ℝ) 1 := by simpa [hρ0] using hy
    have hA : HasDerivAt (fun ε => g1 (x - ε) * (-1)) (g2 x * (-1) * (-1)) 0 := by
      have := ((hg1 _ hx0).comp (0:ℝ) (hin1 0)).mul_const (-1)
      exact this.congr_deriv (by simp)
    have hB1 : HasDerivAt (fun ε => g1 (y + ε - ρ ε)) (g2 y * (1 - ρ1 0)) 0 := by
      have := (hg1 _ hy0).comp (0:ℝ) (hin2 0)
      exact this.congr_deriv (by simp [hρ0])
    have hB2 : HasDerivAt (fun ε => 1 - ρ1 ε) (-ρ2) 0 :=
      (hρ1.const_sub 1)
    have hB := hB1.mul hB2
    have := hA.add hB
    refine this.congr_deriv ?_
    simp [hρ0, hρ10]; ring


open RenyiNonaddAllP in
lemma step2 {k : ℕ} {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) (u : Fin k → ℝ) (hD : u ∈ Dkt k t)
    (hle : ∀ r, u r ≤ 1 / 4)
    (hmin : ∀ v ∈ Dkt k t, ∑ r, v r = ∑ r, u r →
      ∑ r, Real.negMulLog (u r) ≤ ∑ r, Real.negMulLog (v r))
    (i j l : Fin k) (hij : i ≠ j) (hi : 0 < u i) (hj : 0 < u j) (hl : u l = 0)
    (hle_ij : u i ≤ u j) : False := by
  have hil : i ≠ l := by intro h; rw [h] at hi; linarith
  have hjl : j ≠ l := by intro h; rw [h] at hj; linarith
  have ht0 : 0 ≤ t := ht.1.le
  have ht1 : t ≤ 1 := ht.2.le
  have hK : 0 < Real.sqrt (t * (1 - t)) := Real.sqrt_pos.mpr (by nlinarith [ht.1, ht.2])
  set K := Real.sqrt (t * (1 - t)) with hKdef
  have hiI : u i ∈ Set.Ioo (0:ℝ) 1 := ⟨hi, by linarith [hle i]⟩
  have hjI : u j ∈ Set.Ioo (0:ℝ) 1 := ⟨hj, by linarith [hle j]⟩
  have hfd := fun x hx => hasDerivAt_f x hx
  have hf1d := fun x hx => hasDerivAt_f1 x hx
  have hcd := fun x (hx : x ∈ Set.Ioo (0:ℝ) 1) => hasDerivAt_ct ht0 ht1 hx
  have hc1d := fun x (hx : x ∈ Set.Ioo (0:ℝ) 1) => hasDerivAt_c1 (t := t) hx
  -- range conditions helper
  have hrange : ∀ (ρ : ℝ → ℝ), ContinuousAt ρ 0 → ρ 0 = 0 → (∀ ε, 0 ≤ ρ ε) →
      ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 ≤ u i - ε ∧ u i - ε ≤ 1 ∧ 0 ≤ u j + ε - ρ ε ∧
        u j + ε - ρ ε ≤ 1 ∧ 0 ≤ ρ ε ∧ ρ ε ≤ 1 := by
    intro ρ hρc hρ0 hρnn
    have c1 : ContinuousAt (fun ε : ℝ => u i - ε) 0 := by fun_prop
    have c2 : ContinuousAt (fun ε : ℝ => u j + ε - ρ ε) 0 := by
      exact (continuousAt_const.add continuousAt_id).sub hρc
    have e1 := c1.eventually (Ioo_mem_nhds (by simpa using hiI.1) (by simpa using hiI.2))
    have e2 := c2.eventually (Ioo_mem_nhds (by simpa [hρ0] using hjI.1) (by simpa [hρ0] using hjI.2))
    have e3 := hρc.eventually (gt_mem_nhds (show ρ 0 < 1 by rw [hρ0]; norm_num))
    filter_upwards [nhdsWithin_le_nhds e1, nhdsWithin_le_nhds e2, nhdsWithin_le_nhds e3] with
      ε h1 h2 h3
    exact ⟨h1.1.le, h1.2.le, h2.1.le, h2.2.le, hρnn ε, h3.le⟩
  rcases lt_or_eq_of_le hle_ij with hlt | heq
  · -- Case A
    set α := Real.log (u i) - Real.log (u j) with hα
    have hαneg : α < 0 := by have := Real.log_lt_log hi hlt; linarith
    set γ := c1 t (u j) - c1 t (u i) with hγ
    set β0 := |γ| + 1 with hβ0
    have hβ0pos : 0 < β0 := by positivity
    set M := ((β0 + 2) / K) ^ 2 with hM
    have hMpos : 0 < M := by positivity
    have hsM : Real.sqrt M = (β0 + 2) / K := by rw [hM, Real.sqrt_sq (by positivity)]
    set ρ : ℝ → ℝ := fun ε => M * ε ^ 2 with hρ
    have hρd : ∀ ε, HasDerivAt ρ (2 * M * ε) ε := fun ε =>
      ((hasDerivAt_pow 2 ε).const_mul M).congr_deriv (by push_cast; ring)
    have hρ1d : HasDerivAt (fun ε : ℝ => 2 * M * ε) (2 * M) 0 :=
      ((hasDerivAt_id' (0:ℝ)).const_mul (2 * M)).congr_deriv (by ring)
    obtain ⟨hA, -⟩ := two_coord Real.negMulLog f1 f2 hfd hf1d (u i) (u j) hiI hjI ρ
      (fun ε => 2 * M * ε) (2 * M) hρd hρ1d (by simp [hρ]) (by simp)
    obtain ⟨hB, -⟩ := two_coord (ct t) (c1 t) (c2 t) hcd hc1d (u i) (u j) hiI hjI ρ
      (fun ε => 2 * M * ε) (2 * M) hρd hρ1d (by simp [hρ]) (by simp)
    have hA0 := hA.self_of_nhds
    have hB0 := hB.self_of_nhds
    have hTA := T1 (hA0.congr_deriv (show _ = α by simp [f1, hα, hρ]; ring)) (by simp [hρ])
      (show α < α / 2 by linarith)
    have hTB := T1 (hB0.congr_deriv (show _ = γ by simp [hγ, hρ]; ring)) (by simp [hρ])
      (show γ < β0 by rw [hβ0]; linarith [le_abs_self γ])
    have hsf := small_f M (-α / 4) hMpos (by linarith) 1 one_pos
    have hsc := small_c ht0 ht1 M hMpos 1 one_pos
    simp only [Nat.mul_one, pow_one] at hsf hsc
    have hsmall : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε < 2 / M := by
      have : ∀ᶠ ε in 𝓝 (0:ℝ), ε < 2 / M := gt_mem_nhds (by positivity)
      exact nhdsWithin_le_nhds this
    apply step2_final u hD hmin i j l hij hil hjl hl ρ
    · filter_upwards [hTA, hsf, self_mem_nhdsWithin] with ε h1 h2 hpos
      have hp : (0:ℝ) < ε := hpos
      simp only [hρ] at h1 ⊢
      nlinarith
    · filter_upwards [hTB, hsc, hsmall, self_mem_nhdsWithin] with ε h1 h2 h3 hpos
      have hp : (0:ℝ) < ε := hpos
      simp only [hρ] at h1 ⊢
      rw [hsM] at h2
      have e : K * ((β0 + 2) / K) * ε = (β0 + 2) * ε := by field_simp
      rw [e] at h2
      have : M * ε ^ 2 < 2 * ε := by
        have := (lt_div_iff₀ hMpos).mp h3
        nlinarith
      nlinarith
    · exact hrange ρ (by fun_prop) (by simp [hρ]) (fun ε => by positivity)
  · -- Case B
    set a := u i with ha
    have hjA : u j = a := heq.symm
    have hc2a : 0 < c2 t a := c2_pos ht hiI
    set M := ((c2 t a + 3) / K) ^ 2 with hM
    have hMpos : 0 < M := by positivity
    have hsM : Real.sqrt M = (c2 t a + 3) / K := by rw [hM, Real.sqrt_sq (by positivity)]
    set ρ : ℝ → ℝ := fun ε => M * ε ^ 4 with hρ
    have hρd : ∀ ε, HasDerivAt ρ (4 * M * ε ^ 3) ε := fun ε =>
      ((hasDerivAt_pow 4 ε).const_mul M).congr_deriv (by push_cast; ring)
    have hρ1d : HasDerivAt (fun ε : ℝ => 4 * M * ε ^ 3) 0 0 :=
      ((hasDerivAt_pow 3 (0:ℝ)).const_mul (4 * M)).congr_deriv (by simp)
    obtain ⟨hA, hA2⟩ := two_coord Real.negMulLog f1 f2 hfd hf1d (u i) (u j) hiI hjI ρ
      (fun ε => 4 * M * ε ^ 3) 0 hρd hρ1d (by simp [hρ]) (by simp)
    obtain ⟨hB, hB2⟩ := two_coord (ct t) (c1 t) (c2 t) hcd hc1d (u i) (u j) hiI hjI ρ
      (fun ε => 4 * M * ε ^ 3) 0 hρd hρ1d (by simp [hρ]) (by simp)
    rw [hjA] at hA hA2 hB hB2
    have hTA := T2 hA (by simp [hρ]) (by simp [hρ, ← ha]) hA2
      (show f2 a + f2 a - f1 a * 0 < 2 * (-(1 / (2 * a))) by
        simp only [f2, mul_zero, sub_zero]
        have : 0 < a := hi
        field_simp; linarith)
    have hTB := T2 hB (by simp [hρ]) (by simp [hρ, ← ha]) hB2
      (show c2 t a + c2 t a - c1 t a * 0 < 2 * (c2 t a + 1) by linarith)
    have hsf := small_f M (1 / (4 * a)) hMpos (by have : 0 < a := hi; positivity) 2 two_pos
    have hsc := small_c ht0 ht1 M hMpos 2 two_pos
    have hsmall : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε ^ 2 < 2 / M := by
      have hc : ContinuousAt (fun ε : ℝ => ε ^ 2) 0 := by fun_prop
      have := hc.eventually (gt_mem_nhds (show (0:ℝ) ^ 2 < 2 / M by
        rw [zero_pow two_ne_zero]; positivity))
      exact nhdsWithin_le_nhds this
    apply step2_final u hD hmin i j l hij hil hjl hl ρ
    · filter_upwards [hTA, hsf, self_mem_nhdsWithin] with ε h1 h2 hpos
      have hp : (0:ℝ) < ε := hpos
      have ha0 : 0 < a := hi
      simp only [hρ] at h1 ⊢
      rw [hjA]
      have e1 : M * ε ^ (2 * 2) = M * ε ^ 4 := by norm_num
      rw [e1] at h2
      have : -(1 / (2 * a)) * ε ^ 2 + 1 / (4 * a) * ε ^ 2 < 0 := by
        have : 0 < ε ^ 2 := by positivity
        have e : -(1 / (2 * a)) * ε ^ 2 + 1 / (4 * a) * ε ^ 2 = -(ε ^ 2 / (4 * a)) := by
          field_simp; ring
        rw [e]; have : 0 < ε ^ 2 / (4 * a) := by positivity
        linarith
      linarith
    · filter_upwards [hTB, hsc, hsmall, self_mem_nhdsWithin] with ε h1 h2 h3 hpos
      have hp : (0:ℝ) < ε := hpos
      simp only [hρ] at h1 ⊢
      rw [hjA]
      have e1 : M * ε ^ (2 * 2) = M * ε ^ 4 := by norm_num
      rw [e1, hsM] at h2
      have e : K * ((c2 t a + 3) / K) * ε ^ 2 = (c2 t a + 3) * ε ^ 2 := by field_simp
      rw [e] at h2
      have : M * ε ^ 4 < 2 * ε ^ 2 := by
        have := (lt_div_iff₀ hMpos).mp h3
        have e4 : M * ε ^ 4 = (ε ^ 2 * M) * ε ^ 2 := by ring
        rw [e4]
        have : 0 < ε ^ 2 := by positivity
        nlinarith
      nlinarith
    · exact hrange ρ (by fun_prop) (by simp [hρ]) (fun ε => by positivity)


open RenyiNonaddAllP in
lemma renyiVec_one {k : ℕ} (l : Fin k → ℝ) : renyiVec 1 l = ∑ i, Real.negMulLog (l i) := by
  unfold renyiVec renyiM
  rw [if_pos rfl, Multiset.map_map]
  rfl

lemma ent_scale {k : ℕ} (u : Fin k → ℝ) (hs : 0 < ∑ r, u r) :
    ∑ i, Real.negMulLog (u i / ∑ r, u r) =
      Real.log (∑ r, u r) + (∑ i, Real.negMulLog (u i)) / ∑ r, u r := by
  set S := ∑ r, u r with hS
  have e : ∀ i, Real.negMulLog (u i / S) = S⁻¹ * Real.negMulLog (u i) + u i * (S⁻¹ * Real.log S) := by
    intro i
    rw [div_eq_mul_inv, Real.negMulLog_mul]
    unfold Real.negMulLog
    rw [Real.log_inv]; ring
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [← hS]
  field_simp
  ring

open RenyiNonaddAllP in
lemma spec_conj_diag {k : ℕ} (l : Fin k → ℝ) (U : Matrix (Fin k) (Fin k) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin k) ℂ) :
    spec (U * Matrix.diagonal (fun i => (l i : ℂ)) * star U) = Finset.univ.val.map l := by
  unfold spec
  have hc : (U * Matrix.diagonal (fun i => (l i : ℂ)) * star U).charpoly =
      (Matrix.diagonal (fun i => (l i : ℂ))).charpoly := by
    rw [Matrix.charpoly_mul_comm, ← mul_assoc]
    have : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
    rw [this, one_mul]
  rw [hc, Matrix.charpoly_diagonal]
  rw [Finset.prod_eq_multiset_prod]
  have : (Finset.univ.val.map fun i => Polynomial.X - Polynomial.C ((l i : ℂ))) =
      ((Finset.univ.val.map fun i => (l i : ℂ)).map fun a => Polynomial.X - Polynomial.C a) := by
    rw [Multiset.map_map]; rfl
  rw [this, Polynomial.roots_multiset_prod_X_sub_C, Multiset.map_map]
  congr 1


open RenyiNonaddAllP in
lemma ct_nonneg (t v : ℝ) : 0 ≤ ct t v := by unfold ct; positivity

open RenyiNonaddAllP in
lemma ct_self (t : ℝ) : ct t t = 0 := by unfold ct; rw [mul_comm (1 - t) t]; ring

open RenyiNonaddAllP in
lemma ct_zero {t : ℝ} (ht : 0 ≤ t) : ct t 0 = t := by
  unfold ct; simp [Real.sq_sqrt ht]

open RenyiNonaddAllP in
lemma ct_cont (t : ℝ) : Continuous (ct t) := by unfold ct; fun_prop

open RenyiNonaddAllP in
lemma D_compact (k : ℕ) (t : ℝ) : IsCompact (Dkt k t) := by
  have hsub : Dkt k t ⊆ Set.pi Set.univ (fun _ => Set.Icc (0:ℝ) 1) := by
    intro u hu i _; exact ⟨(hu.1 i).1, (hu.1 i).2⟩
  apply IsCompact.of_isClosed_subset (isCompact_univ_pi (fun _ => isCompact_Icc)) _ hsub
  have h1 : IsClosed {u : Fin k → ℝ | ∀ i, 0 ≤ u i ∧ u i ≤ 1} := by
    have : {u : Fin k → ℝ | ∀ i, 0 ≤ u i ∧ u i ≤ 1} = ⋂ i, {u | 0 ≤ u i ∧ u i ≤ 1} := by
      ext u; simp
    rw [this]
    exact isClosed_iInter (fun i => (isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_le (continuous_apply i) continuous_const))
  have h2 : IsClosed {u : Fin k → ℝ | ∑ i, ct t (u i) ≤ 1 / (k : ℝ)} :=
    isClosed_le (continuous_finset_sum _ (fun i _ => (ct_cont t).comp (continuous_apply i)))
      continuous_const
  exact h1.inter h2

open RenyiNonaddAllP in
lemma D_sum_pos {k : ℕ} {t : ℝ} (hk : 2 ≤ k) (ht1 : 1 / ((k : ℝ) * ((k : ℝ) - 1)) < t)
    {u : Fin k → ℝ} (hu : u ∈ Dkt k t) : 0 < ∑ r, u r := by
  have hk2 : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hkk0 : 0 < (k:ℝ) * ((k:ℝ) - 1) := by nlinarith
  have ht0 : 0 < t := lt_trans (one_div_pos.mpr hkk0) ht1
  have hnn : ∀ r, 0 ≤ u r := fun r => (hu.1 r).1
  by_contra hcon
  push Not at hcon
  have hz : ∀ r, u r = 0 := by
    intro r
    have := Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hnn i) |>.mp
      (le_antisymm hcon (Finset.sum_nonneg (fun i _ => hnn i))) r (Finset.mem_univ r)
    exact this
  have hC := hu.2
  simp only [hz, ct_zero ht0.le, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hC
  -- k * t ≤ 1/k but t > 1/(k(k-1)) ≥ 1/k^2
  have : 1 / ((k:ℝ) * ((k:ℝ) - 1)) ≥ 1 / ((k:ℝ) * k) := by
    apply one_div_le_one_div_of_le (by nlinarith) (by nlinarith)
  have h3 : (k:ℝ) * t > (k:ℝ) * (1 / ((k:ℝ) * k)) := by
    apply mul_lt_mul_of_pos_left (by linarith) (by linarith)
  have h4 : (k:ℝ) * (1 / ((k:ℝ) * k)) = 1 / k := by field_simp
  linarith

open RenyiNonaddAllP in
lemma D_two_pos {k : ℕ} {t : ℝ} (hk : 2 ≤ k) (ht1 : 1 / ((k : ℝ) * ((k : ℝ) - 1)) < t)
    {u : Fin k → ℝ} (hu : u ∈ Dkt k t) (i0 : Fin k) :
    ∃ i, i ≠ i0 ∧ 0 < u i := by
  have hk2 : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hkk0 : 0 < (k:ℝ) * ((k:ℝ) - 1) := by nlinarith
  have ht0 : 0 < t := lt_trans (one_div_pos.mpr hkk0) ht1
  by_contra hcon
  push Not at hcon
  have hz : ∀ r, r ≠ i0 → u r = 0 := fun r hr => le_antisymm (hcon r hr) (hu.1 r).1
  have hC := hu.2
  have hsplit : ∑ r, ct t (u r) = ct t (u i0) + ∑ r ∈ Finset.univ.erase i0, ct t (u r) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
  have hrest : ∑ r ∈ Finset.univ.erase i0, ct t (u r) = ((k:ℝ) - 1) * t := by
    rw [Finset.sum_congr rfl (fun r hr => by rw [hz r (Finset.ne_of_mem_erase hr), ct_zero ht0.le])]
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have h0 := ct_nonneg t (u i0)
  rw [hsplit, hrest] at hC
  have hkk : 0 < (k:ℝ) * ((k:ℝ) - 1) := by nlinarith
  have : ((k:ℝ) - 1) * t > ((k:ℝ) - 1) * (1 / ((k:ℝ) * ((k:ℝ) - 1))) :=
    mul_lt_mul_of_pos_left ht1 (by linarith)
  have hk1 : (k:ℝ) - 1 ≠ 0 := by linarith
  have hk0 : (k:ℝ) ≠ 0 := by linarith
  have e : ((k:ℝ) - 1) * (1 / ((k:ℝ) * ((k:ℝ) - 1))) = 1 / k := by
    field_simp
  linarith


open RenyiNonaddAllP in
lemma exists_low_entropy {k : ℕ} {t : ℝ} (hk : 2 ≤ k) (ht0 : 0 < t) (ht1 : t < 1) :
    ∃ m ∈ Lam k t, renyiVec 1 m < Real.log k := by
  have hk2 : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (0:ℝ) < k := by linarith
  have hc : ContinuousAt (ct t) t := (ct_cont t).continuousAt
  have hev := hc.eventually (gt_mem_nhds (show ct t t < 1 / (k:ℝ) by
    rw [ct_self]; positivity))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  set v0 := t + min δ (1 - t) / 2 with hv0
  have hmin_pos : 0 < min δ (1 - t) := lt_min hδ (by linarith)
  have hv0t : t < v0 := by rw [hv0]; linarith
  have hv01 : v0 < 1 := by
    rw [hv0]; have := min_le_right δ (1 - t); linarith
  have hcv0 : ct t v0 < 1 / (k:ℝ) := hball (by
    rw [Real.dist_eq, hv0, show t + min δ (1 - t) / 2 - t = min δ (1 - t) / 2 by ring,
      abs_of_pos (by linarith)]
    have := min_le_left δ (1 - t); linarith)
  let i0 : Fin k := ⟨0, by omega⟩
  let i1 : Fin k := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  let v : Fin k → ℝ := fun i => if i = i0 then v0 else t
  have hvD : v ∈ Dkt k t := by
    refine ⟨fun i => ?_, ?_⟩
    · by_cases h : i = i0 <;> simp [v, h] <;> constructor <;> linarith
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
      have : ∑ x ∈ Finset.univ.erase i0, ct t (v x) = 0 := by
        apply Finset.sum_eq_zero; intro x hx
        simp [v, Finset.ne_of_mem_erase hx, ct_self]
      rw [this]; simp only [v, if_pos rfl, add_zero]; linarith
  have hspos : 0 < ∑ r, v r := by
    apply Finset.sum_pos (fun i _ => by by_cases h : i = i0 <;> simp [v, h] <;> linarith)
      ⟨i0, Finset.mem_univ _⟩
  refine ⟨fun i => v i / ∑ r, v r, ⟨v, hvD, hspos, rfl⟩, ?_⟩
  rw [renyiVec_one]
  set S := ∑ r, v r
  have hJ := Real.strictConcaveOn_negMulLog.lt_map_sum (t := Finset.univ)
    (w := fun _ => (1:ℝ) / k) (p := fun i => v i / S) (fun i _ => by positivity)
    (by simp [Finset.card_univ]; field_simp)
    (fun i _ => by
      show 0 ≤ v i / S
      apply div_nonneg _ hspos.le
      by_cases h : i = i0 <;> simp [v, h] <;> linarith)
    ⟨i0, Finset.mem_univ _, i1, Finset.mem_univ _, by
      simp only [v, if_pos rfl, if_neg hi01.symm]
      intro h
      have := (div_left_inj' hspos.ne').mp h
      linarith⟩
  simp only [smul_eq_mul] at hJ
  have hsum1 : ∑ i, (1:ℝ) / k * (v i / S) = 1 / k := by
    have h1 : ∑ i, v i / S = 1 := by rw [← Finset.sum_div]; exact div_self hspos.ne'
    rw [← Finset.mul_sum, h1, mul_one]
  rw [hsum1, ← Finset.mul_sum] at hJ
  have hnl : Real.negMulLog (1 / k) = (1 / k) * Real.log k := by
    unfold Real.negMulLog; rw [one_div, Real.log_inv]; ring
  rw [hnl] at hJ
  have := (mul_lt_mul_iff_of_pos_left (show (0:ℝ) < 1 / k by positivity)).mp hJ
  exact this

open RenyiNonaddAllP in
lemma core {k : ℕ} {t : ℝ} (hk : 2 ≤ k) (ht1 : 1 / ((k : ℝ) * ((k : ℝ) - 1)) < t)
    (ht2 : t < 1 - 1 / (k : ℝ)) (hub : ubar k t < 1 / 4)
    (l : Fin k → ℝ) (hl : l ∈ Lam k t) (hlmin : ∀ m ∈ Lam k t, renyiVec 1 l ≤ renyiVec 1 m) :
    ∃ (σ : Equiv.Perm (Fin k)) (x : ℝ), 1 / (k : ℝ) < x ∧
      ∀ i : Fin k, l (σ i) = if i.val = 0 then x else (1 - x) / ((k : ℝ) - 1) := by
  have hk2 : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (0:ℝ) < k := by linarith
  have hkk0 : 0 < (k:ℝ) * ((k:ℝ) - 1) := by nlinarith
  have ht0 : 0 < t := lt_trans (one_div_pos.mpr hkk0) ht1
  have htlt1 : t < 1 := by have : 0 < 1 / (k:ℝ) := by positivity
                           linarith
  have ht : t ∈ Set.Ioo (0:ℝ) 1 := ⟨ht0, htlt1⟩
  obtain ⟨u, huD, hs, rfl⟩ := hl
  set S := ∑ j, u j with hS
  have hmin : ∀ v ∈ Dkt k t, ∑ r, v r = ∑ r, u r →
      ∑ r, Real.negMulLog (u r) ≤ ∑ r, Real.negMulLog (v r) := by
    intro v hv hsv
    have hvs : 0 < ∑ r, v r := by rw [hsv]; exact hs
    have h := hlmin (fun i => v i / ∑ r, v r) ⟨v, hv, hvs, rfl⟩
    rw [renyiVec_one, renyiVec_one, ent_scale u hs, ent_scale v hvs, hsv] at h
    have h2 : (∑ i, Real.negMulLog (u i)) / ∑ r, u r ≤ (∑ i, Real.negMulLog (v i)) / ∑ r, u r := by
      linarith
    exact (div_le_div_iff_of_pos_right hs).mp h2
  have hle : ∀ r, u r ≤ ubar k t := by
    intro r
    apply le_ubar hk ht0 ht2 (huD.1 r).1 (huD.1 r).2
    have := Finset.single_le_sum (fun i _ => ct_nonneg t (u i)) (Finset.mem_univ r)
    linarith [huD.2]
  have hle4 : ∀ r, u r ≤ 1 / 4 := fun r => (hle r).trans hub.le
  have hpos : ∀ r, 0 < u r := by
    intro r0
    by_contra hcon
    have hz : u r0 = 0 := le_antisymm (not_lt.mp hcon) (huD.1 r0).1
    obtain ⟨i, hir0, hi⟩ := D_two_pos hk ht1 huD r0
    obtain ⟨j, hji, hj⟩ := D_two_pos hk ht1 huD i
    rcases le_total (u i) (u j) with h | h
    · exact step2 ht u huD hle4 hmin i j r0 (Ne.symm hji) hi hj hz h
    · exact step2 ht u huD hle4 hmin j i r0 hji hj hi hz h
  have hu4 : ∀ r, u r ∈ Set.Ioo (0:ℝ) (1/4) := fun r => ⟨hpos r, lt_of_le_of_lt (hle r) hub⟩
  have hne : ∃ p m, u p < u m := by
    by_contra hcon
    push Not at hcon
    have heq : ∀ p m, u p = u m := fun p m => le_antisymm (hcon m p) (hcon p m)
    obtain ⟨m, hmL, hm⟩ := exists_low_entropy hk ht0 htlt1
    have h := hlmin m hmL
    let i0 : Fin k := ⟨0, by omega⟩
    have hSe : S = k * u i0 := by
      rw [hS, Finset.sum_congr rfl (fun r _ => heq r i0)]; simp
    have hunif : renyiVec 1 (fun i => u i / S) = Real.log k := by
      rw [renyiVec_one]
      have : ∀ i, u i / S = 1 / k := by
        intro i; rw [heq i i0, hSe]; field_simp [(hpos i0).ne']
      simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      unfold Real.negMulLog; rw [one_div, Real.log_inv]; field_simp
    linarith
  obtain ⟨p, m, hpm⟩ := hne
  obtain ⟨j0, hj0⟩ := step4 ht u hu4 hmin huD.2 p m hpm
  let i0 : Fin k := ⟨0, by omega⟩
  have hSsplit : S = u j0 + ((k:ℝ) - 1) * u p := by
    rw [hS, ← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
    rw [Finset.sum_congr rfl (fun r hr => (hj0 r (Finset.ne_of_mem_erase hr)).1)]
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j0), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega)]
    push_cast; ring
  have hpj : u p < u j0 := by
    rcases em (m = j0) with h | h
    · rw [← h]; exact hpm
    · exact (hj0 m h).2
  refine ⟨Equiv.swap i0 j0, u j0 / S, ?_, ?_⟩
  · rw [hSsplit, div_lt_div_iff₀ hkpos (by rw [← hSsplit]; exact hs)]
    nlinarith
  · intro i
    by_cases hi : i.val = 0
    · have : i = i0 := Fin.ext hi
      rw [if_pos hi, this, Equiv.swap_apply_left]
    · rw [if_neg hi]
      have hii0 : i ≠ i0 := by intro h; apply hi; rw [h]
      have hσ : Equiv.swap i0 j0 i ≠ j0 := by
        intro h
        have := (Equiv.swap_apply_eq_iff).mp h
        rw [Equiv.swap_apply_right] at this
        exact hii0 this
      show u (Equiv.swap i0 j0 i) / S = (1 - u j0 / S) / ((k:ℝ) - 1)
      rw [(hj0 _ hσ).1]
      have hk1 : (k:ℝ) - 1 ≠ 0 := by linarith
      have hS0 : S ≠ 0 := hs.ne'
      field_simp
      rw [hSsplit]; ring


open RenyiNonaddAllP in
lemma hk_eq {k : ℕ} (h2k : 2 ≤ k) (x : ℝ) :
    hk k x = Real.negMulLog x + ((k:ℝ) - 1) * Real.negMulLog ((1 - x) / ((k:ℝ) - 1)) := by
  have hk2 : (2:ℝ) ≤ k := by exact_mod_cast h2k
  have hk1 : (k:ℝ) - 1 ≠ 0 := by linarith
  unfold hk Real.negMulLog
  field_simp
  ring

open RenyiNonaddAllP in
lemma hk_anti {k : ℕ} (h2k : 2 ≤ k) : AntitoneOn (hk k) (Set.Ico (1 / (k:ℝ)) 1) := by
  have hk2 : (2:ℝ) ≤ k := by exact_mod_cast h2k
  have hkpos : (0:ℝ) < k := by linarith
  have hk1 : (0:ℝ) < (k:ℝ) - 1 := by linarith
  have hd : ∀ x ∈ Set.Ico (1 / (k:ℝ)) 1, HasDerivAt (hk k)
      (f1 x + ((k:ℝ) - 1) * (f1 ((1 - x) / ((k:ℝ) - 1)) * (-1 / ((k:ℝ) - 1)))) x := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx.1
    have hxI : x ∈ Set.Ioo (0:ℝ) 1 := ⟨hx0, hx.2⟩
    have hyI : (1 - x) / ((k:ℝ) - 1) ∈ Set.Ioo (0:ℝ) 1 := by
      constructor
      · apply div_pos (by linarith [hx.2]) hk1
      · rw [div_lt_one hk1]; linarith
    have hin : HasDerivAt (fun y : ℝ => (1 - y) / ((k:ℝ) - 1)) (-1 / ((k:ℝ) - 1)) x :=
      ((hasDerivAt_id' x).const_sub 1).div_const _ |>.congr_deriv (by ring)
    have h2 := ((hasDerivAt_f _ hyI).comp x hin).const_mul ((k:ℝ) - 1)
    have h3 := (hasDerivAt_f x hxI).add h2
    have hfun : hk k = fun y => Real.negMulLog y + ((k:ℝ) - 1) * Real.negMulLog ((1 - y) / ((k:ℝ) - 1)) := by
      funext y; exact hk_eq h2k y
    rw [hfun]; exact h3
  apply antitoneOn_of_deriv_nonpos (convex_Ico _ _)
  · intro x hx; exact (hd x hx).continuousAt.continuousWithinAt
  · intro x hx; rw [interior_Ico] at hx
    exact (hd x ⟨hx.1.le, hx.2⟩).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ico] at hx
    rw [(hd x ⟨hx.1.le, hx.2⟩).deriv]
    have hx0 : 0 < x := lt_trans (by positivity) hx.1
    have hy0 : 0 < (1 - x) / ((k:ℝ) - 1) := div_pos (by linarith [hx.2]) hk1
    have hle : (1 - x) / ((k:ℝ) - 1) ≤ x := by
      rw [div_le_iff₀ hk1]
      have : 1 / (k:ℝ) < x := hx.1
      rw [div_lt_iff₀ hkpos] at this
      nlinarith
    have := Real.log_le_log hy0 hle
    unfold f1
    have e : ((k:ℝ) - 1) * ((-Real.log ((1 - x) / ((k:ℝ) - 1)) - 1) * (-1 / ((k:ℝ) - 1))) =
        Real.log ((1 - x) / ((k:ℝ) - 1)) + 1 := by field_simp; ring
    rw [e]; linarith

lemma sum_form {k : ℕ} (hk : 2 ≤ k) (g : ℝ → ℝ) (x y : ℝ) :
    ∑ i : Fin k, g (if i.val = 0 then x else y) = g x + ((k:ℝ) - 1) * g y := by
  let i0 : Fin k := ⟨0, by omega⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
  have h1 : (if i0.val = 0 then x else y) = x := by simp [i0]
  rw [h1]
  rw [Finset.sum_congr rfl (fun i hi => by
    have : i.val ≠ 0 := by
      intro h; apply Finset.ne_of_mem_erase hi; exact Fin.ext h
    rw [if_neg this])]
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega)]
  push_cast; ring


open RenyiNonaddAllP in
lemma Lam_eq_image {k : ℕ} {t : ℝ} (hk : 2 ≤ k) (ht1 : 1 / ((k : ℝ) * ((k : ℝ) - 1)) < t) :
    Lam k t = (fun u : Fin k → ℝ => fun i => u i / ∑ r, u r) '' Dkt k t := by
  ext l; constructor
  · rintro ⟨u, hu, -, rfl⟩; exact ⟨u, hu, rfl⟩
  · rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, D_sum_pos hk ht1 hu, rfl⟩

open RenyiNonaddAllP in
lemma Lam_compact {k : ℕ} {t : ℝ} (hk : 2 ≤ k) (ht1 : 1 / ((k : ℝ) * ((k : ℝ) - 1)) < t) :
    IsCompact (Lam k t) := by
  rw [Lam_eq_image hk ht1]
  apply (D_compact k t).image_of_continuousOn
  apply continuousOn_pi.mpr
  intro i
  apply ContinuousOn.div (continuous_apply i).continuousOn
    (continuous_finset_sum _ (fun r _ => continuous_apply r)).continuousOn
  intro u hu; exact (D_sum_pos hk ht1 hu).ne'

open RenyiNonaddAllP in
lemma uniform_mem {k : ℕ} {t : ℝ} (hk : 2 ≤ k) (ht0 : 0 < t) (ht1 : t < 1) :
    (fun _ : Fin k => 1 / (k : ℝ)) ∈ Lam k t := by
  have hk2 : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (0:ℝ) < k := by linarith
  refine ⟨fun _ => t, ⟨fun _ => ⟨ht0.le, ht1.le⟩, ?_⟩, ?_, ?_⟩
  · simp only [ct_self, Finset.sum_const_zero]; positivity
  · simp; positivity
  · funext i; simp; field_simp

open RenyiNonaddAllP in
lemma Lam_perm {k : ℕ} {t : ℝ} (l : Fin k → ℝ) (hl : l ∈ Lam k t) (σ : Equiv.Perm (Fin k)) :
    (fun i => l (σ i)) ∈ Lam k t := by
  obtain ⟨u, hu, hs, rfl⟩ := hl
  have hsum : ∑ r, u (σ r) = ∑ r, u r := Equiv.sum_comp σ u
  refine ⟨fun i => u (σ i), ⟨fun i => hu.1 (σ i), ?_⟩, by rw [hsum]; exact hs, ?_⟩
  · rw [Equiv.sum_comp σ (fun i => ct t (u i))]; exact hu.2
  · funext i; simp only; rw [hsum]

lemma ct_jensen {ι : Type*} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (s : Finset ι) (hs : s.Nonempty)
    (v : ι → ℝ) (hv : ∀ i ∈ s, 0 ≤ v i ∧ v i ≤ 1) :
    (s.card : ℝ) * RenyiNonaddAllP.ct t ((∑ i ∈ s, v i) / s.card) ≤
      ∑ i ∈ s, RenyiNonaddAllP.ct t (v i) := by
  have hn : (0:ℝ) < s.card := by exact_mod_cast hs.card_pos
  set n : ℝ := (s.card : ℝ) with hndef
  set V := ∑ i ∈ s, v i with hV
  have hV0 : 0 ≤ V := Finset.sum_nonneg (fun i hi => (hv i hi).1)
  have hVn : V ≤ n := by
    have : V ≤ ∑ i ∈ s, (1:ℝ) := Finset.sum_le_sum (fun i hi => (hv i hi).2)
    simpa [hndef] using this
  have hm0 : 0 ≤ V / n := div_nonneg hV0 hn.le
  have hm1 : V / n ≤ 1 := by rw [div_le_one hn]; exact hVn
  set K := Real.sqrt (t * (1 - t))
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  have hpp : ∀ x, 0 ≤ x → x ≤ 1 → pp x = Real.sqrt x * Real.sqrt (1 - x) := by
    intro x hx0 hx1; unfold pp; rw [Real.sqrt_mul hx0]
  rw [Finset.sum_congr rfl (fun i hi => ct_eq_on ht0 ht1 (hv i hi).1 (hv i hi).2),
    ct_eq_on ht0 ht1 hm0 hm1]
  rw [Finset.sum_congr rfl (fun i hi => by rw [hpp (v i) (hv i hi).1 (hv i hi).2])]
  rw [hpp _ hm0 hm1]
  have hCS := Real.sum_sqrt_mul_sqrt_le s (f := v) (g := fun i => 1 - v i)
  -- need nonnegativity for all i; use a modified function
  have hCS' : ∑ i ∈ s, Real.sqrt (v i) * Real.sqrt (1 - v i) ≤
      Real.sqrt V * Real.sqrt (n - V) := by
    have h := Real.sum_sqrt_mul_sqrt_le s (f := fun i => max (v i) 0)
      (g := fun i => max (1 - v i) 0) (fun i => le_max_right _ _) (fun i => le_max_right _ _)
    have e1 : ∀ i ∈ s, max (v i) 0 = v i := fun i hi => max_eq_left (hv i hi).1
    have e2 : ∀ i ∈ s, max (1 - v i) 0 = 1 - v i := fun i hi => max_eq_left (by linarith [(hv i hi).2])
    rw [Finset.sum_congr rfl (fun i hi => by rw [e1 i hi, e2 i hi]),
      Finset.sum_congr rfl e1, Finset.sum_congr rfl e2] at h
    rw [Finset.sum_sub_distrib] at h
    simpa [hndef] using h
  have hid : n * (Real.sqrt (V / n) * Real.sqrt (1 - V / n)) = Real.sqrt V * Real.sqrt (n - V) := by
    have e1 : Real.sqrt V = Real.sqrt n * Real.sqrt (V / n) := by
      rw [← Real.sqrt_mul hn.le]; congr 1; field_simp
    have e2 : Real.sqrt (n - V) = Real.sqrt n * Real.sqrt (1 - V / n) := by
      rw [← Real.sqrt_mul hn.le]; congr 1; field_simp
    rw [e1, e2]
    have h3 : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn.le
    calc n * (Real.sqrt (V / n) * Real.sqrt (1 - V / n))
        = (Real.sqrt n * Real.sqrt n) * (Real.sqrt (V / n) * Real.sqrt (1 - V / n)) := by rw [h3]
      _ = Real.sqrt n * Real.sqrt (V / n) * (Real.sqrt n * Real.sqrt (1 - V / n)) := by ring
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum,
    ← Finset.mul_sum, nsmul_eq_mul, ← hndef, ← hV]
  have : n * (t + (1 - 2 * t) * (V / n) - 2 * K * (Real.sqrt (V / n) * Real.sqrt (1 - V / n))) =
      n * t + (1 - 2 * t) * V - 2 * K * (n * (Real.sqrt (V / n) * Real.sqrt (1 - V / n))) := by
    field_simp
  rw [this, hid]
  have := mul_le_mul_of_nonneg_left hCS' (by positivity : 0 ≤ 2 * K)
  linarith


open RenyiNonaddAllP in
lemma Lam_coord_lt_one {k : ℕ} {t : ℝ} (hk : 2 ≤ k) (ht1 : 1 / ((k : ℝ) * ((k : ℝ) - 1)) < t)
    (l : Fin k → ℝ) (hl : l ∈ Lam k t) (i0 : Fin k) : l i0 < 1 := by
  obtain ⟨u, hu, hs, rfl⟩ := hl
  obtain ⟨i, hii0, hi⟩ := D_two_pos hk ht1 hu i0
  have hsplit : ∑ r, u r = u i0 + ∑ r ∈ Finset.univ.erase i0, u r := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
  have hge : u i ≤ ∑ r ∈ Finset.univ.erase i0, u r :=
    Finset.single_le_sum (fun r _ => (hu.1 r).1) (Finset.mem_erase.mpr ⟨hii0, Finset.mem_univ i⟩)
  show u i0 / ∑ r, u r < 1
  rw [div_lt_one hs]; linarith

open RenyiNonaddAllP in
lemma averaged_mem {k : ℕ} {t : ℝ} (hk : 2 ≤ k) (ht0 : 0 < t) (ht1 : t < 1)
    (l : Fin k → ℝ) (hl : l ∈ Lam k t) (i0 : Fin k) :
    (fun i => if i = i0 then l i0 else (1 - l i0) / ((k:ℝ) - 1)) ∈ Lam k t := by
  have hk2 : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hk1 : (0:ℝ) < (k:ℝ) - 1 := by linarith
  obtain ⟨u, hu, hs, rfl⟩ := hl
  set S := ∑ r, u r with hS
  set E := Finset.univ.erase i0 with hE
  have hEcard : (E.card : ℝ) = (k:ℝ) - 1 := by
    rw [hE, Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega)]; push_cast; ring
  have hEne : E.Nonempty := by
    rw [← Finset.card_pos]; have : (0:ℝ) < E.card := by rw [hEcard]; exact hk1
    exact_mod_cast this
  set A := ∑ r ∈ E, u r with hA
  have hSA : S = u i0 + A := by rw [hS, hA, hE, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
  set m := A / ((k:ℝ) - 1) with hm
  have hA0 : 0 ≤ A := Finset.sum_nonneg (fun r _ => (hu.1 r).1)
  have hA1 : A ≤ (k:ℝ) - 1 := by
    have : A ≤ ∑ r ∈ E, (1:ℝ) := Finset.sum_le_sum (fun r _ => (hu.1 r).2)
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, hEcard] at this; exact this
  let u' : Fin k → ℝ := fun i => if i = i0 then u i0 else m
  have hsplit : ∀ g : ℝ → ℝ, ∑ r, g (u' r) = g (u i0) + ((k:ℝ) - 1) * g m := by
    intro g
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    simp only [u', if_pos rfl]
    rw [Finset.sum_congr rfl (fun r hr => by rw [if_neg (Finset.ne_of_mem_erase hr)])]
    rw [Finset.sum_const, nsmul_eq_mul, ← hE, hEcard]
  have hJ := ct_jensen ht0.le ht1.le E hEne u (fun r _ => hu.1 r)
  rw [hEcard] at hJ
  have hsum' : ∑ r, u' r = S := by
    have := hsplit id; simp only [id] at this; rw [this, hSA, hm]; field_simp
  have hu'D : u' ∈ Dkt k t := by
    refine ⟨fun i => ?_, ?_⟩
    · by_cases h : i = i0
      · simp only [u', if_pos h]; exact hu.1 i0
      · simp only [u', if_neg h]
        exact ⟨div_nonneg hA0 hk1.le, (div_le_one hk1).mpr hA1⟩
    · rw [hsplit (ct t)]
      have h2 := hu.2
      have h3 : ∑ r, ct t (u r) = ct t (u i0) + ∑ r ∈ E, ct t (u r) := by
        rw [hE, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
      rw [← hA, ← hm] at hJ
      linarith
  refine ⟨u', hu'D, by rw [hsum']; exact hs, ?_⟩
  funext i
  rw [hsum']
  by_cases h : i = i0
  · simp only [u', if_pos h]
  · simp only [u', if_neg h]
    rw [hm]
    have hS0 : S ≠ 0 := hs.ne'
    field_simp
    rw [hSA]; ring

end C1Aux


open RenyiNonaddAllP

theorem solution (k : ℕ) (hk2 : 2 ≤ k) (t : ℝ)
    (ht1 : 1 / ((k : ℝ) * ((k : ℝ) - 1)) < t) (ht2 : t < 1 - 1 / (k : ℝ))
    (hu : ubar k t < 1 / 4) :
    (∀ l ∈ Lam k t, (∀ m ∈ Lam k t, renyiVec 1 l ≤ renyiVec 1 m) →
      ∃ (σ : Equiv.Perm (Fin k)) (x : ℝ), 1 / (k : ℝ) < x ∧
        ∀ i : Fin k, l (σ i) = if i.val = 0 then x else (1 - x) / ((k : ℝ) - 1)) ∧
    minK 1 k t = hk k (Lstar k t) ∧
    ∀ L : ℝ, Lstar k t ≤ L → L < 1 → hk k L ≤ hk k (Lstar k t) := by
  have hk2r : (2:ℝ) ≤ k := by exact_mod_cast hk2
  have hkpos : (0:ℝ) < k := by linarith
  have hkk0 : 0 < (k:ℝ) * ((k:ℝ) - 1) := by nlinarith
  have ht0 : 0 < t := lt_trans (one_div_pos.mpr hkk0) ht1
  have htlt1 : t < 1 := by
    have : 0 < 1 / (k:ℝ) := by positivity
    linarith
  have hpart1 : ∀ l ∈ Lam k t, (∀ m ∈ Lam k t, renyiVec 1 l ≤ renyiVec 1 m) →
      ∃ (σ : Equiv.Perm (Fin k)) (x : ℝ), 1 / (k : ℝ) < x ∧
        ∀ i : Fin k, l (σ i) = if i.val = 0 then x else (1 - x) / ((k : ℝ) - 1) :=
    fun l hl hmin => C1Aux.core hk2 ht1 ht2 hu l hl hmin
  let i0 : Fin k := ⟨0, by omega⟩
  have hcomp := C1Aux.Lam_compact hk2 ht1
  have hunif := C1Aux.uniform_mem hk2 ht0 htlt1 (k := k)
  have hne : (Lam k t).Nonempty := ⟨_, hunif⟩
  obtain ⟨lmax, hlmaxL, hlmax⟩ := hcomp.exists_isMaxOn hne
    (continuous_apply i0).continuousOn
  have hLs : Lstar k t = lmax i0 := by
    unfold Lstar
    rw [dif_pos (by omega)]
    apply IsGreatest.csSup_eq
    refine ⟨⟨lmax, hlmaxL, rfl⟩, ?_⟩
    rintro y ⟨l, hl, rfl⟩
    exact hlmax hl
  have hLge : 1 / (k:ℝ) ≤ Lstar k t := by
    rw [hLs]; exact hlmax hunif
  have hLlt : Lstar k t < 1 := by
    rw [hLs]; exact C1Aux.Lam_coord_lt_one hk2 ht1 lmax hlmaxL i0
  have hpart3 : ∀ L : ℝ, Lstar k t ≤ L → L < 1 → hk k L ≤ hk k (Lstar k t) := by
    intro L hL hL1
    exact C1Aux.hk_anti hk2 ⟨hLge, hLlt⟩ ⟨le_trans hLge hL, hL1⟩ hL
  refine ⟨hpart1, ?_, hpart3⟩
  -- Part 2
  have himg : renyi 1 '' Kkt k t = renyiVec 1 '' Lam k t := by
    ext y; constructor
    · rintro ⟨σ, ⟨l, hl, U, hU, rfl⟩, rfl⟩
      refine ⟨l, hl, ?_⟩
      unfold renyi renyiVec
      rw [C1Aux.spec_conj_diag l U hU]
    · rintro ⟨l, hl, rfl⟩
      refine ⟨1 * Matrix.diagonal (fun i => (l i : ℂ)) * star (1 : Matrix (Fin k) (Fin k) ℂ),
        ⟨l, hl, 1, one_mem _, rfl⟩, ?_⟩
      unfold renyi renyiVec
      rw [C1Aux.spec_conj_diag l 1 (one_mem _)]
  have hrv : (renyiVec 1 : (Fin k → ℝ) → ℝ) = fun l => ∑ i, Real.negMulLog (l i) := by
    funext l; exact C1Aux.renyiVec_one l
  have hcontR : ContinuousOn (renyiVec 1 : (Fin k → ℝ) → ℝ) (Lam k t) := by
    rw [hrv]
    exact (continuous_finset_sum _ (fun i _ =>
      Real.continuous_negMulLog.comp (continuous_apply i))).continuousOn
  obtain ⟨lmin, hlminL, hlmin⟩ := hcomp.exists_isMinOn hne hcontR
  obtain ⟨σ, x, hx, hform⟩ := hpart1 lmin hlminL (fun m hm => hlmin hm)
  have hvalmin : renyiVec 1 lmin = hk k x := by
    rw [C1Aux.renyiVec_one, ← Equiv.sum_comp σ (fun i => Real.negMulLog (lmin i))]
    simp only [hform]
    rw [C1Aux.sum_form hk2 Real.negMulLog x, C1Aux.hk_eq hk2]
  have hperm := C1Aux.Lam_perm lmin hlminL σ
  have hx_eq : lmin (σ i0) = x := by rw [hform i0]; simp [i0]
  have hxL : x ≤ Lstar k t := by
    rw [hLs, ← hx_eq]; exact hlmax hperm
  have hx1 : x < 1 := by
    rw [← hx_eq]; exact C1Aux.Lam_coord_lt_one hk2 ht1 _ hperm i0
  have hlow : hk k (Lstar k t) ≤ hk k x :=
    C1Aux.hk_anti hk2 ⟨hx.le, hx1⟩ ⟨hLge, hLlt⟩ hxL
  have havg := C1Aux.averaged_mem hk2 ht0 htlt1 lmax hlmaxL i0
  have havgval : renyiVec 1 (fun i => if i = i0 then lmax i0 else (1 - lmax i0) / ((k:ℝ) - 1)) =
      hk k (lmax i0) := by
    rw [C1Aux.renyiVec_one]
    have : ∀ i : Fin k, (if i = i0 then lmax i0 else (1 - lmax i0) / ((k:ℝ) - 1)) =
        (if i.val = 0 then lmax i0 else (1 - lmax i0) / ((k:ℝ) - 1)) := by
      intro i
      have : (i = i0) ↔ (i.val = 0) := ⟨fun h => by rw [h], fun h => Fin.ext h⟩
      simp only [this]
    simp only [this]
    rw [C1Aux.sum_form hk2 Real.negMulLog, C1Aux.hk_eq hk2]
  unfold minK
  rw [himg]
  apply IsLeast.csInf_eq
  refine ⟨⟨_, havg, by rw [havgval, hLs]⟩, ?_⟩
  rintro y ⟨l, hl, rfl⟩
  have h1 : renyiVec 1 lmin ≤ renyiVec 1 l := hlmin hl
  rw [hvalmin] at h1
  exact le_trans hlow h1
