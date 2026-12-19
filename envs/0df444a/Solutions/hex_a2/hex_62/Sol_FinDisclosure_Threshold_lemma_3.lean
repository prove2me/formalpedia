-- Prove2me | solution 1 for FinDisclosure.Threshold.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-18T14:18:57.133849+00:00
-- url     : https://prove2.me/submissions/f183e2ba-d46f-4f71-89a9-0acc478242ee

import Definitions.hex_cc.hex_ba.Def_FinDisclosure_Threshold_Model

open MeasureTheory Set FinDisclosure.Threshold Filter

theorem solution (c f0 : ℝ → ℝ) (I B lam : ℝ) (hS : Standing c f0 I B lam) (hB : lam * I ≤ B)
    (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (mh : ℝ → ℝ) (hmh : Feas31 c f0 I q mh)
    (hopt : ∀ m : ℝ → ℝ, Feas31 c f0 I q m → obj c I B lam q m ≤ obj c I B lam q mh) :
    ∫ s in (0:ℝ)..1, mh s = 1 ∨ ∫ s in (0:ℝ)..1, c s * mh s = I := by
  left
  apply le_antisymm hmh.2.2.1
  by_contra! hslack
  let J := Icc (0:ℝ) 1
  let F := gE c I B lam
  let d (s : ℝ) := f0 s / q - mh s
  let D := ∫ s in (0:ℝ)..1, d s
  let e := (1 - (∫ s in (0:ℝ)..1, mh s)) / D
  let m (s : ℝ) := mh s + e * d s
  have h01 : (0:ℝ) ≤ 1 := by norm_num
  have hf : IntegrableOn (fun s => f0 s / q) J := (hS.f0_cont.div_const q).integrableOn_Icc
  have hd : IntegrableOn d J := hf.sub hmh.1
  have hint (f : ℝ → ℝ) (h : IntegrableOn f J) : IntervalIntegrable f volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le h01).2 h
  have ha := hint mh hmh.1
  have hdi := hint d hd
  have hD : D = 1/q - ∫ s in (0:ℝ)..1, mh s := by
    change (∫ s in (0:ℝ)..1, f0 s / q - mh s) = _
    rw [intervalIntegral.integral_sub (hint _ hf) ha]
    simp only [div_eq_mul_inv, intervalIntegral.integral_mul_const,hS.f0_int,one_mul]
  have hcap : 1 < 1/q := (lt_div_iff₀ hq0).2 (by simpa using hq1)
  have hDpos : 0 < D := by linarith
  have he : 0 < e := div_pos (sub_pos.mpr hslack) hDpos
  have he1 : e ≤ 1 := (div_le_iff₀ hDpos).2 (by linarith)
  have hd0 (s : ℝ) (hs : s ∈ J) : 0 ≤ d s :=
    sub_nonneg.mpr ((le_div_iff₀ hq0).2 (by simpa only [mul_comm] using (hmh.2.1 s hs).2))
  have hdm (s : ℝ) (hs : s ∈ J) : mh s ≤ m s := le_add_of_nonneg_right (mul_nonneg he.le (hd0 s hs))
  have hm : IntegrableOn m J := hmh.1.add (hd.const_mul e)
  have hcm := hint _ (hm.continuousOn_mul hS.c_cont isCompact_Icc)
  have hca := hint _ (hmh.1.continuousOn_mul hS.c_cont isCompact_Icc)
  have hfeas : Feas31 c f0 I q m := by
    refine ⟨hm, ?_, ?_, hmh.2.2.2.trans (intervalIntegral.integral_mono_on h01 hca hcm ?_)⟩
    · intro s hs
      refine ⟨(hmh.2.1 s hs).1.trans (hdm s hs), ?_⟩
      have h := mul_le_mul_of_nonneg_right he1 (hd0 s hs)
      change e * (f0 s/q - mh s) ≤ 1 * (f0 s/q - mh s) at h
      have hh : m s ≤ f0 s/q := by dsimp [m,d]; linarith
      simpa only [mul_comm] using (le_div_iff₀ hq0).1 hh
    · change (∫ s in (0:ℝ)..1, mh s + e * d s) ≤ 1
      rw [intervalIntegral.integral_add ha (hdi.const_mul e),intervalIntegral.integral_const_mul]
      change (∫ s in (0:ℝ)..1, mh s) + e*D ≤ 1
      have hh : e*D = 1 - (∫ s in (0:ℝ)..1, mh s) := div_mul_cancel₀ _ hDpos.ne'
      linarith
    · intro s hs
      exact mul_le_mul_of_nonneg_left (hdm s hs) (hS.c_range s hs).1
  have hFc : ContinuousOn F J := by
    unfold F gE
    exact ((continuousOn_id.sub hS.c_cont).add continuousOn_const).add
      (continuousOn_const.mul (hS.c_cont.sub continuousOn_const))
  have hFp (s : ℝ) (hs : s ∈ J) (hsp : 0 < s) : 0 < F s := by
    have hc := hS.c_range s hs
    unfold F gE
    by_cases hl : lam=0
    · rw [hl,zero_mul,add_zero]
      linarith [hS.B_pos]
    · have hp : 0 < lam := lt_of_le_of_ne hS.lam_nonneg (Ne.symm hl)
      have hh := mul_nonneg (sub_nonneg.mpr hS.lam_le_one) (sub_nonneg.mpr hc.2)
      nlinarith [mul_pos hp hsp]
  have hFd := hint _ (hd.continuousOn_mul hFc isCompact_Icc)
  have hb := hint _ (hmh.1.continuousOn_mul hFc isCompact_Icc)
  have hpositive : 0 < ∫ s in (0:ℝ)..1, F s * d s := by
    rw [intervalIntegral.integral_of_le h01]
    have haw : ∀ᵐ s ∂(volume.restrict (Ioc (0:ℝ) 1)), s ∈ Ioc (0:ℝ) 1 :=
      ae_restrict_mem measurableSet_Ioc
    have hn : 0 ≤ᵐ[volume.restrict (Ioc (0:ℝ) 1)] fun s => F s * d s := by
      filter_upwards [haw] with s hs
      have hsJ : s ∈ J := ⟨hs.1.le,hs.2⟩
      exact mul_nonneg (hFp s hsJ hs.1).le (hd0 s hsJ)
    by_contra! hnpos
    have hz : (∫ s in Ioc (0:ℝ) 1, F s * d s) = 0 :=
      le_antisymm hnpos (integral_nonneg_of_ae hn)
    have hzero := (integral_eq_zero_iff_of_nonneg_ae hn hFd.1).1 hz
    have hdz : d =ᵐ[volume.restrict (Ioc (0:ℝ) 1)] 0 := by
      filter_upwards [haw,hzero] with s hs h
      have hsJ : s ∈ J := ⟨hs.1.le,hs.2⟩
      exact (mul_eq_zero.mp h).resolve_left (hFp s hsJ hs.1).ne'
    have hDz : D = 0 := by
      unfold D
      rw [intervalIntegral.integral_of_le h01, integral_congr_ae hdz]
      simp
    linarith
  have hh : (∫ s in (0:ℝ)..1, F s * m s) =
      (∫ s in (0:ℝ)..1, F s * mh s) + e * (∫ s in (0:ℝ)..1, F s * d s) := by
    have heq : (fun s => F s * m s) = (fun s => F s * mh s + e*(F s*d s)) := by
      funext s
      dsimp [m]
      ring
    rw [heq,intervalIntegral.integral_add hb (hFd.const_mul e),intervalIntegral.integral_const_mul]
  have hlt : obj c I B lam q mh < obj c I B lam q m := by
    change q * (∫ s in (0:ℝ)..1, F s * mh s) < q * (∫ s in (0:ℝ)..1, F s * m s)
    apply mul_lt_mul_of_pos_left _ hq0
    rw [hh]
    linarith [mul_pos he hpositive]
  exact (not_lt_of_ge (hopt m hfeas)) hlt
