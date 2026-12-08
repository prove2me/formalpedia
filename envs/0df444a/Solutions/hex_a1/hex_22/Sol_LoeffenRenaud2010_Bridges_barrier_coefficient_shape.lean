-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.barrier_coefficient_shape
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T11:38:16.975352+00:00
-- url     : https://prove2.me/submissions/51d56918-a77b-4f41-97ff-be743b90d898

import Theorems.hex_65.hex_0d.Thm_LoeffenRenaud2010_Bridges_log_concave_primitive_bounds
import Theorems.hex_90.hex_50.Thm_LoeffenRenaud2010_Bridges_log_convex_scale_slope_data
import Theorems.hex_4e.hex_8e.Thm_LoeffenRenaud2010_Bridges_barrier_coefficient_derivative_single_crossing
import Theorems.hex_f3.hex_f3.Thm_LoeffenRenaud2010_Bridges_unimodality_from_one_sided_single_crossing
import Theorems.hex_e4.hex_f1.Thm_LoeffenRenaud2010_Bridges_right_liminf_along_decreasing_sequence
import Theorems.hex_69.hex_74.Thm_LoeffenRenaud2010_Bridges_div_e_limit_of_positive_coes
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp

open MeasureTheory Set Filter AvramDividend.Classical
open scoped Topology
set_option autoImplicit false

theorem solution (W : ℝ → ℝ) (q m S K b : ℝ)
    (hq : 0 ≤ q) (hK : 0 ≤ K) (hK1 : K ≤ 1) (hW0 : 0 ≤ W 0)
    (hC : ContinuousOn W (Ici 0))
    (hGC : ContinuousOn (deriv W) (Ioi 0))
    (hIC : ContinuousOn (LoeffenRenaud2010.integratedScale W) (Ici 0))
    (hp : ∀ a > 0, 0 < W a) (hg : ∀ a > 0, 0 < deriv W a)
    (hW : ∀ x > 0, HasDerivAt W (deriv W x) x)
    (hI : ∀ x > 0, HasDerivAt (LoeffenRenaud2010.integratedScale W) (W x) x)
    (hlog : ConcaveOn ℝ (Ioi 0) (fun x => Real.log (W x)))
    (hlogg : ConvexOn ℝ (Ioi 0) (fun x => Real.log (deriv W x)))
    (hD0 : 0 < derivZeroPlus W)
    (hNo : ¬ MonotoneOn (LoeffenRenaud2010.F W q m S K) (Ioi 1))
    (hB : 0 ≤ b) (hMax : ∀ x ≥ 0, LoeffenRenaud2010.F W q m S K x ≤ LoeffenRenaud2010.F W q m S K b) :
    (∃ a : ℝ, 0 ≤ a ∧ MonotoneOn (LoeffenRenaud2010.F W q m S K) (Ioo 0 a) ∧
      AntitoneOn (LoeffenRenaud2010.F W q m S K) (Ioi a)) ∧
    AntitoneOn (LoeffenRenaud2010.F W q m S K) (Ioi b) := by
  let I := LoeffenRenaud2010.integratedScale W
  let F := LoeffenRenaud2010.F W q m S K
  let N := fun x => 1 - LoeffenRenaud2010.A W q m S K x
  let g := deriv W
  let A := K*m-S*q
  let B := K*q
  let c := 1-K
  have hI0 : I 0 = 0 := by simp [I,LoeffenRenaud2010.integratedScale]
  obtain ⟨hanti,hT⟩ := LoeffenRenaud2010.Bridges.log_concave_primitive_bounds W I hC hIC hW0 hI0 hp hg hW hI hlog
  obtain ⟨k,hk,hgd,hD,hsec⟩ := LoeffenRenaud2010.Bridges.log_convex_scale_slope_data W I
    (hC.mono Ioi_subset_Ici_self) (hIC.mono Ioi_subset_Ici_self) hGC hp hg hW hI hanti hlogg
  let J := fun x => A*(g x-k x*W x)-B*(W x-k x*I x)-c*k x
  let d := fun x => J x/g x
  have hNeq (x : ℝ) : N x = c+A*W x-B*I x := by dsimp [N,A,B,c,I,LoeffenRenaud2010.A]; ring
  have hNeqF : N = (fun x => c+A*W x-B*I x) := funext hNeq
  have hFeq (x : ℝ) (hx : 0 < x) : F x = N x/g x := by
    simp [F,N,g,LoeffenRenaud2010.F,scaleDeriv,divE,hx.ne']
  have hNC : ContinuousOn N (Ici 0) := by
    rw [hNeqF]
    exact (continuousOn_const.add (hC.const_mul A)).sub (hIC.const_mul B)
  have hFC : ContinuousOn F (Ioi 0) :=
    ((hNC.mono Ioi_subset_Ici_self).div hGC (fun x hx => (hg x hx).ne')).congr
      (fun x hx => hFeq x hx)
  have hFD (x : ℝ) (hx : 0 < x) : HasDerivWithinAt F (d x) (Ioi x) x := by
    have hn : HasDerivAt N (A*g x-B*W x) x := by
      rw [hNeqF]
      exact (((hW x hx).const_mul A).const_add c).sub ((hI x hx).const_mul B)
    have h' := hn.hasDerivWithinAt.div (hgd x hx) (hg x hx).ne'
    have h'' : ((A*g x-B*W x)*g x-N x*(k x*g x))/g x^2 = d x := by
      rw [hNeq]
      dsimp [d,J]
      field_simp [(hg x hx).ne'] <;> ring
    rw [h''] at h'
    exact h'.congr (fun y hy => hFeq y (hx.trans hy)) (hFeq x hx)
  have hSign (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y) (hdx : d x ≤ 0) : d y ≤ 0 := by
    have hy := hx.trans_le hxy
    obtain ⟨hlo,hhi,hWxy⟩ := hsec x y hx hxy
    have hxJ : J x ≤ 0 := by
      simpa only [zero_mul] using (div_le_iff₀ (hg x hx)).1 hdx
    apply (div_le_iff₀ (hg y hy)).2
    rw [zero_mul]
    exact
      (LoeffenRenaud2010.Bridges.barrier_coefficient_derivative_single_crossing
        (W x) (W y) (g x) (g y) (I x) (I y) (k x) (k y) A B c
        (hp x hx) (hp y hy) (hg x hx) (hg y hy) (hT x hx).1 (hT y hy).1
        (hk hx hy hxy) hlo hhi hWxy (hD x hx) (hD y hy) (hT x hx).2 (hT y hy).2
        (mul_nonneg hK hq) (sub_nonneg.mpr hK1) hxJ)
  have hCl (r : ℝ) (hr : 0 < r) (e : ℝ) (he : 0 < e) :
      ∃ x ∈ Ioo (0 : ℝ) r, F 0 < F x+e := by
    obtain ⟨s,_,hs,hs0,hsD⟩ := LoeffenRenaud2010.Bridges.right_liminf_along_decreasing_sequence
      (fun x => ((g x : ℝ) : EReal))
    have hN0 : Tendsto (N ∘ s) atTop (𝓝 (N 0)) :=
      Tendsto.comp (hNC 0 (mem_Ici.mpr le_rfl)) (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
        s hs0 (Eventually.of_forall fun n => mem_Ici.mpr (hs n).le))
    have hL := LoeffenRenaud2010.Bridges.div_e_limit_of_positive_coes (N ∘ s) (g ∘ s) (N 0) (derivZeroPlus W)
      hD0 hN0 hsD
    have hF0 : F 0 = divE (N 0) (derivZeroPlus W) := by simp [F,N,LoeffenRenaud2010.F,scaleDeriv]
    rw [← hF0] at hL
    have ha := (tendsto_order.1 hs0).2 r hr
    have hb := (tendsto_order.1 hL).1 (F 0-e) (by linarith)
    obtain ⟨n,hn,hn'⟩ := (ha.and hb).exists
    refine ⟨s n,⟨hs n,hn⟩,?_⟩
    rw [hFeq _ (hs n)]
    change F 0-e < N (s n)/g (s n) at hn'
    linarith
  exact LoeffenRenaud2010.Bridges.unimodality_from_one_sided_single_crossing F d b hFC hFD hSign hCl hNo hB hMax
