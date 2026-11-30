-- Prove2me | solution 1 for AvramDividend.Classical.avram_a07_remove_cutoff_controlled_jump_kernel
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T12:59:51.523826+00:00
-- url     : https://prove2.me/submissions/97d1660f-6242-4fa4-b5fd-841afcc02792

import Mathlib.Tactic.Ring
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
open Filter Set
open scoped Topology
noncomputable section

theorem solution {ι : Type*}
    (A : ℕ → ℕ → ℝ) (J : ι → ℝ)
    (F : ℕ → ℕ → ℝ) (G : ι → ℝ)
    (hJ : Summable (fun s => (J s)^2))
    (K M : ℝ) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hG : ∀ s, |G s| ≤ K*(J s)^2)
    (hEnergy : ∀ᶠ n in atTop, (∑ i ∈ Finset.range n, (A n i)^2) ≤ M)
    (hCut : ∀ ε : ℝ, 0 < ε →
      ∃ c : ℝ → ℝ,
        (∀ s, |G s*(1-c (J s))| ≤ ε*(J s)^2) ∧
        (∀ n i, i ∈ Finset.range n →
          |F n i*(1-c (A n i))| ≤ ε*(A n i)^2) ∧
        (∀ s, 0 ≤ c (J s) ∧ c (J s) ≤ 1) ∧
        Tendsto (fun n => ∑ i ∈ Finset.range n, F n i*c (A n i)) atTop
          (nhds (∑' s, G s*c (J s)))) :
    Tendsto (fun n => ∑ i ∈ Finset.range n, F n i) atTop (nhds (∑' s, G s)) := by
  classical
  have hE : 0 ≤ ∑' s, (J s)^2 := tsum_nonneg fun _ => sq_nonneg _
  have hGnorm : Summable (fun s => ‖G s‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun s => by simpa [Real.norm_eq_abs] using hG s) (hJ.mul_left K)
  have hGs : Summable G := hGnorm.of_norm
  rw [Metric.tendsto_atTop]
  intro ε hε
  let d := ε / (2*(M+(∑' s, (J s)^2)+1))
  have hden : 0 < 2*(M+(∑' s, (J s)^2)+1) := by positivity
  have hd : 0 < d := div_pos hε hden
  obtain ⟨c,hJcut,hAcut,hc,hlim⟩ := hCut d hd
  let H : ι → ℝ := fun s => G s*c (J s)
  let U : ι → ℝ := fun s => G s*(1-c (J s))
  have hHnorm : Summable (fun s => ‖H s‖) := by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hGnorm
    intro s
    simp only [H,Real.norm_eq_abs,abs_mul]
    rw [abs_of_nonneg (hc s).1]
    exact mul_le_of_le_one_right (abs_nonneg _) (hc s).2
  have hHs : Summable H := hHnorm.of_norm
  have hUnorm : Summable (fun s => ‖U s‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun s => by simpa [U,Real.norm_eq_abs] using hJcut s) (hJ.mul_left d)
  have hUs : Summable U := hUnorm.of_norm
  have hJdiff : |(∑' s, G s)-(∑' s, H s)| ≤ d*(∑' s, (J s)^2) := by
    have heq : (∑' s, G s)-(∑' s, H s) = ∑' s, U s := by
      rw [← hGs.tsum_sub hHs]
      congr 1
      funext s
      dsimp [H,U]
      ring
    rw [heq,← Real.norm_eq_abs]
    calc
      _ ≤ ∑' s, ‖U s‖ := norm_tsum_le_tsum_norm hUnorm
      _ ≤ ∑' s, d*(J s)^2 :=
        hUnorm.tsum_le_tsum (fun s => by simpa [U,Real.norm_eq_abs] using hJcut s)
          (hJ.mul_left d)
      _ = _ := tsum_mul_left
  have hAdiff (n : ℕ) :
      |(∑ i ∈ Finset.range n,F n i)-(∑ i ∈ Finset.range n,F n i*c (A n i))|
        ≤ d*(∑ i ∈ Finset.range n,(A n i)^2) := by
    rw [← Finset.sum_sub_distrib,Finset.mul_sum]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro i hi
    rw [show F n i-F n i*c (A n i)=F n i*(1-c (A n i)) by ring]
    exact hAcut n i hi
  have hh := Metric.tendsto_atTop.mp hlim (ε/2) (by positivity)
  obtain ⟨N,hN⟩ := hh
  obtain ⟨N',hN'⟩ := eventually_atTop.mp hEnergy
  refine ⟨max N N',fun n hn => ?_⟩
  have hmid := hN n ((le_max_left _ _).trans hn)
  rw [Real.dist_eq] at hmid ⊢
  change |(∑ i ∈ Finset.range n,F n i*c (A n i))-(∑' s,H s)| < ε/2 at hmid
  have hgrid := (hAdiff n).trans
    (mul_le_mul_of_nonneg_left (hN' n ((le_max_right _ _).trans hn)) hd.le)
  have h1 := norm_add_le
    ((∑ i ∈ Finset.range n,F n i)-(∑ i ∈ Finset.range n,F n i*c (A n i)))
    ((∑ i ∈ Finset.range n,F n i*c (A n i))-(∑' s,H s))
  have h2 := norm_sub_le
    (((∑ i ∈ Finset.range n,F n i)-(∑ i ∈ Finset.range n,F n i*c (A n i)))+
      ((∑ i ∈ Finset.range n,F n i*c (A n i))-(∑' s,H s)))
    ((∑' s,G s)-(∑' s,H s))
  simp only [Real.norm_eq_abs] at h1 h2
  have heq : (∑ i ∈ Finset.range n,F n i)-(∑' s,G s) =
    (((∑ i ∈ Finset.range n,F n i)-(∑ i ∈ Finset.range n,F n i*c (A n i)))+
      ((∑ i ∈ Finset.range n,F n i*c (A n i))-(∑' s,H s)))-
    ((∑' s,G s)-(∑' s,H s)) := by ring
  rw [heq]
  have hscale : d*(2*(M+(∑' s,(J s)^2)+1))=ε := div_mul_cancel₀ _ hden.ne'
  linarith
