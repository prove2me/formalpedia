-- Prove2me | solution 1 for CarbonPricingTraffic.price_threshold_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:28:52.451187+00:00
-- url     : https://prove2.me/submissions/9639cd2e-61e2-4311-b8ed-928374685ef5

import Mathlib
import Definitions.hex_75.hex_07.Def_CarbonPricingTraffic_PiecewiseAffine
import Theorems.hex_17.hex_8c.Thm_CarbonPricingTraffic_corollary_3_1


namespace CarbonPricingTraffic.Thr

open PANetwork

variable {N : PANetwork}

theorem list_sum_eq_ite (l : List (Fin N.nE)) (hl : l.Nodup) (c : Fin N.nE → ℝ) :
    (l.map c).sum = ∑ e, if e ∈ l then c e else 0 := by
  classical
  rw [← List.sum_toFinset c hl, ← Finset.sum_filter]
  congr 1; ext e; simp

theorem travelCost_nonneg (hN : N.WellFormed) (e : Fin N.nE) {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ N.travelCost e z := hN.2.2.2.2.2.2.2.2 e z hz

theorem load_le_total (hN : N.WellFormed) {x : N.PFlow} (hx : x ∈ (N.toInst hN).feasible)
    (e : Fin N.nE) : N.load x e ≤ ∑ i, N.dem i := by
  obtain ⟨hx0, hxd⟩ : (∀ ip, 0 ≤ x ip) ∧ ∀ i', ∑ p' : N.SPath i', x ⟨i', p'⟩ = N.dem i' := hx
  calc N.load x e ≤ ∑ ip : (Σ i : Fin N.nI, N.SPath i), x ip :=
        Finset.sum_le_sum fun ip _ => by split_ifs; exacts [le_rfl, hx0 ip]
    _ = ∑ i, N.dem i := by rw [Fintype.sum_sigma]; exact Finset.sum_congr rfl fun i _ => hxd i

theorem load_nonneg {x : N.PFlow} (hx : ∀ ip, 0 ≤ x ip) (e : Fin N.nE) : 0 ≤ N.load x e :=
  Finset.sum_nonneg fun ip _ => by split_ifs; exacts [hx ip, le_rfl]

theorem dem_sum_nonneg (hN : N.WellFormed) : 0 ≤ ∑ i, N.dem i :=
  Finset.sum_nonneg fun i _ => (hN.1 i).le

theorem lamHat_nonneg (hN : N.WellFormed) : 0 ≤ ∑ e, N.travelCost e (∑ i, N.dem i) :=
  Finset.sum_nonneg fun e _ => travelCost_nonneg hN e (dem_sum_nonneg hN)

theorem tau_le (hN : N.WellFormed) {x : N.PFlow} (hx : x ∈ (N.toInst hN).feasible)
    (ip : Σ i : Fin N.nI, N.SPath i) : N.tau x ip ≤ ∑ e, N.travelCost e (∑ i, N.dem i) := by
  classical
  simp only [PANetwork.tau]
  rw [list_sum_eq_ite _ ip.2.2.1]
  refine Finset.sum_le_sum fun e _ => ?_
  split_ifs
  · exact (hN.2.2.2.2.2.2.2.1 e).monotoneOn (Set.mem_Ici.2 (load_nonneg hx.1 e))
      (Set.mem_Ici.2 (dem_sum_nonneg hN)) (load_le_total hN hx e)
  · exact travelCost_nonneg hN e (dem_sum_nonneg hN)

theorem tau_nonneg (hN : N.WellFormed) {x : N.PFlow} (hx : x ∈ (N.toInst hN).feasible)
    (ip : Σ i : Fin N.nI, N.SPath i) : 0 ≤ N.tau x ip :=
  List.sum_nonneg fun a ha => by
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 ha
    exact travelCost_nonneg hN e (load_nonneg hx.1 e)

theorem pathExt_int (n : Fin N.nE → ℤ) (hn : ∀ e, N.ext e = n e) (l : List (Fin N.nE)) :
    (l.map N.ext).sum = (((l.map n).sum : ℤ) : ℝ) := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, hn]

theorem finite_mem_sInf {ι : Type} [Fintype ι] (f : ι → ℝ) (P : ι → Prop) (hP : ∃ i, P i) :
    ∃ i, P i ∧ sInf {r | ∃ j, P j ∧ r = f j} = f i := by
  have hfin : {r | ∃ j, P j ∧ r = f j}.Finite :=
    (Set.finite_range f).subset fun r ⟨j, _, hj⟩ => ⟨j, hj.symm⟩
  obtain ⟨i, hi⟩ := hP
  have hne : ({r | ∃ j, P j ∧ r = f j} : Set ℝ).Nonempty := ⟨f i, i, hi, rfl⟩
  obtain ⟨j, hj, hjeq⟩ := hne.csInf_mem hfin
  exact ⟨j, hj, hjeq⟩

theorem cor31Term_le (hN : N.WellFormed) (n : Fin N.nE → ℤ) (hn : ∀ e, N.ext e = n e)
    (i : Fin N.nI) :
    Inst.cor31Term (N := N.toInst hN) N.tau N.pathExt i ≤ ∑ e, N.travelCost e (∑ i, N.dem i) := by
  classical
  set L := ∑ e, N.travelCost e (∑ i, N.dem i)
  have hL := lamHat_nonneg hN
  unfold Inst.cor31Term
  split_ifs with hex
  · have hsup : Inst.tauSup (N := N.toInst hN) N.tau i ≤ L :=
      Real.sSup_le (fun r ⟨x, hx, p, hr⟩ => hr ▸ tau_le hN hx ⟨i, p⟩) hL
    have hinf : 0 ≤ Inst.tauInf (N := N.toInst hN) N.tau i :=
      Real.sInf_nonneg fun r ⟨x, hx, p, hr⟩ => hr ▸ tau_nonneg hN hx ⟨i, p⟩
    -- the denominator is at least one
    have hden : 1 ≤ Inst.gCirc (N := N.toInst hN) N.pathExt i -
        Inst.gStar (N := N.toInst hN) N.pathExt i := by
      have hstar : ∃ p : N.SPath i, Inst.gStar (N := N.toInst hN) N.pathExt i = N.pathExt ⟨i, p⟩ := by
        have := hN.2.1 i
        obtain ⟨p, -, hp⟩ := finite_mem_sInf (fun p : N.SPath i => N.pathExt ⟨i, p⟩)
          (fun _ => True) ⟨Classical.arbitrary _, trivial⟩
        refine ⟨p, ?_⟩
        rw [← hp]; unfold Inst.gStar; congr 1; ext r; simp only [true_and]; exact Iff.rfl
      obtain ⟨p, hp⟩ := hstar
      obtain ⟨q, hq, hqeq⟩ := finite_mem_sInf (fun p : N.SPath i => N.pathExt ⟨i, p⟩)
        (fun q => Inst.gStar (N := N.toInst hN) N.pathExt i < N.pathExt ⟨i, q⟩) hex
      have hc : Inst.gCirc (N := N.toInst hN) N.pathExt i = N.pathExt ⟨i, q⟩ := hqeq
      rw [hc, hp] at *
      rw [hp] at hq
      simp only [PANetwork.pathExt, pathExt_int n hn] at hq ⊢
      have hlt := Int.cast_lt.1 hq
      have : (1 : ℝ) ≤ (((q.1.map n).sum - (p.1.map n).sum : ℤ) : ℝ) := by
        exact_mod_cast (by omega : (1 : ℤ) ≤ (q.1.map n).sum - (p.1.map n).sum)
      rw [Int.cast_sub] at this; linarith
    set A := Inst.tauSup (N := N.toInst hN) N.tau i - Inst.tauInf (N := N.toInst hN) N.tau i
    have hA : A ≤ L := by linarith
    rcases le_or_gt A 0 with h | h
    · exact (div_nonpos_of_nonpos_of_nonneg h (by linarith)).trans hL
    · exact (div_le_self h.le hden).trans hA
  · exact hL

theorem load_continuous (e : Fin N.nE) : Continuous fun x : N.PFlow => N.load x e :=
  continuous_finsetSum _ fun ip _ => by
    by_cases h : e ∈ ip.2.1
    · simp only [h, if_true]; exact continuous_apply ip
    · simp only [h, if_false]; exact continuous_const

theorem tau_contOn (hN : N.WellFormed) : ContinuousOn N.tau (N.toInst hN).feasible := by
  refine continuousOn_pi.2 fun ip => ?_
  simp only [PANetwork.tau]
  refine continuousOn_list_sum _ fun e _ => ?_
  refine (hN.2.2.2.2.2.2.1 e).comp (load_continuous e).continuousOn fun x hx => ?_
  show 0 ≤ N.load x e
  exact Finset.sum_nonneg fun ip _ => by split_ifs; exacts [hx.1 _, le_refl _]

theorem pathExt_nonneg (hN : N.WellFormed) (ip : (N.toInst hN).Path) : 0 ≤ N.pathExt ip :=
  List.sum_nonneg fun a ha => by
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 ha
    exact hN.2.2.2.2.2.1 e

end CarbonPricingTraffic.Thr

open CarbonPricingTraffic CarbonPricingTraffic.Thr in
theorem solution (N : PANetwork) (hN : N.WellFormed) (hint : ∀ e, ∃ n : ℤ, N.ext e = n)
    (t : ℝ) (ht : ∑ e, N.travelCost e (∑ i, N.dem i) < t) (x : N.PFlow) (hx : x ∈ N.WEq hN t)
    (y : N.PFlow) (hy : y ∈ (N.toInst hN).feasible) : N.Gx x ≤ N.Gx y := by
  choose n hn using hint
  have ht0 : 0 ≤ t := (lamHat_nonneg hN).trans ht.le
  exact (corollary_3_1 (N.toInst hN) N.tau (tau_contOn hN) N.pathExt (pathExt_nonneg hN)).2 t ht0
    (fun i => (cor31Term_le hN n hn i).trans_lt ht) x hx y hy
