-- Prove2me | solution 1 for TeleDriving.AmpleFleet.lemma3_iii_root
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-17T17:41:00.42223+00:00
-- url     : https://prove2.me/submissions/dfe23ae3-1f3d-4c45-8269-23c2934e6ec6

import Mathlib
import Definitions.hex_0a.hex_9a.Def_TeleDriving_ScarceFleet_Model
set_option autoImplicit false
namespace TeleDriving.AmpleFleet

theorem mu_lt_inv (mu : ℕ → ℝ → ℝ) (s : ℝ) (m : ℕ) (q : ℝ) (hq : q ≤ m)
    (hmono : ∀ (m m' : ℕ) (q : ℝ), 1 ≤ q → q ≤ m → m < m' → mu m q < mu m' q)
    (hlim : ∀ q : ℝ, 1 ≤ q → Filter.Tendsto (fun m : ℕ => mu m q) Filter.atTop (nhds (1 / s)))
    (h1 : 1 ≤ q) : mu m q < 1 / s := by
  have hq' : q ≤ ((m+1 : ℕ) : ℝ) := by push_cast; linarith
  have : mu (m+1) q ≤ 1 / s := by
    refine ge_of_tendsto (hlim q h1) ?_
    filter_upwards [Filter.eventually_ge_atTop (m+1)] with c hc
    rcases eq_or_lt_of_le hc with h | h
    · rw [h]
    · exact (hmono (m+1) c q h1 hq' h).le
  exact lt_of_lt_of_le (hmono m (m+1) q h1 hq (Nat.lt_succ_self m)) this

theorem cont_at_one (f : ℝ → ℝ) (m : ℝ) (hm : 1 < m) (hc : ConcaveOn ℝ (Set.Icc 1 m) f)
    (ha : AntitoneOn f (Set.Icc 1 m)) (b : ℝ) (hb : 1 < b) (hbm : b ≤ m) :
    ContinuousWithinAt f (Set.Icc 1 b) 1 := by
  have hsub : Set.Icc 1 b ⊆ Set.Icc 1 m := Set.Icc_subset_Icc le_rfl hbm
  have h1 : (1:ℝ) ∈ Set.Icc 1 m := ⟨le_rfl, hm.le⟩
  have hmm : m ∈ Set.Icc 1 m := ⟨hm.le, le_rfl⟩
  let L : ℝ → ℝ := fun q => f 1 + (q - 1) / (m - 1) * (f m - f 1)
  have hL : Filter.Tendsto L (nhdsWithin 1 (Set.Icc 1 b)) (nhds (f 1)) := by
    have : ContinuousAt L 1 := by fun_prop
    have h := this.tendsto
    simp only [L] at h ⊢
    simpa using h.mono_left nhdsWithin_le_nhds
  have hU : Filter.Tendsto (fun _ : ℝ => f 1) (nhdsWithin 1 (Set.Icc 1 b)) (nhds (f 1)) :=
    tendsto_const_nhds
  have hmz : 0 < m - 1 := by linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL hU ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with q hq
    have hqm := hsub hq
    have hn1 : 0 ≤ (m - q) / (m - 1) := by
      have : 0 ≤ m - q := by linarith [hqm.2]
      positivity
    have hn2 : 0 ≤ (q - 1) / (m - 1) := by
      have : 0 ≤ q - 1 := by linarith [hq.1]
      positivity
    have hn3 : (m - q) / (m - 1) + (q - 1) / (m - 1) = 1 := by field_simp; ring
    have := hc.2 h1 hmm hn1 hn2 hn3
    have e : (m - q) / (m - 1) * 1 + (q - 1) / (m - 1) * m = q := by field_simp; ring
    simp only [smul_eq_mul, e] at this
    simp only [L]
    have e2 : (m - q) / (m - 1) = 1 - (q-1)/(m-1) := by field_simp; ring
    rw [e2] at this
    linarith
  · filter_upwards [self_mem_nhdsWithin] with q hq
    exact ha h1 (hsub hq) hq.1


theorem main (mu : ℕ → ℝ → ℝ) (s lam : ℝ) (mbar m : ℕ) (hA1 : TeleDriving.ScarceFleet.Assumption1 mu s)
    (hA2 : TeleDriving.ScarceFleet.Assumption2 mu mbar) (hsize : TeleDriving.ScarceFleet.StandingSize mu s mbar m lam)
    (hreg : TeleDriving.ScarceFleet.IsSupplyRich mu lam m) :
    ∃ q3 ∈ Set.Ioo (1 : ℝ) m, ∀ q ∈ Set.Icc (1 : ℝ) m,
      (TeleDriving.ScarceFleet.rho mu lam m q < 1 ↔ q3 < q) ∧ (TeleDriving.ScarceFleet.rho mu lam m q = 1 ↔ q = q3) := by
  obtain ⟨hs, hpos, hmono, hanti, hconc, hlim, -⟩ := hA1
  obtain ⟨hmb, hq⟩ := hA2
  obtain ⟨hmm, hlam1, -⟩ := hsize
  obtain ⟨qhat, hqhat, hinc, hdec⟩ := hq m hmm
  have hlam0 : 0 < lam := lt_trans (by positivity) hlam1
  have hrich : lam < (m : ℝ) * mu m (m : ℝ) := hreg
  have hm1 : (1:ℝ) < m := lt_trans hqhat.1 hqhat.2
  set g : ℝ → ℝ := fun q => q * mu m q with hg
  have hg1 : g 1 < lam := by
    have := mu_lt_inv mu s m 1 hm1.le hmono hlim le_rfl
    have h2 : 1 / s < lam := hlam1
    simp only [hg]; linarith
  have hgq : g m < g qhat := hdec ⟨le_rfl, hqhat.2.le⟩ ⟨hqhat.2.le, le_rfl⟩ hqhat.2
  have hgqh : lam < g qhat := lt_trans hrich hgq
  have hcm : ContinuousOn (mu m) (Set.Icc 1 qhat) := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with h | h
    · rw [← h]
      exact cont_at_one (mu m) m hm1 (hconc m).concaveOn (hanti m) qhat hqhat.1 hqhat.2.le
    · have hop : IsOpen (Set.Ioo (1:ℝ) m) := isOpen_Ioo
      have hc2 : ConvexOn ℝ (Set.Ioo (1:ℝ) m) (-(mu m)) := by
        have := (hconc m).concaveOn.neg.subset (Set.Ioo_subset_Icc_self) (convex_Ioo _ _)
        exact this
      have hcn : ContinuousOn (mu m) (Set.Ioo 1 m) := by
        have := (hc2.continuousOn hop).neg
        simpa using this
      exact (hcn.continuousAt (Ioo_mem_nhds h (lt_of_le_of_lt hx.2 hqhat.2))).continuousWithinAt
  have hcg : ContinuousOn g (Set.Icc 1 qhat) := continuousOn_id.mul hcm
  obtain ⟨q3, hq3, hgq3⟩ := intermediate_value_Icc hqhat.1.le hcg ⟨hg1.le, hgqh.le⟩
  have hgq3' : g q3 = lam := hgq3
  have hq3a : 1 < q3 := by
    rcases eq_or_lt_of_le hq3.1 with h | h
    · rw [← h] at hgq3'; linarith
    · exact h
  have hq3b : q3 < qhat := by
    rcases eq_or_lt_of_le hq3.2 with h | h
    · rw [h] at hgq3'; linarith
    · exact h
  have key : ∀ q ∈ Set.Icc (1:ℝ) m, (lam < g q ↔ q3 < q) ∧ (lam = g q ↔ q = q3) := by
    intro q hqI
    rcases le_total q qhat with h | h
    · have hqq : q ∈ Set.Icc 1 qhat := ⟨hqI.1, h⟩
      have h3 : q3 ∈ Set.Icc 1 qhat := hq3
      refine ⟨?_, ?_⟩
      · rw [← hgq3']; exact hinc.lt_iff_lt h3 hqq
      · rw [← hgq3']; exact ⟨fun e => (hinc.injOn hqq h3 e.symm), fun e => by rw [e]⟩
    · have hqq : q ∈ Set.Icc qhat m := ⟨h, hqI.2⟩
      have : g m ≤ g q := hdec.antitoneOn hqq ⟨hqhat.2.le, le_rfl⟩ hqI.2
      have h1 : lam < g q := lt_of_lt_of_le hrich this
      refine ⟨⟨fun _ => by linarith, fun _ => h1⟩, ⟨fun e => by linarith, fun e => by
        exfalso; linarith⟩⟩
  refine ⟨q3, ⟨hq3a, lt_trans hq3b hqhat.2⟩, fun q hqI => ?_⟩
  have hgp : 0 < g q := mul_pos (by linarith [hqI.1]) (hpos m q hqI)
  have hr : TeleDriving.ScarceFleet.rho mu lam m q = lam / g q := rfl
  rw [hr]
  obtain ⟨k1, k2⟩ := key q hqI
  refine ⟨?_, ?_⟩
  · rw [div_lt_one hgp]; exact k1
  · rw [div_eq_one_iff_eq hgp.ne']; exact k2

end TeleDriving.AmpleFleet

theorem solution (mu : ℕ → ℝ → ℝ) (s lam : ℝ) (mbar m : ℕ) (hA1 : TeleDriving.ScarceFleet.Assumption1 mu s)
    (hA2 : TeleDriving.ScarceFleet.Assumption2 mu mbar) (hsize : TeleDriving.ScarceFleet.StandingSize mu s mbar m lam)
    (hreg : TeleDriving.ScarceFleet.IsSupplyRich mu lam m) :
    ∃ q3 ∈ Set.Ioo (1 : ℝ) m, ∀ q ∈ Set.Icc (1 : ℝ) m,
      (TeleDriving.ScarceFleet.rho mu lam m q < 1 ↔ q3 < q) ∧ (TeleDriving.ScarceFleet.rho mu lam m q = 1 ↔ q = q3) :=
  TeleDriving.AmpleFleet.main mu s lam mbar m hA1 hA2 hsize hreg
