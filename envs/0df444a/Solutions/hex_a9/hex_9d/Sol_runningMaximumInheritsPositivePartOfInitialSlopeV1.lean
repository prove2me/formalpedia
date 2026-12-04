-- Prove2me | solution 1 for runningMaximumInheritsPositivePartOfInitialSlopeV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T19:01:23.332308+00:00
-- url     : https://prove2.me/submissions/39068b4a-a437-4d2a-a9f6-d543dfa6a0ed

import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Mathlib.Tactic
open Filter Set Kyprianou.Ch06
open scoped NNReal Topology
set_option autoImplicit false

theorem solution
    {Ω : Type} (X : NNReal → Ω → ℝ) (w : Ω) (a : ℝ)
    (hz : X 0 w = 0)
    (h : Tendsto (fun t : NNReal => X t w / (t:ℝ)) (𝓝[Ioi 0] 0) (𝓝 a)) :
    Tendsto (fun t : NNReal => runningMaximum X t w / (t:ℝ)) (𝓝[Ioi 0] 0)
      (𝓝 (max a 0)) := by
  have hlocal (k : ℝ) (hk : max a 0 < k) :
      ∀ᶠ t : NNReal in 𝓝[Ioi 0] 0, 0 < t ∧ ∀ s ∈ Icc (0:NNReal) t, X s w ≤ k*(t:ℝ) := by
    have hk0 : 0 ≤ k := ((le_max_right a 0).trans_lt hk).le
    have he := h (eventually_lt_nhds ((le_max_left a 0).trans_lt hk))
    obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhdsWithin_iff.mp he
    have hnear : {t : NNReal | dist t 0 < δ ∧ 0 < t} ∈ 𝓝[Ioi 0] 0 := by
      refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨Metric.ball 0 δ,Metric.ball_mem_nhds _ hδ,?_⟩
      intro t ht
      exact ht
    filter_upwards [hnear] with t ht
    refine ⟨ht.2,?_⟩
    intro s hs
    by_cases hs0 : 0 < s
    · have hsd : dist s 0 < δ := by
        have hd := ht.1
        simp only [NNReal.dist_eq,NNReal.coe_zero,sub_zero,abs_of_nonneg (NNReal.coe_nonneg _)] at hd ⊢
        exact (show (s:ℝ) ≤ (t:ℝ) by exact_mod_cast hs.2).trans_lt hd
      have hb : X s w / (s:ℝ) < k := hsub ⟨hsd,hs0⟩
      have hsr : (0:ℝ)<s := by exact_mod_cast hs0
      exact ((div_lt_iff₀ hsr).mp hb).le.trans
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hs.2) hk0)
    · have heq : s = 0 := le_antisymm (le_of_not_gt hs0) bot_le
      subst s
      rw [hz]
      exact mul_nonneg hk0 (NNReal.coe_nonneg _)
  apply tendsto_order.2
  constructor
  · intro b hb
    have hB := hlocal (max a 0+1) (by linarith)
    by_cases hb0 : b < 0
    · filter_upwards [hB] with t ht
      have hBound : BddAbove ((fun s => X s w) '' Icc 0 t) :=
        ⟨_,by rintro _ ⟨s,hs,rfl⟩; exact ht.2 s hs⟩
      have hM : 0 ≤ runningMaximum X t w := by
        rw [← hz]
        exact le_csSup hBound ⟨0,⟨le_rfl,bot_le⟩,rfl⟩
      exact hb0.trans_le (div_nonneg hM (NNReal.coe_nonneg _))
    · have hba : b < a := by
        rcases max_cases a 0 with h | h
        · simpa [h.1] using hb
        · exact (hb0 (h.1 ▸ hb)).elim
      filter_upwards [hB,h (eventually_gt_nhds hba)] with t ht hXt
      have hBound : BddAbove ((fun s => X s w) '' Icc 0 t) :=
        ⟨_,by rintro _ ⟨s,hs,rfl⟩; exact ht.2 s hs⟩
      exact hXt.trans_le (div_le_div_of_nonneg_right
        (le_csSup hBound ⟨t,⟨bot_le,le_rfl⟩,rfl⟩) (NNReal.coe_nonneg _))
  · intro b hb
    let k := (b+max a 0)/2
    have hk : max a 0 < k := by dsimp [k]; linarith
    filter_upwards [hlocal k hk] with t ht
    have hM : runningMaximum X t w ≤ k*(t:ℝ) := by
      change sSup ((fun s => X s w) '' Icc 0 t) ≤ _
      have hne : (((fun s => X s w) '' Icc 0 t) : Set ℝ).Nonempty :=
        ⟨X 0 w,⟨0,⟨le_rfl,bot_le⟩,rfl⟩⟩
      apply csSup_le hne
      rintro _ ⟨s,hs,rfl⟩
      exact ht.2 s hs
    have ht0 : (0:ℝ)<t := by exact_mod_cast ht.1
    have hu := (div_le_iff₀ ht0).mpr hM
    exact hu.trans_lt (by dsimp [k]; linarith)
