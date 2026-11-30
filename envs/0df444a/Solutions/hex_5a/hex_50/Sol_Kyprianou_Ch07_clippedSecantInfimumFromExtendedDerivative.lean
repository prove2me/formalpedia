-- Prove2me | solution 1 for Kyprianou.Ch07.clippedSecantInfimumFromExtendedDerivative
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T07:26:09.875568+00:00
-- url     : https://prove2.me/submissions/4a777970-e34f-45ec-9c27-7829d5a53ed0

import Mathlib
import Theorems.hex_12.hex_57.Thm_Kyprianou_Ch04_nonpositiveSecantSlopeIff
open MeasureTheory Filter Set
open scoped Topology
set_option autoImplicit false

/-- A right derivative in the extended reals identifies the nonnegative clipped secant infimum. -/
theorem solution (f : ℝ → ℝ) (d : WithBot ℝ)
    (h0 : f 0 = 0) (hc : ConvexOn ℝ (Ici 0) f)
    (hmon : MonotoneOn (fun x : ℝ => f x/x) (Ioi 0))
    (hl : Tendsto (fun x : ℝ => ((f x/x:ℝ):WithBot ℝ))
      (nhdsWithin 0 (Ioi 0)) (nhds d)) :
    (d < 0 → max 0 (sInf ((fun x : ℝ => f x/x) '' Ioi 0)) = 0) ∧
    (∀ m : ℝ, d = (m:WithBot ℝ) → 0 ≤ m →
      max 0 (sInf ((fun x : ℝ => f x/x) '' Ioi 0)) = m) := by
  have hcut (eps : ℝ) (he : d < (eps:WithBot ℝ)) : ∃ x : ℝ, 0 < x ∧ f x/x < eps := by
    have h : ∀ᶠ x in nhdsWithin (0:ℝ) (Ioi 0), ((f x/x:ℝ):WithBot ℝ) < (eps:WithBot ℝ) :=
      hl (eventually_lt_nhds he)
    have hp : ∀ᶠ x in nhdsWithin (0:ℝ) (Ioi 0), x ∈ Ioi (0:ℝ) := self_mem_nhdsWithin
    have hne : NeBot (nhdsWithin (0:ℝ) (Ioi 0)) := by
      exact nhdsWithin_Ioi_neBot (le_refl (0:ℝ))
    obtain ⟨x,hx,hv⟩ := (hp.and h).exists
    exact ⟨x,hx,WithBot.coe_lt_coe.mp hv⟩
  constructor
  · intro hd
    apply (Kyprianou.Ch04.nonpositiveSecantSlopeIff f hc h0).mp
    intro eps he
    obtain ⟨x,hx,hv⟩ := hcut eps (hd.trans (WithBot.coe_lt_coe.mpr he))
    exact ⟨x,hx,(div_lt_iff₀ hx).mp hv⟩
  · intro m hm hm0
    have hlow (x : ℝ) (hx : 0 < x) : m ≤ f x/x := by
      have hev : ∀ᶠ y in nhdsWithin (0:ℝ) (Ioi 0), ((f y/y:ℝ):WithBot ℝ) ≤ ((f x/x:ℝ):WithBot ℝ) := by
        filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (eventually_lt_nhds hx)] with y hy hyx
        exact WithBot.coe_le_coe.mpr (hmon hy hx hyx.le)
      have hne : NeBot (nhdsWithin (0:ℝ) (Ioi 0)) := nhdsWithin_Ioi_neBot (le_refl (0:ℝ))
      have h := le_of_tendsto hl hev
      rw [hm] at h
      exact WithBot.coe_le_coe.mp h
    have hb : BddBelow ((fun x : ℝ => f x/x) '' Ioi 0) :=
      ⟨m,by rintro y ⟨x,hx,rfl⟩;exact hlow x hx⟩
    have hs : sInf ((fun x : ℝ => f x/x) '' Ioi 0) = m := by
      apply le_antisymm
      · by_contra! hh
        obtain ⟨x,hx,hv⟩ := hcut _ (by rw [hm];exact WithBot.coe_lt_coe.mpr hh)
        exact (not_lt_of_ge (csInf_le hb ⟨x,hx,rfl⟩)) hv
      · apply le_csInf (show ((fun x : ℝ => f x/x) '' Ioi 0).Nonempty from ⟨f 1/1,1,show (1:ℝ) ∈ Ioi 0 from by norm_num,rfl⟩)
        rintro y ⟨x,hx,rfl⟩
        exact hlow x hx
    rw [hs,max_eq_right hm0]
