-- Prove2me | solution 1 for Kyprianou.Ch09.B1.sourceFirstUpperContactWithoutDriftV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T19:41:28.338604+00:00
-- url     : https://prove2.me/submissions/5b0e4991-9e93-4efa-a447-ae11a718c69b

import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Order.WithTop
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

open Set Topology Filter
open scoped NNReal Topology
set_option autoImplicit false

/-- For a bounded-upward-speed càdlàg path, finite first upper entrance is
at the level, for either a weak or a strict comparison. No assumption
of eventual entrance is needed. -/
theorem solution (f : ℝ≥0 → ℝ) (x d : ℝ) (h0 : f 0 ≤ x)
    (hR : ∀ t, ContinuousWithinAt f (Ici t) t)
    (hGrowth : ∀ s t : ℝ≥0, s ≤ t → f t ≤ f s + d * ((t : ℝ) - s))
    (G : ℝ → Prop) (hGweak : ∀ y, G y → x ≤ y) (hGstrict : ∀ y, x < y → G y) :
    let τ := sInf {v : WithTop ℝ≥0 | ∃ t : ℝ≥0, 0 < t ∧ G (f t) ∧ v = (t : WithTop ℝ≥0)}
    (∀ s : ℝ≥0, (s : WithTop ℝ≥0) < τ → f s ≤ x) ∧
      ∀ u : ℝ≥0, τ = (u : WithTop ℝ≥0) → f u = x := by
  intro τ
  let A := {v : WithTop ℝ≥0 | ∃ t : ℝ≥0, 0 < t ∧ G (f t) ∧ v = (t : WithTop ℝ≥0)}
  have hτ : τ = sInf A := rfl
  have hE (s : ℝ≥0) (hs : 0 < s) (hx : G (f s)) :
      τ ≤ (s : WithTop ℝ≥0) := hτ.symm ▸ sInf_le ⟨s,hs,hx,rfl⟩
  have hBefore (s : ℝ≥0) (hs : (s : WithTop ℝ≥0) < τ) : f s ≤ x := by
    by_contra! hx
    rcases eq_or_lt_of_le (zero_le (a := s)) with hr | hp
    · subst s
      exact (not_lt_of_ge h0) hx
    · exact hs.not_ge (hE s hp (hGstrict _ hx))
  refine ⟨hBefore,?_⟩
  intro u hu
  have hGe : x ≤ f u := by
    by_contra! hx
    have hEv : ∀ᶠ s in 𝓝[Ici u] u, f s < x := (hR u) (Iio_mem_nhds hx)
    obtain ⟨v,hv,hI⟩ := (nhdsGE_basis_Ico u).eventually_iff.mp hEv
    have hLt : sInf A < (v : WithTop ℝ≥0) := by
      rw [← hτ, hu]
      exact WithTop.coe_lt_coe.mpr hv
    obtain ⟨_,⟨s,hs,hx,rfl⟩,hsV⟩ := sInf_lt_iff.mp hLt
    have hus : u ≤ s := WithTop.coe_le_coe.mp (hu ▸ hE s hs hx)
    exact (not_lt_of_ge (hGweak _ hx)) (hI ⟨hus,WithTop.coe_lt_coe.mp hsV⟩)
  have hLe : f u ≤ x := by
    rcases eq_or_lt_of_le (zero_le (a := u)) with he | hp
    · subst u
      exact h0
    · haveI : NeBot (𝓝[Iio u] u) := nhdsWithin_Iio_neBot' ⟨0,hp⟩ le_rfl
      have hEv : ∀ᶠ s : ℝ≥0 in 𝓝[Iio u] u, f u ≤ x + d * ((u : ℝ) - s) := by
        filter_upwards [(self_mem_nhdsWithin : Iio u ∈ 𝓝[Iio u] u)] with s hs
        have hs' : s < u := hs
        exact (hGrowth s u hs'.le).trans
          (add_le_add_left (hBefore s (hu.symm ▸ WithTop.coe_lt_coe.mpr hs')) _)
      have hC : Continuous (fun s : ℝ≥0 => x + d * ((u : ℝ) - s)) := by fun_prop
      have hT : Tendsto (fun s : ℝ≥0 => x + d * ((u : ℝ) - s)) (𝓝[Iio u] u) (𝓝 x) := by
        simpa only [ContinuousWithinAt, sub_self, mul_zero, add_zero] using
          (hC.continuousAt.continuousWithinAt : ContinuousWithinAt _ (Iio u) u)
      exact ge_of_tendsto hT hEv
  exact le_antisymm hLe hGe
