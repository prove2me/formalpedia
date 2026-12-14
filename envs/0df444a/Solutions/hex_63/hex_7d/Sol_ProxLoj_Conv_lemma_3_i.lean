-- Prove2me | solution 1 for ProxLoj.Conv.lemma_3_i
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:53:57.791911+00:00
-- url     : https://prove2.me/submissions/88da78bc-9568-4d1a-aa64-c9dc34ea5b51

import Mathlib
import Definitions.hex_09.hex_98.Def_NonconvexSplitting_Shared_LimitingSubdiff
import Definitions.hex_dd.hex_b5.Def_NonsmoothLojasiewicz_Continuous_slope
import Definitions.hex_ec.hex_9b.Def_ProxLoj_Conv_Setting

open Filter Topology NonconvexSplitting.Shared NonsmoothLojasiewicz.Continuous ProxLoj.Conv

theorem solution {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EReal) (hproper : IsProper f)
    (hlsc : LowerSemicontinuous f) (hH2 : H2 f) (hH3 : HasLojProperty f)
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : K ⊆ crit f) (hconn : IsPreconnected K) :
    ∀ y ∈ K, ∀ z ∈ K, f y = f z := by
  have hfinite : ∀ x : K, f x ≠ ⊤ := fun x => (hK x.property).1
  have hlocal : IsLocallyConstant (fun x : K => f x) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    obtain ⟨C, ε, θ, _, hε, _, _, hineq⟩ := hH3 x (hK x.property)
    refine Metric.eventually_nhds_iff_ball.mpr ⟨ε, hε, ?_⟩
    intro y hy
    have hbound := hineq y hy 0 (hK y.property)
    apply (EReal.toReal_eq_toReal (hfinite y) (hproper.1 y) (hfinite x) (hproper.1 x)).mp
    by_contra hne
    have hpos := abs_pos.mpr (sub_ne_zero.mpr hne)
    rw [lojPow, if_neg hpos.ne', norm_zero, mul_zero] at hbound
    exact (Real.rpow_pos_of_pos hpos θ).not_ge hbound
  letI : PreconnectedSpace K := Subtype.preconnectedSpace hconn
  intro y hy z hz
  exact hlocal.apply_eq_of_preconnectedSpace ⟨y, hy⟩ ⟨z, hz⟩
