-- Prove2me | solution 1 for helmholtz_eq_zero_of_isPreconnected
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:45:17.199167+00:00
-- url     : https://prove2.me/submissions/2a5cbf42-908d-42ec-a859-d14f11391b4b

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_b6.hex_aa.Thm_IsHelmholtzOn_mono
public import Theorems.hex_ee.hex_b7.Thm_IsBesselSol_mono
public import Theorems.hex_4e.hex_51.Thm_IsHelmholtzOn_comp_add
public import Theorems.hex_00.hex_72.Thm_preimage_add_ball_self
public import Theorems.hex_da.hex_30.Thm_helmholtz_ball_eq_zero

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution {k : ℝ} (hk : k ≠ 0) {O V : Set ℂ} (hO : IsOpen O)
    (hOc : IsPreconnected O) {u : ℂ → ℂ} (hu : IsHelmholtzOn k u O) (hV : IsOpen V)
    (hVne : V.Nonempty) (hVO : V ⊆ O) (hzero : ∀ z ∈ V, u z = 0) : ∀ z ∈ O, u z = 0 := by
  set Z := {z : ℂ | ∀ᶠ w in 𝓝 z, u w = 0} with hZ
  have hZo : IsOpen Z := isOpen_iff_mem_nhds.2 fun z hz => hz.eventually_nhds
  obtain ⟨v, hv⟩ := hVne
  have hvZ : v ∈ Z := Filter.eventually_of_mem (hV.mem_nhds hv) hzero
  have hsub : O ⊆ Z := by
    refine hOc.subset_of_closure_inter_subset hZo ⟨v, hVO hv, hvZ⟩ ?_
    rintro p ⟨hpcl, hpO⟩
    obtain ⟨δ, hδ, hδO⟩ := Metric.isOpen_iff.1 hO p hpO
    obtain ⟨q, hqB, hqZ⟩ := mem_closure_iff.1 hpcl (ball p (δ / 2)) isOpen_ball
      (mem_ball_self (by linarith))
    obtain ⟨ε, hε, hεq⟩ := Metric.eventually_nhds_iff_ball.1 hqZ
    have hqδ : ball q (δ / 2) ⊆ O := by
      refine Subset.trans (fun w hw => ?_) hδO
      rw [mem_ball] at hw hqB ⊢
      calc dist w p ≤ dist w q + dist q p := dist_triangle _ _ _
        _ < δ / 2 + δ / 2 := add_lt_add hw hqB
        _ = δ := by ring
    have hv' : IsHelmholtzOn k (fun z => u (q + z)) (ball 0 (δ / 2)) := by
      rw [← preimage_add_ball_self q]
      exact (hu.mono hqδ).comp_add q
    have hzero' := helmholtz_ball_eq_zero hk hε hv' (fun z hz => hεq _ (by
      simpa [dist_eq_norm] using hz))
    have hpq : p ∈ ball q (δ / 2) := by rw [mem_ball, dist_comm]; exact hqB
    refine Filter.eventually_of_mem (isOpen_ball.mem_nhds hpq) fun w hw => ?_
    have := hzero' (w - q) (by simpa [dist_eq_norm] using hw)
    simpa using this
  exact fun z hz => (hsub hz).self_of_nhds
