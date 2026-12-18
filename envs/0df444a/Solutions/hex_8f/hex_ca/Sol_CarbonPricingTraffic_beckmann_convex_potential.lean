-- Prove2me | solution 1 for CarbonPricingTraffic.beckmann_convex_potential
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:48:19.71275+00:00
-- url     : https://prove2.me/submissions/dd325333-1913-462d-9a02-b0e90a91b686

import Mathlib
import Definitions.hex_75.hex_07.Def_CarbonPricingTraffic_PiecewiseAffine
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials


namespace CarbonPricingTraffic.Beck

open PANetwork

variable {N : PANetwork}

theorem list_sum_eq_ite (l : List (Fin N.nE)) (hl : l.Nodup) (c : Fin N.nE → ℝ) :
    (l.map c).sum = ∑ e, if e ∈ l then c e else 0 := by
  classical
  rw [← List.sum_toFinset c hl, ← Finset.sum_filter]
  congr 1; ext e; simp

theorem piece_zero_of_nonpos (hN : N.WellFormed) (e : Fin N.nE) {z : ℝ} (hz : z ≤ 0) :
    N.piece e z = 0 := by
  classical
  apply Fin.ext
  simp only [PANetwork.piece, Fin.val_zero]
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro k _ hk; have := hN.2.2.1 e k; linarith

theorem travelCost_continuous (hN : N.WellFormed) (e : Fin N.nE) : Continuous (N.travelCost e) := by
  have h1 : ContinuousOn (N.travelCost e) (Set.Iic 0) := by
    have : ContinuousOn (fun z => N.slope e 0 * z + N.offset e 0) (Set.Iic 0) :=
      ((continuous_const.mul continuous_id).add continuous_const).continuousOn
    refine this.congr fun z hz => ?_
    simp only [PANetwork.travelCost, piece_zero_of_nonpos hN e (Set.mem_Iic.1 hz)]
  have h2 := hN.2.2.2.2.2.2.1 e
  have := h1.union_of_isClosed h2 isClosed_Iic isClosed_Ici
  rw [Set.Iic_union_Ici] at this
  exact continuousOn_univ.1 this

/-- The per-edge Beckmann integral `∫_0^u τ_e`. -/
noncomputable def F (N : PANetwork) (e : Fin N.nE) (u : ℝ) : ℝ := ∫ z in (0 : ℝ)..u, N.travelCost e z

theorem F_hasDerivAt (hN : N.WellFormed) (e : Fin N.nE) (u : ℝ) :
    HasDerivAt (F N e) (N.travelCost e u) u :=
  ((travelCost_continuous hN e).integral_hasStrictDerivAt 0 u).hasDerivAt

theorem F_convexOn (hN : N.WellFormed) (e : Fin N.nE) : ConvexOn ℝ (Set.Ici 0) (F N e) := by
  have hd : deriv (F N e) = N.travelCost e := funext fun u => (F_hasDerivAt hN e u).deriv
  refine MonotoneOn.convexOn_of_deriv (convex_Ici 0)
    (fun u _ => (F_hasDerivAt hN e u).continuousAt.continuousWithinAt)
    (fun u _ => (F_hasDerivAt hN e u).differentiableAt.differentiableWithinAt) ?_
  rw [hd, interior_Ici]
  exact (hN.2.2.2.2.2.2.2.1 e).monotoneOn.mono Set.Ioi_subset_Ici_self

/-- The edge load as a continuous linear map. -/
noncomputable def loadCLM (N : PANetwork) (e : Fin N.nE) :
    ((Σ i : Fin N.nI, N.SPath i) → ℝ) →L[ℝ] ℝ :=
  open Classical in
  ∑ ip : (Σ i : Fin N.nI, N.SPath i), if e ∈ ip.2.1 then ContinuousLinearMap.proj ip else 0

theorem loadCLM_apply (e : Fin N.nE) (x : N.PFlow) : loadCLM N e x = N.load x e := by
  classical
  simp only [loadCLM, ContinuousLinearMap.sum_apply, PANetwork.load]
  refine Finset.sum_congr rfl fun ip _ => ?_
  split_ifs <;> simp

/-- The Beckmann potential. -/
noncomputable def Phi (N : PANetwork) (x : N.PFlow) : ℝ := ∑ e, F N e (N.load x e)

theorem Phi_hasFDerivAt (hN : N.WellFormed) (x : N.PFlow) :
    HasFDerivAt (Phi N) (∑ e, N.travelCost e (N.load x e) • (loadCLM N e)) x := by
  have : Phi N = fun y => ∑ e, F N e (loadCLM N e y) := by
    funext y; simp only [Phi, loadCLM_apply]
  rw [this]
  refine HasFDerivAt.fun_sum (u := Finset.univ) (A := fun e y => F N e (loadCLM N e y))
    (A' := fun e => N.travelCost e (N.load x e) • loadCLM N e) fun e _ => ?_
  have h := (F_hasDerivAt hN e (loadCLM N e x)).comp_hasFDerivAt x (loadCLM N e).hasFDerivAt
  rw [loadCLM_apply] at h
  exact h

theorem uniqueDiffOn_orthant : UniqueDiffOn ℝ (Set.Ici (0 : (Σ i : Fin N.nI, N.SPath i) → ℝ)) := by
  refine uniqueDiffOn_convex (convex_Ici (0 : (Σ i : Fin N.nI, N.SPath i) → ℝ)) ⟨fun _ => 1, ?_⟩
  rw [mem_interior]
  refine ⟨Set.pi Set.univ (fun _ => Set.Ioi 0), fun y hy => ?_,
    isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioi), fun i _ => by simp⟩
  exact fun i => (hy i (Set.mem_univ i)).le

theorem load_single (dec : DecidableEq (Σ i : Fin N.nI, N.SPath i))
    (ip : Σ i : Fin N.nI, N.SPath i) (e : Fin N.nE) :
    N.load (@Pi.single _ (fun _ => ℝ) _ dec ip 1) e = if e ∈ ip.2.1 then 1 else 0 := by
  simp only [PANetwork.load]
  rw [Finset.sum_eq_single ip]
  · simp
  · intro b _ hb; simp [hb]
  · simp

theorem deriv_eval (x : N.PFlow) (a : Σ i : Fin N.nI, N.SPath i)
    (dec : DecidableEq (Σ i : Fin N.nI, N.SPath i)) :
    (∑ e, N.travelCost e (N.load x e) • loadCLM N e) (@Pi.single _ (fun _ => ℝ) _ dec a 1) =
      N.tau x a := by
  rw [ContinuousLinearMap.sum_apply, PANetwork.tau, list_sum_eq_ite _ a.2.2.1]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [ContinuousLinearMap.smul_apply, loadCLM_apply, load_single, smul_eq_mul]
  split_ifs <;> simp

open Classical in
theorem beckmann (hN : N.WellFormed) :
    IsConvexPotential (N.toInst hN).feasible (Phi N) N.tau := by
  classical
  refine ⟨⟨fun x _ => (Phi_hasFDerivAt hN x).differentiableAt.differentiableWithinAt,
    fun x hx a => ?_⟩, ?_⟩
  · have hx0 : x ∈ Set.Ici (0 : (Σ i : Fin N.nI, N.SPath i) → ℝ) := fun ip => hx.1 ip
    show (fderivWithin ℝ (Phi N) (Set.Ici (0 : (Σ i : Fin N.nI, N.SPath i) → ℝ)) x)
      (@Pi.single (Σ i : Fin N.nI, N.SPath i) (fun _ => ℝ) _
        (fun a b => Classical.propDecidable (a = b)) (a : Σ i : Fin N.nI, N.SPath i) 1) = N.tau x a
    rw [(Phi_hasFDerivAt hN x).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_orthant x hx0)]
    exact deriv_eval x a _
  · -- convexity
    have hcomp : ∀ e, ConvexOn ℝ (Set.Ici (0 : (Σ i : Fin N.nI, N.SPath i) → ℝ))
        (fun x => F N e (N.load x e)) := by
      intro e
      have h := (F_convexOn hN e).comp_linearMap (loadCLM N e).toLinearMap
      refine (h.subset (fun x hx => ?_) (convex_Ici 0)).congr fun x _ => ?_
      · show 0 ≤ loadCLM N e x
        rw [loadCLM_apply]
        exact Finset.sum_nonneg fun ip _ => by split_ifs; exacts [hx ip, le_rfl]
      · simp [loadCLM_apply]
    refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
    simp only [Phi, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun e _ => (hcomp e).2 hx hy ha hb hab

end CarbonPricingTraffic.Beck

open CarbonPricingTraffic in
theorem solution (N : PANetwork) (hN : N.WellFormed) :
    IsConvexPotential (N.toInst hN).feasible
      (fun x => ∑ e, ∫ z in (0 : ℝ)..(N.load x e), N.travelCost e z) N.tau :=
  Beck.beckmann hN
