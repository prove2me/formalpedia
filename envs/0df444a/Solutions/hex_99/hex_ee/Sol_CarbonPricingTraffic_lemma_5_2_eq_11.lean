-- Prove2me | solution 1 for CarbonPricingTraffic.lemma_5_2_eq_11
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:02:16.424241+00:00
-- url     : https://prove2.me/submissions/2672bf59-398c-4d82-a384-b5da2c152c22

import Mathlib
import Definitions.hex_9b.hex_21.Def_CarbonPricingTraffic_SegmentQP
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials


namespace CarbonPricingTraffic.L53

open PANetwork

variable {N : PANetwork}

/-- The active part at load `z`, characterised by the breakpoints around `z`. -/
theorem piece_eq (hN : N.WellFormed) (e : Fin N.nE) (m : Fin (N.K + 1)) (z : ℝ)
    (hlo : ∀ k : Fin N.K, k.val + 1 = m.val → N.bp e k ≤ z)
    (hhi : ∀ k : Fin N.K, k.val = m.val → z < N.bp e k) : N.piece e z = m := by
  classical
  have hmono : StrictMono (N.bp e) := hN.2.2.2.1 e
  apply Fin.ext
  simp only [PANetwork.piece]
  have hfil : (Finset.univ.filter fun k : Fin N.K => N.bp e k ≤ z) =
      Finset.univ.filter fun k : Fin N.K => k.val < m.val := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hk; by_contra hlt; push Not at hlt
      have hmK : m.val < N.K := lt_of_le_of_lt hlt k.2
      have := hhi ⟨m.val, hmK⟩ rfl
      have hle : N.bp e ⟨m.val, hmK⟩ ≤ N.bp e k := hmono.monotone (Fin.mk_le_mk.2 hlt |>.trans (le_of_eq rfl))
      linarith
    · intro hk
      have hm1 : m.val - 1 < N.K := by omega
      have := hlo ⟨m.val - 1, hm1⟩ (by simp; omega)
      exact (hmono.monotone (show k ≤ ⟨m.val - 1, hm1⟩ from Fin.mk_le_mk.2 (by omega) |>.trans le_rfl)).trans this
  rw [hfil, Fin.card_filter_val_lt]
  exact min_eq_right (by omega)

/-- `piece e z` satisfies the breakpoint bounds. -/
theorem piece_bounds (hN : N.WellFormed) (e : Fin N.nE) (z : ℝ) :
    (∀ k : Fin N.K, k.val + 1 = (N.piece e z).val → N.bp e k ≤ z) ∧
    (∀ k : Fin N.K, k.val = (N.piece e z).val → z < N.bp e k) := by
  classical
  have hmono : StrictMono (N.bp e) := hN.2.2.2.1 e
  constructor
  · intro k hk; by_contra hlt; push Not at hlt
    have hsub : (Finset.univ.filter fun k' : Fin N.K => N.bp e k' ≤ z) ⊆
        Finset.univ.filter fun k' : Fin N.K => k'.val < k.val := by
      intro k' hk'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk' ⊢
      by_contra hge; push Not at hge
      have := hmono.monotone (Fin.mk_le_mk.2 hge : k ≤ k'); linarith
    have := Finset.card_le_card hsub
    rw [Fin.card_filter_val_lt] at this
    simp only [PANetwork.piece] at hk
    omega
  · intro k hk; by_contra hlt; push Not at hlt
    have hsub : (Finset.univ.filter fun k' : Fin N.K => k'.val < k.val + 1) ⊆
        Finset.univ.filter fun k' : Fin N.K => N.bp e k' ≤ z := by
      intro k' hk'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk' ⊢
      exact (hmono.monotone (Fin.mk_le_mk.2 (by omega) : k' ≤ k)).trans hlt
    have := Finset.card_le_card hsub
    rw [Fin.card_filter_val_lt] at this
    simp only [PANetwork.piece] at hk
    have := k.2
    omega

/-- On the closed part `[σ_{e,m}, σ_{e,m+1}]`, the travel time is the affine part `m`
(continuity at the right breakpoint). -/
theorem travelCost_on_part (hN : N.WellFormed) (e : Fin N.nE) (m : Fin (N.K + 1)) (z : ℝ)
    (hz : 0 ≤ z) (hlo : ∀ k : Fin N.K, k.val + 1 = m.val → N.bp e k ≤ z)
    (hhi : ∀ k : Fin N.K, k.val = m.val → z ≤ N.bp e k) :
    N.travelCost e z = N.slope e m * z + N.offset e m := by
  have hmono : StrictMono (N.bp e) := hN.2.2.2.1 e
  by_cases hlt : ∀ k : Fin N.K, k.val = m.val → z < N.bp e k
  · simp only [PANetwork.travelCost, piece_eq hN e m z hlo hlt]
  push Not at hlt
  obtain ⟨k, hkm, hk⟩ := hlt
  have hzs : z = N.bp e k := le_antisymm (hhi k hkm) hk
  -- a left neighbourhood of `σ = z` on which the active part is `m`
  obtain ⟨a, ha0, haz, hpiece⟩ : ∃ a : ℝ, 0 ≤ a ∧ a < z ∧
      ∀ y ∈ Set.Ico a z, N.piece e y = m := by
    by_cases hm0 : m.val = 0
    · refine ⟨0, le_refl _, hzs ▸ hN.2.2.1 e k, fun y hy => piece_eq hN e m y
        (fun k' hk' => by omega) (fun k' hk' => ?_)⟩
      have : k' = k := Fin.ext (by omega)
      subst this; rw [← hzs]; exact hy.2
    · have hm1 : m.val - 1 < N.K := by omega
      refine ⟨N.bp e ⟨m.val - 1, hm1⟩, (hN.2.2.1 e _).le,
        hzs ▸ hmono (Fin.mk_lt_mk.2 (by omega)), fun y hy => piece_eq hN e m y
        (fun k' hk' => ?_) (fun k' hk' => ?_)⟩
      · have : k' = ⟨m.val - 1, hm1⟩ := Fin.ext (by simp; omega)
        subst this; exact hy.1
      · have : k' = k := Fin.ext (by omega)
        subst this; rw [← hzs]; exact hy.2
  have hcont : ContinuousWithinAt (N.travelCost e) (Set.Ico a z) z :=
    ((hN.2.2.2.2.2.2.1 e) z hz).mono (fun y hy => ha0.trans hy.1)
  have hcl : z ∈ closure (Set.Ico a z) := by rw [closure_Ico haz.ne]; exact ⟨haz.le, le_rfl⟩
  have : (nhdsWithin z (Set.Ico a z)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  have h1 : Filter.Tendsto (fun y => N.slope e m * y + N.offset e m) (nhdsWithin z (Set.Ico a z))
      (nhds (N.travelCost e z)) := by
    refine hcont.tendsto.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    simp only [PANetwork.travelCost, hpiece y hy]
  have h2 : Filter.Tendsto (fun y => N.slope e m * y + N.offset e m) (nhdsWithin z (Set.Ico a z))
      (nhds (N.slope e m * z + N.offset e m)) :=
    ((continuous_const.mul continuous_id).add continuous_const).continuousWithinAt.tendsto
  exact tendsto_nhds_unique h1 h2

end CarbonPricingTraffic.L53

namespace CarbonPricingTraffic.QP

open PANetwork

variable {N : PANetwork}

theorem sigma_zero (e : Fin N.nE) : N.sigma e 0 = 0 := by simp [PANetwork.sigma]

theorem sigma_succ (e : Fin N.nE) (k : Fin N.K) : N.sigma e k.succ = N.bp e k := by
  simp [PANetwork.sigma]

theorem sigma_nonneg (hN : N.WellFormed) (e : Fin N.nE) (k : Fin (N.K + 1)) :
    0 ≤ N.sigma e k := by
  unfold PANetwork.sigma; split_ifs
  · exact le_refl _
  · exact (hN.2.2.1 e _).le

theorem sigma_strictMono (hN : N.WellFormed) (e : Fin N.nE) : StrictMono (N.sigma e) := by
  intro k l hkl
  have hl : l.val ≠ 0 := by have := Fin.lt_def.1 hkl; omega
  unfold PANetwork.sigma
  rw [dif_neg hl]
  split_ifs with hk
  · exact hN.2.2.1 e _
  · exact hN.2.2.2.1 e (Fin.mk_lt_mk.2 (by have := Fin.lt_def.1 hkl; omega))

/-- On segment `k`, the marginal segment cost is the edge cost at `σ_{e,k} + y`. -/
theorem seg_marginal (hN : N.WellFormed) (t : ℝ) (e : Fin N.nE) (k : Fin (N.K + 1)) (y : ℝ)
    (hy : 0 ≤ y) (hcap : ∀ j : Fin N.K, j.val = k.val → y ≤ N.segCap e j) :
    N.slope e k * y + N.edgeCost e t (N.sigma e k) = N.edgeCost e t (N.sigma e k + y) := by
  have hlo : ∀ z, N.sigma e k ≤ z → ∀ j : Fin N.K, j.val + 1 = k.val → N.bp e j ≤ z := by
    intro z hz j hj
    have : N.sigma e k = N.bp e j := by
      unfold PANetwork.sigma; rw [dif_neg (by omega)]; congr 1; ext; simp; omega
    linarith
  have hhi : ∀ z, z ≤ N.sigma e k + y → ∀ j : Fin N.K, j.val = k.val → z ≤ N.bp e j := by
    intro z hz j hj
    have h1 := hcap j hj
    have h2 : N.segCap e j = N.bp e j - N.sigma e k := by
      simp only [PANetwork.segCap, sigma_succ]
      congr 2; ext; simp [hj]
    linarith
  have hs0 := sigma_nonneg hN e k
  have e1 := L53.travelCost_on_part hN e k (N.sigma e k) hs0 (hlo _ le_rfl) (hhi _ (by linarith))
  have e2 := L53.travelCost_on_part hN e k (N.sigma e k + y) (by linarith) (hlo _ (by linarith))
    (hhi _ le_rfl)
  simp only [PANetwork.edgeCost, e1, e2]; ring

theorem segCost_diff (t : ℝ) (e : Fin N.nE) (k : Fin (N.K + 1)) (y h : ℝ) :
    N.segCost t e k (y + h) - N.segCost t e k y =
      h * (N.slope e k * y + N.edgeCost e t (N.sigma e k)) + N.slope e k / 2 * h ^ 2 := by
  simp only [PANetwork.segCost]; ring

/-- A short step along a direction of negative slope decreases a quadratic. -/
theorem small_step (D A s : ℝ) (hD : D < 0) (hA : 0 ≤ A) (hs : 0 < s) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ s ∧ δ * D + δ ^ 2 * A < 0 := by
  refine ⟨min s (-D / (A + 1)), lt_min hs (div_pos (by linarith) (by linarith)), min_le_left _ _, ?_⟩
  set δ := min s (-D / (A + 1))
  have hδ0 : 0 < δ := lt_min hs (div_pos (by linarith) (by linarith))
  have hδ1 : δ ≤ -D / (A + 1) := min_le_right _ _
  have hδ2 : δ * (A + 1) ≤ -D := by rwa [le_div_iff₀ (by linarith)] at hδ1
  nlinarith

/-- Telescoping: full segments below `k` carry exactly `σ_{e,k}`. -/
theorem sum_caps (e : Fin N.nE) (k : Fin (N.K + 1)) :
    ∑ j : Fin N.K, (if j.val < k.val then N.segCap e j else 0) = N.sigma e k := by
  let σ' : ℕ → ℝ := fun n => if h : n < N.K + 1 then N.sigma e ⟨n, h⟩ else 0
  have hcap : ∀ j : Fin N.K, N.segCap e j = σ' (j.val + 1) - σ' j.val := by
    intro j
    simp only [PANetwork.segCap, σ', dif_pos (show j.val + 1 < N.K + 1 by omega),
      dif_pos (show j.val < N.K + 1 by omega)]
    rfl
  have hsum : ∑ j : Fin N.K, (if j.val < k.val then N.segCap e j else 0) =
      ∑ n ∈ Finset.range k.val, (σ' (n + 1) - σ' n) := by
    rw [Finset.sum_fin_eq_sum_range]
    rw [← Finset.sum_range_add_sum_Ico _ (show k.val ≤ N.K by omega)]
    rw [Finset.sum_eq_zero (s := Finset.Ico k.val N.K) (fun n hn => by
      rw [Finset.mem_Ico] at hn; simp [show n < N.K by omega, show ¬ n < k.val by omega]), add_zero]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_range] at hn
    simp [show n < N.K by omega, hn, hcap]
  rw [hsum, Finset.sum_range_sub]
  simp only [σ', dif_pos k.2, dif_pos (show 0 < N.K + 1 by omega)]
  rw [show (⟨0, _⟩ : Fin (N.K + 1)) = 0 from rfl, sigma_zero, sub_zero]

end CarbonPricingTraffic.QP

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

namespace CarbonPricingTraffic.Eq11

open PANetwork CarbonPricingTraffic.QP

variable {N : PANetwork}

theorem edgeCost_continuous (hN : N.WellFormed) (e : Fin N.nE) (t : ℝ) :
    Continuous (N.edgeCost e t) :=
  (Beck.travelCost_continuous hN e).add continuous_const

/-- (i) On a segment, `q_{e,k}(y) = ∫_{σ_k}^{σ_k + y} c^λ_e`. -/
theorem segCost_eq_int (hN : N.WellFormed) (t : ℝ) (e : Fin N.nE) (k : Fin (N.K + 1)) (y : ℝ)
    (hy : 0 ≤ y) (hcap : ∀ j : Fin N.K, j.val = k.val → y ≤ N.segCap e j) :
    N.segCost t e k y = ∫ z in (N.sigma e k)..(N.sigma e k + y), N.edgeCost e t z := by
  have hlo : ∀ z, N.sigma e k ≤ z → ∀ j : Fin N.K, j.val + 1 = k.val → N.bp e j ≤ z := by
    intro z hz j hj
    have : N.sigma e k = N.bp e j := by
      unfold PANetwork.sigma; rw [dif_neg (by omega)]; congr 1; ext; simp; omega
    linarith
  have hhi : ∀ z, z ≤ N.sigma e k + y → ∀ j : Fin N.K, j.val = k.val → z ≤ N.bp e j := by
    intro z hz j hj
    have h1 := hcap j hj
    have h2 : N.segCap e j = N.bp e j - N.sigma e k := by
      simp only [PANetwork.segCap, sigma_succ]
      congr 2; ext; simp [hj]
    linarith
  have hs0 := sigma_nonneg hN e k
  have heq : Set.EqOn (N.edgeCost e t)
      (fun z => N.slope e k * z + (N.offset e k + N.ext e * t))
      (Set.uIcc (N.sigma e k) (N.sigma e k + y)) := by
    intro z hz
    rw [Set.uIcc_of_le (by linarith)] at hz
    simp only [PANetwork.edgeCost,
      L53.travelCost_on_part hN e k z (by linarith [hz.1]) (hlo z hz.1) (hhi z hz.2)]
    ring
  rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_add
    (f := fun x => N.slope e k * x) (g := fun _ => N.offset e k + N.ext e * t)
    ((continuous_const.mul continuous_id).intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const_mul, integral_id,
    intervalIntegral.integral_const, smul_eq_mul]
  have e1 := L53.travelCost_on_part hN e k (N.sigma e k) hs0 (hlo _ le_rfl) (hhi _ (by linarith))
  simp only [PANetwork.segCost, PANetwork.edgeCost, e1]
  ring

/-- (ii) Increments of `∫ c` over intervals of equal length grow with the position. -/
theorem incr_mono (hN : N.WellFormed) (t : ℝ) (e : Fin N.nE) {s σ y : ℝ} (hs : 0 ≤ s)
    (hsσ : s ≤ σ) (hy : 0 ≤ y) :
    ∫ z in s..s + y, N.edgeCost e t z ≤ ∫ z in σ..σ + y, N.edgeCost e t z := by
  have hc := edgeCost_continuous hN e t
  have h1 : ∀ a : ℝ, ∫ z in a..a + y, N.edgeCost e t z = ∫ w in (0 : ℝ)..y, N.edgeCost e t (a + w) := by
    intro a; rw [intervalIntegral.integral_comp_add_left]; simp
  rw [h1, h1]
  refine intervalIntegral.integral_mono_on hy
    ((hc.comp (continuous_const.add continuous_id)).intervalIntegrable _ _)
    ((hc.comp (continuous_const.add continuous_id)).intervalIntegrable _ _) fun w hw => ?_
  simp only [PANetwork.edgeCost]
  have := (hN.2.2.2.2.2.2.2.1 e).monotoneOn (Set.mem_Ici.2 (by linarith [hw.1] : 0 ≤ s + w))
    (Set.mem_Ici.2 (by linarith [hw.1] : 0 ≤ σ + w)) (by linarith : s + w ≤ σ + w)
  linarith

theorem int_sub (hN : N.WellFormed) (t : ℝ) (e : Fin N.nE) (a b : ℝ) :
    (∫ z in (0 : ℝ)..b, N.edgeCost e t z) - ∫ z in (0 : ℝ)..a, N.edgeCost e t z =
      ∫ z in a..b, N.edgeCost e t z := by
  have hc := edgeCost_continuous hN e t
  exact intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)

/-- `σ'` on naturals. -/
noncomputable def sig (N : PANetwork) (e : Fin N.nE) (n : ℕ) : ℝ :=
  if h : n < N.K + 1 then N.sigma e ⟨n, h⟩ else 0

/-- Segment loads on naturals. -/
noncomputable def Yn (N : PANetwork) (y : Fin (N.K + 1) → ℝ) (n : ℕ) : ℝ :=
  if h : n < N.K + 1 then y ⟨n, h⟩ else 0

theorem sum_Yn (y : Fin (N.K + 1) → ℝ) : ∑ n ∈ Finset.range (N.K + 1), Yn N y n = ∑ k, y k := by
  rw [← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun k _ => by simp [Yn, k.2]

theorem segCap_sig (e : Fin N.nE) (j : Fin N.K) :
    N.segCap e j = sig N e (j.val + 1) - sig N e j.val := by
  simp only [PANetwork.segCap, sig, dif_pos (show j.val + 1 < N.K + 1 by omega),
    dif_pos (show j.val < N.K + 1 by omega)]
  rfl

/-- Prefix sums are dominated by the breakpoints. -/
theorem prefix_le (e : Fin N.nE) (y : Fin (N.K + 1) → ℝ)
    (hcap : ∀ k : Fin N.K, y k.castSucc ≤ N.segCap e k) (n : ℕ) (hn : n ≤ N.K) :
    ∑ m ∈ Finset.range n, Yn N y m ≤ sig N e n := by
  have h0 : sig N e 0 = 0 := by simp [sig, sigma_zero]
  calc ∑ m ∈ Finset.range n, Yn N y m ≤ ∑ m ∈ Finset.range n, (sig N e (m + 1) - sig N e m) := by
        refine Finset.sum_le_sum fun m hm => ?_
        rw [Finset.mem_range] at hm
        have := hcap ⟨m, by omega⟩
        rw [segCap_sig] at this
        simpa [Yn, show m < N.K + 1 by omega] using this
    _ = sig N e n := by rw [Finset.sum_range_sub, h0, sub_zero]

/-- The lower bound in (11). -/
theorem lower (hN : N.WellFormed) (t : ℝ) (e : Fin N.nE) (y : Fin (N.K + 1) → ℝ)
    (hnn : ∀ k, 0 ≤ y k) (hcap : ∀ k : Fin N.K, y k.castSucc ≤ N.segCap e k) :
    ∫ z in (0 : ℝ)..(∑ k, y k), N.edgeCost e t z ≤ ∑ k, N.segCost t e k (y k) := by
  set G : ℝ → ℝ := fun z => ∫ w in (0 : ℝ)..z, N.edgeCost e t w
  set S : ℕ → ℝ := fun n => ∑ m ∈ Finset.range n, Yn N y m
  let T : ℕ → ℝ := fun n => if h : n < N.K + 1 then N.segCost t e ⟨n, h⟩ (y ⟨n, h⟩) else 0
  have hT : ∑ k, N.segCost t e k (y k) = ∑ n ∈ Finset.range (N.K + 1), T n := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun k _ => by simp only [T, dif_pos k.2, Fin.eta]
  have hS0 : ∀ n, 0 ≤ S n := fun n => Finset.sum_nonneg fun m _ => by
    simp only [Yn]; split_ifs; exacts [hnn _, le_rfl]
  have htel : ∑ n ∈ Finset.range (N.K + 1), (G (S (n + 1)) - G (S n)) = G (∑ k, y k) := by
    rw [Finset.sum_range_sub (fun n => G (S n))]
    simp only [S, Finset.range_zero, Finset.sum_empty, sum_Yn, G, intervalIntegral.integral_same,
      sub_zero]
  show G (∑ k, y k) ≤ _
  rw [hT, ← htel]
  refine Finset.sum_le_sum fun n hn => ?_
  rw [Finset.mem_range] at hn
  have hY : Yn N y n = y ⟨n, hn⟩ := by simp [Yn, hn]
  have hSs : S (n + 1) = S n + y ⟨n, hn⟩ := by
    simp only [S, Finset.sum_range_succ, hY]
  simp only [T, dif_pos hn]
  rw [hSs, int_sub hN t e, segCost_eq_int hN t e ⟨n, hn⟩ _ (hnn _) (fun j hj => by
    have := hcap j
    have hjc : j.castSucc = ⟨n, hn⟩ := Fin.ext hj
    rwa [hjc] at this)]
  have hsig : S n ≤ N.sigma e ⟨n, hn⟩ := by
    have := prefix_le e y hcap n (by omega)
    simpa [sig, hn] using this
  exact incr_mono hN t e (hS0 n) hsig (hnn _)

end CarbonPricingTraffic.Eq11

namespace CarbonPricingTraffic.Eq11

open PANetwork CarbonPricingTraffic.QP

variable {N : PANetwork}

theorem segCap_pos (hN : N.WellFormed) (e : Fin N.nE) (k : Fin N.K) : 0 < N.segCap e k := by
  unfold PANetwork.segCap
  have := QP.sigma_strictMono hN e (Fin.castSucc_lt_succ (i := k))
  linarith

/-- The in-order splitting of a load `x` into segments. -/
noncomputable def ystar (N : PANetwork) (e : Fin N.nE) (x : ℝ) (k : Fin (N.K + 1)) : ℝ :=
  if h : k.val < N.K then min (max (x - N.sigma e k) 0) (N.segCap e ⟨k.val, h⟩)
  else max (x - N.sigma e k) 0

theorem ystar_nonneg (hN : N.WellFormed) (e : Fin N.nE) (x : ℝ) (k : Fin (N.K + 1)) :
    0 ≤ ystar N e x k := by
  unfold ystar; split_ifs with h
  · exact le_min (le_max_right _ _) (segCap_pos hN e _).le
  · exact le_max_right _ _

theorem ystar_cap (e : Fin N.nE) (x : ℝ) (j : Fin N.K) :
    ystar N e x j.castSucc ≤ N.segCap e j := by
  unfold ystar
  rw [dif_pos (show j.castSucc.val < N.K from j.isLt)]
  exact min_le_right _ _

theorem sig_lt (hN : N.WellFormed) (e : Fin N.nE) (n : ℕ) (hn : n < N.K) :
    sig N e n < sig N e (n + 1) := by
  simp only [sig, dif_pos (show n < N.K + 1 by omega), dif_pos (show n + 1 < N.K + 1 by omega)]
  exact QP.sigma_strictMono hN e (Fin.mk_lt_mk.2 (Nat.lt_succ_self n))

theorem prefix_eq (hN : N.WellFormed) (e : Fin N.nE) {x : ℝ} (hx : 0 ≤ x) (n : ℕ) (hn : n ≤ N.K) :
    ∑ m ∈ Finset.range n, Yn N (ystar N e x) m = min x (sig N e n) := by
  induction n with
  | zero => simp [sig, sigma_zero, hx]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih (by omega)]
    have hlt := sig_lt hN e n (by omega)
    have hY : Yn N (ystar N e x) n = min (max (x - sig N e n) 0) (sig N e (n + 1) - sig N e n) := by
      simp only [Yn, dif_pos (show n < N.K + 1 by omega), ystar, dif_pos (show n < N.K by omega)]
      rw [segCap_sig]
      simp [sig, show n < N.K + 1 by omega]
    rw [hY]
    rcases le_or_gt x (sig N e n) with h1 | h1
    · rw [min_eq_left h1, max_eq_right (by linarith), min_eq_left (by linarith),
        min_eq_left (by linarith)]; ring
    · rw [min_eq_right h1.le, max_eq_left (by linarith)]
      rcases le_or_gt x (sig N e (n + 1)) with h2 | h2
      · rw [min_eq_left (by linarith), min_eq_left h2]; ring
      · rw [min_eq_right (by linarith), min_eq_right h2.le]; ring

theorem sum_ystar (hN : N.WellFormed) (e : Fin N.nE) {x : ℝ} (hx : 0 ≤ x) :
    ∑ k, ystar N e x k = x := by
  rw [← sum_Yn, Finset.sum_range_succ, prefix_eq hN e hx N.K le_rfl]
  simp only [Yn, dif_pos (Nat.lt_succ_self N.K), ystar, dif_neg (lt_irrefl N.K), sig]
  have : (⟨N.K, Nat.lt_succ_self N.K⟩ : Fin (N.K + 1)) = Fin.last N.K := rfl
  rw [this]
  rcases le_or_gt x (N.sigma e (Fin.last N.K)) with h | h
  · rw [min_eq_left h, max_eq_right (by linarith)]; ring
  · rw [min_eq_right h.le, max_eq_left (by linarith)]; ring

theorem value_ystar (hN : N.WellFormed) (t : ℝ) (e : Fin N.nE) {x : ℝ} (hx : 0 ≤ x) :
    ∑ k, N.segCost t e k (ystar N e x k) = ∫ z in (0 : ℝ)..x, N.edgeCost e t z := by
  set y := ystar N e x
  set G : ℝ → ℝ := fun z => ∫ w in (0 : ℝ)..z, N.edgeCost e t w
  set S : ℕ → ℝ := fun n => ∑ m ∈ Finset.range n, Yn N y m
  let T : ℕ → ℝ := fun n => if h : n < N.K + 1 then N.segCost t e ⟨n, h⟩ (y ⟨n, h⟩) else 0
  have hT : ∑ k, N.segCost t e k (y k) = ∑ n ∈ Finset.range (N.K + 1), T n := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun k _ => by simp only [T, dif_pos k.2, Fin.eta]
  have htel : ∑ n ∈ Finset.range (N.K + 1), (G (S (n + 1)) - G (S n)) = G x := by
    rw [Finset.sum_range_sub (fun n => G (S n))]
    simp only [S, Finset.range_zero, Finset.sum_empty, sum_Yn, G, intervalIntegral.integral_same,
      sub_zero, y, sum_ystar hN e hx]
  show _ = G x
  rw [hT, ← htel]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Finset.mem_range] at hn
  have hY : Yn N y n = y ⟨n, hn⟩ := by simp [Yn, hn]
  have hSs : S (n + 1) = S n + y ⟨n, hn⟩ := by
    simp only [S, Finset.sum_range_succ, hY]
  simp only [T, dif_pos hn]
  rw [hSs, int_sub hN t e, segCost_eq_int hN t e ⟨n, hn⟩ _ (ystar_nonneg hN e x _) (fun j hj => by
    have := ystar_cap (N := N) e x j
    have hjc : j.castSucc = ⟨n, hn⟩ := Fin.ext hj
    rwa [hjc] at this)]
  rcases (ystar_nonneg hN e x ⟨n, hn⟩).eq_or_lt with h0 | hpos
  · have h0' : y ⟨n, hn⟩ = 0 := h0.symm
    rw [h0']; rw [← h0]; simp
  · -- a positive segment load forces all earlier segments to be full
    have hxσ : N.sigma e ⟨n, hn⟩ < x := by
      by_contra hle
      push Not at hle
      have : y ⟨n, hn⟩ = 0 := by
        simp only [y, ystar]
        split_ifs
        · rw [max_eq_right (by linarith)]; exact min_eq_left (segCap_pos hN e _).le
        · exact max_eq_right (by linarith)
      linarith
    have hSn : S n = N.sigma e ⟨n, hn⟩ := by
      simp only [S, y]
      rw [prefix_eq hN e hx n (by omega)]
      simp only [sig, dif_pos hn]
      exact min_eq_right hxσ.le
    rw [hSn]

/-- Equation (11) of the proof of Lemma 5.2. -/
theorem eq_11 (hN : N.WellFormed) (t : ℝ) (e : Fin N.nE) (x : ℝ) (hx : 0 ≤ x) :
    IsLeast {v : ℝ | ∃ y : Fin (N.K + 1) → ℝ, ∑ k, y k = x ∧ (∀ k, 0 ≤ y k) ∧
        (∀ k : Fin N.K, y k.castSucc ≤ N.segCap e k) ∧ v = ∑ k, N.segCost t e k (y k)}
      (∫ z in (0 : ℝ)..x, N.edgeCost e t z) := by
  refine ⟨⟨ystar N e x, sum_ystar hN e hx, ystar_nonneg hN e x, ystar_cap e x,
    (value_ystar hN t e hx).symm⟩, ?_⟩
  rintro v ⟨y, hsum, hnn, hcap, rfl⟩
  have := lower hN t e y hnn hcap
  rwa [hsum] at this

end CarbonPricingTraffic.Eq11

open CarbonPricingTraffic in
theorem solution (N : PANetwork) (hN : N.WellFormed) (t : ℝ) (ht : 0 ≤ t) (e : Fin N.nE)
    (x : ℝ) (hx : 0 ≤ x) :
    IsLeast {v : ℝ | ∃ y : Fin (N.K + 1) → ℝ, ∑ k, y k = x ∧ (∀ k, 0 ≤ y k) ∧
        (∀ k : Fin N.K, y k.castSucc ≤ N.segCap e k) ∧ v = ∑ k, N.segCost t e k (y k)}
      (∫ z in (0 : ℝ)..x, N.edgeCost e t z) :=
  Eq11.eq_11 hN t e x hx
