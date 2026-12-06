-- Prove2me | solution 1 for LeblSCV.Hartogs.zero_set_not_compact
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T01:01:16.060779+00:00
-- url     : https://prove2.me/submissions/284301cb-b1a4-4f5a-bb4f-22c6c0696d6c

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic
open Set Filter Metric Topology

private lemma positive_near {P : ℝ → Prop} (h : ∀ᶠ t in 𝓝 (0 : ℝ), P t) : ∃ t, 0 < t ∧ P t := by
  have h' : ∀ᶠ t in 𝓝[>] (0 : ℝ), P t := h.filter_mono nhdsWithin_le_nhds
  exact (h'.and self_mem_nhdsWithin).exists.imp (fun _ h => ⟨h.2,h.1⟩)

private lemma shift_disc {f : ℝ → ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (zero : f 0 0 = 0) (border : ∀ z ∈ sphere (0 : ℂ) r, f 0 z ≠ 0)
    (ct : ∀ z ∈ closedBall (0 : ℂ) r, ContinuousAt (Function.uncurry f) (0,z))
    (diff : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < t → ∀ z ∈ closedBall (0 : ℂ) r, DifferentiableAt ℂ (f t) z ∧ f t z ≠ 0) : False := by
  have cen := ct 0 (mem_closedBall_self hr.le)
  have hcen : ContinuousAt (fun q : ℝ × ℂ => f q.1 0) (0,(0:ℂ)) := cen.comp_of_eq (continuous_fst.prodMk continuous_const).continuousAt rfl
  have unif : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ z ∈ sphere (0 : ℂ) r, ‖f t 0‖ < ‖f t z‖ := by
    apply (isCompact_sphere (0:ℂ) r).eventually_forall_of_forall_eventually
    intro z hz
    have cen' : ContinuousAt (fun q : ℝ × ℂ => f q.1 0) (0,z) := cen.comp_of_eq (continuous_fst.prodMk continuous_const).continuousAt rfl
    exact cen'.norm.eventually_lt (ct z (sphere_subset_closedBall hz)).norm (by simpa [zero] using norm_pos_iff.mpr (border z hz))
  obtain ⟨t,ht,dl,bd⟩ := positive_near (diff.and unif)
  have der (z) (hz : z ∈ closedBall (0:ℂ) r) := (dl ht z hz).1.inv (dl ht z hz).2
  have reg : DiffContOnCl ℂ (fun z => (f t z)⁻¹) (ball (0:ℂ) r) := ⟨fun z hz => (der z (ball_subset_closedBall hz)).differentiableWithinAt,fun z hz => (der z (closure_ball_subset_closedBall hz)).continuousAt.continuousWithinAt⟩
  obtain ⟨z,hz,hmax⟩ := Complex.exists_mem_frontier_isMaxOn_norm isBounded_ball (nonempty_ball.mpr hr) reg
  have le := hmax (subset_closure (mem_ball_self hr)); have h := bd z (frontier_ball_subset_sphere hz)
  change ‖(f t 0)⁻¹‖ ≤ ‖(f t z)⁻¹‖ at le
  simp only [norm_inv] at le
  exact (not_le_of_gt (inv_lt_inv₀ (norm_pos_iff.mpr (dl ht _ (sphere_subset_closedBall (frontier_ball_subset_sphere hz))).2) (norm_pos_iff.mpr (dl ht _ (mem_closedBall_self hr.le)).2) |>.mpr h)) le
theorem solution {n : ℕ} (hn : 2 ≤ n) {U : Set (Fin n → ℂ)} (hU : IsOpen U) (_hUc : IsConnected U) {f : (Fin n → ℂ) → ℂ} (hf : DifferentiableOn ℂ f U) (hne : {z | z ∈ U ∧ f z = 0}.Nonempty) : ¬ IsCompact {z | z ∈ U ∧ f z = 0} := by
  classical
  intro hc
  let Z := {z | z ∈ U ∧ f z = 0}
  let i : Fin n := ⟨0, by omega⟩; let j : Fin n := ⟨1, by omega⟩
  have ij : i ≠ j := by simp [i,j]
  let g (z : Fin n → ℂ) := (z i).re
  let h (z : Fin n → ℂ) := (z j).re
  have cg : Continuous g := Complex.continuous_re.comp (continuous_apply i)
  have ch : Continuous h := Complex.continuous_re.comp (continuous_apply j)
  obtain ⟨a,ha,ma⟩ := hc.exists_isMaxOn hne cg.continuousOn
  let S := Z ∩ g ⁻¹' {g a}
  have cs : IsCompact S := hc.inter_right (isClosed_singleton.preimage cg)
  obtain ⟨x,hx,mx⟩ := cs.exists_isMaxOn ⟨a,ha,rfl⟩ ch.continuousOn
  have xu := hx.1.1; have fx := hx.1.2; have gx : g x = g a := hx.2
  let L (t : ℝ) (z : ℂ) (k : Fin n) := x k + (if k = i then (t : ℂ) else 0) + (if k = j then z else 0)
  have base : L 0 0 = x := by ext k; simp [L]
  have coord (t : ℝ) (z : ℂ) : g (L t z) = g x + t ∧ h (L t z) = h x + z.re := by simp [g,h,L,ij,ij.symm]
  have cL : Continuous (Function.uncurry L) := by
    apply continuous_pi; intro k; change Continuous (fun q : ℝ × ℂ => x k + (if k=i then (q.1:ℂ) else 0) + (if k=j then q.2 else 0)); split_ifs <;> fun_prop
  have dL (t : ℝ) : Differentiable ℂ (L t) := by
    apply differentiable_pi.mpr; intro k; change Differentiable ℂ (fun z : ℂ => x k + (if k=i then (t:ℂ) else 0) + (if k=j then z else 0)); split_ifs <;> fun_prop
  let W := L 0 ⁻¹' U
  have ow : IsOpen W := hU.preimage (dL 0).continuous
  have zw : (0:ℂ) ∈ W := by simpa [W,base] using xu
  have an : AnalyticAt ℂ (fun z => f (L 0 z)) 0 := (hf.comp (dL 0).differentiableOn (mapsTo_preimage _ _)).analyticOnNhd ow 0 zw
  have nz := an.eventually_eq_zero_or_eventually_ne_zero.resolve_left (by
    intro vanish
    have zz : ∀ᶠ u : ℂ in 𝓝 0, L 0 u ∈ U ∧ f (L 0 u) = 0 := by filter_upwards [ow.mem_nhds zw,vanish] with u hu hfu; exact ⟨hu,hfu⟩
    have cast0 : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝 0) (𝓝 0) := by simpa only [Complex.ofReal_zero] using (Complex.continuous_ofReal.continuousAt (x := (0:ℝ))).tendsto
    obtain ⟨t,ht,ut,ft⟩ := positive_near (cast0.eventually zz)
    have member : L 0 (t:ℂ) ∈ S := ⟨⟨ut,ft⟩,by change g _ = g a; rw [(coord ..).1,add_zero,gx]⟩
    have le := mx member; change h (L 0 (t:ℂ)) ≤ h x at le; rw [(coord ..).2,Complex.ofReal_re] at le; linarith)
  obtain ⟨T,ht,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp nz
  obtain ⟨r,hr,br⟩ := Metric.mem_nhds_iff.mp (inter_mem ht (ow.mem_nhds zw))
  let s := r/2
  have hs : 0 < s := by dsimp [s]; positivity
  have half : s < r := by dsimp [s]; linarith
  have small {z : ℂ} (hz : z ∈ closedBall 0 s) := br (show z ∈ ball 0 r from lt_of_le_of_lt (mem_closedBall.mp hz) half)
  have dom : ∀ᶠ t in 𝓝 (0:ℝ), ∀ z ∈ closedBall (0:ℂ) s, L t z ∈ U := by
    apply (isCompact_closedBall (0:ℂ) s).eventually_forall_of_forall_eventually
    intro z hz; exact cL.continuousAt (hU.mem_nhds (small hz).2)
  apply shift_disc (f := fun t z => f (L t z)) hs (by simpa [base] using fx) ?_ ?_ ?_
  · intro z hz; apply hsub; refine ⟨(small (sphere_subset_closedBall hz)).1,?_⟩; intro eq; change z = 0 at eq; subst z; exact hs.ne' (by simpa [mem_sphere] using hz.symm)
  · intro z hz; change ContinuousAt (f ∘ Function.uncurry L) (0,z); exact (hf.continuousOn.continuousAt (hU.mem_nhds (small hz).2)).comp (x := (0,z)) cL.continuousAt
  · filter_upwards [dom] with t dt; intro pos z hz; have hu := dt z hz
    refine ⟨(hf.differentiableAt (hU.mem_nhds hu)).comp z (dL t z),?_⟩
    intro eq; have le := ma (show L t z ∈ Z from ⟨hu,eq⟩); change g (L t z) ≤ g a at le; rw [(coord ..).1,gx] at le; linarith
