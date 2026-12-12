-- Prove2me | solution 1 for FiniteEnergyPlane.exists_xiStructure_parameter_family
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T11:08:59.424996+00:00
-- url     : https://prove2.me/submissions/6c224ab1-a2e7-4de3-a56c-f06cd8593c2b

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

open FiniteEnergyPlane Filter Function Metric Set Topology
open scoped ContDiff ENNReal

noncomputable section

namespace XiFamily

private abbrev E := V 1
private abbrev End := E →L[ℝ] E

private theorem ray_deriv (H : E → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (u : E) {r : ℝ} (hr : 0 < r) (he : H (r • u) = 1) :
    ∃ d > 0, HasDerivAt (fun s : ℝ => H (s • u)) d r := by
  have h := hH.2.2 _ he
  rw [map_smul, smul_eq_mul] at h
  have hd : HasDerivAt (fun s : ℝ => s • u) u r := by
    simpa using (hasDerivAt_id r).smul_const u
  exact ⟨_, (mul_pos_iff_of_pos_left hr).1 h,
    (hH.1.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r hd⟩

private theorem ray_bracket (H : E → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (u : E) (hu : u ≠ 0) : ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ H (a • u) < 1 ∧ 1 < H (b • u) := by
  obtain ⟨r, ⟨hr, he⟩, _⟩ := hH.2.1 u hu
  obtain ⟨d, hd, hderiv⟩ := ray_deriv H hH u hr he
  obtain ⟨hl, hh⟩ := hasDerivAt_iff_tendsto_slope_left_right.1 hderiv
  have hlpos := hl.eventually (eventually_gt_nhds hd)
  have hhpos := hh.eventually (eventually_gt_nhds hd)
  have hpos : ∀ᶠ t in 𝓝[<] r, 0 < t :=
    (eventually_gt_nhds hr).filter_mono nhdsWithin_le_nhds
  obtain ⟨a, ha, has, hal⟩ := (hpos.and (hlpos.and self_mem_nhdsWithin)).exists
  obtain ⟨b, hbs, hbr⟩ := (hhpos.and self_mem_nhdsWithin).exists
  change a < r at hal
  change r < b at hbr
  rw [slope_def_field, he] at has hbs
  have hn : H (a • u) - 1 < 0 := by
    rcases div_pos_iff.mp has with hp | hn
    · linarith [hp.2]
    · exact hn.1
  exact ⟨a, b, ha, hr.trans hbr, sub_neg.mp hn,
    sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr hbr)).1 hbs)⟩

private theorem surface_compact (H : E → ℝ) (hH : IsStrictlyStarShapedLevel H) :
    IsCompact (energySurface H) := by
  classical
  have hclosed : IsClosed (energySurface H) := isClosed_singleton.preimage hH.1.continuous
  let u₀ : E := fun _ => 1
  have hu₀ : u₀ ≠ 0 := by
    intro h
    have he := congrFun h (0 : Fin 4)
    norm_num [u₀] at he
  obtain ⟨a, _, ha, _, hHa, _⟩ := ray_bracket H hH u₀ hu₀
  have h0ne : H 0 ≠ 1 := by
    intro h
    simpa using hH.2.2 0 h
  have h0 : H 0 < 1 := by
    by_contra! hn
    have hs : 1 ∈ Icc (H (a • u₀)) (H ((0 : ℝ) • u₀)) := ⟨hHa.le, by simpa using hn⟩
    obtain ⟨r, hr, he⟩ := intermediate_value_Icc' ha.le
      (hH.1.continuous.comp (continuous_id.smul continuous_const)).continuousOn hs
    have hrpos : 0 < r := lt_of_le_of_ne hr.1 (by rintro rfl; exact h0ne (by simpa using he))
    obtain ⟨b, _, hb⟩ := hH.2.1 u₀ hu₀
    -- A positive crossing cannot occur between an initial value above one and a value below one.
    obtain ⟨d, hd, hrd⟩ := ray_deriv H hH u₀ hrpos he
    have hright := (hasDerivAt_iff_tendsto_slope_left_right.1 hrd).2.eventually
      (eventually_gt_nhds hd)
    have hlt : r < a := lt_of_le_of_ne hr.2 (by rintro rfl; exact hHa.ne he)
    have hnear : ∀ᶠ t in 𝓝[>] r, t < a :=
      (eventually_lt_nhds hlt).filter_mono nhdsWithin_le_nhds
    obtain ⟨t, ht, hts, htr⟩ := (hnear.and (hright.and self_mem_nhdsWithin)).exists
    change r < t at htr
    change H (r • u₀) = 1 at he
    rw [slope_def_field, he] at hts
    have hHt : 1 < H (t • u₀) := sub_pos.mp
      ((div_pos_iff_of_pos_right (sub_pos.mpr htr)).1 hts)
    obtain ⟨s, hs, hse⟩ := intermediate_value_Icc' ht.le
      (hH.1.continuous.comp (continuous_id.smul continuous_const)).continuousOn
      (show 1 ∈ Icc (H (a • u₀)) (H (t • u₀)) from ⟨hHa.le, hHt.le⟩)
    have her : s = r := (hb s ⟨hrpos.trans (htr.trans_le hs.1), hse⟩).trans
      (hb r ⟨hrpos, he⟩).symm
    exact htr.not_ge (her ▸ hs.1)
  let U (r : Ioi (0 : ℝ)) : Set E := {u | 1 < H ((r : ℝ) • u)}
  obtain ⟨s, hs⟩ := (isCompact_sphere (0 : E) 1).elim_finite_subcover U
    (fun r => isOpen_lt continuous_const <| hH.1.continuous.comp (continuous_const_smul (r : ℝ)))
    (by
      intro u hu
      have hnu : ‖u‖ = 1 := by simpa [mem_sphere, dist_zero_right] using hu
      have hune : u ≠ 0 := norm_ne_zero_iff.1 (ne_of_eq_of_ne hnu one_ne_zero)
      obtain ⟨_, b, _, hb, _, hHb⟩ := ray_bracket H hH u hune
      exact mem_iUnion.2 ⟨⟨b, hb⟩, hHb⟩)
  refine (isCompact_closedBall (0 : E) (∑ r ∈ s, (r : ℝ))).of_isClosed_subset hclosed ?_
  intro x hx
  have hx0 : x ≠ 0 := fun he => h0ne (he ▸ hx)
  have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx0
  let u : E := ‖x‖⁻¹ • x
  have hnu : ‖u‖ = 1 := by simp [u, norm_smul, hxpos.ne']
  have hxu : ‖x‖ • u = x := smul_inv_smul₀ hxpos.ne' _
  obtain ⟨r, hr, hur⟩ := mem_iUnion₂.1 (hs (by simpa [mem_sphere, dist_zero_right] using hnu))
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc (f := fun t : ℝ => H (t • u)) r.2.le
    ((hH.1.continuous.comp (continuous_id.smul (continuous_const (y := u)))).continuousOn)
    (show 1 ∈ Icc (H ((0 : ℝ) • u)) (H ((r : ℝ) • u)) from ⟨by simpa using h0.le, le_of_lt hur⟩)
  have htpos : 0 < t := lt_of_le_of_ne ht.1 (by rintro rfl; exact h0ne (by simpa using he))
  obtain ⟨c, _, hc⟩ := hH.2.1 u (norm_ne_zero_iff.1 (ne_of_eq_of_ne hnu one_ne_zero))
  have heq : ‖x‖ = t := (hc _ ⟨hxpos, by rw [hxu]; exact hx⟩).trans (hc _ ⟨htpos, he⟩).symm
  rw [mem_closedBall, dist_zero_right, heq]
  exact ht.2.trans (Finset.single_le_sum (f := fun r : Ioi (0 : ℝ) => (r : ℝ))
    (fun r _ => r.2.le) hr)

-- The standard form, bundled as a continuous bilinear map.
private def sympl : E →L[ℝ] E →L[ℝ] ℝ :=
  ∑ k : Fin 4,
    (if h : (k : ℕ) % 2 = 0 then
      -ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ)
        (⟨k + 1, by have := k.2; omega⟩ : Fin 4)
    else ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ)
        (⟨k - 1, by have := k.2; omega⟩ : Fin 4)).smulRight
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) k)

private theorem sympl_apply (v w : E) : sympl v w = omega0 v w := by
  simp only [sympl, sum_apply, omega0, dot]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : (k : ℕ) % 2 = 0 <;> simp [j0, hk]

private def xi (H : E → ℝ) (x : E) : Submodule ℝ E :=
  (sympl x).ker ⊓ (fderiv ℝ H x).ker

private theorem mem_xi {H : E → ℝ} {x v : E} : v ∈ xi H x ↔ IsInXi H x v := by
  simp [xi, sympl_apply, IsInXi, liouville]

private def Preserves (X : Submodule ℝ E) (b : End) : Prop := ∀ v ∈ X, b v ∈ X

private def InfSympl (X : Submodule ℝ E) (b : End) : Prop :=
  ∀ v ∈ X, ∀ w ∈ X, sympl (b v) w + sympl v (b w) = 0

private def symplLie (X : Submodule ℝ E) : Submodule ℝ End where
  carrier := {b | Preserves X b ∧ InfSympl X b}
  zero_mem' := ⟨by simp [Preserves], by simp [InfSympl]⟩
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨fun v hv => X.add_mem (ha v hv) (hb v hv), by
      intro v hv w hw
      simp only [add_apply, map_add]
      linarith [ha' v hv w hw, hb' v hv w hw]⟩
  smul_mem' := by
    rintro c a ⟨ha, ha'⟩
    exact ⟨fun v hv => X.smul_mem c (ha v hv), by
      intro v hv w hw
      simp only [smul_apply, map_smul, smul_eq_mul, ← mul_add,
        ha' v hv w hw, mul_zero]⟩

private theorem xi_closed (H : E → ℝ) (x : E) : IsClosed (xi H x : Set E) := by
  exact ((sympl x).isClosed_ker).inter (fderiv ℝ H x).isClosed_ker

private theorem symplLie_closed {X : Submodule ℝ E} (hX : IsClosed (X : Set E)) :
    IsClosed (symplLie X : Set End) := by
  change IsClosed ({b : End | Preserves X b} ∩ {b : End | InfSympl X b})
  apply IsClosed.inter
  · simp only [Preserves, ofPred_forall]
    exact isClosed_iInter fun v => isClosed_iInter fun _ =>
      hX.preimage (ContinuousLinearMap.apply ℝ _ v).continuous
  · simp only [InfSympl, ofPred_forall]
    refine isClosed_iInter fun v => isClosed_iInter fun _ => isClosed_iInter fun w =>
      isClosed_iInter fun _ => isClosed_eq ?_ continuous_const
    fun_prop

private abbrev Param : Type := lp (fun _ : ℕ => ℝ) (2 : ℝ≥0∞)

private theorem param_separable : TopologicalSpace.SeparableSpace Param := by
  let e (n : ℕ) : Param := lp.single 2 n 1
  let M := Submodule.span ℝ (range e)
  have hs : TopologicalSpace.IsSeparable (M : Set Param) := (countable_range e).isSeparable.span
  refine TopologicalSpace.isSeparable_univ_iff.1 (hs.closure.mono ?_)
  intro p _
  refine mem_closure_of_tendsto (lp.hasSum_single (by norm_num) p) (Eventually.of_forall fun s => ?_)
  apply M.sum_mem
  intro i _
  have he : e i ∈ M := Submodule.subset_span (mem_range_self i)
  convert M.smul_mem (p i) he using 1
  ext j
  by_cases h : j = i <;> simp [e, lp.single_apply, h]

private abbrev Field (H : E → ℝ) := {F : E → End // ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧
  ∀ x ∈ energySurface H, F x ∈ symplLie (xi H x)}

private theorem bounded_derivatives {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) (k : ℕ) :
    ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ C := by
  have hm : (k : ℕ∞ω) ≤ (∞ : ℕ∞ω) := WithTop.coe_le_coe.mpr le_top
  exact (hs.iteratedFDeriv k).exists_bound_of_continuous (hf.continuous_iteratedFDeriv hm)

private theorem weighted_deriv_le {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (c : ℝ) {k : ℕ} {x : E} (hf : ContDiffAt ℝ k f x) :
    ‖iteratedFDeriv ℝ k (fun y => c • f y) x‖ ≤ ‖c‖ * ‖iteratedFDeriv ℝ k f x‖ := by
  rw [iteratedFDeriv_const_smul_apply' (a := c) hf]
  exact ContinuousMultilinearMap.opNorm_smul_le c _

private theorem eval_sum {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℕ → Param →L[ℝ] F} {G : Param →L[ℝ] F} (h : HasSum g G) (p : Param) :
    HasSum (fun n => g n p) (G p) := by
  let e : (Param →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F p
  exact h.map e.toLinearMap.toAddMonoidHom e.continuous

set_option maxHeartbeats 500000 in
private theorem parameter_map {H : E → ℝ} (hS : IsCompact (energySurface H)) :
    ∃ K : E → Param →L[ℝ] End, ContDiff ℝ ∞ K ∧ (∀ x, ‖K x‖ ≤ 1 / 2) ∧
      (∀ x ∈ energySurface H, ∀ p, K x p ∈ symplLie (xi H x)) ∧
      ∀ F : Field H, ∀ η > 0, ∃ p, ∀ x ∈ energySurface H, ‖K x p - F.1 x‖ < η := by
  classical
  let S := energySurface H
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let restrict (F : Field H) : C(S, End) :=
    ⟨fun x => F.1 x, F.2.1.continuous.comp continuous_subtype_val⟩
  let T := range restrict
  let : Nonempty T := ⟨⟨restrict ⟨0, contDiff_const, HasCompactSupport.zero, fun x _ =>
    (symplLie (xi H x)).zero_mem⟩, mem_range_self _⟩⟩
  let b : ℕ → T := TopologicalSpace.denseSeq T
  have hb : DenseRange b := TopologicalSpace.denseRange_denseSeq T
  have hb' : ∀ n, ∃ F : Field H, restrict F = (b n).1 := fun n => (b n).2
  choose F hF using hb'
  let L (n : ℕ) : End →L[ℝ] (Param →L[ℝ] End) :=
    ContinuousLinearMap.smulRightL ℝ Param End (lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 n)
  let raw (n : ℕ) : E → Param →L[ℝ] End := L n ∘ (F n).1
  have hraw (n : ℕ) : ContDiff ℝ ∞ (raw n) := by
    have hh : ContDiff ℝ ∞ (fun d : End => L n d) :=
      ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := End) (F := Param →L[ℝ] End) (n := ∞) (L n)
    exact hh.comp (F n).2.1
  have hraw_c (n : ℕ) : HasCompactSupport (raw n) := (F n).2.2.1.comp_left (map_zero (L n))
  have existsBound (n k : ℕ) : ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ k (raw n) x‖ ≤ C :=
    bounded_derivatives (hraw n) (hraw_c n) k
  choose C hC using existsBound
  let M (n : ℕ) : ℝ := 1 + ∑ k ∈ Finset.range (n + 1), |C n k|
  have hMpos (n : ℕ) : 0 < M n := by
    have h := Finset.sum_nonneg (s := Finset.range (n + 1)) (f := fun k => |C n k|)
      (fun k _ => abs_nonneg _)
    dsimp [M]
    linarith
  have hM (n k : ℕ) (hk : k ≤ n) (x : E) : ‖iteratedFDeriv ℝ k (raw n) x‖ ≤ M n := by
    have h := Finset.single_le_sum (f := fun j => |C n j|) (fun j _ => abs_nonneg _)
      (Finset.mem_range_succ_iff.2 hk)
    have h' := (hC n k x).trans ((le_abs_self _).trans h)
    dsimp [M]
    linarith
  let a (n : ℕ) : ℝ := (1 / 4) * (1 / 2) ^ n
  have ha (n : ℕ) : 0 < a n := by dsimp [a]; positivity
  have hsum_a : HasSum a (1 / 2) := by
    have h := (hasSum_geometric_of_norm_lt_one (show ‖(1 / 2 : ℝ)‖ < 1 by norm_num)).mul_left (1 / 4)
    norm_num at h
    exact h
  let w (n : ℕ) : ℝ := a n / M n
  have hw (n : ℕ) : 0 < w n := div_pos (ha n) (hMpos n)
  let G (n : ℕ) (x : E) : Param →L[ℝ] End := w n • raw n x
  have hbound (k n : ℕ) (hk : k ≤ n) (x : E) : ‖iteratedFDeriv ℝ k (G n) x‖ ≤ a n := by
    change ‖iteratedFDeriv ℝ k (fun y => w n • raw n y) x‖ ≤ a n
    have hm : (k : ℕ∞ω) ≤ (∞ : ℕ∞ω) := WithTop.coe_le_coe.mpr le_top
    have hh : ContDiffAt ℝ k (raw n) x := (hraw n).contDiffAt.of_le hm
    calc
      _ ≤ ‖w n‖ * ‖iteratedFDeriv ℝ k (raw n) x‖ :=
        weighted_deriv_le (F := Param →L[ℝ] End) (w n) hh
      _ = w n * ‖iteratedFDeriv ℝ k (raw n) x‖ := by rw [Real.norm_eq_abs, abs_of_pos (hw n)]
      _ ≤ a n := (mul_le_mul_of_nonneg_left (hM n k hk x) (hw n).le).trans_eq
        (div_mul_cancel₀ _ (hMpos n).ne')

  have hG (n : ℕ) : ContDiff ℝ ∞ (G n) := (hraw n).const_smul _
  have hG0 (x : E) (n : ℕ) : ‖G n x‖ ≤ a n := by
    simpa only [norm_iteratedFDeriv_zero] using hbound 0 n (Nat.zero_le n) x
  have hsum (x : E) : Summable (fun n => G n x) :=
    Summable.of_norm_bounded (E := Param →L[ℝ] End) (f := fun n => G n x) (g := a)
      hsum_a.summable (hG0 x)
  let K (x : E) : Param →L[ℝ] End := ∑' n, G n x
  have hK : ContDiff ℝ ∞ K := by
    refine contDiff_tsum_of_eventually (f := G) (v := fun _ => a) hG (fun _ _ => hsum_a.summable) ?_
    intro k _
    rw [Nat.cofinite_eq_atTop]
    exact (eventually_ge_atTop k).mono fun n hn x => hbound k n hn x
  have hKn (x : E) : ‖K x‖ ≤ 1 / 2 :=
    tsum_of_norm_bounded (f := fun n => G n x) hsum_a (hG0 x)
  have evalG (n : ℕ) (x : E) (p : Param) : G n x p = (w n * p n) • (F n).1 x := by
    simp only [G, smul_apply, raw, L, Function.comp_apply,
      ContinuousLinearMap.smulRightL_apply_apply, ContinuousLinearMap.smulRight_apply, smul_smul]
    rfl
  have evalHasSum (x : E) (p : Param) : HasSum (fun n => G n x p) (K x p) :=
    eval_sum (F := End) (hsum x).hasSum p
  refine ⟨K, hK, hKn, ?_, ?_⟩
  · intro x hx p
    refine (symplLie_closed (xi_closed H x)).mem_of_tendsto (evalHasSum x p)
      (Eventually.of_forall fun s => (symplLie (xi H x)).sum_mem fun n _ => ?_)
    rw [evalG]
    exact (symplLie (xi H x)).smul_mem _ ((F n).2.2.2 x hx)
  · intro A η hη
    let A' : T := ⟨restrict A, mem_range_self A⟩
    obtain ⟨n, hn⟩ := (Metric.denseRange_iff (α := T) (f := b)).1 hb A' η hη
    let p : Param := lp.single 2 n (w n)⁻¹
    refine ⟨p, fun x hx => ?_⟩
    have he : K x p = (F n).1 x := by
      rw [← (evalHasSum x p).tsum_eq, tsum_eq_single n]
      · rw [evalG]; simp [p, (hw n).ne']
      · intro j hj
        have hjp : p j = 0 := lp.single_apply_ne (E := fun _ : ℕ => ℝ) 2 n (w n)⁻¹ hj
        rw [evalG, hjp, mul_zero, zero_smul]
    rw [he, ← dist_eq_norm, dist_comm]
    have hd := ContinuousMap.dist_apply_le_dist (f := restrict A) (g := restrict (F n)) (⟨x, hx⟩ : S)
    change dist (restrict A) (b n).1 < η at hn
    rw [← hF n] at hn
    exact hd.trans_lt hn

private def invSub (b : End) : End := Ring.inverse (1 - b)

private theorem sub_invSub {b : End} (h : ‖b‖ < 1) : (1 - b) * invSub b = 1 :=
  Ring.mul_inverse_cancel _ (by simpa only [Units.val_oneSub] using (Units.oneSub b h).isUnit)

private theorem invSub_sub {b : End} (h : ‖b‖ < 1) : invSub b * (1 - b) = 1 :=
  Ring.inverse_mul_cancel _ (by simpa only [Units.val_oneSub] using (Units.oneSub b h).isUnit)

private theorem invSub_smooth {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {B : Z → End} (hB : ContDiff ℝ ∞ B) (h : ∀ z, ‖B z‖ < 1) :
    ContDiff ℝ ∞ (fun z => invSub (B z)) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  have hInv := contDiffAt_ringInverse (𝕜 := ℝ) (n := ∞) (Units.oneSub (B z) (h z))
  rw [Units.val_oneSub] at hInv
  exact hInv.comp z (contDiff_const.sub hB).contDiffAt

private def cayley (b : End) : End := (1 + b) * invSub b

private def chart (j b : End) : End := cayley b * j * cayley (-b)

private theorem chart_smooth {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {B J : Z → End} (hB : ContDiff ℝ ∞ B) (hJ : ContDiff ℝ ∞ J) (h : ∀ z, ‖B z‖ < 1) :
    ContDiff ℝ ∞ (fun z => chart (J z) (B z)) := by
  have hone : ContDiff ℝ ∞ (fun _ : Z => (1 : End)) := contDiff_const
  have h1 := (hone.add hB).mul (invSub_smooth hB h)
  have h2 := (hone.add hB.neg).mul (invSub_smooth hB.neg (by simpa using h))
  exact (h1.mul hJ).mul h2

private theorem chart_zero (j : End) : chart j 0 = j := by
  simp [chart, cayley, invSub]

private theorem cayley_mul_neg {b : End} (h : ‖b‖ < 1) : cayley b * cayley (-b) = 1 := by
  unfold cayley
  rw [← sub_eq_add_neg, ← mul_assoc, mul_assoc (1 + b), invSub_sub h, mul_one]
  simpa only [sub_neg_eq_add] using sub_invSub (b := -b) (by simpa using h)

private theorem invSub_preserves {X : Submodule ℝ E} {b : End} (hX : IsClosed (X : Set E))
    (hb : Preserves X b) (h : ‖b‖ < 1) : Preserves X (invSub b) := by
  intro v hv
  have hsum : HasSum (fun n : ℕ => b ^ n) (invSub b) := hasSum_geom_series_inverse b h
  have hp (n : ℕ) : (b ^ n) v ∈ X := by
    induction n with
    | zero => simpa using hv
    | succ n ih => rw [pow_succ']; exact hb _ ih
  exact hX.mem_of_tendsto ((ContinuousLinearMap.apply ℝ E v).hasSum hsum)
    (Eventually.of_forall fun s => X.sum_mem fun n _ => hp n)

private theorem cayley_preserves {X : Submodule ℝ E} {b : End} (hX : IsClosed (X : Set E))
    (hb : Preserves X b) (hn : ‖b‖ < 1) : Preserves X (cayley b) := by
  intro v hv
  have h := invSub_preserves hX hb hn v hv
  exact X.add_mem h (hb _ h)

private theorem cayley_sympl {X : Submodule ℝ E} {b : End} (hX : IsClosed (X : Set E))
    (hb : b ∈ symplLie X) (hn : ‖b‖ < 1) {v w : E} (hv : v ∈ X) (hw : w ∈ X) :
    sympl (cayley b v) (cayley b w) = sympl v w := by
  have hp := invSub_preserves hX hb.1 hn
  have hcross := hb.2 _ (hp v hv) _ (hp w hw)
  have h : sympl (((1 + b) : End) (invSub b v)) (((1 + b) : End) (invSub b w)) =
      sympl (((1 - b) : End) (invSub b v)) (((1 - b) : End) (invSub b w)) := by
    simp only [add_apply, sub_apply, map_add, map_sub, one_apply_eq_self]
    linarith
  have hv' := congrArg (fun C : End => C v) (sub_invSub hn)
  have hw' := congrArg (fun C : End => C w) (sub_invSub hn)
  change ((1 - b : End) (invSub b v)) = v at hv'
  change ((1 - b : End) (invSub b w)) = w at hw'
  simpa only [hv', hw', cayley, mul_apply_eq_comp] using h

private theorem chart_compatible {X : Submodule ℝ E} {j b : End}
    (hX : IsClosed (X : Set E)) (hb : b ∈ symplLie X) (hn : ‖b‖ < 1)
    (hj : ∀ v ∈ X, ∀ w ∈ X, j v ∈ X ∧ j (j v) = -v ∧
      (v ≠ 0 → 0 < sympl v (j v)) ∧ sympl (j v) (j w) = sympl v w)
    {v w : E} (hv : v ∈ X) (hw : w ∈ X) :
    chart j b v ∈ X ∧ chart j b (chart j b v) = -v ∧
      (v ≠ 0 → 0 < sympl v (chart j b v)) ∧ sympl (chart j b v) (chart j b w) = sympl v w := by
  have hneg : -b ∈ symplLie X := (symplLie X).neg_mem hb
  have hnneg : ‖-b‖ < 1 := by simpa using hn
  let U := cayley b
  let W := cayley (-b)
  have hU := cayley_preserves hX hb.1 hn
  have hW := cayley_preserves hX hneg.1 hnneg
  have hUW (z : E) : U (W z) = z := congrArg (fun C : End => C z) (cayley_mul_neg hn)
  have hWU (z : E) : W (U z) = z := by
    have he : cayley (-b) * cayley b = 1 := by simpa only [neg_neg] using cayley_mul_neg hnneg
    exact congrArg (fun C : End => C z) he
  have hp (v w : E) (hv : v ∈ X) (hw : w ∈ X) : sympl (U v) (U w) = sympl v w :=
    cayley_sympl hX hb hn hv hw
  have hp' (v w : E) (hv : v ∈ X) (hw : w ∈ X) : sympl (W v) (W w) = sympl v w :=
    cayley_sympl hX hneg hnneg hv hw
  obtain ⟨hjv, hjjv, hpos, hform⟩ := hj _ (hW v hv) _ (hW w hw)
  have hjw := (hj _ (hW w hw) _ (hW w hw)).1
  change U (j (W v)) ∈ X ∧ U (j (W (U (j (W v))))) = -v ∧
      (v ≠ 0 → 0 < sympl v (U (j (W v)))) ∧ sympl (U (j (W v))) (U (j (W w))) = sympl v w
  refine ⟨hU _ hjv, by rw [hWU, hjjv, map_neg, hUW], ?_, ?_⟩
  · intro hv0
    have hv0' : W v ≠ 0 := by
      intro h
      exact hv0 (by simpa [h] using (hUW v).symm)
    calc
      0 < sympl (W v) (j (W v)) := hpos hv0'
      _ = sympl (U (W v)) (U (j (W v))) := (hp _ _ (hW v hv) hjv).symm
      _ = _ := by rw [hUW]
  · rw [hp _ _ hjv hjw, hform, hp' _ _ hv hw]

private theorem end_neg_mul (a b : End) : (-a) * b = -(a * b) := by
  exact ContinuousLinearMap.ext fun _ => rfl

private theorem end_mul_neg (a b : End) : a * (-b) = -(a * b) := by
  apply ContinuousLinearMap.ext
  intro v
  change a (-(b v)) = -(a (b v))
  exact map_neg a _

-- Differentiation along an arbitrary real curve gives the Fréchet derivative in each direction.
private theorem invSub_deriv {f : ℝ → End} {d : End} {t : ℝ} (hf : HasDerivAt f d t)
    (h : ‖f t‖ < 1) : HasDerivAt (fun s => invSub (f s)) (invSub (f t) * d * invSub (f t)) t := by
  have hInv := hasFDerivAt_ringInverse (𝕜 := ℝ) (Units.oneSub (f t) h)
  rw [Units.val_oneSub] at hInv
  have hc := hInv.comp_hasDerivAt t (hf.const_sub (1 : End))
  have hc' : HasDerivAt (fun s => invSub (f s))
      (-(invSub (f t) * (-d) * invSub (f t))) t := by
    simpa only [neg_apply, ContinuousLinearMap.mulLeftRight_apply, invSub,
      NormedRing.inverse_one_sub (f t) h, Function.comp_def] using hc
  rwa [show -(invSub (f t) * (-d) * invSub (f t)) = invSub (f t) * d * invSub (f t) by
    simp only [end_neg_mul, end_mul_neg, neg_neg]] at hc'

private theorem cayley_deriv {f : ℝ → End} {d : End} {t : ℝ} (hf : HasDerivAt f d t)
    (h : ‖f t‖ < 1) : HasDerivAt (fun s => cayley (f s))
      ((2 : ℝ) • (invSub (f t) * d * invSub (f t))) t := by
  have hD := (hf.const_add (1 : End)).mul (invSub_deriv hf h)
  let R := invSub (f t)
  have hR : 1 + (1 + f t) * R = (2 : ℝ) • R := by
    calc
      1 + (1 + f t) * R = (1 - f t) * R + (1 + f t) * R := by rw [sub_invSub h]
      _ = (2 : ℝ) • R := by rw [two_smul, sub_mul, add_mul, one_mul]; abel
  have he : (2 : ℝ) • (R * d * R) = d * R + (1 + f t) * (R * d * R) := by
    calc
      (2 : ℝ) • (R * d * R) = ((2 : ℝ) • R) * d * R := by simp
      _ = _ := by rw [← hR]; noncomm_ring
  rw [he]
  exact hD

private def chartLinear (j b : End) : End →L[ℝ] End :=
  (2 : ℝ) • ContinuousLinearMap.mulLeftRight ℝ End (invSub b) (invSub b * j * cayley (-b)) -
    (2 : ℝ) • ContinuousLinearMap.mulLeftRight ℝ End (cayley b * j * invSub (-b)) (invSub (-b))

private theorem chartLinear_apply (j b d : End) :
    chartLinear j b d = ((2 : ℝ) • (invSub b * d * invSub b)) * j * cayley (-b) -
      cayley b * j * ((2 : ℝ) • (invSub (-b) * d * invSub (-b))) := by
  simp only [chartLinear, sub_apply, smul_apply, ContinuousLinearMap.mulLeftRight_apply,
    smul_mul_assoc, mul_smul_comm, mul_assoc]

private theorem chart_deriv (j : End) {f : ℝ → End} {d : End} {t : ℝ} (hf : HasDerivAt f d t)
    (h : ‖f t‖ < 1) : HasDerivAt (fun s => chart j (f s)) (chartLinear j (f t) d) t := by
  have hu := (cayley_deriv hf h).mul_const j
  have hw := cayley_deriv hf.neg (by simpa using h)
  have hd := hu.mul hw
  have he : chartLinear j (f t) d =
      ((2 : ℝ) • (invSub (f t) * d * invSub (f t))) * j * cayley (-f t) +
        cayley (f t) * j * ((2 : ℝ) • (invSub (-f t) * (-d) * invSub (-f t))) := by
    rw [chartLinear_apply, end_mul_neg, end_neg_mul, smul_neg, end_mul_neg, sub_eq_add_neg]
  rw [he]
  exact hd

private theorem chartLinear_continuous {j b : E → End} (hj : ContDiff ℝ ∞ j)
    (hb : ContDiff ℝ ∞ b) (hn : ∀ x, ‖b x‖ < 1) :
    Continuous (fun x => chartLinear (j x) (b x)) := by
  have hR := (invSub_smooth hb hn).continuous
  have hQ := (invSub_smooth hb.neg (by simpa using hn)).continuous
  have hU : Continuous (fun x => cayley (b x)) := (continuous_const.add hb.continuous).mul hR
  have hW : Continuous (fun x => cayley (-b x)) := (continuous_const.add hb.continuous.neg).mul hQ
  unfold chartLinear
  fun_prop

private def pull (b D : End) : End := (1 / 2 : ℝ) • ((1 - b) * D * (1 + b))

private theorem pull_mem {X : Submodule ℝ E} {b D : End} (hb : b ∈ symplLie X)
    (hD : D ∈ symplLie X) : pull b D ∈ symplLie X := by
  have hT (v : E) (hv : v ∈ X) : ((1 + b : End) v) ∈ X := X.add_mem hv (hb.1 v hv)
  have hS (v : E) (hv : v ∈ X) : ((1 - b : End) v) ∈ X := X.sub_mem hv (hb.1 v hv)
  have hdual (v : E) (hv : v ∈ X) (w : E) (hw : w ∈ X) :
      sympl (((1 - b : End) v)) w = sympl v ((1 + b : End) w) ∧
      sympl v ((1 - b : End) w) = sympl ((1 + b : End) v) w := by
    simp only [sub_apply, add_apply, one_apply_eq_self, map_sub, map_add]
    constructor <;> linarith [hb.2 v hv w hw]
  refine (symplLie X).smul_mem _ ?_
  refine ⟨fun v hv => hS _ (hD.1 _ (hT v hv)), ?_⟩
  intro v hv w hw
  simp only [mul_apply_eq_comp]
  rw [(hdual _ (hD.1 _ (hT v hv)) w hw).1, (hdual v hv _ (hD.1 _ (hT w hw))).2]
  exact hD.2 _ (hT v hv) _ (hT w hw)

private theorem chartLinear_pull (j b D : End) (hn : ‖b‖ < 1) :
    chartLinear j b (pull b D) = D * chart j b - chart j b * D := by
  have hnneg : ‖-b‖ < 1 := by simpa using hn
  have hQ : (1 + b) * invSub (-b) = 1 := by simpa only [sub_neg_eq_add] using sub_invSub hnneg
  have hR : invSub b * (1 - b) = 1 := invSub_sub hn
  rw [chartLinear_apply]
  have hcancel (d : End) : (2 : ℝ) • ((1 / 2 : ℝ) • d) = d := by rw [smul_smul]; norm_num
  have hA : (2 : ℝ) • (invSub b * pull b D * invSub b) = D * cayley b := by
    simp only [pull, mul_smul_comm, smul_mul_assoc, hcancel]
    rw [← mul_assoc (invSub b), ← mul_assoc (invSub b), hR, one_mul, mul_assoc, cayley]
  have hB : (2 : ℝ) • (invSub (-b) * pull b D * invSub (-b)) = cayley (-b) * D := by
    simp only [pull, mul_smul_comm, smul_mul_assoc, hcancel]
    let Q := invSub (-b)
    have hQ' : Q * (1 + b) = 1 := by simpa only [Q, sub_neg_eq_add] using invSub_sub hnneg
    have hcomm : Q * (1 - b) = (1 - b) * Q := by
      calc
        Q * (1 - b) = Q * (1 - b) * ((1 + b) * Q) := by rw [hQ, mul_one]
        _ = Q * ((1 - b) * (1 + b)) * Q := by simp only [mul_assoc]
        _ = Q * ((1 + b) * (1 - b)) * Q := by
          have hc : (1 - b) * (1 + b) = (1 + b) * (1 - b) := by
            simp only [sub_mul, mul_add, add_mul, mul_sub, one_mul, mul_one]
            abel
          rw [hc]
        _ = (Q * (1 + b)) * (1 - b) * Q := by simp only [mul_assoc]
        _ = _ := by rw [hQ', one_mul]
    change Q * ((1 - b) * D * (1 + b)) * Q = _
    calc
      Q * ((1 - b) * D * (1 + b)) * Q = (Q * (1 - b)) * D * ((1 + b) * Q) := by noncomm_ring
      _ = _ := by rw [hQ, mul_one, hcomm, cayley, ← sub_eq_add_neg]
  rw [hA, hB, chart]
  noncomm_ring

private theorem tangent_lift {X : Submodule ℝ E} {j A : End}
    (hj : ∀ v ∈ X, j v ∈ X ∧ j (j v) = -v)
    (hA : ∀ v ∈ X, ∀ w ∈ X, A v ∈ X ∧ A (j v) = -(j (A v)) ∧
      sympl (A v) (j w) + sympl (j v) (A w) = 0) :
    let D : End := (-1 / 2 : ℝ) • (A * j)
    D ∈ symplLie X ∧ ∀ v ∈ X, (D * j - j * D) v = A v := by
  dsimp only
  constructor
  · refine (symplLie X).smul_mem _ ⟨fun v hv => (hA _ (hj v hv).1 _ hv).1, ?_⟩
    intro v hv w hw
    have h := (hA _ (hj v hv).1 _ (hj w hw).1).2.2
    rw [(hj v hv).2, (hj w hw).2] at h
    simp only [map_neg, neg_apply] at h
    simp only [mul_apply_eq_comp]
    linarith
  · intro v hv
    have hav := hA v hv v hv
    have h := congrArg (fun z => j z) hav.2.1
    rw [map_neg, (hj _ hav.1).2, neg_neg] at h
    simp only [sub_apply, mul_apply_eq_comp, smul_apply, (hj v hv).2, map_neg, map_smul, h]
    module

private theorem fixed_left {F : Param × E → End} (hF : ContDiff ℝ ∞ F) (p : Param) :
    ContDiff ℝ ∞ (fun x : E => F (p, x)) := by
  have hSlice : ContDiff ℝ ∞ (fun x : E => (p, x)) :=
    (show ContDiff ℝ ∞ (fun _ : E => p) from contDiff_const).prodMk contDiff_id
  exact hF.comp hSlice

private theorem fixed_right {F : Param × E → End} (hF : ContDiff ℝ ∞ F) (x : E) :
    ContDiff ℝ ∞ (fun p : Param => F (p, x)) := by
  have hSlice : ContDiff ℝ ∞ (fun p : Param => (p, x)) :=
    contDiff_id.prodMk (show ContDiff ℝ ∞ (fun _ : Param => x) from contDiff_const)
  exact hF.comp hSlice

private theorem slice_deriv_continuous {F : Param × E → End} (hF : ContDiff ℝ ∞ F) (m : ℕ) :
    Continuous (fun z : Param × E => iteratedFDeriv ℝ m (fun x => F (z.1, x)) z.2) := by
  let i := ContinuousLinearMap.inr ℝ Param E
  let L := ContinuousMultilinearMap.compContinuousLinearMapL (F := End) (fun _ : Fin m => i)
  have hm : (m : ℕ∞ω) ≤ (∞ : ℕ∞ω) := WithTop.coe_le_coe.mpr le_top
  have hL := L.continuous.comp (hF.continuous_iteratedFDeriv hm)
  refine hL.congr ?_
  intro z
  have hShift : ContDiff ℝ ∞ (fun t : Param × E => F ((z.1, 0) + t)) :=
    hF.comp (contDiff_const.add contDiff_id)
  have he := i.iteratedFDeriv_comp_right hShift z.2 hm
  rw [iteratedFDeriv_comp_add_left] at he
  simpa [L, i, Function.comp_def] using he.symm

private theorem family_close {H : E → ℝ} {J : Param → E → End} {j₀ : E → End}
    (hS : IsCompact (energySurface H)) (hJ : ContDiff ℝ ∞ (fun z : Param × E => J z.1 z.2))
    (hj₀ : ContDiff ℝ ∞ j₀) (hzero : J 0 = j₀) (k : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ r > 0, ∀ p : Param, ‖p‖ < r → IsXiClose H k η (J p) j₀ := by
  let F (z : Param × E) : End := J z.1 z.2 - j₀ z.2
  have hF : ContDiff ℝ ∞ F := hJ.sub (hj₀.comp contDiff_snd)
  have hη' (m : ℕ) : ∀ᶠ p : Param in 𝓝 0, ∀ x ∈ energySurface H,
      ‖iteratedFDeriv ℝ m (fun y => J p y - j₀ y) x‖ < η := by
    apply hS.eventually_forall_of_forall_eventually
    intro x _
    have h := (slice_deriv_continuous hF m).norm.continuousAt (x := (0, x))
    have he : ‖iteratedFDeriv ℝ m (fun y => F (0, y)) x‖ < η := by
      simpa [F, hzero] using hη
    exact h.eventually (eventually_lt_nhds he)
  have hall : ∀ᶠ p : Param in 𝓝 0, ∀ m ∈ Finset.range (k + 1), ∀ x ∈ energySurface H,
      ‖iteratedFDeriv ℝ m (fun y => J p y - j₀ y) x‖ < η :=
    (eventually_all_finset _).2 fun m _ => hη' m
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.1 hall
  refine ⟨r, hr, fun p hp m hm x hx => ?_⟩
  exact (h (by simpa [dist_zero_right] using hp) m (Finset.mem_range_succ_iff.2 hm) x hx).le

end XiFamily

open XiFamily

set_option maxHeartbeats 1000000 in
theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J₀ : V 1 → V 1 →L[ℝ] V 1) (hJ₀ : IsCompatibleXiStructure H J₀) :
    ∃ (Λ : Type) (_ : NormedAddCommGroup Λ) (_ : NormedSpace ℝ Λ) (_ : CompleteSpace Λ)
      (_ : TopologicalSpace.SeparableSpace Λ) (J : Λ → V 1 → V 1 →L[ℝ] V 1) (δ : ℝ), 0 < δ ∧
      (∀ p : Λ, ‖p‖ < δ → IsCompatibleXiStructure H (J p)) ∧
      (∀ (k : ℕ) (η : ℝ), 0 < η → ∃ r > 0, ∀ p : Λ, ‖p‖ < r → IsXiClose H k η (J p) J₀) ∧
      ContDiff ℝ ∞ (fun q : Λ × V 1 => J q.1 q.2) ∧
      ∀ p : Λ, ‖p‖ < δ → ∀ A : V 1 → V 1 →L[ℝ] V 1, ContDiff ℝ ∞ A →
        (∀ x ∈ energySurface H, ∀ v w : V 1, IsInXi H x v → IsInXi H x w →
          IsInXi H x (A x v) ∧ A x (J p x v) = -(J p x (A x v)) ∧
            omega0 (A x v) (J p x w) + omega0 (J p x v) (A x w) = 0) →
        ∀ ε : ℝ, 0 < ε → ∃ q : Λ, ∀ x ∈ energySurface H, ∀ v : V 1, IsInXi H x v →
          ‖fderiv ℝ (fun p' : Λ => J p' x) p q v - A x v‖ ≤ ε * ‖v‖ := by
  have hS := surface_compact H hH
  obtain ⟨K, hK, hKn, hKxi, hKdense⟩ := parameter_map hS
  let θ : ContDiffBump (0 : Param) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hθ (p : Param) (hp : ‖p‖ < 1 / 2) : θ p = 1 :=
    θ.one_of_mem_closedBall (by simpa [θ, mem_closedBall, dist_zero_right] using hp.le)
  let B (p : Param) (x : E) := θ p • K x p
  have hn (p : Param) (x : E) : ‖B p x‖ < 1 := by
    by_cases hp : ‖p‖ < 1
    · calc
        ‖B p x‖ = |θ p| * ‖K x p‖ := by simp [B, norm_smul]
        _ ≤ 1 * (‖K x‖ * ‖p‖) := mul_le_mul (by simpa [abs_of_nonneg θ.nonneg] using θ.le_one)
          ((K x).le_opNorm p) (norm_nonneg _) zero_le_one
        _ ≤ 1 / 2 := by
          rw [one_mul]
          exact (mul_le_mul (hKn x) hp.le (norm_nonneg _) (by norm_num)).trans_eq (mul_one _)
        _ < 1 := by norm_num
    · have hz : θ p = 0 := θ.zero_of_le_dist (by simpa [θ, dist_zero_right] using le_of_not_gt hp)
      simp [B, hz]
  have hB : ContDiff ℝ ∞ (fun z : Param × E => B z.1 z.2) :=
    (θ.contDiff.comp contDiff_fst).smul ((hK.comp contDiff_snd).clm_apply contDiff_fst)
  have hBxi (p : Param) (x : E) (hx : x ∈ energySurface H) : B p x ∈ symplLie (xi H x) :=
    (symplLie (xi H x)).smul_mem _ (hKxi x hx p)
  let J (p : Param) (x : E) := chart (J₀ x) (B p x)
  have hJ : ContDiff ℝ ∞ (fun z : Param × E => J z.1 z.2) :=
    chart_smooth hB (hJ₀.1.comp contDiff_snd) (fun z => hn z.1 z.2)
  have hJzero : J 0 = J₀ := by
    funext x
    simp [J, B, chart_zero]
  have hJp (p : Param) : ContDiff ℝ ∞ (J p) := fixed_left (F := uncurry J) hJ p
  have hBp (p : Param) : ContDiff ℝ ∞ (B p) := fixed_left (F := uncurry B) hB p
  have hJcompat (p : Param) : IsCompatibleXiStructure H (J p) := by
    refine ⟨hJp p, fun x hx v w hv hw => ?_⟩
    have hj (v : E) (hv : v ∈ xi H x) (w : E) (hw : w ∈ xi H x) :=
      hJ₀.2 x hx v w (mem_xi.1 hv) (mem_xi.1 hw)
    have hj' (v : E) (hv : v ∈ xi H x) (w : E) (hw : w ∈ xi H x) :
        J₀ x v ∈ xi H x ∧ J₀ x (J₀ x v) = -v ∧
          (v ≠ 0 → 0 < sympl v (J₀ x v)) ∧ sympl (J₀ x v) (J₀ x w) = sympl v w := by
      simpa only [sympl_apply, mem_xi] using hj v hv w hw
    simpa only [J, sympl_apply, mem_xi] using
      chart_compatible (xi_closed H x) (hBxi p x hx) (hn p x) hj' (mem_xi.2 hv) (mem_xi.2 hw)
  refine ⟨Param, inferInstance, inferInstance, inferInstance, param_separable, J, 1 / 2,
    by norm_num, fun p _ => hJcompat p, family_close hS hJ hJ₀.1 hJzero, hJ, ?_⟩
  intro p hp A hA hAt ε hε
  let D (x : E) : End := (-1 / 2 : ℝ) • (A x * J p x)
  let P (x : E) : End := pull (B p x) (D x)
  have hD : ContDiff ℝ ∞ D := (hA.mul (hJp p)).const_smul _
  have hone : ContDiff ℝ ∞ (fun _ : E => (1 : End)) := contDiff_const
  have hP : ContDiff ℝ ∞ P := (((hone.sub (hBp p)).mul hD).mul (hone.add (hBp p))).const_smul _
  have hLift (x : E) (hx : x ∈ energySurface H) : D x ∈ symplLie (xi H x) ∧
      ∀ v ∈ xi H x, (D x * J p x - J p x * D x) v = A x v := by
    refine tangent_lift (j := J p x) (A := A x) ?_ ?_
    · intro v hv
      have h := (hJcompat p).2 x hx v v (mem_xi.1 hv) (mem_xi.1 hv)
      exact ⟨mem_xi.2 h.1, h.2.1⟩
    · intro v hv w hw
      simpa only [sympl_apply, mem_xi] using hAt x hx v w (mem_xi.1 hv) (mem_xi.1 hw)
  obtain ⟨R, hR⟩ := hS.isBounded.exists_norm_le
  let χ : ContDiffBump (0 : E) := ⟨max R 0 + 1, max R 0 + 2,
    by have := le_max_right R 0; linarith, by linarith⟩
  let F : Field H := ⟨fun x => χ x • P x, χ.contDiff.smul hP, χ.hasCompactSupport.smul_right,
    fun x hx => (symplLie (xi H x)).smul_mem _ (pull_mem (hBxi p x hx) (hLift x hx).1)⟩
  have hF (x : E) (hx : x ∈ energySurface H) : F.1 x = P x := by
    have hχ : χ x = 1 := χ.one_of_mem_closedBall (by
      rw [mem_closedBall, dist_zero_right]
      exact (hR x hx).trans ((le_max_left R 0).trans (by dsimp [χ]; linarith)))
    change χ x • P x = P x
    rw [hχ, one_smul]
  let L (x : E) : End →L[ℝ] End := chartLinear (J₀ x) (B p x)
  have hL : Continuous L := chartLinear_continuous hJ₀.1 (hBp p) (hn p)
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn (f := L) hL.continuousOn
  let M : ℝ := max C 1
  have hM : 0 < M := zero_lt_one.trans_le (le_max_right C 1)
  obtain ⟨q, hq⟩ := hKdense F (ε / M) (div_pos hε hM)
  refine ⟨q, fun x hx v hv => ?_⟩
  have hdir : fderiv ℝ (fun p' : Param => J p' x) p q = L x (K x q) := by
    have hline : HasDerivAt (fun t : ℝ => p + t • q) q 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const q).const_add p
    have hc : Continuous (fun t : ℝ => p + t • q) := by fun_prop
    have ht : ∀ᶠ t : ℝ in 𝓝 0, ‖p + t • q‖ < 1 / 2 := by
      have hc' := hc.norm.continuousAt (x := (0 : ℝ))
      exact hc'.eventually (eventually_lt_nhds (by simpa using hp))
    have hBline : HasDerivAt (fun t : ℝ => B (p + t • q) x) (K x q) 0 := by
      apply ((K x).hasFDerivAt.comp_hasDerivAt 0 hline).congr_of_eventuallyEq
      filter_upwards [ht] with t ht
      simp [B, hθ _ ht]
    have hchart := chart_deriv (J₀ x) hBline (hn _ _)
    have hchart' : HasDerivAt (fun t : ℝ => J (p + t • q) x) (L x (K x q)) 0 := by
      simpa [J, L] using hchart
    have hparam := fixed_right (F := uncurry J) hJ x
    have hd : Differentiable ℝ (fun p' : Param => J p' x) :=
      hparam.differentiable (by simp)
    have houter : HasFDerivAt (fun p' : Param => J p' x)
        (fderiv ℝ (fun p' : Param => J p' x) p) (p + (0 : ℝ) • q) := by
      simpa using (hd p).hasFDerivAt
    have hdline : HasDerivAt (fun t : ℝ => J (p + t • q) x)
        (fderiv ℝ (fun p' : Param => J p' x) p q) 0 :=
      HasFDerivAt.comp_hasDerivAt (l := fun p' : Param => J p' x)
        (l' := fderiv ℝ (fun p' : Param => J p' x) p) 0 houter hline
    exact hdline.unique hchart'
  have hLAv : L x (F.1 x) v = A x v := by
    rw [hF x hx]
    change chartLinear (J₀ x) (B p x) (pull (B p x) (D x)) v = _
    rw [chartLinear_pull _ _ _ (hn p x)]
    exact (hLift x hx).2 v (mem_xi.2 hv)
  have hsmall : ‖L x (K x q - F.1 x)‖ ≤ ε := calc
    ‖L x (K x q - F.1 x)‖ ≤ ‖L x‖ * ‖K x q - F.1 x‖ := (L x).le_opNorm _
    _ ≤ M * (ε / M) := mul_le_mul ((hC x hx).trans (le_max_left _ _)) (hq x hx).le
      (norm_nonneg _) hM.le
    _ = ε := by rw [mul_comm, div_mul_cancel₀ _ hM.ne']
  rw [hdir, ← hLAv, ← sub_apply, ← map_sub]
  exact ((L x (K x q - F.1 x)).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right hsmall (norm_nonneg _))
