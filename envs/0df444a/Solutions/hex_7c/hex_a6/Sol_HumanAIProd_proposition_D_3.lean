-- Prove2me | solution 1 for HumanAIProd.proposition_D_3
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:56:46.979724+00:00
-- url     : https://prove2.me/submissions/057aafdd-b174-49b3-84cd-a31b0c41b928

import Mathlib
import Definitions.hex_f4.hex_d7.Def_HumanAIProd_Literacy

open HumanAIProd Set Filter

private lemma optimizer (f : ℝ → ℝ) (hf : Continuous f) (tail : ∀ᶠ x in atTop, f x < f 0) :
    IsGreatest {x : ℝ | 0 ≤ x ∧ ∀ y, 0 ≤ y → f y ≤ f x} (largestMaximizer f) := by
  obtain ⟨R, hR⟩ := eventually_atTop.1 tail
  let S := {x : ℝ | 0 ≤ x ∧ ∀ y, 0 ≤ y → f y ≤ f x}
  have h0 : 0 ≤ max R 0 := le_max_right _ _
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 h0) hf.continuousOn
  have hne : S.Nonempty := by
    refine ⟨x, hx.1, fun y hy => ?_⟩
    rcases le_total y (max R 0) with h | h
    · exact hmax ⟨hy, h⟩
    · exact (hR y ((le_max_left _ _).trans h)).le.trans (hmax ⟨le_rfl, h0⟩)
  have hb : BddAbove S := by
    refine ⟨R, fun x hx => ?_⟩
    exact le_of_not_gt fun h => (hR x h.le).not_ge (hx.2 0 le_rfl)
  have hc : IsClosed S := by
    change IsClosed (Ici (0 : ℝ) ∩ {x | ∀ y, 0 ≤ y → f y ≤ f x})
    simp only [ofPred_forall]
    exact isClosed_Ici.inter (isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le continuous_const hf)
  exact ⟨hc.csSup_mem hne hb, fun _ hx => le_csSup hb hx⟩


private lemma growthTail {p : ℝ → ℝ} {γ : ℝ} (hp : IsProductionFn p γ) (a b : ℝ) :
    ∀ᶠ e in atTop, p (e + a) - γ * e < b := by
  obtain ⟨c, hc, hh⟩ := hp.growth
  obtain ⟨R, hR⟩ := eventually_atTop.1 hh
  filter_upwards [eventually_ge_atTop (R - a),
    eventually_gt_atTop ((c * a - b) / (γ - c))] with e he he'
  have ht := (div_lt_iff₀ (sub_pos.mpr hc)).mp he'
  nlinarith [hR (e+a) (by linarith)]

private lemma increments {p : ℝ → ℝ} {γ : ℝ} (hp : IsProductionFn p γ)
    {x y a b : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (ha : 0 ≤ a) (hab : a ≤ b) :
    p (y+b) - p (x+b) ≤ p (y+a) - p (x+a) := by
  let f := fun z => p (z+b) - p (z+a)
  have hd (z : ℝ) : HasDerivAt f (deriv p (z+b) - deriv p (z+a)) z := by
    simpa [f, Function.comp_def] using!
      (((hp.diff (z+b)).hasDerivAt.comp z ((hasDerivAt_id' z).add_const b)).sub
        ((hp.diff (z+a)).hasDerivAt.comp z ((hasDerivAt_id' z).add_const a)))
  have hf : Differentiable ℝ f := fun z => (hd z).differentiableAt
  have hm : AntitoneOn f (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _) hf.continuous.continuousOn hf.differentiableOn
    intro z hz
    have hz' : 0 ≤ z := interior_subset hz
    rw [(hd z).deriv]
    exact sub_nonpos.2 (hp.concave.antitoneOn_deriv (fun t _ => hp.diff t)
      (add_nonneg hz' ha) (add_nonneg hz' (ha.trans hab)) (by linarith))
  have ht := hm hx (hx.trans hxy) hxy
  unfold f at ht
  linarith

private lemma best {p : ℝ → ℝ} {γ : ℝ} (hp : IsProductionFn p γ)
    {u v q : ℝ} (hv : 0 ≤ v) (hu : v ≤ u) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    let f := fun e => q*p (e+u) + (1-q)*p (e+v) - γ*e
    IsGreatest {e : ℝ | 0 ≤ e ∧ ∀ y, 0 ≤ y → f y ≤ f e} (largestMaximizer f) := by
  intro f
  apply optimizer
  · have hp' := hp.diff.continuous
    unfold f
    fun_prop
  · filter_upwards [growthTail hp u (f 0), eventually_ge_atTop 0] with e he he'
    apply lt_of_le_of_lt _ he
    have hm := hp.mono (add_nonneg he' hv) (add_nonneg he' (hv.trans hu))
      (add_le_add_right hu e)
    change q*p (e+u) + (1-q)*p (e+v) - γ*e ≤ _
    nlinarith [mul_le_mul_of_nonneg_left hm (sub_nonneg.2 hq')]

private lemma compareBest {p : ℝ → ℝ} {γ : ℝ} (hp : IsProductionFn p γ)
    {u v q U V Q : ℝ} (hv : 0 ≤ v) (hu : v ≤ u) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hV : v ≤ V) (hU : u ≤ U) (hUV : V ≤ U) (hQ : q ≤ Q) (hQ' : Q ≤ 1) :
    largestMaximizer (fun e => Q*p (e+U) + (1-Q)*p (e+V) - γ*e) ≤
    largestMaximizer (fun e => q*p (e+u) + (1-q)*p (e+v) - γ*e) := by
  have A := best hp hv hu hq hq'
  have B := best hp (hv.trans hV) hUV (hq.trans hQ) hQ'
  by_contra! h
  apply h.not_ge
  refine A.2 ⟨B.1.1, fun z hz => (A.1.2 z hz).trans ?_⟩
  have i := increments hp A.1.1 h.le (hv.trans hu) hU
  have j := increments hp A.1.1 h.le hv hV
  have k := increments hp A.1.1 h.le hv hu
  linarith only [B.1.2 _ A.1.1, mul_le_mul_of_nonneg_left i (hq.trans hQ),
    mul_le_mul_of_nonneg_left j (sub_nonneg.2 hQ'), mul_le_mul_of_nonneg_left k (sub_nonneg.2 hQ)]

private lemma weights {q v : ℝ} (hv : 1/2 ≤ v) (hv' : v ≤ 1) (hq : q ∈ Icc (0:ℝ) 1) (s : ℝ) :
    0 ≤ sigA (fun _ => v) q s ∧ 0 ≤ sig0 (fun _ => v) q s ∧
    postA (fun _ => v) q s ∈ Icc (0:ℝ) 1 ∧ post0 (fun _ => v) q s ∈ Icc (0:ℝ) 1 := by
  have pos : 0 ≤ v := by linarith
  have a := mul_nonneg hq.1 pos
  have b := mul_nonneg (sub_nonneg.mpr hq.2) (sub_nonneg.mpr hv')
  have c := mul_nonneg hq.1 (sub_nonneg.mpr hv')
  have d := mul_nonneg (sub_nonneg.mpr hq.2) pos
  have sub {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : x / (x+y) ∈ Icc (0:ℝ) 1 := by
    refine ⟨div_nonneg hx (add_nonneg hx hy), ?_⟩
    rcases (add_nonneg hx hy).eq_or_lt with h|h
    · rw [← h, div_zero]; norm_num
    · exact (div_le_iff₀ h).mpr (by linarith)
  exact ⟨add_nonneg a b, add_nonneg c d, sub a b, sub c d⟩

private lemma skill {p : ℝ → ℝ} {γ v a q : ℝ} (hp : IsProductionFn p γ)
    (hv : 1/2 ≤ v) (hv' : v ≤ 1) (ha : 0 ≤ a) (hq : q ∈ Icc (0:ℝ) 1) :
    AntitoneOn (fun s => effortV p γ (fun _ => v) s a q) (Ici 0) := by
  intro s hs t ht hst
  obtain ⟨u,w,A,B⟩ := weights hv hv' hq s
  have c (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) : effort p (fun s a => s+a) γ t a r ≤
      effort p (fun s a => s+a) γ s a r := by
    exact compareBest hp (add_nonneg hs le_rfl) (add_le_add_right ha s) hr.1 hr.2
      (add_le_add_left hst _) (add_le_add_left hst _) (add_le_add_right ha t) le_rfl hr.2
  exact add_le_add (mul_le_mul_of_nonneg_left (c _ A) u) (mul_le_mul_of_nonneg_left (c _ B) w)

private lemma weightPos {N : ℕ} {r : ℕ → ℝ} {μ : ℝ} (hr : ∀ i ∈ Finset.Icc 1 N, 0 < r i)
    (hμ : 0 < μ) {i : ℕ} (hi : i ∈ Finset.Icc 1 N) : 0 < stationary N r μ i := by
  have pos (k : ℕ) (hk : k ∈ Finset.Icc 1 N) : 0 < ∏ j ∈ Finset.Ico 1 k, r j / μ := by
    apply Finset.prod_pos
    intro j hj
    exact div_pos (hr j (by simp only [Finset.mem_Ico, Finset.mem_Icc] at *; omega)) hμ
  exact div_pos (pos i hi) (Finset.sum_pos pos ⟨i, hi⟩)

private lemma sorted {N : ℕ} {s : ℕ → ℝ} (hs : ∀ i, 1 ≤ i → i < N → s i ≤ s (i+1))
    {i k : ℕ} (hi : 1 ≤ i) (hik : i ≤ k) (hk : k ≤ N) : s i ≤ s k := by
  induction k, hik using Nat.le_induction with
  | base => exact le_rfl
  | succ k hik ih => exact (ih (by omega)).trans (hs k (by omega) (by omega))

theorem solution (p : ℝ → ℝ) (γ v0 : ℝ) (lam : ℝ → ℝ) (hγ : 0 < γ)
    (hp : IsProductionFn p γ) (hlam : ∀ e, 0 ≤ e → 0 < lam e) (hlam' : StrictMonoOn lam (Ici 0))
    (hv0 : 1 / 2 ≤ v0) (hv1 : v0 ≤ 1) :
    ∀ abar q : ℝ, 0 ≤ abar → 0 ≤ q → q ≤ 1 → ∀ μ : ℝ, 0 < μ → ∀ (N : ℕ) (s : ℕ → ℝ),
      IsSkillSet N s → IsUnimodal N (piV p γ (fun _ => v0) lam μ abar q N s) := by
  intro a q ha hq hq' μ hμ N s hS
  let r := fun i => lam (effortV p γ (fun _ => v0) (s i) a q)
  have hs (i : ℕ) (hi : i ∈ Finset.Icc 1 N) : 0 ≤ s i := hS.2.1.trans
    (sorted (fun j h1 h2 => (hS.2.2 j h1 h2).le) le_rfl (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2)
  have he (i : ℕ) (hi : i ∈ Finset.Icc 1 N) : 0 ≤ effortV p γ (fun _ => v0) (s i) a q := by
    obtain ⟨u,w,A,B⟩ := weights hv0 hv1 ⟨hq,hq'⟩ (s i)
    have pos (z : ℝ) (hz : z ∈ Icc (0:ℝ) 1) : 0 ≤ effort p (fun s a => s+a) γ (s i) a z :=
      (best hp (add_nonneg (hs i hi) le_rfl) (add_le_add_right ha (s i)) hz.1 hz.2).1.1
    exact add_nonneg (mul_nonneg u (pos _ A)) (mul_nonneg w (pos _ B))
  have hr (i : ℕ) (hi : i ∈ Finset.Icc 1 N) : 0 < r i := hlam _ (he i hi)
  have recu (i : ℕ) (hi : 1 ≤ i) : stationary N r μ (i+1) = stationary N r μ i * (r i / μ) := by
    unfold stationary
    rw [Finset.prod_Ico_succ_top hi]
    ring
  let S := (Finset.Icc 1 N).filter (fun i => i = N ∨ r i ≤ μ)
  have hne : S.Nonempty := ⟨N, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hS.1, le_rfl⟩, Or.inl rfl⟩⟩
  let k := S.min' hne
  obtain ⟨hk,hm⟩ := Finset.mem_filter.mp (S.min'_mem hne)
  change IsUnimodal N (stationary N r μ)
  refine ⟨k,hk,?_,?_⟩
  · intro i hi
    have hi' : i ∈ Finset.Icc 1 N := by simp only [Finset.mem_Ico,Finset.mem_Icc] at hi hk ⊢; omega
    have h : μ ≤ r i := by
      by_contra! hl
      exact (Finset.mem_Ico.mp hi).2.not_ge (S.min'_le _ (Finset.mem_filter.mpr ⟨hi',Or.inr hl.le⟩))
    rw [recu i (Finset.mem_Ico.mp hi).1]
    exact le_mul_of_one_le_right (weightPos hr hμ hi').le ((one_le_div hμ).2 h)
  · intro i hi
    have hi' : i ∈ Finset.Icc 1 N := by simp only [Finset.mem_Ico,Finset.mem_Icc] at hi hk ⊢; omega
    have hki := (Finset.mem_Ico.mp hi).1
    have hkn := hki.trans_lt (Finset.mem_Ico.mp hi).2
    have hle := sorted (fun j h1 h2 => (hS.2.2 j h1 h2).le) (Finset.mem_Icc.mp hk).1 hki (Finset.mem_Icc.mp hi').2
    have h : r i ≤ μ := (hlam'.monotoneOn (he i hi') (he k hk)
      (skill hp hv0 hv1 ha ⟨hq,hq'⟩ (hs k hk) (hs i hi') hle)).trans (hm.resolve_left hkn.ne)
    rw [recu i (Finset.mem_Icc.mp hi').1]
    exact mul_le_of_le_one_right (weightPos hr hμ hi').le ((div_le_one hμ).2 h)
