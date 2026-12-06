-- Prove2me | solution 1 for LeblSCV.Holomorphic.locally_uniform_limit_holomorphic
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T01:30:32.743458+00:00
-- url     : https://prove2.me/submissions/a5fd1221-7e3f-4b3f-b6bb-ded2099de695

import Mathlib
import Definitions.hex_b4.hex_31.Def_LeblSCV_Holomorphic_IsHolomorphicOn
import Definitions.hex_1d.hex_92.Def_LeblSCV_Holomorphic_wirtingerIter
import Theorems.hex_b2.hex_e4.Thm_LeblSCV_Holomorphic_holomorphic_contDiff_and_wirtinger_holomorphic
open Set Filter Topology Metric Complex LeblSCV.Holomorphic
private def coord {n : ℕ} (z : Fin n → ℂ) (k : Fin n) (w : ℂ) := Function.update z k (z k + w)
private lemma coord_cont {n : ℕ} (z : Fin n → ℂ) (k : Fin n) : Continuous (coord z k) := by
  classical
  apply continuous_pi; intro j; by_cases eq : j=k <;> simp [coord,Function.update,eq] <;> fun_prop
private lemma coord_diff {n : ℕ} {U : Set (Fin n → ℂ)} {f : (Fin n → ℂ) → ℂ} (hf : IsHolomorphicOn f U) (z : Fin n → ℂ) (k : Fin n) {w : ℂ} (hw : coord z k w ∈ U) : DifferentiableAt ℂ (f ∘ coord z k) w := by
  let l (t : ℂ) := t-w
  have atw : DifferentiableAt ℂ (f ∘ coord (coord z k w) k) (l w) := by change DifferentiableAt ℂ _ (w-w); rw [sub_self]; exact hf.2 _ hw k
  have dl : DifferentiableAt ℂ l w := differentiableAt_id.sub_const _
  have eq : f ∘ coord z k = (f ∘ coord (coord z k w) k) ∘ l := by
    funext t; apply congrArg f; ext j; by_cases e : j=k <;> simp [coord,Function.update,e,l] <;> ring
  rw [eq]; exact atw.comp w dl
private lemma wir_der {n : ℕ} {U : Set (Fin n → ℂ)} {f : (Fin n → ℂ) → ℂ} (hf : IsHolomorphicOn f U) {z : Fin n → ℂ} (hz : z ∈ U) (k : Fin n) : wirtinger k f z = deriv (f ∘ coord z k) 0 := by
  let h := f ∘ coord z k
  have d : HasDerivAt h (deriv h 0) (0:ℂ) := (hf.2 z hz k).hasDerivAt
  have dx := (show HasDerivAt h (deriv h 0) ((0:ℝ):ℂ) by simpa using d).comp_ofReal.deriv
  have dyi := (show HasDerivAt h (deriv h 0) ((0:ℂ)*I) by simpa using d).comp 0 ((hasDerivAt_id (0:ℂ)).mul_const I)
  have dy := (show HasDerivAt (fun w : ℂ => h (w*I)) (deriv h 0 * I) ((0:ℝ):ℂ) by simpa [Function.comp_def] using dyi).comp_ofReal.deriv
  change (1/2:ℂ) * (deriv (fun t : ℝ => h (t:ℂ)) 0 - I * deriv (fun t : ℝ => h ((t:ℂ)*I)) 0) = deriv h 0
  rw [dx,dy]; linear_combination (norm := ring) -(deriv h 0 / 2) * Complex.I_mul_I

private lemma holo_limit {n : ℕ} {U : Set (Fin n → ℂ)} (ho : IsOpen U) {F : ℕ → (Fin n → ℂ) → ℂ} {f : (Fin n → ℂ) → ℂ} (h : TendstoLocallyUniformlyOn F f atTop U) (hF : ∀ m, IsHolomorphicOn (F m) U) : IsHolomorphicOn f U := by
  have cf : ContinuousOn f U := h.continuousOn ((Eventually.of_forall (fun m => (holomorphic_contDiff_and_wirtinger_holomorphic ho (hF m)).1.continuousOn)) : ∀ᶠ m in atTop, ContinuousOn (F m) U).frequently
  constructor
  · intro z hz; have ct := (cf.continuousAt (ho.mem_nhds hz)).norm; exact ⟨_,ct (Iio_mem_nhds (by linarith : ‖f z‖ < ‖f z‖+1)),_,fun x hx => hx.1.le⟩
  · intro z hz k; let W := coord z k ⁻¹' U; have op : IsOpen W := ho.preimage (coord_cont z k); have mem : 0 ∈ W := by simpa [W,coord] using hz
    apply ((h.comp (coord z k) (t:=W) (fun _ h => h) (coord_cont z k).continuousOn).differentiableOn _ op).differentiableAt (op.mem_nhds mem)
    exact Eventually.of_forall (fun m w hw => (coord_diff (hF m) z k hw).differentiableWithinAt)

private lemma deriv_step {n : ℕ} {U : Set (Fin n → ℂ)} (ho : IsOpen U) {F : ℕ → (Fin n → ℂ) → ℂ} {f : (Fin n → ℂ) → ℂ} (h : TendstoLocallyUniformlyOn F f atTop U) (hF : ∀ m, IsHolomorphicOn (F m) U) (k : Fin n) : TendstoLocallyUniformlyOn (fun m => wirtinger k (F m)) (wirtinger k f) atTop U := by
  have hf := holo_limit ho h hF
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact ho] at h ⊢
  intro K hKU hK
  obtain ⟨r,hr,sub⟩ := hK.exists_cthickening_subset_open ho hKU
  have compact : IsCompact (cthickening r K) := isCompact_of_isClosed_isBounded isClosed_cthickening hK.isBounded.cthickening
  apply Metric.tendstoUniformlyOn_iff.mpr; intro ε he
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (h _ sub compact) (ε*r/2) (by positivity)] with m hm
  intro z hz
  have thick {w : ℂ} (hw : w ∈ closedBall 0 r) : coord z k w ∈ cthickening r K := by
    apply mem_cthickening_of_dist_le _ z _ _ hz; apply (dist_pi_le_iff hr.le).mpr; intro j
    by_cases eq : j=k <;> simp [coord,Function.update,eq,dist_eq_norm,hr.le] at *
    exact hw
  let d := (f ∘ coord z k) - (F m ∘ coord z k)
  have dd {w : ℂ} (hw : w ∈ closedBall 0 r) : DifferentiableAt ℂ d w := (coord_diff hf z k (sub (thick hw))).sub (coord_diff (hF m) z k (sub (thick hw)))
  have reg : DiffContOnCl ℂ d (ball 0 r) := ⟨fun w hw => (dd (ball_subset_closedBall hw)).differentiableWithinAt, fun w hw => (dd (closure_ball_subset_closedBall hw)).continuousAt.continuousWithinAt⟩
  have est := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr reg (C:= ε*r/2) (fun w hw => by simpa [d,Pi.sub_def,dist_eq_norm] using (hm _ (thick (sphere_subset_closedBall hw))).le)
  rw [wir_der hf (hKU hz),wir_der (hF m) (hKU hz),dist_eq_norm]
  have z0 : coord z k 0 ∈ U := by simpa [coord] using hKU hz
  have eq : deriv d 0 = _ := deriv_sub (coord_diff hf z k z0) (coord_diff (hF m) z k z0)
  rw [← eq]; exact est.trans_lt ((div_lt_iff₀ hr).mpr (by nlinarith [mul_pos he hr]))

theorem solution {n : ℕ} {U : Set (Fin n → ℂ)} (hU : IsOpen U) (F : ℕ → (Fin n → ℂ) → ℂ) (f : (Fin n → ℂ) → ℂ) (hconv : ∀ K ⊆ U, IsCompact K → TendstoUniformlyOn F f atTop K) (hF : ∀ ℓ, IsHolomorphicOn (F ℓ) U) : IsHolomorphicOn f U ∧ ∀ α : Fin n → ℕ, ∀ K ⊆ U, IsCompact K → TendstoUniformlyOn (fun ℓ => wirtingerIter α (F ℓ)) (wirtingerIter α f) atTop K := by
  let P (op : ((Fin n → ℂ) → ℂ) → (Fin n → ℂ) → ℂ) := (∀ m, IsHolomorphicOn (op (F m)) U) ∧ TendstoLocallyUniformlyOn (fun m => op (F m)) (op f) atTop U
  have base : P id := ⟨hF,(tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mpr hconv⟩
  have step {op} (ok : P op) (k : Fin n) : P (wirtinger k ∘ op) := ⟨fun m => (holomorphic_contDiff_and_wirtinger_holomorphic hU (ok.1 m)).2 k,deriv_step hU ok.2 ok.1 k⟩
  refine ⟨holo_limit hU base.2 hF,?_⟩; intro α
  have iter {op} (good : P op) (k : Fin n) (j : ℕ) : P ((wirtinger k)^[j] ∘ op) := by induction j with | zero => exact good | succ j ih => simpa only [Function.iterate_succ',Function.comp_assoc] using step ih k
  have fold (l : List (Fin n)) : P (fun g => l.foldr (fun k h => (wirtinger k)^[α k] h) g) := by induction l with | nil => exact base | cons k l ih => exact iter (op:=fun g => l.foldr (fun k h => (wirtinger k)^[α k] h) g) ih k (α k)
  exact (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp (fold (List.finRange n)).2
