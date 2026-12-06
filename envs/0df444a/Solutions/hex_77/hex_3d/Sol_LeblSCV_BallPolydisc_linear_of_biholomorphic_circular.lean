-- Prove2me | solution 1 for LeblSCV.BallPolydisc.linear_of_biholomorphic_circular
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T01:19:54.82282+00:00
-- url     : https://prove2.me/submissions/e6b91e3d-827c-44a6-8261-469e04658b7c

import Mathlib
import Definitions.hex_fe.hex_0d.Def_LeblSCV_BallPolydisc_IsCircularDomain
import Definitions.hex_ad.hex_be.Def_LeblSCV_BallPolydisc_IsBiholomorphicMap
import Theorems.hex_49.hex_bf.Thm_LeblSCV_Holomorphic_identity_theorem
open Set Metric Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma flat_dist {a x y : E} {R D : ℝ} (hR : 0 < R) (hD : 0 < D) {r : ℝ}
    (hr : 0 < r) (small : 2*r ≤ R) (tiny : 16*D*r ≤ R^2) {m : ℕ} {g : E → E}
    (hd : DifferentiableOn ℂ g (ball a R)) (der : HasFDerivAt g (0 : E →L[ℂ] E) a)
    (bounded : MapsTo g (ball a R) (closedBall (g a) (m*D)))
    (hx : x ∈ ball a (r/2)) (hy : y ∈ ball a (r/2)) : dist (g y) (g x) ≤ (m/2 : ℝ) * dist y x := by
  have quad (z : E) (hz : dist z a < 2*r) : dist (g z) (g a) ≤ m*D*(2*r/R)^2 := by
    have h := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO (n:=1) hd bounded (by simpa using der.isLittleO.norm_right) (mem_ball.mpr (hz.trans_le small))
    exact h.trans (by gcongr)
  have sub : ball x r ⊆ ball a (2*r) := by intro z hz; exact (dist_triangle z x a).trans_lt (by have := mem_ball.mp hx; have := mem_ball.mp hz; linarith)
  have bound : MapsTo g (ball x r) (closedBall (g x) (2*(m*D*(2*r/R)^2))) := by
    intro z hz; apply (dist_triangle_right ..).trans; have hh := quad _ (sub hz); have hh' := quad x (by have := mem_ball.mp hx; linarith); linarith
  have yx : y ∈ ball x r := (dist_triangle_right ..).trans_lt (by have := mem_ball.mp hx; have := mem_ball.mp hy; linarith)
  have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball (hd.mono (sub.trans (ball_subset_ball small))) bound yx
  apply h.trans; apply mul_le_mul_of_nonneg_right _ dist_nonneg
  have minor := mul_le_mul_of_nonneg_left tiny (show 0 ≤ (m:ℝ)*r by positivity)
  calc
    2 * (m * D * (2*r/R)^2) / r = ((m:ℝ) * (16*D*r)) / (2*R^2) := by field_simp; ring
    _ ≤ ((m:ℝ) * R^2) / (2*R^2) := by gcongr
    _ = m/2 := by field_simp

private lemma fixed_near {U : Set E} (ho : IsOpen U) (hb : Bornology.IsBounded U) {a : E} (ha : a ∈ U) {f : E → E} (hf : DifferentiableOn ℂ f U) (maps : MapsTo f U U) (fix : f a = a) (der : HasFDerivAt f (ContinuousLinearMap.id ℂ E) a) : f =ᶠ[𝓝 a] id := by
  classical
  obtain ⟨D,hD,diam⟩ := (Metric.isBounded_iff_exists_ge 1).mp hb
  obtain ⟨R,hR,sub⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds ha)
  let r := min (R/2) (R^2/(16*D))
  have dp : 0 < D := by linarith
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have small : 2*r ≤ R := by have := min_le_left (R/2) (R^2/(16*D)); dsimp [r]; linarith
  have tiny : 16*D*r ≤ R^2 := by have h := (le_div_iff₀ (show 0 < 16*D by positivity)).mp (min_le_right (R/2) (R^2/(16*D))); simpa [r,mul_comm] using h
  let g (m : ℕ) (z : E) := ∑ k ∈ Finset.range m, (f^[k] z - z)
  have ga (m) : g m a = 0 := by apply Finset.sum_eq_zero; intro k _; exact sub_eq_zero.mpr ((show Function.IsFixedPt f a from fix).iterate k)
  have gd (m) : DifferentiableOn ℂ (g m) (ball a R) := by apply DifferentiableOn.fun_sum; intro k hk; exact ((hf.iterate maps k).sub differentiableOn_id).mono sub
  have gz (m : ℕ) : HasFDerivAt (g m) (0 : E →L[ℂ] E) a := by
    have each (k : ℕ) : HasFDerivAt (fun z => f^[k] z - z) (0 : E →L[ℂ] E) a := by simpa [Pi.sub_def,← ContinuousLinearMap.one_def] using (der.iterate fix k).sub (hasFDerivAt_id (𝕜:=ℂ) a)
    simpa only [g, Finset.sum_const_zero] using HasFDerivAt.fun_sum (fun k (_ : k ∈ Finset.range m) => each k)
  have bound (m) : MapsTo (g m) (ball a R) (closedBall (g m a) (m*D)) := by
    intro z hz; rw [ga,mem_closedBall,dist_zero_right]; calc
      _ ≤ ∑ k ∈ Finset.range m, ‖f^[k] z - z‖ := norm_sum_le ..
      _ ≤ ∑ _k ∈ Finset.range m, D := Finset.sum_le_sum (fun k _ => by simpa [dist_eq_norm] using diam (maps.iterate k (sub hz)) (sub hz))
      _ = _ := by simp
  have tel (m : ℕ) (z : E) : g m (f z) - g m z = f^[m] z - z - m • (f z - z) := by
    induction m with
    | zero => simp [g]
    | succ m ih => simp only [g,Finset.sum_range_succ,Function.iterate_succ_apply,succ_nsmul] at *; abel_nf at *; linear_combination (norm := abel) ih
  have hx := ball_mem_nhds a (show 0 < r/2 by positivity)
  have fx : ∀ᶠ x in 𝓝 a, f x ∈ ball a (r/2) := der.continuousAt.tendsto (by simpa only [fix] using hx : ball a (r/2) ∈ 𝓝 (f a))
  filter_upwards [hx,fx,ho.mem_nhds ha] with z hz hfz zu
  change f z = z; by_contra hn
  have pos := dist_pos.mpr hn
  obtain ⟨m,hm⟩ := exists_nat_gt (2*D/(dist (f z) z)); have large := (div_lt_iff₀ pos).mp hm
  have lip := flat_dist hR dp hr small tiny (gd m) (gz m) (bound m) hz hfz
  have sumid : m • (f z - z) = (f^[m] z - z) - (g m (f z) - g m z) := by rw [tel]; abel
  have hnorm := norm_sub_le (f^[m] z - z) (g m (f z) - g m z); rw [← sumid,← Nat.cast_smul_eq_nsmul ℂ,norm_smul,Complex.norm_natCast] at hnorm
  simp only [← dist_eq_norm] at hnorm
  linarith [diam (maps.iterate m zu) zu]

private lemma hol_of_diff {n : ℕ} {U : Set (Fin n → ℂ)} (ho : IsOpen U) {h : (Fin n → ℂ) → ℂ} (hd : DifferentiableOn ℂ h U) : LeblSCV.Holomorphic.IsHolomorphicOn h U := by
  classical
  constructor
  · intro p hp; have ct := (hd.differentiableAt (ho.mem_nhds hp)).continuousAt.norm
    let N := {z | ‖h z‖ < ‖h p‖ + 1}; refine ⟨N,ct (Iio_mem_nhds (by linarith)),‖h p‖+1,fun z hz => hz.1.le⟩
  · intro z hz k
    have d : Differentiable ℂ (fun ξ : ℂ => Function.update z k (z k + ξ)) := by
      apply differentiable_pi.mpr; intro j; by_cases eq : j=k <;> simp [Function.update,eq] <;> fun_prop
    apply DifferentiableAt.comp (x := (0:ℂ)) _ (d _); simpa using hd.differentiableAt (ho.mem_nhds hz)

private theorem cartan_local {n : ℕ} (U : Set (Fin n → ℂ)) (hUo : IsOpen U) (hUc : IsConnected U) (hUb : Bornology.IsBounded U) (a : Fin n → ℂ) (ha : a ∈ U) (f : (Fin n → ℂ) → (Fin n → ℂ)) (hf : DifferentiableOn ℂ f U) (hfU : Set.MapsTo f U U) (hfa : f a = a) (hDf : fderiv ℂ f a = ContinuousLinearMap.id ℂ (Fin n → ℂ)) : ∀ z ∈ U, f z = z := by
  have der := (hf.differentiableAt (hUo.mem_nhds ha)).hasFDerivAt
  rw [hDf] at der
  have near := fixed_near hUo hUb ha hf hfU hfa der
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (inter_mem near (hUo.mem_nhds ha))
  intro z hz; ext i; apply sub_eq_zero.mp
  apply LeblSCV.Holomorphic.identity_theorem hUo hUc (f := fun z => f z i - z i) (hol_of_diff hUo ?_) isOpen_ball (nonempty_ball.mpr hr) (fun x hx => (sub hx).2) _ z hz
  · exact ((differentiable_apply i).comp_differentiableOn hf).sub (differentiable_apply i).differentiableOn
  · intro x hx; change f x i - x i = 0; rw [show f x = x from (sub hx).1,sub_self]

open LeblSCV.BallPolydisc
private lemma rotation_eq {n : ℕ} {U V : Set (Fin n → ℂ)} (hU : IsCircularDomain U) (hV : IsCircularDomain V) (hb : Bornology.IsBounded U) (hu : 0 ∈ U) (hv : 0 ∈ V) {f : (Fin n → ℂ) → (Fin n → ℂ)} (hf : IsBiholomorphicMap f U V) (fz : f 0 = 0) (c : ℂ) (hc : ‖c‖ = 1) : ∀ z ∈ U, f (c • z) = c • f z := by
  obtain ⟨df,bf,g,dg,inv⟩ := hf
  have gz : g 0 = 0 := by simpa [fz] using inv.1 hu
  have gm : MapsTo g V U := by intro y hy; obtain ⟨x,hx,rfl⟩ := bf.2.2 hy; rwa [inv.1 hx]
  let A := fderiv ℂ f 0; let B := fderiv ℂ g 0
  have af : HasFDerivAt f A 0 := (df.differentiableAt (hU.1.mem_nhds hu)).hasFDerivAt
  have bg : HasFDerivAt g B 0 := (dg.differentiableAt (hV.1.mem_nhds hv)).hasFDerivAt
  have ba : B.comp A = ContinuousLinearMap.id ℂ _ := by
    have same : HasFDerivAt id (B.comp A) (0 : Fin n → ℂ) := ((show HasFDerivAt g B (f 0) by rw [fz]; exact bg).comp 0 af).congr_of_eventuallyEq (by filter_upwards [hU.1.mem_nhds hu] with x hx; exact (inv.1 hx).symm)
    exact same.unique (hasFDerivAt_id _)
  have rotate {W : Set (Fin n → ℂ)} (hW : IsCircularDomain W) (k : ℂ) (hk : ‖k‖ = 1) : MapsTo (k • ·) W W := by
    intro z hz; have e := Complex.norm_mul_exp_arg_mul_I k; rw [hk] at e; have e' : Complex.exp ((k.arg:ℂ)*Complex.I) = k := by simpa using e
    simpa only [e'] using hW.2.2 z hz k.arg
  have cn : c ≠ 0 := by intro eq; simp [eq] at hc
  have cu := rotate hU c hc; have cv := rotate hV c⁻¹ (by simp [hc])
  let F (z : Fin n → ℂ) := g (c⁻¹ • f (c • z))
  have dF : DifferentiableOn ℂ F U := dg.comp ((df.comp (differentiableOn_id.const_smul c) cu).const_smul c⁻¹) (cv.comp (bf.1.comp cu))
  have maps : MapsTo F U U := gm.comp (cv.comp (bf.1.comp cu))
  have at0 (k : ℂ) : HasFDerivAt (fun z : Fin n → ℂ => k • z) (k • ContinuousLinearMap.id ℂ _) 0 := (hasFDerivAt_id (𝕜:=ℂ) _).const_smul k
  have sub := ((show HasFDerivAt f A (c • 0) by simpa using af).comp 0 (at0 c)).const_smul c⁻¹
  have deriv := (show HasFDerivAt g B (c⁻¹ • f (c • 0)) by simpa [fz] using bg).comp 0 sub
  have deriv' : HasFDerivAt F (ContinuousLinearMap.id ℂ _) 0 := by
    have eq : B.comp (c⁻¹ • (A.comp (c • ContinuousLinearMap.id ℂ _))) = ContinuousLinearMap.id ℂ _ := by
      ext x i; have e := DFunLike.congr_fun ba x; change B (A x) = x at e; simpa [smul_smul,cn] using congrFun e i
    rw [← eq]; exact deriv
  intro z hz
  have fix := cartan_local U hU.1 hU.2.1 hb 0 hu F dF maps (by simp [F,fz,gz]) deriv'.fderiv z hz
  have h2 := congrArg f fix
  change f (g (c⁻¹ • f (c • z))) = f z at h2
  rw [inv.2 (cv (bf.1 (cu hz)))] at h2
  simpa [smul_smul,cn] using congrArg (c • ·) h2

theorem solution {n : ℕ} (U V : Set (Fin n → ℂ)) (hU : IsCircularDomain U) (hV : IsCircularDomain V) (hUb : Bornology.IsBounded U) (_hVb : Bornology.IsBounded V) (hU0 : 0 ∈ U) (hV0 : 0 ∈ V) (f : (Fin n → ℂ) → (Fin n → ℂ)) (hf : IsBiholomorphicMap f U V) (hf0 : f 0 = 0) : ∃ L : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ), ∀ z ∈ U, f z = L z := by
  classical
  let A := fderiv ℂ f 0
  have dA : HasFDerivAt f A 0 := (hf.1.differentiableAt (hU.1.mem_nhds hU0)).hasFDerivAt
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (hU.1.mem_nhds hU0)
  have localEq (z : Fin n → ℂ) (hz : z ∈ ball 0 r) : f z = A z := by
    let g (c : ℂ) := f (c • z) - c • f z
    have dl (c : ℂ) : HasDerivAt (fun w : ℂ => w • z) z c := by simpa using (hasDerivAt_id c).smul_const z
    have maps {c : ℂ} (hc : c ∈ closedBall 0 1) : c • z ∈ U := by
      apply sub; rw [mem_ball_zero_iff] at hz ⊢; rw [norm_smul]; apply lt_of_le_of_lt _ hz
      simpa using mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.mp hc) (norm_nonneg z)
    have d (c : ℂ) (hc : c ∈ closedBall 0 1) : DifferentiableAt ℂ g c := ((hf.1.differentiableAt (hU.1.mem_nhds (maps hc))).comp c (dl c).differentiableAt).sub ((hasDerivAt_id c).smul_const (f z)).differentiableAt
    have reg : DiffContOnCl ℂ g (ball 0 1) := ⟨fun c hc => (d c (ball_subset_closedBall hc)).differentiableWithinAt,fun c hc => (d c (closure_ball_subset_closedBall hc)).continuousAt.continuousWithinAt⟩
    have van : g =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [ball_mem_nhds (0:ℂ) (zero_lt_one)] with c hc
      apply norm_eq_zero.mp; apply le_antisymm _ (norm_nonneg _); apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball reg _ (subset_closure hc)
      intro w hw; have unit : ‖w‖ = 1 := by simpa [mem_sphere] using frontier_ball_subset_sphere hw
      simp [g,rotation_eq hU hV hUb hU0 hV0 hf hf0 w unit z (sub hz)]
    have der : HasDerivAt g (A z - f z) 0 := by
      have a' : HasFDerivAt f A ((0:ℂ) • z) := by simpa using dA
      simpa [g,Pi.sub_def,Function.comp_def] using (a'.comp_hasDerivAt 0 (dl 0)).sub ((hasDerivAt_id (0:ℂ)).smul_const (f z))
    exact (sub_eq_zero.mp (der.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq van))).symm
  refine ⟨A.toLinearMap,?_⟩
  intro z hz; ext i; apply sub_eq_zero.mp
  apply LeblSCV.Holomorphic.identity_theorem hU.1 hU.2.1 (f := fun z => f z i - A z i) (hol_of_diff hU.1 ?_) isOpen_ball (nonempty_ball.mpr hr) sub _ z hz
  · exact ((differentiable_apply i).comp_differentiableOn hf.1).sub ((differentiable_apply i).comp A.differentiable).differentiableOn
  · intro x hx; simp [localEq x hx]
