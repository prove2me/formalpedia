-- Prove2me | solution 1 for PINNNeuralTangent.ntk_constant_during_training
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T18:17:21.851635+00:00
-- url     : https://prove2.me/submissions/72b3f225-5ba3-4884-8104-562257fa2767

import Mathlib
import Definitions.hex_80.hex_08.Def_PINNNeuralTangent_Basic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ContDiff

namespace PINNNeuralTangent

theorem _root_.solution (σ : ℝ → ℝ) (hσ : ActivationBounded4 σ)
    {Nb Nr : ℕ} (a b : ℝ) (xb : Fin Nb → ℝ) (xr : Fin Nr → ℝ) (hdata : IsModelData a b xb xr)
    (g f : ℝ → ℝ) (T : ℝ) (hT : 0 < T) (θ : (N : ℕ) → ℝ → PIdx N → ℝ)
    (hflow : ∀ N, IsGradFlow (modelLoss σ xb xr g f) (θ N) T)
    (h1 : ParamsUnifBounded T θ)
    (h2 : ResidualAbsSumBound σ xb xr g f T θ) :
    ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ t ∈ Set.Icc 0 T,
      specNorm (modelNTK σ xb xr (θ N t) - modelNTK σ xb xr (θ N 0)) ≤ ε := by
  classical
  have cs {I : Type} [Fintype I] (u v : I → ℝ) :
      |∑ i, u i*v i| ≤ l2norm u * l2norm v := by
    have H := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
    have hu : 0 ≤ ∑ i, u i^2 := by positivity
    have hv : 0 ≤ ∑ i, v i^2 := by positivity
    rw [l2norm, l2norm, ← Real.sqrt_mul hu]
    rw [Real.le_sqrt (abs_nonneg _) (mul_nonneg hu hv), sq_abs]
    exact H
  have matrix_bound {I : Type} [Fintype I] (A : Matrix I I ℝ) (d : ℝ) (hd : 0 ≤ d)
      (entries : ∀ i j, |A i j| ≤ d) : specNorm A ≤ Fintype.card I * d := by
    have row (i : I) : l2norm (A i) ≤ Real.sqrt (Fintype.card I) * d := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      calc
        _ ≤ ∑ _ : I, d^2 := Finset.sum_le_sum fun j _ => by
          nlinarith [sq_abs (A i j), mul_self_le_mul_self (abs_nonneg _) (entries i j)]
        _ = _ := by simp [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    apply csSup_le
    · exact ⟨_, ⟨0, by simp [l2norm], rfl⟩⟩
    rintro _ ⟨v, hv, rfl⟩
    change l2norm v ≤ 1 at hv
    have point (i : I) : |A.mulVec v i| ≤ Real.sqrt (Fintype.card I) * d := by
      calc
        _ ≤ l2norm (A i) * l2norm v := cs _ _
        _ ≤ (Real.sqrt (Fintype.card I) * d) * 1 :=
          mul_le_mul (row i) hv (Real.sqrt_nonneg _) (by positivity)
        _ = _ := mul_one _
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    calc
      _ ≤ ∑ _ : I, (Real.sqrt (Fintype.card I) * d)^2 := Finset.sum_le_sum fun i _ => by
        nlinarith [sq_abs (A.mulVec v i), mul_self_le_mul_self (abs_nonneg _) (point i)]
      _ = _ := by simp [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
  obtain ⟨hs, S, hS, bs⟩ := hσ
  obtain ⟨B, hB, bθ⟩ := h1
  have ds (k : ℕ) (z : ℝ) : HasDerivAt (iteratedDeriv k σ) (iteratedDeriv (k+1) σ z) z := by
    rw [iteratedDeriv_succ]
    exact (hs.differentiable_iteratedDeriv k (ENat.natCast_lt_of_coe_top_le_withTop le_rfl k) z).hasDerivAt
  have chain (k : ℕ) (w b y : ℝ) : HasDerivAt
      (fun z => iteratedDeriv k σ (w*z+b)) (iteratedDeriv (k+1) σ (w*y+b)*w) y := by
    simpa [Function.comp_def] using (ds k (w*y+b)).comp y
      (((hasDerivAt_id y).const_mul w).add_const b)
  have xx {N : ℕ} (q : PIdx N → ℝ) (x : ℝ) : netUxx σ q x =
      (1/Real.sqrt N) * ∑ j, q (idxW1 j) * (iteratedDeriv 2 σ (q (idxW0 j)*x+q (idxB0 j))*q (idxW0 j))*q (idxW0 j) := by
    have d1 : deriv (fun y => netU σ q y) = fun y =>
        (1/Real.sqrt N) * ∑ j, q (idxW1 j) * (iteratedDeriv 1 σ (q (idxW0 j)*y+q (idxB0 j))*q (idxW0 j)) := by
      funext y
      simpa [netU] using (((HasDerivAt.fun_sum (u := Finset.univ) (fun j _ =>
        (chain 0 (q (idxW0 j)) (q (idxB0 j)) y).const_mul (q (idxW1 j)))).const_mul
          (1/Real.sqrt N)).add_const (q idxB1)).deriv
    rw [netUxx, d1]
    convert ((HasDerivAt.fun_sum (u := Finset.univ) (fun j _ =>
      (((chain 1 (q (idxW0 j)) (q (idxB0 j)) x).mul_const (q (idxW0 j))).const_mul
        (q (idxW1 j))))).const_mul (1/Real.sqrt N)).deriv using 1 <;>
      simp only [mul_assoc]
  obtain ⟨D,hD,bd⟩ := h2
  have component (N : ℕ) (p : PIdx N) (s : ℝ) (hs : s ∈ Set.Icc 0 T) :=
    hasDerivWithinAt_pi.mp (hflow N s hs) p
  have integrate_velocity (z v e : ℝ → ℝ) (t : ℝ) (ht : t ∈ Set.Icc 0 T)
      (hz : ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt z (v s) (Set.Icc 0 T) s)
      (he : ContinuousOn e (Set.Icc 0 T)) (hb : ∀ s ∈ Set.Icc 0 T, |v s| ≤ e s) :
      |z t - z 0| ≤ ∫ s in (0 : ℝ)..t, e s := by
    have sub : Set.Icc 0 t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right ht.2
    have hc : ContinuousOn z (Set.Icc 0 t) := fun s hs =>
      (hz s (sub hs)).continuousWithinAt.mono sub
    have hd (s) (hs : s ∈ Set.Ioo 0 t) : HasDerivWithinAt z (v s) (Set.Ioi s) s := by
      exact ((hz s ⟨hs.1.le, hs.2.le.trans ht.2⟩).hasDerivAt
        (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))).hasDerivWithinAt
    have hi : IntegrableOn e (Set.Icc 0 t) volume := (he.mono sub).integrableOn_Icc
    have upper := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le ht.1 hc hd hi
      fun s hs => (le_abs_self _).trans (hb s (sub ⟨hs.1.le,hs.2.le⟩))
    have lower := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le ht.1 hc.fun_neg
      (fun s hs => (hd s hs).neg) hi
      (fun s hs => (neg_le_abs _).trans (hb s (sub ⟨hs.1.le,hs.2.le⟩)))
    exact abs_le.mpr ⟨by linarith, upper⟩
  have grads : ∃ (C : ℝ) (N₀ : ℕ), ∀ N ≥ N₀, ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc a b, ∀ k : Fin N,
      |pd (fun θ' => netU σ θ' x) (θ N t) (idxW0 k)| ≤ C / Real.sqrt N ∧
      |pd (fun θ' => netU σ θ' x) (θ N t) (idxW1 k)| ≤ C / Real.sqrt N ∧
      |pd (fun θ' => netU σ θ' x) (θ N t) (idxB0 k)| ≤ C / Real.sqrt N ∧
      |pd (fun θ' => netUxx σ θ' x) (θ N t) (idxW0 k)| ≤ C / Real.sqrt N ∧
      |pd (fun θ' => netUxx σ θ' x) (θ N t) (idxW1 k)| ≤ C / Real.sqrt N ∧
      |pd (fun θ' => netUxx σ θ' x) (θ N t) (idxB0 k)| ≤ C / Real.sqrt N := by
    let X := |a| + |b| + 1
    refine ⟨S*(1+B)^3*(1+X)*4, 1, ?_⟩
    intro N hN t ht x hx k
    let q := θ N t
    have bx : |x| ≤ X := by
      dsimp [X]
      rw [abs_le]
      constructor <;> linarith [hx.1, hx.2, neg_abs_le a, le_abs_self b, abs_nonneg a, abs_nonneg b]
    have coord (p j : PIdx N) : HasDerivAt (fun s => Function.update q p s j)
        (if j = p then 1 else 0) (q p) := by
      by_cases h : j = p
      · subst j
        simpa using hasDerivAt_id' (q p)
      · simpa [Function.update_of_ne h, h] using hasDerivAt_const (q p) (q j)
    have form (p : PIdx N) := fun (j : Fin N) =>
      (coord p (idxW1 j)).mul ((ds 0 _).comp (q p)
        (((coord p (idxW0 j)).mul_const x).add (coord p (idxB0 j))))
    have form2 (p : PIdx N) := fun (j : Fin N) =>
      (((coord p (idxW1 j)).mul (((ds 2 _).comp (q p)
        (((coord p (idxW0 j)).mul_const x).add (coord p (idxB0 j)))).mul
        (coord p (idxW0 j)))).mul (coord p (idxW0 j)))
    have D (p : PIdx N) := (((HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => form p j)).const_mul
      (1/Real.sqrt N)).add (coord p idxB1)).deriv
    have E (p : PIdx N) := ((HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => form2 p j)).const_mul
      (1/Real.sqrt N)).deriv
    have bq (p) : |q p| ≤ B := bθ N t ht p
    have bs0 (z) : |σ z| ≤ S := by simpa using bs 0 (by decide) z
    have bs1 (z) : |deriv σ z| ≤ S := by simpa using bs 1 (by decide) z
    have bX : 0 ≤ X := (abs_nonneg x).trans bx
    change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
    repeat' apply And.intro
    · have H := D (idxW0 k)
      unfold pd netU
      rw [show θ N t = q from rfl]
      refine le_trans (le_of_eq (congrArg abs H)) ?_
      rw [Finset.sum_eq_single k]
      · simp [idxW0, idxW1, idxB0, idxB1, abs_mul, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
        rw [div_eq_inv_mul]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply le_trans (b := B*(S*X))
        · first
          | exact bs0 _
          | gcongr <;> first | apply bq | exact bx | apply bs1 | exact bs _ (by decide) _
        · apply sub_nonneg.mp
          ring_nf
          positivity
      · intro j _ hj
        simp [idxW0, idxW1, idxB0, idxB1, hj, Ne.symm hj]
      · simp
    · have H := D (idxW1 k)
      unfold pd netU
      rw [show θ N t = q from rfl]
      refine le_trans (le_of_eq (congrArg abs H)) ?_
      rw [Finset.sum_eq_single k]
      · simp [idxW0, idxW1, idxB0, idxB1, abs_mul, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
        rw [div_eq_inv_mul]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply le_trans (b := S)
        · first
          | exact bs0 _
          | gcongr <;> first | apply bq | exact bx | apply bs1 | exact bs _ (by decide) _
        · apply sub_nonneg.mp
          ring_nf
          positivity
      · intro j _ hj
        simp [idxW0, idxW1, idxB0, idxB1, hj, Ne.symm hj]
      · simp
    · have H := D (idxB0 k)
      unfold pd netU
      rw [show θ N t = q from rfl]
      refine le_trans (le_of_eq (congrArg abs H)) ?_
      rw [Finset.sum_eq_single k]
      · simp [idxW0, idxW1, idxB0, idxB1, abs_mul, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
        rw [div_eq_inv_mul]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply le_trans (b := B*S)
        · first
          | exact bs0 _
          | gcongr <;> first | apply bq | exact bx | apply bs1 | exact bs _ (by decide) _
        · apply sub_nonneg.mp
          ring_nf
          positivity
      · intro j _ hj
        simp [idxW0, idxW1, idxB0, idxB1, hj, Ne.symm hj]
      · simp
    · have H := E (idxW0 k)
      simp_rw [xx]
      unfold pd
      rw [show θ N t = q from rfl]
      refine le_trans (le_of_eq (congrArg abs H)) ?_
      rw [Finset.sum_eq_single k]
      · simp [idxW0, idxW1, idxB0, idxB1, abs_mul, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
        rw [div_eq_inv_mul]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply le_trans (b := (B*(S*X*B+S))*B+B*(S*B))
        · grw [abs_add_le]
          simp only [abs_mul]
          grw [abs_add_le]
          simp only [abs_mul]
          first
          | exact bs0 _
          | gcongr <;> first | apply bq | exact bx | apply bs1 | exact bs _ (by decide) _
        · apply sub_nonneg.mp
          ring_nf
          positivity
      · intro j _ hj
        simp [idxW0, idxW1, idxB0, idxB1, hj, Ne.symm hj]
      · simp
    · have H := E (idxW1 k)
      simp_rw [xx]
      unfold pd
      rw [show θ N t = q from rfl]
      refine le_trans (le_of_eq (congrArg abs H)) ?_
      rw [Finset.sum_eq_single k]
      · simp [idxW0, idxW1, idxB0, idxB1, abs_mul, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
        rw [div_eq_inv_mul]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply le_trans (b := S*B*B)
        · first
          | exact bs0 _
          | gcongr <;> first | apply bq | exact bx | apply bs1 | exact bs _ (by decide) _
        · apply sub_nonneg.mp
          ring_nf
          positivity
      · intro j _ hj
        simp [idxW0, idxW1, idxB0, idxB1, hj, Ne.symm hj]
      · simp
    · have H := E (idxB0 k)
      simp_rw [xx]
      unfold pd
      rw [show θ N t = q from rfl]
      refine le_trans (le_of_eq (congrArg abs H)) ?_
      rw [Finset.sum_eq_single k]
      · simp [idxW0, idxW1, idxB0, idxB1, abs_mul, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
        rw [div_eq_inv_mul]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply le_trans (b := B*(S*B)*B)
        · first
          | exact bs0 _
          | gcongr <;> first | apply bq | exact bx | apply bs1 | exact bs _ (by decide) _
        · apply sub_nonneg.mp
          ring_nf
          positivity
      · intro j _ hj
        simp [idxW0, idxW1, idxB0, idxB1, hj, Ne.symm hj]
      · simp
  obtain ⟨C, N₁, hgrad⟩ := grads
  let K := max C 0
  have hK : 0 ≤ K := le_max_right _ _
  have motion (N) (hN : N₁ ≤ N) (t) (ht : t ∈ Set.Icc 0 T) (k : Fin N) (p : PIdx N)
      (hp : p = idxW0 k ∨ p = idxW1 k ∨ p = idxB0 k) :
      |θ N t p - θ N 0 p| ≤ (K / Real.sqrt N) * (D+D) := by
    let Y : Fin Nb ⊕ Fin Nr → (PIdx N → ℝ) → ℝ := Sum.elim (modelU σ xb) (modelR σ xr)
    let c := Sum.elim (fun i => g (xb i)) (fun j => f (xr j))
    let e := fun s => ∑ i, |Y i (θ N s) - c i|
    have hs1 := hs.differentiable (by simp)
    have hs2 := hs.differentiable_iteratedDeriv 2 (ENat.natCast_lt_of_coe_top_le_withTop le_rfl 2)
    have dy (i) : Differentiable ℝ (Y i) := by
      cases i with
      | inl i => change Differentiable ℝ (fun z => netU σ z (xb i))
                 unfold netU
                 fun_prop
      | inr j => change Differentiable ℝ (fun z => netUxx σ z (xr j))
                 simp_rw [xx]
                 fun_prop
    have ct : ContinuousOn (θ N) (Set.Icc 0 T) := fun s hs => (hflow N s hs).continuousWithinAt
    have cy (i) : ContinuousOn (fun s => Y i (θ N s)) (Set.Icc 0 T) :=
      (dy i).continuous.comp_continuousOn ct
    have ce : ContinuousOn e (Set.Icc 0 T) :=
      continuousOn_finset_sum _ fun i _ => ((cy i).sub continuousOn_const).abs
    have slope (s) (hs : s ∈ Set.Icc 0 T) (i) :
        |pd (Y i) (θ N s) p| ≤ K / Real.sqrt N := by
      apply le_trans (b := C / Real.sqrt N) _ (div_le_div_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
      cases i with
      | inl i =>
        have hi : xb i ∈ Set.Icc a b := by rcases hdata.2.1 i with h|h <;> rw [h] <;> simp [hdata.1.le]
        rcases hgrad N hN s hs _ hi k with ⟨h0,h1,h2,_⟩
        rcases hp with rfl|rfl|rfl <;> assumption
      | inr j =>
        rcases hgrad N hN s hs _ (Set.Ioo_subset_Icc_self (hdata.2.2 j)) k with ⟨_,_,_,h0,h1,h2⟩
        rcases hp with rfl|rfl|rfl <;> assumption
    have vel (s) (hs : s ∈ Set.Icc 0 T) :
        |-pd (modelLoss σ xb xr g f) (θ N s) p| ≤ (K / Real.sqrt N) * e s := by
      let q := θ N s
      have H (i) : HasDerivAt (fun v => Y i (Function.update q p v)) (pd (Y i) q p) (q p) :=
        ((dy i).differentiableAt.comp (q p) (hasDerivAt_update q p (q p)).differentiableAt).hasDerivAt
      have A := (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => ((H i).sub_const (c i)).pow 2)).const_mul (1/2 : ℝ)
      have A' := A.deriv
      simp only [Pi.pow_apply, Function.update_eq_self] at A'
      have eqL : @modelLoss σ N Nb Nr xb xr g f = fun z => (1/2 : ℝ) * ∑ i, (Y i z - c i)^2 := by
        funext z; simp [modelLoss, pinnLoss, Fintype.sum_sum_type, Y, c, mul_add]
      rw [abs_neg]
      change |deriv (fun v => modelLoss σ xb xr g f (Function.update q p v)) (q p)| ≤ _
      rw [eqL]
      dsimp only
      rw [A', Finset.mul_sum]
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      dsimp [e]
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      have eq : (1/2 : ℝ)*(↑(2:ℕ)*(Y i q-c i)^(2-1)*pd (Y i) q p) =
          pd (Y i) q p * (Y i q-c i) := by ring
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, pow_one] at eq ⊢
      rw [eq,abs_mul]
      exact mul_le_mul_of_nonneg_right (slope s hs i) (abs_nonneg _)
    have H := integrate_velocity _ _ _ t ht (component N p) (continuousOn_const.mul ce) vel
    apply H.trans
    change (∫ s in (0:ℝ)..t, (K / Real.sqrt N) * e s) ≤ _
    rw [intervalIntegral.integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ (div_nonneg hK (Real.sqrt_nonneg _))
    apply (intervalIntegral.integral_mono_interval (le_refl 0) ht.1 ht.2
      (Filter.Eventually.of_forall (fun s => show 0 ≤ e s by dsimp [e]; positivity))
      (ce.intervalIntegrable_of_Icc hT.le)).trans
    have cu : ContinuousOn (fun s => ∑ i, |netU σ (θ N s) (xb i)-g (xb i)|) (Set.Icc 0 T) :=
      continuousOn_finset_sum _ fun i _ => ((cy (.inl i)).sub continuousOn_const).abs
    have cr : ContinuousOn (fun s => ∑ i, |netUxx σ (θ N s) (xr i)-f (xr i)|) (Set.Icc 0 T) :=
      continuousOn_finset_sum _ fun i _ => ((cy (.inr i)).sub continuousOn_const).abs
    simpa only [e,Fintype.sum_sum_type,Y,c,Sum.elim_inl,Sum.elim_inr,modelU,modelR,
      intervalIntegral.integral_add (cu.intervalIntegrable_of_Icc hT.le) (cr.intervalIntegrable_of_Icc hT.le)]
      using (show (∫ s in (0:ℝ)..T, ∑ i, |netU σ (θ N s) (xb i)-g (xb i)|) +
        (∫ s in (0:ℝ)..T, ∑ i, |netUxx σ (θ N s) (xr i)-f (xr i)|) ≤ D+D from add_le_add (bd N).1 (bd N).2)
  let I := Fin Nb ⊕ Fin Nr
  let x : I → ℝ := Sum.elim xb xr
  let d : I → Bool := Sum.elim (fun _ => false) (fun _ => true)
  let V := Fin 3 → ℝ
  let neuron {N} (q : PIdx N → ℝ) (k : Fin N) : V := fun r => q (.inl (r,k))
  let features (i : I) (v : V) := if d i then
    v 1 * (iteratedDeriv 2 σ (v 0*x i+v 2)*v 0)*v 0 else v 1*σ (v 0*x i+v 2)
  let output {N} (i : I) : (PIdx N → ℝ) → ℝ := Sum.elim (modelU σ xb) (modelR σ xr) i
  have formula (i) {N} (q : PIdx N → ℝ) : output i q =
      (1/Real.sqrt N)*∑ j, features i (neuron q j) + (if d i then 0 else q idxB1) := by
    cases i <;> simp [output, modelU, modelR, xx, netU, features, neuron, idxW0, idxW1, idxB0,d,x]
  have smooth (i) : ContDiff ℝ 1 (features i) := by
    have hder : ContDiff ℝ 1 (iteratedDeriv 2 σ) :=
      (contDiff_nat_succ_iff_contDiff_one_iteratedDeriv (n := 2)).1
        (hs.of_le (ENat.natCast_lt_of_coe_top_le_withTop le_rfl 3).le) |>.2
    have hs' : ContDiff ℝ 1 σ := hs.of_le (ENat.natCast_lt_of_coe_top_le_withTop le_rfl 1).le
    cases i <;> dsimp [features,d] <;> fun_prop
  let field (v : V) (i : I) (r : Fin 3) := fderiv ℝ (features i) v (Pi.single r 1)
  have cf (i r) : Continuous (fun v => field v i r) :=
    ((smooth i).continuous_fderiv_apply one_ne_zero).comp (continuous_id.prodMk continuous_const)
  have part (i : I) {N} (q : PIdx N → ℝ) (k : Fin N) (r : Fin 3) :
      pd (output i) q (.inl (r,k)) = (1/Real.sqrt N)*field (neuron q k) i r := by
    let p : PIdx N := .inl (r,k)
    have each (j : Fin N) : HasDerivAt (fun s => features i (neuron (Function.update q p s) j))
        (if j=k then field (neuron q k) i r else 0) (q p) := by
      by_cases h : j=k
      · subst j
        have eq (s) : neuron (Function.update q p s) k = Function.update (neuron q k) r s := by
          funext a; by_cases h : a=r <;> simp [p,neuron,Function.update_apply,h]
        simp only [eq, if_pos rfl]
        have H := (((smooth i).differentiable one_ne_zero)
          (Function.update (neuron q k) r (q p))).hasFDerivAt.comp_hasDerivAt (q p)
          (hasDerivAt_update (neuron q k) r (q p))
        have hqp : q p = neuron q k r := rfl
        rw [hqp] at H ⊢
        simpa [field,Function.comp_def] using H
      · have eq (s) : neuron (Function.update q p s) j = neuron q j := by
          funext a; simp [neuron,p,Function.update_apply,h]
        simp_rw [eq, if_neg h]
        exact hasDerivAt_const _ _
    have bias : HasDerivAt (fun s => if d i then 0 else Function.update q p s idxB1) 0 (q p) := by
      simpa [p,idxB1,Function.update_apply] using hasDerivAt_const (q p) (if d i then 0 else q idxB1)
    unfold pd
    simp_rw [formula]
    simpa [p] using (((HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => each j)).const_mul
      (1/Real.sqrt N)).fun_add bias).deriv
  have pbias (i : I) {N} (q : PIdx N → ℝ) : pd (output i) q idxB1 = if d i then 0 else 1 := by
    unfold pd
    simp_rw [formula]
    have eq (s j) : neuron (Function.update q idxB1 s) j = neuron q j := by
      funext a; simp [neuron, idxB1, Function.update_apply]
    simp_rw [eq,Function.update_self]
    cases i <;> simp [d]
  let product (v : V) (i j : I) := ∑ r, field v i r * field v j r
  have continuousProduct : Continuous product :=
    continuous_pi fun i => continuous_pi fun j => continuous_finset_sum _ fun r _ => (cf i r).mul (cf j r)
  have entry {N} (q : PIdx N → ℝ) (i j : I) :
      modelNTK σ xb xr q i j = (1/Real.sqrt N)^2 * ∑ k, product (neuron q k) i j +
        (if d i then 0 else 1)*(if d j then 0 else 1) := by
    have e : modelNTK σ xb xr q i j = ∑ p, pd (output i) q p * pd (output j) q p := by
      cases i <;> cases j <;> rfl
    rw [e,Fintype.sum_sum_type,Fintype.sum_prod_type]
    simp only [Fintype.sum_unique]
    change (∑ r : Fin 3, ∑ k : Fin N, pd (output i) q (.inl (r,k)) * pd (output j) q (.inl (r,k))) +
      pd (output i) q idxB1 * pd (output j) q idxB1 = _
    simp_rw [part,pbias]
    congr 1
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    dsimp [product]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by ring
  let box : Set V := Set.Icc (fun _ => -B) (fun _ => B)
  have mem (N) (s) (hs : s ∈ Set.Icc 0 T) (j : Fin N) : neuron (θ N s) j ∈ box :=
    ⟨fun r => (abs_le.mp (bθ N s hs _)).1, fun r => (abs_le.mp (bθ N s hs _)).2⟩
  intro ε hε
  let m : ℝ := Fintype.card I
  have hm : 0 ≤ m := Nat.cast_nonneg _
  let τ := ε/(m+1)
  have hτ : 0 < τ := div_pos hε (by linarith)
  obtain ⟨η,hη,hclose⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := box) continuousProduct.continuousOn) τ hτ
  have hlim : Tendsto (fun N : ℕ => K / Real.sqrt N * (D+D)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop) :
      Tendsto (fun N : ℕ => K / Real.sqrt N) atTop (𝓝 0)).mul_const (D+D)
  obtain ⟨M,hM⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hη))
  refine ⟨max M (max N₁ 1), fun N hN t ht => ?_⟩
  have hN₁ := (le_max_left N₁ 1).trans ((le_max_right M _).trans hN)
  have hpos : 0 < N := (le_max_right N₁ 1).trans ((le_max_right M _).trans hN)
  have close (j : Fin N) : dist (product (neuron (θ N t) j)) (product (neuron (θ N 0) j)) < τ := by
    apply hclose _ (mem _ _ ht _) _ (mem _ _ ⟨le_rfl,hT.le⟩ _)
    apply lt_of_le_of_lt _ (hM N ((le_max_left _ _).trans hN))
    apply (dist_pi_le_iff (by positivity)).2
    intro r
    rw [Real.dist_eq]
    apply motion _ hN₁ t ht j
    fin_cases r <;> simp [idxW0,idxW1,idxB0]
  apply le_trans (matrix_bound _ τ hτ.le ?_)
  · change m*τ ≤ ε
    dsimp [τ]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by linarith : 0 < m+1)).mpr
    linarith
  intro i j
  simp only [Matrix.sub_apply, entry,add_sub_add_right_eq_sub,← mul_sub,← Finset.sum_sub_distrib,abs_mul,
    abs_of_nonneg (sq_nonneg (1/Real.sqrt N))]
  have point (k : Fin N) : |product (neuron (θ N t) k) i j - product (neuron (θ N 0) k) i j| ≤ τ :=
    (dist_pi_le_iff hτ.le).mp ((dist_pi_le_iff hτ.le).mp (close k).le i) j
  calc
    _ ≤ (1/Real.sqrt N)^2 * ∑ _ : Fin N, τ := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => point k)
    _ = τ := by
      simp [div_pow,Real.sq_sqrt (Nat.cast_nonneg _),hpos.ne', Nat.cast_ne_zero.mpr hpos.ne',mul_assoc]

end PINNNeuralTangent
