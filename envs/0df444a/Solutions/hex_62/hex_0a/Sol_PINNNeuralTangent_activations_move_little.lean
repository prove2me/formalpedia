-- Prove2me | solution 1 for PINNNeuralTangent.activations_move_little
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T18:10:12.516395+00:00
-- url     : https://prove2.me/submissions/be6d933e-4f34-4f68-8357-2ec0b75ca6be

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
    ∀ x ∈ Set.Icc a b, ∀ k ≤ 3, ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ t ∈ Set.Icc 0 T,
      l2norm (fun j : Fin N =>
        (iteratedDeriv k σ (θ N t (idxW0 j) * x + θ N t (idxB0 j)) -
          iteratedDeriv k σ (θ N 0 (idxW0 j) * x + θ N 0 (idxB0 j))) / Real.sqrt N) ≤ ε := by
  classical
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
  have rms {N : ℕ} (v : Fin N → ℝ) (A : ℝ) (hA : 0 ≤ A)
      (hv : ∀ k, |v k| ≤ A) : l2norm (fun k => v k / Real.sqrt N) ≤ A := by
    cases N with
    | zero => simpa [l2norm] using hA
    | succ n =>
      apply Real.sqrt_le_iff.mpr
      refine ⟨hA, ?_⟩
      simp_rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← Finset.sum_div]
      apply (div_le_iff₀ (by positivity)).mpr
      calc
        _ ≤ ∑ _ : Fin (n+1), A^2 := Finset.sum_le_sum fun k _ => by
          nlinarith [sq_abs (v k), mul_self_le_mul_self (abs_nonneg _) (hv k)]
        _ = _ := by simp [mul_comm]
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
  have lip (k : ℕ) (hk : k ≤ 3) (u v : ℝ) :
      |iteratedDeriv k σ u - iteratedDeriv k σ v| ≤ S * |u-v| := by
    apply Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.univ)
      (fun z _ => hs.differentiable_iteratedDeriv k (ENat.natCast_lt_of_coe_top_le_withTop le_rfl k) z) _ convex_univ
      (Set.mem_univ v) (Set.mem_univ u)
    intro z _
    rw [Real.norm_eq_abs, ← iteratedDeriv_succ]
    exact bs _ (by omega) z
  intro x hx k hk ε hε
  let A := S*(|x|+1)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have lim : Tendsto (fun N : ℕ => A*(K/Real.sqrt N*(D+D))) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop) :
      Tendsto (fun N : ℕ => K / Real.sqrt N) atTop (𝓝 0)).mul_const (D+D)).const_mul A
  obtain ⟨M,hM⟩ := eventually_atTop.1 (lim.eventually (gt_mem_nhds hε))
  refine ⟨max M N₁, fun N hN t ht => ?_⟩
  let δ := K / Real.sqrt N * (D+D)
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  refine (rms _ (A*δ) (mul_nonneg hA hδ) ?_).trans (hM N ((le_max_left _ _).trans hN)).le
  intro j
  apply (lip k hk _ _).trans
  have bnd := motion N ((le_max_right _ _).trans hN) t ht j
  have hw := bnd _ (Or.inl rfl)
  have hb := bnd _ (Or.inr (Or.inr rfl))
  change |θ N t (idxW0 j) - θ N 0 (idxW0 j)| ≤ δ at hw
  change |θ N t (idxB0 j) - θ N 0 (idxB0 j)| ≤ δ at hb
  have shift : θ N t (idxW0 j)*x + θ N t (idxB0 j) -
      (θ N 0 (idxW0 j)*x + θ N 0 (idxB0 j)) =
      (θ N t (idxW0 j)-θ N 0 (idxW0 j))*x + (θ N t (idxB0 j)-θ N 0 (idxB0 j)) := by ring
  rw [shift]
  calc
    _ ≤ S * (|(θ N t (idxW0 j)-θ N 0 (idxW0 j))*x| + |θ N t (idxB0 j)-θ N 0 (idxB0 j)|) :=
      mul_le_mul_of_nonneg_left (abs_add_le _ _) hS.le
    _ ≤ S*(δ*|x|+δ) := by rw [abs_mul]; gcongr
    _ = _ := by dsimp [A]; ring

end PINNNeuralTangent
