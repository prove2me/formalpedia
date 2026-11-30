-- Prove2me | solution 1 for NeuralCollapseUFM.nonconvex_global_optimality_condition
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T19:07:41.666007+00:00
-- url     : https://prove2.me/submissions/05ac4157-5736-4238-8e33-46be1ca5e681

import Mathlib
import Definitions.hex_43.hex_76.Def_NeuralCollapseUFM_Basic

open Matrix Filter Topology

namespace NeuralCollapseUFM

theorem _root_.solution {K d n : ℕ} (hK : 2 ≤ K) (hn : 1 ≤ n)
    (lamW lamH lamb : ℝ) (hW : 0 < lamW) (hH : 0 < lamH) (hb : 0 < lamb)
    (x : Params K d n) (hx : IsCriticalPoint (objective lamW lamH lamb) x)
    (hg : opNorm (ceRiskGrad (logits x.1 x.2.1 x.2.2)) ≤ Real.sqrt (lamW * lamH)) :
    IsGlobalMinimizer (objective lamW lamH lamb) x := by
  classical
  have tangent (u v : Fin K → ℝ) (k : Fin K) :
      (∑ j, (Real.exp (u j) / (∑ l, Real.exp (u l))) * (v j - u j)) -
        (v k - u k) ≤ ceLoss v k - ceLoss u k := by
    letI : Nonempty (Fin K) := ⟨k⟩
    let p := fun j => Real.exp (u j) / ∑ l, Real.exp (u l)
    have su : 0 < ∑ l, Real.exp (u l) := by positivity
    have sv : 0 < ∑ l, Real.exp (v l) := by positivity
    have ps : ∑ j, p j = 1 := by simp [p, ← Finset.sum_div, su.ne']
    have jensen := strictConvexOn_exp.convexOn.map_sum_le
      (t := Finset.univ) (w := p) (p := fun j => v j - u j)
      (fun j _ => by dsimp [p]; positivity) ps (fun _ _ => Set.mem_univ _)
    have rhs : ∑ j, p j • Real.exp (v j - u j) =
        (∑ l, Real.exp (v l)) / ∑ l, Real.exp (u l) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j _
      dsimp [p]
      rw [Real.exp_sub]
      field_simp
    rw [rhs] at jensen
    have h := Real.log_le_log (Real.exp_pos _) jensen
    simp only [Real.log_exp, Real.log_div sv.ne' su.ne', smul_eq_mul] at h
    unfold ceLoss
    rw [Real.log_div (Real.exp_ne_zero _) sv.ne', Real.log_div (Real.exp_ne_zero _) su.ne',
      Real.log_exp, Real.log_exp]
    dsimp [p] at h
    linarith
  let G := ceRiskGrad (logits x.1 x.2.1 x.2.2)
  have bilin (u : Fin K → ℝ) (v : Fin K × Fin n → ℝ) :
      -(lamW / 2 * sqNorm u + lamH / 2 * sqNorm v) ≤ u ⬝ᵥ (G *ᵥ v) := by
    let u' : EuclideanSpace ℝ (Fin K) := WithLp.toLp 2 u
    let v' : EuclideanSpace ℝ (Fin K × Fin n) := WithLp.toLp 2 v
    let L := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin G)
    have lower := neg_le_of_abs_le (abs_real_inner_le_norm u' (L v'))
    have bound := L.le_opNorm v'
    have hL : ‖L‖ ≤ Real.sqrt (lamW * lamH) := hg
    have hdot : inner ℝ u' (L v') = u ⬝ᵥ (G *ᵥ v) := by
      simp [L,u',v',PiLp.inner_apply, Matrix.toLpLin_apply, dotProduct, mul_comm]
    rw [hdot] at lower
    have hu : ‖u'‖^2 = sqNorm u := EuclideanSpace.real_norm_sq_eq _
    have hv : ‖v'‖^2 = sqNorm v := EuclideanSpace.real_norm_sq_eq _
    apply le_trans _ lower
    have hprod : ‖u'‖ * ‖L v'‖ ≤ ‖u'‖ * (Real.sqrt (lamW * lamH) * ‖v'‖) := by
      gcongr
      exact bound.trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
    rw [Real.sqrt_mul hW.le] at hprod
    rw [← hu, ← hv]
    nlinarith only [hprod, sq_nonneg (Real.sqrt lamW * ‖u'‖ - Real.sqrt lamH * ‖v'‖),
      congrArg (fun q : ℝ => q * ‖u'‖ ^ 2) (Real.sq_sqrt hW.le),
      congrArg (fun q : ℝ => q * ‖v'‖ ^ 2) (Real.sq_sqrt hH.le)]
  let Z := logits x.1 x.2.1 x.2.2
  let P : Matrix (Fin K) (Fin K × Fin n) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun T => ∑ k, ∑ i, ∑ j, G j (k,i) * T j (k,i)
      map_add' := by intro T S; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by intro t T; simp [Finset.mul_sum, mul_left_comm, smul_eq_mul] }
  have supporting (T : Matrix (Fin K) (Fin K × Fin n) ℝ) :
      ceRisk Z + P (T - Z) ≤ ceRisk T := by
    let w : ℝ := 1 / ((K:ℝ) * n)
    have hn' : 0 < n := by omega
    have hk' : 0 < K := by omega
    have hw : 0 ≤ w := by dsimp [w]; positivity
    have col (k : Fin K) (i : Fin n) :
        ceLoss (fun j => Z j (k,i)) k * w +
        (∑ j, G j (k,i) * (T - Z) j (k,i)) ≤ ceLoss (fun j => T j (k,i)) k * w := by
      have t := mul_le_mul_of_nonneg_left
        (tangent (fun j => Z j (k,i)) (fun j => T j (k,i)) k) hw
      have hG (j) : G j (k,i) = w * (Real.exp (Z j (k,i)) / (∑ l, Real.exp (Z l (k,i))) -
          (if j = k then 1 else 0)) := rfl
      simp_rw [hG, Matrix.sub_apply, mul_assoc, sub_mul, ← Finset.mul_sum,
        Finset.sum_sub_distrib]
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      linarith
    have h := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) =>
      Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => col k i
    simpa [ceRisk,P,w, Finset.sum_add_distrib, Finset.mul_sum, mul_comm] using h
  intro y
  let A := y.1 - x.1
  let B := y.2.1 - x.2.1
  let c := y.2.2 - x.2.2
  let Δ : Params K d n := (A,B,c)
  let linZ := A * x.2.1 + x.1 * B + Matrix.of (fun j (_ : Fin K × Fin n) => c j)
  have logitsPath (t : ℝ) :
      logits (x.1 + t • A) (x.2.1 + t • B) (x.2.2 + t • c) - Z =
        t • linZ + t^2 • (A * B) := by
    ext j q
    simp [logits, Z,linZ,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.smul_apply, smul_eq_mul]
    ring
  let wlin := ∑ i, ∑ j, 2*x.1 i j*A i j
  let hlin := ∑ i, ∑ j, 2*x.2.1 i j*B i j
  let blin := ∑ i, 2*x.2.2 i*c i
  let L := P linZ + lamW/2*wlin + lamH/2*hlin + lamb/2*blin
  let R := P (A*B) + lamW/2*frobSq A + lamH/2*frobSq B + lamb/2*sqNorm c
  have summ {m : Type} [Fintype m] (u v : m → ℝ) (t : ℝ) :
      ∑ i, (u i + t * v i)^2 =
      (∑ i, (u i)^2) + t * (∑ i, 2*u i*v i) + t^2*(∑ i, (v i)^2) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have frob {m p : Type} [Fintype m] [Fintype p] (U V : Matrix m p ℝ) (t : ℝ) :
      frobSq (U+t • V) = frobSq U + t*(∑ i, ∑ j, 2*U i j*V i j) + t^2*frobSq V := by
    unfold frobSq
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    simp_rw [summ]
    simp [Finset.sum_add_distrib, Finset.mul_sum]
  let F : Params K d n → ℝ := objective lamW lamH lamb
  have minor (t : ℝ) : F x + t*L + t^2*R ≤ F (x+t • Δ) := by
    have h := supporting (logits (x.1+t • A) (x.2.1+t • B) (x.2.2+t • c))
    rw [logitsPath, map_add, map_smul, map_smul] at h
    change _ + (t * P linZ + t^2 * P (A*B)) ≤ _ at h
    change _ ≤ ceRisk (logits (x.1+t • A) (x.2.1+t • B) (x.2.2+t • c)) + lamW/2*frobSq (x.1+t • A) + lamH/2*frobSq (x.2.1+t • B) +
      lamb/2*sqNorm (x.2.2+t • c)
    rw [frob, frob]
    have hh : sqNorm (x.2.2+t • c) = sqNorm x.2.2 + t*blin + t^2*sqNorm c := summ _ _ _
    rw [hh]
    dsimp only [F,objective,L,R,wlin,hlin,blin]
    dsimp only [Z] at h
    linarith only [h]
  have gapLoc : IsLocalMin (fun t : ℝ => F (x+t • Δ) - (F x + t*L + t^2*R)) 0 := by
    apply Filter.Eventually.of_forall
    intro t
    simpa using (sub_nonneg.mpr (minor t))
  have poly : HasDerivAt (fun t : ℝ => F x + t*L + t^2*R) L 0 := by
    have derivPoly := ((((hasDerivAt_id (0:ℝ)).mul_const L).const_add (F x)).add
      ((hasDerivAt_pow 2 (0:ℝ)).mul_const R))
    simpa [Pi.add_def] using derivPoly
  have zero := gapLoc.hasDerivAt_eq_zero ((hx Δ).sub poly)
  have lzero : L = 0 := by linarith
  have remBound := Finset.sum_le_sum (s := Finset.univ) (fun r _ =>
    bilin (fun k => A k r) (fun q => B r q))
  have pairSum : P (A*B) = ∑ r, (fun k => A k r) ⬝ᵥ (G *ᵥ fun q => B r q) := by
    let Q := fun (a : Fin K × Fin n) (b : Fin d × Fin K) =>
      G b.2 a * (A b.2 b.1 * B b.1 a)
    calc
      _ = ∑ a : Fin K × Fin n, ∑ b : Fin d × Fin K, Q a b := by
        simp only [P,LinearMap.coe_mk,AddHom.coe_mk,Matrix.mul_apply,Finset.mul_sum,
          Fintype.sum_prod_type,Q]
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_comm
      _ = ∑ b : Fin d × Fin K, ∑ a : Fin K × Fin n, Q a b := Finset.sum_comm
      _ = _ := by simp [Q,Fintype.sum_prod_type,Matrix.mulVec,dotProduct,Finset.mul_sum,
        mul_left_comm,mul_assoc]
  have bRem : 0 ≤ R := by
    dsimp only [R]
    rw [pairSum]
    have hA : ∑ r, sqNorm (fun k => A k r) = frobSq A := Finset.sum_comm
    have hB : ∑ r, sqNorm (fun q => B r q) = frobSq B := rfl
    simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,hA,hB] at remBound
    have bc : 0 ≤ lamb / 2 * sqNorm c := by unfold sqNorm; positivity
    linarith
  have h := minor 1
  have finalPt : x + (1:ℝ) • Δ = y := by
    ext <;> simp [Δ,A,B,c]
  rw [finalPt,lzero] at h
  linarith

end NeuralCollapseUFM
