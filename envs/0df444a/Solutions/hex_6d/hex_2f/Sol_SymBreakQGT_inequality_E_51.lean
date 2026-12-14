-- Prove2me | solution 1 for SymBreakQGT.inequality_E_51
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-14T05:51:44.764358+00:00
-- url     : https://prove2.me/submissions/8233d550-c964-435a-aa39-b903ca9f003a

import Definitions.hex_49.hex_48.Def_SymBreakQGT_Examples
open Matrix SymBreakQGT Filter
open scoped ComplexOrder Manifold ContDiff Topology
noncomputable section
namespace MetricMidpoint

lemma weight (x y q : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ qgtWeight (1/2) x y - (qgtWeight q x y + qgtWeight q y x) / 2 := by
  unfold qgtWeight
  rcases hx.eq_or_lt with rfl|hx
  · rcases hy.eq_or_lt with rfl|hy
    · simp
    · simp only [lt_self_iff_false, if_false, if_pos hy]
      exact le_of_eq (by ring)
  · rcases hy.eq_or_lt with rfl|hy
    · simp only [lt_self_iff_false, if_false, if_pos hx]
      exact le_of_eq (by ring)
    simp only [if_pos hx, if_pos hy]
    have hp (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : 0 < mfq q x y := by
      unfold mfq
      rcases hq.1.eq_or_lt with he|he
      · simpa [← he] using hy
      · exact add_pos_of_pos_of_nonneg (mul_pos he hx) (mul_nonneg (sub_nonneg.mpr hq.2) hy.le)
    have ha := hp x y hx hy
    have hb := hp y x hy hx
    have hm : 0 < mfq (1/2) x y := by unfold mfq; norm_num; positivity
    rw [sub_nonneg]
    field_simp
    unfold mfq
    nlinarith only [mul_nonneg (sq_nonneg (2*q - 1)) (mul_nonneg hx.le hy.le),
      mul_nonneg (sq_nonneg (2*q - 1)) (mul_nonneg (mul_nonneg hx.le hy.le) (add_nonneg hx.le hy.le))]

variable {d : Type} [Fintype d] [DecidableEq d] {ρ : Matrix d d ℂ}

lemma flip (h : ρ.IsHermitian) {T : Matrix d d ℂ} (hT : T.IsHermitian) (k l : d) :
    star (eigEntry h T k l) = eigEntry h T l k := by
  unfold eigEntry
  rw [star_dotProduct, star_star, star_mulVec, hT.eq, ← Matrix.dotProduct_mulVec]

lemma compare {ι : Type*} [Fintype ι] (hp : ρ.PosSemidef) (T : ι → Matrix d d ℂ)
    (ht : ∀ i, (T i).IsHermitian) {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    (QGT (1 / 2) ρ T - (QGT q ρ T).map (fun z => (z.re : ℂ))).PosSemidef := by
  let h := hp.isHermitian
  let w := fun s k l => qgtWeight s (h.eigenvalues k) (h.eigenvalues l)
  let v := fun k l i => eigEntry h (T i) k l
  have hc (i j : ι) : star (QGT q ρ T i j) =
      ∑ k, ∑ l, (w q l k : ℂ) * (star (v k l i) * v k l j) := by
    rw [QGT, dif_pos h, Matrix.of_apply, star_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [star_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    change star ((w q l k : ℂ) * (star (v l k i) * v l k j)) = _
    have ee (a b : d) (u : ι) : star (v a b u) = v b a u := flip h (ht u) _ _
    rw [star_mul, star_mul, star_star, ee, ee, show star (w q l k : ℂ) = _ from Complex.conj_ofReal _]
    ring
  let b := fun k l => w (1/2) k l - (w q k l + w q l k) / 2
  have hs : (∑ k, ∑ l, b k l • vecMulVec (star (v k l)) (v k l)).PosSemidef := by
    refine Matrix.posSemidef_sum _ fun k _ => Matrix.posSemidef_sum _ fun l _ => ?_
    exact (posSemidef_vecMulVec_star_self _).smul
      (weight _ _ q (hp.eigenvalues_nonneg k) (hp.eigenvalues_nonneg l) hq)
  convert hs using 1
  ext i j
  rw [Matrix.sub_apply, Matrix.map_apply, Complex.re_eq_add_conj, ← Complex.star_def, hc]
  simp only [QGT, dif_pos h, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
    vecMulVec_apply, Pi.star_apply, Complex.real_smul, ← Finset.sum_add_distrib,
    Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  simp only [b, w, v, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_ofNat]
  ring
end MetricMidpoint

namespace MetricMidpoint
variable {d : Type}
lemma herm_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*}
    [TopologicalSpace M] {H : Type*} [TopologicalSpace H] [ChartedSpace H M]
    [Fintype d] (I : ModelWithCorners ℝ E H) {F : M → Matrix d d ℂ} {x : M}
    (hh : ∀ᶠ y in 𝓝 x, (F y).IsHermitian) (v : E) :
    (Matrix.of (mfderiv I 𝓘(ℝ, d → d → ℂ) (fun y i j => F y i j) x v)).IsHermitian := by
  let G := fun y i j => F y i j
  let L : (d → d → ℂ) →L[ℝ] (d → d → ℂ) := LinearMap.toContinuousLinearMap
    { toFun := fun A i j => star (A j i)
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  have he : (L ∘ G) =ᶠ[𝓝 x] G := by
    filter_upwards [hh] with y hy
    exact congrArg Matrix.of.symm hy.eq
  by_cases hd : MDifferentiableAt I 𝓘(ℝ, d → d → ℂ) G x
  · have h := he.mfderiv_eq (I := I) (I' := 𝓘(ℝ, d → d → ℂ))
    rw [mfderiv_comp x (L.mdifferentiable _) hd, L.mfderiv_eq] at h
    exact congrArg Matrix.of (DFunLike.congr_fun h v)
  · change (Matrix.of (mfderiv I 𝓘(ℝ, d → d → ℂ) G x v)).IsHermitian
    rw [mfderiv_zero_of_not_mdifferentiableAt hd]
    exact isHermitian_zero

end MetricMidpoint

open MetricMidpoint

-- Keep the named openness hypothesis inside the public universally quantified type.
set_option linter.unusedVariables false in
theorem solution :
    (∀ {d : Type} [Fintype d] [DecidableEq d] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Θ : Set (ι → ℝ)) (hΘ : IsOpen Θ)
      (ρθ : (ι → ℝ) → Matrix d d ℂ),
      ContDiffOn ℝ ∞ (fun θ (i j : d) => ρθ θ i j) Θ → (∀ θ ∈ Θ, IsState (ρθ θ)) →
      ∀ θ₀ ∈ Θ, ∀ q ∈ Set.Icc (0 : ℝ) 1,
        (QGT (1 / 2) (ρθ θ₀) (familyTangent ρθ θ₀) -
          (QGT q (ρθ θ₀) (familyTangent ρθ θ₀)).map (fun z => (z.re : ℂ))).PosSemidef) ∧
    (∀ {d : Type} [Fintype d] [DecidableEq d] (U : Circle → Matrix d d ℂ), IsUnitaryRep U →
      MDifferentiable (𝓡 1) 𝓘(ℝ, d → d → ℂ) (fun g (i j : d) => U g i j) →
      ∀ σ : Matrix d d ℂ, IsState σ → ∀ q ∈ Set.Icc (0 : ℝ) 1,
        (scalarQGT U σ q).re ≤ (scalarQGT U σ (1 / 2)).re) := by
  constructor
  · intro d _ _ ι _ _ Θ hΘ F _ hstate θ hθ q hq
    apply MetricMidpoint.compare (hstate θ hθ).1 _ _ hq
    intro i
    unfold familyTangent
    rw [← mfderiv_eq_fderiv]
    apply herm_deriv (F := F)
    filter_upwards [hΘ.mem_nhds hθ] with y hy using (hstate y hy).1.isHermitian
  · intro d _ _ U _ _ σ hσ q hq
    have ht : (orbitTangent (𝓡 1) U σ thetaTangent).IsHermitian := by
      apply herm_deriv (F := fun g => conjAct U g σ)
      exact Eventually.of_forall fun g => (hσ.1.mul_mul_conjTranspose_same (U g)).isHermitian
    have h := (MetricMidpoint.compare hσ.1 (fun _ : Unit => orbitTangent (𝓡 1) U σ thetaTangent)
       (fun _ => ht) hq).diag_nonneg (i := ())
    exact sub_nonneg.mp (by
      simpa only [Matrix.sub_apply, Matrix.map_apply, Complex.sub_re, Complex.ofReal_re, scalarQGT]
        using (Complex.nonneg_iff.mp h).1)
