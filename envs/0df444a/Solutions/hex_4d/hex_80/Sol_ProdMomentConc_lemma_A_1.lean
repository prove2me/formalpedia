-- Prove2me | solution 1 for ProdMomentConc.lemma_A_1
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-11-30T08:50:13.983671+00:00
-- url     : https://prove2.me/submissions/71e98160-0815-4909-a019-c8c5a6c71f33

import Mathlib
import Definitions.hex_46.hex_fa.Def_ProdMomentConc_IsNegAssoc


open MeasureTheory ProbabilityTheory

section -- WeightedCoverTail


open MeasureTheory ProbabilityTheory

namespace ProdMomentConc.Regular

theorem arbitrary_weighted_cover_tail {Ω V I : Type*} [MeasurableSpace Ω]
    [Fintype V] [DecidableEq V] [Nonempty V] [Fintype I]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Z : V → Ω → ℝ)
    (hZm : ∀ x, Measurable (Z x)) (hZ : ∀ x ω, Z x ω ≤ 1) (a : V → ℝ)
    (Vc : I → Finset V) (w : I → ℝ) (hw : ∀ C, 0 ≤ w C)
    (hcover : ∀ x, 1 ≤ ∑ C, if x ∈ Vc C then w C else 0)
    (hClass : ∀ C : I, ∀ q : V → ℝ, (∀ x, 0 ≤ q x) →
      (∫ ω, Real.exp (∑ x ∈ Vc C, q x * (Z x ω - a x)) ∂μ) ≤
        Real.exp ((∑ x ∈ Vc C, (q x)^2) / 8))
    (t : ℝ) (ht : 0 < t) :
    μ.real {ω | (∑ x, a x) + t ≤ ∑ x, Z x ω} ≤
      Real.exp (-(2 * t^2 / ((∑ C, w C) * (Fintype.card V : ℝ)))) := by
  classical
  let W := ∑ C, w C
  let M : ℝ := Fintype.card V
  let Q := W * M
  have hW : 0 < W := by
    let x : V := Classical.choice inferInstance
    refine zero_lt_one.trans_le ((hcover x).trans ?_)
    exact Finset.sum_le_sum (fun C _ => by split <;> simp [hw C])
  have hM : 0 < M := Nat.cast_pos.mpr Fintype.card_pos
  have hQ : 0 < Q := mul_pos hW hM
  let tilt := 4 * t / Q
  have htilt : 0 < tilt := div_pos (mul_pos (by norm_num) ht) hQ
  let D := tilt^2 * Q / 8
  let d (x : V) := ∑ C : I, if x ∈ Vc C then w C else 0
  have hd (x : V) : 1 ≤ d x := hcover x
  have hdpos (x : V) : 0 < d x := zero_lt_one.trans_le (hd x)
  let p (C : I) := w C / W
  have hp (C : I) : 0 ≤ p C := div_nonneg (hw C) hW.le
  have hpSum : ∑ C, p C = 1 := by
    rw [show (∑ C, p C) = W / W by simp [p, ← Finset.sum_div, W],
      div_self hW.ne']
  let q (x : V) := tilt * W / d x
  have hq (x : V) : 0 ≤ q x := div_nonneg (mul_nonneg htilt.le hW.le) (hdpos x).le
  have hdq (x : V) : d x * q x = tilt * W := by
    rw [mul_comm, div_mul_cancel₀ _ (hdpos x).ne']
  let X (ω : Ω) := ∑ x, (Z x ω - a x)
  let A (C : I) (ω : Ω) := ∑ x ∈ Vc C, q x * (Z x ω - a x)
  let B (C : I) := ∑ x ∈ Vc C, (q x)^2
  let F (C : I) (ω : Ω) := A C ω - B C / 8
  have hswap (u : V → ℝ) :
      (∑ C : I, p C * ∑ x ∈ Vc C, u x) = (∑ x, d x * u x) / W := by
    simp only [p, div_mul_eq_mul_div₀, ← Finset.sum_div]
    congr 1
    calc
      _ = ∑ C : I, ∑ x : V, if x ∈ Vc C then w C * u x else 0 := by
        apply Finset.sum_congr rfl
        intro C _
        rw [Finset.mul_sum, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro x _
        simp only [d, Finset.sum_mul, ite_mul, zero_mul]
  have hA (ω : Ω) : (∑ C, p C * A C ω) = tilt * X ω := by
    rw [hswap]
    simp only [← mul_assoc, hdq, ← Finset.mul_sum]
    change tilt * W * X ω / W = tilt * X ω
    rw [show tilt * W * X ω = (tilt * X ω) * W by ring, mul_div_cancel_right₀ _ hW.ne']
  have hB : (∑ C, p C * B C) ≤ tilt^2 * Q := by
    rw [hswap, div_le_iff₀ hW]
    calc
      _ ≤ ∑ _x : V, (tilt * W)^2 := by
        apply Finset.sum_le_sum
        intro x _
        rw [pow_two, ← mul_assoc, hdq, pow_two]
        exact mul_le_mul_of_nonneg_left (div_le_self (mul_nonneg htilt.le hW.le) (hd x))
          (mul_nonneg htilt.le hW.le)
      _ = _ := by simp [nsmul_eq_mul, Q, M]; ring
  have hJensen (ω : Ω) :
      Real.exp (tilt * X ω - D) ≤ ∑ C, p C * Real.exp (F C ω) := by
    have hle : tilt * X ω - D ≤ ∑ C, p C * F C ω := by
      simp only [F, mul_sub, Finset.sum_sub_distrib, ← mul_div_assoc, ← Finset.sum_div, hA]
      exact sub_le_sub_left (div_le_div_of_nonneg_right hB (by norm_num)) _
    refine (Real.exp_le_exp.mpr hle).trans ?_
    simpa only [smul_eq_mul] using convexOn_exp.map_sum_le
      (t := Finset.univ) (w := p) (p := fun C => F C ω) (fun C _ => hp C) hpSum
      (fun _ _ => Set.mem_univ _)
  have hnorm (C : I) :
      (∫ ω, Real.exp (F C ω) ∂μ) ≤ 1 := by
    calc
      _ = Real.exp (-(B C / 8)) * ∫ ω, Real.exp (A C ω) ∂μ := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        refine ae_of_all _ fun ω => ?_
        change Real.exp (F C ω) = Real.exp (-(B C / 8)) * Real.exp (A C ω)
        rw [← Real.exp_add]
        simp [F, sub_eq_add_neg, add_comm]
      _ ≤ Real.exp (-(B C / 8)) * Real.exp (B C / 8) :=
        mul_le_mul_of_nonneg_left (hClass C q hq) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have finiteTilt (S : Finset V) (b : V → ℝ) (hb : ∀ x, 0 ≤ b x) (offset : ℝ) :
      Integrable (fun ω => Real.exp ((∑ x ∈ S, b x * (Z x ω - a x)) - offset)) μ := by
    have hmeas : Measurable (fun ω => (∑ x ∈ S, b x * (Z x ω - a x)) - offset) := by
      apply Measurable.sub_const
      exact Finset.measurable_sum _ fun x _ => measurable_const.mul ((hZm x).sub_const _)
    refine (integrable_const (Real.exp ((∑ x ∈ S, b x * (1-a x)) - offset))).mono'
      (Real.measurable_exp.comp hmeas).aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
    apply Real.exp_le_exp.mpr
    exact sub_le_sub_right (Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (sub_le_sub_right (hZ x ω) _) (hb x)) _
  have hExp : Integrable (fun ω => Real.exp (tilt * X ω - D)) μ := by
    simpa only [X, Finset.mul_sum] using finiteTilt Finset.univ (fun _ => tilt) (fun _ => htilt.le) D
  have hF (C : I) : Integrable (fun ω => Real.exp (F C ω)) μ :=
    finiteTilt (Vc C) q hq (B C / 8)
  have hI : (∫ ω, Real.exp (tilt * X ω - D) ∂μ) ≤ 1 := by
    calc
      _ ≤ ∫ ω, ∑ C, p C * Real.exp (F C ω) ∂μ :=
        integral_mono hExp (integrable_finsetSum _ (fun C _ => (hF C).const_mul (p C))) hJensen
      _ = ∑ C, p C * ∫ ω, Real.exp (F C ω) ∂μ := by
        rw [integral_finsetSum _ (fun C _ => (hF C).const_mul (p C))]
        simp only [integral_const_mul]
      _ ≤ ∑ C, p C := by
        apply Finset.sum_le_sum
        intro C _
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (hnorm C) (hp C)
      _ = 1 := hpSum
  let event : Set Ω := {ω | (∑ x, a x) + t ≤ ∑ x, Z x ω}
  have hevent : event = {ω | Real.exp (tilt * t - D) ≤ Real.exp (tilt * X ω - D)} := by
    ext ω
    change (∑ x, a x) + t ≤ (∑ x, Z x ω) ↔
      Real.exp (tilt * t - D) ≤ Real.exp (tilt * X ω - D)
    rw [Real.exp_le_exp, sub_le_sub_iff_right, mul_le_mul_iff_right₀ htilt]
    dsimp only [X]
    rw [Finset.sum_sub_distrib, le_sub_iff_add_le, add_comm t]
  have hMarkov := mul_meas_ge_le_integral_of_nonneg
    (μ := μ) (f := fun ω => Real.exp (tilt * X ω - D))
    (ae_of_all _ fun _ => (Real.exp_pos _).le) hExp (Real.exp (tilt * t - D))
  rw [← hevent] at hMarkov
  change μ.real event ≤ Real.exp (-(2 * t^2 / Q))
  calc
    _ ≤ 1 / Real.exp (tilt * t - D) := (le_div_iff₀ (Real.exp_pos _)).mpr (by
      simpa only [mul_comm] using hMarkov.trans hI)
    _ = Real.exp (-(2 * t^2 / Q)) := by
      rw [one_div, ← Real.exp_neg]
      congr 1
      dsimp [D, tilt]
      field_simp [hQ.ne']
      ring

end ProdMomentConc.Regular

end

section -- NAClassMoment


open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace ProdMomentConc.Regular

/-- Negative association iterates over singleton splits. Hoeffding's lemma
bounds each centered singleton moment for variables in the unit interval. -/
theorem centered_na_class_moment_le {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : ι → Ω → ℝ) (hZm : ∀ j, Measurable (Z j))
    (hZ : ∀ j ω, 0 ≤ Z j ω ∧ Z j ω ≤ 1)
    (hNA : IsNegAssoc Z μ) (J : Finset ι) (q : ι → ℝ) (hq : ∀ j ∈ J, 0 ≤ q j) :
    (∫ ω, Real.exp (∑ j ∈ J, q j * (Z j ω - ∫ ω', Z j ω' ∂μ)) ∂μ) ≤
      Real.exp ((∑ j ∈ J, (q j) ^ 2) / 8) := by
  classical
  let mean (j : ι) : ℝ := ∫ ω, Z j ω ∂μ
  let F (K : Finset ι) (ω : Ω) : ℝ := Real.exp (∑ j ∈ K, q j * (Z j ω - mean j))
  have integrableF (K : Finset ι) (hK : ∀ j ∈ K, 0 ≤ q j) : Integrable (F K) μ := by
    have hmeas : Measurable (F K) := by
      exact (Finset.measurable_sum K
        (fun j _ => measurable_const.mul ((hZm j).sub measurable_const))).exp
    refine Integrable.of_bound hmeas.aestronglyMeasurable
      (Real.exp (∑ j ∈ K, q j * (1 - mean j))) (Filter.Eventually.of_forall fun ω => ?_)
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.mpr (Finset.sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_left (sub_le_sub_right (hZ j ω).2 _) (hK j hj))
  have singleton (j : ι) : (∫ ω, F {j} ω ∂μ) ≤ Real.exp ((q j) ^ 2 / 8) := by
    have hb : ∀ᵐ ω ∂μ, Z j ω ∈ Set.Icc (0 : ℝ) 1 :=
      Filter.Eventually.of_forall (hZ j)
    have hh := (hasSubgaussianMGF_of_mem_Icc (hZm j).aemeasurable hb).mgf_le (q j)
    have hc : (((‖((1 : ℝ) - 0)‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = 1 / 4 := by
      norm_num [NNReal.coe_div, NNReal.coe_pow]
    have hexp : (1 / 4 : ℝ) * (q j) ^ 2 / 2 = (q j) ^ 2 / 8 := by ring
    simpa only [ProbabilityTheory.mgf, F, Finset.sum_singleton, mean, hc, hexp] using hh
  change (∫ ω, F J ω ∂μ) ≤ _
  induction J using Finset.induction_on with
  | empty => simp [F]
  | @insert j T hj ih =>
    have hqj : 0 ≤ q j := hq j (Finset.mem_insert_self j T)
    have hqT (l : ι) (hl : l ∈ T) : 0 ≤ q l :=
      hq l (Finset.mem_insert_of_mem hl)
    let f (x : ({j} : Finset ι) → ℝ) : ℝ :=
      Real.exp (q j * (x ⟨j, Finset.mem_singleton_self j⟩ - mean j))
    let g (x : T → ℝ) : ℝ :=
      Real.exp (∑ l : T, q l.val * (x l - mean l.val))
    have mf : Monotone f := by
      intro x y hxy
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right (hxy _) _) hqj)
    have mg : Monotone g := by
      intro x y hxy
      exact Real.exp_le_exp.mpr (Finset.sum_le_sum fun l _ =>
        mul_le_mul_of_nonneg_left (sub_le_sub_right (hxy l) _) (hqT l.val l.property))
    have hf (ω : Ω) : f (fun l => Z l.val ω) = F {j} ω := by
      simp only [f, F, Finset.sum_singleton]
    have hg (ω : Ω) : g (fun l => Z l.val ω) = F T ω := by
      change Real.exp (∑ l : T, q l.val * (Z l.val ω - mean l.val)) = _
      rw [Finset.sum_coe_sort T (fun l => q l * (Z l ω - mean l))]
    have hsplit (ω : Ω) : F (insert j T) ω = F {j} ω * F T ω := by
      simp only [F, Finset.sum_insert hj, Finset.sum_singleton, Real.exp_add]
    have hF : Integrable (fun ω => f (fun l => Z l.val ω)) μ := by
      simp_rw [hf]
      exact integrableF {j} (fun l hl => (Finset.mem_singleton.mp hl).symm ▸ hqj)
    have hG : Integrable (fun ω => g (fun l => Z l.val ω)) μ := by
      simp_rw [hg]
      exact integrableF T hqT
    have hFG : Integrable (fun ω => f (fun l => Z l.val ω) * g (fun l => Z l.val ω)) μ := by
      simp_rw [hf, hg, ← hsplit]
      exact integrableF (insert j T) hq
    have hprod := hNA {j} T (Finset.disjoint_singleton_left.mpr hj)
      f g (Or.inl ⟨mf, mg⟩) hF hG hFG
    simp_rw [hf, hg, ← hsplit] at hprod
    calc
      _ ≤ (∫ ω, F {j} ω ∂μ) * (∫ ω, F T ω ∂μ) := hprod
      _ ≤ Real.exp ((q j) ^ 2 / 8) * Real.exp ((∑ l ∈ T, (q l) ^ 2) / 8) := by
        apply mul_le_mul (singleton j) (ih hqT) _ (Real.exp_pos _).le
        exact integral_nonneg (fun ω => Real.exp_nonneg _)
      _ = _ := by
        rw [← Real.exp_add, Finset.sum_insert hj, add_div]

#print axioms centered_na_class_moment_le

end ProdMomentConc.Regular

end

section -- A1Proof


open MeasureTheory ProbabilityTheory

namespace ProdMomentConc.Regular

theorem janson_fractional_cover_checked {Ω V ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    [Fintype V] [DecidableEq V] [Fintype ι]
    (Z : V → Ω → ℝ) (hZm : ∀ x, Measurable (Z x)) (hZ : ∀ x ω, 0 ≤ Z x ω ∧ Z x ω ≤ 1)
    (Vc : ι → Finset V) (w : ι → ℝ) (hw : ∀ j, 0 ≤ w j)
    (hcover : ∀ x, 1 ≤ ∑ j ∈ Finset.univ.filter (fun j => x ∈ Vc j), w j)
    (hNA : ∀ j, IsNegAssoc (fun x : Vc j => Z x) μ) (t : ℝ) (ht : 0 < t) :
    μ.real {ω | (∫ ω', ∑ x, Z x ω' ∂μ) + t ≤ ∑ x, Z x ω} ≤
      Real.exp (-(2 * t ^ 2 / ((∑ j, w j) * (Fintype.card V : ℝ)))) := by
  classical
  cases isEmpty_or_nonempty V with
  | inl hV =>
    letI : IsEmpty V := hV
    simp [not_le_of_gt ht, Fintype.card_eq_zero]
  | inr hV =>
    letI : Nonempty V := hV
    let a (x : V) : ℝ := ∫ ω, Z x ω ∂μ
    have hmean : (∫ ω', ∑ x, Z x ω' ∂μ) = ∑ x, a x := by
      apply integral_finsetSum
      intro x _
      exact Integrable.of_mem_Icc 0 1 (hZm x).aemeasurable (ae_of_all _ (hZ x))
    rw [hmean]
    apply arbitrary_weighted_cover_tail μ Z hZm (fun x ω => (hZ x ω).2) a Vc w hw _ _ t ht
    · intro x
      rw [← Finset.sum_filter]
      exact hcover x
    · intro C q hq
      have hh := centered_na_class_moment_le μ (fun x : Vc C => Z x)
        (fun x => hZm x) (fun x ω => hZ x ω) (hNA C)
        (Finset.univ : Finset (Vc C)) (fun x => q x) (fun x _ => hq x)
      have sumTerms (ω : Ω) : (∑ x : Vc C, q x * (Z x ω - a x)) =
          ∑ x ∈ Vc C, q x * (Z x ω - a x) :=
        Finset.sum_coe_sort (Vc C) (fun x => q x * (Z x ω - a x))
      have sumSquares : (∑ x : Vc C, (q x)^2) = ∑ x ∈ Vc C, (q x)^2 :=
        Finset.sum_coe_sort (Vc C) (fun x => (q x)^2)
      change (∫ ω, Real.exp (∑ x : Vc C, q x * (Z x ω - a x)) ∂μ) ≤
        Real.exp ((∑ x : Vc C, (q x)^2)/8) at hh
      simp_rw [sumTerms, sumSquares] at hh
      exact hh

end ProdMomentConc.Regular

end

namespace ProdMomentConc

/-- **Lemma A.1 (Janson's fractional-cover bound under negative association).**
Saks, Srinivasan, Valieva, *Concentration from Product Moments via an Additional Element of
Randomness*, arXiv:2608.04125 (held version, sha256 5218e9d0…), Lemma A.1, p.33.

Let `(Z_x)_{x∈V}` be random variables with values in `[0, 1]` and `Z := ∑_{x∈V} Z_x`. Let
`{(V_j, w_j)}_j` be a fractional cover of `V`: `V_j ⊆ V`, `w_j ≥ 0`, and `∑_{j : x ∈ V_j} w_j ≥ 1`
for every `x ∈ V`. Assume that for each `j` the variables `(Z_x)_{x∈V_j}` are negatively
associated, and let `W := ∑_j w_j`. Then for every `t > 0`,
`Pr[Z ≥ EZ + t] ≤ exp(−2t²/(W|V|))`.

**Formalization Note.** `V` is a finite type and the cover is a finite family indexed by a finite
type `ι` (the classes `Vc j` need not be distinct); since `V` has finitely many subsets, a family
with finite total weight can always be merged into such a finite one with the same `W`. The
`Z_x` are measurable (random variables). Negative association is `IsNegAssoc` (Definition 2.10). -/
theorem _root_.solution {Ω V ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    [Fintype V] [DecidableEq V] [Fintype ι]
    (Z : V → Ω → ℝ) (hZm : ∀ x, Measurable (Z x)) (hZ : ∀ x ω, 0 ≤ Z x ω ∧ Z x ω ≤ 1)
    (Vc : ι → Finset V) (w : ι → ℝ) (hw : ∀ j, 0 ≤ w j)
    (hcover : ∀ x, 1 ≤ ∑ j ∈ Finset.univ.filter (fun j => x ∈ Vc j), w j)
    (hNA : ∀ j, IsNegAssoc (fun x : Vc j => Z x) μ) (t : ℝ) (ht : 0 < t) :
    μ.real {ω | (∫ ω', ∑ x, Z x ω' ∂μ) + t ≤ ∑ x, Z x ω} ≤
      Real.exp (-(2 * t ^ 2 / ((∑ j, w j) * (Fintype.card V : ℝ)))) := @ProdMomentConc.Regular.janson_fractional_cover_checked Ω V ι _ μ _ _ _ _ Z hZm hZ Vc w hw hcover hNA t ht

end ProdMomentConc

#print axioms solution
