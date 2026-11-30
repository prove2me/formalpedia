-- Prove2me | solution 1 for Kyprianou.Ch06.geometricIIDMarkSumTransform
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T13:36:43.008992+00:00
-- url     : https://prove2.me/submissions/45be35c5-1e45-4c6b-959d-8009e501383b

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
open MeasureTheory Set Filter Function
open scoped ENNReal BigOperators
set_option autoImplicit false

/-- A geometric number of independent iid marks has the resolvent transform
of the common mark law for any bounded measurable multiplicative character. -/
theorem solution {E : Type} [MeasurableSpace E] [AddCommMonoid E] [MeasurableAdd₂ E]
    (mu : Measure E) [IsProbabilityMeasure mu]
    (Q : Measure (Nat × (Nat → E))) [IsProbabilityMeasure Q]
    (r : ENNReal) (hr : 0 < r) (hr1 : r < 1)
    (hc : ∀ k : Nat, Q {z | z.1=k} = r*(1-r)^k)
    (hm : ∀ i (A : Set E), MeasurableSet A → Q {z | z.2 i∈A}=mu A)
    (hi : ∀ k (A : Fin k → Set E), (∀ i, MeasurableSet (A i)) →
      Q {z | ∀ i : Fin k, z.2 i∈A i} = ∏ i : Fin k, Q {z | z.2 i∈A i})
    (hind : ∀ k m (A : Fin m → Set E), (∀ i, MeasurableSet (A i)) →
      Q {z | z.1=k ∧ ∀ i : Fin m, z.2 i∈A i} =
        Q {z | z.1=k} * Q {z | ∀ i : Fin m, z.2 i∈A i})
    (f : E → Complex) (hf : Measurable f) (hb : ∀ x, ‖f x‖≤1)
    (h0 : f 0=1) (hadd : ∀ x y, f (x+y)=f x*f y) :
    (∫ z, f (∑ i ∈ Finset.range z.1, z.2 i) ∂Q) =
      (↑r.toReal : Complex) / (1-(↑(1-r).toReal : Complex)*(∫ x, f x ∂mu)) := by
  let A (k : Nat) : Set (Nat × (Nat → E)) := {z | z.1=k}
  have hA (k : Nat) : MeasurableSet (A k) := measurable_fst (measurableSet_singleton _)
  have hd : Pairwise (Disjoint on A) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun w hi hj => hij ((show w.1=i from hi).symm.trans (show w.1=j from hj))
  have hu : (⋃ k, A k)=univ := by
    ext w
    simp only [mem_iUnion,mem_univ,iff_true]
    exact ⟨w.1,rfl⟩
  let V (k : Nat) (z : Nat × (Nat → E)) : Fin k → E := fun i => z.2 i
  have hV (k : Nat) : Measurable (V k) :=
    measurable_pi_lambda _ fun i => (measurable_pi_apply i.val).comp measurable_snd
  have hmap (k : Nat) : (Q.restrict (A k)).map (V k) =
      Q (A k) • Measure.pi (fun _ : Fin k => mu) := by
    apply ext_of_generate_finite
      (Set.pi univ '' Set.pi univ (fun _ : Fin k => {s : Set E | MeasurableSet s}))
      generateFrom_pi.symm isPiSystem_pi
    · rintro _ ⟨B,hB,rfl⟩
      have hBi (i : Fin k) : MeasurableSet (B i) := hB i (mem_univ i)
      have hBm : MeasurableSet (Set.pi univ B) :=
        MeasurableSet.pi (to_countable univ) fun i _ => hBi i
      rw [Measure.map_apply (hV k) hBm,Measure.restrict_apply (hV k hBm),
        Measure.smul_apply,Measure.pi_pi,smul_eq_mul]
      have h := hind k k B hBi
      rw [hi k B hBi] at h
      simp_rw [hm _ _ (hBi _)] at h
      have he : V k ⁻¹' (Set.pi univ B) ∩ A k = {z | z.1=k ∧ ∀ i : Fin k, z.2 i ∈ B i} := by
        ext z
        simp [V,A,Set.mem_univ_pi,and_comm]
      rw [he]
      exact h
    · rw [Measure.map_apply (hV k) MeasurableSet.univ,Set.preimage_univ,
        Measure.restrict_apply MeasurableSet.univ,Measure.smul_apply,Measure.pi_univ]
      simp
  let W (z : Nat × (Nat → E)) : E := ∑ i ∈ Finset.range z.1, z.2 i
  have hW : Measurable W := by
    let F (z : Nat × (Nat → E)) := ∑ i ∈ Finset.range z.1, z.2 i
    change Measurable F
    apply measurable_from_prod_countable_right
    intro n
    change Measurable (fun y : Nat → E => ∑ i ∈ Finset.range n, y i)
    exact Finset.measurable_sum _ fun i _ => measurable_pi_apply i
  have hInt : Integrable (fun z => f (W z)) Q := (integrable_const (1:Real)).mono'
    (hf.comp hW).aestronglyMeasurable (Eventually.of_forall fun z => hb _)
  have hsum (k : Nat) (z : Nat × (Nat → E)) : f (∑ i ∈ Finset.range k, z.2 i) =
      ∏ i : Fin k, f (V k z i) := by
    change f (∑ i ∈ Finset.range k, z.2 i) = ∏ i : Fin k, (fun j : Nat => f (z.2 j)) i
    rw [Fin.prod_univ_eq_prod_range (fun j : Nat => f (z.2 j))]
    induction (Finset.range k) using Finset.induction_on with
    | empty => simp [h0]
    | @insert a t ha ih => rw [Finset.sum_insert ha,Finset.prod_insert ha,hadd,ih]
  have hterm (k : Nat) : (∫ z in A k, f (W z) ∂Q) =
      (↑(Q (A k)).toReal : Complex) * (∫ x, f x ∂mu)^k := by
    have he : (∫ z in A k, f (W z) ∂Q) =
        ∫ z in A k, ∏ i : Fin k, f (V k z i) ∂Q := by
      apply setIntegral_congr_fun (hA k)
      intro z hz
      have hz' : z.1=k := hz
      dsimp [W]
      rw [hz']
      exact hsum k z
    rw [he]
    have hmeas : Measurable (fun v : Fin k → E => ∏ i, f (v i)) :=
      Finset.measurable_prod _ fun i _ => hf.comp (measurable_pi_apply i)
    rw [← integral_map (hV k).aemeasurable hmeas.aestronglyMeasurable,hmap,
      integral_smul_measure,integral_fintype_prod_eq_pow,Fintype.card_fin,Complex.real_smul]
  have hmu : ‖∫ x, f x ∂mu‖≤1 := by
    simpa [measureReal_def] using
      (norm_integral_le_of_norm_le_const (μ := mu) (C := (1:Real)) (Eventually.of_forall hb))
  have ht : (1-r).toReal < 1 := by
    have hrt : r ≠ ⊤ := ne_top_of_lt (hr1.trans ENNReal.one_lt_top)
    rw [ENNReal.toReal_sub_of_le hr1.le ENNReal.one_ne_top,ENNReal.toReal_one]
    exact sub_lt_self _ (ENNReal.toReal_pos (ne_of_gt hr) hrt)
  have hz : ‖(↑(1-r).toReal : Complex)*(∫ x, f x ∂mu)‖<1 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg]
    exact (mul_le_of_le_one_right ENNReal.toReal_nonneg hmu).trans_lt ht
  change (∫ z, f (W z) ∂Q) = _
  have h := integral_iUnion hA hd hInt.integrableOn
  rw [hu,Measure.restrict_univ] at h
  rw [h]
  simp_rw [hterm]
  have hcoef (k : Nat) : (↑(Q (A k)).toReal : Complex)*(∫ x, f x ∂mu)^k =
      (↑r.toReal : Complex)*((↑(1-r).toReal : Complex)*(∫ x, f x ∂mu))^k := by
    rw [show Q (A k)=r*(1-r)^k from hc k,ENNReal.toReal_mul,ENNReal.toReal_pow]
    push_cast
    rw [mul_pow]
    ring
  simp_rw [hcoef]
  rw [tsum_mul_left,tsum_geometric_of_norm_lt_one hz,div_eq_mul_inv]
