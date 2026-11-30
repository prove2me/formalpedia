-- Prove2me | solution 1 for MomentDRO.WorstCov.primal19_bounds_inner
-- status  : ACCEPTED   (prove)
-- author  : @moona3k
-- created : 2026-10-07T06:37:03.139989+00:00
-- url     : https://prove2.me/submissions/4d453c8a-10ec-40c4-8827-92507dd3e02b

import Definitions.hex_f6.hex_4b.Def_MomentDRO_WorstCov_Setting

section
set_option autoImplicit false
open MeasureTheory Matrix
namespace MomentWorstCodex
noncomputable def atomicLaw {n k : ℕ} (a : Fin k → Fin n → ℝ) (w : Fin k → ℝ) :
    Measure (Fin n → ℝ) := ∑ i, ENNReal.ofReal (w i) • Measure.dirac (a i)

lemma atomic_integrable {n k : ℕ} (a : Fin k → Fin n → ℝ) (w : Fin k → ℝ)
    (f : (Fin n → ℝ) → ℝ) : Integrable f (atomicLaw a w) := by
  unfold atomicLaw
  apply integrable_finsetSum_measure.mpr
  intro i hi
  exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

lemma atomic_integral {n k : ℕ} (a : Fin k → Fin n → ℝ) (w : Fin k → ℝ)
    (hw : ∀ i, 0 ≤ w i) (f : (Fin n → ℝ) → ℝ) :
    (∫ z, f z ∂atomicLaw a w) = ∑ i, w i * f (a i) := by
  unfold atomicLaw
  rw [integral_finsetSum_measure]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (hw i)]
    rfl
  · intro i hi
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

lemma atomic_probability {n k : ℕ} (a : Fin k → Fin n → ℝ) (w : Fin k → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) : IsProbabilityMeasure (atomicLaw a w) := by
  constructor
  unfold atomicLaw
  rw [Measure.finsetSum_apply]
  simp only [Measure.smul_apply,Measure.dirac_apply_of_mem (Set.mem_univ _),smul_eq_mul,mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hw i),hs]
  simp
lemma atomic_memLp_two {n k : ℕ} (a : Fin k → Fin n → ℝ) (w : Fin k → ℝ)
    (f : (Fin n → ℝ) → ℝ) : MemLp f 2 (atomicLaw a w) :=
  (memLp_two_iff_integrable_sq (atomic_integrable a w f).aestronglyMeasurable).mpr
    (atomic_integrable a w (fun z => (f z)^2))

lemma atomic_second_moments {n k : ℕ} (a : Fin k → Fin n → ℝ) (w : Fin k → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) : MomentDRO.Conf.HasSecondMoments (atomicLaw a w) :=
  ⟨atomic_probability a w hw hs,fun i => atomic_memLp_two a w (fun z => z i)⟩

end MomentWorstCodex


end


section
set_option autoImplicit false
open MeasureTheory Matrix MomentDRO.Conf MomentDRO.WorstCov
namespace MomentWorstCodex
lemma coordinate_integrable {n : ℕ} {P : Measure (Fin n → ℝ)}
    (hP : HasSecondMoments P) (i : Fin n) : Integrable (fun z => z i) P := by
  let := hP.1
  exact (hP.2 i).integrable (by norm_num)
lemma coordinate_product_integrable {n : ℕ} {P : Measure (Fin n → ℝ)}
    (hP : HasSecondMoments P) (i j : Fin n) : Integrable (fun z => z i * z j) P := by
  exact (hP.2 i).integrable_mul (hP.2 j)
lemma centered_product_integrable {n : ℕ} {P : Measure (Fin n → ℝ)}
    (hP : HasSecondMoments P) (c : Fin n → ℝ) (i j : Fin n) :
    Integrable (fun z => (z i-c i)*(z j-c j)) P := by
  let := hP.1
  have hi := (hP.2 i).sub (memLp_const (c i))
  have hj := (hP.2 j).sub (memLp_const (c j))
  exact hi.integrable_mul hj
lemma second_about_expansion {n : ℕ} {P : Measure (Fin n → ℝ)}
    (hP : HasSecondMoments P) (c : Fin n → ℝ) :
    secondMomentAbout P c = secondMomentAbout P 0 - vecMulVec (meanVec P) c -
      vecMulVec c (meanVec P) + vecMulVec c c := by
  let := hP.1
  ext i j
  change (∫ z, (z i-c i)*(z j-c j) ∂P) =
    (∫ z, (z i-0)*(z j-0) ∂P) - (∫ z,z i ∂P)*c j -
      c i*(∫ z,z j ∂P) + c i*c j
  have he : (fun z : Fin n → ℝ => (z i-c i)*(z j-c j)) =
      (fun z => ((z i*z j-z i*c j)-c i*z j)+c i*c j) := by funext z; ring
  rw [he,integral_add,integral_sub,integral_sub,integral_mul_const,integral_const_mul]
  · simp
  · exact coordinate_product_integrable hP i j
  · exact (coordinate_integrable hP i).mul_const _
  · exact (coordinate_product_integrable hP i j).sub ((coordinate_integrable hP i).mul_const _)
  · exact (coordinate_integrable hP j).const_mul _
  · exact ((coordinate_product_integrable hP i j).sub ((coordinate_integrable hP i).mul_const _)).sub ((coordinate_integrable hP j).const_mul _)
  · exact integrable_const _
end MomentWorstCodex

end


section
set_option autoImplicit false
open MeasureTheory Matrix MomentDRO.Conf MomentDRO.WorstCov
namespace MomentWorstCodex
lemma mixture_integrable {n K : ℕ} (v : Fin K → ℝ) (P : Fin K → Measure (Fin n → ℝ))
    (f : (Fin n → ℝ) → ℝ) (hf : ∀ k,Integrable f (P k)) : Integrable f (mixture v P) := by
  unfold mixture
  apply integrable_finsetSum_measure.mpr
  intro k hk
  exact (hf k).smul_measure ENNReal.ofReal_ne_top
lemma mixture_integral {n K : ℕ} (v : Fin K → ℝ) (P : Fin K → Measure (Fin n → ℝ))
    (hv : ∀ k,0 ≤ v k) (f : (Fin n → ℝ) → ℝ) (hf : ∀ k,Integrable f (P k)) :
    (∫ z,f z ∂mixture v P) = ∑ k,v k*(∫ z,f z ∂P k) := by
  unfold mixture
  rw [integral_finsetSum_measure]
  · apply Finset.sum_congr rfl
    intro k hk
    rw [integral_smul_measure,ENNReal.toReal_ofReal (hv k)]
    rfl
  · intro k hk
    exact (hf k).smul_measure ENNReal.ofReal_ne_top
lemma mixture_probability {n K : ℕ} (v : Fin K → ℝ) (P : Fin K → Measure (Fin n → ℝ))
    (hv : ∀ k,0 ≤ v k) (hs : ∑ k,v k=1) (hP : ∀ k,IsProbabilityMeasure (P k)) :
    IsProbabilityMeasure (mixture v P) := by
  constructor
  unfold mixture
  rw [Measure.finsetSum_apply]
  have he (k : Fin K) : P k Set.univ=1 := by let := hP k; exact measure_univ
  simp only [Measure.smul_apply,he,smul_eq_mul,mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => hv k),hs]
  simp
lemma mixture_memLp_two {n K : ℕ} (v : Fin K → ℝ) (P : Fin K → Measure (Fin n → ℝ))
    (f : (Fin n → ℝ) → ℝ) (hm : Measurable f) (hP : ∀ k,MemLp f 2 (P k)) :
    MemLp f 2 (mixture v P) := by
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  exact mixture_integrable v P (fun z => (f z)^2) (fun k => (hP k).integrable_sq)
lemma mixture_second_moments {n K : ℕ} (v : Fin K → ℝ) (P : Fin K → Measure (Fin n → ℝ))
    (hv : ∀ k,0 ≤ v k) (hs : ∑ k,v k=1) (hP : ∀ k,HasSecondMoments (P k)) :
    HasSecondMoments (mixture v P) := by
  refine ⟨mixture_probability v P hv hs (fun k => (hP k).1),?_⟩
  intro i
  exact mixture_memLp_two v P (fun z => z i) (measurable_pi_apply i) (fun k => (hP k).2 i)
lemma mixture_mean {n K : ℕ} (v : Fin K → ℝ) (P : Fin K → Measure (Fin n → ℝ))
    (hv : ∀ k,0 ≤ v k) (hP : ∀ k,HasSecondMoments (P k)) :
    meanVec (mixture v P) = ∑ k,v k • meanVec (P k) := by
  ext i
  change (∫ z,z i ∂mixture v P) = _
  rw [mixture_integral v P hv _ (fun k => coordinate_integrable (hP k) i)]
  simp [meanVec,Finset.sum_apply]
lemma mixture_second_about {n K : ℕ} (v : Fin K → ℝ) (P : Fin K → Measure (Fin n → ℝ))
    (hv : ∀ k,0 ≤ v k) (hP : ∀ k,HasSecondMoments (P k)) (c : Fin n → ℝ) :
    secondMomentAbout (mixture v P) c = ∑ k,v k • secondMomentAbout (P k) c := by
  ext i j
  change (∫ z,(z i-c i)*(z j-c j) ∂mixture v P) = _
  rw [mixture_integral v P hv _ (fun k => centered_product_integrable (hP k) c i j)]
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  rfl
end MomentWorstCodex


end


section
set_option autoImplicit false
open MeasureTheory Matrix MomentDRO.Conf MomentDRO.WorstCov
namespace MomentWorstCodex
lemma dot_integrable {n : ℕ} {P : Measure (Fin n → ℝ)} (hP : HasSecondMoments P)
    (x : Fin n → ℝ) : Integrable (fun z => z ⬝ᵥ x) P := by
  exact integrable_finsetSum _ (fun i _ => (coordinate_integrable hP i).mul_const (x i))
lemma dot_integral {n : ℕ} {P : Measure (Fin n → ℝ)} (hP : HasSecondMoments P)
    (x : Fin n → ℝ) : (∫ z,z ⬝ᵥ x ∂P) = x ⬝ᵥ meanVec P := by
  unfold dotProduct
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [integral_mul_const,mul_comm]
    rfl
  · intro i hi
    exact (coordinate_integrable hP i).mul_const _
lemma piece_integrable {n K : ℕ} {P : Measure (Fin n → ℝ)} (hP : HasSecondMoments P)
    (a b : Fin K → ℝ) (x : Fin n → ℝ) (k : Fin K) :
    Integrable (fun z => -(a k)*(z ⬝ᵥ x)-b k) P := by
  let := hP.1
  exact ((dot_integrable hP x).const_mul _).sub (integrable_const _)
lemma cost_integrable {n K : ℕ} [NeZero K] {P : Measure (Fin n → ℝ)}
    (hP : HasSecondMoments P) (a b : Fin K → ℝ) (x : Fin n → ℝ) :
    Integrable (pwCost a b x) P := by
  have hi : Integrable (Finset.univ.sup' Finset.univ_nonempty
      (fun k : Fin K => fun z : Fin n → ℝ => -(a k)*(z ⬝ᵥ x)-b k)) P := by
    refine Finset.sup'_induction Finset.univ_nonempty _ (p := fun f => Integrable f P) ?_ ?_
    · intro f hf g hg
      exact hf.sup hg
    · intro k hk
      exact piece_integrable hP a b x k
  have he : (Finset.univ.sup' Finset.univ_nonempty
      (fun k : Fin K => fun z : Fin n → ℝ => -(a k)*(z ⬝ᵥ x)-b k)) = pwCost a b x := by
    funext z
    exact Finset.sup'_apply _ _ _
  rw [he] at hi
  exact hi
lemma piece_integral {n K : ℕ} {P : Measure (Fin n → ℝ)} (hP : HasSecondMoments P)
    (a b : Fin K → ℝ) (x : Fin n → ℝ) (k : Fin K) :
    (∫ z,-(a k)*(z ⬝ᵥ x)-b k ∂P) = -(a k)*(x ⬝ᵥ meanVec P)-b k := by
  let := hP.1
  rw [integral_sub ((dot_integrable hP x).const_mul _) (integrable_const _),
    integral_const_mul,dot_integral hP x]
  simp
end MomentWorstCodex

end


section
set_option autoImplicit false
open MeasureTheory Matrix MomentDRO.Conf MomentDRO.WorstCov
namespace MomentWorstCodex
lemma cost_continuous {n K : ℕ} [NeZero K] (a b : Fin K → ℝ) (x : Fin n → ℝ) :
    Continuous (pwCost a b x) := by
  apply Continuous.finset_sup'_apply Finset.univ_nonempty
  intro k hk
  fun_prop

def argmaxPred {n K : ℕ} [NeZero K] (a b : Fin K → ℝ) (x z : Fin n → ℝ) (k : ℕ) : Prop :=
  ∃ h : k<K, -(a ⟨k,h⟩)*(z ⬝ᵥ x)-b ⟨k,h⟩=pwCost a b x z
lemma argmax_exists {n K : ℕ} [NeZero K] (a b : Fin K → ℝ) (x z : Fin n → ℝ) :
    ∃ k : ℕ,argmaxPred a b x z k := by
  obtain ⟨k,hk,he⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun k : Fin K => -(a k)*(z ⬝ᵥ x)-b k)
  exact ⟨k.val,k.isLt,he.symm⟩
noncomputable def costIndex {n K : ℕ} [NeZero K] (a b : Fin K → ℝ) (x z : Fin n → ℝ) : ℕ := by
  classical
  exact Nat.find (argmax_exists a b x z)
lemma cost_index_lt {n K : ℕ} [NeZero K] (a b : Fin K → ℝ) (x z : Fin n → ℝ) :
    costIndex a b x z<K := by
  classical
  obtain ⟨hk,he⟩ := Nat.find_spec (argmax_exists a b x z)
  exact hk
lemma cost_index_measurable {n K : ℕ} [NeZero K] (a b : Fin K → ℝ) (x : Fin n → ℝ) :
    Measurable (costIndex a b x) := by
  classical
  apply measurable_find (argmax_exists a b x)
  intro k
  by_cases hk : k<K
  · have he : {z : Fin n → ℝ | argmaxPred a b x z k} =
        {z | -(a ⟨k,hk⟩)*(z ⬝ᵥ x)-b ⟨k,hk⟩=pwCost a b x z} := by
      ext z
      simp only [Set.mem_ofPred_eq,argmaxPred]
      exact ⟨fun ⟨h,he⟩ => he,fun he => ⟨hk,he⟩⟩
    rw [he]
    exact (isClosed_eq (by fun_prop) (cost_continuous a b x)).measurableSet
  · have he : {z : Fin n → ℝ | argmaxPred a b x z k}=∅ := by
      ext z
      simp [argmaxPred,hk]
    rw [he]
    exact MeasurableSet.empty

def costCell {n K : ℕ} [NeZero K] (a b : Fin K → ℝ) (x : Fin n → ℝ) (k : Fin K) :
    Set (Fin n → ℝ) := {z | costIndex a b x z=k.val}
lemma cost_cell_measurable {n K : ℕ} [NeZero K] (a b : Fin K → ℝ) (x : Fin n → ℝ) (k : Fin K) :
    MeasurableSet (costCell a b x k) :=
  (cost_index_measurable a b x) (measurableSet_singleton k.val)
lemma cost_cell_cover {n K : ℕ} [NeZero K] (a b : Fin K → ℝ) (x z : Fin n → ℝ) :
    ∃ k : Fin K,z ∈ costCell a b x k :=
  ⟨⟨costIndex a b x z,cost_index_lt a b x z⟩,rfl⟩
lemma cost_cell_value {n K : ℕ} [NeZero K] (a b : Fin K → ℝ) (x z : Fin n → ℝ)
    (k : Fin K) (hk : z ∈ costCell a b x k) :
    -(a k)*(z ⬝ᵥ x)-b k=pwCost a b x z := by
  classical
  have hs : argmaxPred a b x z (costIndex a b x z) := Nat.find_spec (argmax_exists a b x z)
  obtain ⟨hlt,he⟩ := hs
  have heq : (⟨costIndex a b x z,hlt⟩ : Fin K)=k := Fin.ext hk
  rwa [heq] at he
lemma cost_cells_disjoint {n K : ℕ} [NeZero K] (a b : Fin K → ℝ) (x : Fin n → ℝ) :
    Pairwise (fun i j => Disjoint (costCell a b x i) (costCell a b x j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro z hi hj
  apply hij
  exact Fin.ext (hi.symm.trans hj)
lemma cost_cells_union {n K : ℕ} [NeZero K] (a b : Fin K → ℝ) (x : Fin n → ℝ) :
    (⋃ k : Fin K,costCell a b x k)=Set.univ := by
  apply Set.eq_univ_of_forall
  intro z
  obtain ⟨k,hk⟩ := cost_cell_cover a b x z
  exact Set.mem_iUnion.mpr ⟨k,hk⟩
lemma cost_restrict_sum {n K : ℕ} [NeZero K] (a b : Fin K → ℝ) (x : Fin n → ℝ)
    (P : Measure (Fin n → ℝ)) : (∑ k : Fin K,P.restrict (costCell a b x k))=P := by
  have hh := Measure.restrict_iUnion (μ:=P) (cost_cells_disjoint a b x) (cost_cell_measurable a b x)
  rw [cost_cells_union,Measure.restrict_univ] at hh
  simpa [Measure.sum_fintype] using hh.symm
end MomentWorstCodex


end


section
set_option autoImplicit false
open MeasureTheory Matrix MomentDRO.Conf MomentDRO.WorstCov
namespace MomentWorstCodex
lemma partition_integral {n K : ℕ} [NeZero K] (a b : Fin K → ℝ) (x : Fin n → ℝ)
    (P : Measure (Fin n → ℝ)) (f : (Fin n → ℝ) → ℝ) (hf : Integrable f P) :
    (∫ z,f z ∂P)=∑ k : Fin K,∫ z,f z ∂P.restrict (costCell a b x k) := by
  calc
    _ = ∫ z,f z ∂(∑ k : Fin K,P.restrict (costCell a b x k)) := by rw [cost_restrict_sum]
    _ = _ := integral_finsetSum_measure (fun k _ => hf.restrict)
lemma partition_cost_integral {n K : ℕ} [NeZero K] (a b : Fin K → ℝ) (x : Fin n → ℝ)
    (P : Measure (Fin n → ℝ)) (hP : HasSecondMoments P) :
    (∫ z,pwCost a b x z ∂P)=∑ k : Fin K,∫ z,-(a k)*(z ⬝ᵥ x)-b k ∂P.restrict (costCell a b x k) := by
  rw [partition_integral a b x P _ (cost_integrable hP a b x)]
  apply Finset.sum_congr rfl
  intro k hk
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (cost_cell_measurable a b x k)] with z hz
  exact (cost_cell_value a b x z k hz).symm
end MomentWorstCodex

end


section
set_option autoImplicit false
open MeasureTheory Matrix MomentDRO.Conf
namespace MomentWorstCodex
lemma finite_coordinate_integrable {n : ℕ} (P : Measure (Fin n → ℝ)) [IsFiniteMeasure P]
    (hP : ∀ i,MemLp (fun z => z i) 2 P) (i : Fin n) : Integrable (fun z => z i) P :=
  (hP i).integrable (by norm_num)
lemma finite_centered_memLp {n : ℕ} (P : Measure (Fin n → ℝ)) [IsFiniteMeasure P]
    (hP : ∀ i,MemLp (fun z => z i) 2 P) (c : Fin n → ℝ) (i : Fin n) :
    MemLp (fun z => z i-c i) 2 P :=
  (hP i).sub (memLp_const _)
noncomputable def centeredFirst {n : ℕ} (P : Measure (Fin n → ℝ)) (c : Fin n → ℝ) :
    Fin n → ℝ := fun i => ∫ z,z i-c i ∂P
noncomputable def lawMass {n : ℕ} (P : Measure (Fin n → ℝ)) : ℝ := ∫ _ ,(1 : ℝ) ∂P
lemma finite_mean_decomposition {n : ℕ} (P : Measure (Fin n → ℝ)) [IsFiniteMeasure P]
    (hP : ∀ i,MemLp (fun z => z i) 2 P) (c : Fin n → ℝ) :
    meanVec P=centeredFirst P c+lawMass P • c := by
  ext i
  change (∫ z,z i ∂P)=(∫ z,z i-c i ∂P)+(∫ _,(1 : ℝ) ∂P)*c i
  rw [integral_sub (finite_coordinate_integrable P hP i) (integrable_const _)]
  simp only [integral_const,smul_eq_mul,mul_one]
  ring
lemma finite_dot_integral {n : ℕ} (P : Measure (Fin n → ℝ)) [IsFiniteMeasure P]
    (hP : ∀ i,MemLp (fun z => z i) 2 P) (x : Fin n → ℝ) :
    (∫ z,z ⬝ᵥ x ∂P)=x ⬝ᵥ meanVec P := by
  unfold dotProduct
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [integral_mul_const,mul_comm]
    rfl
  · intro i hi
    exact (finite_coordinate_integrable P hP i).mul_const _
lemma finite_piece_integral {n : ℕ} (P : Measure (Fin n → ℝ)) [IsFiniteMeasure P]
    (hP : ∀ i,MemLp (fun z => z i) 2 P) (c x : Fin n → ℝ) (a b : ℝ) :
    (∫ z,-a*(z ⬝ᵥ x)-b ∂P) =
      -a*(x ⬝ᵥ (centeredFirst P c+lawMass P • c))-b*lawMass P := by
  have hi : Integrable (fun z => z ⬝ᵥ x) P :=
    integrable_finsetSum _ (fun i _ => (finite_coordinate_integrable P hP i).mul_const _)
  rw [integral_sub (hi.const_mul _) (integrable_const _),integral_const_mul,
    finite_dot_integral P hP x,finite_mean_decomposition P hP c]
  simp [lawMass,integral_const,smul_eq_mul,mul_comm]
end MomentWorstCodex

end


section
set_option autoImplicit false
open MeasureTheory Matrix MomentDRO.Conf MomentDRO.WorstCov
namespace MomentWorstCodex
lemma partition_second_sum {n K : ℕ} [NeZero K] (a b : Fin K → ℝ) (x c : Fin n → ℝ)
    (P : Measure (Fin n → ℝ)) (hP : HasSecondMoments P) :
    (∑ k : Fin K,secondMomentAbout (P.restrict (costCell a b x k)) c)=secondMomentAbout P c := by
  ext i j
  rw [Matrix.sum_apply]
  change (∑ k : Fin K,∫ z,(z i-c i)*(z j-c j) ∂P.restrict (costCell a b x k))=
    ∫ z,(z i-c i)*(z j-c j) ∂P
  exact (partition_integral a b x P _ (centered_product_integrable hP c i j)).symm
lemma partition_first_sum {n K : ℕ} [NeZero K] (a b : Fin K → ℝ) (x c : Fin n → ℝ)
    (P : Measure (Fin n → ℝ)) (hP : HasSecondMoments P) :
    (∑ k : Fin K,centeredFirst (P.restrict (costCell a b x k)) c)=meanVec P-c := by
  let := hP.1
  ext i
  rw [Finset.sum_apply]
  change (∑ k : Fin K,∫ z,z i-c i ∂P.restrict (costCell a b x k))=(∫ z,z i ∂P)-c i
  rw [← partition_integral a b x P (fun z => z i-c i) ((coordinate_integrable hP i).sub (integrable_const _))]
  rw [integral_sub (coordinate_integrable hP i) (integrable_const _)]
  simp
lemma partition_mass_sum {n K : ℕ} [NeZero K] (a b : Fin K → ℝ) (x : Fin n → ℝ)
    (P : Measure (Fin n → ℝ)) (hP : HasSecondMoments P) :
    (∑ k : Fin K,lawMass (P.restrict (costCell a b x k)))=1 := by
  let := hP.1
  change (∑ k : Fin K,∫ _,(1 : ℝ) ∂P.restrict (costCell a b x k))=1
  rw [← partition_integral a b x P _ (integrable_const _)]
  simp
end MomentWorstCodex

end


section
set_option autoImplicit false
open MeasureTheory Matrix
namespace MomentWorstCodex
noncomputable def gramMoment {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    (P : Measure α) (f : α → ι → ℝ) : Matrix ι ι ℝ := of fun i j => ∫ z,f z i*f z j ∂P
lemma gram_quadratic {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    (P : Measure α) (f : α → ι → ℝ) (hf : ∀ i,MemLp (fun z => f z i) 2 P) (q : ι → ℝ) :
    (∫ z,(q ⬝ᵥ f z)^2 ∂P) = q ⬝ᵥ ((gramMoment P f)*ᵥ q) := by
  classical
  have hij (i j : ι) : Integrable (fun z => q i*(f z i*f z j)*q j) P :=
    ((hf i).integrable_mul (hf j)).const_mul (q i) |>.mul_const (q j)
  have hp : (fun z => (q ⬝ᵥ f z)^2) =
      (fun z => ∑ i : ι,∑ j : ι,q i*(f z i*f z j)*q j) := by
    funext z
    unfold dotProduct
    rw [pow_two,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [hp,integral_finsetSum]
  · change (∑ i : ι, ∫ z,∑ j : ι,q i*(f z i*f z j)*q j ∂P) =
      ∑ i : ι,q i*(∑ j : ι,(∫ z,f z i*f z j ∂P)*q j)
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mul_sum,integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro j hj
      rw [integral_mul_const,integral_const_mul]
      ring
    · intro j hj
      exact hij i j
  · intro i hi
    exact integrable_finsetSum _ (fun j _ => hij i j)
lemma gram_moment_psd {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    (P : Measure α) (f : α → ι → ℝ) (hf : ∀ i,MemLp (fun z => f z i) 2 P) :
    (gramMoment P f).PosSemidef := by
  have hh : (gramMoment P f).IsHermitian := by
    ext i j
    change star (∫ z,f z j*f z i ∂P) = ∫ z,f z i*f z j ∂P
    simp only [star_trivial]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun z => mul_comm _ _)
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hh
  intro q
  simp only [star_trivial]
  rw [← gram_quadratic P f hf q]
  exact integral_nonneg (fun z => sq_nonneg _)
end MomentWorstCodex

end


section
set_option autoImplicit false
open MeasureTheory Matrix MomentDRO.Conf MomentDRO.WorstCov
namespace MomentWorstCodex
lemma bordered_moment_psd {n : ℕ} (P : Measure (Fin n → ℝ)) [IsFiniteMeasure P]
    (hP : ∀ i,MemLp (fun z => z i) 2 P) (c : Fin n → ℝ) :
    (bordered (secondMomentAbout P c) (centeredFirst P c) (lawMass P)).PosSemidef := by
  let f : (Fin n → ℝ) → (Fin n ⊕ Fin 1) → ℝ := fun z => Sum.elim (fun i => z i-c i) (fun _ => 1)
  have hf (i : Fin n ⊕ Fin 1) : MemLp (fun z => f z i) 2 P := by
    rcases i with i | i
    · exact finite_centered_memLp P hP c i
    · exact memLp_const 1
  have he : gramMoment P f=bordered (secondMomentAbout P c) (centeredFirst P c) (lawMass P) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [gramMoment,f,bordered,Matrix.fromBlocks,secondMomentAbout,centeredFirst,lawMass]
  rw [← he]
  exact gram_moment_psd P f hf
lemma law_mass_nonnegative {n : ℕ} (P : Measure (Fin n → ℝ)) : 0 ≤ lawMass P :=
  integral_nonneg (fun _ => by norm_num)
end MomentWorstCodex

end


section
set_option autoImplicit false
open MeasureTheory Matrix MomentDRO.Conf MomentDRO.WorstCov
namespace MomentWorstCodex
lemma fixed_mean_of_mem {n : ℕ} (μ : Fin n → ℝ) (Sig : Matrix (Fin n) (Fin n) ℝ)
    (hSig : Sig.PosDef) (γ : ℝ) (Q : Measure (Fin n → ℝ)) (hQ : Q ∈ D1 Set.univ μ Sig 0 γ) :
    meanVec Q=μ := by
  have hInv : Sig⁻¹.PosDef := Matrix.posDef_inv_iff.mpr hSig
  have hz : meanVec Q-μ=0 := by
    by_contra hn
    have hp := hInv.dotProduct_mulVec_pos hn
    simp only [star_trivial] at hp
    have hb := hQ.2.2.1
    change (meanVec Q-μ) ⬝ᵥ (Sig⁻¹*ᵥ (meanVec Q-μ)) ≤ 0 at hb
    exact (not_lt_of_ge hb) hp
  exact sub_eq_zero.mp hz
end MomentWorstCodex

end


section
set_option autoImplicit false
open MeasureTheory Matrix MomentDRO.Conf MomentDRO.WorstCov
namespace MomentWorstCodex
lemma fixed_law_certificate {n K : ℕ} [NeZero K] (a b : Fin K → ℝ) (x μ : Fin n → ℝ)
    (Sig : Matrix (Fin n) (Fin n) ℝ) (hSig : Sig.PosDef) (γ : ℝ)
    (Q : Measure (Fin n → ℝ)) (hQ : Q ∈ D1 Set.univ μ Sig 0 γ) :
    ∃ (L : Fin K → Matrix (Fin n) (Fin n) ℝ) (l : Fin K → Fin n → ℝ) (v : Fin K → ℝ),
      Feasible19 μ Sig γ L l v ∧ (∫ y,pwCost a b x y ∂Q)=obj19 a b x l v := by
  have hP : HasSecondMoments Q := hQ.1
  let := hP.1
  have hmean := fixed_mean_of_mem μ Sig hSig γ Q hQ
  let R : Fin K → Measure (Fin n → ℝ) := fun k => Q.restrict (costCell a b x k)
  let L : Fin K → Matrix (Fin n) (Fin n) ℝ := fun k => secondMomentAbout (R k) 0
  let l : Fin K → Fin n → ℝ := fun k => meanVec (R k)
  let v : Fin K → ℝ := fun k => lawMass (R k)
  have hm0 (P : Measure (Fin n → ℝ)) : centeredFirst P 0=meanVec P := by
    ext i
    simp [centeredFirst,meanVec]
  have hsL : ∑ k,L k=secondMomentAbout Q 0 := partition_second_sum a b x 0 Q hP
  have hsl : ∑ k,l k=μ := by
    have hh := partition_first_sum a b x 0 Q hP
    simp only [hm0,sub_zero,hmean] at hh
    exact hh
  have he : secondMomentAbout Q μ=secondMomentAbout Q 0-vecMulVec μ μ := by
    rw [second_about_expansion hP μ,hmean]
    abel
  have hf : Feasible19 μ Sig γ L l v := by
    refine ⟨?_,⟨hsl,partition_mass_sum a b x Q hP⟩,?_⟩
    · rw [hsL]
      change (γ • Sig+vecMulVec μ μ-secondMomentAbout Q 0).PosSemidef
      have hh : γ • Sig+vecMulVec μ μ-secondMomentAbout Q 0=γ • Sig-secondMomentAbout Q μ := by
        rw [he]
        abel
      rw [hh]
      exact hQ.2.2.2
    · intro k
      have hh := bordered_moment_psd (R k) (fun i => (hP.2 i).restrict _) 0
      rwa [hm0] at hh
  refine ⟨L,l,v,hf,?_⟩
  rw [partition_cost_integral a b x Q hP]
  unfold obj19
  apply Finset.sum_congr rfl
  intro k hk
  have hh := finite_piece_integral (R k) (fun i => (hP.2 i).restrict _) 0 x (a k) (b k)
  simpa only [hm0,smul_zero,add_zero] using hh
end MomentWorstCodex

end


section
set_option autoImplicit false
open MeasureTheory Matrix MomentDRO.WorstCov
theorem solution {n K : ℕ} [NeZero K] (a b : Fin K → ℝ) (x : Fin n → ℝ)
    (μhat : Fin n → ℝ) (Sighat : Matrix (Fin n) (Fin n) ℝ) (hSig : Sighat.PosDef)
    (γ2 : ℝ) (hγ2 : 0 < γ2) :
    ∀ Q ∈ D1 Set.univ μhat Sighat 0 γ2,
      ∃ (Lam : Fin K → Matrix (Fin n) (Fin n) ℝ) (lam : Fin K → Fin n → ℝ) (nu : Fin K → ℝ),
        Feasible19 μhat Sighat γ2 Lam lam nu ∧
          ∫ ξ, pwCost a b x ξ ∂Q ≤ obj19 a b x lam nu  := by
  intro Q hQ
  obtain ⟨L,l,v,hf,he⟩ := MomentWorstCodex.fixed_law_certificate a b x μhat Sighat hSig γ2 Q hQ
  exact ⟨L,l,v,hf,he.le⟩


end

#print axioms solution
