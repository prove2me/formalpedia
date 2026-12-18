-- Prove2me | solution 1 for IntegerSumAmplification.Main.lemma_6_5
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-17T23:38:57.42895+00:00
-- url     : https://prove2.me/submissions/09241fc4-dcc1-4c77-b158-b49d702d1dc7

import Definitions.hex_f8.hex_d7.Def_IntegerSumAmplification_Main_OrderStatistic
open MeasureTheory
open ProbabilityTheory Filter Finset Real IntegerSumAmplification.Main
open scoped ENNReal NNReal
noncomputable section
namespace Amplify
set_option maxHeartbeats 1200000
variable {W : Type} [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]
variable {k L n m : ℕ}
instance prob (D : Measure W) [IsProbabilityMeasure D] (k : ℕ) :
    IsProbabilityMeasure (productLaw D k) := by unfold productLaw; infer_instance

def pick (k : ℕ) := ((k : ℝ≥0∞)⁻¹ • Measure.count : Measure (Fin k))

instance pickProb [NeZero k] : IsProbabilityMeasure (pick k) := by
  constructor
  simp [pick, Measure.count_univ, ENNReal.inv_mul_cancel, NeZero.ne k]

instance rprob (D : Measure (LabeledInput n m)) [IsProbabilityMeasure D] (k : ℕ) [NeZero k] :
    IsProbabilityMeasure (restrictionLaw D k) := by
  change IsProbabilityMeasure ((pick k).prod (productLaw D k))
  infer_instance

instance dprob (D : Measure (LabeledInput n m)) [IsProbabilityMeasure D] (k L : ℕ) [NeZero k] :
    IsProbabilityMeasure (decodingLaw D k L) := by unfold decodingLaw; infer_instance

def flipAt (i : Fin k) : W × (Fin k → W) ≃ W × (Fin k → W) :=
  Function.Involutive.toPerm (fun z => (z.2 i,Function.update z.2 i z.1))
    (by rintro ⟨w,z⟩;simp)

variable (D : Measure W) [IsProbabilityMeasure D]

lemma exchange (i : Fin k) (f : W × (Fin k → W) → ℝ) :
    (∫ x, f (flipAt i x) ∂D.prod (productLaw D k)) =
      ∫ x, f x ∂D.prod (productLaw D k) := by
  rw [integral_fintype Integrable.of_finite, integral_fintype Integrable.of_finite]
  refine Eq.trans ?_ ((flipAt i).sum_comp (fun x => (D.prod (productLaw D k)).real {x} • f x))
  apply sum_congr rfl
  rintro ⟨w,z⟩ _
  congr 1
  unfold Measure.real
  congr 1
  change D.prod (productLaw D k) {(w,z)} =
    D.prod (productLaw D k) {(z i,Function.update z i w)}
  rw [← Set.singleton_prod_singleton,← Set.singleton_prod_singleton,Measure.prod_prod,Measure.prod_prod,productLaw,Measure.pi_singleton,
    Measure.pi_singleton,← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _ (fun j => D {Function.update z i w j}) (mem_univ i),Function.update_self,mul_left_comm]
  congr 2
  apply prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (mem_erase.mp hj).1]
lemma coord (i : Fin k) (g : W → ℝ) :
    (∫ z, g (z i) ∂productLaw D k) = ∫ w, g w ∂D :=
  integral_comp_eval (μ:=fun _ : Fin k => D) (i:=i) (f:=g)
    (measurable_of_finite g).aestronglyMeasurable

def push (F : (Fin k → W) → ℝ) (w : W) :=
  ∫ x, F (Function.update x.2 x.1 w) ∂(pick k).prod (productLaw D k)

lemma dual [NeZero k] (F : (Fin k → W) → ℝ) (g : W → ℝ) :
    (∫ z, (∑ i, g (z i)) * F z ∂productLaw D k) =
    k * ∫ w, g w * push D F w ∂D := by
  have e (i : Fin k) : (∫ z, g (z i) * F z ∂productLaw D k) =
      ∫ w, g w * (∫ z, F (Function.update z i w) ∂productLaw D k) ∂D := by
    have a := exchange D i (fun x => g (x.2 i) * F x.2)
    rw [integral_prod _ Integrable.of_finite,integral_prod _ Integrable.of_finite] at a
    have eq (x : W) (z : Fin k → W) : flipAt i (x,z) = (z i, Function.update z i x) := rfl
    simpa [eq,integral_const_mul] using a.symm
  have pe (w : W) : push D F w =
      (k:ℝ)⁻¹ * ∑ i, ∫ z, F (Function.update z i w) ∂productLaw D k := by
    unfold push
    rw [integral_prod _ Integrable.of_finite,pick,integral_smul_measure,integral_count]
    simp
  simp only [sum_mul,pe,mul_left_comm (g _) (k:ℝ)⁻¹]
  rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite),integral_const_mul,mul_inv_cancel_left₀ (by exact_mod_cast NeZero.ne k : (k:ℝ) ≠ 0)]
  simp only [mul_sum]
  rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  exact sum_congr rfl fun i _ => e i

lemma centered (g : W → ℝ) (hg : (∫ w,g w ∂D) = 0) (k : ℕ) :
    (∫ z, (∑ i, g (z i))^2 ∂productLaw D k) = k * ∫ w, g w ^ 2 ∂D := by
  have e : (∫ z, ∑ i, g (z i) ∂productLaw D k) = 0 := by
    rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
    simp [coord D _ g,hg]
  have a := variance_sum_pi (μ:=fun _ : Fin k => D) (X:=fun _ => g)
    (fun _ => (memLp_two_iff_integrable_sq (measurable_of_finite g).aestronglyMeasurable).mpr
      Integrable.of_finite)
  rw [variance_eq_integral (measurable_of_finite _).aemeasurable] at a
  simp only [Finset.sum_apply,← show productLaw D k = Measure.pi (fun _ => D) from rfl,
    e,sub_zero,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    variance_eq_integral (measurable_of_finite g).aemeasurable,hg] at a
  exact a

lemma project [NeZero k] (F : (Fin k → W) → ℝ) (hF : ∀ z, F z = 0 ∨ F z = 1) :
    (k:ℝ) * (∫ w, (push D F w - ∫ z, F z ∂productLaw D k)^2 ∂D) ≤ 1/4 := by
  let p := ∫ z, F z ∂productLaw D k
  let g := fun w => push D F w - p
  let S := fun z : Fin k → W => ∑ i, g (z i)
  have mn : (∫ w, push D F w ∂D) = p := by
    have e := dual D F (fun _ => 1)
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,one_mul,
      integral_const_mul] at e
    exact mul_left_cancel₀ (by exact_mod_cast NeZero.ne k : (k:ℝ) ≠ 0) e.symm
  have mg : (∫ w, g w ∂D) = 0 := by
    unfold g
    rw [integral_sub Integrable.of_finite Integrable.of_finite,mn];simp
  have ms : (∫ z, S z ∂productLaw D k) = 0 := by
    unfold S
    rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
    simp [coord D _ g,mg]
  have cross : (∫ z, S z * F z ∂productLaw D k) = k * ∫ w, g w ^ 2 ∂D := by
    unfold S; rw [dual D F g]
    have a (w) : g w * push D F w = g w ^ 2 + g w * p := by unfold g;ring
    simp_rw [a]
    rw [integral_add Integrable.of_finite Integrable.of_finite,integral_mul_const,mg,zero_mul,add_zero]
  have a : (∫ z, 2 * (S z * F z) - S z - (S z)^2 ∂productLaw D k) ≤
      ∫ _z, (1/4 : ℝ) ∂productLaw D k := by
    apply integral_mono Integrable.of_finite Integrable.of_finite
    intro z
    simp only
    rcases hF z with h|h <;> rw [h] <;> nlinarith [sq_nonneg (S z-1/2),sq_nonneg (S z+1/2)]
  rw [integral_sub Integrable.of_finite Integrable.of_finite,
    integral_sub Integrable.of_finite Integrable.of_finite,integral_const_mul,cross,ms,
    centered D g mg k,integral_const,probReal_univ,one_smul] at a
  change (k:ℝ) * (∫ w,g w ^ 2 ∂D) ≤ 1/4
  linarith
lemma rare [NeZero k] (F : (Fin k → W) → ℝ) (hF : ∀ z, F z = 0 ∨ F z = 1)
    (u : ℝ) (hu : 0 < u) :
    D.real {w | u < |push D F w - ∫ z,F z ∂productLaw D k|} ≤ 1/(4*k*u^2) := by
  classical
  have hk : (0:ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  let g := fun w => push D F w - ∫ z,F z ∂productLaw D k
  let s := {w | u < |g w|}
  have hh : D.real s * u^2 ≤ ∫ w, g w ^ 2 ∂D := by
    rw [← integral_indicator_one (Set.toFinite s).measurableSet,← integral_mul_const]
    apply integral_mono Integrable.of_finite Integrable.of_finite
    intro w
    change s.indicator (1 : W → ℝ) w * u^2 ≤ g w ^ 2
    by_cases hw : w ∈ s
    · rw [Set.indicator_of_mem hw,Pi.one_apply,one_mul,← sq_abs (g w)]
      exact pow_le_pow_left₀ hu.le (le_of_lt hw) _
    · rw [Set.indicator_of_notMem hw,zero_mul]; exact sq_nonneg _
  have e : (k:ℝ) * (D.real s * u^2) ≤ 1/4 :=
    (mul_le_mul_of_nonneg_left hh hk.le).trans (project D F hF)
  change D.real s ≤ _
  rw [le_div_iff₀ (by positivity)]
  linarith

lemma tail (hL : 0 < L) (f : W → ℝ) (hf : ∀ w, f w ∈ Set.Icc (0:ℝ) 1)
    (t : ℝ) (ht : 0 < t) :
    let S := fun z : Fin L → W => ∑ i, (f (z i) - ∫ w, f w ∂D)
    (productLaw D L).real {z | L*t ≤ S z} ≤ exp (-2 * L * t^2) ∧
    (productLaw D L).real {z | L*t ≤ -S z} ≤ exp (-2 * L * t^2) := by
  let g := fun w => f w - ∫ v, f v ∂D
  have sub (i : Fin L) : HasSubgaussianMGF (fun z : Fin L → W => g (z i))
      ((‖(1:ℝ)-0‖₊/2)^2) (productLaw D L) := by
    have a := hasSubgaussianMGF_of_mem_Icc (μ:=productLaw D L) (X:=fun z => f (z i))
      (measurable_of_finite _).aemeasurable (ae_of_all _ fun z => hf (z i))
    simpa only [coord D i f] using a
  have r := HasSubgaussianMGF.sum_of_iIndepFun (s:=univ)
    (iIndepFun_pi (μ:=fun _ : Fin L => D) (X:=fun _ => g)
       (fun _ => (measurable_of_finite _).aemeasurable))
    (c:=fun _ => ((‖(1:ℝ)-0‖₊/2)^2)) (fun i _ => sub i)
  have e : -(↑L * t)^2 / (2 * ↑(∑ _ : Fin L, ((‖(1:ℝ)-0‖₊/2)^2 : ℝ≥0))) =
      -2 * L * t^2 := by
    simp
    field_simp
  have h : 0 ≤ (L:ℝ)*t := by positivity
  exact ⟨(r.measure_ge_le h).trans_eq (congrArg exp e),(r.neg.measure_ge_le h).trans_eq (congrArg exp e)⟩
def negFlag (a b : ℤ) : ℝ := if a < b then 1 else 0
def posFlag (a b : ℤ) : ℝ := if a ≤ b then 1 else 0
lemma order (a : Fin L → ℤ) (j : ℕ) (hj : 1 ≤ j) (h : j ≤ L) (b : ℤ)
    (bad : orderStatistic a j ≠ b) :
    (j:ℝ) ≤ ∑ i, negFlag (a i) b ∨ (∑ i, posFlag (a i) b) ≤ (j:ℝ)-1 := by
  let l := (List.ofFn a).mergeSort (fun x y => decide (x ≤ y))
  have len : l.length = L := by simp [l]
  let t : Fin l.length := ⟨j-1,by omega⟩
  have sorted : Monotone l.get := by
    have hp : l.Pairwise (· ≤ ·) := by
      simpa [l] using List.pairwise_mergeSort (le:=fun x y : ℤ => decide (x ≤ y))
        (by simp;intros;omega) (by simp;intros;omega) (List.ofFn a)
    intro i k e
    rcases e.eq_or_lt with he|he
    · exact le_of_eq (congrArg _ he)
    exact List.pairwise_iff_get.mp hp _ _ he
  have se (f : ℤ → ℝ) : (∑ i, f (a i)) = ∑ i, f (l.get i) := by
    have e := ((List.mergeSort_perm (List.ofFn a) (fun x y => decide (x ≤ y))).map f).sum_eq
    change (l.map f).sum = _ at e
    calc
      _ = (l.map f).sum := by simpa [List.map_ofFn,Function.comp_def,List.sum_ofFn] using e.symm
      _ = _ := by rw [← List.sum_ofFn, ← Function.comp_def, ← List.map_ofFn, List.ofFn_get]
  have oe : orderStatistic a j = l.get t := List.getD_eq_getElem l _ t.isLt
  rw [oe] at bad
  rcases lt_or_gt_of_ne bad with hl|hg
  · left
    rw [se (fun i => negFlag i b)]
    have hcard : ((Iic t).card:ℝ) = j := by rw [Fin.card_Iic];exact_mod_cast (show t.val+1=j by simp [t];omega)
    have cnt : (∑ i, if i ≤ t then (1:ℝ) else 0) = ((Iic t).card:ℝ) := by rw [← sum_filter,show univ.filter (fun i => i ≤ t) = Iic t by ext;simp]; simp
    rw [← hcard,← cnt]
    apply sum_le_sum
    intro i _
    by_cases hh : i ≤ t
    · simp only [negFlag,if_pos hh,if_pos ((sorted hh).trans_lt hl),le_refl]
    · simp [hh,negFlag];split <;> norm_num
  · right
    rw [se (fun i => posFlag i b)]
    have hcard : ((Iio t).card:ℝ) = (j:ℝ)-1 := by rw [Fin.card_Iio];simp [t,Nat.cast_sub hj]
    rw [← hcard]
    calc
      _ ≤ ∑ i, if i < t then (1:ℝ) else 0 := by
        apply sum_le_sum
        intro i _
        by_cases hh : i < t
        · simp [hh,posFlag];split <;> norm_num
        · simp only [posFlag,if_neg hh,if_neg (not_le.mpr (hg.trans_le (sorted (le_of_not_gt hh)))),le_refl]
      _ = _ := by simp [show univ.filter (fun i => i < t) = Iio t by ext;simp]
variable (B : Measure (LabeledInput n m)) [IsProbabilityMeasure B]
variable (A : (Fin k → Bits n) → ℤ)

lemma res (x : Restriction n m k) (w : LabeledInput n m) :
    globalResidual A (Function.update x.2 x.1 w) = IntegerSumAmplification.Main.residual A x w.1 - w.2.val := by
  have e : (fun i => (Function.update x.2 x.1 w i).1) =
      Function.update (fun i => (x.2 i).1) x.1 w.1 := by
    funext i
    by_cases hi : i = x.1 <;> simp [hi]
  unfold globalResidual IntegerSumAmplification.Main.residual
  rw [e,← add_sum_erase _ _ (mem_univ x.1),Function.update_self]
  have hh : (∑ i ∈ univ.erase x.1, ((Function.update x.2 x.1 w i).2.val : ℤ)) =
      ∑ i ∈ univ.erase x.1, ((x.2 i).2.val : ℤ) := by
    apply sum_congr rfl
    intro i hi
    rw [Function.update_of_ne (mem_erase.mp hi).1]
  rw [hh];ring

omit [IsProbabilityMeasure D] in
lemma atom (s : Set W) : (∫ w, s.indicator 1 w ∂D) = D.real s :=
  integral_indicator_one (Set.toFinite s).measurableSet

lemma outer [NeZero k] (u : ℝ) (hu : 0 < u) :
    B.real {w | u < |bMinus B A w - pMinus B A|} ≤ 1/(4*k*u^2) ∧
    B.real {w | u < |bPlus B A w - pPlus B A|} ≤ 1/(4*k*u^2) := by
  classical
  let s := {z : Fin k → LabeledInput n m | globalResidual A z < 0}
  let t := {z : Fin k → LabeledInput n m | globalResidual A z ≤ 0}
  have binary (v : Set (Fin k → LabeledInput n m)) (z) :
      (v.indicator (1 : (Fin k → LabeledInput n m) → ℝ)) z = 0 ∨ (v.indicator (1 : (Fin k → LabeledInput n m) → ℝ)) z = 1 := by
    by_cases hz : z ∈ v <;> simp [hz]
  have e (w) : push B (s.indicator 1) w = bMinus B A w := by
    unfold bMinus push
    rw [← atom]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by simp [Set.indicator,s,res,sub_neg]
  have h (w) : push B (t.indicator 1) w = bPlus B A w := by
    unfold bPlus push
    rw [← atom]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by simp [Set.indicator,t,res]
  constructor
  · simpa only [atom,e,pMinus,s] using rare B (s.indicator 1) (binary s) u hu
  · simpa only [atom,h,pPlus,t] using rare B (t.indicator 1) (binary t) u hu
lemma inner [NeZero k] (hL : 0 < L) (w : LabeledInput n m) (r t : ℝ)
    (ht : 0 < t) (hr : 1 ≤ quantileRank L r ∧ quantileRank L r ≤ L)
    (ha : bMinus B A w + t ≤ r) (hb : r + t ≤ bPlus B A w) :
    (productLaw (restrictionLaw B k) L).real {z |
        quantileDecoder A z (quantileRank L r) w.1 ≠ (w.2.val : ℤ)} ≤
      2 * exp (-2 * L * t^2) := by
  let f := fun x : Restriction n m k => negFlag (IntegerSumAmplification.Main.residual A x w.1) w.2.val
  let g := fun x : Restriction n m k => posFlag (IntegerSumAmplification.Main.residual A x w.1) w.2.val
  have ef : (∫ x, f x ∂restrictionLaw B k) = bMinus B A w := by
    unfold bMinus
    rw [← atom]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by simp [Set.indicator,f,negFlag]
  have eg : (∫ x, g x ∂restrictionLaw B k) = bPlus B A w := by
    unfold bPlus
    rw [← atom]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by simp [Set.indicator,g,posFlag]
  have tf := (tail (restrictionLaw B k) hL f (by intro x;unfold f negFlag;split <;> simp) t ht).1
  have tg := (tail (restrictionLaw B k) hL g (by intro x;unfold g posFlag;split <;> simp) t ht).2
  rw [two_mul]
  apply le_trans _ (add_le_add tf tg)
  refine le_trans (measureReal_mono ?_) (measureReal_union_le _ _)
  intro z hz
  simp only [Set.mem_union,Set.mem_ofPred_eq,sum_sub_distrib,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,ef,eg]
  rcases order (fun i => IntegerSumAmplification.Main.residual A (z i) w.1) _ hr.1 hr.2 _ hz with h|h
  · left
    change (quantileRank L r:ℝ) ≤ ∑ i, f (z i) at h
    have hj : (L:ℝ)*r ≤ quantileRank L r := Nat.le_ceil _
    linarith [mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg L : (0:ℝ) ≤ L)]
  · right
    change (∑ i, g (z i)) ≤ (quantileRank L r:ℝ)-1 at h
    have hj : (quantileRank L r:ℝ)-1 < (L:ℝ)*r := by
      have h0 := (Nat.ceil_pos.mp hr.1 : 0 < (L:ℝ)*r)
      unfold quantileRank
      linarith [Nat.ceil_lt_add_one h0.le]
    linarith [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg L : (0:ℝ) ≤ L)]

def failure (r : ℝ) (x : (Fin L → Restriction n m k) × LabeledInput n m) :=
  quantileDecoder A x.1 (quantileRank L r) x.2.1 ≠ (x.2.2.val : ℤ)

lemma fixed [NeZero k] (hL : 0 < L) (ε θ u : ℝ)
    (hA : ε ≤ (productLaw B k).real {z | globalResidual A z = 0})
    (hθ : 0 ≤ θ ∧ θ < ε/2) (hu : 0 < u ∧ u < ε/2 - θ)
    (r : ℝ) (hr : |r - targetLevel B A| ≤ θ) :
    (1 ≤ quantileRank L r ∧ quantileRank L r ≤ L) ∧
    (decodingLaw B k L).real {x | failure A r x} ≤
        1/(2*k*u^2) + 2*exp (-2*L*(ε/2-θ-u)^2) := by
  classical
  let s := {z : Fin k → LabeledInput n m | globalResidual A z < 0}
  let z0 := {z : Fin k → LabeledInput n m | globalResidual A z = 0}
  have eq : pPlus B A = pMinus B A + (productLaw B k).real z0 := by
    have e : {z : Fin k → LabeledInput n m | globalResidual A z ≤ 0} = s ∪ z0 := by
      ext z; simp [s,z0,le_iff_lt_or_eq]
    rw [pPlus,e,measureReal_union (by rw [Set.disjoint_left];intro z h h';exact (ne_of_lt h) h')
      (Set.toFinite _).measurableSet]
    rfl
  change ε ≤ (productLaw B k).real z0 at hA
  rw [targetLevel,abs_le] at hr
  have h0 : 0 ≤ pMinus B A := measureReal_nonneg
  have h1 : pPlus B A ≤ 1 := measureReal_le_one
  have ht : 0 < ε/2-θ-u := by linarith [hu.2]
  have rank : 1 ≤ quantileRank L r ∧ quantileRank L r ≤ L := by
    have r0 : 0 < r := by linarith [hθ.2]
    have r1 : r ≤ 1 := by linarith [hθ.2]
    exact ⟨Nat.ceil_pos.mpr (by positivity : 0 < (L:ℝ)*r),
      Nat.ceil_le.mpr (mul_le_of_le_one_right (by positivity) r1)⟩
  refine ⟨rank,?_⟩
  let T := {w | u < |bMinus B A w - pMinus B A|} ∪ {w | u < |bPlus B A w - pPlus B A|}
  have ht' : B.real T ≤ 1/(2*k*u^2) := by
    obtain ⟨a,b⟩ := outer B A u hu.1
    refine le_trans ((measureReal_union_le _ _).trans (add_le_add a b)) ?_
    apply le_of_eq
    ring
  let C := 2 * exp (-2 * L * (ε/2-θ-u)^2)
  let R := productLaw (restrictionLaw B k) L
  rw [← atom,decodingLaw,integral_prod_symm _ Integrable.of_finite]
  refine le_trans (b:=∫ w, T.indicator 1 w + C ∂B) ?_ ?_
  · apply integral_mono Integrable.of_finite Integrable.of_finite
    intro w
    have h : (∫ x, {y | failure A r y}.indicator (1 : ((Fin L → Restriction n m k) × LabeledInput n m) → ℝ) (x,w) ∂(R)) =
        R.real {x | failure A r (x,w)} := by
      rw [← atom]
      apply integral_congr_ae
      exact ae_of_all _ fun x => by simp [Set.indicator]
    simp only
    refine h.le.trans ?_
    by_cases hw : w ∈ T
    · rw [Set.indicator_of_mem hw,Pi.one_apply]
      exact measureReal_le_one.trans (le_add_of_nonneg_right (by unfold C;positivity))
    rw [Set.indicator_of_notMem hw,zero_add]
    simp only [T,Set.mem_union,Set.mem_ofPred_eq,not_or,not_lt,abs_le] at hw
    exact inner B A hL w r _ ht rank (by linarith) (by linarith)
  · rw [integral_add Integrable.of_finite Integrable.of_finite,atom,integral_const,probReal_univ,one_smul]
    exact add_le_add_left ht' _

lemma integrate {Ω : Type} [MeasurableSpace Ω] [Fintype Ω] [MeasurableSingletonClass Ω]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (P : Measure Ω) [IsProbabilityMeasure P]
    (f : ℕ → Ω → Prop) (L : ℕ) (c : ℝ)
    (h : ∀ᵐ r ∂ν, P.real {x | f (quantileRank L r) x} ≤ c) :
    (ν.prod P).real {z | f (quantileRank L z.1) z.2} ≤ c := by
  classical
  let S := {z : ℝ × Ω | f (quantileRank L z.1) z.2}
  have hs : MeasurableSet S := by
    let T := {z : ℕ × Ω | f z.1 z.2}
    have a : Measurable (fun z : ℝ × Ω => (quantileRank L z.1, z.2)) :=
      (Measurable.nat_ceil (measurable_const.mul measurable_fst)).prodMk measurable_snd
    exact a (Set.Countable.measurableSet (Set.to_countable T))
  have hi : Integrable (S.indicator (1 : ℝ × Ω → ℝ)) (ν.prod P) :=
    (integrable_const _).indicator hs
  rw [← integral_indicator_one hs,integral_prod _ hi]
  refine le_trans (integral_mono_ae hi.integral_prod_left (integrable_const c) ?_) ?_
  · filter_upwards [h] with r hr
    rw [← atom] at hr
    simpa [S,Set.indicator] using hr
  · simp

end Amplify
open Amplify

theorem solution {n m k L : ℕ} (hk : 0 < k) (hL : 0 < L)
    (D : Measure (LabeledInput n m)) [IsProbabilityMeasure D]
    (A : (Fin k → Bits n) → ℤ) (ε θ u : ℝ)
    (hA : ε ≤ (productLaw D k).real {z | globalResidual A z = 0})
    (hθ : 0 ≤ θ ∧ θ < ε / 2) (hu : 0 < u ∧ u < ε / 2 - θ) :
    (∀ level : ℝ, |level - targetLevel D A| ≤ θ →
      (1 ≤ quantileRank L level ∧ quantileRank L level ≤ L) ∧
      (decodingLaw D k L).real {z |
        quantileDecoder A z.1 (quantileRank L level) z.2.1 ≠ (z.2.2.val : ℤ)} ≤
        1 / (2 * (k : ℝ) * u ^ 2) + 2 * Real.exp (-2 * (L : ℝ) * (ε / 2 - θ - u) ^ 2)) ∧
    (∀ ν : Measure ℝ, IsProbabilityMeasure ν →
      (∀ᵐ level ∂ν, |level - targetLevel D A| ≤ θ) →
      (∀ᵐ level ∂ν, 1 ≤ quantileRank L level ∧ quantileRank L level ≤ L) ∧
      (ν.prod (decodingLaw D k L)).real {z |
        quantileDecoder A z.2.1 (quantileRank L z.1) z.2.2.1 ≠ (z.2.2.2.val : ℤ)} ≤
        1 / (2 * (k : ℝ) * u ^ 2) + 2 * Real.exp (-2 * (L : ℝ) * (ε / 2 - θ - u) ^ 2)) := by
  letI : NeZero k := ⟨hk.ne'⟩
  have h := fixed D A hL ε θ u hA hθ hu
  refine ⟨h,?_⟩
  intro ν hν hgood
  constructor
  · exact hgood.mono (fun r hr => (h r hr).1)
  · exact integrate ν (decodingLaw D k L)
      (fun j x => quantileDecoder A x.1 j x.2.1 ≠ (x.2.2.val : ℤ)) L _
      (hgood.mono (fun r hr => (h r hr).2))

end
