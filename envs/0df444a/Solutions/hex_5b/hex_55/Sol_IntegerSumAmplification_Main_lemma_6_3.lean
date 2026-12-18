-- Prove2me | solution 1 for IntegerSumAmplification.Main.lemma_6_3
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-17T23:51:08.845618+00:00
-- url     : https://prove2.me/submissions/6b5828ca-c386-492f-9562-774c3d927cc8

import Definitions.hex_01.hex_02.Def_IntegerSumAmplification_Main_Residuals
open MeasureTheory ProbabilityTheory
open Filter Finset Real IntegerSumAmplification.Main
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

lemma moments [NeZero k] (F : (Fin k → W) → ℝ) (h : ∀ z, F z = 0 ∨ F z = 1) :
    (∫ w, push D F w ∂D) = (∫ z,F z ∂productLaw D k) ∧
    variance (push D F) D ≤ 1/(4*k) := by
  have e := dual D F (fun _ => 1)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,one_mul,
    integral_const_mul] at e
  have hk : (0:ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  have mn := mul_left_cancel₀ hk.ne' e.symm
  refine ⟨mn,?_⟩
  rw [variance_eq_integral (measurable_of_finite _).aemeasurable,mn,le_div_iff₀ (by positivity)]
  linarith [project D F h]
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

end Amplify
open Amplify

theorem solution {n m k : ℕ} (hk : 0 < k) (D : Measure (LabeledInput n m))
    [IsProbabilityMeasure D] (A : (Fin k → Bits n) → ℤ) (ε : ℝ)
    (hε : 0 < ε)
    (hA : ε ≤ (productLaw D k).real {z | globalResidual A z = 0}) :
    (∫ z, bMinus D A z ∂D) = pMinus D A ∧
    (∫ z, bPlus D A z ∂D) = pPlus D A ∧
    variance (bMinus D A) D ≤ 1 / (4 * (k : ℝ)) ∧
    variance (bPlus D A) D ≤ 1 / (4 * (k : ℝ)) ∧
    1 - 8 / ((k : ℝ) * ε ^ 2) ≤ D.real {z |
      |bMinus D A z - pMinus D A| ≤ ε / 4 ∧
      |bPlus D A z - pPlus D A| ≤ ε / 4} ∧
    (∀ z, (|bMinus D A z - pMinus D A| ≤ ε / 4 ∧
      |bPlus D A z - pPlus D A| ≤ ε / 4) →
      bMinus D A z ≤ targetLevel D A - ε / 4 ∧
      targetLevel D A + ε / 4 ≤ bPlus D A z) := by
  letI : NeZero k := ⟨hk.ne'⟩
  classical
  let s := {z : Fin k → LabeledInput n m | globalResidual A z < 0}
  let t := {z : Fin k → LabeledInput n m | globalResidual A z ≤ 0}
  have binary (v : Set (Fin k → LabeledInput n m)) (z) :
      (v.indicator (1 : (Fin k → LabeledInput n m) → ℝ)) z = 0 ∨ (v.indicator (1 : (Fin k → LabeledInput n m) → ℝ)) z = 1 := by
    by_cases hz : z ∈ v <;> simp [hz]
  have e (w) : push D (s.indicator 1) w = bMinus D A w := by
    unfold bMinus push
    rw [← atom]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by simp [Set.indicator,s,res,sub_neg]
  have h (w) : push D (t.indicator 1) w = bPlus D A w := by
    unfold bPlus push
    rw [← atom]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by simp [Set.indicator,t,res]

  have a := moments D (s.indicator 1) (binary s)
  have b := moments D (t.indicator 1) (binary t)
  rw [funext e,atom] at a
  rw [funext h,atom] at b
  refine ⟨a.1,b.1,a.2,b.2,?_,?_⟩
  · let bad := {w | ε/4 < |bMinus D A w - pMinus D A|} ∪
        {w | ε/4 < |bPlus D A w - pPlus D A|}
    have hb : D.real bad ≤ 8 / ((k:ℝ)*ε^2) := by
      obtain ⟨am,bm⟩ := outer D A (ε/4) (by positivity)
      refine le_trans ((measureReal_union_le _ _).trans (add_le_add am bm)) ?_
      apply le_of_eq
      ring
    have he : {z | |bMinus D A z - pMinus D A| ≤ ε / 4 ∧
        |bPlus D A z - pPlus D A| ≤ ε / 4} = badᶜ := by ext; simp [bad]
    rw [he,measureReal_compl (Set.toFinite _).measurableSet,probReal_univ]
    linarith
  · intro z hz
    let z0 := {z : Fin k → LabeledInput n m | globalResidual A z = 0}
    have eq : pPlus D A = pMinus D A + (productLaw D k).real z0 := by
      have e : {z : Fin k → LabeledInput n m | globalResidual A z ≤ 0} = s ∪ z0 := by
        ext z; simp [s,z0,le_iff_lt_or_eq]
      rw [pPlus,e,measureReal_union (by rw [Set.disjoint_left];intro z h h';exact (ne_of_lt h) h')
        (Set.toFinite _).measurableSet]
      rfl
    change ε ≤ (productLaw D k).real z0 at hA
    rw [abs_le,abs_le] at hz
    unfold targetLevel
    constructor <;> linarith

end
