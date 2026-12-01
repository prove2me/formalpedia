-- Prove2me | solution 1 for OAI.FourierLLogL.Dyadic.Procedure.Paths.CastShow.grossOur
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T00:23:23.918317+00:00
-- url     : https://prove2.me/submissions/c9fe97a5-357e-4d93-8caa-b034ab7300c9

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Int.Star
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Order.CompletePartialOrder
import Mathlib.Order.Filter.AtTopBot.Interval
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Separation.CompletelyRegular
import Definitions.hex_16.hex_00.Def_OAIQ535FL000

section
-- module Solutions.OAIQ535FL.Compat
attribute [-instance] _root_.OAI.FourierLLogL.circlePeriod_pos
namespace OAI

/-! Compatibility with the newer Lean core OpenAI's code was written against: lemmas it uses by
names this environment (Lean 4.33.1, Mathlib 0df444a) does not have yet. Each is the
corresponding `if_pos` / `if_neg` / `dif_pos` / `dif_neg`. The `dite` forms are stated as
`dite p a b`, not with the `if hp : p then …` notation: its eta-expanded lambdas form is a higher-order pattern
that `rw` cannot find (DepthThree, PeriodicTiling 2026-10-25). -/
section OAICompat434
theorem ite_eq_left {α : Sort _} {c : Prop} {_ : Decidable c} {a b : α} (h : c) :
    (if c then a else b) = a := if_pos h
theorem dite_eq_left {α : Sort _} {c : Prop} {_ : Decidable c} {a : c → α} {b : ¬c → α} (h : c) :
    dite c a b = a h := dif_pos h
end OAICompat434

end OAI
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Finite_Law
attribute [-instance] _root_.OAI.FourierLLogL.circlePeriod_pos
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # Finite probability tools used in the compression and the dyadic model -/

open Function Set Filter
open scoped BigOperators
noncomputable section

namespace OAI

namespace FourierLLogL
universe u v w w'

namespace Law
variable {α : Type u} {β : Type v} {γ : Type w} {η : Type w'}
  [Fintype α] [Fintype β] [Fintype γ] [Fintype η]

protected lemma ext {P Q : Law α} (h : ∀ x, P x = Q x) : P = Q :=
  DFunLike.ext _ _ h

lemma mem_nonempty (P : Law α) : ∃ x, 0 < P x := by
  by_contra! hh
  have hi : ∑ x, P x ≤ 0 := Finset.sum_nonpos fun x _ => hh x
  rw [P.total] at hi; norm_num at hi

lemma Ex_add (P : Law α) (f g : α → ℝ) :
    P.Ex (fun x => f x + g x) = P.Ex f + P.Ex g := by
  simp_rw [Ex, mul_add, Finset.sum_add_distrib]

lemma Ex_neg (P : Law α) (f : α → ℝ) :
    P.Ex (fun x => -f x) = -P.Ex f := by
  simpa only [neg_one_mul] using Ex_lmul P f (-1)

lemma Ex_congr_mem (P : Law α) {f g : α → ℝ}
    (h : ∀ x, 0 < P x → f x = g x) : P.Ex f = P.Ex g :=
  le_antisymm (P.Ex_mono_mem fun x hx => (h x hx).le)
    (P.Ex_mono_mem fun x hx => (h x hx).ge)

lemma exists_le_Ex (P : Law α) (f : α → ℝ) : ∃ x, 0 < P x ∧ f x ≤ P.Ex f := by
  by_contra! hh
  obtain ⟨a,ha⟩ := P.mem_nonempty
  have H : P.Ex (fun _ => P.Ex f) < P.Ex f := by
    refine Finset.sum_lt_sum (fun x _ => ?_) ⟨a,Finset.mem_univ _,?_⟩
    · obtain hP | hP := eq_or_lt_of_le (P.nonneg x)
      · rw [← hP,zero_mul,zero_mul]
      · exact mul_le_mul_of_nonneg_left (hh x hP).le hP.le
    · exact mul_lt_mul_of_pos_left (hh a ha) ha
  rw [Ex_const] at H
  exact (lt_irrefl _ H)

open scoped Classical

lemma prob_nonneg (P : Law α) (p : α → Prop) : 0 ≤ P.prob p :=
  Ex_nonneg P (fun x => by split_ifs <;> norm_num)

lemma prob_le_one (P : Law α) (p : α → Prop) : P.prob p ≤ 1 := by
  refine le_trans (b:=P.Ex fun _ => 1) (Ex_mono P fun x => ?_) (P.Ex_const 1).le
  split_ifs <;> norm_num

lemma mem_le_prob (P : Law α) {p : α → Prop} {x} (h : p x) : P x ≤ P.prob p := by
  rw [prob_eq]
  let f (x : α) := if p x then P x else 0
  have h' (x) : 0 ≤ f x := by unfold f; split_ifs with H; exact P.nonneg _; exact le_rfl
  change P x ≤ ∑ y, f y
  rw [show P x = f x from (ite_eq_left h).symm]
  exact Finset.single_le_sum (fun x _ => h' x) (Finset.mem_univ _)

lemma prob_pos_iff (P : Law α) (p : α → Prop) :
    0 < P.prob p ↔ ∃ x, p x ∧ 0 < P x := by
  constructor
  · intro ha
    by_contra! h
    rw [prob_eq] at ha
    refine (not_lt_of_ge (Finset.sum_nonpos fun x _ => ?_) ha)
    split_ifs with hh; exact h _ hh; exact le_rfl
  · rintro ⟨x,hx,h⟩; exact lt_of_lt_of_le h (mem_le_prob P hx)

lemma prob_single (P : Law α) (x : α) : P.prob (· = x) = P x := by simp [prob_eq]

lemma prob_compl (P : Law α) (p : α → Prop) : P.prob (fun x => ¬ p x) = 1 - P.prob p := by
  unfold prob
  calc
    _ = P.Ex (fun x => 1-(if p x then 1 else 0)) := by congr 1; funext x; split_ifs <;> simp_all
    _ = _ := by rw [Ex_sub (f:=fun _ => 1), Ex_const]

lemma ext_of_Ex {P Q : Law α} (h : ∀ f : α → ℝ, P.Ex f = Q.Ex f) : P = Q := by
  apply Law.ext; intro x
  have H := h (fun a => if a=x then 1 else 0)
  change P.prob (· = x) = Q.prob (· = x) at H
  simpa only [prob_single] using H

lemma point_apply (x y : α) [DecidableEq α] :
    point x y = (if y=x then 1 else 0) := by
  classical
  change (point x).val y = _
  by_cases h : y = x <;> simp [point, h]

@[simp] lemma Ex_point (x : α) (f : α → ℝ) : (point x).Ex f = f x := by
  simp [Ex, point_apply]


lemma through_apply (P : Law α) (k : α → Law β) (y) : P.through k y = P.Ex (fun x => k x y) := rfl

lemma Ex_through (P : Law α) (k : α → Law β) (f : β → ℝ) :
    (P.through k).Ex f = P.Ex (fun x => (k x).Ex f) := by
  rw [Ex]
  simp_rw [through_apply, ← Ex_mul, ← Ex_finset_sum]
  rfl

lemma withNext_apply (P : Law α) (k : α → Law β) (a : α) (b : β) :
    P.withNext k (a,b) = P a * k a b := rfl

lemma Ex_withNext (P : Law α) (k : α → Law β) (f : α × β → ℝ) :
    (P.withNext k).Ex f = P.Ex (fun x => (k x).Ex (fun y => f (x,y))) := by
  rw [Ex,Fintype.sum_prod_type]
  simp only [Ex, withNext_apply, mul_assoc, Finset.mul_sum]

lemma tensorP_apply (P : Law α) (Q : Law β) (a : α) (b : β) :
    P.tensorP Q (a,b) = P a * Q b := rfl

lemma Ex_tensorP (P : Law α) (Q : Law β) (f : α × β → ℝ) :
    (P.tensorP Q).Ex f = P.Ex fun x => Q.Ex fun y => f (x,y) :=
  Ex_withNext _ _ _

lemma send_apply (P : Law α) (X : α → β) (y) : P.send X y = P.prob (fun x => X x = y) := by
  simp_rw [send, through_apply, point_apply, prob, eq_comm]

lemma Ex_send (P : Law α) (X : α → β) (f : β → ℝ) :
    (P.send X).Ex f = P.Ex fun x => f (X x) := by simp_rw [send, Ex_through, Ex_point]

lemma send_send (P : Law α) (X : α → β) (Y : β → γ) :
    (P.send X).send Y = P.send (fun x => Y (X x)) := by
  apply ext_of_Ex; intro f; simp_rw [Ex_send]

@[simp] lemma send_id (P : Law α) : P.send (fun x => x) = P := by
  apply ext_of_Ex; intro f; exact Ex_send _ _ _

lemma le_send (P : Law α) (X : α → β) (x) : P x ≤ P.send X (X x) := by
  rw [send_apply]; exact mem_le_prob P (p:=fun y => X y = X x) rfl

lemma send_pos (P : Law α) (X : α → β) {x} (h : 0 < P x) :
    0 < P.send X (X x) := lt_of_lt_of_le h (le_send P X x)

lemma send_pos_iff (P : Law α) (X : α → β) (y) :
    0 < P.send X y ↔ ∃ x, X x = y ∧ 0 < P x := by rw [send_apply]; apply prob_pos_iff

lemma send_fst_withNext (P : Law α) (k : α → Law β) :
    (P.withNext k).send Prod.fst = P := by
  apply ext_of_Ex; intro f
  simp_rw [Ex_send,Ex_withNext,Ex_const]

lemma send_snd_withNext (P : Law α) (k : α → Law β) :
    (P.withNext k).send Prod.snd = P.through k := by
  apply ext_of_Ex; intro f
  simp_rw [Ex_send,Ex_withNext,Ex_through]

lemma send_fst_tensorP (P : Law α) (Q : Law β) :
    (P.tensorP Q).send Prod.fst = P := send_fst_withNext _ _

lemma send_snd_tensorP (P : Law α) (Q : Law β) :
    (P.tensorP Q).send Prod.snd = Q := by
  apply ext_of_Ex; intro f
  simp_rw [Ex_send,Ex_tensorP,Ex_const]


lemma condP_pos_apply (P : Law α) (p : α → Prop) [DecidablePred p]
    (hp : 0 < P.prob p) (x : α) :
    P.condP p x = (if p x then P x else 0) / P.prob p := by
  unfold condP
  rw [dite_eq_left hp]
  change @ite ℝ (p x) (Classical.propDecidable (p x)) (P x) 0 / P.prob p = _
  by_cases H : p x <;> simp [H]

lemma prob_mul_condP (P : Law α) (p : α → Prop) [DecidablePred p] (x : α) :
    P.prob p * P.condP p x = if p x then P x else 0 := by
  obtain H|H := eq_or_lt_of_le (P.prob_nonneg p)
  · rw [← H, zero_mul]
    split_ifs with h
    · exact (P.nonneg _).antisymm ((mem_le_prob P h).trans H.ge)
    · rfl
  · rw [condP_pos_apply P p H]
    field_simp

lemma condP_mem {P : Law α} {p : α → Prop} (hp : 0 < P.prob p) {x : α} :
    0 < P.condP p x ↔ p x ∧ 0 < P x := by
  rw [condP_pos_apply P _ hp, lt_div_iff₀ hp, zero_mul]
  split_ifs <;> simp_all

lemma send_mul_after (P : Law α) (W : α → β) [DecidableEq β] (b : β) (x : α) :
    P.send W b * P.after W b x = if W x = b then P x else 0 := by
  rw [send_apply]
  exact prob_mul_condP _ _ _

lemma after_mem {P : Law α} {W : α → β} {b : β} (h : 0 < P.send W b) {x : α} :
    0 < P.after W b x ↔ W x = b ∧ 0 < P x :=
  condP_mem (by rwa [send_apply] at h)

lemma after_self_pos (P : Law α) (W : α → β) {x : α} (hx : 0 < P x) :
    0 < P.after W (W x) x := (after_mem (P.send_pos W hx)).mpr ⟨rfl,hx⟩

lemma after_Ex_sum (P : Law α) (W : α → β) (f : β → α → ℝ) :
    (P.send W).Ex (fun w => (P.after W w).Ex (f w)) =
      P.Ex fun x => f (W x) x := by
  unfold Ex
  simp_rw [Finset.mul_sum, ← mul_assoc, send_mul_after]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp [ite_mul]

lemma joint_after (P : Law α) (X : α → β) (W : α → γ) (x w) :
    P.send (fun a => (X a, W a)) (x,w) = P.send W w * ((P.after W w).send X x) := by
  rw [send_apply P, send_apply (after _ _ _)]
  simp_rw [prob_eq, Finset.mul_sum, mul_ite, mul_zero, send_mul_after]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Prod.mk.injEq]
  split_ifs <;> simp_all

lemma le_one (P : Law α) (x : α) : P x ≤ 1 := by
  calc
    P x ≤ ∑ y, P y := Finset.single_le_sum (fun y _ => P.nonneg y) (Finset.mem_univ x)
    _ = 1 := P.total

lemma proportional_apply (w : α → ℝ) (hw : ∀ x, 0 ≤ w x) (ht : 0 < ∑ x, w x) (x) :
    proportional w hw ht x = w x / ∑ y, w y := rfl

end Law
end FourierLLogL

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Finite_Entropy
attribute [-instance] _root_.OAI.FourierLLogL.circlePeriod_pos
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # Finite conditional entropy -/
open Function Set Filter
open scoped BigOperators
noncomputable section

namespace OAI

namespace FourierLLogL.Law
universe u v w w'
variable {α : Type u} {β : Type v} {γ : Type w} {η : Type w'}
  [Fintype α] [Fintype β] [Fintype γ] [Fintype η]

open Real

lemma entropy_formula (P : Law α) : P.entropy = ∑ x, negMulLog (P x) := by
  simp only [entropy,crossE,Ex,negMulLog,mul_neg,neg_mul]

lemma entropy_le_cross_aux (P : Law α) (q : α → ℝ)
    (h0 : ∀ x, 0 ≤ q x) (ht : ∑ x, q x ≤ 1) (h : ∀ x, 0 < P x → 0 < q x) :
    P.entropy ≤ P.crossE q := by
  have H (x : α) :
      P x * (-log (P x)) - P x * (-log (q x)) ≤ q x - P x := by
    obtain heq|hp := eq_or_lt_of_le (P.nonneg x)
    · simpa [← heq] using h0 x
    have he := Real.log_le_sub_one_of_pos (div_pos (h x hp) hp)
    rw [log_div (h x hp).ne' hp.ne'] at he
    have HH := mul_le_mul_of_nonneg_right he hp.le
    rw [sub_mul, sub_mul, div_mul_cancel₀ _ hp.ne'] at HH
    linarith
  have HH := Finset.sum_le_sum (s:=Finset.univ) (fun x _ => H x)
  simp_rw [Finset.sum_sub_distrib, P.total] at HH
  unfold entropy crossE Ex; linarith

lemma kl_nonneg {P Q : Law α} (h : P.dominated Q) : 0 ≤ P.kl Q :=
  sub_nonneg.mpr (entropy_le_cross_aux P Q Q.nonneg Q.total.le h)

lemma entropy_le_log_card (P : Law α) :
    P.entropy ≤ log (Fintype.card α : ℝ) := by
  obtain ⟨x,_⟩ := P.mem_nonempty
  have : Nonempty α := ⟨x⟩
  have h : P.dominated (uniform α) := by intro x _; rw [uniform_apply]; positivity
  have hi := kl_nonneg h
  unfold kl crossE at hi
  simp_rw [uniform_apply, log_inv, neg_neg, Ex_const] at hi
  exact sub_nonneg.mp hi

lemma entropy_point (x : α) : (point x).entropy = 0 := by
  classical
  simp only [entropy, crossE, Ex_point, point_apply, ite_true, if_true, log_one, neg_zero]

lemma H_self (P : Law α) : P.H (fun x => x) = P.entropy := by rw [H,send_id]

lemma H_card (P : Law α) (X : α → β) : P.H X ≤ log (Fintype.card β : ℝ) :=
  entropy_le_log_card _

lemma H_log (P : Law α) (X : α → β) :
    P.H X = P.Ex (fun x => -log (P.send X (X x))) := by rw [H,entropy,crossE,Ex_send]

lemma H_send (P : Law α) (X : α → β) (Y : β → γ) :
    (P.send X).H Y = P.H (fun x => Y (X x)) := by rw [H, H, send_send]

/-- If two observables induce the same partition, their entropies coincide. -/
lemma H_partition (P : Law α) {X : α → β} {Y : α → γ}
    (h : ∀ x y, X x = X y ↔ Y x = Y y) : P.H X = P.H Y := by
  have hh (x : α) : P.send X (X x) = P.send Y (Y x) := by
    rw [send_apply, send_apply]
    congr 1
    ext y; exact h _ _
  simp_rw [H_log, hh]

lemma H_pair_rev (P : Law α) (X : α → β) (W : α → γ) :
    P.H (fun a => (X a, W a)) = P.H (fun a => (W a, X a)) :=
  P.H_partition (fun x y => by simp [and_comm])

lemma H_constant (P : Law α) (b : β) : P.H (fun _ => b) = 0 := by
  have h : P.send (fun _ => b) = point b := by
    apply ext_of_Ex; intro f
    rw [Ex_send, Ex_point, Ex_const]
  rw [H,h,entropy_point]

lemma Hcond_constant (P : Law α) (X : α → β) (b : γ) :
    P.Hcond X (fun _ => b) = P.H X := by
  rw [Hcond,H_constant,sub_zero]
  exact P.H_partition (fun x y => by simp)

lemma Hcond_send (P : Law α) (X : α → β) (Y : β → γ) (W : β → η) :
    (P.send X).Hcond Y W = P.Hcond (fun x => Y (X x)) (fun x => W (X x)) := by
  unfold Hcond; rw [H_send, H_send]

lemma Hcond_log (P : Law α) (X : α → β) (W : α → γ) :
    P.Hcond X W = P.Ex (fun x => -log ((P.after W (W x)).send X (X x))) := by
  unfold Hcond
  simp_rw [H_log, ← Ex_sub]
  apply Ex_congr_mem
  intro x hx
  have h1 := send_pos P W hx
  have h2 := send_pos _ X (P.after_self_pos W hx)
  rw [joint_after, log_mul h1.ne' h2.ne']
  ring

lemma Hcond_after (P : Law α) (X : α → β) (W : α → γ) :
    P.Hcond X W = (P.send W).Ex fun w => (P.after W w).H X := by
  rw [Hcond_log]
  simp_rw [H_log]
  exact (P.after_Ex_sum W (fun w x => -log ((P.after W w).send X (X x)))).symm

lemma Hcond_le_H (P : Law α) (X : α → β) (W : α → γ) :
    P.Hcond X W ≤ P.H X := by
  have H1 : P.H X = (P.send W).Ex fun w => ((P.after W w).send X).crossE (P.send X) := by
    rw [H_log]
    simp_rw [crossE,Ex_send]
    have hh := (P.after_Ex_sum W (fun _ x => -log ((P.send X) (X x)))).symm
    rwa [Ex_send] at hh

  rw [H1,Hcond_after]
  refine Ex_mono_mem _ ?_
  intro w hw
  apply entropy_le_cross_aux
  · exact (send P X).nonneg
  · exact (send P X).total.le
  intro x hx
  obtain ⟨a,rfl,ha⟩ := (send_pos_iff _ _ _).mp hx
  exact send_pos _ _ ((after_mem hw).mp ha).2

lemma H_associate (P : Law α) (X : α → β) (Y : α → γ) (Z : α → η) :
    P.H (fun x => ((X x,Y x),Z x)) = P.H (fun x => (X x,(Y x,Z x))) :=
  P.H_partition (fun x y => by simp [and_assoc])

lemma Hcond_chain (P : Law α) (X : α → β) (Y : α → γ) (Z : α → η) :
    P.Hcond (fun x => (X x,Y x)) Z =
      P.Hcond X (fun x => (Y x,Z x)) + P.Hcond Y Z := by
  unfold Hcond
  rw [H_associate]; ring

lemma Hcond_after_cond (P : Law α) (X : α → β) (Y : α → γ) (Z : α → η) :
    P.Hcond X (fun x => (Y x,Z x)) = (P.send Z).Ex fun z => (P.after Z z).Hcond X Y := by
  have h := P.Hcond_chain X Y Z
  have h2 :
      (P.send Z).Ex (fun z => (P.after Z z).Hcond X Y) =
        P.Hcond (fun x => (X x,Y x)) Z - P.Hcond Y Z := by
    rw [Hcond_after, Hcond_after, ← Ex_sub]
    rfl
  linarith

/-- Conditioning reduces entropy. -/
lemma Hcond_refine (P : Law α) (X : α → β) (Y : α → γ) (Z : α → η) :
    P.Hcond X (fun x => (Y x,Z x)) ≤ P.Hcond X Z := by
  rw [Hcond_after_cond, Hcond_after]
  exact Ex_mono _ fun _ => Hcond_le_H _ _ _

lemma Hcond_right_partition (P : Law α) (X : α → β) {Y : α → γ} {Z : α → η}
    (h : ∀ a b, Y a = Y b ↔ Z a = Z b) : P.Hcond X Y = P.Hcond X Z := by
  unfold Hcond
  rw [H_partition _ h]
  congr 1
  apply P.H_partition
  intro a b; simp [h]

lemma Hcond_antitone (P : Law α) (X : α → β) {Y : α → γ} {Z : α → η}
    (h : ∀ a b, Y a = Y b → Z a = Z b) : P.Hcond X Y ≤ P.Hcond X Z := by
  rw [Hcond_right_partition (Z:=fun x => (Y x,Z x)) P X (fun a b => by simp; exact h a b)]
  exact Hcond_refine P X _ _


lemma entropy_withNext (P : Law α) (k : α → Law β) :
    (P.withNext k).entropy = P.entropy + P.Ex (fun x => (k x).entropy) := by
  simp only [entropy_formula, Ex, Fintype.sum_prod_type, withNext_apply]
  simp_rw [negMulLog_mul, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  simp only [Law.total, one_mul]

end FourierLLogL.Law

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Finite_Comparison
attribute [-instance] _root_.OAI.FourierLLogL.circlePeriod_pos
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # Comparison, data processing and Pinsker -/

open Function Filter Set
open scoped BigOperators
noncomputable section

namespace OAI

namespace FourierLLogL.Law
open Real
universe u v w w'
variable {α : Type u} {β : Type v} {γ : Type w} {η : Type w'}
  [Fintype α] [Fintype β] [Fintype γ] [Fintype η]

lemma kl_ex (P Q : Law α) :
    P.kl Q = P.Ex (fun x => log (P x) - log (Q x)) := by
  unfold kl entropy crossE
  simp only [Ex_sub, Ex_neg]
  ring

/-- Pinsker (only need numerical constant). Use log tangent inequality on square roots. -/
lemma tv_sq_le_kl {P Q : Law α} (h : P.dominated Q) :
    (P.tv Q)^2 ≤ P.kl Q := by
  let a (x) := √(P x)
  let b (x) := √(Q x)
  have ha (x : α) : (a x)^2 = P x := sq_sqrt (P.nonneg x)
  have hb (x : α) : (b x)^2 = Q x := sq_sqrt (Q.nonneg x)
  have hkl : ∑ x, (a x - b x)^2 ≤ P.kl Q := by
    have H (x : α) :
        (a x - b x)^2 ≤ P x * (log (P x)-log (Q x)) - P x + Q x := by
      obtain hx | hx := eq_or_lt_of_le (P.nonneg x)
      · have hh : a x = 0 := by simp only [a, ← hx,sqrt_zero]
        rw [hh, ← hx]; nlinarith [hb x]
      have hu : 0 < a x := sqrt_pos.mpr hx
      have hv : 0 < b x := sqrt_pos.mpr (h x hx)
      have hh := log_le_sub_one_of_pos (div_pos hv hu)
      rw [log_div hv.ne' hu.ne'] at hh
      have heq (c : ℝ) : log (c^2) = 2*log c := by rw [Real.log_pow]; norm_num
      have hg := mul_le_mul_of_nonneg_right hh (sq_nonneg (a x))
      have he : b x/a x * (a x)^2 = a x * b x := by field_simp
      rw [sub_mul, sub_mul, he] at hg
      rw [← ha x, ← hb x,heq,heq]
      nlinarith
    have hh := Finset.sum_le_sum (s:=Finset.univ) (fun x _ => H x)
    simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,Law.total,sub_add_cancel] at hh
    rw [kl_ex]; exact hh
  have hab1 : (∑ x, (a x + b x)^2) ≤ 4 := by
    have H (x : α) : (a x+b x)^2 ≤ 2*P x+2*Q x := by
      rw [← ha x,← hb x]
      nlinarith [sq_nonneg (a x - b x)]
    have hh := Finset.sum_le_sum (s:=Finset.univ) (fun x _ => H x)
    simp only [Finset.sum_add_distrib,← Finset.mul_sum,Law.total] at hh
    linarith
  have hdiff (x : α) : |P x-Q x| = |a x - b x| * (a x+b x) := by
    rw [← ha x, ← hb x, sq_sub_sq, abs_mul,
      abs_of_nonneg (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _))]
    exact mul_comm _ _
  have hh := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun x => |a x-b x|) (fun x => a x+b x)
  simp_rw [← hdiff,sq_abs] at hh
  have hi := mul_le_mul hkl hab1 (by positivity) (kl_nonneg h)
  unfold tv
  nlinarith [hh.trans hi]

end FourierLLogL.Law

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Finite_Mixture
attribute [-instance] _root_.OAI.FourierLLogL.circlePeriod_pos
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # Entropy of mixtures -/
open Function Set Filter
open scoped BigOperators
noncomputable section

namespace OAI

namespace FourierLLogL.Law
open Real
universe u v w w'

variable {α : Type u} {β : Type v} {γ : Type w} {η : Type w'}
  [Fintype α] [Fintype β] [Fintype γ] [Fintype η]

/-- Support version of the entropy bound. -/
lemma entropy_le_log_size (P : Law α) (s : Finset α)
    (h : ∀ x, 0 < P x → x ∈ s) : P.entropy ≤ log (s.card : ℝ) := by
  classical
  let q (x : α) := if x ∈ s then (s.card:ℝ)⁻¹ else 0
  have hs : 0 < (s.card:ℝ) := by
    obtain ⟨x,hx⟩ := P.mem_nonempty
    exact_mod_cast (Finset.card_pos.mpr ⟨x,h x hx⟩)
  have H : P.entropy ≤ P.crossE q := by
    apply entropy_le_cross_aux
    · intro x; dsimp only [q]; split_ifs <;> positivity
    · rw [← Finset.sum_subset (Finset.subset_univ s) (by intros i _ hi; simp [q,hi])]
      rw [Finset.sum_congr rfl (fun x (hx : x ∈ s) => ite_eq_left hx : ∀ x ∈ s, q x = (s.card:ℝ)⁻¹)]
      simp [ne_of_gt hs]
    · intro x hx
      dsimp only [q]; rw [ite_eq_left (h x hx)]; positivity
  refine H.trans (le_of_eq ?_)
  unfold crossE
  calc
    _ = P.Ex (fun _ => log (s.card:ℝ)) := P.Ex_congr_mem fun x hx => by
      simp only [q, ite_eq_left (h x hx), log_inv, neg_neg]
    _ = _ := P.Ex_const _

end FourierLLogL.Law

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Finite_Independent
attribute [-instance] _root_.OAI.FourierLLogL.circlePeriod_pos
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # Product laws -/
open Set Function Filter
open scoped BigOperators
noncomputable section

namespace OAI

namespace FourierLLogL.Law
open Real
universe u u' v v' w w'
variable {ι : Type u} {τ : Type u'} {α : Type v} {β : Type v'} {γ : Type w} {η : Type w'}
  [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]
  [Fintype α] [Fintype β] [Fintype γ] [Fintype η]

lemma pack_apply (P : ι → Law α) (x : ι → α) :
    pack P x = ∏ i, P i (x i) := rfl

lemma pack_Ex_prod (P : ι → Law α) (f : ι → α → ℝ) :
    (pack P).Ex (fun x => ∏ i, f i (x i)) = ∏ i, (P i).Ex (f i) := by
  simp_rw [Ex, pack_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i x => P i x * f i x)).symm

lemma marginalPack (P : ι → Law α) (i : ι) :
    (pack P).send (fun x => x i) = P i := by
  apply ext_of_Ex; intro f
  let F (j : ι) := if j=i then f else fun _ : α => (1:ℝ)
  have h := pack_Ex_prod P F
  have h1 (x : ι → α) : (∏ j, F j (x j)) = f (x i) := by
    rw [Finset.prod_eq_single i] <;> intros <;> simp_all [F]
  have h2 : (∏ j, (P j).Ex (F j)) = (P i).Ex f := by
    rw [Finset.prod_eq_single i] <;> intros <;> simp_all [F, Ex_const]
  rw [Ex_send]; simp_rw [h1,h2] at h; exact h

lemma Ex_pack_proj (P : ι → Law α) (i : ι) (f : α → ℝ) :
    (pack P).Ex (fun x => f (x i)) = (P i).Ex f := by
  rw [← Ex_send (pack P) (fun x => x i), marginalPack]

end FourierLLogL.Law

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Compress_Params
attribute [-instance] _root_.OAI.FourierLLogL.circlePeriod_pos
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # Choice of entropy parameters

Here j tends to infinity, d=2^j. We take h a power of two, comparable with log j. -/
open Set Function Filter
open scoped Topology BigOperators
noncomputable section
namespace OAI

namespace FourierLLogL.Compress.Params
open Real
lemma ell_tendsto : Tendsto ell atTop atTop := by
  refine tendsto_atTop.2 fun l => ?_
  filter_upwards [eventually_ge_atTop (2^(2^l*1000))] with j hj
  have h := Nat.le_log_of_pow_le (by omega : 1 < 2) hj
  apply Nat.le_log_of_pow_le (by omega : 1 < 2)
  change 2^l ≤ Nat.log 2 j / 1000
  omega

lemma slow_tendsto : Tendsto slow atTop atTop := by
  refine tendsto_atTop_mono (f:=ell) ?_ ell_tendsto
  intro j
  exact (Nat.lt_two_pow_self).le

lemma evt_slow : ∀ᶠ j : ℕ in atTop,
    2^(1000*slow j) ≤ j ∧ j < 2^(3000*slow j) := by
  filter_upwards [eventually_ge_atTop (2^1000)] with j hj
  have h := Nat.le_log_of_pow_le (by omega : 1 < 2) hj
  have hp := (show 0 < Nat.log 2 j/1000 by omega)
  have h1 : 2^ell j ≤ Nat.log 2 j/1000 := Nat.pow_log_le_self 2 hp.ne'
  have hx := slow_pos j
  have h2 := Nat.lt_pow_succ_log_self (by omega : 1 < 2) (Nat.log 2 j/1000)
  change _ < 2^(ell j+1) at h2
  rw [pow_succ] at h2
  change _ < slow j *2 at h2
  change slow j ≤ _ at h1
  constructor
  · apply le_trans (b:=2^(Nat.log 2 j)) ?_ (Nat.pow_log_le_self 2 (by have := pow_pos_nat 1000; omega))
    apply Nat.pow_le_pow_right (by omega)
    omega
  · apply lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by omega : 1 < 2) j)
    apply Nat.pow_le_pow_right (by omega)
    omega

lemma eventually_pow_small (n : ℕ) (C : ℝ) :
    ∀ᶠ j : ℕ in atTop, C*(j:ℝ)^n ≤ 2^j := by
  have H := (tendsto_pow_const_div_const_pow_of_one_lt n (show (1:ℝ)<2 by norm_num)).const_mul C
  rw [mul_zero] at H
  filter_upwards [H.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num))] with j hj
  apply le_of_lt
  apply (div_lt_one (by positivity : (0:ℝ)<2^j)).mp
  rw [mul_div_assoc]
  exact hj

lemma eventually_pow_small_slow (n : ℕ) (C : ℝ) :
    ∀ᶠ j : ℕ in atTop, C*(slow j:ℝ)^n ≤ 2^slow j :=
  slow_tendsto.eventually (eventually_pow_small n C)


lemma wide_le_j : ∀ᶠ j : ℕ in atTop, wide j ≤ j := by
  filter_upwards [evt_slow] with j ⟨hj,h'⟩
  exact le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hj
lemma ell_le_h (j : ℕ) : ell j ≤ slow j := Nat.le_of_lt Nat.lt_two_pow_self

lemma t_expr : ∀ᶠ j : ℕ in atTop,
    sLen j * (slow j)^6 = 2^j ∧ 4*sSeg j = sLen j := by
  filter_upwards [evt_slow] with j ⟨h,_⟩
  have h1 := Nat.lt_two_pow_self (n:=1000*slow j)
  have h2 := ell_le_h j
  have h3 := slow_pos j
  constructor
  · unfold sLen slow
    rw [← pow_mul,← pow_add]
    congr 1; omega
  · unfold sSeg sLen
    rw [show 4=2^2 by norm_num,← pow_add]
    congr 1; omega


end FourierLLogL.Compress.Params

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Fourier_Coordinates
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # Using period one in real coordinates -/

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal BigOperators Topology Real

namespace OAI

namespace FourierLLogL

namespace Period

lemma phase_unimod (u x) : ‖phase u x‖ = 1 := by
  simp [phase, Complex.norm_exp]

end Period

end FourierLLogL

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Fourier_Haar
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # Delayed Haar shifts on real intervals -/

open MeasureTheory Filter Set Function
open scoped ENNReal BigOperators Topology Real

namespace OAI

namespace FourierLLogL.Period
noncomputable section

lemma side_le (n : ℕ) : side n ≤ 1 := by unfold side; exact pow_le_one₀ (by norm_num) (by norm_num)

lemma pow_mul_side (n : ℕ) : (2:ℝ)^n * side n = 1 := by rw [side, ← mul_pow]; norm_num

lemma side_succ (n : ℕ) : side (n+1) = side n / 2 := by simp [side, pow_succ, div_eq_mul_inv]

lemma cell_in_top (a : ℝ) {s : ℝ} {n k : ℕ} (hs : 0 < s) (hk : k < 2^n) :
    box (lft a s n k) (s * side n) ⊆ box a s := by
  intro x hx
  rcases hx with ⟨h1,h2⟩
  constructor
  · refine le_trans ?_ h1
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (mul_pos hs (side_pos _)).le)
  · refine lt_of_lt_of_le h2 ?_
    calc
      lft a s n k + s * side n = a + ((k+1:ℕ) : ℝ) * (s*side n) := by
        push_cast; unfold lft; ring
      _ ≤ a + ((2:ℝ)^n) * (s*side n) :=
        add_le_add_right (mul_le_mul_of_nonneg_right
          (by exact_mod_cast (Nat.succ_le_of_lt hk)) (mul_pos hs (side_pos _)).le) _
      _ = a + s := by rw [mul_left_comm, pow_mul_side, mul_one]

end
end FourierLLogL.Period

end OAI
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Fourier_Affine
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # Changing the size and origin of the top interval -/

open MeasureTheory Filter Set Function
open scoped ENNReal BigOperators Topology Real

namespace OAI

namespace FourierLLogL.Period
noncomputable section

lemma phase_add (u x y : ℝ) :
    phase u (x + y) = phase u x * phase u y := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma norm_phase_sub (u x y : ℝ) :
    ‖phase u x - phase u y‖ ≤ |u| * (2*π* |x-y|) := by
  have heq : phase u x - phase u y = (phase u (x-y)-1) * phase u y := by
    rw [sub_mul, ← phase_add, sub_add_cancel, one_mul]
  rw [heq, norm_mul, phase_unimod, mul_one]
  unfold phase
  have HH : ‖Complex.exp (Complex.I * ↑(u * (2*π*(x-y)))) - 1‖ ≤ ‖u*(2*π*(x-y))‖ :=
    Real.norm_exp_I_mul_ofReal_sub_one_le
  refine HH.trans ?_
  simp [Real.norm_eq_abs, abs_of_nonneg Real.pi_pos.le]

lemma cell_unique (a s : ℝ) (hs : 0 < s) (n : ℕ) {k l : ℕ} {x : ℝ}
    (hx : x ∈ box (lft a s n k) (s*side n))
    (hy : x ∈ box (lft a s n l) (s*side n)) : k = l := by
  have hr : 0 < s*side n := mul_pos hs (side_pos _)
  have key : ∀ k l : ℕ, k < l →
      lft a s n k + s*side n ≤ lft a s n l := by
    intro k l h
    have H : ((k:ℝ)+1) ≤ (l:ℝ) := by exact_mod_cast h
    unfold lft
    exact le_trans (by rw [add_mul]; simp [add_assoc] :
      a + (k:ℝ)*(s*side n) + s * side n ≤ a + ((k:ℝ)+1) * (s*side n))
      (add_le_add_right (mul_le_mul_of_nonneg_right H hr.le) _)
  by_contra h
  rcases lt_or_gt_of_ne h with h|h
  · exact (not_lt_of_ge ((key k l h).trans hy.1)) hx.2
  · exact (not_lt_of_ge ((key l k h).trans hx.1)) hy.2

end
end FourierLLogL.Period

end OAI
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Dyadic_Grid
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # The finite spatial model -/

open MeasureTheory Filter Set Function
open scoped ENNReal BigOperators Topology Real

namespace OAI

namespace FourierLLogL.Dyadic
open Period
noncomputable section

lemma chi_cast {M : ℕ} (n : ℤ) (x : Grid M) : chi (n:Grid M) x = phase n (pos x) := by
  unfold chi
  have heq : (n:Grid M)*x = ((n*(x.val:ℤ):ℤ):Grid M) := by
    rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [heq, ZMod.stdAddChar_coe, phase, pos, side]
  congr 1
  push_cast
  simp only [div_eq_mul_inv, ← inv_pow] <;> ring

namespace Node

theorem len_pos (p : Node) : 0 < p.len := side_pos _

lemma cells_sub {p : Node} (hp : p.valid) : p.cells ⊆ unitInt := by
  simpa [lft, unitInt, cells, a, len, box] using cell_in_top 0 zero_lt_one hp

lemma cells_dis {n k l : ℕ} (h : k ≠ l) :
    Disjoint (cells ⟨n,k⟩) (cells ⟨n,l⟩) := by
  rw [Set.disjoint_left]
  intro x hx hy
  apply h
  apply cell_unique 0 1 zero_lt_one n (x:=x)
  all_goals simpa only [lft,one_mul,zero_add]


lemma len_L (p : Node) : p.L.len = p.len/2 := side_succ _
lemma len_R (p : Node) : p.R.len = p.len/2 := side_succ _

lemma a_L (p : Node) : p.L.a = p.a := by
  unfold a
  rw [len_L]
  dsimp only [L]
  push_cast <;> ring

lemma a_R (p : Node) : p.R.a = p.a+p.len/2 := by
  unfold a
  rw [len_R]
  dsimp only [R]
  push_cast <;> ring

lemma cells_L (p : Node) : p.L.cells = Ico p.a (p.a+p.len/2) := by rw [cells, len_L, a_L, box]
lemma cells_R (p : Node) : p.R.cells = Ico (p.a+p.len/2) (p.a+p.len) := by
  rw [cells,len_R,a_R,box]
  ring_nf

lemma cells_split (p : Node) : p.cells = p.L.cells ∪ p.R.cells := by
  rw [cells_L,cells_R,Ico_union_Ico_eq_Ico (by linarith [p.len_pos]) (by linarith [p.len_pos])]
  rfl

lemma valid_L (p : Node) : p.L.valid ↔ p.valid := by
  unfold L valid; simp; omega
lemma valid_R (p : Node) : p.R.valid ↔ p.valid := by
  unfold R valid; simp; omega

end Node

open Node

lemma pos_mem {M : ℕ} (x : Grid M) : pos x ∈ atom x :=
  ⟨le_refl (pos x), lt_add_of_pos_right (pos x) (side_pos M)⟩

lemma atom_sub {M : ℕ} (x : Grid M) : atom x ⊆ unitInt :=
  cells_sub (ZMod.val_lt _)

/-- Every atom fully inside/out of a coarser dyadic cell. -/
lemma coarse_const {p q : Node} (h : p.lev ≤ q.lev) {x y : ℝ}
    (hx : x ∈ q.cells) (hy : y ∈ q.cells) : x ∈ p.cells ↔ y ∈ p.cells := by
  suffices HH : ∀ n : ℕ, ∀ q : Node, q.lev = p.lev+n →
      x ∈ q.cells → y ∈ q.cells → (x ∈ p.cells ↔ y ∈ p.cells) by
    exact HH (q.lev - p.lev) q (by omega) hx hy
  intro n
  induction n with
  | zero =>
    rintro ⟨l,k⟩ hl hx hy
    obtain ⟨m,r⟩ := p
    simp only [Nat.add_zero] at hl
    subst l
    by_cases H : r = k
    · subst r; exact iff_of_true hx hy
    · have Hd := Set.disjoint_left.mp (cells_dis (n:=m) H)
      exact iff_of_false (fun hh => Hd hh hx) (fun hh => Hd hh hy)
  | succ n ih =>
    rintro ⟨l,k⟩ hl hx hy
    let r : Node := ⟨p.lev+n,k/2⟩
    have hs : cells ⟨l,k⟩ ⊆ r.cells := by
      have heq : (⟨l,k⟩:Node) = r.L ∨ (⟨l,k⟩:Node) = r.R := by
        simp only [r,L,R,Node.mk.injEq]
        change l = p.lev+(n+1) at hl
        omega
      rw [cells_split r]
      exact heq.elim (fun e => e ▸ subset_union_left) (fun e => e ▸ subset_union_right)
    exact ih r rfl (hs hx) (hs hy)

end
end FourierLLogL.Dyadic

end OAI
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Finite_Complex
attribute [-instance] _root_.OAI.FourierLLogL.circlePeriod_pos
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # Complex moments -/
open Function Set Filter
open scoped BigOperators ComplexConjugate
noncomputable section
namespace OAI

namespace FourierLLogL.Law
open Real
variable {α β γ I : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype I] [DecidableEq I]

lemma Cx_norm (P : Law α) (f : α → ℂ) : ‖P.Cx f‖ ≤ P.Ex (fun x => ‖f x‖) := by
  unfold Cx
  refine (norm_sum_le _ _).trans ?_
  simp_rw [Ex,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (P.nonneg _)]
  exact le_rfl

lemma norm_Cx_unit (P : Law α) (f : α → ℂ) (h : ∀ x, ‖f x‖ ≤ 1) :
    ‖P.Cx f‖ ≤ 1 := (P.Cx_norm f).trans ((P.Ex_mono h).trans (P.Ex_const 1).le)

lemma Ex_swap (P : Law α) (Q : Law β) (f : α → β → ℝ) :
    P.Ex (fun x => Q.Ex (f x)) = Q.Ex (fun y => P.Ex (fun x => f x y)) := by
  unfold Ex
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [mul_left_comm (Q _)]

lemma Cx_prod (P : I → Law α) (f : I → α → ℂ) :
    (pack P).Cx (fun x => ∏ i, f i (x i)) = ∏ i, (P i).Cx (f i) := by
  simp_rw [Cx,pack_apply,Complex.ofReal_prod,← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i x => (P i x:ℂ)*f i x)).symm

lemma sq_norm_Cx (P : Law α) (f : α → ℂ) :
    ‖P.Cx f‖^2 = P.Ex (fun x => P.Ex (fun y => (f x*conj (f y)).re)) := by
  have heq : P.Cx f * conj (P.Cx f) =
      P.Cx (fun x => P.Cx (fun y => f x*conj (f y))) := by
    simp_rw [Cx_lmul,Cx_conj,Cx_mul]
  rw [Complex.sq_norm, ← Complex.ofReal_re (Complex.normSq _),
    ← Complex.mul_conj, heq]
  simp_rw [re_Cx]

lemma Ex_exp (P : Law α) (f : α → ℝ) : exp (P.Ex f) ≤ P.Ex (fun x => exp (f x)) := by
  let C := P.Ex f
  have H (x : ℝ) : exp C * ((x-C)+1) ≤ exp x := by
    apply le_trans (mul_le_mul_of_nonneg_left (add_one_le_exp (x-C)) (exp_nonneg _))
    rw [← exp_add]; simp
  have H' := P.Ex_mono (f:=fun x => exp C*((f x-C)+1)) (g:=fun x => exp (f x))
    (fun x => H (f x))
  rw [Ex_lmul,Ex_add,Ex_sub,Ex_const,Ex_const,show P.Ex f=C from rfl] at H'
  simpa only [sub_self,zero_add,mul_one] using H'

end FourierLLogL.Law

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Dyadic_Discrete
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Cyclic grid, characters and averaged Fourier coefficients -/
open Function Set Filter
open scoped Topology BigOperators ComplexConjugate

noncomputable section

namespace OAI

namespace FourierLLogL.Dyadic
open Period Law

variable {M : ℕ}

lemma side_pow_two (M : ℕ) : side M = ((2:ℝ)^M)⁻¹ := by simp [side]

lemma expU_prod {E : Type*} [AddCommMonoid E] [DistribMulAction ℝ E]
    (f : Grid M → Grid M → E) :
    expU (fun y => expU (f y)) = expU fun x => expU fun y => f y x := by
  unfold expU
  simp_rw [← Finset.smul_sum]
  rw [Finset.sum_comm]

lemma expU_translate {E : Type*} [AddCommMonoid E] [SMul ℝ E]
    (f : Grid M → E) (a : Grid M) :
    expU (fun x => f (a+x)) = expU f := by
  unfold expU
  congr 1
  exact Fintype.sum_equiv (Equiv.addLeft a) _ _ (fun _ => rfl)

lemma chi_nsmul (u x : Grid M) (n : ℕ) : chi (n • u) x = (chi u x)^n := by
  induction n with
  | zero => simp [chi_zero_left]
  | succ n ih =>
    rw [add_smul,one_smul,chi_add',ih,pow_succ]

lemma fc_right_translate (f : Grid M → ℂ) (a u : Grid M) :
    fc (fun y => f (y-a)) u = chi (-u) a * fc f u := by
  unfold fc; rw [← expU_translate (fun y => f (y-a)*chi (-u) y) a]
  simp_rw [add_sub_cancel_left,chi_add]
  rw [← expU_lmul]
  congr 1; funext y; ring

lemma fc_parseval (f : Grid M → ℂ) :
    ∑ u, ‖fc f u‖^2 = expU fun y => ‖f y‖^2 := by
  have hc (u : Grid M) :
      fc (fun y => conj (f y)) (-u) = conj (fc f u) := by
    unfold fc
    simp_rw [expU_cx,← Cx_conj,map_mul, chi_neg']
  have H := fc_prod f (fun y => conj (f y)) 0
  simp_rw [zero_sub,hc,Complex.mul_conj,← Complex.sq_norm] at H
  unfold fc at H
  rw [neg_zero] at H
  simp_rw [chi_zero_left,mul_one,expU_real,← Complex.ofReal_sum] at H
  exact Complex.ofReal_inj.mp H.symm

end FourierLLogL.Dyadic

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Dyadic_Circle
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # Grid distance and elementary counting -/

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic
open Law Period Real

variable {M : ℕ}

lemma rad_abs (x : Grid M) : rad x = |(liftInt x:ℝ)| := by
  unfold liftInt rad
  split_ifs with h
  · rw [min_eq_left h, Int.cast_natCast,abs_of_nonneg (by positivity)]
  · rw [min_eq_right (by omega),Int.cast_neg, abs_neg,Int.cast_natCast,abs_of_nonneg (by positivity)]

lemma liftInt_cast (x : Grid M) : (liftInt x:Grid M) = x := by unfold liftInt; split_ifs <;> simp
lemma diam_even (x : Grid M) : diam (-x) = diam x := by rw [diam,diam,rad_even]

lemma rad_nonneg (x : Grid M) : 0 ≤ rad x := by rw [rad_abs]; positivity
lemma diam_nonneg (x : Grid M) : 0 ≤ diam x := mul_nonneg (side_pos _).le (rad_nonneg _)

lemma pos_nonneg (x : Grid M) : 0 ≤ pos x := mul_nonneg (by positivity) (side_pos _).le
lemma pos_lt (x : Grid M) : pos x < 1 := (atom_sub x (pos_mem x)).2
lemma pos_neg {x : Grid M} (hx : x≠0) : pos (-x) = 1-pos x := by
  have : NeZero x := ⟨hx⟩
  simp_rw [pos, ZMod.val_neg_of_ne_zero, Nat.cast_sub (ZMod.val_lt _).le, sub_mul,side_pow_two]
  push_cast
  rw [mul_inv_cancel₀ (by positivity)]

lemma diam_min (x : Grid M) : diam x = min (pos x) (pos (-x)) := by
  unfold diam rad pos
  rw [Nat.cast_min, mul_comm, min_mul_of_nonneg _ _ (side_pos _).le]

lemma diam_le_half (x : Grid M) : diam x ≤ 1/2 := by
  rw [diam_min]
  by_cases hx : x=0
  · subst x; simp [pos]
  · rw [pos_neg hx, min_le_iff]
    by_cases H : pos x ≤ 1/2
    · exact Or.inl H
    · exact Or.inr (by linarith)

lemma rad_le_val (x : Grid M) : rad x ≤ ↑x.val := by simp [rad]
lemma rad_le_nat (k : ℕ) : rad (k:Grid M) ≤ ↑k := by
  refine (rad_le_val _).trans ?_
  rw [ZMod.val_natCast]; exact_mod_cast (Nat.mod_le k (2^M))

lemma rad_le_int (k : ℤ) : rad (k:Grid M) ≤ |(k:ℝ)| := by
  cases k with
  | ofNat k => simpa using rad_le_nat (M:=M) k
  | negSucc k =>
    rw [show ((Int.negSucc k:ℤ):Grid M) = -((k+1:ℕ):Grid M) by simp, rad_even]
    convert rad_le_nat (M:=M) (k+1) using 1
    all_goals try with_reducible_and_instances rfl
    push_cast
    rw [abs_of_nonpos (by have H := Nat.cast_nonneg (α:=ℝ) k; linarith)]; ring

lemma rad_add (x y : Grid M) : rad (x+y) ≤ rad x+rad y := by
  have H := rad_le_int (M:=M) (liftInt x + liftInt y)
  rw [Int.cast_add,liftInt_cast,liftInt_cast,Int.cast_add] at H
  rw [rad_abs x,rad_abs y]
  exact H.trans (abs_add_le _ _)
lemma diam_add (x y : Grid M) : diam (x+y) ≤ diam x+diam y := by
  simp_rw [diam]; rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (rad_add _ _) (side_pos _).le

lemma pos_sub_val {x y : Grid M} (h : y.val ≤ x.val) : pos (x-y) = pos x-pos y := by
  simp [pos,ZMod.val_sub h,Nat.cast_sub h,sub_mul]

lemma diam_le_diff (x y : Grid M) : diam (x-y) ≤ |pos x-pos y| := by
  rcases le_total y.val x.val with h|h
  · exact le_trans (show diam (x-y) ≤ pos (x-y) by rw [diam_min]; exact min_le_left _ _)
      (by rw [pos_sub_val h]; exact le_abs_self _)
  rw [diam_min,neg_sub]
  exact (min_le_right _ _).trans (by rw [pos_sub_val h,abs_sub_comm]; exact le_abs_self _)

lemma phase_distance (s x y : Grid M) :
    ‖chi s x-chi s y‖ ≤ rad s * (8 * |pos x-pos y|) := by
  calc
    _ = ‖phase (liftInt s :ℝ) (pos x) - phase (liftInt s:ℝ) (pos y)‖ := by
      rw [← chi_cast,← chi_cast,liftInt_cast]
    _ ≤ _ := (norm_phase_sub _ _ _).trans (by rw [rad_abs s]; gcongr; linarith [pi_le_four])


lemma mem_first (m : ℕ) (x : Grid M) : x ∈ first M m ↔ x.val < m := by simp [first]

lemma first_eq_range (m : ℕ) (h : m ≤ 2^M) :
    first M m = (Finset.range m).image (fun k : ℕ => (k:Grid M)) := by
  ext x
  rw [mem_first,Finset.mem_image]
  constructor
  · intro hi; exact ⟨x.val,Finset.mem_range.mpr hi, ZMod.natCast_zmod_val _⟩
  · rintro ⟨k,hk,rfl⟩; rw [ZMod.val_natCast_of_lt ((Finset.mem_range.mp hk).trans_le h)]
    exact Finset.mem_range.mp hk

lemma range_inj {m : ℕ} (h : m ≤ 2^M) :
    Set.InjOn (fun k : ℕ => (k:Grid M)) (Finset.range m) := by
  intro i hi j hj HH
  have he := congrArg ZMod.val HH
  rwa [ZMod.val_natCast_of_lt ((Finset.mem_range.mp hi).trans_le h),
    ZMod.val_natCast_of_lt ((Finset.mem_range.mp hj).trans_le h)] at he

lemma first_card (m : ℕ) (h : m ≤ 2^M) : (first M m).card = m := by
  rw [first_eq_range m h,Finset.card_image_of_injOn (range_inj h), Finset.card_range]

lemma sum_first {E : Type*} [AddCommMonoid E] (m : ℕ) (h : m ≤ 2^M) (f : ℕ → E) :
    ∑ x ∈ first M m, f x.val = ∑ k ∈ Finset.range m, f k := by
  rw [first_eq_range _ h, Finset.sum_image]
  · exact Finset.sum_congr rfl fun i hi => by
      rw [ZMod.val_natCast_of_lt ((Finset.mem_range.mp hi).trans_le h)]
  intro i hi j hj h'
  exact range_inj h hi hj h'

lemma first_max : first M (2^M) = Finset.univ := by
  ext x; simp [first,ZMod.val_lt]

lemma sum_grid {E : Type*} [AddCommMonoid E] (f : ℕ → E) :
    ∑ x : Grid M, f x.val = ∑ k ∈ Finset.range (2^M), f k := by
  rw [← sum_first _ le_rfl, first_max]

lemma mem_arc (r : ℝ) (x : Grid M) : x ∈ arc M r ↔ rad x ≤ r := by simp [arc]

lemma arc_card_lo (M : ℕ) (r : ℝ) (_hr : 0 ≤ r) (h : r ≤ 2^M) :
    r ≤ ((arc M r).card:ℝ) := by
  let m := Nat.ceil r
  have hm : m ≤ 2^M := Nat.ceil_le.mpr (by exact_mod_cast h)
  have hh : first M m ⊆ arc M r := by
    intro x hx
    rw [mem_first] at hx; rw [mem_arc]
    exact (rad_le_val x).trans ((Nat.lt_ceil.mp hx).le)
  calc
    _ ≤ (m:ℝ) := Nat.le_ceil _
    _ ≤ _ := Nat.cast_le.mpr (by rw [← first_card m hm]; exact Finset.card_le_card hh)

lemma side_card (M : ℕ) : side M * (2:ℝ)^M = 1 := by rw [side_pow_two]; field_simp

end FourierLLogL.Dyadic

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Dyadic_Node
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite dyadic blocks and probabilities -/
open Function Set Filter
open scoped Topology BigOperators ComplexConjugate Real

noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic
open Period Law
namespace Node

variable {M : ℕ}

lemma rinv (p : Node) : invlen p = p.len⁻¹ := by rw [len,side_pow_two,inv_inv]; rfl

lemma descale {p : Node} (h : p.lev ≤ M) :
    p.len = side M * (2:ℝ)^(M-p.lev) := by
  rw [len,side_pow_two,side_pow_two]
  conv_rhs => lhs; rw [show M=p.lev+(M-p.lev) by omega]
  rw [pow_add]; field_simp

lemma mem_block_iff {p : Node} (h : p.lev ≤ M) (x : Grid M) :
    x ∈ p.block M ↔ p.ix*2^(M-p.lev) ≤ x.val ∧ x.val < (p.ix+1)*2^(M-p.lev) := by
  change p.a ≤ pos x ∧ _ < p.a+p.len ↔ _
  have he (i : ℕ) : (i:ℝ)*p.len = (i*2^(M-p.lev) : ℕ) * side M := by
    rw [descale h]; push_cast <;> ring
  unfold a pos
  rw [show p.ix*p.len+p.len=↑(p.ix+1)*p.len by push_cast; ring, he,he,
    mul_le_mul_iff_left₀ (side_pos _),mul_lt_mul_iff_left₀ (side_pos _)]
  norm_cast

lemma fitting (p : Node) (hv : p.valid) (h : p.lev ≤ M) :
    p.idx M+p.wid M ≤ 2^M := by
  unfold idx wid
  calc
    _ = (p.ix+1)*2^(M-p.lev) := by ring
    _ ≤ 2^p.lev*2^(M-p.lev) := Nat.mul_le_mul_right _ hv
    _ = _ := by rw [← pow_add]; congr 1; omega

lemma wid_pos (p : Node) (M : ℕ) : 0 < p.wid M := pow_pos (by omega) _

lemma start_val {p : Node} (hv : p.valid) (h : p.lev ≤ M) :
    (p.start M).val = p.idx M := by
  apply ZMod.val_natCast_of_lt
  have HH := p.fitting hv h
  have HH' := p.wid_pos M
  omega

lemma start_mem {p : Node} (hv : p.valid) (h : p.lev ≤ M) :
    p.start M ∈ p.block M := by
  rw [mem_block_iff h,start_val hv h]
  unfold idx
  constructor
  · exact le_rfl
  · gcongr; omega

open scoped Classical

lemma mem_group (p : Node) (x : Grid M) : x ∈ p.group M ↔ x ∈ p.block M := by simp [group]

lemma group_range {p : Node} (h : p.lev ≤ M) :
    p.group M = first M (p.idx M+p.wid M) \ first M (p.idx M) := by
  ext i; simp only [mem_group, Finset.mem_sdiff, mem_first, mem_block_iff h]
  unfold idx wid; rw [add_mul,one_mul]; omega

lemma group_card {p : Node} (hv : p.valid) (h : p.lev ≤ M) :
    (p.group M).card = p.wid M := by
  have hh := p.fitting hv h
  rw [group_range h,Finset.card_sdiff_of_subset ?sub,first_card _ hh,first_card _ (by omega)]
  · omega
  case sub =>
    intro x hx
    simp_rw [mem_first] at *
    omega

lemma group_size {p : Node} (hv : p.valid) (h : p.lev ≤ M) :
    (p.group M).card * side M = p.len := by
  rw [group_card hv h,descale h]
  unfold wid; push_cast <;> ring

lemma block_separate (p : Node) (M : ℕ) :
    Disjoint (p.L.block M) (p.R.block M) := by
  refine Set.disjoint_left.mpr fun x hx hy => ?_
  exact Set.disjoint_left.mp (cells_dis (k:=p.ix*2) (l:=p.ix*2+1) (by omega)
    (n:=p.lev+1)) hx hy

lemma block_union (p : Node) (M : ℕ) :
    p.block M = p.L.block M ∪ p.R.block M := by rw [block,p.cells_split]; rfl

lemma group_dis (p : Node) (M : ℕ) :
    Disjoint (p.L.group M) (p.R.group M) :=
  Finset.disjoint_left.mpr fun _ hx hy => Set.disjoint_left.mp (p.block_separate _)
      ((mem_group _ _).mp hx) ((mem_group _ _).mp hy)

lemma group_union (p : Node) (M : ℕ) :
    p.group M = p.L.group M ∪ p.R.group M := by ext x; simp only [Finset.mem_union,mem_group]; rw [p.block_union]; rfl

lemma root_ok (M : ℕ) : ok root M := by simp [ok,valid,root]
lemma len_top : root.len = 1 := by simp [len,root,side]
lemma invlen_top : root.invlen = 1 := by simp [invlen,root]
lemma group_top (M : ℕ) : root.group M = Finset.univ := by
  ext x; rw [mem_group,mem_block_iff (root_ok M).2]
  simp only [root, Nat.zero_mul, Nat.zero_le, true_and, zero_add,one_mul,Nat.sub_zero]
  simp [ZMod.val_lt]

open scoped Classical

/-- Local averages as sums. -/
lemma avg_sum {E : Type*} [AddCommMonoid E] [SMul ℝ E] (p : Node)
    (f : Grid M → E) :
    p.avg f = p.len⁻¹ • (side M • ∑ x ∈ p.group M, f x) := by
  unfold avg expU
  congr 2
  calc
    _ = ∑ x ∈ p.group M, (p.block M).indicator f x := by
      refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
      intro i _ hi
      apply Set.indicator_of_notMem ((mem_group _ _).not.mp hi) f
    _ = _ := Finset.sum_congr rfl fun i hi => Set.indicator_of_mem ((mem_group _ _).mp hi) f

lemma avg_nonneg (p : Node) {f : Grid M → ℝ} (h : ∀ x, x∈p.block M → 0 ≤ f x) :
    0 ≤ p.avg f := by
  rw [avg_sum, smul_eq_mul, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr p.len_pos.le) <| mul_nonneg (side_pos _).le
    (Finset.sum_nonneg fun i hi => h _ ((mem_group _ _).mp hi))

lemma avg_split_real (p : Node) (f : Grid M → ℝ) :
    p.avg f = (p.L.avg f+p.R.avg f)/2 := by
  rw [avg_sum,avg_sum,avg_sum,p.group_union,Finset.sum_union (p.group_dis M),p.len_L,p.len_R]; simp <;> ring

lemma prob_block {p : Node} (h : p.ok M) :
    (uniform (Grid M)).prob (fun x => x∈p.block M) = p.len := by
  rw [prob_eq]
  have He : Finset.univ.filter (fun x : Grid M => x∈p.block M)=p.group M := by
    ext x; simp [mem_group]
  rw [← Finset.sum_filter, He]
  simp_rw [uniform_side,Finset.sum_const,nsmul_eq_mul,group_size h.1 h.2]

lemma dice_apply {p : Node} (h : p.ok M) (x : Grid M) :
    p.dice M x = if x∈p.block M then side M * p.len⁻¹ else 0 := by
  unfold dice
  rw [condP_pos_apply _ _ (by rw [prob_block h]; exact p.len_pos),prob_block h,uniform_side]
  split_ifs <;> simp [div_eq_mul_inv]
lemma dice_positive {p : Node} (h : p.ok M) {x : Grid M} :
    0 < p.dice M x ↔ x ∈ p.block M := by
  rw [dice_apply h]; split_ifs with hh
  · exact iff_of_true (mul_pos (side_pos _) (inv_pos.mpr p.len_pos)) hh
  · simp [hh]

lemma avg_ex {p : Node} (h : p.ok M) (f : Grid M → ℝ) :
    p.avg f = (p.dice M).Ex f := by
  simp_rw [avg,smul_eq_mul,expU_ex,Ex,dice_apply h,uniform_side,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with hi
  · rw [Set.indicator_of_mem hi]; ring
  rw [Set.indicator_of_notMem hi]; ring

lemma dice_child (p : Node) (hv : p.valid) (h : p.lev < M) (f : Grid M → ℝ) :
    (p.dice M).Ex f = ((p.L.dice M).Ex f + (p.R.dice M).Ex f)/2 := by
  have H : ok p M := ⟨hv,h.le⟩
  have H1 : ok p.L M := ⟨p.valid_L.mpr hv,h⟩
  have H2 : ok p.R M := ⟨p.valid_R.mpr hv,h⟩
  rw [← avg_ex H,← avg_ex H1,← avg_ex H2]
  exact p.avg_split_real _

lemma below_left (p : Node) : p.L.below p := by
  refine ⟨Nat.le_add_right _ 1,?_⟩
  rw [cells_split p]; exact subset_union_left
lemma below_right (p : Node) : p.R.below p := by
  refine ⟨Nat.le_add_right _ 1,?_⟩
  rw [cells_split p]; exact subset_union_right

lemma below_refl (p : Node) : p.below p := ⟨le_rfl,Subset.rfl⟩

lemma below_trans {p q r : Node} (h : p.below q) (h' : q.below r) : p.below r :=
  ⟨h'.1.trans h.1,h.2.trans h'.2⟩

lemma block_of_below {p q : Node} (h : p.below q) (M : ℕ) : p.block M ⊆ q.block M :=
  Set.preimage_mono h.2

lemma scale_below {p q : Node} (h : p.below q) : q.invlen ≤ p.invlen :=
  pow_le_pow_right₀ (by norm_num) h.1

lemma diam_block {p : Node} {x y : Grid M} (hx : x ∈ p.block M) (hy : y ∈ p.block M) :
    |pos x-pos y| ≤ p.len := by rw [abs_le]; constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]

end Node
end FourierLLogL.Dyadic

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Dyadic_Snap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Subgrids, snapping and projecting -/
open Function Set Filter
open scoped Topology BigOperators ComplexConjugate Real
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic
open Law Node Period Real

variable {M l : ℕ}

lemma cut_natCast (h : l ≤ M) (k : ℕ) :
    cut h (k:Grid M) = (k:Grid l) := map_natCast _ _

lemma cut_val (h : l ≤ M) (x : Grid M) :
    cut h x = (x.val:Grid l) := by rw [← cut_natCast h,ZMod.natCast_zmod_val]

lemma raise_cast (h : l ≤ M) (x : ℕ) :
    raise h (x : Grid l) = (↑(2^(M-l)*x:ℕ):Grid M) := by
  have H : ∀ k : ℤ, raise h (k:Grid l) = times_step l M k := fun k => ZMod.lift_coe _ _ _
  convert H x using 1 <;> first | (with_reducible_and_instances rfl) | (simp [times_step])

lemma raise_eq (h : l ≤ M) (x : Grid l) :
    raise h x = ↑(2^(M-l)*x.val:ℕ) := by rw [← raise_cast h,ZMod.natCast_zmod_val]

lemma raise_val (h : l ≤ M) (x : Grid l) :
    (raise h x).val = 2^(M-l)*x.val := by
  rw [raise_eq,ZMod.val_natCast_of_lt]
  calc
    _ < 2^(M-l)*2^l := Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) (by positivity)
    _ = _ := by rw [← pow_add]; congr 1; omega

lemma raised_pos (h : l ≤ M) (i : Grid l) : pos (raise h i) = pos i := by
  simp only [pos,raise_val]
  have heq : side l = side M*(2:ℝ)^(M-l) := descale (p:=⟨l,0⟩) h
  rw [heq]; push_cast <;> ring

lemma cut_chi (h : l ≤ M) (i : Grid l) (x : Grid M) :
    chi (raise h i) x = chi i (cut h x) := by
  rw [cut_val,chi_comm i _,chi_comm (raise h i) x]
  have heq (x : ℕ) : chi (x:Grid M) (raise h i) = chi (x:Grid l) i := by
    have H := chi_cast (x:ℤ) (raise h i)
    have hh := chi_cast (x:ℤ) i
    rw [raised_pos] at H
    simpa only [Int.cast_natCast] using H.trans hh.symm
  rw [← heq, ZMod.natCast_zmod_val x]

end FourierLLogL.Dyadic

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Finite_Quadratic
attribute [-instance] _root_.OAI.FourierLLogL.circlePeriod_pos
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Function Filter
open scoped BigOperators
noncomputable section
namespace OAI

namespace FourierLLogL.Law
open Real
variable {α : Type} [Fintype α]

lemma sq_Ex_le (P : Law α) (f g h : α → ℝ) (hg : ∀ x, 0 ≤ g x) (hh : ∀ x, 0 ≤ h x)
    (H : ∀ x, f x^2 ≤ g x*h x) : P.Ex f^2 ≤ P.Ex g * P.Ex h := by
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (f:=fun x => P x * g x) (g:=fun x => P x * h x)
    (fun x _ => mul_nonneg (P.nonneg x) (hg x))
    (fun x _ => mul_nonneg (P.nonneg x) (hh x)) ?_
  intro x _
  have hi := mul_le_mul_of_nonneg_left (H x) (sq_nonneg (P x))
  calc
    (P x * f x)^2 = P x^2 * f x^2 := mul_pow _ _ _
    _ ≤ _ := hi
    _ = P x * g x * (P x * h x) := by ring

lemma sq_Ex_mul (P : Law α) (f g : α → ℝ) :
    (P.Ex (fun x => f x * g x))^2 ≤ P.Ex (fun x => f x^2) * P.Ex (fun x => g x^2) :=
  sq_Ex_le _ _ _ _ (fun _ => sq_nonneg _) (fun _ => sq_nonneg _) (fun _ => (mul_pow _ _ _).le)

lemma sq_Ex (P : Law α) (f : α → ℝ) :
    (P.Ex f)^2 ≤ P.Ex (fun x => f x^2) := by
  simpa only [mul_one,one_pow,Ex_const] using sq_Ex_mul P f (fun _ => 1)

lemma quadratic_minkowski (P : Law α) (f g : α → ℝ) :
    √(P.Ex fun x => (f x+g x)^2) ≤ √(P.Ex fun x => (f x)^2) + √(P.Ex fun x => (g x)^2) := by
  let A := P.Ex fun x => (f x)^2; let B := P.Ex fun x => (g x)^2
  let E := P.Ex fun x => (f x+g x)^2
  have hA := sq_sqrt (show 0 ≤ A from P.Ex_nonneg fun x => sq_nonneg _)
  have hB := sq_sqrt (show 0 ≤ B from P.Ex_nonneg fun x => sq_nonneg _)
  have hE := sq_sqrt (show 0 ≤ E from P.Ex_nonneg fun x => sq_nonneg _)
  let L := P.Ex fun x => f x * g x
  have hL : E = A+B+2*L := by
    unfold E A B L
    simp_rw [← Ex_lmul,← Ex_add]; congr 1; funext i; ring
  have hU : L^2 ≤ (√A*√B)^2 := by rw [mul_pow,hA,hB]; exact sq_Ex_mul _ _ _
  have hL' : L ≤ √A*√B := by nlinarith [show 0 ≤ √A*√B by positivity]
  change √E ≤ √A+√B
  nlinarith [sqrt_nonneg A,sqrt_nonneg B]

lemma sq_Cx_norm (P : Law α) (f : α → ℂ) :
    ‖P.Cx f‖^2 ≤ P.Ex (fun x => ‖f x‖^2) :=
  (pow_le_pow_left₀ (norm_nonneg _) (P.Cx_norm _) _).trans (sq_Ex _ _)
end FourierLLogL.Law

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Thermal_Form
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # Thermal forms on the grid -/

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate NNReal
noncomputable section

namespace OAI

namespace FourierLLogL.Dyadic.Thermal
open Law Real Period

variable {M : ℕ}

lemma wave_abs (s y : Grid M) : |wave s y| ≤ 1 :=
  (Complex.abs_re_le_norm (chi s y)).trans (norm_chi _ _).le
lemma cost_bounds (s y : Grid M) : 0 ≤ cost s y ∧ cost s y ≤ 2 := by
  unfold cost
  rcases abs_le.mp (wave_abs s y) with ⟨h1,h2⟩
  constructor <;> linarith

lemma norm_phase_add (s x y : Grid M) :
    ‖1-chi s (x+y)‖ ≤ ‖1-chi s x‖+‖1-chi s y‖ := by
  rw [chi_add,show 1-chi s x*chi s y = 1-chi s x + chi s x*(1-chi s y) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_chi,one_mul]

lemma cost_add (s x y : Grid M) : cost s (x+y) ≤ 2*(cost s x+cost s y) := by
  have H1 := norm_phase_sq s x
  have H2 := norm_phase_sq s y
  have H3 := norm_phase_sq s (x+y)
  have H4 := norm_phase_add s x y
  nlinarith [norm_nonneg (1-chi s (x+y)),sq_nonneg (‖1-chi s x‖-‖1-chi s y‖)]

lemma form_zero (x : Grid M) : form 0 x = 0 := by simp [form]

lemma form_at_zero (A : Form M) : form A 0 = 0 := by
  simp [form, cost, wave, chi_zero_right]

lemma form_add (A D : Form M) (x : Grid M) : form (A+D) x = form A x + form D x := by
  simp [form, add_mul, Finset.sum_add_distrib]

lemma form_smul (A : Form M) (t : ℝ) (x : Grid M) : form (t • A) x = t*form A x := by
  simp [form, mul_assoc, Finset.mul_sum]

lemma form_mono {A D : Form M} (h : A ≤ D) : form A ≤ form D := by
  intro y
  exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_right (h s) (cost_bounds _ _).1

lemma form_nonneg {A : Form M} (h : 0 ≤ A) (y : Grid M) : 0 ≤ form A y := by
  simpa only [form_zero] using form_mono h y

lemma form_triangle {A : Form M} (h : 0 ≤ A) (x y : Grid M) :
    form A (x+y) ≤ 2*(form A x+form A y) := by
  unfold form
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum; intro i hi
  apply le_trans (mul_le_mul_of_nonneg_left (cost_add _ _ _) (h i))
  exact le_of_eq (by ring)

lemma boltz_sum (A D : Form M) (y : Grid M) :
    boltz (A+D) y = boltz A y * boltz D y := by
  simp [boltz,form_add, exp_add,mul_comm]

lemma q_total (A : Form M) : ∑ x, q A x = 1 := by
  have H := invert_fc (fun y => (↑(boltz A y):ℂ)) 0
  simp_rw [← cq,chi_zero_right,mul_one,← Complex.ofReal_sum] at H
  simpa only [boltz,form_at_zero,neg_zero,Real.exp_zero,Complex.ofReal_inj] using H

lemma q_add (A D : Form M) (u : Grid M) :
    q (A+D) u = ∑ v : Grid M, q A v * q D (u-v) := by
  apply Complex.ofReal_inj.mp
  rw [cq]; push_cast
  simp_rw [cq,boltz_sum,Complex.ofReal_mul]
  exact fc_prod _ _ _

lemma boltz_series (A : Form M) (u : Grid M) :
    ∑ v : Grid M, q A v * wave v u = boltz A u := by
  have H := congrArg Complex.re <| invert_fc (fun y => (↑(boltz A y):ℂ)) u
  simp only [← cq,Complex.re_sum, Complex.re_ofReal_mul,Complex.ofReal_re] at H
  exact H

lemma F_origin (A : Form M) : exp (-F A) = q A 0 := by rw [F,neg_neg,exp_log (q_origin_pos A)]
lemma F_zero : F (0:Form M) = 0 := by
  simp_rw [F,q_origin,expU_ex]; unfold boltz
  simp_rw [form_zero]
  simp only [neg_zero, exp_zero, Ex_const, log_one, neg_zero]

lemma F_mono {A B : Form M} (h : A ≤ B) : F A ≤ F B := by
  unfold F
  apply neg_le_neg
  apply Real.log_le_log (q_origin_pos _)
  rw [q_origin,q_origin,expU_ex,expU_ex]
  exact Ex_mono _ fun x => exp_monotone (neg_le_neg (form_mono h x))

lemma K_eq (A : Form M) (x : Grid M) : K A x = exp (F A-form A x) := by
  rw [K,boltz,← F_origin]
  rw [← exp_sub]
  congr 1
  ring

lemma K_even (A : Form M) : (K A).Even := fun y => by simp [K,boltz_even _ y]

lemma label_pos (A : Form M) (x : Grid M) : 0 < label A x :=
  mul_pos (side_pos _) (K_pos _ _)

lemma label_ex (A : Form M) (f : Grid M → ℝ) :
    (label A).Ex f = expU fun x => K A x * f x := by
  simp_rw [expU_ex,Ex,uniform_side,label_apply,mul_assoc]

end FourierLLogL.Dyadic.Thermal

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Thermal_Positive
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Positive Fourier expansions -/
open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section

namespace OAI

namespace FourierLLogL.Dyadic.Thermal
open Law Real Period

variable {M : ℕ}

lemma cred_nonneg {A : Form M} (hA : 0 ≤ A) (x : Grid M) : 0 ≤ cred A x :=
  div_nonneg (q_nonneg hA x) (q_origin_pos A).le

lemma norm_fc_translate_boltz {A : Form M} (hA : 0 ≤ A) (a u : Grid M) :
    ‖fc (fun y => (↑(boltz A (a-y)):ℂ)) u‖ = q A u := by
  have hi (y : Grid M) : boltz A (a-y) = boltz A (y-a) := by
    rw [show a-y = -(y-a) by ring,boltz_even _ _]
  simp_rw [hi]
  rw [fc_right_translate (fun y => (↑(boltz A y):ℂ)) a u,norm_mul,norm_chi,one_mul,← cq, Complex.norm_real,
     Real.norm_eq_abs, abs_of_nonneg (q_nonneg hA _)]

end FourierLLogL.Dyadic.Thermal

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Thermal_Ginibre
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Cosine covariance. On an even cyclic group the two-copy change of variables
uses two branches (one of them half-translated). -/
open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic.Thermal
open Law Period Real

variable {M : ℕ}

private lemma chi_one_ne {s : Grid M} (hs : s ≠ 0) : chi s 1 ≠ 1 := by
  intro H
  have hi (x : Grid M) : chi s x = 1 := by
    rw [chi_comm,← ZMod.natCast_zmod_val x,← nsmul_one,chi_nsmul,chi_comm 1 s,H,one_pow]
  have hh := expU_chi s
  rw [ite_eq_right hs,funext hi,← funext chi_zero_left,expU_chi,ite_eq_left rfl] at hh
  norm_num at hh

private lemma odd_phase {s : Grid M} (hs : s ≠ 0) (h : s+s=0) : chi s 1 = -1 := by
  have H1 : chi s 1 * chi s 1 = 1 := by rw [← chi_add', h,chi_zero_left]
  have H2 : (chi s 1 - 1)*(chi s 1+1)=0 := by rw [show
    (chi s 1 - 1)*(chi s 1+1)= chi s 1 * chi s 1-1 by ring,H1,sub_self]
  rcases eq_zero_or_eq_zero_of_mul_eq_zero H2 with h1|h1
  · exact (chi_one_ne hs (sub_eq_zero.mp h1)).elim
  · exact eq_neg_of_add_eq_zero_left h1

private lemma ch_parity (s : Grid M) :
    expU (fun i => chi s (i+i)) + expU (fun i => chi s (1+(i+i))) = 2 * expU (chi s) := by
  have hi (i : Grid M) : chi s (i+i) = chi (s+s) i := by rw [chi_add,chi_add']
  simp_rw [chi_add _ 1,hi]
  rw [expU_lmul,expU_chi,expU_chi]
  by_cases hs : s=0
  · subst s; simp [chi_zero_left] <;> ring
  rw [ite_eq_right hs]
  split_ifs with H
  · rw [odd_phase hs H]; ring
  ring

private lemma c_parity (f : Grid M → ℂ) :
    expU (fun i => f (i+i)) + expU (fun i => f (1+(i+i))) = 2 * expU f := by
  let g (x : Grid M) := ∑ s, fc f s * chi s x
  suffices HH : expU (fun i => g (i+i)) + expU (fun i => g (1+(i+i))) = 2 * expU g by
    have hi : g=f := funext (invert_fc _)
    rwa [hi] at HH
  unfold g
  simp_rw [expU_sum,expU_lmul]
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_add,ch_parity]; ring

private lemma r_parity (f : Grid M → ℝ) :
    expU (fun i => f (i+i)) + expU (fun i => f (1+(i+i))) = 2 * expU f := by
  have hi := c_parity (fun x => (↑(f x):ℂ))
  simp_rw [expU_real] at hi
  exact_mod_cast hi

private lemma dbl_ex (f : Grid M → Grid M → ℝ) (P : Law (Grid M))
    (hP : P = uniform _) : dblmean f = P.Ex fun x => P.Ex (f x) := by simp_rw [hP,dblmean,expU_ex]

private lemma branch_eq (f : Grid M → Grid M → ℝ) (c : Grid M) :
    branch f c = expU (fun u => expU fun i => f u (c+(i+i)-u)) := by
  unfold branch dblmean
  rw [expU_prod (fun u i : Grid M => f u (c+(i+i)-u))]
  refine congrArg expU (funext fun i => ?_)
  dsimp
  rw [← expU_translate (fun u => f u (c+(i+i)-u)) (c+i)]
  refine congrArg expU (funext fun j => ?_)
  have H : c+(i+i)-(c+i+j)=i-j := by ring
  simp only [H]

private lemma branch_sum (f : Grid M → Grid M → ℝ) :
    branch f 0 + branch f 1 = 2 * dblmean f := by
  simp_rw [branch_eq,dblmean,zero_add, expU_ex]
  rw [← Ex_add, ← Ex_lmul]
  refine congrArg (uniform (Grid M)).Ex (funext fun u => ?_)
  simp_rw [← expU_ex]
  rw [r_parity (fun a => f u (a-u))]
  rw [show (fun a => f u (a-u)) = (fun a => f u (-u+a)) from funext fun a => by
    have H : a-u=-u+a := by ring
    rw [H]]
  rw [expU_translate]

private lemma half_mul (s c : Grid M) : halfWave s c * halfWave s c = chi s c := by
  rw [halfWave,← phase_add, show pos c /2+pos c/2=pos c by ring]
  have H := chi_cast (s.val:ℤ) c
  simpa only [Int.cast_natCast,ZMod.natCast_zmod_val] using H.symm

private lemma branch_waves (s c i j : Grid M) :
    wave s (c+i+j) + wave s (i-j) =
        2*(unitWave s c i).re*(unitWave s c j).re ∧
    wave s (c+i+j) - wave s (i-j) =
        -(2*(unitWave s c i).im*(unitWave s c j).im) := by
  have Hn : halfWave s c * conj (halfWave s c) = 1 := by
    rw [Complex.mul_conj,←Complex.sq_norm,(show ‖halfWave s c‖=1 from phase_unimod _ _)]
    simp
  have He : chi s (c+i+j) = unitWave s c i * unitWave s c j := by
    unfold unitWave
    rw [chi_add,chi_add,← half_mul]
    ring
  have Hf : chi s (i-j) = unitWave s c i * conj (unitWave s c j) := by
    unfold unitWave
    rw [chi_sub,map_mul]
    rw [show halfWave s c * chi s i * (conj (halfWave s c) * conj (chi s j))
          = (chi s i * conj (chi s j)) * (halfWave s c * conj (halfWave s c)) by ring,Hn,mul_one]
  simp only [wave,He,Hf,Complex.mul_re, Complex.conj_re, Complex.conj_im]
  constructor <;> ring

private lemma bil_sum {ι : Type*} (s : Finset ι) (f : ι → Grid M → Grid M → ℝ) (h : Grid M → ℝ) :
    bil (fun i j => ∑ k ∈ s, f k i j) h = ∑ k ∈ s, bil (f k) h := by
  simp_rw [bil,dblmean, Finset.mul_sum, expU_sum]

private lemma dblmean_scale (c : ℝ) (f : Grid M → Grid M → ℝ) :
    dblmean (fun i j => c*f i j) = c * dblmean f := by
  simp_rw [dbl_ex _ (uniform _) rfl,Ex_lmul]

private lemma bil_scale (c : ℝ) (f : Grid M → Grid M → ℝ) (h : Grid M → ℝ) :
    bil (fun i j => c*f i j) h = c*bil f h := by
  unfold bil
  rw [← dblmean_scale]
  congr 1; funext i j; ring

private lemma pair_nonneg {A : Form M} (hA : 0 ≤ A) (R : Grid M → Grid M → ℝ) (h : Grid M → ℝ)
    (n : ℕ) :
    0 ≤ bil (fun i j => (pairPot A R i j)^n) h := by
  induction n generalizing h with
  | zero =>
    unfold bil dblmean
    simp_rw [pow_zero, mul_one, expU_ex, Ex_lmul,Ex_mul]
    exact mul_self_nonneg _
  | succ n ih =>
    let f := pairPot A R
    have heq :
        bil (fun i j => (f i j)^(n+1)) h =
          ∑ s : Grid M, A s * bil (fun i j => (f i j)^n) (fun i => h i * R s i) := by
      have He (i j : Grid M) : f i j ^(n+1) =
          ∑ s, A s*(R s i*R s j*(f i j)^n) := by
        rw [pow_succ]
        dsimp only [f,pairPot]; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      simp_rw [He,bil_sum,bil_scale]
      refine Finset.sum_congr rfl fun s _ => congrArg (A s*·) ?_
      unfold bil; refine congrArg dblmean ?_; funext i j; ring
    rw [heq]
    exact Finset.sum_nonneg fun s _ => mul_nonneg (hA s) (ih _)

private lemma pair_exp_nonneg {A : Form M} (hA : 0 ≤ A) (R : Grid M → Grid M → ℝ) (h : Grid M → ℝ) :
    0 ≤ bil (fun i j => exp (pairPot A R i j)) h := by
  let f := pairPot A R
  have hi : Tendsto (fun n => bil (fun i j => aprox n (f i j)) h)
      atTop (𝓝 (bil (fun i j => exp (f i j)) h)) := by
    simp only [bil,dblmean,expU,smul_eq_mul]
    refine Tendsto.const_mul _ <| tendsto_finsetSum _ fun i _ => ?_
    refine Tendsto.const_mul _ <| tendsto_finsetSum _ fun j _ => ?_
    exact Tendsto.const_mul _ (aprox_lim _)
  apply ge_of_tendsto hi (Eventually.of_forall fun n => ?_)
  simp_rw [aprox,bil_sum,bil_scale]
  exact Finset.sum_nonneg fun s _ => mul_nonneg (by positivity) (pair_nonneg hA _ _ s)

private lemma branch_pos {A : Form M} (hA : 0 ≤ A) (s t c : Grid M) :
    0 ≤ branch (fun y z => K A y*K A z * ((wave s y-wave s z)*(wave t y-wave t z))) c := by
  let U := fun s i => unitWave s c i
  let R := fun s i => (U s i).re
  let h := fun i => (U s i).im*(U t i).im
  let D := (2:ℝ) • A
  let w := 2*(F A-∑ i, A i)
  have HK (i j : Grid M) :
      K A (c+i+j)* K A (i-j) = exp w * exp (pairPot D R i j) := by
    simp_rw [K_eq,← exp_add]
    have He : form A (c+i+j) + form A (i-j) =
        2*∑ i, A i - pairPot D R i j := by
      dsimp [form,pairPot,D]; rw [← Finset.sum_add_distrib,Finset.mul_sum,← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by
        dsimp only [cost,smul_eq_mul,R,U]
        have H := (branch_waves k c i j).1
        linear_combination -(A k) * H
    unfold w
    congr 1
    linarith
  unfold branch
  have Heq :
      (fun i j => K A (c+i+j) * K A (i-j) *
          ((wave s (c+i+j)-wave s (i-j)) * (wave t (c+i+j)-wave t (i-j)))) =
        (fun i j => 4*exp w * (h i * h j * exp (pairPot D R i j))) := by
    funext i j
    rw [HK,(branch_waves _ _ _ _).2,(branch_waves _ _ _ _).2]
    unfold h U; ring
  rw [Heq,dblmean_scale]
  exact mul_nonneg (by positivity) <| pair_exp_nonneg (by
    intro i
    change 0 ≤ 2*A i
    exact mul_nonneg (by norm_num) (hA i)) R h

theorem ginibre {A : Form M} (hA : 0 ≤ A) (s t : Grid M) :
    cred A s * cred A t ≤ (label A).Ex (fun i => wave s i * wave t i) := by
  let P := label A
  let f : Grid M → Grid M → ℝ :=
    fun i j => (wave s i-wave s j) * (wave t i-wave t j)
  let g : Grid M → Grid M → ℝ :=
    fun i j => K A i*K A j*f i j
  have H := branch_sum g
  have H1 := branch_pos hA s t 0
  have H2 := branch_pos hA s t 1
  change 0 ≤ branch g _ at H1 H2
  have heq :
      dblmean g = P.Ex fun i => P.Ex (f i) := by
    unfold P; simp_rw [label_ex,dblmean,expU_ex,g,mul_assoc,Ex_lmul]
  have He (i j : Grid M) : f i j =
      ((wave s i * wave t i + wave s j * wave t j) - wave s j * wave t i) - wave s i*wave t j := by
    unfold f; ring
  rw [heq] at H
  have Heq (i : Grid M) : P.Ex (f i) =
      ((wave s i*wave t i + P.Ex (fun i => wave s i * wave t i))
        - P.Ex (wave s)*wave t i) - wave s i * P.Ex (wave t) := by
    rw [funext (He i)]; simp_rw [Ex_sub,Ex_add,Ex_lmul,Ex_mul,Ex_const]
  simp_rw [Heq,Ex_sub,Ex_add,Ex_lmul,Ex_mul,Ex_const] at H
  rw [cred_ex,cred_ex]
  change P.Ex _ * P.Ex _ ≤ P.Ex _
  nlinarith

end FourierLLogL.Dyadic.Thermal

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Thermal_Order
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Comparisons in form order -/
open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic.Thermal
open Law Period Real

variable {M : ℕ}

lemma K_add (A D : Form M) (u : Grid M) :
    K (A+D) u = exp (F (A+D)-F A) * (K A u * boltz D u) := by
  simp only [K_eq, boltz, form_add,← exp_add]
  congr 1; ring

lemma ex_tilt (A D : Form M) (f : Grid M → ℝ) :
    (label (A+D)).Ex f =
      exp (F (A+D)-F A) * (label A).Ex (fun y => boltz D y * f y) := by
  simp_rw [label_ex,K_add, expU_ex,mul_assoc,Ex_lmul]

lemma ex_untilt (A D : Form M) (f : Grid M → ℝ) :
    exp (F A-F (A+D)) * (label (A+D)).Ex f = (label A).Ex (fun y => boltz D y * f y) := by
  rw [ex_tilt,← mul_assoc,← exp_add,sub_add_sub_cancel,sub_self,exp_zero,one_mul]

lemma boltz_mean (A D : Form M) :
    (label A).Ex (boltz D) = exp (F A - F (A+D)) := by
  simpa only [Ex_const,mul_one] using (ex_untilt A D fun _ => 1).symm

lemma cred_add_mono {A D : Form M} (hA : 0 ≤ A) (hD : 0 ≤ D) (s : Grid M) :
    cred A s ≤ cred (A+D) s := by
  apply le_of_mul_le_mul_left _ (exp_pos (F A-F (A+D)))
  rw [cred_ex (A+D) s,ex_untilt,← boltz_mean]
  have he (x : Grid M) : boltz D x = ∑ t, q D t * wave t x := (boltz_series _ _).symm
  have hf : boltz D = fun x => ∑ t, q D t * wave t x := funext he
  simp_rw [hf,Finset.sum_mul,mul_assoc, Ex_finset_sum,Ex_lmul]
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum; intro x _
  rw [mul_assoc,← cred_ex A x]
  exact mul_le_mul_of_nonneg_left (ginibre hA _ _) (q_nonneg hD _)

lemma cred_mono {A B : Form M} (hA : 0 ≤ A) (h : A ≤ B) (s : Grid M) :
    cred A s ≤ cred B s := by
  have he : B = A+(B-A) := by abel
  simpa only [← he] using cred_add_mono hA (sub_nonneg.mpr h) s

lemma F_increment {A B D : Form M} (hA : 0 ≤ A) (h : A ≤ B) (hD : 0 ≤ D) :
    F (B+D)-F B ≤ F (A+D)-F A := by
  suffices HH : F A-F (A+D) ≤ F B-F (B+D) by linarith
  apply Real.exp_le_exp.mp
  rw [← boltz_mean,← boltz_mean]
  rw [show boltz D = fun x => ∑ t, q D t * wave t x from funext fun x => (boltz_series _ _).symm]
  simp_rw [Ex_finset_sum,Ex_lmul,← cred_ex]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (cred_mono hA h i) (q_nonneg hD _)

lemma mean_energy (A D : Form M) :
    (label (A+D)).Ex (form D) ≤ F (A+D)-F A := by
  apply Real.exp_le_exp.mp
  apply le_trans ((label (A+D)).Ex_exp (form D))
  rw [ex_tilt]
  have H (x : Grid M) : boltz D x * exp (form D x) = 1 := by simp [boltz, ← exp_add]
  simp_rw [H,Ex_const,mul_one]; exact le_rfl

lemma form_energy_mono {A B D : Form M} (hA : 0 ≤ A) (h : A ≤ B) (hD : 0 ≤ D) :
    (label B).Ex (form D) ≤ (label A).Ex (form D) := by
  unfold form; simp_rw [Ex_finset_sum,Ex_lmul,cred_cost]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hD i)
  rw [sub_le_sub_iff_left]
  exact cred_mono hA h i

lemma q_express (A : Form M) (x : Grid M) : q A x = exp (-F A) * cred A x := by
  rw [cred,F_origin,mul_comm,div_mul_cancel₀]
  exact (q_origin_pos _).ne'

lemma q_compare {A P B : Form M} (hA : 0 ≤ A) (h : A ≤ P) (hh : P ≤ B) (s : Grid M) :
    q P s ≤ exp (-F A) * cred B s := by
  rw [q_express]
  exact mul_le_mul (exp_monotone (neg_le_neg (F_mono h))) (cred_mono (hA.trans h) hh s)
    (cred_nonneg (hA.trans h) s) (exp_nonneg _)

lemma delta_triangle (A : Form M) (s t : Grid M) :
    delta A (s+t) ≤ delta A s + delta A t := by
  let f (s i : Grid M) : ℝ := ‖1-chi s i‖
  refine le_trans ?_ <| quadratic_minkowski (label A) (f s) (f t)
  apply Real.sqrt_le_sqrt ((label A).Ex_mono fun i => ?_)
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  dsimp only [f]; rw [chi_comm,chi_comm s _,chi_comm t _]
  exact norm_phase_add _ _ _

lemma delta_nsmul (A : Form M) (s : Grid M) (k : ℕ) :
    delta A (k•s) ≤ k * delta A s := by
  induction k with
  | zero => simp [delta_zero]
  | succ k ih =>
    rw [add_smul,one_smul]
    exact le_trans (delta_triangle _ _ _) (by push_cast <;> linarith)

lemma delta_int (A : Form M) (k : ℤ) :
    delta A (k:Grid M) ≤ |(k:ℝ)| * delta A 1 := by
  cases k with
  | ofNat k =>
    simpa [abs_of_nonneg] using delta_nsmul A 1 k
  | negSucc k =>
    have H := delta_even A ((k+1:ℕ):Grid M)
    rw [show ((Int.negSucc k:ℤ):Grid M) = -((k+1:ℕ):Grid M) by simp,H]
    convert delta_nsmul A 1 (k+1) using 1 <;> first | (with_reducible_and_instances rfl) | (simp)
    left; rw [abs_of_nonpos (by have H := Nat.cast_nonneg (α := ℝ) k; linarith)]; ring

end FourierLLogL.Dyadic.Thermal

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Thermal_Spatial
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The spatial form and the discrete Gaussian bounds -/
open Function Set Filter
open scoped Topology BigOperators ComplexConjugate Real
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic.Thermal
open Law Period Real

variable {M : ℕ}

lemma wave_at_one (x : Grid M) :
    wave 1 x = cos (2*π * pos x) := by
  have H := chi_cast (1:ℤ) x
  unfold wave; norm_num [phase] at H
  rw [H,Complex.exp_re]
  simp

lemma wave_at_diam (x : Grid M) :
    wave 1 x = cos (2*π * Dyadic.diam x) := by
  rw [diam_min]
  rcases le_total (pos x) (pos (-x)) with h | h
  · rw [min_eq_left h,wave_at_one]
  rw [min_eq_right h,← wave_at_one,wave_even _ _]

theorem cost_diam (x : Grid M) :
    8*(Dyadic.diam x)^2 ≤ cost 1 x ∧ cost 1 x ≤ 32*(Dyadic.diam x)^2 := by
  let y := Dyadic.diam x
  have hy := diam_nonneg x
  have hY := diam_le_half x
  unfold cost
  rw [wave_at_diam]
  have hp : 0 ≤ 2*π*y := mul_nonneg (by positivity) hy
  have he : |2*π*y| ≤ π := by rw [abs_of_nonneg hp]; unfold y at *; nlinarith [pi_pos]
  have H := cos_le_one_sub_mul_cos_sq he
  have H' := @one_sub_sq_div_two_le_cos (2*π*y)
  have hh : 2/π^2 * (2*π*y)^2 = 8*y^2 := by field_simp [pi_pos.ne'] <;> ring
  have hh' : (2*π*y)^2/2 ≤ 32*y^2 := by
    calc
      _ = (2*π^2)*y^2 := by ring
      _ ≤ _ := by gcongr; nlinarith [pi_le_four,pi_pos]
  rw [hh] at H
  change 8*y^2 ≤ _ ∧ _ ≤ 32*y^2
  dsimp only [y] at *
  constructor <;> linarith

lemma S_nonneg (M : ℕ) (R : ℝ) : 0 ≤ S M R := by
  intro i
  change 0 ≤ if i=1 then _ else _
  split_ifs <;> positivity

lemma form_S (R : ℝ) (x : Grid M) : form (S M R) x = R^2*cost 1 x := by simp [form,S,ite_mul]

lemma scale_S (M : ℕ) (t R : ℝ) : t^2 • S M R = S M (t*R) := by
  funext i
  change t^2*(if i=1 then _ else _) = if i=1 then _ else _
  split_ifs <;> ring

lemma S_mono {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) : S M a ≤ S M b := by
  intro i; unfold S
  split_ifs <;> nlinarith

private lemma expU_ray (R : ℝ) (h : 0 < R) :
    expU (fun x : Grid M => exp (-R * pos x)) ≤ side M + 1/R := by
  let a := R*side M
  have ha : 0 < a := mul_pos h (side_pos M)
  let q := exp (-a)
  have hq : 0 ≤ q := exp_nonneg _
  let m := 2^M
  let b := ∑ i ∈ Finset.range m, q^i
  have heq : expU (fun x : Grid M => exp (-R*pos x)) = side M * b := by
    have he (x : Grid M) : exp (-R*pos x) = q^x.val := by
      unfold q pos a
      rw [← Real.exp_nat_mul]; congr 1; ring
    simp_rw [he,expU,smul_eq_mul]
    rw [sum_grid (M:=M) (fun i => q^i)]
  have h1 : b * (1-q) ≤ 1 := by
    rw [show b*(1-q) = _ from geom_sum_mul_neg q m]
    have hh : 0 ≤ q^m := pow_nonneg hq _
    linarith
  have h2 : 1-q ≥ a/(1+a) := by
    have H := Real.add_one_le_exp a
    have HH : q*exp a = 1 := by unfold q; rw [← exp_add]; simp
    apply (div_le_iff₀ (by linarith)).mpr; nlinarith
  have hb : 0 ≤ b := Finset.sum_nonneg fun i _ => pow_nonneg hq _
  have hu : b*a ≤ 1+a := by
    apply (div_le_one (by linarith)).mp
    rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left h2 hb).trans h1
  rw [heq,← mul_le_mul_iff_left₀ h]
  unfold a at hu
  field_simp
  nlinarith

lemma q_S_upper (R : ℝ) (h : 0 < R) :
    q (S M R) 0 ≤ 6*(side M+1/R) := by
  let f (x : Grid M) := exp (-R*pos x)
  have H (x : Grid M) :
      boltz (S M R) x ≤ 3*(f x + f (-x)) := by
    let y := Dyadic.diam x
    have H := mul_le_mul_of_nonneg_left (cost_diam x).1 (sq_nonneg R)
    calc
      _ ≤ exp (1 + -R*y) := by
          unfold boltz
          rw [form_S]
          apply Real.exp_monotone
          dsimp only [y]
          nlinarith [sq_nonneg (4*R*Dyadic.diam x-1/4)]
      _ = exp 1 * exp (-R*y) := exp_add _ _
      _ ≤ _ := by
        apply mul_le_mul Real.exp_one_lt_three.le _ (Real.exp_nonneg _) (by norm_num : (0:ℝ) ≤ 3)
        dsimp only [y]; rw [diam_min]
        rcases le_total (pos x) (pos (-x)) with hh|hh
        · rw [min_eq_left hh]; exact le_add_of_nonneg_right (exp_nonneg _)
        rw [min_eq_right hh]; exact le_add_of_nonneg_left (exp_nonneg _)
  rw [q_origin,expU_ex]
  apply le_trans (Ex_mono _ H)
  rw [Ex_lmul,Ex_add]
  simp_rw [← expU_ex,expU_reflect]
  have he : expU f ≤ side M+1/R := expU_ray R h
  simp only [div_eq_mul_inv] at * <;> linarith

lemma q_S_lower (R : ℝ) (h : 1 ≤ R) :
    (1/30:ℝ)/R ≤ q (S M R) 0 := by
  rw [q_origin]
  let m : ℝ := 2^M
  let r := (m/10)/R
  let s := arc M r
  have hR : 0 < R := by linarith
  have hm : 0 < m := by unfold m; positivity
  have hr : 0 ≤ r := by unfold r; positivity
  have hsr : side M * m = 1 := side_card _
  have hsr' : side M * r = (1/10)/R := by unfold r; rw [← hsr]; ring
  have h1 : r ≤ s.card := arc_card_lo _ _ hr (by
    unfold r; apply (div_le_iff₀ hR).mpr; change m/10 ≤ m*R; nlinarith)
  have h2 (i : Grid M) (hi : i∈s) : 1/3 ≤ boltz (S M R) i := by
    have hy : 0 ≤ Dyadic.diam i := diam_nonneg i
    have hh : Dyadic.diam i * R ≤ 1/10 := by
      apply (le_div_iff₀ hR).mp
      rw [← hsr']
      exact mul_le_mul_of_nonneg_left ((mem_arc _ _).mp hi) (side_pos _).le
    have hj : form (S M R) i ≤ 1 := by
      rw [form_S]
      apply le_trans (mul_le_mul_of_nonneg_left (cost_diam i).2 (sq_nonneg _))
      have H : (Dyadic.diam i * R)^2 ≤ (1/10:ℝ)^2 :=
        pow_le_pow_left₀ (mul_nonneg hy hR.le) hh 2
      nlinarith
    apply le_trans (b:=exp (-1))
    · rw [exp_neg,one_div]; exact (inv_le_inv₀ (by norm_num : (0:ℝ) < 3) (exp_pos 1)).mpr Real.exp_one_lt_three.le
    exact Real.exp_monotone (by linarith)
  unfold expU; rw [smul_eq_mul]
  calc
    _ = side M * r * (1/3) := by rw [hsr']; ring
    _ ≤ side M * s.card * (1/3) := by have := side_pos M; gcongr
    _ = side M * (∑ _i ∈ s, (1/3:ℝ)) := by simp <;> ring
    _ ≤ side M * ∑ i ∈ s, boltz (S M R) i :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum h2) (side_pos M).le
    _ ≤ side M * ∑ i, boltz (S M R) i :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (fun _ _ _ => (boltz_pos _ _).le)) (side_pos M).le

lemma q_S_upper' (R : ℝ) (h : 0 < R) (hR : R ≤ 2^M) :
    q (S M R) 0 ≤ 12/R := by
  apply le_trans (q_S_upper R h)
  have hh : side M ≤ 1/R := by rw [side_pow_two,one_div]; exact (inv_le_inv₀ (by positivity : (0:ℝ) < 2^M) h).mpr hR
  simp only [div_eq_mul_inv] at * <;> linarith

lemma F_S_lower (R : ℝ) (h : 0 < R) (hR : R ≤ 2^M) :
    log R - 12 ≤ F (S M R) := by
  have H := log_le_log (q_origin_pos _) (q_S_upper' R h hR)
  rw [Real.log_div (by norm_num) h.ne'] at H
  unfold F
  linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<12 by norm_num)]

lemma F_S_upper (M : ℕ) (R : ℝ) (h : 1 ≤ R) :
    F (S M R) ≤ log R+30 := by
  have hp : 0 < R := by linarith
  have H := log_le_log (by positivity) (q_S_lower (M:=M) R h)
  rw [Real.log_div (by norm_num) hp.ne',one_div,Real.log_inv] at H
  unfold F
  linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<30 by norm_num)]

lemma S_energy (R : ℝ) (h : 1 ≤ R) (hR : R ≤ 2^M) (A : Form M) (hA : S M R ≤ A) :
    (label A).Ex (form (S M R)) ≤ 100 := by
  let B := S M R
  apply le_trans (form_energy_mono (S_nonneg _ _) hA (S_nonneg _ _))
  let C := S M (R/2)
  have He : C+(3/4:ℝ) • B = B := by
    have HH := scale_S M (1/2) R
    rw [show 1/2*R=R/2 by ring] at HH
    unfold B C
    rw [← HH,← add_smul,show (1/2:ℝ)^2+3/4=1 by norm_num,one_smul]
  have H := mean_energy C ((3/4:ℝ) • B)
  rw [He,show form ((3/4:ℝ) • B) = _ from funext (fun x => form_smul _ _ x),Ex_lmul] at H
  have hP : 0 < R := by linarith
  have h1 : F B ≤ log R + 30 := F_S_upper M R h
  have h2 : log (R/2)-12 ≤ F C := F_S_lower _ (by positivity) (by linarith)
  rw [log_div hP.ne' (by norm_num)] at h2
  change (label B).Ex (form B) ≤ 100
  linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]

lemma S_cost (R : ℝ) (h : 1 ≤ R) (hR : R ≤ 2^M) (A : Form M) (hA : S M R ≤ A) :
    (label A).Ex (cost 1) ≤ 100/R^2 := by
  have H := S_energy R h hR A hA
  rw [show form (S M R) = _ from funext (form_S R),Ex_lmul] at H
  exact (le_div_iff₀ (sq_pos_of_pos (by linarith : 0 < R))).mpr (by rwa [mul_comm])

lemma S_variance (R : ℝ) (h : 1 ≤ R) (hR : R ≤ 2^M) (A : Form M) (hA : S M R ≤ A) :
    (label A).Ex (fun i => (Dyadic.diam i)^2) ≤ 100/R^2 := by
  apply le_trans _ (S_cost _ h hR A hA)
  exact Ex_mono _ fun x => (le_mul_of_one_le_left (sq_nonneg _) (by norm_num : (1:ℝ)≤8)).trans (cost_diam x).1

lemma delta_S (R : ℝ) (h : 1 ≤ R) (hR : R ≤ 2^M) (A : Form M) (hA : S M R ≤ A)
    (s : Grid M) : delta A s ≤ rad s * (20/R) := by
  have hp : 0 < R := by linarith
  have h1 := S_cost R h hR A hA
  rw [cred_cost] at h1
  have h2 := delta_sq A 1
  have h3 : delta A 1 ≤ 20/R := by
    have h4 : delta A 1^2 ≤ (20/R)^2 := by
      apply le_trans (b:=2*(100/R^2)); rw [h2]; linarith
      rw [div_pow,← mul_div_assoc]; apply div_le_div_of_nonneg_right _ (sq_nonneg _); norm_num
    nlinarith [show 0 < 20/R by positivity]
  calc
    _ ≤ rad s * delta A 1 := by simpa only [rad_abs,liftInt_cast] using delta_int A (liftInt s)
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 (rad_nonneg _)

lemma cred_short (R : ℝ) (h : 1 ≤ R) (hR : R ≤ 2^M) (A : Form M) (hA : S M R ≤ A)
    (s : Grid M) (hs : rad s ≤ R/20) :
    1/2 ≤ cred A s := by
  have hp : 0 < R := by linarith
  have hi : delta A s ≤ 1 := calc
    _ ≤ _ := delta_S _ h hR A hA s
    _ ≤ (R/20) * (20/R) := by gcongr
    _ = 1 := by field_simp
  nlinarith [delta_sq A s,(show 0 ≤ delta A s from sqrt_nonneg _)]

lemma q_short (R : ℝ) (h : 1 ≤ R) (hR : R ≤ 2^M)
    (s : Grid M) (hs : rad s ≤ R/20) :
    (1/60:ℝ)/R ≤ q (S M R) s := by
  let B := S M R
  change _ ≤ q B s
  have hh := cred_short R h hR B le_rfl s hs
  rw [q_express,F_origin]
  calc
    (1/60:ℝ)/R = ((1/30)/R)*(1/2) := by ring
    _ ≤ _ := mul_le_mul (q_S_lower R h) hh (by norm_num) (q_origin_pos _).le

end FourierLLogL.Dyadic.Thermal

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Thermal_History
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Thermal certificates and tightening -/
open Function Set Filter
open scoped Topology BigOperators ComplexConjugate Real
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic.Thermal
open Node Law Period Real

variable {M : ℕ}

lemma place_valid (p : Node) (M : ℕ) : 0 ≤ place p M := S_nonneg _ _

lemma loc_scale {p : Node} (hp : p.lev ≤ M) : invlen p ≤ 2^M := pow_le_pow_right₀ (by norm_num) hp

lemma place_internal {p : Node} {x y : Grid M} (hx : x ∈ p.block M) (hy : y ∈ p.block M) :
    form (place p M) (x-y) ≤ 32 := by
  have hi := diam_block hx hy
  have hh := (diam_le_diff _ _).trans hi
  unfold place; rw [form_S]
  calc
    _ ≤ p.invlen^2 * (32 * Dyadic.diam (x-y)^2) := by gcongr; exact (cost_diam _).2
    _ ≤ p.invlen^2 * (32 * p.len^2) := by gcongr; exact diam_nonneg _
    _ = 32 := by rw [rinv]; field_simp [p.len_pos.ne']

variable {h err : ℝ}
lemma certified_start (M : ℕ) : Certified h err 0 root (0:Form M) := by
  refine ⟨root_ok _,le_rfl,Or.inl ⟨rfl,rfl⟩,by simp,?_⟩
  rw [show form (0:Form M) = fun _ => 0 from funext form_zero,Ex_const]
  simp

lemma certified_add {A D : Form M} {p q : Node} {n : ℕ} (H : Certified h err n p A)
    (hh : 1 ≤ h) (hq : q.ok M)
    (hd : 0 ≤ D) (hF : flat h err (A+place q M) D) :
    Certified h err (n+1) q ((A+place q M)+D) := by
  let B := place q M
  let U := A+B+D
  let w := h^130
  have hp : 0 < h := by linarith
  have hw : 1 ≤ w := one_le_pow₀ hh
  have hB : 0 ≤ B := place_valid _ _
  have hA := H.nonneg
  have hAB := add_nonneg hA hB
  have hAU : A ≤ U := by
    apply le_trans (le_add_of_nonneg_right hB) (le_add_of_nonneg_right hd)
  have hBU : B ≤ U := by
    apply le_trans (le_add_of_nonneg_left hA) (le_add_of_nonneg_right hd)
  refine ⟨hq, hA.trans hAU, Or.inr hBU, ?_, ?_⟩
  ·
    let D' := w • D-D
    have hw' {E : Form M} (h : 0 ≤ E) : E ≤ w • E := by
      intro x
      exact le_mul_of_one_le_left (h x) hw
    have hD' : 0 ≤ D' := sub_nonneg.mpr (hw' hd)
    let V := w • A + w • B + D
    have heq : w • U = V+D' := by unfold U V D'; rw [smul_add,smul_add]; abel
    have h1 : U ≤ V := add_le_add_left (add_le_add (hw' hA) (hw' hB)) _
    have h2 : F (V+D')-F V ≤ err := by
      apply le_trans (F_increment (hA.trans hAU) h1 hD')
      have hh1 : U+D' ≤ A+B+(h^140:ℝ) • D := by
        have hP : w ≤ h^140 := pow_le_pow_right₀ hh (by omega)
        unfold U D'
        rw [show A+B+D+(w • D-D) = A+B+w • D by abel]
        refine add_le_add_right ?_ _
        intro x; exact mul_le_mul_of_nonneg_right hP (hd x)
      have hh2 : A+B + (2⁻¹:ℝ) • D ≤ U := by
        refine add_le_add_right ?_ _
        intro x; change 2⁻¹*D x ≤ D x; have hx := hd x; change 0 ≤ D x at hx; norm_num <;> linarith
      exact le_trans (sub_le_sub (F_mono hh1) (F_mono hh2)) hF
    let W := w • A+B+D
    have h3 : F W-F U ≤ F (w • A)-F A := by
      have ht := F_increment hA hAU (sub_nonneg.mpr (hw' hA))
      rw [show A+(w • A - A) = w • A by abel, show U+(w • A-A)=W by unfold U W; abel] at ht
      exact ht
    have h4 : F V-F W ≤ F (w • B)- F B := by
      have hBW : B ≤ W := le_trans hBU (add_le_add_left (add_le_add_left (hw' hA) _) _)
      have ht := F_increment hB hBW (sub_nonneg.mpr (hw' hB))
      rw [show B+(w • B - B) = w • B by abel, show W+(w • B-B)=V by unfold V W; abel] at ht
      exact ht
    have h5 : F (w • B) - F B ≤ 1000*h := by
      have he : w • B = S M (h^65 * q.invlen) := by
        rw [show w = (h^65)^2 by unfold w; rw [← pow_mul]]; unfold B place; rw [scale_S]
      have hs := one_le_pow₀ hh (n:=65)
      have hc := q.invlen_ge
      have hp' := q.invlen_pos
      rw [he]
      have H1 := F_S_upper M _ (one_le_mul_of_one_le_of_one_le hs hc)
      have H2 := F_S_lower _ hp' (loc_scale hq.2)
      rw [log_mul (by positivity) hp'.ne',log_pow] at H1
      unfold B place; push_cast at *
      linarith [Real.log_le_sub_one_of_pos hp]
    have H6 := H.tighten
    change F (w • U) - F U ≤ _
    change F (w • A)-F A ≤ _ at H6
    rw [heq]
    push_cast <;> linarith

  let L := (2⁻¹:ℝ) • D
  have heq : U = A+B+L+L := by
    unfold L U
    rw [add_assoc (A+B) _ _,← add_smul]
    norm_num
  have h1 : F U-F (A+B+L) ≤ err := by
    have he : D ≤ h^140 • D := fun x => le_mul_of_one_le_left (hd x) (one_le_pow₀ hh)
    exact (sub_le_sub_right (F_mono (add_le_add_right he (A+B))) _).trans hF
  have hG : (label U).Ex (form D) ≤ 2*err := by
    have hh1 := mean_energy (A+B+L) L
    rw [← heq] at hh1
    have h2 (x : Grid M) : form L x = 2⁻¹ * form D x := form_smul _ _ _
    rw [funext h2,Ex_lmul] at hh1
    norm_num at hh1 <;> linarith
  have hG' : (label U).Ex (form B) ≤ 100 :=
    S_energy q.invlen q.invlen_ge (loc_scale hq.2) U hBU
  change (label U).Ex (form U) ≤ _
  have h3 (x : Grid M) : form U x = form A x+form B x+form D x := by
    unfold U; rw [form_add,form_add]
  rw [funext h3,Ex_add,Ex_add]
  have hh1 := form_energy_mono hA hAU hA
  have hh2 := H.energy
  push_cast <;> linarith

lemma tilde_tight {n : ℕ} {A : Form M} {p q : Node} (H : Certified h err n p A)
    (hh : 1 ≤ h) (hq : q.ok M) :
    F (tilde h A q)-F (A + place q M) ≤ n*(err+1000*h)+2000 := by
  let B := place q M
  let A' := h^130 • A
  let B' := S M (1000*q.invlen)
  have hA := H.nonneg
  have hB : 0 ≤ B := place_valid _ _
  have hA' : A ≤ A' := fun i => le_mul_of_one_le_left (hA i) (one_le_pow₀ hh)
  have hB' : B ≤ B' := S_mono q.invlen_pos.le (by linarith [q.invlen_pos])
  have hX := F_increment hA hA' hB
  have hY := F_increment hB hB' (hA.trans hA')
  have hc := q.invlen_ge
  have hc' := q.invlen_pos
  have hZ : F B'-F B ≤ 2000 := by
    have h1 := F_S_upper M (1000*q.invlen) (by linarith)
    have h2 := F_S_lower _ hc' (loc_scale hq.2)
    rw [log_mul (by norm_num) hc'.ne'] at h1
    unfold B B' place
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1000)]
  have HH := H.tighten
  rw [add_comm B _,add_comm B' _] at hY
  change F A'-_ ≤ _ at HH
  change F (A'+B')-F (A+B) ≤ _
  linarith

lemma space_increment {n : ℕ} {A : Form M} {p q' : Node} (H : Certified h err n p A)
    (h : q'.below p) (hq : q'.ok M) :
    F (A+place q' M)-F A ≤ log q'.invlen - log p.invlen + 3000 := by
  let B := place q' M
  have hh := scale_below h
  have hn := q'.invlen_ge
  have hp := q'.invlen_pos
  have hz := p.invlen_pos
  rcases H.prev with ⟨he,h'⟩|he
  · rw [h',he,F_zero,zero_add,invlen_top,log_one]
    unfold place
    linarith [F_S_upper M _ hn]
  let r := p.invlen/20
  let s := arc M r
  have hr : 0 < r := by unfold r; positivity
  have hs : r ≤ s.card := arc_card_lo _ _ hr.le (by
    unfold r; linarith [loc_scale H.fits.2])
  have hB := place_valid q' M
  let L := (1/120:ℝ)
  have hl : 0 < L := by unfold L; norm_num
  have hx1 (i : Grid M) (hi : i ∈ s) :
      q A 0 * (L/q'.invlen) ≤ q A i * q B (-i) := by
    have hx := (mem_arc _ _).mp hi
    have h1 := cred_short _ p.invlen_ge (loc_scale H.fits.2) _ he i hx
    have h2 := q_short _ hn (loc_scale hq.2) i (by unfold r at hx; linarith)
    calc
      _ = (exp (-F A)*(1/2))*((1/60)/q'.invlen) := by rw [F_origin]; unfold L; ring
      _ ≤ (exp (-F A)*cred A i)* q B i :=
        mul_le_mul (by gcongr) h2 (by positivity) (mul_nonneg
          (Real.exp_nonneg _) (cred_nonneg H.nonneg _))
      _ = _ := by rw [← q_express, q_even _ _]
  have HX :
      q A 0 * ((p.invlen / q'.invlen) / 2400) ≤ q (A+B) 0 := by
    have ha := q_origin_pos A
    rw [q_add]; simp_rw [zero_sub]
    calc
      _ = r * (q A 0 * (L/q'.invlen)) := by unfold r L; ring
      _ ≤ ↑s.card*(q A 0 * (L/q'.invlen)) := by gcongr
      _ = _ := (show ∑ _i ∈ s, (q A 0 * (L/q'.invlen)) = _ by simp).symm
      _ ≤ ∑ i ∈ s, q A i * q B (-i) := Finset.sum_le_sum hx1
      _ ≤ ∑ i, q A i * q B (-i) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun i _ _ => mul_nonneg (q_nonneg H.nonneg _) (q_nonneg hB _))
  have hhA := q_origin_pos A
  have Hl := log_le_log (by positivity) HX
  rw [log_mul (by positivity) (by positivity),log_div (by positivity) (by norm_num),
    log_div (by positivity) (by positivity)] at Hl
  change F (A+B)-_ ≤ _
  unfold F
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2400)]

end FourierLLogL.Dyadic.Thermal

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Thermal_GridFreq
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Applying compression on a subgrid -/
open Function Set Filter
open scoped Topology BigOperators ComplexConjugate Real
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic.Thermal
open Law Node Period Real Compress.Params

variable {M l : ℕ}

lemma raiseChar_eq (hh : l ≤ M) (t : Grid M) (i : Grid l) :
    raiseChar hh t i = chi (raise hh i) t := by rw [cut_chi,chi_comm]; rfl

end FourierLLogL.Dyadic.Thermal

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Thermal_Levels
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Asymptotic scales for the dyadic bound -/
open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic.Thermal
open Law Node Real Period Compress.Params

lemma H_ge (j : ℕ) : 1 ≤ H j := by unfold H; exact_mod_cast slow_pos j
lemma H_pos (j : ℕ) : 0 < H j := lt_of_lt_of_le zero_lt_one (H_ge j)
lemma d_pos (j : ℕ) : 0 < height j := by unfold height; positivity
lemma beta_pos (i : ℕ) : 0 < beta i := by unfold beta; have := side_pos i; positivity
lemma eps_pos : 0 < eps := by norm_num [eps]
lemma kappa_pos (A0 : ℝ) (hA : 0 < A0) (j i : ℕ) : 0 < kappa j A0 i := by
  unfold kappa; have := H_pos j; have := d_pos j; positivity

lemma beta_log (i : ℕ) : -log (beta i) ≤ 100 + 2*i := by
  rw [beta,Real.log_div (by have := side_pos i; positivity) (by norm_num),
      side_pow_two,Real.log_pow,Real.log_inv,Real.log_pow]
  push_cast
  nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),
    Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<100),Nat.cast_nonneg (α:=ℝ) i]

lemma h_large (A : ℝ) : ∀ᶠ j : ℕ in atTop, A ≤ H j := by
  obtain ⟨n,hn⟩ := exists_nat_gt A
  filter_upwards [slow_tendsto.eventually (eventually_ge_atTop n)] with j hj
  exact hn.le.trans (show (n:ℝ)≤ slow j from Nat.cast_le.mpr hj)

lemma hpow_index (A : ℝ) (n : ℕ) : ∀ᶠ j : ℕ in atTop, A*H j^n ≤ (j:ℝ) := by
  filter_upwards [wide_le_j,eventually_pow_small_slow n A] with j hj h
  exact h.trans (by exact_mod_cast hj)

lemma hpoly (A : ℝ) (n : ℕ) :
    ∀ᶠ j : ℕ in atTop, A*H j^n ≤ height j := by
  filter_upwards [hpow_index A n, eventually_pow_small 1 1] with j hh h
  exact hh.trans (by simp only [pow_one,one_mul] at h; exact h)

lemma hpoly_mix (A : ℝ) (n m : ℕ) :
    ∀ᶠ j : ℕ in atTop, A*H j^n*(j:ℝ)^m ≤ height j := by
  filter_upwards [hpow_index A n,eventually_pow_small (m+1) 1] with j hh h
  refine (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (j:ℝ)^m)).trans ?_
  rwa [pow_succ,one_mul,mul_comm] at h

lemma bottom_level (j : ℕ) : side (mainIx j) = 1/H j^16 := by
  simp only [side_pow_two,H,slow,mainIx,Nat.cast_pow,Nat.cast_ofNat,← pow_mul,one_div,mul_comm 16]

lemma main_bounds (j : ℕ) {i : ℕ} (hi : i ≤ testIx j) :
    ((1/6400)/H j^32 ≤ beta i) ∧ (i:ℝ) ≤ 19*H j ∧
      -log (beta i) ≤ 200*H j := by
  have hX : i ≤ 19*slow j := by
    have hx := ell_le_h j; have h' := slow_pos j
    unfold testIx mainIx at hi; omega
  have hx : (i:ℝ) ≤ 19*H j := by unfold H; exact_mod_cast hX
  have hn := H_ge j
  have hi : side (testIx j) ≤ side i :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hi
  have he : side (testIx j) = side (mainIx j)/8 := by simp [side,testIx,pow_add] <;> ring
  refine ⟨?_,hx,by linarith [beta_log i]⟩
  unfold beta
  calc
    _ = side (testIx j)^2/100 := by rw [he,bottom_level]; unfold H; ring
    _ ≤ _ := by have := side_pos (testIx j); gcongr

lemma Tk_bounds :
    ∀ᶠ j : ℕ in atTop,
      (sLen j:ℝ)* H j ^6 = height j ∧ 0 < sLen j := by
  filter_upwards [t_expr] with j hj
  constructor
  · unfold H height; exact_mod_cast hj.1
  · exact pow_pos_nat _

lemma kappa_scales (A0 : ℝ) (hA : 1 ≤ A0) :
    ∀ᶠ j : ℕ in atTop, ∀ i, i ≤ testIx j →
      height j/H j^2 ≤ eps*kappa j A0 i ∧ kappa j A0 i ≤ height j ∧
      A0 * height j / H j ≤ kappa j A0 i ∧ 100 ≤ kappa j A0 i := by

  filter_upwards [ell_tendsto.eventually (eventually_pow_small 1 (20*A0)),
    ell_tendsto.eventually (eventually_ge_atTop 1),h_large 10000,hpoly 100 2]
    with j he he' hj hh i hi
  let x := H j; let d := height j
  have hx : 10000 ≤ x := hj
  have hx' : 0 < x := H_pos j
  have hd : 0 < d := d_pos j
  have hk3 : A0 * height j / H j ≤ kappa j A0 i := by
    unfold kappa; have hp : 0 < A0*d/x := div_pos (mul_pos (by linarith) hd) hx'
    exact le_mul_of_one_le_right hp.le (le_add_of_nonneg_right (by positivity))
  refine ⟨le_trans ?_ (mul_le_mul_of_nonneg_left hk3 eps_pos.le),?_,hk3, le_trans ?_ hk3⟩
  · change d/x^2 ≤ 1/10000*(A0*d/x)
    apply (div_le_iff₀ (sq_pos_of_pos hx')).mpr
    rw [show 1/10000*(A0*d/x)*x^2 = (A0*x/10000)*d by field_simp]
    have hi : 10000 ≤ A0*x := by nlinarith
    nlinarith
  · have hI : i+1 ≤ 20*ell j := by unfold testIx mainIx at hi; omega
    have hX : A0*(1+(i:ℝ)) ≤ x := by
      have hE : 20*A0*(ell j) ≤ x := by
        unfold x H slow; push_cast; simpa using he
      have hx2 : (i:ℝ)+1 ≤ 20*ell j := by exact_mod_cast hI
      nlinarith
    unfold kappa
    change A0*d/x*(1+i) ≤ d
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hx').mpr
    exact le_trans (le_of_eq (by ring : A0*d*((1:ℝ)+i)=d*(A0*(1+i))))
      ((mul_le_mul_of_nonneg_left hX hd.le).trans (le_of_eq rfl))
  · change 100 ≤ A0*d/x; apply (le_div_iff₀ hx').mpr
    change _ ≤ d at hh
    change 100*x^2 ≤ d at hh
    nlinarith

lemma stiff_budget (C : ℝ) (hC : 1 ≤ C) :
    ∀ᶠ j : ℕ in atTop, C*H j*(plateErr j + 1000*H j)+2000 ≤ height j/H j^4 := by
  filter_upwards [h_large (2*C),hpoly (10000*C) 6] with j h h'
  let d := height j; let a := H j
  have ha : 2*C ≤ a := h
  have Ha : 1 ≤ a := H_ge _
  have ha' : 0 < a := H_pos _
  have hd : 0 < d := d_pos _
  change 10000*C*a^6 ≤ d at h'
  change C*a*(d/a^400+1000*a)+2000 ≤ d/a^4
  apply (le_div_iff₀ (pow_pos ha' _)).mpr
  have he : a^6 ≤ a^400 := pow_le_pow_right₀ Ha (by omega)
  have he1 : C*a*(d/a^400)*a^4 ≤ d/2 := by
    calc
      _ ≤ (a/2)*a*(d/a^6)*a^4 := by gcongr; linarith
      _ = _ := by field_simp
  have he2 : C*a*(1000*a)*a^4+2000*a^4 ≤ d/2 := by
    rw [show C*a*(1000*a)*a^4=1000*C*a^6 by ring]
    have hg : a^4 ≤ C*a^6 := le_trans (pow_le_pow_right₀ Ha (by omega))
      (le_mul_of_one_le_left (by positivity) hC)
    linarith
  rw [mul_add,add_mul, add_mul]; linarith

end FourierLLogL.Dyadic.Thermal

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Compress_Phase
attribute [-instance] _root_.OAI.FourierLLogL.circlePeriod_pos
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Function Filter
open scoped BigOperators ComplexConjugate
noncomputable section
namespace OAI

namespace FourierLLogL.Compress
open Real Law
variable {A G Θ I Ω : Type} [Fintype A] [Fintype G] [AddCommGroup G]
    [Fintype Θ] [Fintype I] [DecidableEq I] [Fintype Ω]
set_option linter.unusedSectionVars false

lemma char_sum (χ : AddChar G ℂ) (f : I → G) :
    χ (∑ i, f i) = ∏ i, χ (f i) := by
  classical
  suffices H : ∀ s : Finset I, χ (∑ i ∈ s, f i) = ∏ i ∈ s, χ (f i) from H _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.prod_insert hi,Finset.sum_insert hi,χ.map_add_eq_mul,ih]

end FourierLLogL.Compress

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Thermal_Power
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Moment calculation on the snapped spectrum -/

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic.Thermal
open Law Node Real Period

variable {M l : ℕ} {ι Γ : Type} [Fintype ι] [DecidableEq ι] [Fintype Γ]

lemma ply_unit (hl : l ≤ M) (p : Law (Grid l)) (f : Grid l → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (y) :
    ‖ply hl p f y‖ ≤ 1 := norm_Cx_unit _ _ fun x => by rw [norm_mul,norm_chi,mul_one]; exact hf _

lemma ply_one_zero (hl : l ≤ M) (p : Law (Grid l)) : ply hl p 1 0 = 1 := by
  unfold ply; simp_rw [chi_zero_right, mul_one,Pi.one_apply]
  rw [show (fun _ : Grid l => (1:ℂ)) = fun _ => (↑(1:ℝ):ℂ) by simp, Cx_ofReal,Ex_const]
  rfl

lemma HeatM_bounds (hl : l ≤ M) (A : Form M) (p : Law (Grid l)) (T : ℕ) :
    0 < HeatM hl A p T ∧ HeatM hl A p T ≤ 1 := by
  constructor
  · unfold HeatM Ex
    apply lt_of_lt_of_le (b:=label A 0 * ‖ply hl p 1 0‖^(2*T))
    · rw [ply_one_zero,norm_one,one_pow,mul_one]; exact label_pos _ _
    refine Finset.single_le_sum (f:=fun y => label A y * ‖ply hl p 1 y‖^(2*T))
      (fun i _ => mul_nonneg (label_pos _ _).le (by positivity)) (Finset.mem_univ _)
  · unfold HeatM
    refine le_trans (b:=(label A).Ex fun _ => 1) (Ex_mono _ fun x => ?_) (by rw [Ex_const])
    exact pow_le_one₀ (norm_nonneg _) (ply_unit hl p 1 (fun _ => by simp) _)

lemma heat_exp (hl : l ≤ M) (A : Form M) (p : Law (Grid l)) (T : ℕ) :
    exp (-levelCost hl A p T) = HeatM hl A p T := by
  rw [levelCost,neg_neg, exp_log (HeatM_bounds _ _ _ _).1]

lemma Cx_send (P : Law Γ) (X : Γ → Grid l) (f : Grid l → ℂ) :
    (P.send X).Cx f = P.Cx fun i => f (X i) := by
  unfold Cx
  classical
  simp_rw [send_apply,prob_eq,Complex.ofReal_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (X i),ite_eq_left rfl]
  · intro j _ hj
    rw [ite_eq_right hj.symm, Complex.ofReal_zero,zero_mul]
  simp

lemma pack_ply_expand (T : ℕ) (hl : l ≤ M) (p : Law Γ) (tag : Γ → Grid l)
    (f : Grid l → ℂ) (y : Grid M) :
    let Q : Law (Fin T → Γ) := pack fun _ => p
    let W (X : Fin T → Γ) := ∏ i, f (tag (X i))
    let t := Compress.tot tag (ι:=Fin T)
    ‖ply hl (p.send tag) f y‖^(2*T) = Q.Ex fun X => Q.Ex fun X' =>
        (W X * conj (W X') * chi (raise hl (t X-t X')) y).re := by
  classical
  intro Q W t
  let u := fun x : Grid l => chi (raise hl x) y
  let g := fun x : Γ => f (tag x)*u (tag x)
  have hu (X : Fin T → Γ) :
      ∏ i, g (X i) = W X * u (t X) := by
    unfold g W; rw [Finset.prod_mul_distrib]
    have H (x : Grid l) : u x = raiseChar hl y x := (raiseChar_eq hl _ _).symm
    simp_rw [H, t,Compress.tot,Compress.char_sum]
  have he : ply hl (p.send tag) f y ^ T = Q.Cx fun X => W X * u (t X) := by

    have HX : ply hl (p.send tag) f y = p.Cx g := Cx_send _ _ _
    simp only [HX]
    unfold Q
    simp_rw [← hu, Cx_prod (fun _ : Fin T => p) (fun _ => g)]
    simp
  have hn (X X' : Fin T → Γ) : W X* conj (W X')*chi (raise hl (t X-t X')) y =
      (W X * u (t X)) * conj (W X'*u (t X')) := by
    unfold u; simp_rw [map_sub,map_mul,sub_eq_add_neg,chi_add',chi_neg']
    ring
  rw [mul_comm 2 _,pow_mul,← norm_pow,he,sq_norm_Cx]; simp_rw [hn]

lemma weighted_envelope (T : ℕ) (hl : l ≤ M) (A : Form M) (p : Law (Grid l))
    (f : Grid l → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (W : Grid M → ℝ) (c : ℝ)
    (H : ∀ i, ‖expU (fun y => (W y:ℂ)*chi i y)‖ ≤ c*cred A i) :
    expU (fun y => W y * ‖ply hl p f y‖^(2*T)) ≤ c * HeatM hl A p T := by
  let P := label A
  let Q := pack fun _ : Fin T => p
  let t (X : Fin T → Grid l) := ∑ i, X i
  let v (X X' : Fin T → Grid l) := raise hl (t X-t X')
  let V (X : Fin T → Grid l) := ∏ i, f (X i)
  have hp : p.send (fun x => x) = p := send_id _
  have he (y : Grid M) : ‖ply hl p f y‖^(2*T)= Q.Ex fun X => Q.Ex fun X' =>
      (V X * conj (V X') * chi (v X X') y).re := by
    have hi := pack_ply_expand T hl p (fun x => x) f y
    rw [hp] at hi
    exact hi
  have he' (y : Grid M) : ‖ply hl p 1 y‖^(2*T)= Q.Ex fun X => Q.Ex fun X' =>
      wave (v X X') y := by
    have hi := pack_ply_expand T hl p (fun x => x) 1 y
    simp only [hp, Pi.one_apply,Finset.prod_const_one,map_one,one_mul] at hi
    exact hi
  have hV (X : Fin T → Grid l) : ‖V X‖ ≤ 1 := by
    unfold V; rw [Complex.norm_prod]
    apply le_trans (b:=∏ _i : Fin T, (1:ℝ)) (Finset.prod_le_prod (fun i _ => ?_) (fun i _ => ?_)) (by simp)
    · positivity
    · exact hf _
  let L := Law.uniform (Grid M)
  have hX (X X' : Fin T → Grid l) : L.Ex (fun y => W y * (V X*conj (V X')*chi (v X X') y).re) ≤
      c * P.Ex (wave (v X X')) := by
    let Z := V X * conj (V X')
    let s := v X X'
    change L.Ex (fun y => W y * (Z*chi s y).re) ≤ c*P.Ex (wave s)
    have he : L.Ex (fun y => W y * (Z*chi s y).re) = (Z * expU (fun y => (W y:ℂ)*chi s y)).re := by
      rw [expU_cx,← Cx_lmul,re_Cx]
      refine congrArg _ (funext fun y => ?_); rw [mul_left_comm,Complex.re_ofReal_mul]
    rw [he, show P.Ex (wave s)=cred A s from (cred_ex _ _).symm]
    apply le_trans (le_abs_self _)
    apply le_trans (Complex.abs_re_le_norm _)
    rw [norm_mul]
    have hZ : ‖Z‖ ≤ 1 := by
      unfold Z; rw [norm_mul,Complex.norm_conj]
      calc
        ‖V X‖ * ‖V X'‖ ≤ 1 * ‖V X'‖ :=
          mul_le_mul_of_nonneg_right (hV X) (norm_nonneg _)
        _ ≤ 1 := by simpa using hV X'
    exact (mul_le_of_le_one_left (norm_nonneg _) hZ).trans (H s)
  unfold HeatM
  simp_rw [he,he',expU_ex]

  simp_rw [← Ex_lmul Q, Ex_swap (label A) Q,Ex_swap (uniform (Grid M)) Q]
  simp_rw [← Ex_lmul Q]
  exact Q.Ex_mono fun X => Q.Ex_mono fun X' => hX X X'

end FourierLLogL.Dyadic.Thermal

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Thermal_Shrink
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Iterated spectral compression -/
open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic.Thermal
open Law Node Real Period Compress.Params

variable {M l : ℕ}
open scoped Classical

lemma averageCost_pos (hl : l ≤ M) (p : Law (Grid l)) (x : Grid l) :
    0 ≤ averageCost hl p x := fun _ => prob_nonneg _ _

lemma average_form (hl : l ≤ M) (p : Law (Grid l)) (x : Grid l) (t : Grid M) :
    form (averageCost hl p x) t = p.Ex (fun y => cost (raise hl (y-x)) t) := by
  simp_rw [form,averageCost,prob,← Ex_mul,← Ex_finset_sum]
  congr 1; funext i
  simp only [ite_mul, one_mul,zero_mul]
  simp

end FourierLLogL.Dyadic.Thermal

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Dyadic_Span
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Signed combination spans and Fourier support -/
open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic
open Law Period Real
variable {M : ℕ}

lemma enclosed_zero (s : Finset (Grid M)) (n : ℕ) : enclosed s n 0 :=
  ⟨fun _ => 0,by simp,by simp⟩

lemma enclosed_mem (s : Finset (Grid M)) {x : Grid M} (hx : x∈s) : enclosed s 1 x := by
  refine ⟨fun i => if i=x then 1 else 0,fun i hi => ?_,?_⟩
  · dsimp only; split_ifs <;> norm_num
  simp [ite_smul,hx]

lemma enclosed_neg {s : Finset (Grid M)} {n : ℕ} {x : Grid M} (h : enclosed s n x) :
    enclosed s n (-x) := by
  obtain ⟨f,hf,rfl⟩ := h
  refine ⟨fun i => -f i,fun i hi => ?_,?_⟩
  · simpa only [abs_neg] using hf i hi
  simp

lemma enclosed_insert {s : Finset (Grid M)} {i x : Grid M} (hi : i ∉ s)
    {n : ℕ} (h : enclosed s n x) (j : ℤ) (hj : |j| ≤ n) :
    enclosed (insert i s) n (x+j•i) := by
  obtain ⟨f,hf,rfl⟩ := h
  refine ⟨fun k => if k=i then j else f k,?_,?_⟩
  · intro k hk
    dsimp only
    split_ifs with h
    · exact hj
    · exact hf _ ((Finset.mem_insert.mp hk).resolve_left h)
  · rw [Finset.sum_insert hi]; dsimp only; rw [ite_eq_left rfl,add_comm _ (j • i)]
    congr 1
    exact Finset.sum_congr rfl fun k hk => by rw [ite_eq_right (by intro he; exact hi (he ▸ hk))]

open scoped Classical

lemma spanned_one (s : Finset (Grid M)) : spanned s 1 := by
  intro i hi
  have hn : i≠0 := fun he => hi (he ▸ enclosed_zero s 1)
  change fc (fun x => 1) i = 0
  rw [← funext chi_zero_left,fc_chi,ite_eq_right hn.symm]

private lemma fc_real_step (f : Grid M → ℂ) (c : ℂ) (s i : Grid M) :
    fc (fun x => f x * (↑((c*chi s x).re):ℂ)) i =
      2⁻¹*(c*fc f (i-s)+conj c*fc f (i+s)) := by
  have he (x : Grid M) :
    f x * (↑((c*chi s x).re):ℂ) = 2⁻¹ *
      (c*(f x*chi s x) + (conj c)*(f x * chi (-s) x)) := by
    rw [Complex.re_eq_add_conj,map_mul,chi_neg']
    ring
  simp_rw [he]; rw [fc_lmul,fc_add, fc_lmul,fc_lmul, fc_mul_chi,fc_mul_chi]
  rw [sub_neg_eq_add]

lemma expand_one_step (f : Grid M → ℂ) (c : ℂ) (s i : Grid M) :
    fc (fun x => f x * (1 + (↑((c*chi s x).re):ℂ))) i =
      fc f i + 2⁻¹*(c*fc f (i-s)+conj c*fc f (i+s)) := by
  simp_rw [mul_add,mul_one,fc_add,fc_real_step]
  ring

end FourierLLogL.Dyadic

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Thermal_Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite input pieces and spectra, using counting measure for the observation coordinate -/

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate Real
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic
open Law Node Period Real
namespace Node
variable {M : ℕ}
lemma child_ok (p : Node) (h : p.valid) (hv : p.lev < M) (b) :
    ok (p.child b) M := by cases b <;> exact ⟨by first | exact p.valid_L.mpr h | exact p.valid_R.mpr h,hv⟩
lemma child_len (p : Node) (b : Bool) : (p.child b).len=p.len/2 := by
  cases b; exact p.len_L; exact p.len_R
lemma child_below (p : Node) (b : Bool) : (p.child b).below p := by
  cases b; exact p.below_left; exact p.below_right
end Node

namespace Thermal
variable {M : ℕ}
open scoped Classical

lemma channel_apply (A : Form M) (x z : Grid M) :
    channel A x z = label A (z-x) := by
  rw [channel,send_apply,prob_eq]
  simp_rw [add_comm x, ← eq_sub_iff_add_eq]
  simp

lemma ch_K (A : Form M) (x z : Grid M) :
    channel A x z = side M * K A (z-x) := by rw [channel_apply,label_apply]

lemma ch_pos (A : Form M) (x z : Grid M) : 0 < channel A x z := by rw [channel_apply]; exact label_pos _ _

lemma ch_ex (A : Form M) (f : Grid M → ℝ) (x : Grid M) :
    (channel A x).Ex f = (label A).Ex fun z => f (x+z) := Ex_send _ _ _

lemma ch_noise (A : Form M) (f : Grid M → ℝ) (x : Grid M) :
    (channel A x).Ex (fun z => f (z-x)) = (label A).Ex f := by
  rw [ch_ex]; simp

lemma wt_nonneg (p : Node) {a : Grid M → ℝ} (ha : 0 ≤ a) {α : ℝ} (hα : 0 ≤ α) (y) :
    0 ≤ wt p a α y := div_nonneg (mul_nonneg ((p.dice M).nonneg y) (ha y)) hα

lemma wt_total (p : Node) (hp : p.ok M) (a : Grid M → ℝ) (α : ℝ) :
    ∑ y, wt p a α y = p.avg a / α := by simp_rw [wt, ← Finset.sum_div, avg_ex hp,Ex]

lemma make_piece (p : Node) (hp : p.ok M) {a : Grid M → ℝ} (ha : 0 ≤ a) (hm : 0 < p.avg a) :
    ∃ P : Law (Grid M), PieceLaw p a P := by
  refine ⟨⟨wt p a (p.avg a),wt_nonneg p ha hm.le,by rw [wt_total _ hp,div_self hm.ne']⟩,fun i => rfl⟩

lemma piece_support {p : Node} (hp : p.ok M) {a : Grid M → ℝ}
    {P : Law (Grid M)} (h : PieceLaw p a P) (x : Grid M) (hx : 0 < P x) :
    x ∈ p.block M := by
  by_contra hh; rw [h,wt,dice_apply hp,ite_eq_right hh,zero_mul,zero_div] at hx
  exact lt_irrefl _ hx

lemma wt_half {p : Node} (h : p.valid) (hp : p.lev < M) (a : Grid M → ℝ) (α : ℝ)
    (x : Grid M) (b : Bool) :
    wt (p.child b) a α x = if x ∈ (p.child b).block M then 2*wt p a α x else 0 := by
  rw [wt,dice_apply (child_ok p h hp b)]
  split_ifs with hh
  · rw [wt,dice_apply ⟨h,hp.le⟩,ite_eq_left (block_of_below (child_below _ _) _ hh),child_len]
    field_simp
  simp

lemma density_nonneg (p : Node) {a : Grid M → ℝ} (ha : 0 ≤ a) {α : ℝ} (hα : 0 ≤ α)
    (A : Form M) (y z : Grid M) : 0 ≤ omegaObs p a α A y z :=
  mul_nonneg (wt_nonneg p ha hα _) ((channel A y).nonneg z)

lemma mass_nonneg (p : Node) {a : Grid M → ℝ} (ha : 0 ≤ a) {α : ℝ} (hα : 0 ≤ α)
    (A : Form M) (z : Grid M) : 0 ≤ Mz p a α A z :=
  Finset.sum_nonneg fun _ _ => density_nonneg _ ha hα _ _ _

lemma fz_norm (p : Node) {a : Grid M → ℝ} (ha : 0 ≤ a) {α : ℝ} (hα : 0 ≤ α)
    (A : Form M) (u z : Grid M) : ‖fz p a α A u z‖ ≤ Mz p a α A z := by
  apply le_trans (norm_sum_le _ _)
  simp_rw [norm_mul, Complex.norm_real,norm_chi,mul_one, Real.norm_eq_abs,
    abs_of_nonneg (density_nonneg _ ha hα _ _ _)]
  exact le_rfl

lemma energyZ_le (p : Node) {a : Grid M → ℝ} (ha : 0 ≤ a) {α : ℝ} (hα : 0 ≤ α)
    (A : Form M) (u : Grid M) : energyZ p a α A u ≤ ∑ z, ‖fz p a α A u z‖ := by
  apply Finset.sum_le_sum; intro z _
  have hi := fz_norm p ha hα A u z
  rcases eq_or_lt_of_le (mass_nonneg _ ha hα _ z) with H | H
  · rw [← H,div_zero]; exact norm_nonneg _
  · refine (div_le_iff₀ H).mpr ?_
    nlinarith [norm_nonneg (fz p a α A u z)]


lemma polar_identity (z : ℂ) : (polar z * z).re = ‖z‖ := by
  by_cases hz : z=0
  · subst z; simp
  · unfold polar
    rw [mul_assoc,mul_comm (conj z),Complex.mul_conj,← Complex.sq_norm,← Complex.ofReal_mul,
       Complex.ofReal_re]
    have hN : ‖z‖≠0 := norm_ne_zero_iff.mpr hz
    field_simp

lemma polar_unit (z : ℂ) : ‖polar z‖ ≤ 1 := by
  by_cases hz : z=0
  · subst z; simp [polar]
  rw [polar,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    Complex.norm_conj, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]

end Thermal
end FourierLLogL.Dyadic

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Thermal_Bias
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Extracting the biased spectrum -/
open Function Set Filter
open scoped Topology BigOperators ComplexConjugate Real
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic.Thermal
open Law Node Period Real Compress.Params

variable {M l : ℕ}
open scoped Classical

lemma mem_ball (A : Form M) (r : ℝ) (x : Grid M) : x ∈ ball A r ↔ delta A x ≤ r := by simp [ball]

end FourierLLogL.Dyadic.Thermal

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Thermal_Side
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Accounting for the side label -/
open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic.Thermal
open Law Node Real Period

variable {M l : ℕ}

lemma cert_S_energy {n : ℕ} {p : Node} {h err : ℝ} {A : Form M} (H : Certified h err n p A) :
    (label A).Ex (form (place p M)) ≤ 100 := by
  rcases H.prev with ⟨he,_⟩ | he
  · subst p
    refine le_trans (b:=(label A).Ex (fun _ => 2)) (Ex_mono _ fun x => ?_)
      (by rw [Ex_const]; norm_num)
    rw [place, invlen_top, form_S]; simp [(cost_bounds 1 x).2]
  exact S_energy _ p.invlen_ge (loc_scale H.fits.2) A he

lemma local_channel_energy {n : ℕ} {p : Node} {h err : ℝ} {A : Form M}
    (H : Certified h err n p A) (x : Grid M) (hx : x ∈ p.block M) :
    (channel A x).Ex (fun z => form (place p M) (z-start p M)) ≤ 264 := by
  let P := label A
  let B := place p M
  let t := start p M
  rw [ch_ex]
  change P.Ex (fun z => form B (x+z-t)) ≤ _
  calc
    _ ≤ P.Ex (fun z => 2*(form B z+form B (x-t))) := Ex_mono _ fun z => by
      rw [show x+z-t=z+(x-t) by ring]
      exact form_triangle (place_valid _ _) _ _
    _ ≤ _ := by
      rw [Ex_lmul,Ex_add (g:=fun _ => form B (x-t)),Ex_const]
      have hh : P.Ex (form B) ≤ 100 := cert_S_energy H
      have he : form B (x-t) ≤ 32 := place_internal hx (start_mem H.fits.1 H.fits.2)
      linarith

/-- Absolute information cap wrt a fixed comparison law on z. -/
lemma side_entropy {n : ℕ} {p : Node} {h err : ℝ} {A : Form M}
    (H : Certified h err n p A) (x : Grid M) (hx : x ∈ p.block M) :
    (channel A x).Ex (fun z => log (channel A x z) -
      log (channel (place p M) (p.start M) z)) ≤ F A-log p.invlen+300 := by
  let B := place p M
  let t := start p M
  let P := channel A x
  refine le_trans (b:=P.Ex (fun z => F A-F B+form B (z-t))) (Ex_mono _ fun z => ?_) ?_
  · change log (channel A x z) - log (channel B t z) ≤ _
    rw [ch_K,ch_K, log_mul (side_pos _).ne' (K_pos _ _).ne',
      log_mul (side_pos _).ne' (K_pos _ _).ne', K_eq, K_eq,log_exp,log_exp]
    linarith [form_nonneg H.nonneg (z-x)]
  · rw [Ex_add,Ex_const]
    have he := local_channel_energy H x hx
    have hi : log p.invlen-12 ≤ F B :=
      F_S_lower _ p.invlen_pos (loc_scale H.fits.2)
    unfold P B t at *; linarith

open scoped Classical

end FourierLLogL.Dyadic.Thermal

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Thermal_Product
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Side-labeled greedy logarithmic sumset bound -/

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic.Thermal
open Law Node Real Period

variable {M l : ℕ}
open scoped Classical

lemma log_shift_bound (s : ℝ) (h : |s| ≤ 1/2) : s-2*s^2 ≤ log (1+s) := by
  obtain ⟨hx,hx'⟩ := abs_le.mp h
  have hh : 0 < 1+s := by linarith
  have H := Real.log_le_sub_one_of_pos (inv_pos.mpr hh)
  rw [Real.log_inv] at H
  apply le_trans (b:= -( (1+s)⁻¹-1))
  · apply le_of_mul_le_mul_right _ hh
    rw [neg_mul,sub_mul,sub_mul,inv_mul_cancel₀ hh.ne',one_mul]
    nlinarith [mul_nonneg (by linarith : 0 ≤ (2*s+1)) (sq_nonneg s)]
  linarith

end FourierLLogL.Dyadic.Thermal

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Thermal_Tilted
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Bounding a characteristic-function power -/
open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic.Thermal
open Law Node Real Period

variable {M l : ℕ}
open scoped Classical

lemma prob_translate (v : Grid M → Prop) (t : Grid M) :
    (uniform _).prob (fun z => v (z-t)) = (uniform _).prob v := by
  unfold prob
  simp_rw [← expU_ex, show ∀ z, z-t = -t+z from fun z => by ring]
  rw [expU_translate (fun z => if v z then (1:ℝ) else 0)]

end FourierLLogL.Dyadic.Thermal

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Thermal_Obtain
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Obtaining the compressed set with available volume -/
open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic.Thermal
open Law Node Real Period Compress.Params

variable {M l : ℕ}
open scoped Classical

lemma reserve_ge {C : ℝ} (h : 1 ≤ C) : 1 ≤ reserve C := by unfold reserve; linarith
lemma code_ge {C : ℝ} (h : 1 ≤ C) : 1 ≤ codeWeight C := by unfold codeWeight reserve; linarith

end FourierLLogL.Dyadic.Thermal

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Thermal_Packing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Gap of a metric ball -/
open Function Set Filter
open scoped Topology BigOperators ComplexConjugate Pointwise
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic.Thermal
open Law Node Real Period

variable {M l : ℕ}
open scoped Classical

lemma ball_pos (A : Form M) {r : ℝ} (hr : 0 ≤ r) : (0:ℝ) < (ball A r).card := by
  exact_mod_cast Finset.card_pos.mpr ⟨0,(mem_ball A r 0).mpr (by rw [delta_zero]; exact hr)⟩

lemma gap_zero {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    gap (0:Form M) r = 0 := by
  have H : ball (0:Form M) r = {0} := by
    ext x; simp only [mem_ball,Finset.mem_singleton]
    constructor
    · intro hx
      by_contra hh
      have HE := delta_sq (0:Form M) x
      have HQ : q (0:Form M) x = 0 := by
        unfold q fc
        simp_rw [boltz,form_zero,neg_zero,exp_zero,Complex.ofReal_one,one_mul,expU_chi]
        simp [hh]
      rw [cred,HQ,zero_div] at HE
      have h1 : 0 ≤ delta (0:Form M) x := sqrt_nonneg _
      nlinarith
    · rintro rfl; rw [delta_zero]; exact hr
  simp [gap,F_zero,H]

lemma half_q_ball (A : Form M) (x : Grid M) (h : delta A x ≤ 1) :
    q A 0 /2 ≤ q A x := by
  have hi : (1/2:ℝ) ≤ cred A x := by
    have hx : 0 ≤ delta A x := sqrt_nonneg _
    nlinarith [delta_sq A x]
  nth_rw 2 [q_express]
  rw [F_origin]
  nlinarith [q_origin_pos A]

lemma gap_lower {A : Form M} (hA : 0 ≤ A) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    -2 ≤ gap A r := by
  let s := ball A r
  have hi : s.card * q A 0 /2 ≤ 1 := calc
    _ = ∑ _u∈s, q A 0 /2 := by simp <;> ring
    _ ≤ ∑ u∈s, q A u := Finset.sum_le_sum fun i hi => half_q_ball A i (((mem_ball _ _ _).mp hi).trans hr')
    _ ≤ ∑ u : Grid M, q A u := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun _ _ _ => q_nonneg hA _)
    _ = 1 := q_total _
  have hp : 0 < (s.card:ℝ) := ball_pos _ hr
  have hh := Real.log_le_log (mul_pos hp (q_origin_pos A)) (y:=2) (by linarith)
  rw [log_mul hp.ne' (q_origin_pos A).ne'] at hh
  change -2 ≤ -log (q A 0)-log (s.card:ℝ)
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

lemma rad_diff {r : ℝ} {x y : Grid M} (hx : x∈arc M r) (hy : y∈arc M r) :
    rad (x-y) ≤ 2*r := by
  rw [sub_eq_add_neg]; apply le_trans (rad_add _ _)
  rw [rad_even]
  linarith [(mem_arc _ _).mp hx,(mem_arc _ _).mp hy]

end FourierLLogL.Dyadic.Thermal

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Thermal_Stretch
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The packing consequence for weighted update choices -/
open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic.Thermal
open Law Node Real Period Compress.Params

variable {M l : ℕ}
open scoped Classical

lemma spacing (C : ℝ) (hC : 1 ≤ C) :
    ∀ᶠ j : ℕ in atTop,
      let η := stepRad C j
      0 < sig j ∧ sig j ≤ 1/4 ∧ 4*sig j ≤ η ∧
        0 < sepRad j ∧ sepRad j ≤ 1 ∧
        4*(400*reserve C/H j^200) ≤ (η/2)^2 ∧
        200-log (sig j) ≤ height j/H j^2 := by
  filter_upwards [h_large (10^8*reserve C),hpoly 1000 3] with j h h'
  intro eta; let a := H j; let s := sig j; let r := sepRad j; let D := reserve C
  have hp : 0 < a := H_pos j; have hh : 1 ≤ a := H_ge j
  have hD : 1 ≤ D := reserve_ge hC
  change 10^8*D ≤ a at h
  have he : s=1/a^40 := rfl
  have hr : r=1/a^30 := rfl
  have hi : eta=1/(10*C*a^31) := by
    unfold eta stepRad; change (1/a^30)/(10*C*a) = _
    ring
  have hC' : 0 < C := by linarith
  have hl : C ≤ D := by unfold D reserve; linarith
  have hx : 100*C ≤ a := by nlinarith
  have h_a (n : ℕ) (ht : 1 ≤ n) : a ≤ a^n := by
    simpa using pow_le_pow_right₀ hh ht
  change 0 < s ∧ s ≤ 1/4 ∧ 4*s ≤ eta ∧
    0 < r ∧ r ≤ 1 ∧ 4*(400*D/a^200) ≤ (eta/2)^2 ∧ 200-log s ≤ _/a^2
  rw [he, hr,hi]
  refine ⟨by positivity, ?_, ?_,by positivity,div_le_self (by norm_num) (one_le_pow₀ hh), ?_, ?_⟩
  · apply one_div_le_one_div_of_le (by norm_num) _
    linarith [h_a 40 (by omega)]
  · have ht : 40*C ≤ a^9 := by linarith [h_a 9 (by omega)]
    rw [show a^40=a^9*a^31 by ring]
    rw [← mul_div_assoc,mul_one]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have hh := mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ a^31)
    nlinarith
  · have ht : 10000*D ≤ a := by linarith
    have hZ : 640000*C^2*D ≤ a^138 := by
      apply le_trans (b:=a^3) _ (pow_le_pow_right₀ hh (by omega))
      calc
        _ ≤ 640000*(a/100)^2*(a/10000) := by gcongr <;> linarith
        _ ≤ _ := by nlinarith [show 0 ≤ a^3 by positivity]
    rw [show a^200 = a^138*(a^31)^2 by ring]
    field_simp
    nlinarith
  rw [log_div (by norm_num) (by positivity),log_one,log_pow]
  apply (le_div_iff₀ (by positivity : 0 < a^2)).mpr
  have he := log_le_sub_one_of_pos hp
  change 1000*a^3 ≤ _ at h'
  push_cast
  nlinarith

lemma r_steps {C : ℝ} (hC : 1 ≤ C) (j n : ℕ) (h : (n:ℝ) ≤ C*H j) :
    0 ≤ track C j n ∧ track C j n ≤ sepRad j / 2 := by
  have hp : 0 < H j := H_pos j
  have he : 0 ≤ sepRad j := by change 0 ≤ 1/H j^30; positivity
  have hC' : 0 < C := by linarith
  unfold track stepRad
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ sepRad j/4 + (C*H j)*(sepRad j/(10*C*H j)) := by gcongr
    _ = sepRad j/4 + sepRad j/10 := by field_simp
    _ ≤ _ := by linarith

end FourierLLogL.Dyadic.Thermal

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Thermal_Update
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Update records and validity -/

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic.Thermal
open Law Node Real Period Compress.Params

variable {M l j : ℕ}
open scoped Classical

variable {p : Node}

lemma paid_tighten (C : ℝ) (hC : 1 ≤ C) :
    ∀ᶠ j : ℕ in atTop, ∀ M : ℕ, ∀ p : Node, ∀ A : Form M, Press C j p A →
        F (tilde (H j) A p)-F (A+place p M) ≤ height j/H j^4 := by
  filter_upwards [stiff_budget C hC] with j hh M p A H1
  obtain ⟨hq,n,q,hp,hG,hN,hF⟩ := H1
  have hp' := H_ge j
  have hd := d_pos j
  have ht : 0 ≤ plateErr j := by unfold plateErr; apply div_nonneg hd.le; exact pow_nonneg (H_pos j).le _
  apply (tilde_tight hG hp' hq).trans
  apply le_trans _ hh; gcongr

end FourierLLogL.Dyadic.Thermal

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Procedure_Capital
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # Deterministic budget state and caps -/
open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic.Procedure
open Law Node Real Period Compress.Params Thermal

lemma cap_ok : 1 ≤ capA := by norm_num [capA]

variable {M j : ℕ}

namespace Fund

lemma track_add (j n : ℕ) :
    track capA j (n+1)=track capA j n+ stepRad capA j := by simp only [track]; push_cast <;> ring

lemma envelope_scale :
    ∀ᶠ j : ℕ in atTop, sepRad j ≤ 1 ∧ fuel j > 0 ∧ 1 ≤ height j ∧ 1 ≤ height j/(H j)^2 := by
  filter_upwards [spacing capA cap_ok,hpoly 1 2] with j hj hh
  have hx := H_pos j; have hd := d_pos j
  refine ⟨hj.2.2.2.2.1,mul_pos eps_pos (div_pos hd hx),one_le_pow₀ (by norm_num),?_⟩
  exact (le_div_iff₀ (by positivity)).mpr hh

lemma fund_est :
    ∀ᶠ j : ℕ in atTop, ∀ M : ℕ, (initial M).Ok root j ∧
      ∀ c : Fund M, ∀ p, Ok c p j →
        c.spend ≤ 2*(c.bank+1) ∧
        (¬ breached j c → p.ok M → Press capA j p c.mood ∧
           c.uses+1 ≤ capA*H j ∧
           ∀ (u : Update j M p) P, u.Good capA c.mood P →
             Ok (c.advance p u) p j) := by
  filter_upwards [envelope_scale,hpoly (3000*capA) 1,kappa_scales (codeWeight capA) (code_ge cap_ok)] with j hj h ht M
  have hr := hj.1
  have hp := H_ge j
  let a := H j; let d := height j
  have hD : 1 ≤ d := hj.2.2.1
  have ha : 1 ≤ a := hp; have ha' : 0 < a := H_pos _
  constructor
  · refine ⟨below_refl _,certified_start M,?_,by simp [initial],?_,?_,?_,?_⟩
    · simp only [initial,Nat.cast_zero] <;> linarith [show (1:ℝ) ≤ capA*H j from one_le_mul_of_one_le_of_one_le cap_ok hp]
    · change 0 ≤ _; have := reserve_ge cap_ok; have := d_pos j; positivity
    · simp [initial]
    · simp [initial, invlen_top,F_zero]
    have he := r_steps cap_ok j 0 (show ((0:ℕ):ℝ) ≤ _ by
      push_cast; have := one_le_mul_of_one_le_of_one_le cap_ok hp; linarith)
    dsimp [initial]
    rw [gap_zero he.1 (by have := he.2; linarith)]
    simp
  intro c p hh
  have hA := hh.effects.nonneg
  have HX := r_steps cap_ok _ _ hh.under
  have Hx := hh.verified
  have hy := gap_lower hA HX.1 (by linarith [HX.2])
  have hnp := hh.nonneg
  have hz : c.spend ≤ 2*(c.bank+1) := by linarith [hnp.1]
  refine ⟨hz,?_⟩
  intro hd he
  rw [breached] at hd
  have HH : c.spend ≤ 2002*d := by change ¬1000*d<_ at hd; linarith
  have ht' := hh.floor_ok
  have hI : c.uses+1 ≤ capA*H j := by
    have hk : (c.uses:ℝ) ≤ 20020000*a := by
      have HL := ht'.trans HH
      unfold fuel eps at HL; change (c.uses:ℝ)*(1/10000*(d/a)) ≤ _ at HL
      apply le_of_mul_le_mul_left _ (show 0 < d by linarith)
      field_simp at HL <;> nlinarith
    unfold capA; nlinarith [show H j=a from rfl]
  refine ⟨⟨he,c.uses,c.anchor,hh.domain,hh.effects,hh.under,?_⟩,hI,?_⟩
  · have ht : 3000*c.uses ≤ d := by
      have h1 := hh.under
      change _*H j^1 ≤ d at h; rw [pow_one] at h
      change 3000*(c.uses:ℝ) ≤ d
      linarith
    change _ ≤ _+capA*d
    have hL := hh.relative
    unfold capA; nlinarith
  intro u P hu
  let v := c.advance p u
  have hK := certified_add hh.effects hp he hu.positive hu.plate
  have hR : Ok v p j := by
    have hf : fuel j ≤ u.credit := by
      apply le_trans _ hu.duration
      apply mul_le_mul_of_nonneg_left _ eps_pos.le
      apply le_trans _ (ht _ hu.ix_ok).2.2.1
      apply div_le_div_of_nonneg_right _ (H_pos _).le
      exact le_mul_of_one_le_left (d_pos j).le (code_ge cap_ok)
    have hc : 0 ≤ u.credit := hj.2.1.le.trans hf
    have hJ := hu.gap_est _ HX.1 HX.2
    refine ⟨below_refl _,hK,?_,?_,?_,?_,?_,?_⟩
    · unfold v advance; dsimp; push_cast; exact hI
    · dsimp only [v,advance]
      have he : 0 ≤ u.bill ∧ u.bill ≤ u.credit := by unfold Update.bill; split <;> simp [hc]
      constructor
      exact add_nonneg hnp.1 he.1
      exact add_le_add hnp.2 he.2
    · change c.bank+u.bill ≤ _
      unfold Update.bill; split
      · have hg := hu.reserves.2; linarith [hh.solvent]
      simp only [add_zero, hh.solvent]
    · change ((c.uses+1:ℕ):ℝ) * _ ≤ c.spend + u.credit
      push_cast <;> linarith
    · change F (u.next c.mood) ≤ _
      dsimp only [v,advance]
      push_cast
      have HZ := space_increment hh.effects hh.domain he
      linarith [hu.cost,hh.relative]
    · change gap (u.next c.mood) (track capA j (c.uses+1)) ≤ _
      rw [track_add]
      change gap _ _ ≤ 402*(c.bank+u.bill)-5000*((c.spend+u.credit)-(c.bank+u.bill))
      unfold Update.bill
      by_cases hh : u.regular = true
      · rw [ite_eq_left hh] at *
        linarith
      rw [ite_eq_right hh] at *
      have ht := hu.cheap (by simpa using hh)
      unfold eps at ht
      linarith
  exact hR
end Fund

end FourierLLogL.Dyadic.Procedure

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Procedure_Play
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The finite spatial and spectral play -/

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section

namespace OAI

namespace FourierLLogL.Dyadic.Procedure
open Law Node Real Period Compress.Params Thermal Fund
open scoped Classical
variable {M J j : ℕ}

namespace Scene

variable {f : Grid M → ℝ} {s : Scene M}

lemma actor_def (hp : s.here.ok M) (hv : 0 ≤ s.wage) (he : 0 < s.mass) :
    PieceLaw s.here s.wage s.actor := by
  unfold actor; split
  · exact Classical.choose_spec _
  · rename_i hh
    exact (hh (make_piece _ hp hv he)).elim

lemma Safe.mass_lower (hh : s.Safe j J f) : 0 ≤ s.mass :=
  avg_nonneg _ (fun x _ => hh.positive x)
lemma Safe.mass_upper (hh : s.Safe j J f) :
    s.mass ≤ s.here.avg f := by
  unfold mass; rw [avg_ex hh.within,avg_ex hh.within]; exact Ex_mono _ hh.sub
lemma Safe.budget (hh : s.Safe j J f) : s.mass ≤ 2*cutoff j :=
    hh.mass_upper.trans hh.cut

end Scene

open Scene

namespace Play
variable {s : Scene M}

variable {t : Play j M s} {f : Grid M → ℝ}
lemma first (h : t.Follows J f) : s.Safe j J f := by
  cases t <;> exact h.1

end Play
end FourierLLogL.Dyadic.Procedure

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Procedure_Tree
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section

namespace OAI

namespace FourierLLogL.Dyadic.Procedure
open Law Node Real Period Compress.Params Thermal Fund Scene

variable {M J j : ℕ} {s : Scene M}
open scoped Classical

lemma lose_eq (u : Update j M s.here) (x : Grid M) :
    (lose s u).wage x = if u.take s.fund.mood x then 0 else s.wage x := by
  by_cases H : u.take s.fund.mood x <;> simp [lose,Set.indicator,H]
lemma win_eq (u : Update j M s.here) (x : Grid M) :
    (win s u).wage x = if u.take s.fund.mood x then s.wage x else 0 := by
  by_cases H : u.take s.fund.mood x <;> simp [win,Set.indicator,H]

lemma split_pos (u : Update j M s.here) (h : 0 ≤ s.wage) :
    (0 ≤ (lose s u).wage ∧ (lose s u).wage ≤ s.wage) ∧
      (0 ≤ (win s u).wage ∧ (win s u).wage ≤ s.wage) := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  all_goals
    intro i
    dsimp only [Pi.zero_apply]
    first | rw [lose_eq] | rw [win_eq]
    split_ifs <;> first | exact h i | exact le_rfl

end FourierLLogL.Dyadic.Procedure

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Procedure_Fork
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic.Procedure
open Law Node Real Period Compress.Params Thermal Fund Scene

variable {M J j : ℕ} {s : Scene M}
open scoped Classical

namespace Scene

lemma mass_actor {s : Scene M} (hp : s.here.ok M) (hh : 0 ≤ s.wage) (x : Grid M) :
    s.mass * s.actor x = s.here.dice M x * s.wage x := by
  rcases eq_or_lt_of_le (avg_nonneg s.here (fun x _ => hh x)) with h|h
  · change 0=s.mass at h; rw [← h,zero_mul]
    unfold mass at h
    rw [avg_ex hp,Ex] at h
    have H (x) : 0 ≤ s.here.dice M x*s.wage x := mul_nonneg ((s.here.dice M).nonneg _) (hh _)
    exact (H x).antisymm (le_trans (Finset.single_le_sum (fun i _ => H i) (Finset.mem_univ _)) h.ge)
  · rw [actor_def hp hh h x,wt]; unfold mass; field_simp

lemma actor_weight {s : Scene M} (hp : s.here.ok M) (hh : 0 ≤ s.wage) (x : Grid M) :
    s.weight * s.actor x = side M * s.insideW x := by
  rw [weight,mul_assoc,mass_actor hp hh,dice_apply hp,insideW]; split_ifs
  · field_simp [s.here.len_pos.ne']
  ring

lemma weight_pos {s : Scene M} : 0 < s.weight ↔ 0 < s.mass :=
  mul_pos_iff_of_pos_left s.here.len_pos

end Scene

namespace Fork

lemma step_true {s : Scene M} (hp : s.here.valid) (he : s.here.lev < M) (hh : 0 ≤ s.wage)
    (hm : 0 < s.mass) : (step s).TrueLaw := by
  constructor
  · exact weight_pos.mpr hm
  intro b x
  have h1 := child_ok s.here hp he b
  have h2 : s.here.ok M := ⟨hp,he.le⟩
  change (s.smaller b).weight * (s.smaller b).actor x =
    if decide (x ∈ s.here.R.block M)=b then _ else 0
  rw [actor_weight (s:=s.smaller b) h1 hh, show (step s).src=s from rfl, actor_weight h2 hh]
  unfold insideW
  change (side M * if x∈(s.here.child b).block M then s.wage x else 0) =
    if decide (x ∈ s.here.R.block M) = b then _ else _
  rw [block_union s.here]
  have heq : x∈s.here.L.block M → x∈s.here.R.block M → False := fun ha hb => Set.disjoint_left.mp (s.here.block_separate M) ha hb
  cases b <;> by_cases H : x∈s.here.L.block M <;> by_cases H' : x∈s.here.R.block M <;>
    simp_all [child]

lemma toss_true {s : Scene M} (u : Update j M s.here)
    (hp : s.here.ok M) (hh : 0 ≤ s.wage) (hm : 0 < s.mass) :
    (toss s u).TrueLaw := by
  constructor
  · exact weight_pos.mpr hm
  intro b x
  have hX := split_pos u hh
  have he :
      (s.win u).weight*(s.win u).actor x = side M*(s.win u).insideW x :=
    actor_weight (s:=s.win u) hp hX.2.1 x
  have he' : (s.lose u).weight*(s.lose u).actor x = side M*(s.lose u).insideW x :=
    actor_weight (s:=s.lose u) hp hX.1.1 x
  cases b <;>
    simp only [toss,Bool.false_eq_true, ↓reduceIte,he,he',actor_weight hp hh]
  all_goals
    by_cases H : u.take s.fund.mood x <;> by_cases H' : x∈s.here.block M <;>
      simp_all [insideW, win,lose]

variable {v : Fork M}

lemma balance (h : v.TrueLaw) (b : Bool) :
    (v.dst b).weight = v.src.weight * v.probs b := by
  rw [probs,send_apply,prob_eq,Finset.mul_sum]
  calc
    _ = ∑ x, (v.dst b).weight * (v.dst b).actor x := by
      rw [← Finset.mul_sum,(v.dst b).actor.total]; simp
    _ = _ := by simp only [h.law, mul_ite,mul_zero]

lemma local_law (h : v.TrueLaw) (b : Bool) (x : Grid M) :
    v.probs b * (v.dst b).actor x = if v.bit x=b then v.src.actor x else 0 := by
  have H := h.law b x; rw [balance h b,mul_assoc] at H
  apply mul_left_cancel₀ h.vertex.ne'
  split_ifs at H ⊢ with hi <;> simpa [hi] using H

lemma expect_bit (h : v.TrueLaw) (f : Bool → Grid M → ℝ) :
    v.probs.Ex (fun b => (v.dst b).actor.Ex (f b)) =
      v.src.actor.Ex fun x => f (v.bit x) x := by
  unfold Ex
  simp_rw [Finset.mul_sum,← mul_assoc,local_law h,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

lemma true_mass (h : v.TrueLaw) {b : Bool} :
    0 < v.probs b ↔ 0 < (v.dst b).mass := by
  rw [← weight_pos,balance h b,mul_pos_iff_of_pos_left h.vertex]

lemma branch_pos (h : v.TrueLaw) {x : Grid M} (hh : 0 < v.src.actor x) :
    0 < v.probs (v.bit x) ∧ 0 < (v.dst (v.bit x)).actor x := by
  have H := local_law h (v.bit x) x
  rw [ite_eq_left rfl] at H
  have He : 0 < v.probs (v.bit x) * (v.dst (v.bit x)).actor x := H.symm ▸ hh
  exact ⟨pos_of_mul_pos_left He ((v.dst _).actor.nonneg _),
    pos_of_mul_pos_right He (v.probs.nonneg _)⟩

lemma step_mass {s : Scene M} (h : (step s).TrueLaw) (b : Bool) :
    (s.smaller b).mass = 2*((step s).probs b)*s.mass := by
  have H := balance h b
  change (s.here.child b).len * (s.smaller b).mass = s.here.len*s.mass* _ at H
  rw [child_len] at H; nlinarith [s.here.len_pos]

lemma toss_mass {s : Scene M} {u : Update j M s.here} (h : (toss s u).TrueLaw) (b : Bool) :
    ((toss s u).dst b).mass = (toss s u).probs b*s.mass := by
  have H := balance h b
  have hh : ((toss s u).dst b).here=s.here := by cases b <;> rfl
  rw [weight,hh,weight] at H
  apply mul_left_cancel₀ s.here.len_pos.ne'
  rw [H]
  dsimp only [toss]
  ring

lemma success_prob {s : Scene M} (u : Update j M s.here) :
    (toss s u).probs true = u.chances s.actor s.fund.mood := by
  unfold probs; rw [send_apply]; simp [toss,Update.chances]

end Fork
end FourierLLogL.Dyadic.Procedure

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Edges_Fringe
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Thin parts of a grid interval -/
open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic.Procedure
open Law Node Real Period Compress.Params Thermal Fund Scene Fork
variable {M J j : ℕ} {s : Scene M}
open scoped Classical

lemma reach_pos (i : ℕ) : 1 ≤ reach i := by unfold reach; omega
lemma gate_pos (main : Bool) (i : ℕ) : 0 < gateWidth main i := by unfold gateWidth; have := side_pos i; split <;> positivity

lemma child_depth (p : Node) (b : Bool) : (p.child b).lev=p.lev+1 := by cases b <;> rfl

lemma extreme_depth (p : Node) (b : Bool) (n : ℕ) :
    (extreme p b n).lev = p.lev+n := by
  induction n with
  | zero => simp [extreme]
  | succ n ih =>
    rw [extreme,child_depth,ih, Nat.add_assoc]

lemma extreme_below (p : Node) (b : Bool) (n : ℕ) : (extreme p b n).below p := by
  induction n with
  | zero => exact below_refl p
  | succ n ih => exact below_trans (child_below _ _) ih

lemma extreme_valid (p : Node) (hp : p.valid) (b : Bool) (n : ℕ) :
    (extreme p b n).valid := by
  induction n with
  | zero => exact hp
  | succ n ih => cases b; exact (valid_L _).mpr ih; exact (valid_R _).mpr ih

lemma extreme_left (p : Node) (n : ℕ) : (extreme p false n).a=p.a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (extreme p false n).L.a=_
    rw [a_L,ih]

lemma extreme_right (p : Node) (n : ℕ) :
    (extreme p true n).a+(extreme p true n).len=p.a+p.len := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (extreme p true n).R.a+(extreme p true n).R.len=_
    rw [a_R,len_R]; linarith

lemma strip_depth (p : Node) (i : ℕ) (b c : Bool) :
    (strip p i b c).lev = p.lev+reach i := by rw [strip,extreme_depth,child_depth]; have := reach_pos i; omega
lemma strip_valid {p : Node} (hp : p.valid) (i : ℕ) (b c : Bool) :
    (strip p i b c).valid := by
  apply extreme_valid; cases b; exact p.valid_L.mpr hp; exact p.valid_R.mpr hp
lemma strip_below_child (p : Node) (i : ℕ) (b c : Bool) :
    (strip p i b c).below (p.child b) := extreme_below _ _ _
lemma strip_below (p : Node) (i : ℕ) (b c : Bool) :
    (strip p i b c).below p := below_trans (strip_below_child _ _ _ _) (child_below _ _)

lemma strip_length (p : Node) (i : ℕ) (b c : Bool) :
    (strip p i b c).len = p.len * side (reach i) := by rw [len,strip_depth,len,side,side,side,pow_add]

lemma surcharge_nonneg (s : Scene M) (main : Bool) (i : ℕ) :
    0 ≤ surcharge s main i := by
  unfold surcharge; split_ifs with H
  · exact (gate_pos _ _).le.trans H
  exact le_rfl

lemma flanked_at (p : Node) (i : ℕ) :
    spotted (M:=M) (flanked p i) (p.lev+reach i) := by
  intro q he x hx y hy
  unfold flanked
  have Heq (b c) : x∈(strip p i b c).block M ↔ y∈(strip p i b c).block M := by
    apply coarse_const (q:=q) _ hx hy
    rw [he,strip_depth]
  simp_rw [Heq]

lemma prob_under {p q : Node} (hp : p.ok M) (hh : q.ok M) (h : q.below p) :
    (p.dice M).prob (fun x => x∈q.block M) = q.len/p.len := by
  classical
  rw [prob_eq]
  calc
    _ = p.len⁻¹*(uniform _).prob (fun x => x∈q.block M) := by
      rw [prob_eq,Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x∈q.block M
      · simp only [hx,ite_true, if_true,dice_apply hp,ite_eq_left (block_of_below h _ hx),uniform_side,mul_comm]
      simp [hx]
    _ = q.len/p.len := by rw [prob_block hh]; ring

lemma flank_prob (p : Node) (hp : p.valid) (i : ℕ) (he : lanes p i M) :
    (p.dice M).prob (flanked p i) ≤ 4 * side (reach i) := by
  let f (b c : Bool) (x : Grid M) := if x∈(strip p i b c).block M then (1:ℝ) else 0
  let Q := p.dice M
  have HF (b c) : Q.Ex (f b c) = side (reach i) := by
    have hh : (strip p i b c).ok M := ⟨strip_valid hp _ _ _,strip_depth p _ _ _ |>.symm ▸ he⟩
    have hx := prob_under (p:=p) (q:=strip p i b c)
      (show p.ok M from ⟨hp,Nat.le_trans (Nat.le_add_right _ _) he⟩) hh (strip_below _ _ _ _)
    have hy : Q.prob (fun x => x∈(strip p i b c).block M) = Q.Ex (f b c) := by rw [prob_eq]; simp [Ex,f]
    change Q.prob _ = _ at hx
    rw [hy,strip_length] at hx; rw [hx]; field_simp [p.len_pos.ne']
  unfold prob; apply le_trans (b:=Q.Ex fun x =>
    f false false x + f false true x + f true false x + f true true x)
  · apply Ex_mono; intro x
    split_ifs with H
    · obtain ⟨a,b,H⟩ := H
      cases a <;> cases b <;> unfold f <;> split_ifs <;> norm_num
    unfold f; split_ifs <;> norm_num
  · simp_rw [Ex_add,HF] <;> linarith

lemma hazard_rule {s : Scene M} {main : Bool} {i : ℕ} (ha : s.here.ok M)
    (hh : 0 ≤ s.wage) (hm : 0 < s.mass) (ht : ¬ s.enter) (hx : hazard s main i) :
    lanes s.here i M ∧
      s.norm/s.mass * edgeW s i = s.actor.prob (flanked s.here i) ∧
      gateWidth main i / 2 ≤ s.actor.prob (flanked s.here i) := by
  classical
  change gateWidth main i ≤ _ at hx
  have hl : lanes s.here i M := by
    by_contra hv; rw [edgeW,ite_eq_right hv] at hx
    exact (gate_pos _ _).not_ge hx
  unfold enter at ht
  have hp : 0 < s.norm := by linarith
  have he : s.norm/s.mass * edgeW s i = s.actor.prob (flanked s.here i) := by
    rw [prob_eq,edgeW,ite_eq_left hl, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x h => ?_
    split_ifs with H
    · rw [actor_def ha hh hm x]
      unfold wt; unfold mass at *
      field_simp
    exact mul_zero _
  refine ⟨hl,he,?_⟩
  rw [← he]
  apply le_trans (b:=1/2*gateWidth main i) (le_of_eq (by ring))
  apply mul_le_mul _ hx (gate_pos _ _).le (by positivity)
  apply (le_div_iff₀ hm).mpr; linarith

end FourierLLogL.Dyadic.Procedure

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Finite_Signal
attribute [-instance] _root_.OAI.FourierLLogL.circlePeriod_pos
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Entropy cost of changes of signal -/
open Function Set Filter
open scoped BigOperators
noncomputable section
namespace OAI

namespace FourierLLogL.Law
open Real
variable {α β γ η : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype η]
open scoped Classical

lemma privateH_le (P : Law α) (k : α → Law β) : P.privateH k ≤ P.entropy := by
  have H := (P.withNext k).Hcond_le_H Prod.fst Prod.snd
  exact (show _ ≤ _ from H).trans (le_of_eq (by
    unfold Law.H; rw [send_fst_withNext]))

lemma signal_cost (P : Law α) (k : α → Law β) :
    (P.withNext k).Hcond Prod.snd Prod.fst = P.Ex fun x => (k x).entropy := by
  unfold Hcond; rw [H_pair_rev]; simp_rw [Prod.mk.eta,H_self,entropy_withNext,H,send_fst_withNext] <;> ring

lemma privateH_const (P : Law α) (Q : Law β) :
    P.privateH (fun _ => Q) = P.entropy := by
  unfold privateH Hcond
  simp only [Prod.mk.eta,H_self]
  rw [entropy_withNext,Ex_const]
  unfold H
  rw [show P.withNext (fun _ => Q) = P.tensorP Q from rfl,send_snd_tensorP]; ring

lemma Hcond_compare (P : Law α) (Y : α → β) (X : α → γ) (q : γ → Law β)
    (hq : ∀ i, 0 < P i → 0 < q (X i) (Y i)) :
    P.Hcond Y X ≤ P.Ex fun i => -log (q (X i) (Y i)) := by
  rw [Hcond_after]
  rw [← after_Ex_sum P X (fun x i => -log (q x (Y i)))]
  refine Ex_mono_mem _ fun x hx => ?_
  rw [← Ex_send (P.after X x) Y (fun i => -log (q x i))]
  apply entropy_le_cross_aux _ (q x) (q x).nonneg (q x).total.le
  intro i hi
  obtain ⟨i,rfl,hii⟩ := (send_pos_iff _ _ _).mp hi
  obtain ⟨rfl,H⟩ := (after_mem hx).mp hii
  exact hq i H

lemma Hcond_pair_comm (P : Law α) (X : α → β) (Y : α → γ) (Z : α → η) :
    P.Hcond (fun x => (X x,Y x)) Z = P.Hcond (fun x => (Y x,X x)) Z := by
  unfold Hcond; congr 1; apply P.H_partition; simp [and_comm]

/-- Increment cost when jointly revealing two signals; the second may depend on x and first. -/
theorem refine_signal (P : Law α) (k : α → Law β) (v : α × β → Law γ)
    (q : β → Law γ) (hq : ∀ x i, 0 < q x i) :
    let R := triple P k v
    P.privateH k - R.Hcond (fun i => i.1.1) (fun i => (i.2,i.1.2)) ≤
      (P.withNext k).Ex (fun x => (v x).kl (q x.2)) := by
  intro R
  let X := fun i : (α × β) × γ => i.1.1
  let B := fun i : (α × β) × γ => i.1.2
  let C : (α × β) × γ → γ := Prod.snd
  have he : P.privateH k = R.Hcond X B := by
    have HH := R.Hcond_send Prod.fst Prod.fst Prod.snd
    rw [show R.send Prod.fst=P.withNext k from send_fst_withNext _ _] at HH
    exact HH
  have hi := Hcond_compare R C B q (fun x _ => hq _ _)
  have hx : (P.withNext k).Ex (fun x => (v x).crossE (q x.2)) = R.Ex (fun i => -log (q (B i) (C i))) := by
    unfold crossE R triple; rw [Ex_withNext _ v]
  have hv1 : R.Hcond C (fun x => (X x,B x)) = R.Hcond Prod.snd Prod.fst := by
    refine Hcond_right_partition _ _ ?_
    intro a b; unfold X B; simp
  have hv2 : R.Hcond C (fun x => (X x,B x)) = (P.withNext k).Ex fun x => (v x).entropy :=
    hv1.trans (signal_cost _ _)
  change P.privateH k - R.Hcond X (fun x => (C x,B x)) ≤ _
  simp_rw [he,kl,Ex_sub,hx,← hv2]
  have h1 := Hcond_chain R X C B
  have h2 := Hcond_chain R C X B
  rw [Hcond_pair_comm] at h2
  linarith


/-- When retaining the new signal only, the cost increment is smaller. -/
theorem replace_signal (P : Law α) (k : α → Law β) (v : α → Law γ)
    (q : β → Law γ) (hq : ∀ x i, 0 < q x i) :
    P.privateH k - P.privateH v ≤
      (P.withNext k).Ex (fun x => (v x.1).kl (q x.2)) := by
  have H := refine_signal P k (fun x => v x.1) q hq
  let R := triple P k (fun x => v x.1)
  have hi : R.send (fun x => (x.1.1,x.2))=P.withNext v := by
    apply ext_of_Ex; intro f
    unfold R triple; rw [Ex_send]; simp only [Ex_withNext]; simp only [Ex_const]
  have HH : P.privateH v=R.Hcond (fun x => x.1.1) (fun x => x.2) := by
    unfold privateH
    rw [← hi,Hcond_send]
  have hu : R.Hcond (fun x => x.1.1) (fun x => (x.2,x.1.2)) ≤ P.privateH v := by
    rw [HH]
    apply Hcond_antitone
    intro a b h; exact (Prod.mk.inj h).1
  calc
    _ ≤ P.privateH k - R.Hcond (fun x => x.1.1) (fun x => (x.2,x.1.2)) :=
      sub_le_sub_left hu _
    _ ≤ _ := H

/-- Restriction on a deterministic bit or observation w/o revealing labels -/
lemma after_channel (P : Law α) (f : α → β) (k : α → Law γ)
    {b : β} (h : 0 < P.send f b) :
    (P.withNext k).after (fun x => f x.1) b = (P.after f b).withNext k := by
  have H : (P.withNext k).send (fun x => f x.1) = P.send f := by
    exact Eq.symm (by
      conv_lhs => rw [← send_fst_withNext P k]
      rw [send_send])
  apply Law.ext; rintro ⟨x,i⟩
  apply mul_left_cancel₀ h.ne'
  nth_rw 1 [← H]
  rw [send_mul_after,withNext_apply,withNext_apply,← mul_assoc,send_mul_after]
  simp only [ite_mul,zero_mul]

lemma det_channel (P : Law α) (f : α → β) (k : α → Law γ) :
    let R := P.withNext k
    let W : α × γ → β := fun i => f i.1
    (P.send f).Ex (fun i => (P.after f i).privateH k) + R.Hcond W Prod.snd =
      P.privateH k := by
  intro R W
  have HH : (P.withNext k).send (fun x => f x.1) = P.send f := by
    exact Eq.symm (by conv_lhs => rw [← send_fst_withNext P k,send_send])
  have he : (P.send f).Ex (fun i => (P.after f i).privateH k) =
      R.Hcond Prod.fst (fun i => (W i,i.2)) := by
    rw [Hcond_right_partition (Z:=fun i => (i.2,W i)) R Prod.fst (by simp [and_comm]),Hcond_after_cond]
    rw [show R.send W=_ from HH]
    apply Ex_congr_mem
    intro i hi
    change _ = ((P.withNext k).after _ _).Hcond _ _
    rw [after_channel P f k hi]
    rfl
  rw [he,← Hcond_chain]
  unfold privateH Hcond
  congr 1
  apply H_partition
  simp [W]

end FourierLLogL.Law

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Procedure_Deficit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Conditional entropy on a fork with a fixed input signal -/
open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section

namespace OAI

namespace FourierLLogL.Dyadic.Procedure
open Law Node Real Period Compress.Params Thermal Fund Scene Fork
variable {M J j : ℕ} {s : Scene M} {f : Grid M → ℝ}
variable {α : Type} [Fintype α]
open scoped Classical


lemma cap_entropy (s : Scene M) (hp : s.here.ok M) (hh : 0 ≤ s.wage) (hm : 0 < s.mass) :
    s.actor.entropy ≤ levels s := by
  apply le_trans (entropy_le_log_size _ (s.here.group M) ?_)
  · rw [group_card hp.1 hp.2,wid]; push_cast; rw [log_pow]
    exact le_rfl
  intro i hi
  exact (mem_group _ _).mpr (piece_support hp (actor_def hp hh hm) i hi)

lemma deficit_nonneg (s : Scene M) (hp : s.here.ok M) (hh : 0 ≤ s.wage) (hm : 0 < s.mass)
    (k : Grid M → Law α) : 0 ≤ deficit s k :=
  sub_nonneg.mpr ((privateH_le _ _).trans (cap_entropy _ hp hh hm))

lemma levels_child (s : Scene M) (hb : s.here.lev < M) (b : Bool) :
    levels (s.smaller b) = levels s - log 2 := by
  unfold levels
  have He : M - s.here.lev = M - (s.smaller b).here.lev +1 := by
    have H : (s.smaller b).here.lev = s.here.lev+1 := by cases b <;> rfl
    omega
  rw [He]; push_cast <;> ring

lemma conditioned_balance (k : Grid M → Law α) (v : Fork M) (h : v.TrueLaw) :
    v.probs.Ex (fun b => (v.dst b).actor.privateH k) + sideH v k =
      v.src.actor.privateH k := by
  have hi (b) (hi : 0 < v.probs b) :
      v.src.actor.after v.bit b=(v.dst b).actor := by
    apply Law.ext; intro x
    apply mul_left_cancel₀ hi.ne'
    rw [local_law h]
    exact send_mul_after _ _ _ _
  have He := det_channel v.src.actor v.bit k
  rw [← He]
  unfold sideH
  congr 1
  exact Ex_congr_mem _ (fun x hx => by rw [hi x hx])

lemma old_entropy_cost (v : Fork M) (k : Grid M → Law α) :
    sideH v k ≤ v.probs.entropy := by
  let P := v.src.actor.withNext k; let B : Grid M × α → Bool := fun x => v.bit x.1
  have he : P.send B = v.probs := by
    have HH := send_send P Prod.fst v.bit
    rw [send_fst_withNext v.src.actor k] at HH
    exact HH.symm
  apply le_trans (Hcond_le_H P B Prod.snd); rw [Law.H,he]

lemma hist_source (k : Grid M → Law α) (s : Scene M) (hp : s.here.ok M)
    (hh : 0 ≤ s.wage) (i : α) :
    hist s k i = (s.mass / s.norm) * s.actor.through k i := by
  rw [through_apply]
  unfold hist wt Ex; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x hx => by rw [← mass_actor hp hh]; ring

lemma bit_cost (Q : Law Bool) :
    (Q false-Q true)^2 ≤ 4*(log 2-Q.entropy) := by
  have H := tv_sq_le_kl (P:=Q) (Q:=uniform Bool)
    (fun i hi => by rw [uniform_apply]; positivity)
  have Ht : Q true + Q false = 1 := by simpa only [Fintype.sum_bool] using Q.total
  unfold tv kl crossE at H
  simp_rw [Fintype.sum_bool, uniform_apply,Fintype.card_bool, Nat.cast_ofNat, Ex_const,
    Real.log_inv] at H
  rw [show Q false-2⁻¹= -(Q true-2⁻¹) by linarith,abs_neg] at H
  rw [show Q false = 1-Q true by linarith]
  nlinarith [sq_abs (Q true-2⁻¹)]

lemma bit_def (s : Scene M) (k : Grid M → Law α) (hp : s.here.valid)
    (he : s.here.lev < M) (hh : 0 ≤ s.wage) (hm : 0 < s.mass) (hn : 0 < s.norm) :
    s.norm/s.mass * fisher s k ≤ 4*(log 2-sideH (step s) k) := by
  let v := step s
  have HV : v.TrueLaw := step_true hp he hh hm
  let R := s.actor.withNext k
  let P := R.send Prod.snd
  let z := fun x : Grid M × α => v.bit x.1
  let Q (i) := (R.after Prod.snd i).send z
  have H0 b i :
      v.probs b * ((s.smaller b).actor.through k) i = R.send (fun x => (z x,x.2)) (b,i) := by
    let C := fun x : Grid M × α => (z x,x.2)
    rw [through_apply, Ex,Finset.mul_sum]
    simp_rw [← mul_assoc]
    rw [send_apply,prob_eq,Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x hx => ?_
    change (v.probs b*(v.dst b).actor x)*k x i = ∑ y, if C (x,y)=(b,i) then R (x,y) else 0
    rw [local_law HV]
    by_cases h : v.bit x=b
    · rw [ite_eq_left h]
      simp [C,z,h,R,withNext_apply]

      exact Or.inl rfl
    rw [ite_eq_right h]; simp [C,z,h]
  have HH (b i) : hist (s.smaller b) k i =
      (s.mass/s.norm)*(2*P i*Q i b) := by
    rw [hist_source k (s.smaller b) (child_ok _ hp he b) hh,step_mass HV]
    have HC := H0 b i
    rw [joint_after R z Prod.snd] at HC
    change _ = P i*Q i b at HC
    change 2*v.probs b*s.mass/s.norm*((s.smaller b).actor.through k i) = _
    rw [mul_assoc (a:=2) (b:=P i),← HC]; ring
  have hP (i) :
      hist s k i = s.mass/s.norm*P i := by rw [hist_source _ _ ⟨hp,he.le⟩ hh]; unfold P R; rw [send_snd_withNext]
  have ht i : s.norm/s.mass*((diff s k i)^2 / hist s k i) = P i*(Q i false-Q i true)^2 := by
    unfold diff; rw [HH,HH,hP]
    rcases eq_or_lt_of_le (P.nonneg i) with He|He
    · simp [← He]
    field_simp
  let F (i : α) := log 2-(Q i).entropy
  calc
    _ = P.Ex fun i => (Q i false-Q i true)^2 := by rw [fisher,Finset.mul_sum]; simp_rw [ht]; rfl
    _ ≤ P.Ex fun i => 4*F i := Ex_mono _ (fun i => bit_cost _)
    _ = _ := by
      unfold F sideH; rw [Ex_lmul, Ex_sub (f:=fun i => log 2),Ex_const,Hcond_after]
      rfl

lemma space_deficit (s : Scene M) (k : Grid M → Law α) (hp : s.here.valid)
    (he : s.here.lev < M) (hh : 0 ≤ s.wage) (hm : 0 < s.mass) (hn : 0 < s.norm) :
    (step s).probs.Ex (fun b => deficit (s.smaller b) k) +
      (1/4:ℝ)*(s.norm/s.mass)*fisher s k ≤ deficit s k := by
  let v := step s
  have H := conditioned_balance k v (step_true hp he hh hm)
  have HH := bit_def s k hp he hh hm hn
  unfold deficit
  simp_rw [levels_child s he, Ex_sub (f:=fun _ => levels s - log 2),Ex_const]
  change (step s).probs.Ex (fun b => (s.smaller b).actor.privateH k)+sideH (step s) k=s.actor.privateH k at H
  dsimp only [step] at *
  rw [mul_assoc]
  linarith

lemma member_deficit (s : Scene M) (k : Grid M → Law α) (u : Update j M s.here)
    (H : (toss s u).TrueLaw) :
    let v := toss s u
    v.probs.Ex (fun b => deficit (v.dst b) k) ≤ deficit s k + v.probs.entropy := by
  intro v
  have he := conditioned_balance k v H
  have hV : ∀ b, levels (v.dst b)=levels s := by intro b; cases b <;> rfl
  unfold deficit
  simp_rw [hV,Ex_sub (f:=fun _ => levels s),Ex_const]
  change _+_ = s.actor.privateH k at he
  linarith [old_entropy_cost v k]

end FourierLLogL.Dyadic.Procedure

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Thermal_Posterior
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Past observation profiles and posterior lower bound -/

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic.Thermal
open Law Node Real Period Compress.Params

variable {M : ℕ}
open scoped Classical

lemma tune_pos (s : Profile M) (x : Grid M) : 0 < tune s x := exp_pos _
lemma prefixE_nonneg (s : Profile M) (p : Node) (x : Grid M) : 0 ≤ prefixE s p x := by
  unfold prefixE; split_ifs
  exact (tune_pos _ _).le
  exact le_rfl

lemma tune_cons (s : Profile M) (A : Form M) (x y : Grid M) :
    tune ((A,x)::s) y = boltz A (x-y)*tune s y := by
  simp only [tune,sumE,List.map_cons,List.sum_cons,boltz, ← exp_add]
  congr 1; ring

lemma mix_cons (s : Profile M) (A : Form M) (x : Grid M) :
    mixForm ((A,x)::s) = A+mixForm s := by simp [mixForm]

lemma mix_bound {s : Profile M} {A : Form M} (h : ∀ i∈s, i.1 ≤ A) (x : Grid M) :
    mixForm s x ≤ s.length*A x := by
  induction s with
  | nil =>
    unfold mixForm
    simp
  | cons i s ih =>
    obtain ⟨a,y⟩ := i
    rw [mix_cons]
    have hx := ih (by intro i hi; exact h i (List.mem_cons_of_mem _ hi))
    have hh := h (a,y) List.mem_cons_self x
    simp only [Pi.add_apply,List.length_cons]
    change a x ≤ _ at hh
    push_cast <;> linarith

lemma mix_nonneg {s : Profile M} (h : ∀ i∈s, 0 ≤ i.1) :
    0 ≤ mixForm s := by
  induction s with
  | nil => simp [mixForm]
  | cons i s ih =>
    obtain ⟨a,y⟩ := i; rw [mix_cons]
    exact add_nonneg (h (a,y) List.mem_cons_self) (ih fun i hi => h i (List.mem_cons_of_mem _ hi))

lemma sumE_compare {s : Profile M} (x y : Grid M) (h : ∀ i∈s, 0 ≤ i.1) :
    sumE s y ≤ 2*(sumE s x + form (mixForm s) (x-y)) := by
  induction s with
  | nil => simp [mixForm,sumE,form_zero]
  | cons i s ih =>
    obtain ⟨a,z⟩ := i
    have hh := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
    have hx : 0 ≤ a := h (a,z) List.mem_cons_self
    simp only [mix_cons, sumE, List.map_cons, List.sum_cons, form_add]
    unfold sumE at hh
    have H := form_triangle hx (z-x) (x-y)
    rw [sub_add_sub_cancel] at H
    linarith

lemma profile_envelope {s : Profile M} (h : ∀ i∈s, 0 ≤ i.1) (x : Grid M) :
    ‖fc (fun y => (↑(tune s y):ℂ)) x‖ ≤ q (mixForm s) x := by
  induction s generalizing x with
  | nil =>
    rw [show mixForm ([]:Profile M)=0 from by simp [mixForm]]
    apply le_of_eq
    convert norm_fc_translate_boltz (M:=M) (le_refl (0:Form M)) 0 x using 1
    all_goals try with_reducible_and_instances rfl
    simp [boltz,tune,sumE,form_zero]
  | cons i s ih =>
    obtain ⟨a,y⟩ := i
    simp_rw [mix_cons,tune_cons,Complex.ofReal_mul,fc_prod,q_add]
    apply le_trans (norm_sum_le _ _)
    refine Finset.sum_le_sum fun i _ => ?_
    have hx : 0 ≤ a := h (a,y) List.mem_cons_self
    have hh := ih (fun i hi => h i (List.mem_cons_of_mem _ hi)) (x-i)
    rw [norm_mul,norm_fc_translate_boltz hx]
    exact mul_le_mul_of_nonneg_left hh (q_nonneg hx _)

private lemma close_kept {p : Node} (hp : p.ok M) {x v : Grid M} (hx : x ∈ p.block M)
    (h : Dyadic.diam v < p.len/2) :
    x+v ∈ p.block M ∨ x-v ∈ p.block M := by
  have he (v : Grid M) (hv : pos v < p.len/2) :
      x+v ∈ p.block M ∨ x-v ∈ p.block M := by
    have hh1 : p.idx M ≤ x.val ∧ x.val < p.idx M+p.wid M := by
      rw [mem_block_iff hp.2] at hx; unfold idx wid; rw [add_mul,one_mul] at hx; exact hx
    have hh2 : 2*v.val < p.wid M := by
      have H := side_pos M
      have he : p.len = (p.wid M : ℝ)*side M := by
        unfold wid; rw [descale hp.2]; push_cast <;> ring
      rw [he,pos] at hv
      have hi : 2*(v.val : ℝ)< p.wid M := by nlinarith
      exact_mod_cast hi
    have heq (x : Grid M) :
        x∈p.block M ↔ p.idx M ≤ x.val ∧ x.val < p.idx M+p.wid M := by
      unfold idx wid; rw [mem_block_iff hp.2,add_mul,one_mul]
    rw [heq,heq]
    by_cases H : x.val+v.val < p.idx M+p.wid M
    · left; rw [ZMod.val_add_of_lt (H.trans_le (p.fitting hp.1 hp.2))]
      omega
    right; rw [ZMod.val_sub (by omega : v.val ≤ x.val)]
    omega
  rw [diam_min,min_lt_iff] at h
  rcases h with h|h
  · exact he v h
  · simpa only [sub_neg_eq_add,← sub_eq_add_neg] using (he (-v) h).symm

private lemma even_prob (A : Form M) (p : Grid M → Prop) :
    (label A).prob (fun x => p (-x)) = (label A).prob p := by
  rw [prob_eq,prob_eq]
  apply Fintype.sum_equiv (Equiv.neg (Grid M))
  intro i
  simp only [Equiv.neg_apply,label_apply,K_even _ _]

private lemma label_node_inside {p : Node} (hp : p.ok M) {A : Form M}
    (hA : S M (1000*p.invlen) ≤ A) (h : 1000*p.invlen ≤ 2^M)
    (x : Grid M) (hx : x∈p.block M) :
    1/4 ≤ (label A).prob (fun z => x+z ∈ p.block M) := by
  let R := p.invlen; let r := p.len/2; let P := label A
  let u (z : Grid M) : Prop := Dyadic.diam z < r
  let v (z : Grid M) : Prop := x+z ∈ p.block M
  have hR : 1 ≤ R := p.invlen_ge
  have hr : 0 < r := by unfold r; have := p.len_pos; positivity
  have he : P.prob (fun x => ¬ u x) ≤ 1/2 := by
    have he : (P.prob (fun x => ¬u x))*r^2 ≤ 100/(1000*R)^2 := by
      apply le_trans _ (S_variance _ (by linarith) h _ hA)
      unfold prob
      rw [← Ex_mul]
      refine Ex_mono _ fun i => ?_
      dsimp only; split_ifs with H
      · rw [zero_mul]; positivity
      · rw [one_mul]
        apply pow_le_pow_left₀ hr.le _
        exact not_lt.mp H
    have ht : 100/(1000*R)^2 ≤ (1/2)*r^2 := by
      unfold R r; rw [rinv]
      have h0 := p.len_pos
      field_simp <;> nlinarith
    exact le_of_mul_le_mul_right (he.trans ht) (by positivity)
  have hb : P.prob u ≤ P.prob v + (P.prob fun z => v (-z)) := by
    unfold prob; rw [← Ex_add]; refine Ex_mono _ fun i => ?_
    by_cases hi : u i
    · have HH : v i ∨ v (-i) := by
        simpa only [v,sub_eq_add_neg] using close_kept hp hx hi
      rcases HH with HH|HH <;> simp only [hi,HH,ite_true, if_true] <;>
        split_ifs <;> norm_num
    · simp only [hi,ite_false, if_false]; split_ifs <;> norm_num
  rw [prob_compl] at he
  rw [even_prob A v] at hb
  change _ ≤ P.prob v; linarith

lemma posterior_denominator {p : Node} (hp : p.ok M) {A : Form M}
    (hA : S M (1000*p.invlen) ≤ A) (h : 1000*p.invlen ≤ 2^M)
    (s : Profile M) {r : ℝ} (hr : admissible s p r)
    (hn : ∀ i∈s, 0 ≤ i.1) (hh : (2:ℝ) • mixForm s ≤ A) :
    exp (- (2*r)-F A)/4 ≤ expU (prefixE s p) := by
  obtain ⟨x,hx,h1⟩ := hr
  let Q := label A
  let c := exp (- (2*r)-F A)
  have hc : 0 < c := exp_pos _
  have HE (y : Grid M) : c*(K A y * (if x+y∈p.block M then 1 else 0)) ≤
      prefixE s p (x+y) := by
    unfold prefixE; split_ifs with hiv
    · rw [mul_one,K_eq,tune]
      unfold c; rw [← exp_add]; apply Real.exp_monotone
      have hi := sumE_compare x (x+y) hn
      have h2 := form_mono hh (x-(x+y))
      rw [form_smul, show x-(x+y)=-y by ring,form_even A y] at h2
      rw [show x-(x+y)=-y by ring] at hi
      linarith
    · simp
  have hh' := Ex_mono (uniform _) HE
  simp only [Ex_lmul,← expU_ex,expU_translate,← label_ex] at hh'
  apply le_trans _ hh'
  have hh2 := label_node_inside hp hA h x hx
  let f (y : Grid M) := if x+y∈p.block M then (1:ℝ) else 0
  have Heq : (label A).prob (fun z => x+z∈p.block M)=(label A).Ex f := by

    rw [prob_eq]; simp [f,Ex]
  rw [Heq] at hh2
  change c/4 ≤ c*(label A).Ex f
  nlinarith

end FourierLLogL.Dyadic.Thermal

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Procedure_Addition
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # Cost of revealing the new main observation -/

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic.Procedure
open Law Node Real Period Compress.Params Thermal Fund Scene Fork
variable {M J j : ℕ} {s : Scene M}
open scoped Classical

private lemma rate_sum_le (p : Node) (A : Form M) (hA : 0 ≤ A) (z : Grid M) :
    ∑ v, measureRate p A z v ≤ exp (-F (A+place p M)) := by
  let s : Profile M := [(A,z), (place p M,start p M)]
  have ht : mixForm s=A+place p M := by simp [s,mixForm]
  have hV (x : Grid M) : measureRate p A z x = side M*tune s x := by
    unfold s measureRate; rw [tune_cons,tune_cons]
    simp [tune,sumE]
  have H := profile_envelope (s:=s) (by
    intro i hi
    simp only [s,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with h|h <;> (subst i; first | exact hA | exact place_valid _ _)) 0
  simp_rw [hV,← Finset.mul_sum]
  unfold fc at H
  simp only [ht,neg_zero,chi_zero_left,mul_one,expU_real,Complex.norm_real,Real.norm_eq_abs] at H
  change expU (fun x => tune s x) ≤ _
  rw [F_origin]; exact (le_abs_self _).trans H

private lemma match_pos (p : Node) (A : Form M) (z v : Grid M) :
    0 < matchLabel p A z v :=
  div_pos (weight_pos' _ _ _ _) (rate_sum_pos _ _ _)

private lemma KL_bound (p : Node) (A B : Form M) (hA : 0 ≤ A) (h : A+place p M ≤ B)
    (x z : Grid M) :
    let q := matchLabel p A
    (channel B x).kl (q z) ≤ F B-F (A+place p M) +
      (channel B x).Ex (fun y => form A (z-y) + form (place p M) (start p M-y)) := by
  intro q
  have hB : 0 ≤ B := (add_nonneg hA (place_valid _ _)).trans h
  rw [kl_ex]
  conv_rhs => lhs; rw [← Ex_const (channel B x) (F B-F (A+place p M))]
  rw [← Ex_add]; apply Ex_mono; intro i
  let S := place p M; let t := start p M
  change log (channel B x i)-log (measureRate p A z i/∑ v, measureRate p A z v) ≤
    F B-F (A+S) + (form A (z-i)+form S (t-i))
  have H := log_le_log (rate_sum_pos p A z) (rate_sum_le p A hA z)
  rw [log_exp] at H
  rw [ch_K,K_eq,log_mul (side_pos _).ne' (exp_pos _).ne',log_exp,
    Real.log_div (weight_pos' _ _ _ _).ne' (rate_sum_pos _ _ _).ne',
    measureRate, log_mul (side_pos _).ne' (mul_pos (boltz_pos _ _) (boltz_pos _ _)).ne',
    log_mul (boltz_pos _ _).ne' (boltz_pos _ _).ne',boltz,boltz,log_exp,log_exp]
  change _ ≤ -F (A+S) at H
  unfold S t at *
  linarith [form_nonneg hB (i-x)]

theorem added_deficit (s : Scene M) (p : Node) (A B : Form M)
    (hp : s.here.ok M) (he : s.here=p) (hh : 0 ≤ s.wage) (hm : 0 < s.mass)
    (hA : 0 ≤ A) (hB : A+place p M ≤ B) :
    deficit s (channel B) ≤ deficit s (channel A)+
      (F B-F (A+place p M)+4*(label A).Ex (form A)+264) := by
  subst p
  let q := s.here; let S := place q M
  let k := channel A; let v := channel B
  let T := matchLabel q A
  let P := s.actor; let H := P.withNext k
  let x := F B-F (A+S)
  let l := (label A).Ex (form A)
  let y := x+4*l+264
  have hi : H.Ex (fun z => (v z.1).kl (T z.2)) ≤ y := by
    unfold H; rw [Ex_withNext]
    have hhA : 0 ≤ S := place_valid q _
    have hx : S ≤ B := le_trans (le_add_of_nonneg_left hA) hB
    have hv : A ≤ B := le_trans (le_add_of_nonneg_right hhA) hB
    let m := q.start M
    have hm' (i) (hi : 0 < P i) :
        (k i).Ex (fun z => (v i).kl (T z)) ≤ y := by
      have he : i∈s.here.block M := piece_support hp (actor_def hp hh hm) _ hi
      have hE := place_internal (start_mem hp.1 hp.2) he
      have hh (z w : Grid M) : form A (z-w)+form S (m-w) ≤
          2*(form A (z-i)+form S (m-i))+ 2*(form A (i-w)+form S (i-w)) := by
        have h1 := form_triangle hA (z-i) (i-w)
        have h2 := form_triangle hhA (m-i) (i-w)
        rw [sub_add_sub_cancel] at h1 h2
        linarith
      have hG (v : Form M) (A : Form M) :
          (channel A i).Ex (fun y => form v (i-y)) = (label A).Ex (form v) := by
        have h1 (y : Grid M) : form v (i-y) = form v (y-i) := by
          rw [show i-y= -(y-i) by ring, form_even _ _]
        simp_rw [h1]; exact ch_noise _ _ _
      have Hta (z : Grid M) :
          (v i).kl (T z) ≤ x+2*(form A (z-i)+form S (m-i))+
            2*(l+100) := by
        have hi := KL_bound q A B hA hB i z
        apply hi.trans
        have he := (v i).Ex_mono (hh z)
        rw [Ex_add _ (f:=fun _ => 2*(form A (z-i)+form S (m-i))), Ex_const,Ex_lmul,Ex_add (f:=fun w => form A (i-w))] at he
        unfold v at he
        rw [hG,hG] at he
        have h1 := S_energy q.invlen q.invlen_ge (loc_scale hp.2) B hx
        have h2 := form_energy_mono hA hv hA
        unfold x l m S q place at *
        linarith
      apply le_trans ((k i).Ex_mono Hta); unfold k
      rw [Ex_add,Ex_add,Ex_lmul,Ex_add,Ex_const,Ex_const,Ex_const,ch_noise A (form A)]
      unfold y x S m l q at *; linarith
    exact (P.Ex_mono_mem hm').trans (P.Ex_const y).le
  have he := (replace_signal P k v T (match_pos q A)).trans hi
  unfold deficit; change levels s-P.privateH v ≤ levels s-P.privateH k+y
  linarith

lemma priced_change :
    ∀ᶠ j : ℕ in atTop, ∀ M J : ℕ, ∀ s : Scene M, ∀ f : Grid M → ℝ,
    ∀ u : Update j M s.here, Safe s j J f → Safe (s.win u) j J f → 0 < (s.win u).mass →
      u.Good capA s.fund.mood s.actor →
      let A := s.fund.mood
      deficit (s.win u) (channel (u.next A)) ≤ deficit (s.win u) (channel A) + 500*u.credit := by
  filter_upwards [h_large 10,stiff_budget capA cap_ok] with j hp hx M J s f u hs hS hm hU
  intro A
  have H := added_deficit (win s u) s.here A (u.next A) hS.within rfl hS.positive hm
      hs.capital.effects.nonneg (le_add_of_nonneg_right hU.positive)
  have hh := hs.capital.effects.energy
  let a := Thermal.H j
  let d := height j
  have he : 1 ≤ a := H_ge _
  have ht : 0 ≤ plateErr j := by unfold plateErr; exact div_nonneg (d_pos _).le (pow_nonneg (H_pos _).le _)
  have hy := hU.reserves.1
  have hX := hs.capital.under
  apply H.trans
  have H : 4*(label A).Ex (form A)+264 ≤ 100*u.credit := by
    have hw :
        (label A).Ex (form A) ≤ 2*(capA*a*(plateErr j + 1000*a)) := by
      apply le_trans hh
      calc
        _ ≤ (capA*a)*(2*(plateErr j+1000*a)) := by gcongr <;> linarith
        _ = _ := by ring
    change capA*a*(plateErr j + 1000*a)+2000 ≤ d/a^4 at hx
    have hZ : d/a^4 ≤ u.credit := by
      apply le_trans _ hy; unfold d a
      gcongr <;> first | exact (d_pos j).le | exact H_ge j | omega
    have h0 : 0 ≤ capA*a*(plateErr j + 1000*a) :=
      mul_nonneg (mul_nonneg (le_trans zero_le_one cap_ok) (by linarith)) (by linarith)
    linarith
  linarith [hU.cost]

end FourierLLogL.Dyadic.Procedure

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Procedure_Road
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The road seen from the input. This representation can truncate the play at transfers. -/
open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic.Procedure
open Law Node Real Period Compress.Params Thermal Fund Scene Fork
variable {M J j : ℕ} {s : Scene M}
open scoped Classical

lemma pace_mass (s : Scene M) (v : Pace) : (s.pace v).mass=s.mass := by cases v <;> rfl
lemma pace_actor (s : Scene M) (v : Pace) : (s.pace v).actor=s.actor := by cases v <;> rfl

lemma Turn.source (v : Turn j s) : v.fork.src=s := by cases v <;> rfl

namespace Road

variable {f : Grid M → ℝ}

lemma traced {s : Scene M} (t : Play j M s) (b : Bool) (h : t.Follows J f) :
    (trace b t).Trusted J f := by
  induction t with
  | rest s => exact ⟨h.1,h.2⟩
  | freeze s t ih =>
    obtain ⟨ha,hb,hc,hd⟩ := h
    cases b; exact ⟨ha,hb,hc⟩; exact ⟨ha,hb,hc,ih hd⟩
  | ticket s t ih =>
    obtain ⟨ha,hb,hc,hd,he⟩ := h
    exact ⟨ha,hb,⟨hc,hd⟩,ih he⟩
  | jump s l r il ir =>
    obtain ⟨ha,hb,hc,hd,he⟩ := h
    refine ⟨ha,hb,hc,?_⟩
    intro b; cases b; exact il hd; exact ir he
  | attempt s u l r il ir =>
    obtain ⟨ha,hb,hc,hd,he,hf⟩ := h
    refine ⟨ha,hb,⟨hc,hd⟩,?_⟩
    intro b; cases b; exact il he; exact ir hf

lemma rootSafe {t : Road j M s} (h : t.Trusted J f) : Safe s j J f := by
  cases t <;> exact h.1

lemma branchTrusted {v : Turn j s} {t : ∀ b, Road j M (v.fork.dst b)}
    (h : (Road.fork s v t).Trusted J f) : v.fork.TrueLaw := by
  obtain ⟨ha,hb,hc,hd⟩ := h
  cases v with
  | ask u => exact toss_true _ ha.within ha.positive hb.1.2.2
  | move =>
    have Hh := (rootSafe (hd false)).within.2
    exact step_true ha.within.1 Hh ha.positive hb.1.2.2

end Road

namespace Journal

lemma fee_pre (e : Event j M) (z : Journal j M) (f : Event j M → ℝ) :
    (z.prepend e).fee f = f e + z.fee f := by simp [prepend,fee]

end Journal

namespace Road
open Event Journal

/-- True induction along the observed path. -/
lemma travel {f : Grid M → ℝ} {good : Scene M → Journal j M → Prop}
    (he : ∀ s b, Safe s j J f → (if b then s.openHere j J f ∧ s.retire j else ¬ s.openHere j J f) →
       0 < s.mass → good s ⟨s,b,[]⟩)
    (h1 : ∀ (s : Scene M) (v : Pace), Safe s j J f → s.openHere j J f → pace_ok s v j →
      ∀ l : Journal j M, good (s.pace v) l → good s (l.prepend (Event.pace s v)))
    (h2 : ∀ (s : Scene M) (v : Turn j s), Safe s j J f → s.work j J f → turn_ok v →
      v.fork.TrueLaw →
      ∀ b : Bool, 0 < v.fork.probs b → ∀ l, good (v.fork.dst b) l → good s (l.prepend (.march s v b)))
    (t : Road j M s) (h : t.Trusted J f) (hm : 0 < s.mass) {x : Grid M} (hx : 0 < s.actor x) :
    good s (t.hike x) := by
  induction t with
  | finish s b => exact he _ _ h.1 h.2 hm
  | push s v t ih =>
    obtain ⟨ha,hb,hc,hd⟩ := h
    exact h1 s v ha hb hc _ (ih hd (by rw [pace_mass]; exact hm) (by rw [pace_actor]; exact hx))
  | fork s v t ih =>
    have hf := branchTrusted h
    obtain ⟨hx1,hx2⟩ := Fork.branch_pos hf (x:=x) (by rw [Turn.source]; exact hx)
    obtain ⟨ha,hb,hc,hd⟩ := h
    exact h2 s v ha hb hc hf _ hx1 _ (ih _ (hd _) ((true_mass hf).mp hx1) hx2)

lemma Ex_hike_fork {f : Grid M → ℝ} {v : Turn j s} {t : ∀ b, Road j M (v.fork.dst b)}
    (h : (Road.fork s v t).Trusted J f) (F : Journal j M → Grid M → ℝ) :
    expHike (Road.fork s v t) F = v.fork.probs.Ex (fun b =>
      expHike (t b) (fun l x => F (l.prepend (.march s v b)) x)) := by
  unfold expHike
  let g := fun (b : Bool) x => F ((hike (t b) x).prepend (.march s v b)) x
  have hi := expect_bit (branchTrusted h) g
  rw [Turn.source] at hi
  exact hi.symm

lemma Ex_hike_push {v : Pace} {t : Road j M (s.pace v)} (F : Journal j M → Grid M → ℝ) :
    expHike (.push s v t) F = expHike t (fun l x => F (l.prepend (.pace s v)) x) := by
  simp only [expHike,pace_actor,hike]

end Road
end FourierLLogL.Dyadic.Procedure

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Procedure_Surprisal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # Increments in the input model -/

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic.Procedure
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Journal Event
variable {M J j : ℕ} {s : Scene M}
open scoped Classical

namespace Event

lemma surprise_nonneg (v : Turn j s) (b : Bool) : 0 ≤ surprise v b :=
    neg_nonneg.mpr (Real.log_nonpos (v.fork.probs.nonneg b) (v.fork.probs.le_one b))
lemma fee_bounds (q : Event j M) : 0 ≤ failFee q ∧ 0 ≤ winFee q ∧ 0 ≤ tried q := by
  cases q with
  | pace _ _ => exact ⟨le_rfl,le_rfl,le_rfl⟩
  | march s v b =>
    cases v with
    | move => exact ⟨le_rfl,le_rfl,le_rfl⟩
    | ask u => cases b
               · exact ⟨surprise_nonneg _ _,le_rfl, zero_le_one⟩
               · exact ⟨le_rfl,surprise_nonneg _ _,zero_le_one⟩

lemma price_space (v : Turn j s) (b : Bool) (h : v.fork.TrueLaw) (hm : 0 < s.mass)
    (hh : 0 < v.fork.probs b) :
    likelihood (.march s v b) =
      log (v.fork.dst b).mass - log s.mass + memFee (.march s v b) := by
  cases v with
  | move =>
    change log _ = log (s.smaller b).mass-log s.mass+(0+0)
    change 0 < (step s).probs b at hh
    rw [step_mass h b,log_mul (mul_pos (by norm_num : (0:ℝ)<2) hh).ne' hm.ne']
    simp
  | ask u =>
    have he (b) :
        memFee (.march s (.ask u) b) = -log ((toss s u).probs b) := by
      cases b <;> simp [memFee,failFee,winFee,surprise,Turn.fork]
    rw [he]
    change 0 = log ((toss s u).dst b).mass - log s.mass + -log ((toss s u).probs b)
    change 0 < (toss s u).probs b at hh
    rw [toss_mass h b,Real.log_mul hh.ne' hm.ne']; ring

lemma surprisal_cost (s : Scene M) (u : Update j M s.here)
    (h : u.Good capA s.fund.mood s.actor) :
    surprise (.ask u) true ≤
      2000000*H j/height j * u.credit := by
  let c := surprise (.ask u) true
  let p := (toss s u).probs true
  let i := u.ix
  have hp : beta i /2 ≤ p := by unfold p; rw [success_prob]; exact h.bias
  have hc : c ≤ 200 * (1+i) := by
    have h1 := log_le_log (div_pos (beta_pos i) (by norm_num)) hp
    rw [log_div (beta_pos _).ne' (by norm_num)] at h1
    change -log p ≤ _
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),beta_log i,
      Nat.cast_nonneg (α:=ℝ) i]
  have he := h.duration
  let d := height j
  let a := H j
  have hD : 0 < d := d_pos j
  have ha : 0 < a := H_pos j
  calc
    _ ≤ _ := hc
    _ ≤ (2000000*a/d) * (eps * u.encoded capA) := by
      change (200:ℝ)* (1+i) ≤ (2000000*a/d) * ((1/10000)*(codeWeight capA*d/a*(1+i)))
      have hW := code_ge cap_ok
      field_simp
      nlinarith [show 0 < (1:ℝ)+i by positivity]
    _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2000000*a/d)

end Event

namespace Journal

lemma mem_parts (l : Journal j M) : membership l = creditSum l+debit l := by
  unfold membership creditSum debit fee
  suffices HH : ∀ l : List (Event j M),
      (l.map memFee).sum=(l.map winFee).sum+(l.map failFee).sum from HH _
  intro l; induction l with
  | nil => simp
  | cons i t ih => simp only [List.map_cons,List.sum_cons,ih,memFee] <;> ring
lemma positive_fee (l : Journal j M) (f : Event j M → ℝ) (h : ∀ i, 0 ≤ f i) : 0 ≤ l.fee f := by
  unfold fee; apply List.sum_nonneg; simpa using fun i (_ : i∈l.events) => h i
lemma positive_mem (l : Journal j M) : 0 ≤ membership l :=
  l.positive_fee memFee (fun i => add_nonneg (fee_bounds i).2.1 (fee_bounds i).1)

end Journal

namespace Road

lemma final_sound {t : Road j M s} {f : Grid M → ℝ} (h : t.Trusted J f)
    (hm : 0 < s.mass) {x : Grid M} (hx : 0 < s.actor x) :
    let l := hike t x
    l.done.Safe j J f ∧ (l.froze=true → l.done.retire j) ∧ 0 < l.done.mass ∧
      l.like = log l.done.mass-log s.mass+l.membership ∧
      (s.fund.uses:ℝ)+l.fee count=l.done.fund.uses ∧
      l.creditSum ≤ 2000000*H j/height j * (l.done.fund.spend-s.fund.spend) := by
  classical
  let a := 2000000*H j/height j
  intro l
  let g := fun (s : Scene M) (l : Journal j M) => l.done.Safe j J f ∧
    (l.froze=true → l.done.retire j) ∧ 0 < l.done.mass ∧
      l.like = log l.done.mass-log s.mass+l.membership ∧
      (s.fund.uses:ℝ)+l.fee count=l.done.fund.uses ∧
      l.creditSum ≤ a*(l.done.fund.spend-s.fund.spend)
  change g s l
  refine travel (good:=g) ?_ ?_ ?_ t h hm hx
  · intro s b h hb hm
    refine ⟨h,fun hi => ?_,hm,?_⟩
    · change b=true at hi; rw [ite_eq_left hi] at hb; exact hb.2
    simp [creditSum,membership,like,fee]
  · intro s v h hb hv l H
    rcases H with ⟨H₁,H₂,H₃,H₄,H₅,H₆⟩
    refine ⟨H₁,H₂,H₃,?_⟩
    rw [pace_mass] at H₄
    have he : (s.pace v).fund=s.fund := by cases v <;> rfl
    rw [he] at H₅ H₆
    simp only [like,membership,creditSum] at *
    rw [fee_pre,fee_pre,fee_pre,fee_pre]
    dsimp only [likelihood,memFee,Event.count,winFee,failFee,prepend]
    simp only [zero_add,add_zero]
    exact ⟨H₄,H₅,H₆⟩

  · intro s v h he hl hv b hh l H
    obtain ⟨Hx,Hy,Hz,H₁,H₂,H₃⟩ := H
    refine ⟨Hx,Hy,Hz,?_,?_⟩
    · unfold like membership
      rw [fee_pre,fee_pre]
      have Hi := price_space v b hv he.1.2.2 hh
      unfold like membership at H₁
      dsimp only [prepend]
      linarith
    unfold creditSum; rw [fee_pre,fee_pre]; unfold creditSum at H₃
    dsimp only [prepend]
    cases v with
    | move =>
      change (s.fund.uses:ℝ)+(0+l.fee count)=_ ∧ 0 + _ ≤ _
      rw [zero_add,zero_add]
      exact ⟨H₂,H₃⟩
    | ask u =>
      have HH : surprise (Turn.ask (j:=j) u) true ≤ a*u.credit :=
        surprisal_cost s u hl.2
      cases b
      · change (s.fund.uses:ℝ)+(0+l.fee count)=_ ∧ 0+_ ≤ _
        rw [zero_add,zero_add]; exact ⟨H₂,H₃⟩
      · change ((s.fund.uses+1:ℕ):ℝ)+l.fee count= _ at H₂
        change l.fee winFee ≤ a * (_-(s.fund.spend+u.credit)) at H₃
        change _+(1+_)=_ ∧ surprise (.ask u) _+_ ≤ _
        push_cast at *
        constructor; linarith; linarith

/-- Positive exponential fee supported on path prefixes. -/
lemma capital_bound {s : Scene M} (F : Event j M → ℝ)
    (hp : ∀ s : Scene M, ∀ v : Pace, F (Event.pace s v)=0)
    (hf : ∀ s : Scene M, ∀ v : Turn j s,
      v.fork.probs.Ex (fun b => exp (F (.march s v b))) ≤ 1)
    (t : Road j M s) {f : Grid M → ℝ} (h : t.Trusted J f) (hm : 0 < s.mass) :
    t.expHike (fun l _x => exp (l.fee F)) ≤ 1 := by
  induction t with
  | finish s b => simp [expHike,hike, fee,Ex_const]
  | push s v t ih =>
    rw [Ex_hike_push]
    simp_rw [fee_pre,hp,zero_add]
    exact ih h.2.2.2 (by rw [pace_mass]; exact hm)
  | fork s v t ih =>
    rw [Ex_hike_fork h]; simp_rw [fee_pre, exp_add,expHike,Ex_lmul]
    apply le_trans _ (hf s v)
    apply Ex_mono_mem; intro b hb
    have hi := ih b (h.2.2.2 b) ((true_mass (branchTrusted h)).mp hb)
    exact mul_le_of_le_one_right (exp_nonneg _) hi

end Road
end FourierLLogL.Dyadic.Procedure

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Procedure_Likelihood
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Likelihood estimates through any terminal step -/
open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic.Procedure
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal

variable {J M j : ℕ} {s : Scene M} {f : Grid M → ℝ}
open scoped Classical

lemma cutoff_log :
    ∀ᶠ j : ℕ in atTop, log (2*cutoff j) ≤ 20000*H j := by
  filter_upwards [evt_slow, eventually_ge_atTop 1] with j hj hi
  have h1 := hj.2
  have hp : (1:ℝ) ≤ j := by exact_mod_cast hi
  unfold cutoff; rw [log_mul (by norm_num) (by positivity),log_pow]
  have hZ := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have he : (j:ℝ)<2^(3000*slow j) := by exact_mod_cast h1
  have HH := log_le_log (by linarith : 0 < (j:ℝ)+1) (show (j:ℝ)+1≤ 2* (2:ℝ)^(3000*slow j) by linarith)
  rw [log_mul (by norm_num) (by positivity), log_pow] at HH
  have hg := H_ge j
  unfold Thermal.H at *; push_cast at *
  nlinarith

namespace Journal

lemma fee_neg (l : Journal j M) (f : Event j M → ℝ) :
    l.fee (fun x => - f x) = -l.fee f := by
  unfold fee
  suffices HH : ∀ l : List (Event j M), (l.map (fun x => -f x)).sum= -(l.map f).sum from HH _
  intro L; induction L with
  | nil => simp
  | cons i t ih => simp [ih,add_comm]

lemma fee_div_sub (l : Journal j M) (f g : Event j M → ℝ) (r : ℝ) :
    l.fee (fun x => f x/r-g x) = l.fee f/r-l.fee g := by
  unfold fee
  suffices H : ∀ l : List (Event j M), (l.map (fun x => f x/r-g x)).sum =
      (l.map f).sum/r - (l.map g).sum from H _
  intro a; induction a with
  | nil => simp
  | cons i t ih => simp only [List.map_cons,List.sum_cons,ih] <;> ring

end Journal

namespace Road

lemma minus_like_cap (t : Road j M s) (h : t.Trusted J f) (hm : 0 < s.mass) :
    t.expHike (fun l _ => exp (-l.like)) ≤ 1 := by
  have hi := capital_bound (s:=s) (fun i => -i.likelihood)
    (by intro i v; simp [Event.likelihood]) (by
      intro s v; cases v with
      | ask u =>
        simp only [likelihood,neg_zero,exp_zero,Ex_const]; exact le_rfl
      | move =>
        let Q := (step s).probs
        change Q.Ex (fun b => exp (-log (2*Q b))) ≤ _
        have H (b : Bool) : Q b * exp (-log (2*Q b)) ≤ 1/2 := by
          rcases eq_or_lt_of_le (Q.nonneg b) with hx|hx
          · rw [← hx,zero_mul]; norm_num
          rw [exp_neg,exp_log (by positivity)]
          field_simp; rfl
        simp only [Ex,Fintype.sum_bool] <;> linarith [H true,H false]) t h hm
  simpa only [Journal.fee_neg,like] using hi

lemma half_debit_cap (t : Road j M s) (h : t.Trusted J f) (hm : 0 < s.mass) :
    t.expHike (fun l _ => exp (l.debit/2-l.fee count)) ≤ 1 := by
  have H' := capital_bound (s:=s) (fun i => i.failFee/2-i.count)
    (by intro x v; simp [failFee,count]) (by
      intro s v; cases v with
      | move =>
        simp [Ex_const,failFee,count]
      | ask u =>
        let Q := (toss s u).probs
        have Hq : Q true+Q false=1 := by simp only [← Q.total,Fintype.sum_bool]
        have he₁ : Q true*exp (-1) ≤ Q true/2 := by
          have HP : Q true ≤ 1 := Q.le_one _
          have hx := Q.nonneg true
          rw [exp_neg]
          have he : 2 ≤ exp 1 := Real.exp_one_gt_two.le
          field_simp <;> nlinarith
        have he₂ : Q false*exp ((-log (Q false))/2) ≤ 1-Q true/2 := by
          rcases eq_or_lt_of_le (Q.nonneg false) with Hx|Hx
          · rw [← Hx,zero_mul]
            linarith
          have Ht := Real.exp_pos ((-log (Q false))/2)
          let q := Q false
          have hs : exp ((-log q)/2)^2 = 1/q := by
            rw [pow_two,←exp_add, add_halves,exp_neg,exp_log Hx]; ring
          have HH : (q *exp ((-log q)/2))^2=q := by rw [mul_pow,hs]; field_simp
          change _ + q = 1 at Hq
          change _*exp ((-log q)/2) ≤ _
          change 0 < q at Hx
          change q*exp ((-log q)/2) ≤ _
          nlinarith [sq_nonneg (q-1)]
        unfold Ex
        rw [Fintype.sum_bool]
        simp only [failFee,count, surprise,Turn.fork,zero_div,zero_sub,sub_zero]
        unfold Q at *; linarith) t h hm
  simpa only [debit,fee_div_sub] using H'

private lemma negative_square (x : ℝ) : max (-x) 0 ^2 ≤ 4*exp (-x) := by
  by_cases H : 0 ≤ -x
  · rw [max_eq_left H]
    have hh := Real.add_one_le_exp ((-x)/2)
    rw [show exp (-x)=exp ((-x)/2)*exp ((-x)/2) from
      Eq.symm (by rw [← exp_add,add_halves])]
    nlinarith
  rw [max_eq_right (by linarith)]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  positivity

lemma neg_like_budget (t : Road j M s) (h : t.Trusted J f) (hm : 0 < s.mass) :
    t.expHike (fun l _ => (max (-l.like) 0)^2) ≤ 4 := by
  unfold expHike
  apply le_trans (Ex_mono _ fun x => negative_square ((t.hike x).like))
  rw [Ex_lmul]
  have hh := minus_like_cap t h hm; unfold expHike at hh
  linarith

private lemma spent_top :
    ∀ᶠ j : ℕ in atTop, ∀ M : ℕ, ∀ c : Fund M, ∀ p : Node, Ok c p j →
      c.spend ≤ 10^19*height j := by
  filter_upwards [Fund.fund_est,Fund.envelope_scale] with j H hi M c p h
  have h0 := ((H M).2 c p h).1
  have h1 := h.solvent
  have h2 : 1 ≤ height j := hi.2.2.1
  unfold reserve capA at h1
  norm_num at * <;> linarith

lemma mem_budget :
    ∀ᶠ j : ℕ in atTop, ∀ M J : ℕ, ∀ s : Scene M, ∀ f : Grid M → ℝ,
      ∀ t : Road j M s, t.Trusted J f → 0 < s.mass →
        t.expHike (fun l _ => membership l ^2) ≤ (limitC*H j)^2 ∧
        t.expHike (fun l _ => membership l) ≤ limitC*H j := by
  classical
  filter_upwards [spent_top] with j hg M J s f t h hm
  let a := H j; let d := height j
  have ha : 1 ≤ a := H_ge _
  have hb : 0 ≤ a := le_trans zero_le_one ha
  have hd : 0 < d := d_pos _
  let F (x) := membership (t.hike x)
  let e (x) := debit (t.hike x)/2 - (t.hike x).fee count
  have hf : s.actor.Ex (fun x => F x ^2) ≤ (limitC*a)^2 := by
    have H (x : Grid M) (hx : 0 < s.actor x) :
        F x ^2 ≤ 10^58*a^2 + 128*exp (e x) := by
      obtain ⟨hs,hh,h1,h2,h3,h4⟩ := final_sound h hm hx
      let l := t.hike x
      have hi : l.fee count ≤ capA*a := by
        have ht := hs.capital.under
        change _ + l.fee count=_ at h3
        change ((l.done.fund.uses:ℕ):ℝ) ≤ capA*a at ht
        linarith [Nat.cast_nonneg (α:=ℝ) s.fund.uses]
      have hW : creditSum l ≤ 10^26*a := by
        have HP : l.done.fund.spend-s.fund.spend ≤ 10^19*d := by
          have hk := (rootSafe h).capital.nonneg
          exact le_trans (sub_le_self _ (hk.1.trans hk.2)) (hg M l.done.fund l.done.here hs.capital)
        apply h4.trans
        calc
          _ ≤ 2000000*a/d*(10^19*d) := mul_le_mul_of_nonneg_left HP (by positivity : 0 ≤ 2000000*a/d)
          _ ≤ _ := by field_simp <;> nlinarith
      have hWW : F x ≤ (10^26+2*capA)*a+ 2*max (e x) 0 := by
        change membership l ≤ _
        rw [mem_parts]
        have hh := le_max_left (e x) 0
        change debit l/2-l.fee count ≤ _ at hh
        unfold capA at *; linarith
      have hr' := negative_square (-(e x))
      rw [neg_neg] at hr'
      have hr := le_max_right (e x) 0
      have hZ : 0 ≤ F x := l.positive_mem
      apply le_trans (pow_le_pow_left₀ hZ hWW 2)
      unfold capA; nlinarith [exp_nonneg (e x),
        sq_nonneg ((10^26+2*(10:ℝ)^16)*a-2*max (e x) 0)]
    apply le_trans (Ex_mono_mem _ H)
    rw [Ex_add,Ex_const,Ex_lmul]
    have Hh : s.actor.Ex (fun x => exp (e x)) ≤ 1 := half_debit_cap t h hm
    unfold limitC; norm_num at * <;> nlinarith
  change s.actor.Ex (fun x => F x^2) ≤ (limitC*a)^2 ∧ s.actor.Ex F ≤ limitC*a
  exact ⟨hf,by nlinarith [sq_Ex s.actor F,show 0 ≤ limitC*a by unfold limitC; positivity]⟩

lemma log_mass_budget :
    ∀ᶠ j : ℕ in atTop, ∀ M J : ℕ, ∀ s : Scene M, ∀ f : Grid M → ℝ,
      ∀ t : Road j M s, t.Trusted J f → 1/H j ≤ s.mass →
        t.expHike (fun l _ => (max (-log l.done.mass) 0)^2) ≤ (10*limitC*H j)^2 := by
  filter_upwards [mem_budget] with j hj M J s f t h hm
  let a := H j
  have hp : 0 < a := H_pos j
  have he : 1 ≤ a := H_ge j
  have hs : 0 < s.mass := lt_of_lt_of_le (by positivity : 0 < 1/a) hm
  have Hl : -log s.mass ≤ a := by
    have HH := log_le_log (by positivity : 0 < 1/a) hm
    rw [one_div,Real.log_inv] at HH
    linarith [log_le_sub_one_of_pos hp]
  have Hx (x : Grid M) (hx : 0 < s.actor x) :
      let l := t.hike x
      (max (-log l.done.mass) 0)^2 ≤ 3*a^2 + 3*l.membership^2 + 3*max (-l.like) 0 ^2 := by
    intro l; obtain ⟨_,_,_,h1,_,_⟩ := final_sound h hs hx
    have hP := l.positive_mem
    have hi := le_max_right (-l.like) 0
    have h := le_max_left (-l.like) 0
    have heq : max (-log l.done.mass) 0 ≤ a + l.membership + max (-l.like) 0 := by
      apply max_le <;> first | (dsimp only [l] at *; linarith)
    nlinarith [show 0 ≤ max (-log l.done.mass) 0 from le_max_right _ _,
      sq_nonneg (a-l.membership),sq_nonneg (a-max (-l.like) 0),sq_nonneg (l.membership-max (-l.like) 0)]
  have HH := (hj M J s f t h hs).1
  have HE := neg_like_budget t h hs
  unfold expHike at *
  apply le_trans (Ex_mono_mem _ Hx)
  rw [Ex_add,Ex_add,Ex_lmul,Ex_const,Ex_lmul,Ex_lmul]
  unfold limitC at *; nlinarith [show H j=a from rfl]

end Road
end FourierLLogL.Dyadic.Procedure

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Procedure_Counts
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # Expected starts, entropy and attempt counts -/

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic.Procedure
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal
variable {M J j : ℕ} {s : Scene M} {f : Grid M → ℝ}
open scoped Classical

namespace Road

lemma flat_finish (s : Scene M) (b : Bool) (f : Event j M → ℝ) :
    flatFee (.finish s b) f = 0 := by simp [flatFee,expHike,hike,fee,Ex_const]

lemma flat_push (v : Pace) (t : Road j M (s.pace v)) (f : Event j M → ℝ) :
    flatFee (.push s v t) f = f (Event.pace s v)+t.flatFee f := by
  simp_rw [flatFee,Ex_hike_push,fee_pre,expHike,Ex_add (f:=fun _ => f (Event.pace s v)),Ex_const]

lemma flat_fork (v : Turn j s) (t : ∀ b, Road j M (v.fork.dst b))
    (h : (.fork s v t : Road j M s).Trusted J f) (g : Event j M → ℝ) :
    flatFee (.fork s v t) g = v.fork.probs.Ex (fun b => g (.march s v b)+(t b).flatFee g) := by
  simp_rw [flatFee,Ex_hike_fork h,fee_pre,expHike,Ex_add,Ex_const]

lemma total_step (v : Turn j s) :
    v.fork.probs.Ex (fun b => exp (-likelihood (.march s v b))) ≤ 1 := by
  cases v with
  | ask u => simp [Event.likelihood, Ex_const]
  | move =>
    let Q := (step s).probs
    change Q.Ex (fun b => exp (-log (2*Q b))) ≤ 1
    have HH (b : Bool) : Q b * exp (-log (2*Q b)) ≤ 1/2 := by
      rcases eq_or_lt_of_le (Q.nonneg b) with H|H
      · rw [← H,zero_mul]; norm_num
      rw [Real.exp_neg,Real.exp_log (by positivity)]
      field_simp
      rfl
    unfold Ex; rw [Fintype.sum_bool]; linarith [HH true,HH false]

private lemma headroom_nonneg (x : ℝ) : 0 ≤ headroom x := by
  unfold headroom; linarith [Real.add_one_le_exp (-x)]

private lemma headroom_up {x : ℝ} (hx : log 2 ≤ x) : 1/10 ≤ headroom x := by
  unfold headroom
  let t := log 2
  have h0 : 63/100 ≤ t := by unfold t; linarith [log_two_gt_d9]
  have h1 := Real.add_one_le_exp (t-x)
  have he : exp (-x) = exp (t-x)/2 := by
    rw [sub_eq_add_neg,exp_add]; unfold t; rw [exp_log (by norm_num)]; ring
  rw [he]
  change t ≤ x at hx; linarith

private lemma startup_ok (s : Scene M) : 0 ≤ startup s ∧ startup s ≤ 2/10 := by
  unfold startup
  split_ifs <;> norm_num

lemma ticket_count (t : Road j M s) (h : t.Trusted J f)
    (hm : 0 < s.mass) (x : ℝ) (hX : 0 < s.norm → log s.mass - log s.norm ≤ x) :
    t.flatFee beginFee /10 ≤ t.flatFee likelihood + t.flatFee count /10 + headroom x + startup s := by
  classical
  induction t generalizing x with
  | finish s _ =>
    simp_rw [flat_finish] <;> linarith [headroom_nonneg x,(startup_ok s).1]
  | push s v t ih =>
    obtain ⟨ha,hb,hc,hd⟩ := h
    simp_rw [flat_push,Event.likelihood,Event.count,zero_add]
    have hM := pace_mass s v
    cases v with
    | cross =>
      have HH := ih hd (hM.symm ▸ hm) 0 (by simp [Scene.pace,out])
      have he : startup (s.pace .cross) ≤ startup s := by
        have Hs : s.live=true := hc.1
        simp [startup,Scene.pace,out,Hs]
        split_ifs <;> norm_num
      rw [headroom,neg_zero,exp_zero] at HH
      have := headroom_nonneg x
      change (0+_)/10 ≤ _
      linarith
    | renew =>
      have he : (s.pace .renew).norm=s.mass := rfl
      have HH := ih hd (hM.symm ▸ hm) 0 (by intro h; rw [he,hM,sub_self])
      rw [headroom,neg_zero,exp_zero] at HH
      change (1+_)/10 ≤ _
      by_cases H : s.norm=0
      · have Hs : startup s = startup (s.pace .renew)+1/10 := by
          unfold startup; rw [he,ite_eq_left H,ite_eq_right hm.ne']
          simp [Scene.pace, reset]
        linarith [headroom_nonneg x]
      have Hs : startup s = startup (s.pace .renew) := by
        unfold startup; rw [he,ite_eq_right H,ite_eq_right hm.ne']; rfl
      have hp := lt_of_le_of_ne ha.norm_ok (Ne.symm H)
      have HH' := log_le_log (show 0 < 2 *s.norm from by positivity) hc.2.le
      rw [log_mul (by norm_num) hp.ne'] at HH'
      have ht := headroom_up (x:=x) (by linarith [hX hp])
      linarith
  | fork s v t ih =>
    have ha := h.1
    have hρ := branchTrusted h
    have hc := h.2.1
    have hn : 0 < s.norm := by by_contra! he; apply hc.2.2; unfold enter; linarith
    let Q := v.fork.probs
    let L (b : Bool) := likelihood (.march s v b)
    have hx (b : Bool) (hb : 0 < Q b) :
        (t b).flatFee beginFee /10 ≤ (t b).flatFee likelihood + (t b).flatFee count /10 +
          headroom (x+L b) + startup (v.fork.dst b) := by
      have hp := (true_mass hρ).mp hb
      apply ih b (h.2.2.2 b) hp (x+L b)
      have HH := price_space v b hρ hm hb
      intro hy
      have he : (v.fork.dst b).norm=s.norm := by
        cases v with
        | move => rfl
        | ask u => cases b
                   · rfl
                   · exfalso; change (0:ℝ)<0 at hy; linarith
      rw [he]
      unfold L
      have ht := fee_bounds (.march s v b)
      unfold Event.memFee at HH
      linarith [ht.1,ht.2.1,hX hn]
    have hh : Q.Ex (fun b => headroom (x+L b)) ≤ Q.Ex L + headroom x := by
      have he (b : Bool) : headroom (x+L b) = (x+L b)+(exp (-x)*exp (-L b)-1) := by
        unfold headroom; rw [←exp_add]; ring_nf
      simp_rw [he,Ex_add,Ex_sub,Ex_lmul,Ex_const]
      have H : Q.Ex (fun b => exp (-L b)) ≤ 1 := total_step v
      unfold headroom; nlinarith [exp_pos (-x)]
    have HH : Q.Ex (fun b => startup (v.fork.dst b)) ≤ startup s + Q.Ex fun b =>
        count (.march s v b)/10 := by
      conv_rhs => lhs; rw [← Ex_const Q (startup s)]
      rw [← Ex_add]
      apply Ex_mono; intro b
      cases v with
      | move => simp [startup,Turn.fork,step,smaller,count]
      | ask u =>
        cases b <;> simp [startup,Turn.fork,toss,lose,win,hn.ne',count]
    simp_rw [flat_fork _ _ h]
    have ht := Q.Ex_mono_mem hx
    simp_rw [Ex_add] at *

    have hZ : v.fork.probs.Ex (fun b => beginFee (.march s v b)) = 0 := by
      simp only [beginFee,Ex_const]
    rw [hZ]
    simp_rw [div_eq_mul_inv,Ex_mul] at *
    unfold L Q at *
    norm_num at *
    linarith

lemma final_coarse :
    ∀ᶠ j : ℕ in atTop, ∀ M J : ℕ, ∀ s : Scene M, ∀ f : Grid M → ℝ,
      ∀ t : Road j M s, t.Trusted J f → 1/H j ≤ s.mass →
        t.flatFee likelihood ≤ 2*limitC * H j ∧
        t.flatFee count ≤ capA * H j ∧
        (s.norm=0 → t.flatFee beginFee ≤ 100*limitC*H j) := by
  filter_upwards [mem_budget,cutoff_log] with j hj h M J s f t hh hM
  have hp := H_pos j; have he := H_ge j
  have hm : 0 < s.mass := lt_of_lt_of_le (by positivity : 0 < 1/H j) hM
  have Hl := (hj M J s f t hh hm).2
  have hX : t.flatFee likelihood ≤ 2*limitC*H j := by
    have hQ (x : Grid M) (hx : 0 < s.actor x) : (t.hike x).fee likelihood ≤
        30000*H j+(t.hike x).membership := by
      let l := t.hike x
      obtain ⟨h1,h2,h3,h4,h5⟩ := final_sound hh hm hx
      have H₃ : log l.done.mass ≤ 20000*H j := (log_le_log h3 h1.budget).trans h
      have hz := log_le_log (by positivity : 0 < 1/H j) hM
      rw [one_div,Real.log_inv] at hz
      change l.like ≤ _ + l.membership
      change l.like = _ at h4
      linarith [log_le_sub_one_of_pos hp]
    unfold flatFee expHike
    apply (s.actor.Ex_mono_mem hQ).trans
    rw [Ex_add,Ex_const]; unfold expHike limitC at *; nlinarith
  have hY : t.flatFee count ≤ capA*H j := by
    have hQ (x : Grid M) (hx : 0 < s.actor x) : (t.hike x).fee count ≤ capA*H j := by
      obtain ⟨h1,h2,h3,h4,h5,_⟩ := final_sound hh hm hx
      linarith [h1.capital.under,Nat.cast_nonneg (α:=ℝ) s.fund.uses]
    unfold flatFee expHike; apply le_trans (s.actor.Ex_mono_mem hQ); rw [Ex_const]
  refine ⟨hX,hY, fun hn => ?_⟩
  have HZ := ticket_count t hh hm 0 (by simp [hn])
  rw [headroom,neg_zero,exp_zero] at HZ
  have hZ := (startup_ok s).2
  unfold limitC capA at *; linarith

end Road
end FourierLLogL.Dyadic.Procedure

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Procedure_Fisher
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic.Procedure
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal

variable {J M j : ℕ} {s : Scene M} {f : Grid M → ℝ}
open scoped Classical

/-- locally charge entropy to height. useful for static. -/
lemma local_deficit_dry (s : Scene M) {α : Type} [Fintype α] (P : Law α)
    (hp : s.here.ok M) (hh : 0 ≤ s.wage) (hm : 0 < s.mass)
    (d : ℝ) (h : ∀ x, s.wage x ≤ exp d) :
    deficit s (fun _ => P) ≤ d-log s.mass := by
  rw [deficit,privateH_const]
  let q := s.actor
  suffices H : levels s + q.Ex (fun x => log (q x)) ≤ d-log s.mass by
    change levels s - entropy q ≤ _
    unfold entropy crossE; rw [Ex_neg]; linarith
  rcases s with ⟨p,f,c,e,n⟩
  let s : Scene M := ⟨p,f,c,e,n⟩
  change levels s + _ ≤ _
  conv_lhs => lhs; rw [← Ex_const q (levels s)]
  rw [← Ex_add]
  refine le_trans (b:=q.Ex (fun _ => d-log s.mass)) (Ex_mono_mem _ fun x hx => ?_) (by rw [Ex_const])
  have hi := actor_def (s:=s) hp hh hm
  have ht : x ∈ p.block M := piece_support hp hi x hx
  have H (x' : Grid M) (hx' : x'∈p.block M) :
      log (p.dice M x') = -levels s := by
    have H1 : p.lev ≤ M := hp.2
    rw [dice_apply hp,ite_eq_left hx',
      log_mul (side_pos _).ne' (inv_pos.mpr p.len_pos).ne',levels,len]
    simp_rw [log_inv,side_pow_two, Real.log_inv,log_pow]
    dsimp [s]; rw [Nat.cast_sub H1]; ring
  have he : q x ≤ p.dice M x * exp d / s.mass := by
    rw [show q x = _ from hi x]
    unfold wt
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (h _) ((p.dice M).nonneg _)) hm.le
  have hi' : 0 < p.dice M x := (dice_positive hp).mpr ht
  have hc' := log_le_log hx he
  rw [log_div (mul_pos hi' (exp_pos _)).ne' hm.ne',log_mul hi'.ne' (exp_pos _).ne',
    log_exp,H _ ht] at hc'
  change levels s+log (q x) ≤ _
  linarith

lemma no_label (x : Grid M) : channel (0:Form M) x = uniform _ := by
  apply Law.ext; intro i
  rw [ch_K,K_eq,F_zero,form_zero,sub_zero,exp_zero,uniform_side,mul_one]

namespace Road

lemma one_split_price :
    ∀ᶠ j : ℕ in atTop, ∀ M J : ℕ, ∀ s : Scene M, ∀ f : Grid M → ℝ, ∀ v : Turn j s,
      ∀ t : (b : Bool) → Road j M (v.fork.dst b), Trusted J f (.fork s v t) →

      v.fork.probs.Ex (fun b =>
        givenD (v.fork.dst b) - 500*(v.fork.dst b).fund.spend +
        infoFee (.march s v b) - memFee (.march s v b)) ≤
          givenD s - 500*s.fund.spend := by
  filter_upwards [priced_change] with j hj M J s f v t h
  have hb := branchTrusted h
  obtain ⟨ha,hh,he,h⟩ := h
  have hL := hh.1.2.2
  let k := channel s.fund.mood
  cases v with
  | move =>
    have hx : s.here.lev < M := (rootSafe (h false)).within.2
    have hZ := space_deficit s k ha.within.1 hx ha.positive hL (by
      by_contra! hv; exact hh.2.2 (show enter s from by unfold enter; linarith))
    change (step s).probs.Ex (fun b => deficit (s.smaller b) k -
      500*s.fund.spend + _ - (0+0)) ≤ _
    simp only [add_zero,sub_zero,infoFee]
    rw [Ex_add,Ex_sub,Ex_const,Ex_const]
    unfold massInfo givenD k at *; linarith
  | ask u =>
    let v := toss s u
    let d (b : Bool) := deficit (v.dst b) k
    have hX (b : Bool) (hv : 0 < v.probs b) :
      givenD (v.dst b) - 500*(v.dst b).fund.spend ≤ d b - 500*s.fund.spend := by
      cases b with
      | false => exact le_rfl
      | true =>
        have hh := hj M J s f u ha (rootSafe (h true)) ((true_mass hb).mp hv) he.2
        change deficit (s.win u) (channel (u.next s.fund.mood)) -500*(s.fund.spend+u.credit) ≤
          deficit (s.win u) (channel s.fund.mood) - 500*s.fund.spend
        linarith
    let Q := v.probs
    have ht : Q.Ex (fun b => memFee (.march s (.ask u) b)) = Q.entropy := by
      unfold entropy crossE; congr 1
      funext b; cases b <;> simp [memFee,failFee,winFee,surprise] <;> rfl
    have hv := member_deficit s k u hb
    change Q.Ex (fun b => givenD (v.dst b) - 500*(v.dst b).fund.spend + infoFee (.march s (.ask u) b) - memFee (.march s (.ask u) b)) ≤ _
    rw [Ex_sub,Ex_add,ht]
    simp only [infoFee,Ex_const,add_zero]
    have HE := Q.Ex_mono_mem hX
    rw [Ex_sub (g:=fun _ => _)] at HE
    unfold Q at *; change _ ≤ deficit s k - _
    change v.probs.Ex d ≤ _ at hv
    rw [Ex_const] at HE; change v.probs.Ex d ≤ deficit s k + v.probs.entropy at hv
    linarith

lemma fisher_bound :
    ∀ᶠ j : ℕ in atTop, ∀ M J : ℕ, ∀ f : Grid M → ℝ,
      (∀ x, f x ≤ exp (height j)) →
      let s := beginPlay f true
      ∀ t : Road j M s, Trusted J f t → 1/Thermal.H j ≤ s.mass →
        t.flatFee infoFee ≤ limitC* height j := by
  filter_upwards [one_split_price,Fund.fund_est,mem_budget,hpoly limitC 1,Fund.envelope_scale]
    with j he hg hs hC ha M J f hF s t ht hm
  let a := Thermal.H j; let d := height j; let V := (10:ℝ)^19*d
  have HI (s : Scene M) (t : Road j M s) (h : t.Trusted J f) (hM : 0 < s.mass) :
      t.flatFee infoFee - t.flatFee memFee ≤ givenD s - 500*s.fund.spend + 500*V := by
    induction t with
    | finish s b =>
      have hh := h.1
      have hf := ((hg M).2 _ _ hh.capital).1
      simp_rw [flat_finish]
      have h1 : 0 ≤ givenD s := deficit_nonneg _ hh.within hh.positive hM _
      have h2 := hh.capital.solvent
      unfold reserve capA at h2
      unfold V d
      have he : 1 ≤ height j := ha.2.2.1
      linarith
    | push s v t ih =>
      have hi := ih h.2.2.2 (by rw [pace_mass]; exact hM)
      rw [flat_push,flat_push]
      simp only [infoFee,memFee, failFee,winFee,zero_add]
      cases v <;> exact hi
    | fork s v t ih =>
      let Q := v.fork.probs
      let F := fun b => givenD (v.fork.dst b)-500*(v.fork.dst b).fund.spend
      have hX (b : Bool) (hb : 0 < Q b) := ih b (h.2.2.2 b) ((true_mass (branchTrusted h)).mp hb)
      have hi := Q.Ex_mono_mem hX
      have hv := he M J s f v t h
      simp_rw [flat_fork _ _ h, Ex_add]
      change Q.Ex (fun b => F b + _ - _) ≤ _ at hv
      change Q.Ex _ ≤ Q.Ex (fun b => F b + _) at hi
      rw [Ex_sub _,Ex_add _ (g:=fun _ => _)] at hi
      rw [Ex_const] at hi
      rw [Ex_sub,Ex_add] at hv
      unfold Q at *; linarith
  have hp : 0 < a := H_pos _
  have hC' : limitC*a ≤ d := by simpa only [pow_one] using hC
  have hm' : 0 < s.mass := lt_of_lt_of_le (by positivity : 0<1/a) hm
  have hf := rootSafe ht
  have Ht : givenD s ≤ d+a := by
    change deficit s (channel 0) ≤ d+a
    rw [funext no_label]
    apply le_trans (local_deficit_dry s (uniform (Grid M)) hf.within hf.positive hm' d hF)
    have he := log_le_log (by positivity : 0<1/a) hm
    rw [one_div,log_inv] at he
    linarith [log_le_sub_one_of_pos hp]
  have HZ := HI _ _ ht hm'
  have hx := (hs M J s f t ht hm').2
  change t.flatFee memFee ≤ limitC*a at hx
  change _ ≤ _-500*0+_ at HZ
  change _ ≤ limitC*d
  unfold limitC V at *
  nlinarith

end Road
end FourierLLogL.Dyadic.Procedure

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Edges_Wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Complete spatial wires reading every bit to leaf -/
open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic.Procedure
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal

variable {J M j : ℕ} {s : Scene M} {f : Grid M → ℝ}
open scoped Classical

namespace Fork

lemma pitch_nonneg (q : Fork M) : 0 ≤ q.pitch := by
  unfold pitch; have h := entropy_le_log_card q.probs; simpa [sub_nonneg] using h

lemma pitch_eq (q : Fork M) : q.pitch=q.probs.Ex q.whistle := by
  unfold pitch entropy crossE whistle; rw [Ex_neg,sub_neg_eq_add]
  conv_lhs => lhs; rw [← Ex_const q.probs (log 2)]
  rw [← Ex_add]
  exact Ex_congr_mem _ fun i hi => (Real.log_mul (by norm_num) hi.ne').symm

lemma whistle_high (q : Fork M) (b : Bool) :
    max (q.whistle b) 0 ^2 ≤ 4*q.pitch := by
  let x := q.probs
  have H := bit_cost x
  unfold pitch whistle
  change max (log (2*x b)) 0 ^2 ≤ 4*(log 2-x.entropy)
  apply le_trans (b:=(x false-x true)^2) _ H
  by_cases hi : x b=0
  · simp [hi,sq_nonneg]
  have he := log_le_sub_one_of_pos (mul_pos (by norm_num : (0:ℝ)<2)
    ((x.nonneg b).lt_of_ne (Ne.symm hi)))
  have hj : x true+x false=1 := by simpa [Fintype.sum_bool] using x.total
  rw [max_def]
  split_ifs with h
  · simp [sq_nonneg]
  cases b
  · have hE : 2*x false-1=x false-x true := by linarith
    rw [hE] at he; nlinarith
  · have hE : 2*x true-1= -(x false-x true) := by linarith
    rw [hE] at he; nlinarith

end Fork

namespace Pulse
lemma signal_nonneg (e : Pulse M) : 0 ≤ e.signal := pitch_nonneg _
end Pulse

namespace Wire

lemma Valid.atSrc {s : Scene M} {t : Wire M s} {a : Bool} (h : t.Valid a) :
    ReadyAt s := by cases t <;> exact h.1

lemma linkEx {s : Scene M} (v : Bool) (k : ∀ b, Wire M (s.smaller b))
    (t : List (Pulse M) → Grid M → ℝ) (h : (step s).TrueLaw) :
    s.actor.Ex (fun x => t ((Wire.link s v k).read x) x) = (step s).probs.Ex (fun b =>
      (s.smaller b).actor.Ex fun x => t (⟨s,v,b⟩::(k b).read x) x) := by
  let f := fun (b : Bool) x => t (⟨s,v,b⟩::(k b).read x) x
  exact (expect_bit h f).symm

lemma spotEx {s : Scene M} (u : TossUp s) (k : ∀ b, Wire M (u.dst b)) (t : List (Pulse M) → Grid M → ℝ)
    (h : u.snip.TrueLaw) :
    s.actor.Ex (fun x => t ((Wire.spot s u k).read x) x) = u.snip.probs.Ex (fun b =>
      (u.dst b).actor.Ex fun x => t ((k b).read x) x) := by
  let f := fun (b : Bool) x => t ((k b).read x) x
  exact (expect_bit h f).symm

lemma fee_stay {s : Scene M} (v : Pace) (k : Wire M (s.pace v)) (f : Pulse M → ℝ) :
    (Wire.stay s v k).expenditure f = k.expenditure f := by cases v <;> rfl

lemma fee_spot {s : Scene M} (u : TossUp s) (k : ∀ b, Wire M (u.dst b)) (f : Pulse M → ℝ)
    (h : u.snip.TrueLaw) :
    (Wire.spot s u k).expenditure f = u.snip.probs.Ex (fun b => (k b).expenditure f) :=
  spotEx u k (fun l _ => (l.map f).sum) h

lemma fee_link {s : Scene M} (v : Bool) (k : ∀ b, Wire M (s.smaller b)) (f : Pulse M → ℝ)
    (h : (step s).TrueLaw) :
    (Wire.link s v k).expenditure f = (step s).probs.Ex (fun b => f ⟨s,v,b⟩+(k b).expenditure f) := by
  have hh := linkEx v k (fun l _ => (l.map f).sum) h
  simp_rw [List.map_cons,List.sum_cons,Ex_add,Ex_const] at hh
  unfold expenditure
  rw [hh, Ex_add]


end Wire
end FourierLLogL.Dyadic.Procedure

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Edges_Window
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # Cost of an observed boundary window -/
open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic.Procedure
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal

namespace Wire
variable {M : ℕ} {s : Scene M} {t : Wire M s}
open scoped Classical

private lemma spotted_equal {s : Scene M} (h : ReadyAt s) (hm : 0 < s.mass)
    (q : Grid M → Prop) (hq : spotted q s.here.lev) :
    s.actor.prob q = (s.here.dice M).prob q := by
  let c := s.here.start M
  have hc : c∈s.here.block M := start_mem h.1.1 h.1.2
  have hh (P : Law (Grid M)) (hp : ∀ x, 0 < P x → x∈s.here.block M) :
      P.prob q = if q c then 1 else 0 := by
    unfold prob
    conv_rhs => rw [← Ex_const P (if q c then 1 else 0)]
    refine Ex_congr_mem _ fun x hx => ?_
    have H := hq _ rfl _ (hp x hx) _ hc
    by_cases hv : q c <;> simp [hv,H]
  exact (hh _ (piece_support h.1 (actor_def h.1 h.2 hm))).trans (hh _
    (fun x hx => (dice_positive h.1).mp hx)).symm

private lemma present {s : Scene M} (t : Wire M s) {a : Bool} (h : t.Valid a)
    (hm : 0 < s.mass) (n : ℕ) (hn : s.here.lev+n ≤ M) (q : Grid M → Prop)
    (hq : spotted q (s.here.lev+n)) :
    s.actor.Ex (fun x => fairValue q n (t.read x) x) ≤ (s.here.dice M).prob q := by
  classical
  induction t generalizing n a with
  | term s =>
    obtain ⟨hh,he⟩ := h
    have H : n = 0 := by omega
    subst n
    simp only [Nat.add_zero] at hq
    rw [← spotted_equal hh hm _ hq]
    unfold prob; simp only [fairValue,coverL,List.take_zero,List.map_nil,List.sum_nil,
      neg_zero,exp_zero]; exact le_rfl
  | stay s v k ih =>
    cases v <;> exact ih h.2 hm n hn hq
  | spot s u k ih =>
    obtain ⟨ha,h2,hH,hk⟩ := h
    have he := hH hm
    rw [spotEx u k (fairValue q n) he]
    rw [← Ex_const u.snip.probs ((s.here.dice M).prob q)]
    apply Ex_mono_mem
    intro b hb
    have hx := ih b (hk b) ((true_mass he).mp hb) n
      (by rw [h2 b]; exact hn) (by rw [h2 b]; exact hq)
    rw [h2 b] at hx
    exact hx
  | link s g k ih =>
    obtain ⟨ha,hG,hV,hk⟩ := h
    have he : (step s).TrueLaw := step_true ha.1.1 hG ha.2 hm
    cases n with
    | zero =>
      simp only [Nat.add_zero] at hq
      rw [← spotted_equal ha hm _ hq]
      unfold prob; simp only [fairValue,coverL,List.take_zero,List.map_nil,List.sum_nil,
        neg_zero,exp_zero]; exact le_rfl
    | succ n =>
      rw [linkEx g k (fairValue q (n+1)) he]
      let P := (step s).probs
      let V (b) := (s.smaller b).actor
      let Z (b) := fun x => fairValue q (n+1) (⟨s,g,b⟩::(k b).read x) x
      have HE (b : Bool) :
          P b * (V b).Ex (Z b) ≤ (1/2)*(s.smaller b |>.here.dice M).prob q := by
        rcases eq_or_lt_of_le (P.nonneg b) with hi|hi
        · rw [← hi,zero_mul]
          apply mul_nonneg (by norm_num) (prob_nonneg _ _)
        have hP : (s.smaller b).here.lev+n=s.here.lev+(n+1) := by cases b <;>
          simp [smaller,child,L,R,add_comm n,add_assoc]
        have H := ih b (hk b) ((true_mass he).mp hi) n (by rw [hP]; exact hn)
          (by rw [hP]; exact hq)
        have hZ (x : Grid M) : Z b x =
            (2*P b)⁻¹ * fairValue q n ((k b).read x) x := by
          unfold Z fairValue; split_ifs
          · unfold coverL; simp only [List.take_succ_cons,List.map_cons,List.sum_cons, Pulse.realized]
            rw [show -(whistle _ _+_)= -whistle (step s) b + -coverL n ((k b).read x) by
              unfold coverL; ring,exp_add,Real.exp_neg,whistle,exp_log (by change 0< 2* P b; positivity)]
            rfl
          · ring

        rw [funext hZ,Ex_lmul, ← mul_assoc]
        rw [show P b*(2*P b)⁻¹=1/2 by field_simp]
        exact mul_le_mul_of_nonneg_left H (by norm_num)
      change P.Ex (fun b => (V b).Ex (Z b)) ≤ _
      rw [Ex,Fintype.sum_bool]
      apply (add_le_add (HE true) (HE false)).trans
      unfold prob
      rw [dice_child s.here ha.1.1 hG]
      simp only [smaller,child]
      linarith

private lemma distance_scale (i : ℕ) (main : Bool) :
    exp ((reach i)*log 2/2)*(4*side (reach i)) ≤ gateWidth main i/4 := by
  let n := 40+4*i
  have hi : reach i = 2*n := by unfold reach n; omega
  have hE :
      exp (((reach i):ℝ)*log 2/2)*(4*side (reach i)) = 4 * side n := by
    rw [hi,Nat.cast_mul,Nat.cast_ofNat,show 2*(n:ℝ)*log 2/2=log (2^n) by rw [log_pow]; ring,
       exp_log (by positivity : 0 < (2:ℝ)^n)]
    unfold side
    rw [mul_comm 2 n,pow_mul,one_div,inv_pow]
    field_simp
  rw [hE]
  have he : side n = side 40 * side i ^ 4 := by
    unfold n side; rw [pow_add,mul_comm 4 i,pow_mul]
  unfold gateWidth; rw [he]
  have hQ : side i^4 ≤ side i^2 :=
      pow_le_pow_of_le_one (side_pos _).le (side_le _) (by omega)
  have h₂ : side i^2 ≤ side i := by
    simpa using pow_le_pow_of_le_one (side_pos i).le (side_le i) (by omega : 1 ≤ 2)
  split <;> norm_num [side] at * <;> nlinarith

theorem mark_chance {s : Scene M} (t : Wire M s) {a : Bool} (h : t.Valid a)
    (hm : 0 < s.mass) (ht : ¬ enter s) (main : Bool) (i : ℕ) (hh : hazard s main i) :
    let P := s.actor
    P.prob (flanked s.here i) ≤ 2*P.prob (fun x => startMark i (t.read x)) := by
  obtain ⟨hx1,hx2⟩ := h.atSrc
  obtain ⟨hi,hj,hc⟩ := hazard_rule hx1 hx2 hm ht hh
  let q := flanked (M:=M) s.here i
  let n := reach i; let r := n * log 2/2
  intro P
  have HH := present t h hm n hi q (flanked_at _ _)
  have H₁ := HH.trans (flank_prob _ hx1.1 i hi)
  let f := fun x => fairValue q n (t.read x) x
  let b := fun x => startMark i (t.read x)
  let F (x) := if b x then (1:ℝ) else 0
  have H :
      P.prob q ≤ P.prob b + exp r*P.Ex f := by
    unfold prob
    rw [← Ex_lmul, ← Ex_add]
    refine Ex_mono _ fun x => ?_
    unfold f fairValue
    by_cases h1 : q x
    · simp only [h1,ite_true, if_true]
      split_ifs with H
      · have H : 0 ≤ exp r * exp (-coverL n (t.read x)) := by positivity
        linarith
      rw [zero_add,← exp_add]; apply Real.one_le_exp
      change ¬ r ≤ coverL n (t.read x) at H; linarith
    simp only [h1,ite_false, if_false]; split_ifs <;> norm_num
  have hT : exp r * P.Ex f ≤ gateWidth main i /4 :=
    (mul_le_mul_of_nonneg_left H₁ (exp_nonneg _)).trans (distance_scale i main)
  change gateWidth main i/2 ≤ P.prob q at hc
  change P.prob q ≤ 2*P.prob b
  linarith

end Wire
end FourierLLogL.Dyadic.Procedure

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Edges_Intervals
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Charging marked intervals on the path -/
open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section

namespace OAI

namespace FourierLLogL.Dyadic.Procedure.Wire
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Pulse
open scoped Classical

variable {M J j : ℕ} {s : Scene M}

lemma due_nonneg (K : ℕ) (e : Pulse M) : 0 ≤ due K e := by
  unfold due; split_ifs; exact signal_nonneg _; exact le_rfl

lemma faded (l : List (Pulse M)) (h : fading l false) :
    ∀ e∈l, e.active=false := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨h,hl⟩ := h
    have he : i.active=false := by cases H:i.active <;> simp_all
    rw [he] at hl
    intro j hj; rcases List.mem_cons.mp hj with H|H; exact H.symm ▸ he; exact ih hl j H

lemma fades (t : Wire M s) {a : Bool} (h : t.Valid a) (x : Grid M) :
    fading (t.read x) a := by
  induction t generalizing a with
  | term => trivial
  | stay s v t ih => exact ih h.2
  | spot s u k ih => exact ih _ (h.2.2.2 _)
  | link s v k ih => exact ⟨h.2.2.1, ih _ (h.2.2.2 _)⟩

private lemma mark_rent (l : List (Pulse M)) (i : ℕ) (ht : startMark i l) :
    (reach i:ℝ) ≤ 64 * (((l.take (reach i)).map Pulse.signal).sum) := by
  let n := reach i; let L := l.take n
  let f := fun e : Pulse M => max e.realized 0
  have hf (e) : f e^2 ≤ 4*e.signal := whistle_high _ _
  have hQ (l : List (Pulse M)) :
      ((l.map f).sum)^2 ≤ l.length*(4:ℝ)*((l.map Pulse.signal).sum) := by
    have HH (z : List (Pulse M)) :
        0 ≤ (z.map Pulse.signal).sum ∧
        ((z.map f).sum)^2 ≤ z.length*(4:ℝ)*((z.map Pulse.signal).sum) := by
      induction z with
      | nil => simp
      | cons i z ih =>
        obtain ⟨ha,hb⟩ := ih
        simp only [List.sum_cons,List.map_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
        refine ⟨add_nonneg (signal_nonneg _) ha,?_⟩
        let m := (z.length:ℝ)
        let a := (z.map Pulse.signal).sum
        let b := (z.map f).sum
        change b^2 ≤ m*4*a at hb
        change (f i+b)^2 ≤ (m+1)*4*(i.signal+a)
        have hv : 0 ≤ m := by unfold m; positivity
        have HH : 2*f i*b ≤ 4*(a + m*i.signal) := by
          rcases eq_or_lt_of_le hv with hi|hi
          · have hx : b=0 := by nlinarith
            rw [← hi,hx]; linarith
          have he := hf i
          by_contra! h
          have hX := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ m^2)
          have hZ := mul_lt_mul_of_pos_left h hi
          nlinarith [sq_nonneg (m*f i-b)]
        nlinarith [hf i]
    exact (HH l).2
  have H (a : List (Pulse M)) : (a.map Pulse.realized).sum ≤ (a.map f).sum := by
    induction a with
    | nil => exact le_rfl
    | cons i a hi =>
      simp only [List.sum_cons,List.map_cons]
      exact add_le_add (le_max_left _ _) hi
  have hx := H L; have he := hQ L
  change ↑n*log 2/2 ≤ (L.map Pulse.realized).sum at ht
  have hn : (0:ℝ)< n := by unfold n; exact_mod_cast reach_pos i
  have hb : (0.5:ℝ) ≤ log 2 := by linarith [log_two_gt_d9]
  let a := (L.map Pulse.signal).sum
  have hh : (L.length:ℝ) ≤ n := by unfold L; simp
  have ha : 0 ≤ a := List.sum_nonneg (by intro i hi; rcases List.mem_map.mp hi with ⟨x,_,rfl⟩; exact signal_nonneg x)
  change (n:ℝ) ≤ 64*a
  change _ ≤ _*4*a at he
  have hE : (n:ℝ)/4 ≤ (L.map f).sum := by nlinarith
  have hY : ((n:ℝ)/4)^2 ≤ (n:ℝ)*4*a := (pow_le_pow_left₀ (by positivity) hE 2).trans (he.trans (by gcongr))
  nlinarith

private lemma fades_suffix (l l' : List (Pulse M)) {a : Bool} (h : fading (l++l') a) :
    (∃ b, fading l' b) ∧ ((∃ i∈l, i.active=false) → fading l' false) := by
  induction l generalizing a with
  | nil =>
    refine ⟨⟨a,h⟩,?_⟩; simp
  | cons i l ih =>
    change (_→_)∧fading (l++l') i.active at h
    obtain ⟨hh,hx⟩ := ih h.2
    refine ⟨hh,?_⟩
    rintro ⟨x,hx',hf⟩
    rcases List.mem_cons.mp hx' with H|H; subst x
    · have he (l l' : List (Pulse M)) : fading (l++l') false → fading l' false := by
        induction l with
        | nil => exact fun h => h
        | cons i l ih =>
          rintro ⟨h,h'⟩
          apply ih
          have hh : i.active=false := by cases H : i.active <;> simp_all
          exact hh ▸ h'
      exact he l l' (hf ▸ h.2)
    exact hx ⟨x,H,hf⟩

theorem mark_intervals (p : Policy M) (t : Wire M s) {a : Bool} (h : t.Valid a)
    (K : ℕ) (hk : ∀ x : Scene M, K=0 ∨ reach (p x) ≤ K) (x : Grid M) :
      (labels p (t.read x):ℝ) ≤ 64*(((t.read x).map (due K)).sum) + K := by
  have hv0 (z : List (Pulse M)) : 0 ≤ (z.map (due K)).sum :=
    List.sum_nonneg (by intro i hi; rcases List.mem_map.mp hi with ⟨x,_,rfl⟩; exact due_nonneg K x)
  have hc : ∀ k : ℕ, ∀ (l : List (Pulse M)), l.length=k → ∀ a, fading l a →
      (labels p l:ℝ) ≤ 64*((l.map (due K)).sum) + K := by
    intro k; induction k using Nat.strong_induction_on with
    | h k ih =>
    intro l hl a ha
    cases l with
    | nil => simp [labels]
    | cons e l =>
      let Z := e::l
      rcases ha with ⟨H,hh⟩
      by_cases ht : e.active=true ∧ startMark (p e.scene) (e::l)
      · let n := reach (p e.scene)
        let U := Z.take n; let V := Z.drop n
        have hE : U ++ V= Z := List.take_append_drop n Z
        have he : V.length < k := by
          have h1 : 0 < n := reach_pos _
          change (e::l).length=k at hl; unfold V Z; rw [List.length_drop]
          simp only [List.length_cons] at *; omega
        have hT : (labels p Z:ℝ) ≤ (U.length:ℝ)+labels p V := by
          have hh (l : List (Pulse M)) :
              labels p (l++V) ≤ l.length+labels p V := by
            induction l with
            | nil => simp
            | cons i l ih =>
              change tags p i (l++V) + labels p (l++V) ≤ _
              have ht : tags p i (l++V) ≤ 1 := by unfold tags; split_ifs <;> omega
              simp only [List.length_cons]
              omega
          have H := hh U; rw [hE] at H
          exact_mod_cast H
        have hx1 := mark_rent (e::l) _ ht.2
        have HX : fading Z a := ⟨H,hh⟩
        rw [← hE] at HX
        obtain ⟨⟨b,hx⟩,hx'⟩ := fades_suffix U V HX
        have hz : (Z.map (due K)).sum = (U.map (due K)).sum + (V.map (due K)).sum :=
          calc
            _ = ((U++V).map (due K)).sum := by rw [hE]
            _ = _ := by simp
        have hn : (U.length:ℝ) ≤ n := by simp [U]
        change (labels p Z:ℝ) ≤ 64* (Z.map (due K)).sum + K
        rw [hz]
        by_cases HH : ∀ y∈U, K=0 ∨ y.active=true
        · have hhi := ih _ he V rfl b hx
          change (n:ℝ) ≤ 64*(U.map Pulse.signal).sum at hx1
          have hQ : U.map (due K) = U.map Pulse.signal :=
            List.map_congr_left (fun i hi => ite_eq_left (HH i hi))
          rw [hQ]
          linarith
        push Not at HH
        obtain ⟨i,hi,hK,hi'⟩ := HH
        have hk : (n:ℝ) ≤ K := by
          exact_mod_cast ((hk _).resolve_left hK : n ≤ K)
        have hi'' : fading V false :=
          hx' ⟨i,hi,by cases H:i.active <;> simp_all⟩
        have hj (l : List (Pulse M)) (hh : ∀ i∈l,i.active=false) : labels p l=0 := by
          induction l with
          | nil => rfl
          | cons i l ih =>
            have he : i.active=false := hh i List.mem_cons_self
            have hV := ih fun i hi => hh i (List.mem_cons_of_mem _ hi)
            simp [labels, tags,hV, he]
        rw [hj _ (faded V hi''),Nat.cast_zero] at hT
        linarith [hv0 V,hv0 U]
      have HE : tags p e l=0 := ite_eq_right ht
      have h1 := ih _ (by rw [List.length_cons] at hl; omega : l.length < k) l rfl _ hh
      simp only [labels,HE,zero_add,List.map_cons,List.sum_cons]
      linarith [due_nonneg K e]
  exact hc _ (t.read x) rfl a (t.fades h x)

end FourierLLogL.Dyadic.Procedure.Wire

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Edges_Charge
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The unlabelled entropy charge inequality -/
open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section

namespace OAI

namespace FourierLLogL.Dyadic.Procedure.Wire
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Pulse
variable {M : ℕ} {s : Scene M}
open scoped Classical

private lemma mark_total {p : Policy M} (main : Bool) (w : Wire M s) {a : Bool}
    (h : w.Valid a) (hm : 0 < s.mass) :
    w.expenditure (toll p main) ≤ 2*s.actor.Ex (fun x => labels p (w.read x)) := by
  induction w generalizing a with
  | term => simp [expenditure,read,Ex_const,labels]
  | stay s v w ih =>
    rw [fee_stay]
    cases v <;> exact ih h.2 hm
  | spot s u k ih =>
    have hh := h.2.2.1 hm
    have h1 := spotEx u k (fun z _ => (labels p z:ℝ)) hh
    rw [fee_spot _ _ _ hh,h1,← Ex_lmul]
    apply Ex_mono_mem _
    exact fun b hb => ih b (h.2.2.2 _) ((true_mass hh).mp hb)
  | link s v k ih =>
    obtain ⟨he,hh,hx,hk⟩ := h
    have hf := step_true he.1.1 hh he.2 hm
    let P := (step s).probs; let T := s.actor
    let F (b : Bool) := (k b).expenditure (toll p main)
    let L := Wire.link s v k
    let Q (b : Bool) := (s.smaller b).actor
    have ht (b : Bool) (hp : 0 < P b) :
        F b ≤ 2*(Q b).Ex (fun x => (labels p ((k b).read x):ℝ)) :=
      ih b (hk _) ((true_mass hf).mp hp)
    let Y (b : Bool) : Pulse M := ⟨s,v,b⟩
    let B := if v = true ∧ ¬ s.enter then s.norm/s.mass * surcharge s main (p s) else 0
    have hT (b) : toll p main (Y b) = B := rfl
    let x1 (b : Bool) (i : Grid M) : ℝ := ↑(tags p (Y b) ((k b).read i))
    let x2 (b : Bool) (i : Grid M) : ℝ := ↑(labels p ((k b).read i))
    have Hx : T.Ex (fun i => (labels p (L.read i):ℝ)) =
        P.Ex (fun b => (Q b).Ex (x1 b)+(Q b).Ex (x2 b)) := by
      unfold T L; rw [linkEx v k (fun z _ => (labels p z:ℝ)) hf]
      unfold P Q; simp only [labels,Nat.cast_add]
      simp_rw [Ex_add]; rfl
    have H₁ : B ≤ 2*P.Ex (fun b => (Q b).Ex (x1 b)) := by
      have hp1 : 0 ≤ 2*P.Ex (fun b => (Q b).Ex (x1 b)) := by
        apply mul_nonneg (by norm_num)
        exact Ex_nonneg _ fun i => Ex_nonneg _ fun j => by unfold x1; positivity
      dsimp only [B]
      split_ifs with hv
      · obtain ⟨hv,hE⟩ := hv
        cases ha : decide (hazard s main (p s))
        · rw [surcharge,ite_eq_right (of_decide_eq_false ha),mul_zero]; exact hp1
        have hi := of_decide_eq_true ha
        rw [surcharge,ite_eq_left hi,(hazard_rule he.1 he.2 hm hE hi).2.1]
        have Hh : L.Valid a := ⟨he,hh,hx,hk⟩
        apply (mark_chance L Hh hm hE main (p s) hi).trans
        refine mul_le_mul_of_nonneg_left (le_of_eq ?_) (by norm_num)
        unfold prob
        rw [linkEx v k (fun z i => if startMark (p s) z then (1:ℝ) else 0) hf]
        unfold P Q
        congr 1; funext b; refine congrArg (Q b).Ex ?_
        funext i
        unfold x1 tags Y
        simp [hv]
      exact hp1
    rw [fee_link v k _ hf,Ex_add]
    change P.Ex (fun b => toll p main (Y b))+P.Ex F ≤ _
    simp_rw [hT,Ex_const]
    change _ ≤ 2*T.Ex (fun i => (labels p (L.read i):ℝ))
    rw [Hx,Ex_add,mul_add]
    apply add_le_add H₁
    rw [← Ex_lmul]; exact Ex_mono_mem _ ht

/-- All length charge or the version using trailing K. -/
theorem edge_total (p : Policy M) (main : Bool) (t : Wire M s) {a : Bool}
    (h : Valid t a) (hm : 0 < s.mass) (K : ℕ) (hk : ∀ x : Scene M, K=0 ∨ reach (p x) ≤ K) :
    t.expenditure (toll p main) ≤ 128*t.expenditure (due K)+2*K := by
  apply le_trans (mark_total main t h hm)
  have H := s.actor.Ex_mono (mark_intervals p t h K hk)
  rw [Ex_add,Ex_lmul,Ex_const] at H
  unfold expenditure
  linarith

end FourierLLogL.Dyadic.Procedure.Wire

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Edges_Extended
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Full extensions and their bill -/
open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic.Procedure.Wire
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Pulse
variable {M J j : ℕ} {s : Scene M}
open scoped Classical

lemma extra_ok (s : Scene M) (n : ℕ) (a : Bool) (h : ReadyAt s) (hn : s.here.lev+n=M) :
    Valid (extra s n) a := by
  induction n generalizing s a with
  | zero => exact ⟨h,hn⟩
  | succ n ih =>
    have hp : s.here.lev < M := by omega
    refine ⟨h,hp,fun he => False.elim (by simp at he),fun b => ih _ _ ?_ ?_⟩
    · exact ⟨child_ok _ h.1.1 hp b,h.2⟩
    have hh := child_depth s.here b
    change (s.here.child b).lev+n=M; omega

lemma extraDebt (s : Scene M) (n : ℕ) : spotDebt (extra s n) = 0 := by
  induction n generalizing s with
  | zero => simp [extra,spotDebt]
  | succ n ih => simp [extra,spotDebt,ih,Ex_const]

lemma due_all (t : Wire M s) (a : Bool) (h : Valid t a) (hm : 0 < s.mass) :
    t.expenditure (due 0) ≤ levels s - s.actor.entropy + t.spotDebt := by
  let unit := fun _ : Grid M => uniform Unit
  have h1 (v : Fork M) (ht : v.TrueLaw) :
      v.probs.Ex (fun b => (v.dst b).actor.entropy) =
        v.src.actor.entropy - v.probs.entropy := by
    have he := conditioned_balance unit v ht
    have hx : sideH v unit = v.probs.entropy := by
      let P := v.src.actor.tensorP (uniform Unit)
      let q := fun i : Grid M × Unit => v.bit i.1
      have HS : P.send q = v.probs := by
        have HH := P.send_send Prod.fst v.bit
        rw [send_fst_tensorP] at HH; exact HH.symm
      have hh : (Prod.snd : Grid M × Unit → Unit)=fun _ => () := rfl
      change P.Hcond q Prod.snd=_
      rw [Hcond_right_partition (Z:=fun _ => ()) _ _ (fun i j => by simp)]
      rw [Hcond_constant, Law.H, HS]
    simp only [unit, privateH_const] at he
    unfold unit at hx; linarith
  induction t generalizing a with
  | term =>
    simp only [spotDebt,expenditure,read,List.map_nil,List.sum_nil,Ex_const]
    have hx := cap_entropy _ h.1.1 h.1.2 hm
    linarith
  | stay s v k ih =>
    rw [fee_stay]
    cases v <;> exact ih _ h.2 hm
  | spot s u k ih =>
    obtain ⟨hs,hS,hv,h⟩ := h
    let v := u.snip
    have hb := hv hm
    rw [fee_spot _ _ _ hb,spotDebt]
    have Hx (b : Bool) (hx : 0 < v.probs b) := ih b _ (h _) ((true_mass hb).mp hx)
    have HH := v.probs.Ex_mono_mem Hx
    have hl (b) : levels (u.dst b)=levels s := by unfold levels; rw [hS]
    rw [Ex_add,Ex_sub] at HH
    simp_rw [hl,Ex_const] at HH
    have h1 := h1 v hb
    change v.probs.Ex (fun b => (u.dst b).actor.entropy) =s.actor.entropy-v.probs.entropy at h1
    unfold v at *; linarith
  | link s v k ih =>
    obtain ⟨hs,hS,hv,h⟩ := h
    let U := step s
    have hb := step_true hs.1.1 hS hs.2 hm
    rw [fee_link v k _ hb,spotDebt]
    have Hx (b : Bool) (hx : 0 < U.probs b) := ih b _ (h _) ((true_mass hb).mp hx)
    have Hh := U.probs.Ex_mono_mem Hx
    simp_rw [due,true_or, ite_true]
    rw [Ex_add]
    simp_rw [signal,Ex_const]
    rw [Ex_add,Ex_sub] at Hh
    simp_rw [levels_child _ hS,Ex_const] at Hh
    have hh := h1 U hb
    change U.probs.Ex (fun b => (s.smaller b).actor.entropy)=s.actor.entropy-U.probs.entropy at hh
    unfold pitch; unfold U at *
    linarith

lemma tape_ok (t : Road j M s) {f : Grid M → ℝ} (h : Trusted J f t) :
    (tape t).Valid true := by
  have he (s : Scene M) (h : s.Safe j J f) : ReadyAt s := ⟨h.within,h.positive⟩
  induction t with
  | finish =>
    exact extra_ok _ _ _ (he _ h.1) (by rw [Nat.add_sub_of_le h.1.within.2])
  | push s v k ih => exact ⟨he _ h.1,ih h.2.2.2⟩
  | fork s v k ih =>
    have H := branchTrusted h
    obtain ⟨hs,hb,hv,h⟩ := h
    cases v with
    | ask u => exact ⟨he _ hs,fun b => by cases b <;> rfl,fun _ => H,fun b => ih b (h _)⟩
    | move => exact ⟨he _ hs,(rootSafe (h false)).within.2,id,fun b => ih b (h _)⟩

lemma debt_like (t : Road j M s) {f : Grid M → ℝ} (h : Trusted J f t) (hm : 0 < s.mass) :
    (tape t).spotDebt = t.flatFee memFee := by
  induction t with
  | finish s b => rw [flat_finish]; exact extraDebt _ _
  | push s v k ih =>
    rw [flat_push]; simp only [memFee,winFee,failFee,zero_add]; apply ih h.2.2.2
    rw [pace_mass]; exact hm
  | fork s v k ih =>
    have hh := flat_fork v k h memFee
    have H := branchTrusted h
    have ht : v.fork.probs.Ex (fun b => (tape (k b)).spotDebt) =
        v.fork.probs.Ex (fun b => (k b).flatFee memFee) :=
        Ex_congr_mem _ fun b hb => ih b (h.2.2.2 b) ((true_mass H).mp hb)
    rw [hh,Ex_add,← ht]
    cases v with
    | move => simp [tape,spotDebt,memFee,winFee,failFee,Turn.fork,Ex_const]; rfl
    | ask u =>
      let P := (toss s u).probs; let v : Procedure.Turn j s := .ask u
      have HE : P.Ex (fun b => memFee (.march s v b))=P.entropy := by
        unfold entropy crossE; congr 1; funext b; cases b <;> simp [memFee,winFee,failFee,surprise,v] <;> rfl
      change P.entropy + P.Ex _ = P.Ex (fun b => memFee (.march s v b))+P.Ex _
      rw [HE]; rfl


lemma extra_bill (s : Scene M) (n : ℕ) (f : Pulse M → ℝ) (h : ∀ e : Pulse M, e.active=false → f e=0)
    (hs : ReadyAt s) (_hm : 0 < s.mass) (hn : s.here.lev+n = M) :
    expenditure (extra s n) f = 0 := by
  let t := extra s n
  unfold expenditure
  have he (x : Grid M) :
      ((t.read x).map f).sum=0 := by
    have h1 := faded _ (fades _ (extra_ok s n false hs hn) x)
    apply List.sum_eq_zero
    intro i hi; obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi; exact h _ (h1 _ hj)
  change _ = _
  change s.actor.Ex (fun x => _) = _
  simp_rw [show (fun x : Grid M => ((read (extra s n) x).map f).sum)=(fun _ => 0) from funext he]
  rw [Ex_const]

lemma active_charge (F : Pulse M → ℝ) (hF : ∀ i : Pulse M, i.active=false → F i=0)
    (g : Event j M → ℝ) (ha : ∀ s v, g (Event.pace s v)=0)
    (hb : ∀ (s : Scene M) (u : Update j M s.here) b, g (.march s (.ask u) b)=0)
    (hg : ∀ s, 0 < s.mass →
      (step s).probs.Ex (fun b => g (.march s .move b)) =
        (step s).probs.Ex (fun b => F ⟨s,true,b⟩))
    (t : Road j M s) {f : Grid M → ℝ} (h : Trusted J f t) (hm : 0 < s.mass) :
    (tape t).expenditure F=t.flatFee g := by
  induction t with
  | finish =>
    rw [flat_finish]
    exact extra_bill _ _ F hF (Valid.atSrc (tape_ok _ h)) hm (by rw [Nat.add_sub_of_le h.1.within.2])
  | push s v k ih =>
    rw [flat_push,ha,zero_add]
    rw [tape,fee_stay]; exact ih h.2.2.2 (by rw [pace_mass]; exact hm)
  | fork s v k ih =>
    have ht := branchTrusted h
    rw [flat_fork _ _ h,Ex_add]
    have HH : v.fork.probs.Ex (fun b => expenditure (tape (k b)) F) =
        v.fork.probs.Ex fun b => (k b).flatFee g :=
      Ex_congr_mem _ fun i hi => ih i (h.2.2.2 i) ((true_mass ht).mp hi)
    cases v with
    | ask u =>
      change expenditure (.spot s (Turn.up u) _) F = _
      rw [fee_spot (Turn.up u) _ _ ht]
      simp_rw [hb,Ex_const,zero_add]
      exact HH
    | move =>
      change expenditure (.link s true _) F =
        (step s).probs.Ex (fun b => g (.march s .move b))+ _
      rw [fee_link _ _ _ ht,Ex_add,hg s hm]
      congr 1

end FourierLLogL.Dyadic.Procedure.Wire

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Edges_Global
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The edge bounds in the global road -/
open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic.Procedure
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Wire Pulse
variable {M J j : ℕ} {s : Scene M} {f : Grid M → ℝ}
open scoped Classical

lemma cut_wire (t : Road j M s) (h : Trusted J f t) (hm : 0 < s.mass) (K : ℕ) (hK : K ≠ 0) :
    expenditure (tape t) (due K) = flatFee t likelihood := by
  apply active_charge _ _ _ _ _ _ t h hm
  · intro i hi; unfold due; rw [ite_eq_right]; simp [hi,hK]
  · intro s p; simp [likelihood]
  · intro s v p; simp [likelihood]
  intro s _
  simp only [due,or_true, ↓reduceIte,Pulse.signal]
  change (step s).probs.Ex (step s).whistle = _
  rw [Ex_const,pitch_eq]

lemma toll_wire (t : Road j M s) (h : Trusted J f t) (hm : 0 < s.mass) (p : Policy M) (b : Bool) :
    expenditure (tape t) (toll p b) = flatFee t (edgeFee p b) := by
  apply active_charge _ _ _ _ _ _ t h hm
  · intro i hi; simp [toll,hi]
  · intro s v; simp [edgeFee]
  · intro s u v; simp [edgeFee]
  intro s _; rfl

lemma global_edges :
    ∀ᶠ j : ℕ in atTop, ∀ M J : ℕ, ∀ f : Grid M → ℝ,
      (∀ x, f x ≤ exp (height j)) →
      let s := beginPlay f true
      ∀ t : Road j M s, Trusted J f t → 1/Thermal.H j ≤ s.mass →
        (∀ p : Policy M, t.flatFee (edgeFee p false) ≤ 1000*height j) ∧
        ∀ i, i ≤ testIx j → t.flatFee (edgeFee (fun _ => i) true) ≤ 10000*limitC*Thermal.H j := by
  filter_upwards [Road.final_coarse, Road.mem_budget,hpoly limitC 1] with j hi hL h
    M J f hF s t hT hM
  let a := Thermal.H j; let d := height j
  have hp : 0 < a := H_pos _
  have he : 1 ≤ a := H_ge _
  have hc : 1 ≤ limitC := by unfold limitC; norm_num
  have hm : 0 < s.mass := lt_of_lt_of_le (by positivity : 0<1/a) hM
  let T := tape t
  have ht : T.Valid true := tape_ok t hT
  constructor
  · intro p
    rw [← toll_wire t hT hm]
    apply le_trans (edge_total p false T ht hm 0 (fun i => Or.inl rfl))
    have hr := rootSafe hT
    let k := fun _ : Grid M => uniform Unit
    have hD : levels s-s.actor.entropy ≤ d+a := by
      have h := local_deficit_dry s (uniform Unit) hr.within hr.positive hm d hF
      unfold deficit at h
      rw [privateH_const] at h
      have HH := log_le_log (by positivity : 0 < 1/a) hM
      rw [one_div,log_inv] at HH
      linarith [log_le_sub_one_of_pos hp]
    have H₁ := due_all T _ ht hm
    rw [show T.spotDebt=t.flatFee memFee from debt_like t hT hm] at H₁
    have HH := (hL M J s f t hT hm).2
    change t.flatFee memFee ≤ limitC*a at HH
    rw [pow_one] at h; change limitC*a≤d at h
    change 128 * expenditure T (due 0)+_≤1000*d
    norm_num <;> nlinarith
  intro i he'
  rw [←toll_wire t hT hm]
  apply le_trans (edge_total _ true T ht hm (reach i) (fun i => Or.inr le_rfl))
  have H : T.expenditure (due (reach i)) = t.flatFee likelihood := cut_wire t hT hm _ (Nat.ne_of_gt (reach_pos _))
  rw [H]
  have hi := (hi M J s f t hT hM).1
  have hz := (main_bounds _ he').2.1
  unfold reach; push_cast
  change t.flatFee likelihood ≤ 2*limitC *a at hi
  change _ ≤ 19*a at hz
  change _ ≤ 10000*limitC*a
  nlinarith

end FourierLLogL.Dyadic.Procedure

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Plateau_Thread
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # A plateau without its restart markers -/
open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic.Procedure
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Wire Pulse
variable {M J j : ℕ} {s : Scene M} {f : Grid M → ℝ}
open scoped Classical

lemma minimum_pos (j) : 0 < minimumT j := by unfold minimumT; have := H_pos j; positivity

lemma less_self (s : Scene M) : Less s s :=
    ⟨rfl,rfl,rfl,rfl,fun _ => Or.inl rfl⟩

lemma Less.trans {s b c : Scene M} (h : Less s b) (h' : Less b c) : Less s c :=
  ⟨h'.here.trans h.here,h'.fund.trans h.fund,h'.flat.trans h.flat,h'.mode.trans h.mode,
    fun x => (h'.coins x).elim (fun e => e.symm ▸ h.coins x) Or.inr⟩

lemma less_lost {s : Scene M} (u : Update j M s.here) : Less s (s.lose u) :=
    ⟨rfl,rfl,rfl,rfl,fun x => by rw [lose_eq]; split_ifs <;> simp⟩

lemma Less.antitone {s q : Scene M} (h : Less s q) (hp : 0 ≤ s.wage) : q.wage ≤ s.wage :=
  fun x => (h.coins x).elim (fun e => le_of_eq e) (fun e => e ▸ hp x)
lemma Less.mass_le {s q : Scene M} (h : Less s q) (hp : 0 ≤ s.wage) (hv : s.here.ok M) :
    q.mass ≤ s.mass := by
  unfold mass; rw [h.here,avg_ex hv,avg_ex hv]
  exact Ex_mono _ (h.antitone hp)

namespace Thread

lemma rooted {s : Scene M} (t : Thread M s) (h : Following j J f t) : s.Safe j J f :=
  match t with | .blank _ => h | .ran _ _ _ => h.1

lemma projected (r : Play j M s) (h : r.Follows J f) : Following j J f (project r) := by
  induction r with
  | rest | ticket | freeze => exact h.1
  | jump s l r il ir =>
    obtain ⟨ha,hb,hc,hd,he⟩ := h
    refine ⟨ha,⟨less_self _,Or.inl rfl⟩,ha,hb,hc,?_⟩
    intro b; cases b; exact il hd; exact ir he
  | attempt s u l r il ir =>
    obtain ⟨ha,hb,hc,hu,hl,hr⟩ := h
    have ht := il hl
    have hp := ha.positive
    change Following j J f (reattach s _)
    cases H : project l with
    | blank => exact ha
    | ran t k =>
      rw [H] at ht
      obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := ht
      refine ⟨ha,⟨(less_lost u).trans h₂.1,?_⟩,h₃,h₄,h₅,h₆⟩
      have hv : (toss s u).TrueLaw :=
        toss_true _ ha.within ha.positive hb.1.2.2
      have he : (s.lose u).mass = (toss s u).probs false * s.mass := toss_mass hv false
      apply Or.inr
      apply le_trans (h₂.1.mass_le h₁.positive h₁.within)
      rw [he]
      apply mul_le_mul_of_nonneg_right _ ha.mass_lower
      have Hx := ((main_bounds _ hu.ix_ok).1)
      have hF := hu.bias
      rw [← success_prob] at hF
      have HT : minimumT j ≤ beta u.ix/2 := by
        unfold minimumT
        apply le_trans (b:=((1/6400)/Thermal.H j^32)/2) ?_ (by linarith)
        exact le_of_eq (by ring)
      have HQ := (toss s u).probs.total; rw [Fintype.sum_bool] at HQ; linarith

lemma step_dice_child (p : Node) (hp : p.valid) (hh : p.lev < M) (b : Bool)
    {x : Grid M} (hx : 0 < (p.child b).dice M x) :
    (decide (x∈p.R.block M):Bool)=b := by
  have h1 := (dice_positive (child_ok p hp hh b)).mp hx
  cases b
  · exact decide_eq_false (fun H => Set.disjoint_left.mp (p.block_separate M) h1 H)
  exact decide_eq_true h1

lemma stream_branch {s q : Scene M} (k : ∀ b, Thread M (q.smaller b))
    (h : Following j J f (.ran s q k)) (T : List (Beat M) → Grid M → ℝ) :
    (s.here.dice M).Ex (fun x => T (stream (.ran s q k) x) x) =
      (uniform Bool).Ex (fun b => ((q.smaller b).here.dice M).Ex fun x =>
        T (⟨s,q,b⟩::(k b).stream x) x) := by
  obtain ⟨ha,hb,hc,hd,he,hk⟩ := h
  let p := q.here
  have hh : p.lev < M := (rooted _ (hk false)).within.2
  rw [← hb.1.here,dice_child p hc.within.1 hh]
  let Q (b : Bool) := ((q.smaller b).here.dice M).Ex fun x => T (⟨s,q,b⟩::(k b).stream x) x
  have hi (b : Bool) :
      ((q.smaller b).here.dice M).Ex (fun x => T (stream (.ran s q k) x) x) = Q b := by
    refine Ex_congr_mem _ fun x hx => ?_
    let f (b) := T (⟨s,q,b⟩::(k b).stream x) x
    have h : (step q).bit x = b := step_dice_child p hc.within.1 hh b hx
    change f _=f b
    rw [h]
  change (((q.smaller false).here.dice M).Ex _ + ((q.smaller true).here.dice M).Ex _)/2 =
    (uniform Bool).Ex Q
  rw [hi false,hi true]
  rw [Ex,Fintype.sum_bool]; simp [uniform_apply] <;> ring

lemma fee_ran {s q : Scene M} (k : ∀ b, Thread M (q.smaller b)) {g : Beat M → ℝ}
    (h : Following j J f (.ran s q k)) :
    fee (.ran s q k) g =
      (uniform Bool).Ex (fun b => g ⟨s,q,b⟩+(k b).fee g) := by
  unfold fee
  rw [stream_branch _ h (fun l _ => (l.map g).sum)]
  simp_rw [List.map_cons,List.sum_cons,Ex_add,Ex_const]

end Thread
end FourierLLogL.Dyadic.Procedure

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Capture_MaskKernel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Band-limited cutoffs -/
open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic.Procedure.Capture
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Wire Pulse
variable {M : ℕ}
open scoped Classical

lemma limit_mul (f g : Grid M → ℂ) (p q : ℝ) (hf : limit f p) (hg : limit g q) :
    limit (fun x => f x*g x) (p+q) := by
  intro x hx; rw [fc_prod]; apply Finset.sum_eq_zero; intro i _
  by_cases hh : p < rad i
  · rw [hf i hh,zero_mul]
  have H : q < rad (x-i) := by
    have Hh := rad_add (x-i) i; rw [sub_add_cancel] at Hh
    linarith
  rw [hg _ H,mul_zero]
lemma limit_scale (f : Grid M → ℂ) (c : ℂ) (p : ℝ) (hf : limit f p) :
    limit (fun x => c*f x) p := by intro x hx; rw [fc_lmul,hf x hx,mul_zero]
lemma limit_const (p : ℝ) (hp : 0 ≤ p) : limit (M:=M) (fun _ => 1) p := by
  intro x hx; rw [← funext chi_zero_left,fc_chi,ite_eq_right]
  intro h; subst x; simp [rad] at hx <;> linarith

lemma limit_pow (f : Grid M → ℂ) (p : ℝ) (hf : limit f p) (k : ℕ) :
    limit (fun x => f x^k) (k*p) := by
  induction k with
  | zero => simpa only [Nat.cast_zero,zero_mul,pow_zero] using limit_const (M:=M) 0 le_rfl
  | succ k ih =>
    simp_rw [pow_succ,Nat.cast_add_one,add_mul,one_mul]
    exact limit_mul _ _ _ p ih hf
lemma limit_star (f : Grid M → ℂ) (p : ℝ) (hf : limit f p) :
    limit (fun x => conj (f x)) p := by
  intro x hx
  have hh : fc (fun x => conj (f x)) x = conj (fc f (-x)) := by
    unfold fc
    simp_rw [expU_cx,← Cx_conj,chi_neg', map_mul]
    simp
  rw [hh,hf _ (by rw [rad_even]; exact hx),map_zero]

private lemma tile_limit (M d : ℕ) : limit (tile M d) d := by
  intro x hx
  unfold tile; rw [fc_lmul,fc_sum _ (fun i : ℕ => chi (i:Grid M))]
  suffices H : ∀ i ∈ Finset.range d, fc (chi (i:Grid M)) x=0 by simp [Finset.sum_eq_zero H]
  intro i hi; rw [fc_chi,ite_eq_right]
  intro h; subst x
  have H := rad_le_nat (M:=M) i
  have hi : (i:ℝ) < d := Nat.cast_lt.mpr (Finset.mem_range.mp hi)
  linarith

lemma slab_limit (M d : ℕ) : limitR (slab M d) (2*d) := by
  have hi (x : Grid M) : (↑(slab M d x):ℂ) =
      tile M d x * conj (tile M d x) := by rw [slab,Complex.mul_conj,Complex.sq_norm]
  have h := tile_limit M d
  unfold limitR; simp_rw [hi, two_mul]
  exact limit_mul _ _ _ _ h (limit_star _ _ h)

lemma slab_nonneg (M d : ℕ) (x : Grid M) : 0 ≤ slab M d x := by unfold slab; positivity

lemma slab_total (M : ℕ) (d : ℕ) (h : 0 < d) (he : d ≤ 2^M) :
    expU (slab M d) = (d:ℝ)⁻¹ := by
  change expU (fun x => ‖tile M d x‖^2) = _
  rw [← fc_parseval]
  have H (x : Grid M) : fc (tile M d) x = if x∈Dyadic.first M d then (d:ℂ)⁻¹ else 0 := by
    unfold tile; rw [fc_lmul,fc_sum _ (fun i : ℕ => chi (i:Grid M))]
    simp_rw [fc_chi]
    by_cases hx : x∈Dyadic.first M d
    · rw [ite_eq_left hx]
      rw [Finset.sum_eq_single x.val, ite_eq_left (ZMod.natCast_zmod_val _),mul_one]
      · intro j hj he'; rw [ite_eq_right]
        intro H
        have hi := ZMod.val_natCast_of_lt ((Finset.mem_range.mp hj).trans_le he)
        rw [H] at hi; exact he' hi.symm
      · exact fun HH => (HH (Finset.mem_range.mpr ((mem_first _ _).mp hx))).elim
    rw [first_eq_range d he] at hx
    rw [first_eq_range d he,ite_eq_right hx,Finset.sum_eq_zero,mul_zero]
    intro i hi; rw [ite_eq_right]; intro H; exact hx (Finset.mem_image.mpr ⟨_,hi,H⟩)
  simp_rw [H]
  calc
    _ = ∑ _x ∈ Dyadic.first M d, ((d:ℝ)⁻¹)^2 := by
      classical
      have hi (x : Grid M) :
          ‖(if x∈Dyadic.first M d then (d:ℂ)⁻¹ else 0)‖^2 =
            if x∈Dyadic.first M d then ((d:ℝ)⁻¹)^2 else 0 := by split_ifs <;> simp
      simp_rw [hi]; rw [← Finset.sum_filter]
      simp
    _ = _ := by simp [first_card d he]; field_simp

private lemma tile_lower (M d : ℕ) (h : 0 < d) (x : Grid M)
    (hx : Dyadic.diam x ≤ (1/16:ℝ)/d) :
    1/2 ≤ ‖tile M d x‖ := by
  have hp : 0 < (d:ℝ) := by positivity
  have hh := norm_phase_sq 1 x
  have ha : ‖1-chi 1 x‖ ≤ 8*Dyadic.diam x := by nlinarith [(cost_diam x).2,diam_nonneg x]
  have HF (i : ℕ) : ‖1-chi (i:Grid M) x‖ ≤ i*‖1-chi 1 x‖ := by
    induction i with
    | zero => simp [chi_zero_left]
    | succ i ih =>
      push_cast
      have Hx := norm_phase_add x (i:Grid M) 1
      rw [chi_comm x _,chi_comm x _,chi_comm x _] at Hx
      linarith
  have hE (i : ℕ) (hi : i < d) : ‖1-chi (i:Grid M) x‖ ≤ 1/2 := calc
    _ ≤ _ := HF i
    _ ≤ d*(8*Dyadic.diam x) := mul_le_mul (Nat.cast_le.mpr hi.le) ha (norm_nonneg _) hp.le
    _ ≤ _ := by have := (le_div_iff₀ hp).mp hx; linarith
  have hr (i : ℕ) (hi : i < d) : 1/2 ≤ (chi (i:Grid M) x).re := by
    have H := Complex.abs_re_le_norm (1-chi (i:Grid M) x); simp only [Complex.sub_re,Complex.one_re] at H
    linarith [(abs_le.mp (H.trans (hE i hi))).2]
  apply le_trans (b:=(tile M d x).re)
  · unfold tile; rw [show (d:ℂ)⁻¹=(↑((d:ℝ)⁻¹):ℂ) by push_cast; rfl,
       Complex.re_ofReal_mul,Complex.re_sum,← div_eq_inv_mul]
    apply (le_div_iff₀ hp).mpr
    have HH := Finset.sum_le_sum (s:=Finset.range d) fun i hi => hr i (Finset.mem_range.mp hi)
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at HH <;> linarith
  exact (le_abs_self _).trans (Complex.abs_re_le_norm _)


private lemma tile_upper (M d : ℕ) (h : 0 < d) (x : Grid M) :
    (4*d:ℝ)*Dyadic.diam x * ‖tile M d x‖ ≤ 2 := by
  let z := chi (1:Grid M) x
  have he (i : ℕ) : z ^ i = chi (i:Grid M) x := by unfold z; rw [← chi_nsmul,nsmul_one]
  have H : ‖1-z‖ * (d:ℝ)* ‖tile M d x‖ ≤ 2 := by
    let W := ∑ i∈Finset.range d,z^i
    have HH := geom_sum_mul_neg z d
    have HB : ‖W*(1-z)‖ ≤ 2 := by
      rw [show W*(1-z)=_ from HH]
      apply (norm_sub_le _ _).trans; rw [norm_pow,norm_one,show ‖z‖=1 from norm_chi _ _]; simp
      norm_num
    rw [norm_mul] at HB
    have Hp : 0 < (d:ℝ) := by positivity
    have hz : ‖tile M d x‖ = (d:ℝ)⁻¹*‖W‖ := by
      unfold tile W; simp_rw [he, norm_mul,norm_inv] <;> simp
    rw [hz]
    apply le_trans _ HB; exact le_of_eq (by field_simp)
  have he₁ := (cost_diam x).1
  have He : 4*Dyadic.diam x ≤ ‖1-z‖ := by unfold z; nlinarith [norm_phase_sq 1 x,norm_nonneg (1-chi 1 x)]
  apply le_trans _ H
  have hp : 0 ≤ (d:ℝ) := by positivity
  rw [mul_right_comm (4:ℝ)]; gcongr

open Node

lemma boosted (M d k : ℕ) (h : 0 < d) (he : d ≤ 2^M) :
    ∃ P : Law (Grid M), limitR P (2*(d:ℝ)*(k+10)) ∧
      P.prob (fun x => 16/d ≤ Dyadic.diam x) ≤ side k := by
  let n := k+10
  let f (x : Grid M) := slab M d x^n
  let a := ∑ x, f x
  have hh : (0:ℝ)<d := Nat.cast_pos.mpr h
  let b := side M
  have hb : 0 < b := side_pos M
  have hf (x) : 0 ≤ f x := pow_nonneg (slab_nonneg _ _ _) _
  let r := ((1/16:ℝ)/d)/b
  have hr : 0 ≤ r := by unfold r; positivity
  have heR : r ≤ 2^M := by
    unfold r; apply (div_le_iff₀ hb).mpr
    rw [show (2:ℝ)^M*b=1 by unfold b; rw [mul_comm,side_card]]
    have H : 1 ≤ (d:ℝ) := by exact_mod_cast h
    apply (div_le_one hh).mpr; linarith
  let D := arc M r
  have Hlow (x) (hx : x∈D) : (1/4:ℝ)^n ≤ f x := by
    apply pow_le_pow_left₀ (by norm_num : 0 ≤ (1/4:ℝ))
    have HI : Dyadic.diam x ≤ (1/16:ℝ)/d := by
      have HI := (mem_arc r _).mp hx
      rw [diam,mul_comm]
      exact (le_div_iff₀ hb).mp HI
    unfold slab
    have HE := tile_lower M d h x HI; nlinarith
  have HD : r ≤ (D.card:ℝ) := arc_card_lo M r hr heR
  have HG : r*(1/4:ℝ)^n ≤ a := calc
    _ ≤ D.card*(1/4:ℝ)^n := by gcongr
    _ = ∑ _i∈D,(1/4:ℝ)^n := by simp
    _ ≤ ∑ i∈D,f i := Finset.sum_le_sum Hlow
    _ ≤ ∑ i,f i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hf i)
  have ha : 0 < a := lt_of_lt_of_le (by unfold r; positivity) HG
  let P := proportional f hf ha
  refine ⟨P,?_,?_⟩
  · have He : limitR f (n*(2*d):ℝ) := by
      unfold limitR f; simp_rw [Complex.ofReal_pow]; exact limit_pow _ _ (slab_limit M d) _
    unfold limitR
    have HE (x : Grid M) : P x = a⁻¹ * f x := by unfold P; rw [proportional_apply,div_eq_inv_mul]
    simp_rw [HE,Complex.ofReal_mul]
    rw [show 2*(d:ℝ)*(k+10) = n*(2*d) by unfold n; push_cast; ring]
    exact limit_scale _ _ _ He
  · let t (x : Grid M) := (16/d:ℝ) ≤ Dyadic.diam x
    have Ht (x : Grid M) (hx : t x) : slab M d x ≤ 1/16 := by
      unfold slab
      have Hx := tile_upper M d h x
      have HH := (div_le_iff₀ hh).mp hx
      generalize HE : ‖tile M d x‖ = w at *
      have hw : 0 ≤ w := HE ▸ norm_nonneg _
      nlinarith [mul_le_mul_of_nonneg_right HH hw]
    let A := (1/16:ℝ)^(k+9)
    have HI :
        ∑ x, (if t x then f x else 0) ≤ A*(∑ x : Grid M, slab M d x) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro i hi
      have hip := slab_nonneg M d i
      split_ifs with H
      · apply le_trans (b:=slab M d i^(k+9)*slab M d i)
        · unfold f n; rw [show k+10=k+9+1 from rfl,pow_succ]
        unfold A; gcongr; exact Ht i H
      unfold A; positivity
    have HT (x : Grid M) : P x=f x/a := proportional_apply f hf ha _
    rw [prob_eq]; simp_rw [HT]
    have HH (i : Grid M) : (if t i then f i/a else 0) = (if t i then f i else 0)/a := by
      split_ifs <;> simp
    change (∑ i, if t i then f i / a else 0) ≤ side k
    simp_rw [HH, ← Finset.sum_div]
    apply (div_le_iff₀ ha).mpr
    have H := slab_total M d h he
    change b* (∑ x : Grid M, slab M d x) = _ at H
    calc
      _ ≤ _ := HI
      _ ≤ side k * (r*(1/4:ℝ)^n) := by
        apply le_of_mul_le_mul_left ?_ hb
        rw [mul_left_comm b, H]
        unfold r n
        have he : b*(side k*(1/16/d/b*(1/4:ℝ)^(k+10))) =
            (d:ℝ)⁻¹*((1/16)*(side k*(1/4:ℝ)^(k+10))) := by field_simp
        rw [he]
        unfold A
        apply le_trans (le_of_eq (mul_comm _ _)) (mul_le_mul_of_nonneg_left ?_ (by positivity))
        unfold side
        rw [pow_add, pow_add]
        have hh : (1/16:ℝ)^k ≤ (1/2:ℝ)^k*(1/4:ℝ)^k := by rw [← mul_pow]; norm_num; gcongr; norm_num
        norm_num at * <;> nlinarith [show 0 ≤ (1/16:ℝ)^k by positivity]
      _ ≤ _ := mul_le_mul_of_nonneg_left HG (side_pos _).le
end FourierLLogL.Dyadic.Procedure.Capture

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Finite_Tail
attribute [-instance] _root_.OAI.FourierLLogL.circlePeriod_pos
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # More estimates on event probabilities -/
open Function Set Filter
open scoped BigOperators
noncomputable section
namespace OAI

namespace FourierLLogL.Law
open Real
variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
open scoped Classical

lemma prob_mono (P : Law α) (p q : α → Prop) (h : ∀ i, p i → q i) : P.prob p ≤ P.prob q := by
  unfold prob; apply Ex_mono; intro i
  split_ifs with H H' H'
  · norm_num
  · exact (H' (h _ H)).elim
  · norm_num
  · norm_num

lemma prob_union (P : Law α) (p q : α → Prop) : P.prob (fun i => p i ∨ q i) ≤ P.prob p + P.prob q := by
  unfold prob; rw [← Ex_add]; apply Ex_mono; intro i
  by_cases H : p i <;> by_cases H' : q i <;> norm_num [H,H']

lemma prob_send (P : Law α) (f : α → β) (p : β → Prop) :
    (P.send f).prob p = P.prob fun x => p (f x) := by
  unfold prob; rw [Ex_send]

lemma upperTail (P : Law α) (p : α → Prop) (f : α → ℝ) (h : ∀ i, 0 ≤ f i)
    (r : ℝ) (he : ∀ i, p i → r ≤ f i) :
    r*P.prob p ≤ P.Ex f := by
  unfold prob; rw [← Ex_lmul]; apply Ex_mono; intro i
  split_ifs with H
  · rw [mul_one]; exact he i H
  · rw [mul_zero]; exact h i

lemma independent (P : Law α) (p : α → Prop) (T : ℕ) :
    (pack (fun _ : Fin T => P)).prob (fun i => ∀ k, p (i k)) =
    (P.prob p)^T := by
  classical
  have H (i : Fin T → α) :
      (if ∀ k, p (i k) then 1 else (0:ℝ)) =
        ∏ k, (if p (i k) then (1:ℝ) else 0) := by
    split_ifs with H
    · simp [H]
    push Not at H
    obtain ⟨x,hx⟩ := H
    exact Eq.symm (Finset.prod_eq_zero (i:=x) (Finset.mem_univ x) (by simp [hx]))

  have he : (pack (fun _ : Fin T => P)).prob (fun i => ∀ k, p (i k)) =
      (pack (fun _ : Fin T => P)).Ex (fun i => ∏ k, (if p (i k) then (1:ℝ) else 0)) := by
    rw [prob_eq]; simp_rw [Ex, ← H]
    simp
  rw [he]; unfold prob
  rw [pack_Ex_prod (fun _ : Fin T => P) (fun _ i => if p i then 1 else 0)]
  simp

lemma bernoulli_trial {x : ℝ} (h : 0 ≤ x) (hh : x ≤ 1) (m : ℕ) :
    ↑m * x^m * (1-x) ≤ 1 := by
  have H := geom_sum_mul_neg x m
  have H1 : m*x^m ≤ ∑ i∈Finset.range m, x^i := by
    calc
      _ = ∑ i∈Finset.range m, x^m := by simp
      _ ≤ _ := by
        exact Finset.sum_le_sum fun i hi => pow_le_pow_of_le_one h hh (Finset.mem_range.mp hi).le
  nlinarith [pow_nonneg h m, mul_le_mul_of_nonneg_right H1 (sub_nonneg.mpr hh)]

lemma lowerTail (P : Law α) (p : α → Prop) (h Hp : ℝ) (f : α → ℝ)
    (hh : ∀ i, p i → f i ≤ Hp+h) (hf : ∀ i, ¬p i → f i ≤ h) :
    P.Ex f ≤ Hp * P.prob p + h := by
  unfold prob
  refine le_trans (P.Ex_mono (g:=fun i => Hp*(if p i then 1 else 0)+h) (fun i => ?_)) ?_
  · split_ifs with H
    · rw [mul_one]; exact hh _ H
    rw [mul_zero,zero_add]; exact hf _ H
  rw [Ex_add,Ex_lmul,Ex_const]

end FourierLLogL.Law

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Capture_Mask
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section

namespace OAI

namespace FourierLLogL.Dyadic.Procedure.Capture
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Wire Pulse
variable {p : Node} {M : ℕ}
open scoped Classical

lemma margins (p : Node) (hp : p.valid) : 0 ≤ p.a ∧ p.a+p.len ≤ 1 := by
  unfold a
  have he : 0 < p.len := p.len_pos
  refine ⟨by positivity,?_⟩
  calc
    _ = ↑(p.ix+1)*p.len := by push_cast <;> ring
    _ ≤ ↑(2^p.lev:ℕ)*p.len :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hp) he.le
    _ = _ := by unfold len; push_cast; rw [mul_comm,side_card]

lemma inner_strip (p : Node) (b : Bool) (i : ℕ) (x : Grid M)
    (hx : x∈(child p b).block M) (hh : ¬ flanked p i x) :
    let q := child p b; let r := p.len*side (reach i)
    q.a+r ≤ pos x ∧ pos x < q.a+q.len-r := by
  intro q r
  have hi (c : Bool) : ¬ (x∈(strip p i b c).block M) :=
    fun h => hh ⟨_,_,h⟩
  have h1 : (strip p i b false).a=q.a := extreme_left q _
  have h2 (c : Bool) : (strip p i b c).len=r := strip_length _ _ _ _
  have h3 : (strip p i b true).a + r=q.a+q.len := by
    rw [← h2 true]; exact extreme_right _ _
  have Hp : x∈q.block M:=hx
  constructor
  · by_contra! h
    apply hi false
    change pos x∈Ico _ _
    rw [h1,h2]
    exact ⟨Hp.1,h⟩
  · by_contra! h
    apply hi true
    change pos x∈Ico _ _
    rw [h2,h3]; exact ⟨by linarith,Hp.2⟩

lemma circle_near (p : Node) (hp : p.valid) (x y : Grid M) (r : ℝ)
    (hr : 0 < r) (hx : p.a+r ≤ pos x) (he : pos x ≤ p.a+p.len-r)
    (hy : Dyadic.diam (x-y) < r) : y∈p.block M := by
  have hp' := margins _ hp
  change p.a ≤ pos y ∧ pos y < p.a+p.len
  by_cases H : x-y=0
  · have h := sub_eq_zero.mp H; subst y; constructor <;> linarith
  rw [diam_min,min_lt_iff,pos_neg H] at hy
  rcases le_total x.val y.val with h|h
  · have h1 := pos_sub_val h
    rw [show y-x= -(x-y) by ring,pos_neg H] at h1
    rcases hy with hy|hy <;> constructor <;> linarith [pos_lt y,pos_lt (x-y),pos_nonneg y]
  have h1 := pos_sub_val h
  rcases hy with hy|hy <;> constructor <;> linarith [pos_nonneg y,pos_lt y,pos_nonneg (x-y)]

private lemma limit_full {f : Grid M → ℝ} (s : ℝ) (h : 2^M ≤ s) : limitR f s := by
  intro x hx
  have H := rad_le_val x
  have hh : (x.val:ℝ) < 2^M := by exact_mod_cast ZMod.val_lt x
  linarith

private lemma smoothing_limit (P : Law (Grid M)) (q : Grid M → Prop) (r : ℝ)
    (h : limitR P r) : limitR (fun x => P.prob fun y => q (x-y)) r := by
  have He (x : Grid M) :
      P.prob (fun y => q (x-y)) = ∑ y, (if q y then P (x-y) else 0) := by
    rw [prob_eq]
    apply Fintype.sum_equiv ((Equiv.neg _).trans (Equiv.addLeft x))
    intro i
    have HH : x-i=x+ -i := sub_eq_add_neg x i
    change (if q (x-i) then P i else 0) = if q (x+ -i) then P (x-(x+ -i)) else 0; rw [← HH,sub_sub_self]
  unfold limitR limit; intro i hi
  simp_rw [He,Complex.ofReal_sum]
  rw [fc_sum _ (fun y x => (↑(if q y then P (x-y) else 0):ℂ))]
  apply Finset.sum_eq_zero; intro x hx
  by_cases H : q x
  · simp only [H,ite_true, if_true]
    rw [fc_right_translate (fun x => (P x:ℂ)) x i, h _ hi,mul_zero]
  · simp only [H,ite_false, if_false,fc, Complex.ofReal_zero,zero_mul,expU,Finset.sum_const_zero,smul_zero]

lemma make_mask (p : Node) (h : p.valid) (hp : p.lev < M) (b : Bool) (i j : ℕ) :
    let q := p.child b
    ∃ f : Grid M → ℝ, limitR f (band p i j) ∧ (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
      (∀ x, x∈p.block M → ¬ (lanes p i M ∧ flanked p i x) →
        |(if x∈q.block M then (1:ℝ) else 0)-f x| ≤ side j) ∧
      expU (fun x => if x∈p.block M then 0 else f x) ≤ p.len*side j := by
  classical
  let s : ℝ := p.len*side (reach i)
  intro q
  have Hq := child_ok p h hp b
  have hpq := block_of_below (child_below p b) M
  let D := 2^(p.lev+reach i+10)
  have hD : 0<D := by unfold D; positivity
  have hD' : (0:ℝ) < D := Nat.cast_pos.mpr hD
  have hS : 0 < s := mul_pos p.len_pos (side_pos _)
  have He : band p i j = (D:ℝ)*(2*(j+10)) := by unfold D band; push_cast; rfl
  by_cases H : D ≤ 2^M
  case neg =>
    let f (x : Grid M) := if x∈q.block M then (1:ℝ) else 0
    have hj := side_pos j
    refine ⟨f,limit_full _ ?_, fun x => by unfold f; split_ifs <;> norm_num,fun x _ _ => by unfold f; simp [hj.le],?_⟩
    · rw [He]; have hx : (2:ℝ)^M ≤ D := by exact_mod_cast le_of_not_ge H
      nlinarith [Nat.cast_nonneg (α:=ℝ) j]
    have HE (x : Grid M) : (if x∈p.block M then 0 else f x) = 0 := by
      unfold f
      split_ifs with h hq
      · rfl
      · exact (h (hpq hq)).elim
      rfl
    simp_rw [HE,expU,Finset.sum_const_zero,smul_zero]; exact (mul_pos p.len_pos hj).le

  obtain ⟨P,hP,hT⟩ := boosted M D j hD H
  let r : ℝ := 16/D
  have hr : 0 < r := div_pos (by norm_num) hD'
  have hb : lanes p i M := by
    have HE : p.lev+reach i+10 ≤ M :=
      (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp H
    unfold lanes; omega
  have hrS : 2*r ≤ s := by
    have he : s * D = 2^10 := by
      unfold D s len; push_cast
      rw [side_pow_two,side_pow_two,pow_add,pow_add]; field_simp
    unfold r; rw [← mul_div_assoc]; apply (div_le_iff₀ hD').mpr; rw [he]; norm_num
  let g (x : Grid M) := inland q r x
  let f (x : Grid M) := P.prob (fun i => g (x-i))
  have hHi (x : Grid M) (hx : g x) : x∈q.block M := by
    apply hx x
    simpa only [sub_self,diam,rad, neg_zero,ZMod.val_zero,min_self,Nat.cast_zero,mul_zero] using hr
  refine ⟨f,smoothing_limit _ _ _ ?_,fun x => ⟨prob_nonneg _ _,prob_le_one _ _⟩,?_,?_⟩
  · rw [He,show (D:ℝ)*(2*(j+10))=2*(D:ℝ)*(j+10) by ring]
    exact hP
  · intro x hx hE
    have hv : ¬ flanked p i x := fun hh => hE ⟨hb,hh⟩
    by_cases HH : x∈q.block M
    · have hi := inner_strip p b i x HH hv
      have hi (v : Grid M) (hv : Dyadic.diam v < r) : g (x-v) := by
        intro y hy
        refine circle_near q Hq.1 x y s hS hi.1 hi.2.le ?_
        have H := diam_add v (x-v-y)
        rw [show v+(x-v-y)=x-y by ring] at H; linarith
      rw [ite_eq_left HH, abs_of_nonneg (sub_nonneg.mpr (prob_le_one _ _))]
      rw [← prob_compl]
      refine (prob_mono _ _ _ fun i hv => ?_).trans hT
      exact le_of_not_gt (fun h => hv (hi i h))
    rw [ite_eq_right HH,zero_sub,abs_neg,abs_of_nonneg (prob_nonneg _ _)]
    apply le_trans _ hT
    refine prob_mono _ _ _ fun i hi => ?_
    apply le_of_not_gt; intro hi'
    apply HH
    apply hi x; rw [sub_sub_cancel_left,diam_even]; exact hi'
  rw [expU_ex]
  let U := uniform (Grid M)
  let G (x i : Grid M) := if x∈p.block M then (0:ℝ) else if g (x-i) then 1 else 0
  have heq (x : Grid M) : (if x∈p.block M then 0 else f x) = P.Ex (G x) := by
    unfold f prob G; split_ifs with hx
    rw [Ex_const]
    rfl
  have hg1 : U.prob g ≤ p.len := by
    rw [← prob_block (M:=M) (p:=p) ⟨h,hp.le⟩]
    apply prob_mono _ _ _ (fun i hi => hpq (hHi _ hi))
  have heq' (i : Grid M) : U.Ex (fun x => G x i) ≤ p.len*(if r ≤ Dyadic.diam i then 1 else 0) := by
    split_ifs with H
    · rw [mul_one]
      apply le_trans (b:=U.prob fun x => g (x-i))
      · unfold prob G; apply Ex_mono; intro x; split_ifs <;> norm_num
      rw [prob_translate g]; exact hg1
    have he (x : Grid M) : G x i=0 := by
      unfold G; split_ifs with h h'
      · rfl
      · refine (h (hpq (h' x ?_))).elim
        rw [sub_sub_cancel_left,diam_even]
        exact not_le.mp H
      rfl
    rw [funext he,Ex_const,mul_zero]
  simp_rw [heq,Ex_swap (uniform (Grid M)) P]
  apply le_trans (Ex_mono P heq')
  rw [Ex_lmul]
  apply mul_le_mul_of_nonneg_left _ p.len_pos.le
  apply le_trans _ hT

  rw [prob_eq]
  unfold Ex r
  simp

end FourierLLogL.Dyadic.Procedure.Capture

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Plateau_Output
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic.Procedure.Thread
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Wire Pulse
variable {M J j : ℕ} {s q : Scene M} {f : Grid M → ℝ}
open scoped Classical

lemma keep_here (h : Less s q) (b) : ((keep s q).dst b).here=s.here := by cases b; rfl; exact h.here

lemma other_ok (h : Less s q) (he : ReadyAt s) : ReadyAt (other s q) :=
  ⟨he.1,sub_nonneg.mpr (h.antitone he.2)⟩

lemma keep_true (h : Less s q) (hs : ReadyAt s) (ht : ReadyAt q) (hm : 0 < s.mass) :
    (keep s q).snip.TrueLaw := by
  refine ⟨weight_pos.mpr hm,?_⟩
  intro b x
  have HR := actor_weight (s:=s) hs.1 hs.2 x
  have HQ := actor_weight (s:=q) ht.1 ht.2 x
  have he := other_ok h hs
  have HE := actor_weight (s:=other s q) he.1 he.2 x
  rw [show (keep s q).snip.src=s from rfl,HR]
  cases b
  case true =>
    change q.weight* q.actor x = _
    rw [HQ]; unfold insideW; rw [h.here]
    by_cases HH : 0 < q.wage x
    · have hx := (h.coins x).resolve_right HH.ne'
      simp only [TossUp.snip,keep,decide_eq_true HH,ite_true, if_true]; rw [hx]
    have hx : q.wage x = 0 := by linarith [show 0 ≤ q.wage x from ht.2 x]
    simp only [TossUp.snip,keep,hx] <;> simp
  case false =>
    change (other s q).weight*(other s q).actor x = _
    rw [HE]; unfold insideW
    by_cases HH : 0 < q.wage x
    · have hx := (h.coins x).resolve_right HH.ne'
      simp only [TossUp.snip,keep,other,decide_eq_true HH,Pi.sub_apply]; rw [hx]; simp
    have hx : q.wage x=0 := by linarith [show 0 ≤ q.wage x from ht.2 x]
    simp only [TossUp.snip,keep,other,Pi.sub_apply,hx,sub_zero] <;> simp

/-- law before membership pays q proportionally -/
lemma kept_mass (h : Less s q) (hs : ReadyAt s) (ht : ReadyAt q) (hm : 0 < s.mass) :
    q.mass = (keep s q).snip.probs true*s.mass := by
  have H := balance (keep_true h hs ht hm) true
  apply mul_left_cancel₀ s.here.len_pos.ne'
  change q.here.len*q.mass=s.here.len*s.mass*_ at H
  rw [h.here] at H; rw [H]; ring

lemma pre_pos {t : ∀ b, Thread M (q.smaller b)}
    (h : Following j J f (.ran s q t)) : 0 < s.mass :=
  lt_of_lt_of_le h.2.2.2.1.1.2.2 (h.2.1.1.mass_le h.1.positive h.1.within)

lemma splice_valid (t : Thread M s) (h : Following j J f t) : (unfoldW t).Valid true := by
  have H (s : Scene M) (h : Safe s j J f) : ReadyAt s := ⟨h.within,h.positive⟩
  induction t with
  | blank =>
    exact extra_ok _ _ true (H _ h) (Nat.add_sub_of_le (H _ h).1.2)
  | ran s q k ih =>
    obtain ⟨ha,hb,hc,hd,he,hk⟩ := h
    have hx : q.here.lev < M := (rooted _ (hk false)).within.2
    have hU := other_ok hb.1 (H _ ha)
    refine ⟨H _ ha,keep_here hb.1,keep_true hb.1 (H _ ha) (H _ hc),?_⟩
    intro b; cases b
    · exact extra_ok _ _ true hU (Nat.add_sub_of_le (H _ ha).1.2)
    exact ⟨H _ hc,hx,id,fun b => ih _ (hk b)⟩

private lemma die_average (Q : Law Bool) (f : Bool → ℝ) : Q.Ex f = Q true*f true + Q false*f false := by
  simp [Ex]

lemma output_split (q : Scene M) (hv : q.here.valid) (hh : q.here.lev < M)
    (hp : 0 ≤ q.wage) (hm : 0 < q.mass) (f : Bool → ℝ) :
    q.mass * (step q).probs.Ex f = (uniform Bool).Ex fun b => (q.smaller b).mass*f b := by
  have H := step_true hv hh hp hm
  rw [die_average,die_average]
  simp only [step_mass H,uniform_apply,Fintype.card_bool,Nat.cast_ofNat]
  ring

lemma output_rule (t : Thread M s) (g : Scene M → Scene M → ℝ) (h : Following j J f t) :
    s.mass * t.massLift g =
      t.fee fun b => b.post.mass*g b.pre b.post := by
  classical
  induction t with
  | blank => simp [fee,Thread.massLift,stream,Ex_const]
  | ran s q k ih =>
    rw [fee_ran k h]
    obtain ⟨ha,hb,hc,hd,he,hk⟩ := h
    have hm' := hd.1.2.2
    have hM : 0 < s.mass := hm'.trans_le (hb.1.mass_le ha.positive ha.within)
    have hm := kept_mass hb.1 ⟨ha.within,ha.positive⟩ ⟨hc.within,hc.positive⟩ hM
    have Hi : q.here.lev < M := (rooted _ (hk false)).within.2
    have H := output_split q hc.within.1 Hi hc.positive hm' fun b => (k b).massLift g
    rw [Thread.massLift,←mul_assoc,mul_comm s.mass,← hm,mul_add,H]
    have hh (b : Bool) := ih b (hk b)
    simp only [hh,Ex_add (uniform Bool) (f:=fun _ => q.mass*g s q),Ex_const]

lemma spliced_cost (p : Policy M) (b : Bool) (t : Thread M s) (h : Following j J f t)
    (hm : 0 < s.mass) :
    (unfoldW t).expenditure (toll p b)=
      t.massLift fun _ q => q.norm/q.mass * surcharge q b (p q) := by
  induction t with
  | blank s =>
    exact extra_bill _ _ _ (fun i hi => by simp [toll,hi]) (Valid.atSrc (splice_valid _ h))
      hm (Nat.add_sub_of_le (Valid.atSrc (splice_valid _ h)).1.2)
  | ran s q k ih =>
    obtain ⟨ha,hb,hc,hd,he,hk⟩ := h
    let S := keep s q
    let P := S.snip.probs
    let l (b : Bool) := unfoldW (k b)
    have hs : ReadyAt s := ⟨ha.within,ha.positive⟩
    have ht := keep_true hb.1 hs (show ReadyAt q from ⟨hc.within,hc.positive⟩) hm
    let v := S.snip
    unfold unfoldW splice; rw [fee_spot (keep s q) _ _ ht]
    have hp : q.here.lev < M := (rooted _ (hk false)).within.2
    have hf := step_true hc.within.1 hp hc.positive hd.1.2.2
    let g := fun (s q : Scene M) => q.norm/q.mass * surcharge q b (p q)
    have H : expenditure (link q true l) (toll p b) =
        g s q+(step q).probs.Ex fun b => (k b).massLift g := by
      rw [fee_link _ _ _ hf,Ex_add]
      have hh := hd.2.2
      simp only [toll,true_and, ite_eq_left hh,Ex_const]
      congr 1
      apply Ex_congr_mem
      intro i hi
      exact ih i (hk _) ((true_mass hf).mp hi)
    rw [die_average]
    let L := expenditure (extra (other s q) (M-s.here.lev)) (toll p b)
    change P true * expenditure (link q true l) (toll p b) + P false*L = _
    rw [H]
    have HX : P false*L=0 := by
      rcases eq_or_lt_of_le (P.nonneg false) with hi|hi; rw [←hi,zero_mul]
      have He : L=0 := extra_bill _ _ _ (fun i hi => by simp [toll,hi]) (other_ok hb.1 hs)
        ((true_mass ht).mp hi) (Nat.add_sub_of_le ha.within.2)
      rw [He,mul_zero]
    rw [HX,add_zero]
    rfl

lemma surcharge_wire (p : Policy M) (b : Bool) (t : Thread M s) (h : Following j J f t)
    (hm : 0 < s.mass) (hp : 0 < s.norm) :
    t.fee (fun i => surcharge i.post b (p i.post)) =
      s.mass / s.norm * (unfoldW t).expenditure (toll p b) := by
  rw [spliced_cost _ _ _ h hm]
  apply mul_left_cancel₀ hp.ne'
  let g (i : Beat M) := surcharge i.post b (p i.post)
  let F (x y : Scene M) := y.norm/y.mass * surcharge y b (p y)
  have H (s : Scene M) (t : Thread M s) (h : Following j J f t) :
      s.norm*t.fee g = t.fee fun i => i.post.mass*F i.pre i.post := by

    induction t with
    | blank => simp [fee,stream,Ex_const]
    | ran s q k ih =>
      rw [fee_ran k h,fee_ran k h,← Ex_lmul]
      obtain ⟨ha,hb,hc,hd,he,hk⟩ := h
      have Hq := hd.1.2.2
      congr 1; funext i; rw [mul_add]
      rw [← hb.1.flat]
      have HE := ih i (hk i)
      change q.norm*g _+ (q.smaller i).norm*_=_
      rw [HE]
      dsimp only [g,F]
      rw [show q.mass*(q.norm/q.mass* surcharge q b (p q))= q.norm * surcharge q b (p q) by field_simp]
  rw [H _ t h,← output_rule t _ h]
  change s.mass*t.massLift F = s.norm*(s.mass/s.norm*t.massLift F)
  generalize massLift t F = x
  field_simp

end FourierLLogL.Dyadic.Procedure.Thread

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Plateau_Local
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Local costs and projected edge bounds -/
open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic.Procedure.Thread
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Wire Pulse
variable {M J j : ℕ} {s q : Scene M} {f : Grid M → ℝ}
open scoped Classical

lemma debt_at {s q : Scene M} {l} (h : Following j J f (ran s q l)) :
    let P := (keep s q).snip.probs
    entropy P ≤ (minimumT j)⁻¹*P false := by
  let v := keep s q
  intro P
  have hm := pre_pos h
  obtain ⟨ha,hb,hc,hd,he,hk⟩ := h
  have hf := kept_mass hb.1 ⟨ha.within,ha.positive⟩ ⟨hc.within,hc.positive⟩ hm
  change q.mass = P true * s.mass at hf
  have Ht : P true+P false=1 := by simpa [Fintype.sum_bool] using P.total
  rcases hb.2 with hh | hh
  · have hi : P true=1 := by nlinarith
    have hj : P false=0 := by linarith
    unfold entropy Law.crossE Ex
    simp [hi,hj]
  have hi : minimumT j ≤ P false := by nlinarith
  have hj : 1 ≤ (minimumT j)⁻¹ * P false := by
    rw [← div_eq_inv_mul]; exact (one_le_div (minimum_pos _)).mpr hi
  have HH := entropy_le_log_card P
  simp only [Fintype.card_bool,Nat.cast_ofNat] at HH
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

lemma debt_total (t : Thread M s) (h : Following j J f t) :
    (unfoldW t).spotDebt ≤ (minimumT j)⁻¹ := by
  let a := (minimumT j)⁻¹
  have hp := (inv_pos.mpr (minimum_pos j)).le
  induction t with
  | blank => rw [unfoldW,extraDebt]; exact hp
  | ran s q l ih =>
    let v := (keep s q).snip
    have hx := h.2.2.2.2.2
    have h0 : ∀ b, (unfoldW (l b)).spotDebt ≤ a := fun b => ih b (hx b)
    let K := Wire.link q true fun b => unfoldW (l b)
    have HE : K.spotDebt ≤ a := (Ex_mono _ h0).trans (Ex_const _ _).le
    have HM := debt_at h
    rw [unfoldW,splice,spotDebt,Ex,Fintype.sum_bool]
    change v.probs.entropy+(v.probs true*K.spotDebt+v.probs false*spotDebt (extra (other s q) _)) ≤ a
    rw [extraDebt,mul_zero,add_zero]
    have hQ : v.probs true + v.probs false = 1 := by simpa [Fintype.sum_bool] using v.probs.total
    change v.probs.entropy ≤ a * v.probs false at HM
    nlinarith [v.probs.nonneg true]

lemma segment_cost :
    ∀ᶠ j : ℕ in atTop, ∀ M J : ℕ, ∀ s : Scene M, ∀ f : Grid M → ℝ,
      ∀ t : Thread M s, Following j J f t → (∀ x, f x ≤ exp (height j)) →
        0 < s.mass → 0 < s.norm →
        ∀ (p : Policy M) (b : Bool), t.fee (fun i => surcharge i.post b (p i.post)) ≤
          s.mass/s.norm * (128*(2*height j-log s.mass)) := by
  filter_upwards [hpoly 12800 32] with j hg M J s f t h hf hm hn p b
  rw [surcharge_wire _ _ _ h hm hn]
  let T := unfoldW t
  have hu := rooted _ h
  have hk := splice_valid t h
  have H := edge_total p b T hk hm 0 (fun _ => Or.inl rfl)
  have HX := due_all T true hk hm
  have HD : T.spotDebt ≤ height j :=
    (debt_total t h).trans (by
      unfold minimumT; rw [one_div,inv_inv]; exact hg)
  have hi := local_deficit_dry s (uniform Unit) hu.within hu.positive hm (height j) (fun x => le_trans (hu.sub x) (hf x))
  rw [deficit,privateH_const] at hi
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  change T.expenditure _ ≤ _
  norm_num at * <;> linarith


lemma side_deficit :
    ∀ᶠ j : ℕ in atTop, ∀ M J : ℕ, ∀ s : Scene M, ∀ f : Grid M → ℝ,
      s.Safe j J f → (∀ x, f x ≤ exp (height j)) → 0 < s.mass →
      deficit s (channel s.fund.mood) ≤
        10^23*height j-log s.mass := by
  filter_upwards [Fund.fund_est, Fund.envelope_scale, hpoly (3000*capA) 1] with j hH hv h
    M J s f hs hf hm
  let p := s.here
  let c := s.fund
  let A := c.mood; let k := channel A
  let P := s.actor; let d := height j
  let v := fun _ : Grid M => uniform Unit
  let Q := channel (place c.anchor M) (c.anchor.start M)
  have hp := hs.capital
  have h1 := replace_signal P v k (fun _ => Q) (fun i t => ch_pos _ _ _)
  have hE : (P.withNext v).Ex (fun x => (k x.1).kl Q) ≤ F A-log c.anchor.invlen+300 := by
    rw [Ex_withNext]; simp_rw [Ex_const]
    rw [← Ex_const P (F A-log c.anchor.invlen+300)]
    apply Ex_mono_mem _
    intro x hx
    have he : x ∈ c.anchor.block M :=
      block_of_below hp.domain M (piece_support hs.within (actor_def hs.within hs.positive hm) _ hx)
    exact (kl_ex _ _).le.trans (side_entropy hp.effects _ he)
  have ht := local_deficit_dry s (uniform Unit) hs.within hs.positive hm d
    (fun x => (hs.sub x).trans (hf x))
  have hi := hp.solvent
  have H := hp.relative
  have HE := ((hH M).2 s.fund s.here hp).1
  have hr : 1 ≤ d := hv.2.2.1
  change c.bank ≤ (1000+ reserve capA)*d at hi
  change F A ≤ _+3000*c.uses+400*c.spend at H
  change c.spend ≤ 2*(c.bank+1) at HE
  have hT : 3000*(c.uses:ℝ) ≤ d := by
    rw [pow_one] at h
    have hx := hp.under; unfold d c; linarith
  change (P.withNext v).Ex _ ≤ F A-log c.anchor.invlen+300 at hE
  change levels s - P.privateH v ≤ _ at ht
  change levels s - P.privateH k ≤ 10^23*d-log s.mass
  apply le_trans (b:=d-log s.mass+ (F A-log c.anchor.invlen+300))
  · linarith
  unfold reserve capA at *
  change F A ≤ log c.anchor.invlen + _ + _ at H; linarith

/-- Averaging future removals along uniform output paths, not actual input-choice paths. -/
lemma deaths (t : Thread M s) (h : Following j J f t) (hr : 0 < s.norm) :
    t.fee killed ≤ s.mass/s.norm := by
  induction t with
  | blank =>
    simp [fee,stream,Ex_const]; exact div_nonneg (Thread.rooted _ h).mass_lower hr.le
  | ran s q k ih =>
    rw [fee_ran _ h]
    obtain ⟨ha,hb,hc,hd,he,hk⟩ := h
    let P := uniform Bool
    let F := fun b : Bool => (q.smaller b).mass
    have hi (b : Bool) : (k b).fee killed ≤ F b/q.norm := by
      apply ih b (hk b)
      change 0 < q.norm; rw [hb.1.flat]; exact hr
    rw [Ex_add,show (fun b : Bool => killed ⟨s,q,b⟩) = (fun _ => (s.mass-q.mass)/s.norm) from rfl,Ex_const]
    have hh := P.Ex_mono hi
    rw [show P.Ex (fun b => F b / q.norm)=P.Ex F / q.norm by simp_rw [div_eq_mul_inv, Ex_mul]] at hh
    have HX : P.Ex F=q.mass := by
      unfold P F mass; rw [Ex,Fintype.sum_bool, uniform_apply,uniform_apply,Fintype.card_bool,Nat.cast_ofNat]
      simp only [smaller,child]
      rw [avg_split_real q.here]; ring
    rw [HX,hb.1.flat] at hh
    change _ + P.Ex _ ≤ _
    linarith [show (s.mass-q.mass)/s.norm=s.mass/s.norm-q.mass/s.norm by ring]

end FourierLLogL.Dyadic.Procedure.Thread

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Capture_Criterion
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Criteria and their polarized tests -/

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic.Procedure.Capture
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Wire Pulse Thread

variable {M J j : ℕ} {s : Scene M}
open scoped Classical

lemma strength_bounds (b : Bool) {r : ℝ} (hr : 0 < r) (h : r ≤ 1) :
    0 < strength b r ∧ strength b r ≤ r ∧ r^2 ≤ strength b r := by
  have he : r^2 ≤ r := by nlinarith
  cases b <;> simp only [strength, Bool.false_eq_true,↓reduceIte] <;> exact ⟨by positivity,by linarith,by linarith⟩

lemma amp_pos (i : ℕ) (b : Bool) : 0 < amp i b :=
  (strength_bounds b (side_pos i) (side_le i)).1

lemma amp_hi (i : ℕ) (b : Bool) : amp i b ≤ 1 :=
    (strength_bounds b (side_pos i) (side_le i)).2.1.trans (side_le i)

lemma scalar_series (s : Scene M) (A : Form M) (u : Grid M) :
    scalar s u = ∑ z, fz s.here s.wage s.norm A u z := by
  unfold fz scalar
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i hi => ?_
  unfold omegaObs; simp_rw [Complex.ofReal_mul,mul_right_comm
    ((wt s.here s.wage s.norm i):ℂ) _ (chi u i)]
  rw [← Finset.mul_sum,← Complex.ofReal_sum,(channel A i).total]; simp

lemma strong_sum (s : Scene M) (b : Bool) (x : Grid M)
    (ha : 0 ≤ s.wage) (hb : 0 < s.norm) :
    magnitude b s x ≤ ∑ z, ‖fz s.here s.wage s.norm (optic s b) x z‖ := by
  cases b
  · change ‖scalar s x‖ ≤ _
    rw [scalar_series s (optic s false)]; exact norm_sum_le _ _
  · exact energyZ_le s.here ha hb.le _ _

private lemma aim_identity (s : Scene M) (b : Bool) (i : Grid M) (main : Bool)
    (v : Grid M → ℂ) (hp : s.here.valid) (hh : s.here.lev < M)
    (ha : 0 ≤ s.wage) (hb : 0 < s.norm) (hm : 0 < s.mass) :
    let q := s.smaller b
    ∑ z, (v z*fz q.here q.wage q.norm (optic q main) i z).re =
      (2*s.mass/s.norm)*(tracker s main).Ex (fun w =>
        aim (p:=s.here) b w.1*(v w.2*chi i w.1).re) := by
  classical
  intro q
  let A := optic s main
  let L := channel A; let P := s.actor
  let H := fun y : Grid M => aim (p:=s.here) b y
  let c := 2*s.mass/s.norm
  have HE (z : Grid M) :
      (v z*fz q.here q.wage q.norm (optic q main) i z).re =
        ∑ y, c * (P y * (L y z * (H y*(v z*chi i y).re))) := by
    unfold fz; rw [Finset.mul_sum,Complex.re_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    have Hi : omegaObs q.here q.wage q.norm (optic q main) y z =
        c*H y*P y*L y z := by
      unfold omegaObs
      change wt (s.here.child b) s.wage s.norm y*L y z = _
      unfold H Procedure.Capture.aim c P
      rw [actor_def ⟨hp,hh.le⟩ ha hm y,wt_half hp hh]
      split_ifs
      · unfold mass wt; unfold mass at hm; field_simp
      · simp
    rw [Hi,mul_left_comm,Complex.re_ofReal_mul]; ring
  unfold tracker; rw [Ex_withNext]; simp only [HE,← Finset.mul_sum,Ex]
  congr 1
  rw [Finset.sum_comm]
  dsimp only [c,P,H,A,L]
  simp_rw [Finset.mul_sum]

lemma criterion_bias (s : Scene M) (main : Bool) (k : ℕ) (x : Grid M)
    (hp : s.here.valid) (hh : s.here.lev < M) (ha : 0 ≤ s.wage)
    (hx : 0 < s.norm) (hm : 0 < s.mass) (he : intense main s (side k) x) :
    ∃ b : Bool, ∃ f : Grid M → ℂ, (∀ z, ‖f z‖ ≤ 1) ∧
      amp k main /2 ≤ (s.mass/s.norm)*(tracker s main).Ex (fun w =>
        aim (p:=s.here) b w.1 * (f w.2*chi x w.1).re) := by
  obtain ⟨b,hL⟩ := he
  let q := s.smaller b
  let v := fun z => fz q.here q.wage q.norm (optic q main) x z
  let f := fun z => polar (v z)
  have HH := aim_identity s b x main f hp hh ha hx hm
  have He (z : Grid M) : (f z*v z).re=‖v z‖ := polar_identity _
  have H : amp k main ≤ ∑ z, ‖v z‖ := hL.trans (strong_sum q main x ha hx)
  refine ⟨b,f,fun z => polar_unit _,?_⟩
  change ∑ z,(f z*v z).re = _ at HH
  simp_rw [He,mul_div_assoc] at HH
  nlinarith

private lemma test_one (g z : ℂ) (hg : ‖g‖ ≤ 1) (hz : ‖z‖ = 1) :
    |(g*z).re| ≤ 1 := (Complex.abs_re_le_norm _).trans
      (by rw [norm_mul,hz,mul_one]; exact hg)

lemma expensive_intent {s : Scene M} (main : Bool) {k : ℕ} {x : Grid M}
    (hp : s.here.valid) (hh : s.here.lev < M) (ha : 0 ≤ s.wage)
    (hx : 0 < s.norm) (hm : 0 < s.mass) (he : intense main s (side k) x) :
    amp k main /2 ≤ s.mass/s.norm := by
  obtain ⟨b,f,hf,hb⟩ := criterion_bias _ _ _ _ hp hh ha hx hm he
  apply hb.trans
  apply mul_le_of_le_one_right (by positivity)
  refine le_trans (Ex_mono _ (g:=fun _ => 1) fun i => ?_) (Ex_const _ _).le
  unfold aim; split_ifs
  · rw [one_mul]; exact (le_abs_self _).trans (test_one _ _ (hf _) (norm_chi _ _))
  norm_num

lemma edge_prob {s : Scene M} {i : ℕ} (hm : 0 < s.mass) (hn : 0 < s.norm)
    (hp : s.here.ok M) (h : 0 ≤ s.wage) :
    s.mass/s.norm * s.actor.prob (fun x => lanes s.here i M ∧ flanked s.here i x)
      = edgeW s i := by
  classical
  rw [prob_eq,edgeW]
  by_cases hh : lanes s.here i M
  · simp only [hh,ite_true, if_true,true_and]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    split_ifs with H
    · rw [actor_def hp h hm]
      unfold wt mass; unfold mass at hm
      field_simp
    exact mul_zero _
  simp [hh]

/-- Mask of sufficient precision is a biased test under the post law -/
theorem masked_bias {s : Scene M} {i : ℕ} (main : Bool) (x : Grid M)
    (hp : s.here.valid) (he : s.here.lev < M)
    (ha : 0 ≤ s.wage) (hn : 0 < s.norm) (hm : 0 < s.mass) (hM : s.mass ≤ 2*s.norm)
    (h : intense main s (side i) x)
    (hB : ¬ hazard s main i) (r : ℕ) (hr : side r ≤ amp i main /128) :
    ∃ g : Grid M → ℂ, (∀ z, ‖g z‖ ≤ 1) ∧ ∃ f : Grid M → ℝ,
      limitR f (band s.here i r) ∧ (∀ y, 0 ≤ f y ∧ f y ≤ 1) ∧
      expU (fun y => if y∈s.here.block M then 0 else f y) ≤ s.here.len*side r ∧
      amp i main /8 ≤ (tracker s main).Ex (fun y => f y.1*(g y.2*chi x y.1).re) := by
  obtain ⟨b,g,hg,hG⟩ := criterion_bias s main i x hp he ha hn hm h
  obtain ⟨f,hf,hN,hE,hP⟩ := make_mask (M:=M) s.here hp he b i r
  let p := s.here
  let a := amp i main; let v := s.mass/s.norm
  let P := tracker s main
  let w (y : Grid M × Grid M) := (g y.2*chi x y.1).re
  let G (y : Grid M) := lanes p i M ∧ flanked p i y
  let F (y : Grid M × Grid M) := f y.1*w y
  have Hq : v*P.prob (fun y => G y.1) ≤ a/128 := by
    rw [← prob_send P Prod.fst G,show P.send Prod.fst=s.actor from send_fst_withNext _ _]
    rw [edge_prob hm hn ⟨hp,he.le⟩ ha]
    exact le_of_not_ge hB
  have Hw (i) : |w i| ≤ 1 := test_one _ _ (hg _) (norm_chi _ _)
  have H : v * P.Ex (fun i => aim (p:=p) b i.1*w i) ≤
      v* (P.Ex F + P.prob (fun i => G i.1) + side r) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← Ex_const P (side r)]; unfold prob
    rw [← Ex_add,← Ex_add]
    apply Ex_mono_mem; rintro ⟨y,z⟩ h
    have h0 : y∈p.block M := by
      have hh : 0 < s.actor y := pos_of_mul_pos_left h ((channel (optic s main) y).nonneg z)
      exact piece_support ⟨hp,he.le⟩ (actor_def ⟨hp,he.le⟩ ha hm) _ hh
    change aim (p:=p) b y*w (y,z) ≤ f y*w (y,z)+(@ite ℝ (G y) (Classical.propDecidable _) 1 0)+side r
    have hi := abs_le.mp (Hw (y,z))
    have hi' := hN y
    split_ifs with H
    · unfold aim; split_ifs <;> nlinarith [side_pos r]
    have He : |aim (p:=p) b y-f y| ≤ side r := hE y h0 H
    have hY := (mul_le_mul He (Hw (y,z)) (abs_nonneg _) (side_pos r).le)
    rw [← abs_mul,mul_one] at hY
    have hx := (abs_le.mp hY).2
    linarith
  refine ⟨g,hg,f,hf,hN,hP,?_⟩
  have hv : v ≤ 2 := (div_le_iff₀ hn).mpr hM
  have hp' : 0 < v := by unfold v; positivity
  change a/2 ≤ _ at hG
  change _ ≤ v * P.Ex (fun i => aim (p:=p) b i.1*w i) at hG
  have HH : 0 < a := amp_pos _ _
  change a/8 ≤ P.Ex F
  change side r ≤ a/128 at hr
  nlinarith

end FourierLLogL.Dyadic.Procedure.Capture

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Capture_Flex
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # Entropy relative to the adaptive product -/
open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic.Procedure.Capture
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Wire Pulse Thread

variable {M : ℕ} {s q : Scene M}
open scoped Classical

lemma normQ_pos (s : Scene M) (f : ProductRef M) (h : ∀ i j, 0 < f i j) (z) :
    0 < normQ s f z := by
  let Q := s.here.dice M
  obtain ⟨i,hi,he⟩ := Q.exists_le_Ex (f z)
  exact lt_of_lt_of_le (h z i) he

lemma flex_nonneg (s : Scene M) (h : ReadyAt s) (hm : 0 < s.mass)
    (main : Bool) (f : ProductRef M) (hP : ∀ z y, 0 < f z y) :
    0 ≤ flex s main f := by
  let A := optic s main
  let k := channel A
  let Q := s.actor.withNext k
  let P := s.here.dice M
  have hh (z : Grid M) : 0 < ∑ i, P i * f z i := normQ_pos s _ hP z
  let Hq (z : Grid M) : Law (Grid M) := proportional (fun i => P i*f z i)
    (fun i => mul_nonneg (P.nonneg _) (hP _ _).le) (hh z)
  have hz (i z : Grid M) : Hq z i = P i*f z i / normQ s f z := rfl
  have HV (x : Grid M × Grid M) (hx : 0 < Q x) : 0 < P x.1 := by
    apply (dice_positive h.1).mpr
    apply piece_support h.1 (actor_def h.1 h.2 hm)
    exact pos_of_mul_pos_left hx ((k _).nonneg _)
  have hi := Hcond_compare Q Prod.fst Prod.snd Hq (fun i hi => by
    rw [hz]; exact div_pos (mul_pos (HV i hi) (hP _ _)) (normQ_pos s _ hP _))
  have he (i) (hx : 0 < Q i) :
      -log (Hq i.2 i.1) = levels s+(log (normQ s f i.2)-log (f i.2 i.1)) := by
    rw [hz,Real.log_div (mul_pos (HV i hx) (hP _ _)).ne' (normQ_pos s _ hP _).ne',
        Real.log_mul (HV i hx).ne' (hP _ _).ne']
    have HE := (dice_positive h.1).mp (HV i hx)
    unfold levels P
    rw [dice_apply h.1,ite_eq_left HE,Real.log_mul (side_pos _).ne'
      (inv_pos.mpr s.here.len_pos).ne']
    unfold len; simp_rw [side_pow_two,log_inv,log_pow]
    rw [Nat.cast_sub h.1.2]
    ring
  rw [Ex_congr_mem _ he, Ex_add (f:=fun _ => levels s), Ex_const] at hi
  change 0 ≤ levels s -Q.Hcond Prod.fst Prod.snd + Q.Ex _
  linarith

lemma flex_one (s : Scene M) (main : Bool) :
    flex s main (fun _ _ => 1) = deficit s (channel (optic s main)) := by
  simp_rw [flex,normQ,Ex_const,log_one,sub_zero,add_zero]


lemma track_shift {s : Scene M} (main : Bool) {v : Fork M} (he : v.src = s)
    (h : v.TrueLaw) (k : ∀ i, optic (v.dst i) main = optic s main)
    (g : Bool → Grid M × Grid M → ℝ) :
    v.probs.Ex (fun i => (tracker (v.dst i) main).Ex (g i)) =
    (tracker s main).Ex (fun x => g (v.bit x.1) x) := by
  subst s
  unfold tracker
  simp_rw [k,Ex_withNext]
  exact expect_bit h (fun i x => (channel _ x).Ex (fun y => g i (x,y)))

lemma flex_keep (main : Bool) {s q : Scene M} (h : Less s q) (hh : ReadyAt s)
    (hp : ReadyAt q) (hm : 0 < s.mass)
    (f : ProductRef M) (hF : ∀ i j, 0 < f i j) :
    let P := (keep s q).snip.probs
    P true * flex q main f ≤ flex s main f + P.entropy := by
  intro P
  let v := (keep s q).snip
  have he := keep_true h hh hp hm
  let A := optic s main; let k := channel A
  have hX (i : Bool) : optic (v.dst i) main = A := by
    cases i
    · rfl
    change optic q main=optic s main; simp [optic,h.fund]
  have hi (i) : (v.dst i).here=s.here := keep_here h _
  let Z (i : Grid M × Grid M) := log (normQ s f i.2)-log (f i.2 i.1)
  have hv : P.Ex (fun i => flex (v.dst i) main f) ≤ flex s main f + P.entropy := by
    have hi' := track_shift main (v:=v) rfl he hX (fun _ => Z)
    have heq (i z) : normQ (v.dst i) f z = normQ s f z := by unfold normQ; rw [hi]
    have hE' : P.Ex (fun i => deficit (v.dst i) k) ≤ deficit s k + P.entropy := by
      have he := conditioned_balance k v he
      unfold deficit; rw [Ex_sub]; have hz (b) : levels (v.dst b)=levels s := by unfold levels; rw [hi]
      simp_rw [hz,Ex_const]
      have HE := old_entropy_cost v k
      change _+_= s.actor.privateH k at he
      unfold P v at *
      linarith
    have hF (i) : flex (v.dst i) main f =
        deficit (v.dst i) k + (tracker (v.dst i) main).Ex Z := by
      unfold flex; simp_rw [heq,hX]; rfl
    simp_rw [hF,Ex_add]
    change P.Ex _ + v.probs.Ex _ ≤ deficit s k + (tracker s main).Ex Z + _
    rw [hi']
    change _ + (tracker s main).Ex Z ≤ _
    linarith
  rw [Ex,Fintype.sum_bool] at hv
  have hE : 0 ≤ P false * flex (v.dst false) main f := by
    rcases eq_or_lt_of_le (P.nonneg false) with H|H; rw [← H,zero_mul]
    exact mul_nonneg H.le <| flex_nonneg _ (other_ok h hh)
      ((true_mass he).mp H) _ _ hF
  exact (le_add_of_nonneg_right hE).trans hv

lemma flex_down (main : Bool) (s : Scene M) (hp : s.here.valid) (hh : s.here.lev < M)
    (ha : 0 ≤ s.wage) (hm : 0 < s.mass)
    (f : ProductRef M) (hF : ∀ i j, 0 < f i j) :
    (step s).probs.Ex (fun i => flex (s.smaller i) main f) ≤ flex s main f := by
  let P := tracker s main; let v := step s
  let k := channel (optic s main)
  have hx (i : Bool) : channel (optic (s.smaller i) main) = k := rfl
  let g (x : Grid M × Grid M) := v.bit x.1
  have H := step_true hp hh ha hm
  let q (z : Grid M) (b : Bool) : ℝ := normQ (s.smaller b) f z/(2*normQ s f z)
  have HQ (z i) : 0 < q z i := div_pos (normQ_pos _ _ hF _) (by have := normQ_pos s f hF z; positivity)
  let Q (z : Grid M) : Law Bool :=
    ⟨q z,fun i => (HQ z i).le,by
      rw [Fintype.sum_bool]
      have HE :
          normQ s f z=(normQ (s.smaller false) f z+normQ (s.smaller true) f z)/2 :=
        s.here.dice_child hp hh _
      have hh := normQ_pos s f hF z
      simp only [q]; field_simp <;> linarith⟩
  have he := Hcond_compare P g Prod.snd Q (fun i _ => HQ _ _)
  have hl (i : Grid M × Grid M) : -log (Q i.2 (g i)) =
      log 2+log (normQ s f i.2)-log (normQ (s.smaller (g i)) f i.2) := by
    change -log (q _ _) = _
    unfold q; have hx := normQ_pos s f hF i.2
    rw [log_div (normQ_pos _ _ hF _).ne' (by positivity),log_mul (by norm_num) hx.ne']; ring
  rw [funext hl] at he
  let D (b : Bool) (x : Grid M × Grid M) :=
    log (normQ (s.smaller b) f x.2)-log (f x.2 x.1)
  have hi : P.Hcond g Prod.snd = sideH v k := rfl
  rw [hi] at he
  have hT :
      v.probs.Ex (fun i => (tracker (s.smaller i) main).Ex (D i)) = P.Ex fun x => D (g x) x :=
    track_shift main (v:=v) rfl H (fun _ => rfl) D
  have hhE : v.probs.Ex (fun b => (s.smaller b).actor.privateH k) =
      s.actor.privateH k-sideH v k := by
    have Hh := conditioned_balance k v H
    change v.probs.Ex (fun b => (s.smaller b).actor.privateH k)+_=s.actor.privateH k at Hh
    linarith
  change v.probs.Ex (fun b => deficit _ k + (tracker _ _).Ex (D b)) ≤ _
  unfold flex deficit
  simp_rw [levels_child s hh, Ex_add v.probs]
  rw [show v.probs.Ex (fun x => _-_) = levels s-log 2-v.probs.Ex
      (fun b => (s.smaller b).actor.privateH k) by rw [Ex_sub (f:=fun _ => levels s-log 2),Ex_const],hT,hhE]
  unfold D at *
  simp_rw [Ex_sub] at *
  change _ ≤ levels s-s.actor.privateH k+(P.Ex _-P.Ex _)
  rw [Ex_add (f:=fun _=>log 2),Ex_const] at he
  linarith

end FourierLLogL.Dyadic.Procedure.Capture

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Capture_Book
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic.Procedure.Capture
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Wire Pulse Thread

variable {M : ℕ}
open scoped Classical

lemma atReach_neg {d : Finset (Grid M)} {r : ℝ} {x : Grid M} (h : atReach d r x) :
    atReach d r (-x) := by
  obtain ⟨i,h1,h2⟩ := h
  exact ⟨-i,enclosed_neg h1,by rw [show -x- -i= -(x-i) by ring,rad_even]; exact h2⟩

lemma tinted_mul {d : Finset (Grid M)} {r s : ℝ} {f g : Grid M → ℝ} (hf : tinted d r f)
    (hg : limitR g s) : tinted d (r+s) (fun i => f i*g i) := by
  intro i hi
  simp only [Complex.ofReal_mul]
  rw [fc_prod]
  apply Finset.sum_eq_zero; intro j _
  by_cases h : atReach d r j
  · obtain ⟨v,hv,H⟩ := h
    have hX : s < rad (i-j) := by
      by_contra! he; apply hi; refine ⟨v,hv,?_⟩
      have hZ := rad_add (i-j) (j-v); rw [sub_add_sub_cancel] at hZ; linarith
    rw [hg _ hX,mul_zero]
  rw [hf j h,zero_mul]

lemma tinted_cancel {d : Finset (Grid M)} {r : ℝ} {f : Grid M → ℝ} (hf : tinted d r f)
    {i : Grid M} (hh : ¬ atReach d r i) (c : ℂ) :
    expU (fun x => f x*(c*chi i x).re)=0 := by
  have H : c* fc (fun x => (↑(f x):ℂ)) (-i) = 0 := by
    rw [hf (-i) (fun h => hh (by simpa using atReach_neg h)),mul_zero]
  unfold fc at H
  rw [expU_cx,← Cx_lmul] at H
  have HE := congrArg Complex.re H
  simp_rw [re_Cx,neg_neg,mul_left_comm c, Complex.re_ofReal_mul,← expU_ex,
    Complex.zero_re] at HE
  exact HE

lemma tinted_one (d : Finset (Grid M)) {r : ℝ} (h : 0 ≤ r) : tinted d r (fun _ => 1) := by
  intro i hi
  have hn : ¬ enclosed d 1 i := by
    intro H; apply hi; exact ⟨i,H,by simp [rad,h]⟩
  simp only [Complex.ofReal_one]; exact spanned_one _ _ hn

lemma tinted_extend (f g : Grid M → ℝ) (d : Finset (Grid M)) (r s : ℝ) (hf : tinted d r f)
    (hg : limitR g s) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (i : Grid M) (hi : ¬ atReach d (r+s) i) (c : ℂ) :
    i∉d ∧ tinted (insert i d) (r+s)
      (fun x => f x*(1+g x*(c*chi i x).re)) := by
  have hx : i∉d := fun H => hi ⟨i,enclosed_mem _ H,by simp [rad] <;> linarith⟩
  let F : Grid M → ℂ := fun x => (f x * g x:ℝ)
  have Hf : ∀ x, ¬ atReach d (r+s) x → fc F x=0 := tinted_mul hf hg
  refine ⟨hx,?_⟩
  intro x hh
  have H (p : Grid M) (h : ¬ atReach (insert i d) (r+s) x)
      (j : ℤ) (hj : |j| ≤ 1) (heq : x=p+j•i) :
      ¬ atReach d (r+s) p := by
    intro hL
    obtain ⟨u,hu,hb⟩ := hL
    apply h
    refine ⟨u+j•i,enclosed_insert hx hu j (by simpa using hj),?_⟩
    rw [heq]; simpa only [add_sub_add_right_eq_sub] using hb
  have hX : ¬ atReach d (r+s) x := H x hh 0 (by norm_num) (by simp)
  have hA : ¬ atReach d r x := by
    rintro ⟨p,hp,hb⟩
    exact hX ⟨p,hp,by linarith⟩
  have hB : ¬ atReach d (r+s) (x-i) := H _ hh 1 (by norm_num) (by simp)
  have hC : ¬ atReach d (r+s) (x+i) := H _ hh (-1) (by norm_num) (by simp)
  have he (x) :
    (↑(f x * (1 + g x *(c*chi i x).re)):ℂ) = (↑(f x):ℂ)+F x*((c*chi i x).re) := by
    unfold F; push_cast <;> ring
  simp_rw [he,fc_add,hf x hA]
  have ht := expand_one_step F c i x
  rw [Hf x hX,Hf (x-i) hB,Hf (x+i) hC] at ht
  have h₁ (x) : F x*(1+(↑((c*chi i x).re):ℂ))=F x+F x*((c*chi i x).re) := by ring
  simp_rw [h₁,fc_add,Hf x hX] at ht
  exact ht.trans (by ring)

namespace Chart

lemma classic_sound (M : ℕ) : (classic M).Sound :=
    ⟨le_rfl, by simp [classic,size,side], fun z => tinted_one _ le_rfl⟩
lemma Sound.pos (c : Chart M) (h : c.Sound) (z y) : 0 < c.refs z y :=
  lt_of_lt_of_le (side_pos _) (h.total z y).1

end Chart

end FourierLLogL.Dyadic.Procedure.Capture

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Capture_Append
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section

namespace OAI

namespace FourierLLogL.Dyadic.Procedure.Capture
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Wire Pulse Thread Chart

variable {M : ℕ}
open scoped Classical

private lemma leak_gate (i n : ℕ) (main : Bool) :
    side (offset i n) ≤ amp i main/128 ∧
    2^n*side (offset i n) ≤ side n*(amp i main/128) := by
  have hi : side i ^2 ≤ amp i main := (strength_bounds main (side_pos _) (side_le _)).2.2
  have he' := side_le n
  have he := side_pos n
  have hs : side (offset i n) = side 16 * side i^2*side n^2 := by simp [offset,side,pow_add,pow_mul]
  have hP : side 16 ≤ 1/128 := by norm_num [side]
  have hQ : 2^n*side n=(1:ℝ) := by rw [mul_comm,side_card]
  rw [hs]
  have hn' : side 16*side i^2 ≤ amp i main/128 := by
    calc
      _ ≤ (1/128)*amp i main := mul_le_mul hP hi (sq_nonneg _) (by norm_num)
      _ = _ := by ring
  constructor
  · refine le_trans (mul_le_of_le_one_right (mul_nonneg (side_pos _).le (sq_nonneg _)) ?_) hn'; nlinarith
  calc
    _ = side n*(side 16*side i^2) := by
        rw [show 2^n * (side 16*side i^2*side n^2) =
            (2^n * side n)*(side n*(side 16*side i^2)) by ring,hQ,one_mul]
    _ ≤ _ := by gcongr

private lemma boundary_leak (p : Node) (hp : p.ok M) (F g : Grid M → ℝ)
    (hF : ∀ x, 0 ≤ g x ∧ |F x| ≤ g x) (hG : expU F=0) (L : ℝ)
    (he : expU (fun x => if x∈p.block M then 0 else g x) ≤ L*p.len) :
    (p.dice M).Ex F ≤ L := by
  let f (x : Grid M) := if x∈p.block M then F x else 0
  let g' (x : Grid M) := if x∈p.block M then 0 else g x
  have hE (x : Grid M) : f x ≤ F x+g' x := by
    unfold f g'; split_ifs
    · rw [add_zero]
    · linarith [(abs_le.mp (hF x).2).1]
  have hX : expU f ≤ L*p.len := by
    apply le_trans (b:=expU (fun x => F x+g' x))
    · rw [expU_ex,expU_ex]; apply Ex_mono _ hE
    rw [expU_add,hG,zero_add]; exact he
  have hh : (p.dice M).Ex F = expU f / p.len := by
    rw [← avg_ex hp,avg]; rw [div_eq_inv_mul,smul_eq_mul]
    congr 2
  rw [hh]
  exact (div_le_iff₀ p.len_pos).mpr hX

theorem append_choose (main : Bool) (i : ℕ) {q : Scene M}
    (hp : q.here.valid) (he : q.here.lev < M) (ha : 0 ≤ q.wage) (hn : 0 < q.norm)
    (hm : 0 < q.mass) (hM : q.mass ≤ 2*q.norm) (hE : ¬ hazard q main i)
    (D : Chart M) (hD : D.Sound)
    (x : Grid M) (hx : intense main q (side i) x)
    (hX : ¬ atReach D.items (D.wide+band q.here i (offset i D.size)) x) :
    ∃ C : Chart M, C.items=insert x D.items ∧ D.size+1=C.size ∧
      C.wide=D.wide+band q.here i (offset i D.size) ∧ C.Sound ∧
      flex q main C.refs + price main i ≤ flex q main D.refs := by
  let r := offset i D.size
  let p := band q.here i r
  let a := amp i main; let t := a/128
  let P := tracker q main; let U := q.here.dice M
  have hR : 0 ≤ p := by unfold p band; positivity
  have h₀ : 0 < a := amp_pos _ _
  have hT : 0 < t := by unfold t; positivity
  have h₁ : a ≤ 1 := amp_hi _ _
  obtain ⟨g,hg,f,hf,hY,hZ,hW⟩ := masked_bias main x hp he ha hn hm hM hx hE r (leak_gate i D.size main).1
  let B := D.refs
  let Y (z y : Grid M) := f y * (g z * chi x y).re
  let L (z y : Grid M) := 1+t*Y z y
  let C : Chart M := ⟨fun z y => B z y*L z y, insert x D.items, D.wide+p⟩
  have HT (z y) : |Y z y| ≤ 1 := by
    unfold Y; rw [abs_mul]
    have hfy : |f y| ≤ 1 := by simpa only [abs_of_nonneg (hY y).1] using (hY y).2
    have hgy : |(g z * chi x y).re| ≤ 1 :=
      (Complex.abs_re_le_norm _).trans (by rw [norm_mul,norm_chi,mul_one]; exact hg _)
    exact (mul_le_mul_of_nonneg_right hfy (abs_nonneg _)).trans (by simpa using hgy)
  have HF (z y) : 1/2 ≤ L z y ∧ L z y ≤ 2 := by
    unfold L t; rcases abs_le.mp (HT z y) with ⟨hh1,hh2⟩; constructor <;> nlinarith
  have HH (z) :
      x∉D.items ∧ tinted C.items C.wide (C.refs z) := by
    convert tinted_extend _ _ _ _ _ (hD.radius z) hf hD.bound hR
      x hX ((t:ℂ)*g z) using 2
    · dsimp only [C,B,L,Y]
      funext y; rw [mul_assoc (a:=(t:ℂ)),Complex.re_ofReal_mul]; ring
  have HX : C.size=D.size+1 := Finset.card_insert_of_notMem (HH 0).1
  have HL : C.Sound := by
    constructor
    · exact add_nonneg hD.bound hR
    · intro z y
      rcases HF z y with ⟨hh1,hh2⟩
      rcases hD.total z y with ⟨HE1,HE2⟩
      have he := side_pos D.size
      rw [HX, side_succ,pow_succ]
      unfold C B
      dsimp only
      constructor <;> nlinarith
    intro z; exact (HH z).2
  refine ⟨C,rfl,HX.symm,rfl,HL,?_⟩
  have HE (z : Grid M) : log (normQ q C.refs z) - log (normQ q B z) ≤ t*(a/128) := by
    have hv (y) : |B z y*Y z y| ≤ 2^D.size * f y := by
      have he : 0 ≤ B z y := ((Chart.Sound.pos D hD) _ _).le
      have hM := hY y
      unfold Y; simp_rw [abs_mul,abs_of_nonneg he, abs_of_nonneg hM.1]
      rw [← mul_assoc]
      refine le_trans (mul_le_of_le_one_right (mul_nonneg he hM.1) ?_) ?_
      · exact (Complex.abs_re_le_norm _).trans (by rw [norm_mul,norm_chi,mul_one]; exact hg _)
      exact mul_le_mul_of_nonneg_right (hD.total _ _).2 hM.1
    have hh : U.Ex (fun y => B z y*Y z y) ≤ 2^D.size * side r := by
      apply boundary_leak _ ⟨hp,he.le⟩ _ (fun y => 2^D.size*f y)
        (fun i => ⟨by have hx := (hY i).1; positivity,hv i⟩)
      · unfold Y B; simp_rw [← mul_assoc]
        exact tinted_cancel (tinted_mul (hD.radius z) hf) hX _
      · rw [expU_ex]; rw [expU_ex] at hZ
        simp_rw [show ∀ x : Grid M, (if x∈q.here.block M then (0:ℝ) else 2^D.size*f x) =
          2^D.size*(if x∈q.here.block M then 0 else f x) from fun x => by split_ifs <;> ring, Ex_lmul]
        apply le_trans (mul_le_mul_of_nonneg_left hZ (by positivity))
        exact le_of_eq (by ring)
    have hn : normQ q C.refs z=normQ q B z+t* U.Ex (fun y => B z y*Y z y) := by
      change U.Ex _ = U.Ex _ + _
      rw [← Ex_lmul,← Ex_add]
      congr 1; funext i
      change B z i*(1+t*Y z i) = _
      ring
    have hG : side D.size ≤ normQ q B z :=
      le_trans (Ex_const U _).ge (Ex_mono U fun i => (hD.total _ _).1)
    have h₃ : 0 < normQ q B z := normQ_pos _ _ (Chart.Sound.pos D hD) _
    have h₄ : 0 < normQ q C.refs z := normQ_pos _ _ (Chart.Sound.pos C HL) _
    rw [← log_div h₄.ne' h₃.ne']
    apply le_trans (Real.log_le_sub_one_of_pos (div_pos h₄ h₃))
    have hl : 2^D.size * side r ≤ side D.size*(a/128) := (leak_gate _ _ main).2
    refine sub_le_iff_le_add.mpr ((div_le_iff₀ h₃).mpr ?_)
    nlinarith [hh.trans (hl.trans (mul_le_mul_of_nonneg_right hG (by positivity : 0 ≤ a/128)))]
  have h₃ : t*(a/8) - 2*t^2 ≤ P.Ex (fun i => log (L i.2 i.1)) := by
    let W (i : Grid M × Grid M) := Y i.2 i.1
    have hi (i : Grid M × Grid M) :
        t*W i - 2*t^2 ≤ log (L i.2 i.1) := by
      have hW := HT i.2 i.1
      have hX : |t* W i| ≤ t := by
        rw [abs_mul,abs_of_nonneg hT.le]
        exact mul_le_of_le_one_right hT.le hW
      have hF : log (1+t*W i) ≥ t*W i -2*(t*W i)^2 :=
        log_shift_bound _ (hX.trans (by unfold t; linarith))
      change _ ≤ log (1+t*W i)
      have hE := pow_le_pow_left₀ (abs_nonneg _) hX 2; rw [sq_abs] at hE
      linarith
    have HT := P.Ex_mono hi
    rw [Ex_sub,Ex_lmul,Ex_const] at HT
    change a/8 ≤ P.Ex W at hW
    nlinarith
  unfold flex
  let delta := fun (F : ProductRef M) (i : Grid M × Grid M) => log (normQ q F i.2)-log (F i.2 i.1)
  have HX (i : Grid M × Grid M) :
      delta C.refs i+log (L i.2 i.1) ≤ delta B i+t*(a/128) := by
    unfold delta
    have heq : C.refs i.2 i.1=B i.2 i.1*L i.2 i.1 := rfl
    rw [heq,Real.log_mul ((Chart.Sound.pos D hD) _ _).ne'
      (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (HF _ _).1).ne']
    linarith [HE i.2]
  have He := Ex_mono P HX
  rw [Ex_add,Ex_add,Ex_const] at He
  unfold price
  change _+ P.Ex (delta C.refs)+ a^2/2048 ≤ _ + P.Ex (delta D.refs)
  unfold t B at *
  nlinarith

end FourierLLogL.Dyadic.Procedure.Capture

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Capture_Curve
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Adaptive frequency list along a plateau -/

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic.Procedure.Capture
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Wire Pulse Thread Chart

variable {M J j : ℕ}
open scoped Classical

lemma speed_le {p q : Node} (h : p.lev ≤ q.lev) {i n m : ℕ} (he : n ≤ m) :
    speed p i n ≤ speed q i m := by
  unfold speed band offset
  gcongr; norm_num

lemma widen_done (main : Bool) (i : ℕ) {q : Scene M}
    (hp : q.here.valid) (he : q.here.lev < M) (ha : 0 ≤ q.wage) (hn : 0 < q.norm)
    (hm : 0 < q.mass) (hM : q.mass ≤ 2*q.norm)
    (c : Chart M) (h : c.Sound) : ∃ d, Widen q i main c d := by
  classical
  let b := Fintype.card (Grid M)
  suffices H : ∀ n : ℕ, ∀ c : Chart M, b-c.size=n → c.Sound →
      ∃ d, Widen q i main c d from H _ _ rfl h
  intro n; induction n using Nat.strong_induction_on with
  | h n ih =>
  intro c heq h
  by_cases hv : ¬ hazard q main i → ∀ x, intense main q (side i) x →
      atReach c.items (c.wide+speed q.here i c.size) x
  · exact ⟨c,h,Finset.Subset.refl _,by simp,id,Or.inl rfl,hv⟩
  push Not at hv
  obtain ⟨hH,x,hx,hB⟩ := hv
  obtain ⟨d,h1,h2,h3,h4,h5⟩ := append_choose _ _ hp he ha hn hm hM hH c h x hx hB
  have hd : b-d.size < n := by
    have H : d.size ≤ b := Finset.card_le_univ _; omega
  obtain ⟨t,h₁,h₂,h₃,h₄,h₅,h₆⟩ := ih _ hd d rfl h4
  refine ⟨t,h₁,Finset.Subset.trans ?_ h₂,?_,fun hk => h₄ ?_,Or.inr
    (expensive_intent main hp he ha hn hm hx), h₆⟩
  · rw [h1]; exact Finset.subset_insert _ _
  · rw [← h2] at h₃; push_cast at *
    linarith
  unfold localSize at *; rw [h3,← h2]; push_cast
  have hi' : speed q.here i c.size ≤ speed q.here i (c.size+1) := speed_le le_rfl (by omega)
  change c.wide+speed q.here i c.size ≤ _
  nlinarith [Nat.cast_nonneg (α:=ℝ) c.size]

lemma zoom_spec {s q : Scene M} {l}
    (t : Chart M) (hp : t.Sound) (i : ℕ) (main : Bool) {f : Grid M → ℝ}
    (h : Following j J f (Thread.ran s q l)) :
    Widen q i main t (zoom q i main t) := by
  unfold zoom; split
  · exact Classical.choose_spec _
  · rename_i hF; apply False.elim; apply hF
    obtain ⟨ha,hb,hc,hd,he,hk⟩ := h
    have hS := hd.2.2; unfold enter at hS
    have ht := hd.1.2.2
    exact widen_done main _ hc.within.1 (rooted _ (hk false)).within.2 hc.positive (by linarith) ht
      (by linarith) _ hp


lemma buildup_ran (i : ℕ) (main : Bool) (q : Chart M) (b : Beat M) (l : List (Beat M)) :
    buildup i main q (b::l) = (zoom b.post i main q).size - (q.size:ℝ) +
      buildup i main (zoom b.post i main q) l := by simp only [buildup,goal] <;> ring

lemma buildup_total (s : Scene M) (t : Thread M s) (f : Grid M → ℝ)
    (h : Following j J f t) (main : Bool) (i : ℕ) (C : Chart M) (hC : C.Sound)
    (hn : 0 < s.norm) :
    (amp i main/2*price main i)*(s.here.dice M).Ex (fun x => buildup i main C (t.stream x)) ≤
      s.mass/s.norm*chartDebt s j C main := by
  induction t generalizing C with
  | blank s =>
    have hh := rooted _ h
    rcases eq_or_lt_of_le hh.mass_lower with H|H
    · simp [stream,buildup,goal,← H,Ex_const]
    have hF := flex_nonneg _ ⟨hh.within,hh.positive⟩ H main _ (Chart.Sound.pos C hC)
    have hp : 0 ≤ s.mass/s.norm*chartDebt s j C main := mul_nonneg (by positivity)
      (add_nonneg hF (inv_nonneg.mpr (minimum_pos j).le))
    simpa only [stream,buildup,goal,sub_self,Ex_const,mul_zero] using hp
  | ran s q k ih =>
    let Z := zoom q i main C
    let A := amp i main; let b := price main i
    let G (u : Chart M) (t : Scene M) := flex t main u.refs
    let B := (minimumT j)⁻¹
    let v := step q; let m := (keep s q).snip
    have hm' := pre_pos h
    have hD : Widen q i main C Z := zoom_spec _ hC i main h
    have hd := debt_at h
    rw [stream_branch k h (fun l _ => buildup i main C l)]
    have he b' :
        (q.smaller b').norm = q.norm := rfl
    obtain ⟨ha,hb,hc,hf,ht,hk⟩ := h
    have hs' : ReadyAt s := ⟨ha.within,ha.positive⟩
    have hq' : ReadyAt q := ⟨hc.within,hc.positive⟩
    have hQ : 0 < q.norm := by rw [hb.1.flat]; exact hn
    have hq := hf.1.2.2
    have hv : q.here.lev < M := (rooted _ (hk false)).within.2
    have hF := flex_down main q hc.within.1 hv hc.positive hq Z.refs (Chart.Sound.pos _ hD.sonic)
    have hS := flex_keep main hb.1 hs' hq' hm' _ (Chart.Sound.pos _ hC)
    have hK : m.probs true * s.mass=q.mass := (kept_mass hb.1 hs' hq' hm').symm
    have hz : 0 ≤ (Z.size:ℝ)-C.size := by
      apply sub_nonneg.mpr
      exact_mod_cast Finset.card_le_card hD.extend
    have HP : 0 ≤ b := by unfold b price; positivity
    let d := (Z.size:ℝ)-C.size
    have hP : A/2*b*d ≤ q.mass/q.norm*(b*d) := by
      rcases hD.mass with H|H
      · unfold d; simp [H]
      · rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right H (mul_nonneg HP hz)
    let D (u) := G Z (q.smaller u)+B
    have hh (u : Bool) :
      (A/2*b)* ((q.smaller u).here.dice M).Ex (fun x => buildup i main Z ((k u).stream x)) ≤
        (q.smaller u).mass/q.norm * D u := ih u (hk u) Z hD.sonic hQ
    let U := uniform Bool
    let x (u : Bool) := ((q.smaller u).here.dice M).Ex (fun x => buildup i main Z ((k u).stream x))

    have HI : U.Ex (fun z => ((q.smaller z).mass/q.norm)*D z) ≤
        q.mass/q.norm*(G Z q +B) := by
      have He := output_split q hc.within.1 hv hc.positive hq (fun z => q.norm⁻¹*D z)
      have HM : (step q).probs.Ex D ≤ G Z q+B := by
        unfold D; rw [Ex_add,Ex_const]
        exact add_le_add_left hF B
      rw [Ex_lmul] at He
      calc
        _ = q.mass*(q.norm⁻¹ * v.probs.Ex D) := by
          unfold U v; rw [He]; congr 1; funext z; ring
        _ ≤ _ := by
          rw [← mul_assoc,← div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left HM (by positivity)
    have HS :
        (A/2*b)*(U.Ex fun z => d+x z) ≤ q.mass/q.norm*(b*d+G Z q+B) := by
      rw [Ex_add (f:=fun _ => d),Ex_const,mul_add,← Ex_lmul]
      have HH := U.Ex_mono hh
      change U.Ex (fun z => A/2*b*x z) ≤ _ at HH
      apply le_trans (add_le_add hP (HH.trans HI)); rw [mul_add,mul_add]
      exact le_of_eq (by ring)
    simp_rw [buildup_ran,Ex_add,Ex_const]
    have hhT : (A/2*b)*(d+U.Ex x) ≤ q.mass/q.norm*(b*d+G Z q+B) := by
      rw [Ex_add (f:=fun _=>d),Ex_const] at HS; exact HS

    have hg3 :
        q.mass/q.norm*(b*d+G Z q+B) ≤ s.mass/s.norm*(G C s+B) := by
      rw [hb.1.flat,← hK]
      have hx : b*d + G Z q ≤ G C q := by
        have hi := hD.paid; change G Z q + b*d ≤ G C q at hi; linarith
      have ht : m.probs true*(b*d+G Z q+B) ≤ G C s+B := by
        change m.probs.entropy ≤ B*m.probs false at hd
        change m.probs true*G C q ≤ G C s+m.probs.entropy at hS
        have HQ : m.probs true + m.probs false = 1 := by simpa only [Fintype.sum_bool] using m.probs.total
        nlinarith [m.probs.nonneg true,show B * (m.probs true + m.probs false) = B by rw [HQ]; ring]
      rw [mul_div_assoc,mul_comm (m.probs true),mul_assoc (a:=s.mass/s.norm)]
      exact mul_le_mul_of_nonneg_left ht (div_nonneg hm'.le hn.le)
    change A/2*b*(d+U.Ex x) ≤ s.mass/s.norm*(G C s+B)
    exact hhT.trans hg3

end FourierLLogL.Dyadic.Procedure.Capture

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Plateau_Features
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite joint observation moments -/
open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic.Procedure
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Wire Pulse Thread
variable {M J j : ℕ} {s q : Scene M} {α β : Type} [Fintype α] [Fintype β]
open scoped Classical

lemma ante_nonneg (s : Scene M) (hs : 0 ≤ s.wage) (hp : 0 ≤ s.norm) (x : Grid M) : 0 ≤ ante s x :=
    wt_nonneg _ hs hp _
lemma ante_total (s : Scene M) (hp : s.here.ok M) : ∑ x, ante s x = share s := wt_total _ hp _ _

lemma ante_split (s : Scene M) (hp : s.here.valid) (hM : s.here.lev < M) (x : Grid M) :
    ante (s.smaller false) x + ante (s.smaller true) x=2*ante s x := by
  unfold ante
  simp only [smaller, wt_half hp hM]
  by_cases hh : x∈s.here.block M
  · have h₁ := Set.disjoint_left.mp (s.here.block_separate M)
    rw [block_union] at hh
    rcases hh with hh|hh
    · simp [child,hh,h₁ hh]
    · have h2 : x∉s.here.L.block M := fun he => h₁ he hh
      simp [child,hh,h2]
  · have h (b : Bool) : ¬ x∈(s.here.child b).block M := fun h => hh
      (block_of_below (child_below _ _) _ h)
    simp_rw [ite_eq_right (h _),wt,dice_apply ⟨hp,hM.le⟩,ite_eq_right hh,zero_mul,zero_div]
    ring

lemma share_split (s : Scene M) :
    share (s.smaller false)+share (s.smaller true)=2*share s := by
  unfold share mass; rw [show s.here.avg s.wage = _ from s.here.avg_split_real s.wage]
  dsimp only [smaller,child] <;> ring

lemma nonnegative_hist (s : Scene M) (hs : 0 ≤ s.wage) (hp : 0 ≤ s.norm) (k : Grid M → Law α)
    (z : α) : 0 ≤ hist s k z :=
  Finset.sum_nonneg fun i _ => mul_nonneg (ante_nonneg s hs hp _) ((k i).nonneg _)

lemma total_hist (s : Scene M) (hp : s.here.ok M) (k : Grid M → Law α) :
    ∑ z, hist s k z=share s := by
  unfold hist
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, Law.total,mul_one]
  exact ante_total s hp

lemma hist_split (s : Scene M) (hp : s.here.valid) (hh : s.here.lev < M)
    (k : Grid M → Law α) (z : α) :
    hist (s.smaller false) k z + hist (s.smaller true) k z = 2*hist s k z := by
  unfold hist; rw [← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have H := ante_split s hp hh i
  unfold ante at H
  rw [← add_mul,H,mul_assoc]

lemma hist_le {s q : Scene M} (h : Less s q) (hs : ReadyAt s) (hh : 0 ≤ s.norm)
    (k : Grid M → Law α) (z : α) :
    hist q k z ≤ hist s k z := by
  unfold hist wt; rw [h.here,h.flat]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ ((k _).nonneg _)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (h.antitone hs.2 i)
    ((s.here.dice M).nonneg i)) hh

lemma fisher_range (s : Scene M) (hp : s.here.valid) (hh : s.here.lev < M)
    (hs : 0 ≤ s.wage) (he : 0 ≤ s.norm) (k : Grid M → Law α) : 0 ≤ fisher s k ∧ fisher s k ≤ share s := by
  have hM := nonnegative_hist s hs he k
  constructor
  exact Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hM i)
  rw [← total_hist s ⟨hp,hh.le⟩ k]
  apply Finset.sum_le_sum; intro i _
  have h1 (b : Bool) := nonnegative_hist (s.smaller b) hs he k i
  have h2 := hist_split _ hp hh k i
  unfold diff
  rcases eq_or_lt_of_le (hM i) with hm|hm
  · rw [← hm,div_zero]
  apply (div_le_iff₀ hm).mpr
  nlinarith [h1 true,h1 false,mul_nonneg (h1 true) (h1 false)]

lemma fz_split (s : Scene M) (hp : s.here.valid) (hh : s.here.lev < M)
    (A : Form M) (i z : Grid M) :
    fz s.here.L s.wage s.norm A i z + fz s.here.R s.wage s.norm A i z =
      2*fz s.here s.wage s.norm A i z := by
  unfold fz omegaObs
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  have H := ante_split s hp hh x
  simp_rw [ante,smaller,child] at H
  rw [← add_mul,← Complex.ofReal_add,← add_mul,H]
  push_cast <;> ring

end FourierLLogL.Dyadic.Procedure

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Snapshot_Measure
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section

namespace OAI

namespace FourierLLogL.Dyadic.Procedure.Snapshot
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Wire Pulse Thread Capture
variable {M : ℕ}
open scoped Classical


private lemma see_as_H (s : Scene M) (b : Bool) (d : Finset (Grid M)) (e : ℕ) :
    let P := tracker s b
    s.actor.privateH (sight s b d e) =
      P.Hcond Prod.fst (fun i => (i.2, tiles e d i.1)) := by
  intro P
  let g : Grid M × Grid M → Grid M × Dome e d :=
    fun i => (i.1,i.2,tiles e d i.1)
  have H : s.actor.withNext (sight s b d e) = P.send g := by
    apply ext_of_Ex; intro f
    simp_rw [P,tracker,Ex_send,Ex_withNext,sight,Ex_send]
    rfl
  rw [privateH,H,Hcond_send]

lemma sight_budget (s : Scene M) (b : Bool) (d : Finset (Grid M)) (e : ℕ) :
    let v := deficit s (channel (optic s b))
    v ≤ deficit s (sight s b d e) ∧ deficit s (sight s b d e) ≤ v+d.card*e := by
  unfold deficit; intro v
  let P := tracker s b
  let X : Grid M × Grid M → TileN e d := fun i => tiles e d i.1
  let g := fun i : Grid M × Grid M => (i.2,X i)
  change v ≤ levels s-_ ∧ _
  rw [see_as_H]
  have H1 : s.actor.privateH (channel (optic s b))=P.Hcond Prod.fst Prod.snd := rfl
  change levels s-_≤levels s-P.Hcond _ g ∧ levels s-P.Hcond _ g ≤ levels s-_+_
  rw [H1]
  have H := Hcond_antitone P Prod.fst (Y:=g) (Z:=Prod.snd) (fun i j hi => congrArg Prod.fst hi)
  refine ⟨by linarith [H],?_⟩
  have hX := P.H_card X
  have HX : P.H X ≤ (d.card:ℝ)*e := by
    apply hX.trans
    simp only [TileN,RingN,Grid,Fintype.card_fun,Fintype.card_coe,ZMod.card]
    push_cast; rw [Real.log_pow,Real.log_pow]
    gcongr
    have he : (min e M:ℕ) ≤ e := by omega
    have hi : ((min e M:ℕ):ℝ) ≤ e := by exact_mod_cast he
    nlinarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),
      Nat.cast_nonneg (α:=ℝ) (min e M)]
  have h₂ :
      P.Hcond Prod.fst Prod.snd = P.Hcond (fun i => (i.1,X i)) Prod.snd := by
    unfold Hcond; congr 1; apply H_partition; simp [X]
  rw [h₂, Hcond_chain]
  have H₃ : P.Hcond Prod.fst (fun i => (X i,i.2)) = P.Hcond Prod.fst g :=
      P.Hcond_right_partition _ (by simp [g,and_comm])
  rw [H₃]
  linarith [Hcond_le_H P X Prod.snd]


end FourierLLogL.Dyadic.Procedure.Snapshot

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Snapshot_Display
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section

namespace OAI

namespace FourierLLogL.Dyadic.Procedure.Snapshot
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Wire Pulse Thread Capture
variable {M : ℕ} {α β : Type} [Fintype α] [Fintype β]
open scoped Classical

lemma sharp_pos (i : ℕ) : 0 < sharp i := div_pos (pow_pos (side_pos i) _) (by norm_num)

end FourierLLogL.Dyadic.Procedure.Snapshot

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Snapshot_Difference
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # An unnormalized divergence paying for changes of portrait -/

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section

namespace OAI

namespace FourierLLogL.Dyadic.Procedure.Snapshot
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Wire Pulse Thread Capture
variable {M : ℕ} {α β : Type} [Fintype α] [Fintype β]
open scoped Classical

lemma grain_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ grain a b :=
    div_nonneg (sq_nonneg _) (by linarith)

lemma cloud_nonneg (a b : α → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    0 ≤ cloud a b := Finset.sum_nonneg fun _ _ => grain_nonneg (ha _) (hb _)

lemma cloud_same (a : α → ℝ) : cloud a a=0 := by simp [cloud,grain]

lemma distance_cloud (a b : α → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    (distance a b)^2 ≤ ((∑ i,a i)+ ∑ i,b i)*cloud a b := by
  unfold distance cloud; rw [← Finset.sum_add_distrib]
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun i _ => add_nonneg (ha _) (hb _)) (fun i _ => grain_nonneg (ha i) (hb i)) ?_
  intro i _
  rw [sq_abs,grain]
  rcases lt_or_eq_of_le (add_nonneg (ha i) (hb i)) with hi|hi
  · exact le_of_eq (by field_simp)
  · have hx := ha i; have hy := hb i
    rw [show a i = 0 by linarith,show b i = 0 by linarith]; simp

private lemma shift_formula (a b : ℝ) (h : a+b ≠ 0) :
    grain a b=a-3*b+4*b^2/(a+b) := by unfold grain; field_simp <;> ring

lemma grain_shrinks (a b t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : b ≤ a) (ht : 0 ≤ t) :
    grain b t ≤ grain a t + 4*(a-b) := by
  rcases eq_or_lt_of_le ht with H|H
  · have HH (a : ℝ) : grain a 0=a := by
      unfold grain; by_cases h : a=0 <;> simp [h, pow_two]
    rw [← H,HH,HH]; linarith
  · rw [shift_formula _ _ (by linarith),shift_formula _ _ (by linarith)]
    apply le_of_sub_nonneg
    have hx : 0 < (a+t)*(b+t) := by positivity
    apply le_of_mul_le_mul_left ?_ hx
    rw [mul_zero]
    have HE : t^2 ≤ (a+t)*(b+t) := by nlinarith
    have HT := mul_le_mul_of_nonneg_right HE (show 0 ≤ a-b by linarith)
    have HZ :
        (a+t)*(b+t)*((a-3*t+4*t^2/(a+t)+4*(a-b)) - (b-3*t+4*t^2/(b+t))) =
          (a-b)*(5*((a+t)*(b+t))-4*t^2) := by field_simp <;> ring
    rw [HZ]; nlinarith

/-- comparison curvature cost at a spatial step is controlled by the Fisher charge -/
lemma grain_average (a b m t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t)
    (h : a+b=2*m) :
    (grain a t+grain b t)/2 ≤ grain m t +4*((a-b)/2)^2/m := by
  rcases eq_or_lt_of_le ht with H|H
  · have he (a : ℝ) : grain a 0=a := by
      unfold grain; by_cases h : a=0 <;> simp [h,pow_two]
    rw [← H,he,he,he]
    have HH : 0 ≤ 4*((a-b)/2)^2/m := div_nonneg (by positivity) (by linarith)
    linarith
  have hm : 0 ≤ m := by linarith
  rcases eq_or_lt_of_le hm with Hm|Hm
  · have he : a=m := by linarith
    have hh : b=m := by linarith
    rw [he,hh]; ring_nf; exact le_rfl
  rw [shift_formula _ _ (by linarith),shift_formula _ _ (by linarith),shift_formula _ _ (by linarith)]
  let d := (a-b)/2
  have he : t^2*m ≤ (a+t)*(b+t)*(m+t) := by
    have hH : t^2 ≤ (a+t)*(b+t) := by nlinarith
    exact mul_le_mul hH (by linarith) hm (by positivity)
  have hi :
      ((a-3*t+4*t^2/(a+t))+(b-3*t+4*t^2/(b+t)))/2 - (m-3*t+4*t^2/(m+t))
        = 4*t^2*d^2/((a+t)*(b+t)*(m+t)) := by
    unfold d
    field_simp
    rw [show m=(a+b)/2 by linarith]
    ring
  rw [add_comm (m-3*t+4*t^2/(m+t))]; apply sub_le_iff_le_add.mp

  rw [hi]
  change 4*t^2*d^2/((a+t)*(b+t)*(m+t)) ≤ 4*d^2/m
  apply (div_le_div_iff₀ (by positivity) Hm).mpr
  nlinarith [mul_le_mul_of_nonneg_left he (sq_nonneg d)]

lemma cloud_kill {s q : Scene M} (h : Less s q) (hh : ReadyAt s) (hv : ReadyAt q)
    (hp : 0 ≤ s.norm) (k : Grid M → Law α) (a : α → ℝ) (ha : ∀ i, 0 ≤ a i) :
    cloud (hist q k) a ≤ cloud (hist s k) a+4*(share s-share q) := by
  have H : 0 ≤ q.norm := by rw [h.flat]; exact hp
  rw [← total_hist _ hh.1 k, ← total_hist _ hv.1 k]
  unfold cloud; rw [← Finset.sum_sub_distrib,Finset.mul_sum,←Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => grain_shrinks _ _ _
    (nonnegative_hist s hh.2 hp k i) (nonnegative_hist q hv.2 H k i) (hist_le h hh hp k i) (ha _)

lemma cloud_drift (s : Scene M) (hp : s.here.valid) (hh : s.here.lev < M)
    (hs : 0 ≤ s.wage) (he : 0 ≤ s.norm) (k : Grid M → Law α)
    (t : α → ℝ) (ht : ∀ i, 0 ≤ t i) :
    (uniform Bool).Ex (fun b => cloud (hist (s.smaller b) k) t) ≤
      cloud (hist s k) t+4*fisher s k := by
  let p (i) := hist (s.smaller false) k i; let q (i) := hist (s.smaller true) k i
  let m (i) := hist s k i
  have hi i : (grain (p i) (t i)+grain (q i) (t i))/2 ≤
      grain (m i) (t i) +4*(Procedure.diff s k i)^2/m i := by
    apply grain_average
    · exact nonnegative_hist (s.smaller false) hs he k _
    · exact nonnegative_hist (s.smaller true) hs he k _
    · exact ht _
    · exact hist_split _ hp hh k _
  calc
    _ = ∑ i,(grain (p i) (t i)+grain (q i) (t i))/2 := by
      unfold cloud; rw [← Finset.sum_div,Finset.sum_add_distrib,Ex,Fintype.sum_bool]
      simp only [uniform_apply,Fintype.card_bool,Nat.cast_ofNat]
      unfold p q; ring
    _ ≤ _ := Finset.sum_le_sum (s:=Finset.univ) fun i _ => hi i
    _ = _ := by simp_rw [fisher,cloud,mul_div_assoc,Finset.mul_sum,Finset.sum_add_distrib]; rfl

end FourierLLogL.Dyadic.Procedure.Snapshot

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Snapshot_Representative
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section

namespace OAI

namespace FourierLLogL.Dyadic.Procedure.Snapshot
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Wire Pulse Thread Capture
variable {M J j : ℕ} {s : Scene M} {f : Grid M → ℝ}
open scoped Classical

lemma net_spec (s : Scene M) (j i : ℕ) (b : Bool) :
    net_ok s j i b (net s j i b) := Classical.choose_spec _

lemma net_len_main (s : Scene M) (j i : ℕ) (h : i+1 ≤ testIx j) (hs : s.settled j)
    (he : s.live=true) : ((net s j i true).card:ℝ) ≤ exp (_root_.OAI.FourierLLogL.Dyadic.Thermal.kappa j (codeWeight capA) (i+1)) := by
  apply le_of_not_gt
  intro hh
  obtain ⟨H,H1,H2⟩ := net_spec s j i true
  exact hs he _ h ⟨_,hh.le,H,H1⟩

lemma share_pos' (s : Scene M) (hs : ReadyAt s) (hp : 0 ≤ s.norm) : 0 ≤ share s :=
  div_nonneg (avg_nonneg _ (fun x _ => hs.2 x)) hp
lemma share_small {s : Scene M} (hb : work s j J f) : 0 < s.norm ∧ share s ≤ 2 := by
  have hi := hb.2.2
  have hx := hb.1.2.2
  unfold enter at hi
  refine ⟨by linarith,?_⟩
  exact (div_le_iff₀ (by linarith)).mpr (le_of_not_gt hi)
lemma share_child (s : Scene M) (hp : s.here.valid) (h : s.here.lev < M)
    (hs : 0 ≤ s.wage) (hh : 0 < s.norm) (hb : share s ≤ 2) (b) :
    share (s.smaller b) ≤ 4 := by
  have H := share_split s
  have HF (i : Bool) : 0 ≤ share (s.smaller i) := share_pos' (s.smaller i)
    ⟨s.here.child_ok hp h i,hs⟩ hh.le
  cases b <;> linarith [HF false,HF true]

lemma scalar_point (s : Scene M) (i : Grid M) (hp : ReadyAt s) (hh : 0 ≤ s.norm)
    {p : Node} (ht : below s.here p) (x : Grid M) (he : x∈p.block M)
    (k : Grid M) :
    ‖scalar s i-chi (i-k) x*scalar s k‖ ≤ share s * (8 * p.len * rad (i-k)) := by
  have HF y (hy : y∈s.here.block M) :
      ‖chi i y-chi (i-k) x*chi k y‖ ≤ 8*p.len * rad (i-k) := by
    rw [show chi i y-chi (i-k) x*chi k y=(chi (i-k) y-chi (i-k) x)*chi k y by
      rw [sub_mul,← chi_add',sub_add_cancel],norm_mul,norm_chi,mul_one]
    have h := phase_distance (i-k) y x
    apply h.trans
    rw [mul_comm (rad _)]
    have hi := diam_block (block_of_below ht _ hy) he
    gcongr
    exact rad_nonneg _
  unfold scalar; rw [Finset.mul_sum,←Finset.sum_sub_distrib]
  apply le_trans (norm_sum_le _ _)
  rw [← ante_total s hp.1, Finset.sum_mul]
  apply Finset.sum_le_sum; intro y hy
  unfold ante; rw [mul_left_comm,← mul_sub,norm_mul, Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (wt_nonneg s.here hp.2 hh _)]
  by_cases H : y∈s.here.block M
  · exact mul_le_mul_of_nonneg_left (HF _ H) (wt_nonneg s.here hp.2 hh _)
  rw [wt,dice_apply hp.1,ite_eq_right H,zero_mul,zero_div]
  simp

lemma scalar_compare (s : Scene M) (i k : Grid M) (hp : ReadyAt s) (hh : 0 ≤ s.norm)
    (b : ℝ) (hb : share s ≤ b) :
    |‖scalar s i‖-‖scalar s k‖| ≤ b * (8*s.here.len*rad (i-k)) := by
  have Hs := hp.1
  let x := s.here.start M
  have HH := abs_norm_sub_norm_le (scalar s i) (chi (i-k) x*scalar s k)
  rw [norm_mul,norm_chi,one_mul] at HH
  apply HH.trans ((scalar_point s i hp hh (below_refl _) x (start_mem Hs.1 Hs.2) k).trans ?_)
  exact mul_le_mul_of_nonneg_right hb (by have := s.here.len_pos; have := rad_nonneg (i-k); positivity)


lemma scalar_power (s : Scene M) (hp : ReadyAt s) (hh : 0 < s.norm) (d b : ℝ)
    (h : ∀ x, s.wage x ≤ d) (he : share s ≤ b) (hd : 0 ≤ d) :
    ∑ i, ‖scalar s i‖^2 ≤ s.here.invlen * b * d / s.norm := by
  let p := s.here
  let P := ante s
  let f (i : Grid M) : ℂ := ((P i / side M:ℝ):ℂ)
  have hb := side_pos M
  have Hχ (i : Grid M) : scalar s i = fc f (-i) := by
    unfold scalar fc expU; rw [neg_neg, Complex.real_smul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by unfold f P ante; push_cast; field_simp [(Complex.ofReal_ne_zero.mpr hb.ne')]
  have HT (i : Grid M) :
      side M*‖f i‖^2 ≤ P i * (p.invlen * d / s.norm) := by
    have hi : P i ≤ side M*p.invlen * d / s.norm := by
      unfold P ante wt; rw [dice_apply hp.1]
      split_ifs with hx
      · rw [rinv p]
        apply div_le_div_of_nonneg_right _ hh.le
        exact mul_le_mul_of_nonneg_left (h i) (by have := s.here.len_pos; positivity)
      · simp only [zero_mul,zero_div]; have := p.invlen_pos; positivity
    unfold f
    have he : 0 ≤ P i := ante_nonneg s hp.2 hh.le _
    rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]
    calc
      _ = P i * (P i / side M) := by field_simp
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ he
        apply (div_le_iff₀ hb).mpr
        apply hi.trans; exact le_of_eq (by ring)
  calc
    _ = ∑ i, ‖fc f i‖^2 := by simp_rw [Hχ]; exact Fintype.sum_equiv (Equiv.neg _) _ _ (fun _ => rfl)
    _ = _ := fc_parseval f
    _ ≤ ∑ i, P i * (p.invlen *d/s.norm) := by
      unfold expU; rw [smul_eq_mul,Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => HT i
    _ ≤ _ := by
      rw [← Finset.sum_mul,show ∑ i,P i = _ from ante_total s hp.1]
      apply (mul_le_mul_of_nonneg_right he (show 0 ≤ p.invlen*d/s.norm by
        have := p.invlen_pos; positivity)).trans
      exact le_of_eq (by unfold p; ring)

end FourierLLogL.Dyadic.Procedure.Snapshot

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Snapshot_Near
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic.Procedure.Snapshot
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Wire Pulse Thread Capture
variable {M J j : ℕ} {s : Scene M} {f : Grid M → ℝ}
open scoped Classical

lemma net_len_scalar {s : Scene M} (j i : ℕ) (h : ReadyAt s) (hm : s.here.lev<M)
    (hx : 0 < s.norm) (hq : share s ≤ 2) (he : ∀ x, s.wage x ≤ exp (height j)) :
    ((net s j i false).card:ℝ) ≤ exp (scLimit s i j) := by
  classical
  let t := net s j i false
  let b := side i
  let q := s.here
  let d := exp (height j)
  let p := s.norm
  let w := tolerance j i false
  have heq : w=b^4/65536 := rfl
  let u := w*q.invlen/4
  let U := arc M u
  have hb : 0 < b := side_pos i
  have hh : b ≤ 1 := side_le i
  have hq' : 0 < q.invlen := q.invlen_pos
  have hp : 0 < u := by unfold u; have hw := tolerance_pos j i false; positivity
  have hV : b^4 ≤ b := by simpa using pow_le_pow_of_le_one hb.le hh (show 1 ≤ 4 by omega)
  have hd : u ≤ (2:ℝ)^M := calc
    _ ≤ q.invlen := by unfold u; rw [heq]; nlinarith
    _ ≤ _ := loc_scale h.1.2
  have hD : u ≤ (U.card:ℝ) := arc_card_lo _ _ hp.le hd
  let V := t ×ˢ U
  let a (x : Grid M × Grid M) := x.1+x.2
  have HH := net_spec s j i false
  have hI : InjOn a V := by
    rintro ⟨x,k⟩ H ⟨y,l⟩ H' HE
    obtain ⟨H1,H2⟩ := Finset.mem_product.mp H
    obtain ⟨H3,H4⟩ := Finset.mem_product.mp H'
    change x+k=y+l at HE
    have hxy : x=y := by
      by_contra hxy
      apply HH.2.1 x H1 y H3 hxy
      have hx : rad (x-y) ≤ 2*u := by rw [show x-y=l-k by linear_combination HE]; exact rad_diff H4 H2
      change rad _ ≤ w*q.invlen
      unfold u at hx; linarith [rad_nonneg (x-y)]
    subst x; simp_all
  let X (z : Grid M) (i : Bool) := ‖scalar (s.smaller i) z‖
  let Y (z : Grid M) := X z false^2 + X z true^2
  have hk i : ReadyAt (s.smaller i) :=
      ⟨child_ok _ h.1.1 hm i,h.2⟩
  have hs i : share (s.smaller i)≤4 := share_child s h.1.1 hm h.2 hx hq i
  have Hnear (z : Grid M × Grid M) (hz : z∈V) : (b/4)^2 ≤ Y (a z) := by
    obtain ⟨x,k⟩ := z
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hz
    obtain ⟨i',hv⟩ := HH.1 x h₁
    have hi : 4*(8*(s.smaller i').here.len*rad ((x+k)-x)) ≤ b/4 := by
      have hg : rad k ≤ u := (mem_arc _ _).mp h₂
      rw [show x+k-x=k by ring, show (s.smaller i').here.len=q.len/2 from child_len _ _]
      have hi : q.len*u=w/4 := by unfold u; rw [rinv]; field_simp [q.len_pos.ne']
      have hp' : q.len*rad k ≤ w/4 := hi ▸ (mul_le_mul_of_nonneg_left hg q.len_pos.le)
      nlinarith
    have hB := scalar_compare _ (x+k) x (hk _) hx.le _ (hs i')
    rw [side_succ] at hv
    change b/2 ≤ X x i' at hv
    change |X (x+k) i'- X x i'| ≤ _ at hB
    change (b/4)^2 ≤ Y (x+k)
    unfold Y; cases i' <;>
      nlinarith [(abs_le.mp hB).1,sq_nonneg (X (x+k) false),sq_nonneg (X (x+k) true)]
  have HL (i':Bool) : ∑ x : Grid M, X x i'^2 ≤ 8*q.invlen*d/p := by
    have H := scalar_power (s.smaller i') (hk _) hx d 4 he (hs _) (exp_nonneg _)
    have hV : (s.smaller i').here.invlen=2*q.invlen := by
      change (s.here.child _).invlen=_
      rw [invlen,child_depth,pow_succ]; unfold q invlen; ring
    rw [hV] at H
    exact H.trans (le_of_eq (by unfold p; simp only [smaller] <;> ring))
  have ht : t.card*u*(b/4)^2 ≤ 16*q.invlen*d/p := by
    calc
      _ ≤ t.card*(U.card:ℝ)*(b/4)^2 := by gcongr
      _ = ∑ _x∈V, (b/4)^2 := by simp [V]
      _ ≤ ∑ x∈V, Y (a x) := Finset.sum_le_sum Hnear
      _ = ∑ x∈V.image a, Y x := by rw [Finset.sum_image]; exact fun x hx y hy H => hI hx hy H
      _ ≤ ∑ x, Y x := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun i _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
      _ ≤ 16*q.invlen*d/p := by
        unfold Y; rw [Finset.sum_add_distrib]
        rw [show 16*q.invlen*d/p=8*q.invlen*d/p+8*q.invlen*d/p by ring]
        exact add_le_add (HL false) (HL true)
  have hr : 0 < p := hx
  have hd : 0 < d := exp_pos _
  have h_u : (t.card:ℝ) ≤ ((2:ℝ)^26*d)/(p*b^6) := by
    unfold u at ht; rw [heq] at ht
    field_simp at ht ⊢
    nlinarith
  change (t.card:ℝ) ≤ _
  apply h_u.trans
  have h1 : log ((2^26*d)/(p*b^6)) ≤ scLimit s i j := by
    rw [Real.log_div (by positivity) (by positivity),Real.log_mul (by positivity) hd.ne',
      Real.log_mul hr.ne' (by positivity), log_pow, log_pow]
    unfold d b scLimit; rw [log_exp,side_pow_two,log_inv,log_pow]
    push_cast
    have Hp' : -log p ≤ max (-log s.norm) 0 := le_max_left _ _
    have Hi : 0 ≤ max (-log s.norm) 0 := le_max_right _ _
    nlinarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),d_pos j,Nat.cast_nonneg (α:=ℝ) i]
  exact le_trans (b:=exp (log _)) (le_of_eq (exp_log (by positivity)).symm) (exp_monotone h1)


end FourierLLogL.Dyadic.Procedure.Snapshot

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Snapshot_Rec
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Timing of snapshot replacement and local charges -/

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section

namespace OAI

namespace FourierLLogL.Dyadic.Procedure.Snapshot
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Wire Pulse Thread Capture Chart
variable {M j J : ℕ} {s : Scene M} {f : Grid M → ℝ}
open scoped Classical

namespace Plot

lemma prior_step (a : Plot) (g : Board M) (s : Scene M) (h : a.cardStep (a.turn g s)) :
    (a.turn g s).previous= if a.freshAt g s then some s else g.previous := by
  unfold turn; dsimp only
  have hh : cardStep a ⟨a.now g s, none⟩ := h
  rw [ite_eq_left hh]

lemma marker_pos (a : Plot) : 0 < a.marker := div_pos (pow_pos (sharp_pos _) _) (by norm_num)


lemma deltaC_pos (a : Plot) {g : Board M} (h : soundPrev g) (s : Scene M)
    (hp : ReadyAt s) (hv : 0 ≤ s.norm) : 0 ≤ a.deltaC g s := by
  unfold deltaC; cases H : g.previous with
  | none => simp only [le_refl]
  | some q =>
    obtain ⟨h1,h2,h3⟩ := h q H
    exact cloud_nonneg _ _ (nonnegative_hist s hp.2 hv _) (nonnegative_hist q h1.2 h2 _)

lemma costC_pos (a : Plot) {g : Board M} (h : a.cardStep g) : 0 ≤ a.creditsC g := by
  unfold creditsC; exact sub_nonneg.mpr (by exact_mod_cast h)
lemma slot_pos (a : Plot) {g : Board M} (h : a.cardStep g) : 0 ≤ a.slotC g :=
    mul_nonneg a.marker_pos.le (by have h := a.costC_pos h; split_ifs <;> linarith)
lemma turn_prev (a : Plot) {g : Board M} (h : soundPrev g) (s : Scene M)
    (h₁ : ReadyAt s) (h₂ : 0 ≤ s.norm) (h₃ : share s ≤ 2) : soundPrev (a.turn g s) := by
  intro x H; simp only [turn] at H
  split_ifs at H with heq he
  · rw [Option.some.injEq] at H; subst x; exact ⟨h₁,h₂,h₃⟩
  · exact h x H

private lemma changed_point {p : Plot} {g : Board M} {s q : Scene M} {u}
    (h : Following j J f (.ran s q u)) (ht : soundPrev g) (hd : 0 < s.norm)
    (hg : g.chart.Sound) (hk : cardStep p (p.turn g q)) :
    let C := p.turn g q
    p.marker*p.birth g q+
      (uniform Bool).Ex (fun b => p.slotC C + p.deltaC C (q.smaller b))
      ≤ p.slotC g + p.deltaC g s +4*(share s-share q) +8*fisher q (p.kObs C q) := by
  classical
  intro C
  let Q := uniform Bool
  have HV : Widen q p.ix p.main g.chart C.chart := zoom_spec g.chart hg p.ix p.main h
  obtain ⟨ha,hb,hc,hx,hy,hu⟩ := h
  have hs : ReadyAt s := ⟨ha.within,ha.positive⟩
  have hq : ReadyAt q := ⟨hc.within,hc.positive⟩
  obtain ⟨h₁,h₂⟩ := share_small hx
  have hI : q.here.lev < M := (rooted _ (hu false)).within.2
  have ht' (b : Bool) : ReadyAt (q.smaller b) := ⟨child_ok q.here hc.within.1 hI b,hc.positive⟩
  have hY (b : Bool) : share (q.smaller b) ≤ 4 := share_child q hc.within.1 hI hc.positive h₁ h₂ b
  let V (i : Scene M) := portrait p.main i C.chart.items p.ix p.cap
  let k := p.kObs C q
  let F (j : Scene M) (s : Scene M) := cloud (V s) (V j)
  have Hx (t : Scene M) (ht : ReadyAt t) (hv : 0 ≤ t.norm) :
      Q.Ex (fun b => F t (q.smaller b)) ≤ F t q+4*fisher q k :=
    cloud_drift q hc.within.1 hI hc.positive h₁.le k (V t) (nonnegative_hist _ ht.2 hv _)
  have hp : p.creditsC C ≤ p.creditsC g := by
    have hZ : g.chart.size ≤ C.chart.size := Finset.card_le_card HV.extend
    exact sub_le_sub_left (by exact_mod_cast hZ) _
  have hi : 0 ≤ share s-share q := by
    unfold share; rw [hb.1.flat]
    exact sub_nonneg.mpr (div_le_div_of_nonneg_right (hb.1.mass_le ha.positive ha.within) hd.le)
  have hF : 0 ≤ fisher q k := (fisher_range _ hc.within.1 hI hc.positive h₁.le _).1
  have hcN := p.deltaC_pos ht s hs hd.le

  have H {w : Scene M} (hw : g.previous=some w) (heq : C.chart.items=g.chart.items) :
      Q.Ex (fun b => F w (q.smaller b)) ≤ p.deltaC g s + 4*(share s-share q)+4*fisher q k := by
    have hT := ht _ hw
    apply le_trans (Hx _ hT.1 hT.2.1)
    apply add_le_add_left
    have H : p.deltaC g s = cloud (hist s k) (V w) := by
      unfold deltaC; rw [hw]
      unfold V k kObs; rw [heq]
      unfold portrait sight optic; rw [hb.1.fund]
    rw [H]
    exact cloud_kill hb.1 hs hq hd.le k _ (nonnegative_hist _ hT.1.2 hT.2.1 _)
  have hh : C.previous = if p.freshAt g q then some q else g.previous := p.prior_step _ _ hk
  rw [Ex_add (f:=fun _ => slotC p C),Ex_const]
  by_cases he : p.freshAt g q
  · rw [ite_eq_left he] at hh
    have Hs : Q.Ex (fun b => p.deltaC C (q.smaller b)) ≤ 4*fisher q k := by
      have hx := Hx _ hq h₁.le
      have ht (x : Scene M) : p.deltaC C x=F q x := by unfold deltaC; rw [hh]
      simp_rw [ht]
      have hc : F q q = 0 := cloud_same _
      rwa [hc,zero_add] at hx
    rw [birth,ite_eq_left he,mul_one]
    change _ + (_+Q.Ex _) ≤ _+8*fisher q k
    have hSlot : p.slotC C = p.marker*p.creditsC C := by unfold slotC; simp [hh]
    rw [hSlot]
    cases hv : g.previous with
    | none =>
      unfold slotC; rw [ite_eq_left hv,mul_add,mul_one]
      nlinarith [marker_pos p]
    | some w =>
      unfold slotC; rw [ite_eq_right (by rw [hv]; simp),add_zero]
      unfold freshAt at he; rw [hv] at he
      rcases he with he|he
      · have H : C.chart.items≠g.chart.items := he
        have HX : g.chart.items ⊂ C.chart.items := Finset.ssubset_iff_subset_ne.mpr ⟨HV.extend, Ne.symm H⟩
        have hz : p.creditsC C+1 ≤ p.creditsC g := by
          have hi : (g.chart.size:ℝ)+1 ≤ C.chart.size := by exact_mod_cast Finset.card_lt_card HX
          unfold creditsC; linarith
        nlinarith [marker_pos p]
      ·
        by_cases H0 : C.chart.items=g.chart.items
        case neg =>
          have HX : g.chart.items ⊂ C.chart.items := Finset.ssubset_iff_subset_ne.mpr ⟨HV.extend, Ne.symm H0⟩
          have hz : p.creditsC C+1 ≤ p.creditsC g := by
            have hi : (g.chart.size:ℝ)+1 ≤ C.chart.size := by exact_mod_cast Finset.card_lt_card HX
            unfold creditsC; linarith
          nlinarith [marker_pos p]
        obtain ⟨b,hG⟩ := he
        have HV := H hv H0
        have HH : p.marker ≤ Q.Ex (fun b => F w (q.smaller b)) := by
          let l := q.smaller b
          obtain ⟨hN1,hN2,hN3⟩ := ht _ hv
          have hZ (i) : 0 ≤ F w (q.smaller i) := cloud_nonneg _ _
            (nonnegative_hist _ (ht' i).2 h₁.le _) (nonnegative_hist _ hN1.2 hN2 _)
          have hY' : (sharp p.ix)^2 ≤ 6*F w l := by
            have Hv : sharp p.ix ≤ distance (V l) (V w) := by
              unfold V; rw [H0]; exact le_of_not_ge hG
            apply le_trans (pow_le_pow_left₀ (sharp_pos _).le Hv _)
            apply le_trans (distance_cloud _ _ (nonnegative_hist _ (ht' _).2 h₁.le _)
              (nonnegative_hist _ hN1.2 hN2 _))
            have ht : ∑ i,V w i = share w := total_hist w hN1.1 _
            have ht' : ∑ i,V l i = share l := total_hist l (ht' b).1 _
            change ((∑ i, V l i)+ ∑ i,V w i)*F w l ≤ _
            rw [ht,ht']
            apply mul_le_mul_of_nonneg_right (by linarith [show share l ≤ 4 from hY b]) (hZ b)
          unfold Q Ex
          rw [Fintype.sum_bool,uniform_apply,uniform_apply]
          unfold marker; unfold l at *
          cases b <;> simp only [Fintype.card_bool,Nat.cast_ofNat] <;> nlinarith [hZ true,hZ false]
        nlinarith [marker_pos p]

  rw [ite_eq_right he] at hh
  obtain ⟨w,hv⟩ : ∃ w, g.previous=some w := by
    cases hx : g.previous
    · simp [freshAt,hx] at he
    · exact ⟨_,rfl⟩
  have hs : p.birth g q=0 := ite_eq_right he
  have heq : C.chart.items=g.chart.items := by
    unfold freshAt at he; rw [hv] at he; exact Classical.byContradiction (fun H => he (Or.inl H))
  have hS' : p.slotC C=p.slotC g := by simp [slotC,creditsC,Chart.size, hh,heq]
  have hV' (x : Scene M) : p.deltaC C x=F w x := by unfold deltaC; rw [hh,hv]
  rw [hs,mul_zero,hS']; simp_rw [hV']
  have ht := H hv heq
  change _ ≤ _+8*fisher q k
  unfold Q at *; linarith


private lemma debt_recur (p : Plot) (g : Board M) {s q : Scene M} {k}
    (h : Following j J f (.ran s q k)) (hd : 0 < s.norm) (hg : g.chart.Sound)
    (hk : cardStep p g) (hp : cardStep p (p.turn g q)) :
    let C := p.turn g q
    (uniform Bool).Ex (fun b => share (q.smaller b)*debtC p C (q.smaller b) j)
      + (1/4:ℝ)*fisher q (p.kObs C q)
      ≤ share s * debtC p g s j := by
  intro C
  have hm := pre_pos h
  have hC : Widen q p.ix p.main g.chart C.chart := zoom_spec _ hg _ _ h
  let v := (keep s q).snip
  let U := (step q).probs
  let Q := v.probs
  let Z (c : Board M) := p.kObs c q
  let F := Z g; let W := Z C
  let H (x) := deficit x F
  let E (i) := deficit (q.smaller i) W
  let V (c : Board M) := p.creditsC c*p.coinC+(minimumT j)⁻¹
  have HE : Q.entropy ≤ (minimumT j)⁻¹* Q false := debt_at h
  obtain ⟨ha,hb,hv,hp',ht,hs⟩ := h
  have hT (b : Bool) := hs b
  have hR : q.here.lev < M := (rooted _ (hs false)).within.2
  have hS : ReadyAt s := ⟨ha.within,ha.positive⟩
  have hS' : ReadyAt q := ⟨hv.within,hv.positive⟩
  have hQ := hp'.1.2.2
  have hZ : 0 < q.norm := hb.1.flat.symm ▸ hd
  have hM := keep_true hb.1 hS hS' hm
  have hi₁ : deficit q W+V C ≤ H q+V g := by
    by_cases hi : C.chart.items=g.chart.items
    · unfold W Z H F V kObs creditsC size; rw [hi]; exact le_rfl
    have hG : p.creditsC C+1 ≤ p.creditsC g := by
      have hh : g.chart.items ⊂ C.chart.items := Finset.ssubset_iff_subset_ne.mpr ⟨hC.extend, Ne.symm hi⟩
      have he : (g.chart.size:ℝ)+1 ≤ C.chart.size := by exact_mod_cast Finset.card_lt_card hh
      unfold creditsC; linarith
    have hh1 : 0 ≤ p.coinC := by unfold coinC; positivity
    have h₁ := (sight_budget q p.main g.chart.items (precision p.ix p.cap)).1
    have h₂ := (sight_budget q p.main C.chart.items (precision p.ix p.cap)).2
    change deficit q W ≤ _ at h₂
    change _ ≤ H q at h₁
    have h₃ : (C.chart.items.card :ℝ)* precision p.ix p.cap ≤ p.coinC := by
      unfold coinC
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hp) (by positivity)
    unfold V
    nlinarith
  have hv₀ : (minimumT j)⁻¹ ≤ V g :=
    le_add_of_nonneg_left (mul_nonneg (costC_pos _ hk) (by unfold coinC; positivity))
  have h₂ : Q true*(H q+V g) ≤ H s+V g := by
    have hi (b : Bool) : levels (v.dst b)=levels s := by
      unfold levels; rw [show (v.dst b).here=s.here from keep_here hb.1 _]
    have hz : Q.Ex (fun b => H (v.dst b)) ≤ H s+Q.entropy := by
      have hh := old_entropy_cost v F
      have hh' := conditioned_balance F v hM
      unfold H deficit; simp_rw [hi,Ex_sub (f:=fun _ => levels s),Ex_const]
      change v.probs.Ex _+ _ = s.actor.privateH F at hh'
      unfold Q; linarith
    have hZ : 0 ≤ Q false * H (v.dst false) := by
      rcases eq_or_lt_of_le (Q.nonneg false) with h|h
      · rw [← h,zero_mul]
      have HH := other_ok hb.1 hS
      exact mul_nonneg h.le (deficit_nonneg (v.dst false) HH.1 HH.2 ((true_mass hM).mp h) F)
    have ht₁ : Q true + Q false = 1 := by simpa only [Fintype.sum_bool] using Q.total
    rw [Ex,Fintype.sum_bool] at hz
    rw [show v.dst true=q from rfl] at hz
    nlinarith [mul_le_mul_of_nonneg_right hv₀ (Q.nonneg false),show
      V g*(Q true+Q false)=V g by rw [ht₁]; ring]
  have ht₁ := space_deficit q W hv.within.1 hR hv.positive hQ hZ
  have hx b : debtC p C (q.smaller b) j=E b+V C := rfl
  let D (b : Bool) := E b+V C
  have h₁ :
      (uniform Bool).Ex (fun b => share (q.smaller b)*debtC p C (q.smaller b) j)=
        share q * U.Ex D := by
    have HI (b : Bool) : share (q.smaller b)*debtC p C (q.smaller b) j =
        (q.smaller b).mass * (q.norm⁻¹ * D b) := by rw [hx]; unfold share D; simp only [smaller] <;> ring
    simp_rw [HI]
    rw [← output_split _ hv.within.1 hR hv.positive hQ (fun b => q.norm⁻¹*D b),
      Ex_lmul]
    unfold share U; ring
  have HZ : share q * ((1/4:ℝ)*(q.norm/q.mass)*fisher q W)=1/4*fisher q W := by
    unfold share; field_simp
  have hEq : share q = share s * Q true := by
    have H := kept_mass hb.1 hS hS' hm
    unfold share
    nth_rw 1 [H,hb.1.flat]
    unfold Q v; ring
  rw [h₁,← HZ,← mul_add]
  unfold D; rw [Ex_add (g:=fun b => V C),Ex_const]
  have hDC : debtC p g s j=H s+V g := by
    unfold debtC H F V Z kObs sight optic
    rw [hb.1.fund]
  have hsq : 0 ≤ share q := div_nonneg hQ.le hZ.le
  calc
    _ ≤ share q * (deficit q W + V C) := by
      change U.Ex E + _ ≤ deficit q W at ht₁
      apply mul_le_mul_of_nonneg_left _ hsq; linarith
    _ ≤ share q*(H q+V g) := mul_le_mul_of_nonneg_left hi₁ hsq
    _ ≤ _ := by
      rw [hEq,mul_assoc,hDC]
      exact mul_le_mul_of_nonneg_left h₂ (div_nonneg hm.le hd.le)

lemma expenses_nonneg (p : Plot) (g : Board M) (s : Scene M) (j : ℕ) (hg : p.cardStep g)
    (h : ReadyAt s) (hp : soundPrev g) (hv : 0 < s.norm) :
    0 ≤ p.expenses g s j := by
  have hm : 0 ≤ s.mass := avg_nonneg _ fun i _ => h.2 i
  have hsc := deltaC_pos p hp s h hv.le
  have Ht := slot_pos p hg
  unfold expenses; have hS : 0 ≤ share s := div_nonneg hm hv.le
  suffices HH : 0 ≤ share s*debtC p g s j by linarith
  rcases eq_or_lt_of_le hm with H|H
  · unfold share; rw [← H,zero_div,zero_mul]
  apply mul_nonneg hS
  unfold debtC
  have hC := p.costC_pos hg
  exact add_nonneg (deficit_nonneg _ h.1 h.2 H _) (add_nonneg
    (mul_nonneg hC (by unfold coinC; positivity)) (inv_nonneg.mpr (minimum_pos j).le))

lemma mint_small (p : Plot) (g : Board M) (s : Scene M) (t : Thread M s)
    (h : Following j J f t) (hp : g.chart.Sound) (hg : soundPrev g) (hv : p.cardStep g)
    (hs : 0 < s.norm) :
    p.marker*(s.here.dice M).Ex (fun x => minted p g (t.stream x)) ≤ expenses p g s j := by
  induction t generalizing g with
  | blank =>
    have h1 := rooted _ h
    simpa only [stream,minted,Ex_const,mul_zero] using
      expenses_nonneg p g _ j hv ⟨h1.within,h1.positive⟩ hg hs
  | ran s q k ih =>
    rw [stream_branch k h (fun l _ => minted p g l)]
    let C := p.turn g q
    by_cases hh : p.cardStep C
    case neg =>
      have h1 := rooted _ h
      dsimp only [C] at hh
      simpa only [minted, ite_eq_right hh, Ex_const,mul_zero] using
        expenses_nonneg p g s j hv ⟨h1.within,h1.positive⟩ hg hs
    have hD := changed_point h hg hs hp hh
    have hF := debt_recur p _ h hs hp hv hh
    have hZ := zoom_spec g.chart hp p.ix p.main h
    obtain ⟨ha,hb,hc,hx,hd,hk⟩ := h
    have hv := turn_prev p hg q ⟨hc.within,hc.positive⟩ (share_small hx).1.le (share_small hx).2
    have hq : (uniform Bool).Ex (fun b => share (q.smaller b))=share q := by
      simp only [Ex,uniform_apply,Fintype.sum_bool,Fintype.card_bool,Nat.cast_ofNat]
      have ht := share_split q; linarith
    let f (i : Bool) := ((q.smaller i).here.dice M).Ex fun x => minted p C ((k i).stream x)
    have HM :
        p.marker*((uniform Bool).Ex f) ≤ (uniform Bool).Ex fun i => expenses p C (q.smaller i) j := by
      rw [← Ex_lmul]; apply Ex_mono; intro i
      exact ih i C (hk i) hZ.sonic hv hh (share_small hx).1
    unfold expenses at *
    simp_rw [Ex_add] at *
    simp_rw [Ex_const,Ex_lmul] at HM hD
    rw [hq] at HM

    have HH : p.cardStep (p.turn g q) := hh
    simp only [minted, ite_eq_left HH]
    simp_rw [Ex_add,Ex_const]
    change p.marker*(p.birth g q+(uniform Bool).Ex f) ≤ _
    dsimp only [C] at *
    nlinarith

end Plot
end FourierLLogL.Dyadic.Procedure.Snapshot

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Paths_Trip
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # The uniform output path -/

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section

namespace OAI

namespace FourierLLogL.Dyadic.Procedure.Paths
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Wire Pulse Thread Capture Chart Snapshot
variable {M j J : ℕ} {s q : Scene M} {f : Grid M → ℝ}
open scoped Classical


lemma fair_av (f : Bool→ℝ) : (uniform Bool).Ex f = (f false+f true)/2 := by
  simp only [Ex,Fintype.sum_bool,uniform_apply,Fintype.card_bool,Nat.cast_ofNat]
  ring

lemma jump_ideal {k} (h : Following j J f (.ran s q k))
    (hq : share s ≤ 4) : Ideal s q := by
  obtain ⟨ha,hb,hc,hd,he,hk⟩ := h
  obtain ⟨hz,hH⟩ := share_small hd
  refine ⟨⟨⟨ha.within,ha.positive⟩,hb.1.flat ▸ hz,hq⟩,?_,hb.1⟩
  exact ⟨⟨⟨hc.within,hc.positive⟩,hz,hH.trans (by norm_num)⟩,(rooted _ (hk false)).within.2,hH⟩

lemma Climb.child {q : Scene M} (h : Climb q) (b) : Fit (q.smaller b) :=
  let hx := h.fit.ready
  ⟨⟨q.here.child_ok hx.1.1 h.deep b,hx.2⟩,h.fit.pos,
    share_child q hx.1.1 h.deep hx.2 h.fit.pos h.tight b⟩

lemma Ideal.kill_eq {B : Beat M} (h : Ideal B.pre B.post) :
    killed B = share B.pre-share B.post := by
  rw [killed,sub_div]; unfold share; rw [h.lower.flat]
lemma Ideal.kill_nonneg {B : Beat M} (h : Ideal B.pre B.post) :
    0 ≤ killed B := div_nonneg (sub_nonneg.mpr
      (h.lower.mass_le h.fit.ready.2 h.fit.ready.1)) h.fit.pos.le

lemma stream_child {s q : Scene M} {x : Grid M} (h : Less s q) (hx : x∈s.here.block M) :
    x ∈ (q.smaller ((step q).bit x)).here.block M := by
  change x ∈ (child q.here _).block M
  let b (x : Grid M) := decide (x∈q.here.R.block M)
  change x ∈ (child q.here (b x)).block M
  by_cases HH : x∈q.here.R.block M
  · rw [show b x=true from decide_eq_true HH]; exact HH
  · rw [show b x=false from decide_eq_false HH]
    rw [← h.here,block_union] at hx
    exact hx.resolve_right HH

lemma trip_stream {x : Grid M} (t : Thread M s) (h : t.Following j J f)
    (hf : Fit s) (hx : x∈s.here.block M) : Trip x s (stream t x) := by
  induction t with
  | blank => exact ⟨hf,hx⟩
  | ran s q k ih =>
    have H := jump_ideal h hf.lift
    let b := (step q).bit x
    exact ⟨rfl,H,ih b (h.2.2.2.2.2 b) (H.climb.child b) (stream_child H.lower hx)⟩

lemma subtotal_nil {E : Type*} [AddMonoid E] (f : Beat M→E) : subtotal f [] = 0 := rfl
lemma subtotal_cons {E : Type*} [AddMonoid E] (f : Beat M→E) (b : Beat M) (l : Path M) :
    subtotal f (b::l)=f b+subtotal f l := rfl


end FourierLLogL.Dyadic.Procedure.Paths

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Paths_Letters
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # The uniform output path -/

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section

namespace OAI

namespace FourierLLogL.Dyadic.Procedure.Paths
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Wire Pulse Thread Capture Chart Snapshot
variable {M j J : ℕ} {s q : Scene M} {f : Grid M → ℝ}
open scoped Classical


lemma matter_nonneg {s : Scene M} (h : Fit s) (z) : 0 ≤ matter s z :=
    nonnegative_hist s h.ready.2 h.pos.le _ _
lemma matter_sum {s : Scene M} (h : Fit s) : ∑ z, matter s z=share s :=
    total_hist _ h.ready.1 _
lemma matter_norm {s : Scene M} (h : Fit s) (u z) : ‖letter s u z‖ ≤ matter s z :=
    fz_norm _ h.ready.2 h.pos.le _ _ _

lemma matter_split {s : Scene M} (h : Climb s) (z : Grid M) :
    matter (s.smaller false) z+matter (s.smaller true) z=2*matter s z :=
    hist_split s h.fit.ready.1.1 h.deep _ _

lemma letter_split {s : Scene M} (h : Climb s) (u z : Grid M) :
    letter (s.smaller false) u z+letter (s.smaller true) u z=2*letter s u z :=
    fz_split s h.fit.ready.1.1 h.deep _ _ _

lemma matter_jump {s : Scene M} (h : Climb s) (b) (z) :
    matter (s.smaller b) z=matter s z+curl b* shell s z := by
  have hi := matter_split h z
  have H : shell s z=(matter (s.smaller false) z-matter (s.smaller true) z)/2 := rfl
  cases b <;> simp [H,curl] <;> linarith

private lemma symmetric_curl (f : Bool → ℂ) (a : ℂ)
    (h : f false+f true=2*a) (b : Bool) :
    f b=a+(curl b:ℂ)*((f false-f true)/2) := by
  rw [show a=(f false+f true)/2 by rw [h]; ring]
  cases b <;> simp only [curl,Bool.false_eq_true,↓reduceIte]
  all_goals push_cast; ring

lemma letter_jump {s : Scene M} (h : Climb s) (b) (u z : Grid M) :
    letter (s.smaller b) u z=letter s u z+(curl b:ℂ)*factor s u z :=
    symmetric_curl (fun b => letter (s.smaller b) u z) _ (letter_split h u z) _

lemma matter_drain {s q : Scene M} (hh : Ideal s q) (u z : Grid M) :
    ‖letter s u z-letter q u z‖ ≤ matter s z-matter q z := by
  classical
  unfold matter hist letter fz
  unfold omegaObs dye wt
  rw [hh.lower.here,hh.lower.flat,hh.lower.fund,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  apply le_trans (norm_sum_le _ _)
  apply Finset.sum_le_sum; intro i _
  rw [← sub_mul,← Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_chi,mul_one]
  refine le_of_eq (abs_of_nonneg (sub_nonneg.mpr ?_))
  apply mul_le_mul_of_nonneg_right _ ((channel _ _).nonneg _)
  apply div_le_div_of_nonneg_right _ hh.fit.pos.le
  apply mul_le_mul_of_nonneg_left (hh.lower.antitone hh.fit.ready.2 i) ((s.here.dice M).nonneg _)

lemma fax_floor {s : Scene M} (h : Climb s) : 0 ≤ fax s ∧ fax s ≤ 2 :=
    let H := fisher_range s h.fit.ready.1.1 h.deep h.fit.ready.2 h.fit.pos.le (channel (dye s))
    ⟨H.1,H.2.trans h.tight⟩


end FourierLLogL.Dyadic.Procedure.Paths

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Paths_Energies
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # The uniform output path -/

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section

namespace OAI

namespace FourierLLogL.Dyadic.Procedure.Paths
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Wire Pulse Thread Capture Chart Snapshot
variable {M j J : ℕ} {s q : Scene M} {f : Grid M → ℝ}
open scoped Classical


lemma duet_scale (x y : ℂ) (c : ℝ) : duet x ((c:ℂ)*y)=c* duet x y := by
  rw [duet,duet,mul_left_comm,Complex.re_ofReal_mul]
lemma duet_inc (x y : ℂ) : ‖x+y‖^2=‖x‖^2+2*duet x y+‖y‖^2 := by
  rw [Complex.sq_norm,Complex.sq_norm,Complex.sq_norm,duet]
  simp [Complex.normSq_apply] <;> ring

lemma mean_hold (s : Scene M) (h : Fit s) (u z : Grid M) :
    (matter s z:ℂ)*meanV s u z=letter s u z ∧ ‖meanV s u z‖ ≤ 1 := by
  have H := matter_norm h u z
  rcases eq_or_lt_of_le (matter_nonneg h z) with ha|ha
  · have hi : letter s u z=0 := norm_le_zero_iff.mp (by linarith)
    simp [meanV,← ha,hi]
  unfold meanV; constructor
  · have hh : (matter s z:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    field_simp
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha.le]
  exact (div_le_one ha).mpr H

lemma sun_rays {s : Scene M} (h : Fit s) (u z) :
    0 ≤ sun s u z ∧ sun s u z ≤ matter s z :=
  ⟨mul_nonneg (matter_nonneg h z) (sq_nonneg _),mul_le_of_le_one_right (matter_nonneg h _)
    (pow_le_one₀ (norm_nonneg _) (mean_hold _ h _ _).2)⟩

lemma sun_energy {s : Scene M} (h : Fit s) (u : Grid M) :
    energy s u=∑ z, sun s u z := by
  unfold energy energyZ; refine Finset.sum_congr rfl fun z _ => ?_
  have he := mean_hold _ h u z
  change ‖letter s u z‖^2 / matter s z=_
  rw [← he.1,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (matter_nonneg h z)]
  unfold sun; by_cases h : matter s z=0
  · rw [h]; ring_nf
  field_simp

lemma energy_small {s : Scene M} (h : Fit s) (u) :
    0 ≤ energy s u ∧ energy s u ≤ share s := by
  rw [sun_energy h]
  constructor
  · exact Finset.sum_nonneg (fun i _ => (sun_rays h _ _).1)
  rw [←matter_sum h]
  exact Finset.sum_le_sum fun i _ => (sun_rays h _ _).2

lemma mist_nonneg (u : Grid M) (s t : Scene M) (h : Fit t) (z) : 0 ≤ mist u s t z :=
    mul_nonneg (matter_nonneg h _) (sq_nonneg _)
lemma dew_nonneg (u : Grid M) {s : Scene M} (h : Climb s) (z) : 0 ≤ dew u s z :=
    div_nonneg (add_nonneg (mist_nonneg _ _ _ (h.child false) _)
      (mist_nonneg _ _ _ (h.child true) _)) (by norm_num)
lemma shower_nonneg {u : Grid M} {s : Scene M} (h : Climb s) : 0 ≤ shower u s :=
    Finset.sum_nonneg fun _ _ => dew_nonneg _ h _

lemma mean_shift {s : Scene M} (h : Climb s) (b) (u z) :
    (matter (s.smaller b) z:ℂ)*(meanV (s.smaller b) u z-meanV s u z) =
      (curl b:ℂ)*nub s u z := by
  rw [mul_sub,(mean_hold _ (h.child b) _ _).1,matter_jump h b,
    letter_jump h,← (mean_hold _ h.fit _ _).1,nub]
  push_cast <;> ring


lemma sun_shift {s : Scene M} (h : Climb s) (u b z) :
    sun (s.smaller b) u z = sun s u z+curl b *
      (shell s z*‖meanV s u z‖^2 + 2*duet (meanV s u z) (nub s u z))+
        mist u s (s.smaller b) z := by
  let v := meanV s u z; let w := meanV (s.smaller b) u z-v
  let m := matter (s.smaller b) z
  have he : meanV (s.smaller b) u z=v+w := by unfold w; ring
  have HH : m*duet v w=curl b*duet v (nub s u z) := by rw [←duet_scale,
    show (m:ℂ)*w=_ from mean_shift h _ _ _,duet_scale]
  change m*‖meanV (s.smaller b) u z‖^2=matter s z* ‖v‖^2+curl b*(shell s z*‖v‖^2+_) +m*‖w‖^2
  rw [he,duet_inc]
  change m*_=matter s z*‖v‖^2+curl b* (shell s z*‖v‖^2+2*duet v (nub s u z))+_
  have he' : m=matter s z + curl b * shell s z := matter_jump h b z
  nlinarith [show m*‖v‖^2=(matter s z+curl b*shell s z)*‖v‖^2 by rw [he']]

lemma wet_average (s : Scene M) (h : Climb s) (u) :
    (energy (s.smaller false) u+energy (s.smaller true) u)/2 =
      energy s u+shower u s := by
  rw [sun_energy (h.child false),sun_energy (h.child true),sun_energy h.fit,
    ← Finset.sum_add_distrib, Finset.sum_div,shower,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z _
  rw [sun_shift h,sun_shift h]
  unfold dew; simp [curl]
  ring

lemma norm_scaleC (x : ℝ) (v : ℂ) :
    ‖(x:ℂ)*v‖=|x| * ‖v‖ := by rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]

/-- Relating mean and energy at removals. -/
lemma drain_changes {s q : Scene M} (h : Ideal s q) (u z) :
    let k := matter s z-matter q z
    mist u s q z ≤ 4*k ∧ |sun s u z-sun q u z| ≤ 8*k := by
  let w := meanV s u z; let v := meanV q u z
  let r := matter s z; let t := matter q z
  intro k
  have hw := mean_hold s h.fit u z; have hv := mean_hold q h.climb.fit u z
  have H := matter_drain h u z
  rw [← hw.1,← hv.1] at H
  have hr : 0 ≤ r := matter_nonneg h.fit z
  have ht : 0 ≤ t := matter_nonneg h.climb.fit z
  change ‖(r:ℂ)*w-(t:ℂ)*v‖ ≤ k at H
  have hk := (norm_nonneg _).trans H
  have hh : k=r-t := rfl
  have H1 : t* ‖w-v‖ ≤ 2*k := by
    rw [show t* ‖w-v‖=‖(t:ℂ)*(w-v)‖ by rw [norm_scaleC,abs_of_nonneg ht]]
    rw [show (t:ℂ)*(w-v)=(r*w-t*v)-(k:ℂ)*w by rw [hh]; push_cast; ring]
    apply le_trans (norm_sub_le _ _)
    rw [norm_scaleC,abs_of_nonneg hk]
    have HH : ‖w‖ ≤ 1 := hw.2
    nlinarith
  have Hw : ‖w‖ ≤ 1 := hw.2
  have Hv : ‖v‖ ≤ 1 := hv.2
  have HE : ‖w-v‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
  constructor
  · change t* ‖v-w‖^2 ≤ _
    rw [norm_sub_rev]
    nlinarith [mul_le_mul_of_nonneg_left HE ht,norm_nonneg (w-v),
      mul_le_mul_of_nonneg_left HE (mul_nonneg ht (norm_nonneg (w-v)))]
  · change |r* ‖w‖^2-t* ‖v‖^2| ≤ _
    rw [show r* ‖w‖^2-t* ‖v‖^2=k*‖w‖^2+t*(‖w‖-‖v‖)*(‖w‖+‖v‖) by rw [hh]; ring]
    apply le_trans (abs_add_le _ _)
    have ht' : |‖w‖-‖v‖| ≤ ‖w-v‖ := abs_norm_sub_norm_le w v
    rw [abs_of_nonneg (mul_nonneg hk (sq_nonneg _)), abs_mul,abs_mul,
      abs_of_nonneg ht,abs_of_nonneg (add_nonneg (norm_nonneg w) (norm_nonneg v))]
    have HE' : t*|‖w‖-‖v‖| ≤ 2*k := (mul_le_mul_of_nonneg_left ht' ht).trans H1
    have hW' : k*‖w‖^2 ≤ k := mul_le_of_le_one_right hk
      (pow_le_one₀ (norm_nonneg _) Hw)
    nlinarith [norm_nonneg v,norm_nonneg w]

lemma energy_drain {b : Beat M} (h : Ideal b.pre b.post) (u) :
    |energy b.pre u-energy b.post u| ≤ 8*killed b := by
  rw [sun_energy h.fit,sun_energy h.climb.fit,h.kill_eq,←matter_sum h.fit,←matter_sum h.climb.fit,
    ← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  exact Finset.sum_le_sum fun i _ => (drain_changes h u i).2


end FourierLLogL.Dyadic.Procedure.Paths

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Paths_Wager
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # The uniform output path -/

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section

namespace OAI

namespace FourierLLogL.Dyadic.Procedure.Paths
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Wire Pulse Thread Capture Chart Snapshot
variable {M j J : ℕ} {s q : Scene M} {f : Grid M → ℝ}
open scoped Classical


variable {E : Type*}

namespace Desk

lemma peak_base (A : Desk M E) (e : E) (a r : ℝ) (l : Path M) :
    r ≤ peak A e a r l := by
  induction l generalizing e a r with
  | nil => exact le_rfl
  | cons b l ih =>
    apply le_trans (le_max_left r (a+A.pay e b))
    apply ih

lemma heatW_one (A : Desk M E) (e : E) (l : Path M) : 1 ≤ heatW A e l :=
    one_le_exp (by linarith [peak_base A e 0 0 l])
private lemma purses_high (a r : ℝ) : purses a (max r a) ≤ purses a r := by
  cases le_total a r with
  | inl h => rw [max_eq_left h]
  | inr h =>
    rw [max_eq_right h]; unfold purses
    let x := exp (r/4); let y := exp (a/2-r/4)
    have h1 : exp (r/2)=x^2 := by unfold x; rw [pow_two,← exp_add]; ring_nf
    have h2 : exp (a-r/2)=y^2 := by unfold y; rw [pow_two,← exp_add]; ring_nf
    have h3 : exp (a/2)=x*y := by unfold x y; rw [← exp_add]; ring_nf
    rw [show a-a/2=a/2 by ring,h1,h2,h3]; nlinarith [sq_nonneg (x-y)]

private lemma single_mean (x : ℝ) :
    (uniform Bool).Ex (fun i => exp (single x i)) ≤ 1 := by
  rw [fair_av]; unfold single
  change (exp (1*x-x^2/2)+exp (-1*x-x^2/2))/2 ≤ _
  rw [one_mul,neg_one_mul,exp_sub,exp_sub,← add_div,
    div_right_comm (_+_) (exp _),← cosh_eq]
  exact (div_le_one (exp_pos _)).mpr (cosh_le_exp_half_sq _)

lemma peak_mean (A : Desk M E) (t : Thread M s) (h : t.Following j J f) (e : E) (a r : ℝ) :
    (s.here.dice M).Ex (fun x => exp (peak A e a r (t.stream x)/2)) ≤
      exp (r/2)+exp (a-r/2) := by
  induction t generalizing e a r with
  | blank s =>
    change (s.here.dice M).Ex (fun _ => exp (r/2)) ≤ _
    rw [Ex_const]; exact le_add_of_nonneg_right (exp_pos _).le
  | ran s q k ih =>
    rw [stream_branch _ h (fun l _ => exp (peak A e a r l/2))]
    let p := A.stake e s q
    let w (b : Bool) := a+single p b
    let P := uniform Bool
    apply le_trans (b:=P.Ex fun i => purses (w i) r)
    · apply Ex_mono; intro b
      exact le_trans (ih b (h.2.2.2.2.2 b) _ _ _) (purses_high (w b) r)
    simp only [purses,w]
    have H (i : Bool) : exp (a+single p i-r/2)=exp (a-r/2)*exp (single p i) := by
      rw [← exp_add]; congr 1; ring
    simp_rw [H,Ex_add _ (f:=fun _ => _),Ex_const,Ex_lmul]
    apply add_le_add_right
    exact mul_le_of_le_one_right (exp_pos _).le (single_mean _)

lemma heat_bound (A : Desk M E) (t : Thread M s) (h : t.Following j J f) (e : E) :
    (s.here.dice M).Ex (fun x => A.heatW e (t.stream x)) ≤ 2 := by
  have H := A.peak_mean t h e 0 0
  change (s.here.dice M).Ex (fun x => A.heatW e (t.stream x)) ≤ _ at H
  norm_num at H; exact H

end Desk


end FourierLLogL.Dyadic.Procedure.Paths

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Paths_Run
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # The uniform output path -/

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section

namespace OAI

namespace FourierLLogL.Dyadic.Procedure.Paths
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Wire Pulse Thread Capture Chart Snapshot
variable {M j J : ℕ} {s q : Scene M} {f : Grid M → ℝ}
open scoped Classical


namespace Run
open Beam Lamp Desk

namespace Streak

lemma rate (e : Streak M) : 0 < e.b ∧ e.b ≤ 1 := ⟨side_pos _,side_le _⟩
lemma thick_rate (e : Streak M) : 0 < e.thick ∧ e.thick ≤ 1 ∧ e.thick^2=e.b :=
    ⟨sqrt_pos.2 e.rate.1,by unfold thick; simpa using Real.sqrt_le_sqrt e.rate.2,
      sq_sqrt e.rate.1.le⟩
lemma flag_nonneg (e : Streak M) (s : Scene M) : 0 ≤ flag e s := by unfold flag; split <;> norm_num
open Tray

end Streak
end Run


end FourierLLogL.Dyadic.Procedure.Paths

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Paths_Ribbon
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # The uniform output path -/

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section

namespace OAI

namespace FourierLLogL.Dyadic.Procedure.Paths
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Wire Pulse Thread Capture Chart Snapshot
variable {M j J : ℕ} {s q : Scene M} {f : Grid M → ℝ}
open scoped Classical


namespace Run.Streak
open Beam Lamp Tray Desk

lemma bling_share (e : Streak M) (l : Path M) :
    let a := (rain e).heatW () l
    let b := (dealer e).heatW (bare 0) l
    let c := (dealer e).heatW sleep l
    let z := e.bling l
    1 ≤ z ∧ 1 ≤ a ∧ a ≤ z ∧ 1 ≤ b ∧ b ≤ z ∧ 1 ≤ c ∧ c ≤ z := by
  intro a b c z
  have H1 : 1 ≤ a := heatW_one _ _ _
  have H2 : 1 ≤ b := heatW_one _ _ _
  have H3 : 1 ≤ c := heatW_one _ _ _
  change 1 ≤ a+b+c ∧ 1 ≤ a ∧ a ≤ a+b+c ∧ 1 ≤ b ∧ b ≤ a+b+c ∧ 1 ≤ c ∧ c ≤ a+b+c
  exact ⟨by linarith,H1,by linarith,H2,by linarith,H3,by linarith⟩
lemma bling_mean (e : Streak M) (v : Thread M s) (h : v.Following j J f) :
    (s.here.dice M).Ex (fun x => bling e (v.stream x)) ≤ 6 := by
  simp_rw [bling,Ex_add]; let d := dealer e
  linarith [heat_bound d v h sleep,heat_bound d v h (bare 0),heat_bound (rain e) v h ()]

end Run.Streak


end FourierLLogL.Dyadic.Procedure.Paths

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Paths_Upkeep
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # The uniform output path -/

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section

namespace OAI

namespace FourierLLogL.Dyadic.Procedure.Paths
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Wire Pulse Thread Capture Chart Snapshot
variable {M j J : ℕ} {s q : Scene M} {f : Grid M → ℝ}
open scoped Classical


/-! # Expected forward sums of marked jump quantities -/
open Beam Run Run.Streak

lemma caveat_pos (s : Scene M) (j : ℕ) (h : Fit s) : 0 ≤ caveat s j := by
  have he : 0 ≤ s.mass := avg_nonneg _ fun x _ => h.ready.2 _
  unfold caveat
  rcases eq_or_lt_of_le he with he|he
  · unfold share; rw [← he,zero_div,zero_mul]
  exact mul_nonneg (div_nonneg he.le h.pos.le)
    (add_nonneg (deficit_nonneg s h.ready.1 h.ready.2 he _)
      (inv_nonneg.mpr (minimum_pos j).le))

lemma caveat_step {s q : Scene M} {l} (h : Following j J f (ran s q l)) (hh : Ideal s q) :
    (uniform Bool).Ex (fun b => caveat (q.smaller b) j) + (1/4:ℝ)*fax q ≤ caveat s j := by
  let U := (step q).probs; let v := (keep s q).snip; let Q := v.probs
  let Z := channel (dye q); let H (x) := deficit x Z; let a := (minimumT j)⁻¹
  have hm := pre_pos h
  have HE : Q.entropy ≤ a*Q false := debt_at h
  obtain ⟨hh1,hh2,h3⟩ := hh
  obtain ⟨ha,hb,hv,hp',ht,hs⟩ := h
  have hR : q.here.lev < M := (rooted _ (hs false)).within.2
  have hS : ReadyAt s := ⟨ha.within,ha.positive⟩; have hS' : ReadyAt q := ⟨hv.within,hv.positive⟩
  have hd := hh1.pos
  have hQ := hp'.1.2.2; have hZ := hh2.fit.pos
  have hM := keep_true hb.1 hS hS' hm
  have h₂ : Q true*(H q+a) ≤ H s+a := by
    have hi (b : Bool) : levels (v.dst b)=levels s := by
      unfold levels; rw [show (v.dst b).here=s.here from keep_here hb.1 _]
    have hz : Q.Ex (fun b => H (v.dst b)) ≤ H s+Q.entropy := by
      have hh := old_entropy_cost v Z
      have hh' := conditioned_balance Z v hM
      unfold H deficit; simp_rw [hi,Ex_sub (f:=fun _ => levels s),Ex_const]
      change v.probs.Ex _+ _ = s.actor.privateH Z at hh'
      unfold Q; linarith
    have hZ : 0 ≤ Q false * H (v.dst false) := by
      rcases eq_or_lt_of_le (Q.nonneg false) with h|h
      · rw [← h,zero_mul]
      have HH := other_ok hb.1 hS
      exact mul_nonneg h.le (deficit_nonneg (v.dst false) HH.1 HH.2 ((true_mass hM).mp h) Z)
    have ht₁ : Q true + Q false = 1 := by simpa only [Fintype.sum_bool] using Q.total
    rw [Ex,Fintype.sum_bool] at hz
    rw [show v.dst true=q from rfl] at hz
    nlinarith [show a*(Q true+Q false)=a by rw [ht₁]; ring]
  have ht₁ := space_deficit q Z hv.within.1 hR hv.positive hQ hZ
  let D (b : Bool) := H (q.smaller b)+a
  have h₁ :
      (uniform Bool).Ex (fun b => caveat (q.smaller b) j) =
        share q * U.Ex D := by
    have HI (b : Bool) : caveat (q.smaller b) j =
        (q.smaller b).mass * (q.norm⁻¹ * D b) := by unfold caveat D H; simp only [smaller]; unfold share Z dye a; dsimp <;> ring
    simp_rw [HI]
    rw [← output_split _ hv.within.1 hR hv.positive hQ (fun b => q.norm⁻¹*D b),
      Ex_lmul]
    unfold share U; ring
  have HZ : share q * ((1/4:ℝ)*(q.norm/q.mass)*fax q)=1/4*fax q := by
    unfold share; field_simp
  have hEq : share q = share s * Q true := by
    have H := kept_mass hb.1 hS hS' hm
    unfold share
    nth_rw 1 [H,hb.1.flat]
    unfold Q v; ring
  rw [h₁,← HZ,← mul_add]
  unfold D; rw [Ex_add (g:=fun b => a),Ex_const]
  have hDC : caveat s j=share s*(H s+a) := by unfold caveat H Z dye a; rw [hb.1.fund]
  have hsq : 0 ≤ share q := div_nonneg hQ.le hZ.le
  calc
    _ ≤ share q*(H q+a) := by
      apply mul_le_mul_of_nonneg_left _ hsq
      change U.Ex (fun i => H (q.smaller i))+(1/4:ℝ)*(q.norm/q.mass)*fax q ≤ H q at ht₁
      linarith
    _ ≤ _ := by
      rw [hEq,mul_assoc,hDC]
      exact mul_le_mul_of_nonneg_left h₂ (div_nonneg hm.le hd.le)

lemma stats_cons {s q : Scene M} {k} (h : Following j J f (ran s q k)) (F : Path M → ℝ) :
    stats (ran s q k) F =
      (uniform Bool).Ex (fun b => stats (k b) (fun l => F (⟨s,q,b⟩::l))) :=
  stream_branch k h (fun l _ => F l)

lemma stats_nil (s : Scene M) (F : Path M → ℝ) : stats (blank s) F=F [] := by simp [stats,stream,Ex_const]
lemma stats_plus {s : Scene M} (t : Thread M s) (f g : Path M → ℝ) :
    stats t (fun l => f l+g l)=stats t f+stats t g :=
    Ex_add _ (f:=fun _ => f _) (g:=fun _ => g _)

lemma caveat_total {s : Scene M} (t : Thread M s) (h : Following j J f t) (hp : Fit s) :
    stats t fullFax ≤ 4*caveat s j := by
  change t.fee billFax ≤ _
  induction t with
  | blank s =>
    change stats (blank s) fullFax ≤ _
    rw [stats_nil, show fullFax (M:=M) [] = 0 from rfl]
    linarith [caveat_pos s j hp]
  | ran s q k ih =>
    have hx := jump_ideal h hp.lift
    have HH := caveat_step h hx
    rw [fee_ran _ h,Ex_add,show (uniform Bool).Ex (fun b : Bool => billFax ⟨s,q,b⟩) = fax q from by unfold billFax; exact Ex_const (uniform Bool) (fax q)]
    apply le_trans (b:=fax q+(uniform Bool).Ex fun b => 4*caveat (q.smaller b) j)
    · gcongr
      apply Ex_mono
      intro b
      exact ih b (h.2.2.2.2.2 b) (hx.climb.child b)
    rw [Ex_lmul]; linarith

lemma showers_total (e : Streak M)
    {s : Scene M} (t : Thread M s) (h : Following j J f t) (hp : Fit s) :
    stats t e.showers ≤ 4-energy s e.u+8*stats t fullKills := by
  let g (b : Beat M) := shower e.u b.post
  change t.fee g ≤ 4-energy s e.u+8*t.fee killed
  induction t with
  | blank s =>
    have Hh := (energy_small hp e.u).2.trans hp.lift
    simp [Thread.fee,stream,Ex_const] <;> linarith
  | ran s q k ih =>
    let U := uniform Bool
    have H := jump_ideal h hp.lift
    have HE (b : Bool) := ih b (h.2.2.2.2.2 b) (H.climb.child _)
    rw [fee_ran _ h,fee_ran _ h]
    simp_rw [Ex_add]
    rw [Ex_const U (shower e.u q)]
    have HH : U.Ex (fun b => energy (q.smaller b) e.u) = energy q e.u+shower e.u q := by
      rw [show U=uniform Bool from rfl,fair_av]; exact wet_average q H.climb e.u
    have HF := (energy_drain (b:=⟨s,q,false⟩) H e.u)
    let K := killed (Thread.Beat.mk s q false)
    have HR : (uniform Bool).Ex (fun b => killed ⟨s,q,b⟩) = K := Ex_const U K
    have HT := U.Ex_mono HE
    rw [Ex_add,Ex_lmul,Ex_sub (f:=fun _=> 4),Ex_const,HH] at HT
    rw [HR]
    change |energy s _-energy q _| ≤ 8*K at HF
    change shower e.u q + U.Ex _ ≤ _ +8*(K+U.Ex _)
    linarith [(abs_le.mp HF).2]

lemma flag_point (s : Scene M) (e : Streak M) :
    e.b^2* e.flag s ≤ 128*surcharge s true (e.i-1) := by
  unfold Streak.flag
  split_ifs with h
  · rw [surcharge,ite_eq_left h.2]
    apply le_trans (b:=128*gateWidth true (e.i-1))
    · change side e.i^2*1 ≤ 128*(side (e.i-1)^2 / 128)
      have hh : side e.i ≤ side (e.i-1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      nlinarith [side_pos e.i]
    · exact mul_le_mul_of_nonneg_left h.2 (by norm_num)
  rw [mul_zero]
  exact mul_nonneg (by norm_num) (surcharge_nonneg s true _)

lemma flag_total (e : Streak M) {s : Scene M} (t : Thread M s) :
    e.b^2 * stats t e.flagged ≤
      128 * Thread.fee t (fun b => surcharge b.post true (e.i-1)) := by
  change e.b^2 * t.fee _ ≤ _

  unfold Thread.fee
  rw [← Ex_lmul,← Ex_lmul]
  apply Ex_mono; intro x
  generalize t.stream x = l
  induction l with
  | nil => change _*0 ≤ _*0; exact le_of_eq (by ring)
  | cons b l ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons]
    linarith [flag_point b.post e]

lemma sum_budget_run :
    ∀ᶠ j : ℕ in atTop,
      ∀ M J : ℕ, ∀ f : Grid M → ℝ, ∀ s q : Scene M, ∀ k,
        Following j J f (.ran s q k) → Fit s → q.live=true →
        (∀ x, f x ≤ exp (height j)) →
        ∀ e : Streak M,
          let v := ran s q k
          stats v fullKills ≤ 4 ∧ stats v e.showers ≤ 36 ∧
            stats v fullFax ≤ 10^26*height j ∧ e.b^2 * stats v e.flagged ≤ 10^6*height j := by
  filter_upwards [segment_cost,side_deficit, hpoly 12800 32] with j h1 h2 ht
    M J f s q k h hh hx hF e v
  have hk := jump_ideal h hh.lift
  have hq := pre_pos h
  have hR : q.mass ≤ s.mass := hk.lower.mass_le hh.ready.2 hh.ready.1
  have hT := h.2.2.2.1.2.1
  let d := height j
  have hM : exp (-d) ≤ q.mass := le_of_not_gt (fun H => hT ⟨hx,Or.inr H⟩)
  have hE : -d ≤ log s.mass := by
    rw [←log_exp (-d)]
    exact log_le_log (exp_pos _) (hM.trans hR)
  have he : (minimumT j)⁻¹ ≤ height j := by unfold minimumT; rw [one_div,inv_inv]; exact ht
  have HP : stats v fullKills ≤ 4 :=
    le_trans (deaths v h hh.pos) hh.lift
  refine ⟨HP, le_trans (showers_total e v h hh)
    (by linarith [(energy_small hh e.u).1]),le_trans (caveat_total v h hh) ?_,
      le_trans (flag_total e v) ?_⟩
  · have HL := h2 M J s f (rooted _ h) hF hq
    have HJ : 0 ≤ share s ∧ share s ≤ 4 := ⟨share_pos' _ hh.ready hh.pos.le,hh.lift⟩
    have HY : 0 ≤ deficit s (channel (dye s)) := deficit_nonneg s hh.ready.1 hh.ready.2 hq _
    unfold caveat
    have h₃ : deficit s (channel (dye s)) + (minimumT j)⁻¹ ≤ 10^23*d+d+d := by
      change deficit s _ ≤ _ at HL; unfold dye d at *; linarith
    have h₄ : 0 ≤ d := (d_pos j).le
    change _ ≤ 10^26*d
    nlinarith
  · have H₁ := h1 M J s f v h hF hq hh.pos (fun _ => e.i-1) true
    have H₂ : 0 ≤ s.mass/s.norm := div_nonneg hq.le hh.pos.le
    have H₃ : s.mass/s.norm ≤ 4 := hh.lift
    have H₄ : 128*(2*height j-log s.mass) ≤ 384*d := by unfold d at *; linarith
    have h₄ : 0 ≤ d := (d_pos j).le
    nlinarith



end FourierLLogL.Dyadic.Procedure.Paths

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Paths_Chief
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # The uniform output path -/

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section

namespace OAI

namespace FourierLLogL.Dyadic.Procedure.Paths
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Wire Pulse Thread Capture Chart Snapshot
variable {M j J : ℕ} {s q : Scene M} {f : Grid M → ℝ}
open scoped Classical


namespace Run.Streak

lemma sumbling_one (e : Streak M) (t : Tide) (l : Path M) :
    1 ≤ e.sumbling t l := by
  induction l generalizing t with
  | nil => exact le_rfl
  | cons b l ih =>
    rw [sumbling]; split
    · linarith [(bling_share e (b::l)).1,ih (rightNow e b.post t).next]
    rw [zero_add]; exact ih _

lemma spark_mean (e : Streak M) {s : Scene M} (v : Thread M s) (t : Tide)
    (h : Following j J f v) :
    stats v (e.sumbling t) ≤ 1+6*(stats v (e.events true t)+stats v (e.events false t)) := by
  induction v generalizing t with
  | blank => rw [stats_nil,stats_nil,stats_nil]; change (1:ℝ) ≤ 1+6*(0+0); norm_num
  | ran s q k ih =>
    rw [stats_cons h,stats_cons h,stats_cons h]
    let m := rightNow e q t
    let U := uniform Bool
    let A := m.next
    have hh (b : Bool) :
        stats (k b) (e.sumbling A) ≤ 1+6*(stats (k b) (e.events true A) + stats (k b) (e.events false A)) :=
      ih b A (h.2.2.2.2.2 b)
    have H := U.Ex_mono hh
    rw [Ex_add (f:=fun _ => _),Ex_const, Ex_lmul, Ex_add] at H
    have HH := bling_mean e (ran s q k) h
    change stats (ran s q k) (bling e) ≤ _ at HH
    rw [stats_cons h] at HH
    simp_rw [sumbling,events]
    by_cases h1 : (rightNow e q t).alpha=true <;>
      by_cases h2 : (rightNow e q t).tick=true <;>
      simp only [h1,h2,or_true,true_or,Bool.false_eq_true,false_or,↓reduceIte] <;>
      (try simp_rw [stats_plus _ (f:=fun _ => _),Ex_add _ (f:=fun _ => _)])
    all_goals

      unfold A m U at H
      unfold stats at *
      try simp_rw [Ex_add _ (f:=fun _ => _)]
      simp_rw [Ex_const]
      linarith

lemma checkpoints (e : Streak M) (t : Tide) {s : Scene M} {l : Path M}
    {x : Grid M} (h : Trip x s l) (ht : 0 ≤ powerOf t) :
    events e false t l ≤ powerOf t+fullFax l := by
  induction l generalizing s t with
  | nil => change 0 ≤ powerOf t+0; linarith
  | cons b l ih =>
    have HH := (fax_floor h.2.1.climb).1
    have H (t : Tide) (hh : 0 ≤ powerOf t) := ih t h.2.2 hh
    rw [events]
    change (if (rightNow e b.post t).tick then 1 else 0)+_
      ≤ powerOf t+(fax b.post+fullFax l)
    cases t with
    | none =>
      split_ifs with h₁
      all_goals by_cases hx : e.innerV b.post
      all_goals simp only [rightNow,hx,↓reduceIte,idle,going] at h₁ ⊢
      all_goals
        first | contradiction |
          (have hi := H (some (fax b.post)) HH
           simp only [powerOf,Option.getD] at * <;> linarith) |
          (have hi := H none (by change (0:ℝ) ≤ 0; norm_num)
           simp only [powerOf,Option.getD] at * <;> linarith)
    | some z =>
      change 0 ≤ z at ht
      by_cases h₁ : e.outer b.post
      · by_cases h₂ : 1 ≤ z
        · have hi := H (some (fax b.post)) HH
          simp only [rightNow,going,h₁,h₂,↓reduceIte,powerOf,Option.getD] at hi ⊢ <;> linarith
        have hi := H (some (z+fax b.post)) (add_nonneg ht HH)
        simp only [rightNow,going,h₁,h₂,↓reduceIte,Bool.false_eq_true,powerOf,Option.getD] at *
        linarith
      · have hi := H none (by change (0:ℝ) ≤ 0; norm_num)
        simp only [powerOf,rightNow,idle,h₁,Bool.false_eq_true,↓reduceIte,Option.getD] at * <;> linarith

lemma slack_nonneg (e : Streak M) (s : Scene M) (h : Fit s) (t : Tide) :
    0 ≤ slackOf e s t := by
  unfold slackOf; split; exact (energy_small h e.u).1; positivity

lemma fare_step (e : Streak M) (s q : Scene M) (h : Ideal s q) (t : Tide) :
    let T := rightNow e q t
    (uniform Bool).Ex (fun b => slackOf e (q.smaller b) T.next)
       + (if T.alpha then e.quota else 0) ≤ slackOf e s t + breakFare e ⟨s,q,false⟩ := by
  intro T
  let v := fun b => energy (q.smaller b) e.u
  let g := shower e.u q
  let K := killed (Thread.Beat.mk s q false)
  let Q := e.b^2
  have he : (v false+v true)/2=energy q e.u+g := wet_average q h.climb e.u
  have hH (b) : 0 ≤ v b ∧ v b ≤ 4 :=
    let H := energy_small (h.climb.child b) e.u
    ⟨H.1,H.2.trans (h.climb.child b).lift⟩
  have hq : 0 ≤ Q := sq_nonneg _
  have hz : 0 ≤ K := Ideal.kill_nonneg (B:=⟨s,q,false⟩) h
  have hG : 0 ≤ g := shower_nonneg h.climb
  have hf := flag_nonneg e q
  have HH : |energy s e.u-energy q e.u| ≤ 8*K := energy_drain (b:=⟨s,q,false⟩) h e.u
  let B := g+8*K+4*flag e q
  change _+(if T.alpha=true then 64*Q else 0) ≤ _+B
  cases t with
  | none =>
    by_cases hp : innerV e q
    · rw [show T=going true false (fax q) from ite_eq_left hp, fair_av]
      change _ + _ ≤ 128*Q+B
      simp only [slackOf,going,Option.isSome_some,↓reduceIte]
      change (v false+v true)/2+64*Q ≤ _
      rcases hp with h1|h1
      · unfold B
        rw [show flag e q=1 from ite_eq_left h1]; linarith [(hH false).2,(hH true).2]
      · have hx (b) : v b ≤ 64*Q := h1 b
        unfold B; linarith [hx false,hx true]
    · rw [show T=idle from ite_eq_right hp]
      rw [show (uniform Bool).Ex (fun b => slackOf e (q.smaller b) idle.next) =128*Q from Ex_const (uniform Bool) (128*Q)]
      simp only [idle,Bool.false_eq_true,↓reduceIte]
      change _ ≤ 128*Q+B; unfold B; linarith
  | some x =>
    by_cases hp : outer e q
    · have HE : T.next.isSome=true ∧ T.alpha=false := by
        simp only [T,rightNow,ite_eq_left hp]; split <;> simp [going]
      rw [fair_av]
      simp only [slackOf,HE.1,HE.2,Bool.false_eq_true,Option.isSome_some,↓reduceIte]
      change (v false+v true)/2+_ ≤ _+B; unfold B
      linarith [(abs_le.mp HH).1]
    · rw [show T=idle from ite_eq_right hp]
      rw [show (uniform Bool).Ex (fun b => slackOf e (q.smaller b) idle.next) =128*Q from Ex_const (uniform Bool) (128*Q)]
      simp only [idle,Bool.false_eq_true,↓reduceIte]
      have hi : ¬ ∀ b, v b ≤ 256*Q := fun HH => hp (Or.inr HH)
      push Not at hi
      obtain ⟨b,hb⟩ := hi
      change _ ≤ energy s e.u+B; unfold B
      cases b <;> linarith [(hH true).1,(hH false).1,(abs_le.mp HH).1]

lemma fare_total (e : Streak M) {s : Scene M} (v : Thread M s) (t : Tide)
    (h : Following j J f v) (hp : Fit s) :
    e.quota*stats v (e.events true t) ≤ slackOf e s t+stats v (subtotal (breakFare e)) := by
  induction v generalizing t with
  | blank s =>
    rw [stats_nil,stats_nil]
    change _*0 ≤ _+0
    linarith [slack_nonneg e s hp t]
  | ran s q k ih =>
    have HH := jump_ideal h hp.lift
    rw [stats_cons h,stats_cons h]
    let T := rightNow e q t
    let A := if T.alpha=true then (1:ℝ) else 0
    let B := breakFare e (Thread.Beat.mk s q false)
    change e.quota*_ ≤ _+_
    have HF (b : Bool) : breakFare e ⟨s,q,b⟩=B := rfl
    simp_rw [events,subtotal_cons,HF]
    have HE (b : Bool) := ih b T.next (h.2.2.2.2.2 b) (HH.climb.child _)
    have HI := (uniform Bool).Ex_mono HE
    have HC := e.fare_step s q HH t
    have H0 : e.quota*A=if T.alpha=true then e.quota else 0 := by unfold A; split <;> ring
    unfold stats at *
    simp_rw [Ex_add _ (f:=fun _ => _),Ex_const]
    rw [Ex_add,Ex_lmul] at HI
    change _+(if T.alpha then _ else _) ≤ _+B at HC
    rw [← H0] at HC
    unfold A T at *
    simp only [↓reduceIte]
    linarith

lemma expected_bling :
    ∀ᶠ j : ℕ in atTop, ∀ M J : ℕ, ∀ s q : Scene M,
      ∀ f : Grid M → ℝ, ∀ k, Following j J f (ran s q k) → Fit s → q.live=true →
      (∀ x, f x ≤ exp (height j)) →
      ∀ e : Streak M, e.i ≤ mainIx j →
        stats (ran s q k) (e.sumbling none) ≤ 10^30*(height j)^3 := by
  filter_upwards [sum_budget_run,hpoly 12800 32] with j hj hs M J s q f k h hh hq hF e he
  let v := ran s q k
  obtain ⟨h1,h2,h3,h4⟩ := hj M J f s q k h hh hq hF e
  let x := stats v (e.events true none); let y := stats v (e.events false none)
  let b := e.b^2; let d := height j
  have hi : 1 ≤ d := by nlinarith [H_ge j,show (1:ℝ) ≤ Thermal.H j^32 from one_le_pow₀ (H_ge j)]
  have HE : 1 ≤ d*b := by
    have hh1 := (main_bounds j (show e.i ≤ testIx j by unfold testIx; omega)).1
    have hE := Thermal.H_pos j
    rw [div_le_iff₀ (by positivity)] at hh1
    change 1/6400 ≤ b/100*Thermal.H j^32 at hh1
    have HB : 0 ≤ b := sq_nonneg _
    change _ ≤ d at hs
    nlinarith
  have hb : 0 < b := pow_pos e.rate.1 _; have hh' : b ≤ 1 := pow_le_one₀ e.rate.1.le e.rate.2
  have HR := spark_mean e v none h
  apply HR.trans
  change 1+6*(x+y) ≤ 10^30*d^3
  have HV : y ≤ stats v fullFax := by
    apply Ex_mono_mem
    intro i hi
    have hL : i∈s.here.block M := (dice_positive hh.ready.1).1 hi
    have HE := checkpoints e none (trip_stream v h hh hL)
      (by change (0:ℝ) ≤ 0; norm_num)
    rw [show powerOf none=0 from rfl, zero_add] at HE; exact HE
  let z := stats v e.flagged
  change stats v _ ≤ _ at h1 h2 h3
  change b*z ≤ 10^6*d at h4
  have hz : z ≤ 10^6*d^2 := by
    by_contra! HH
    nlinarith [mul_le_mul_of_nonneg_left HE (show 0 ≤ 10^6*d by positivity)]
  have hh0 := fare_total e v none h hh
  have hx : stats v (subtotal (breakFare e)) =
      stats v (e.showers) + 8*stats v fullKills + 4*z := by
    have HI (l : Path M) : subtotal (breakFare e) l = e.showers l+8*fullKills l+4*e.flagged l := by
      induction l with
      | nil => change (0:ℝ)=0+_*0+_*0; ring
      | cons b l ih =>
        rw [subtotal_cons,ih]
        change shower e.u b.post+8*killed b+4*flag e b.post+_=
          shower e.u b.post+e.showers l+8*(killed b+fullKills l)+4*(flag e b.post+e.flagged l)
        ring
    unfold z stats
    simp_rw [HI,Ex_add,Ex_lmul]
  rw [hx] at hh0
  change 64*b*x ≤ 128*b+_ at hh0
  have HC : 64*b*x ≤ 10^7*d^2 := by nlinarith
  have HQ : x ≤ 10^7*d^3 := by
    by_contra! hx
    nlinarith [mul_le_mul_of_nonneg_left HE (show 0 ≤ 10^7*d^2 by positivity)]
  change stats v fullFax ≤ 10^26*d at h3
  nlinarith

end Run.Streak


end FourierLLogL.Dyadic.Procedure.Paths

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Paths_Frost
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # The uniform output path -/

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section

namespace OAI

namespace FourierLLogL.Dyadic.Procedure.Paths
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Wire Pulse Thread Capture Chart Snapshot
variable {M j J : ℕ} {s q : Scene M} {f : Grid M → ℝ}
open scoped Classical


open Desk

private lemma cold_share (u : Grid M) (b : ℝ) (l : Path M) (d : Face) :
    let g := Lens.mk u b d; g.quest.heatW () l + g.shifted.heatW 0 l ≤ coldScore u b l := by
  intro g
  unfold coldScore
  rw [add_comm (1:ℝ)]
  apply le_trans _ (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1))
  apply Finset.single_le_sum (f:=fun d : Face => (Lens.mk u b d).quest.heatW () l+
    (Lens.mk u b d).shifted.heatW 0 l) _ (Finset.mem_univ d)
  intro x hx; apply add_nonneg
  · linarith [(Lens.mk u b x).quest.heatW_one () l]
  · linarith [(Lens.mk u b x).shifted.heatW_one 0 l]

lemma cold_one (u : Grid M) (b : ℝ) (l : Path M) : 1 ≤ coldScore u b l := by
  let g := Lens.mk u b (false,false)
  have H := cold_share u b l (false,false)
  change g.quest.heatW () l + g.shifted.heatW 0 l ≤ _ at H
  linarith [g.shifted.heatW_one 0 l,g.quest.heatW_one () l]

lemma cold_mean (u : Grid M) (b : ℝ) (t : Thread M s) (h : t.Following j J f) :
    (s.here.dice M).Ex (fun x => coldScore u b (t.stream x)) ≤ 20 := by
  unfold coldScore; rw [Ex_add _ (f:=fun _ => _),Ex_const,Ex_finset_sum]
  let U (d : Face) := Lens.mk u b d
  let P := s.here.dice M
  let F (d) := P.Ex fun x => (U d).quest.heatW () (t.stream x)+(U d).shifted.heatW 0 (t.stream x)
  change 1+∑ d,F d ≤ _
  have H (d) : F d ≤ 4 := by
    unfold F; rw [Ex_add]
    have HH : P.Ex (fun x => (U d).quest.heatW () (t.stream x)) ≤ 2 :=
      heat_bound _ t h _
    have HI : P.Ex (fun x => (U d).shifted.heatW 0 (t.stream x)) ≤ 2 :=
      heat_bound _ t h _
    linarith
  have HH : ∑ d,F d ≤ ∑ _d : Face,(4:ℝ) := Finset.sum_le_sum fun i _ => H i
  norm_num [Face] at HH
  linarith


end FourierLLogL.Dyadic.Procedure.Paths

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Paths_Troupe
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # The uniform output path -/

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section

namespace OAI

namespace FourierLLogL.Dyadic.Procedure.Paths
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Wire Pulse Thread Capture Chart Snapshot
variable {M j J : ℕ} {s q : Scene M} {f : Grid M → ℝ}
open scoped Classical


namespace Troupe

lemma rec_one (g : Grade) (u : Grid M) (l : Path M) : 1 ≤ recital g u l := by
  unfold recital; split; exact Run.Streak.sumbling_one _ _ _; exact cold_one _ _ _
lemma amount_limits (s : Scene M) (j : ℕ) : 1 ≤ amount s j ∧ height j ≤ amount s j :=
    let H := d_pos j
    have hh : 0 ≤ max (-log s.norm) 0 := le_max_right _ _
    by unfold amount; constructor <;> linarith

lemma cut_nonneg (g : Grade) (s : Scene M) (j : ℕ) : 0 ≤ cutBook g s j := by
  unfold cutBook scLimit; split
  · exact (kappa_pos _ (by unfold codeWeight;
                           unfold capA reserve; norm_num) j _).le
  · have he := d_pos j
    have hh := le_max_right (-log s.norm) 0
    positivity

lemma cover_limit (s : Scene M) (g : Grade) (j J : ℕ) (hs : s.Safe j J f)
    (hp : Climb s) (h : s.settled j) (hg : entitled g s j)
    (hF : ∀ i,f i ≤ exp (height j)):
    ((net s j g.i g.main).card:ℝ) ≤ exp (cutBook g s j) := by
  by_cases hx : g.main=true
  · rw [cutBook,ite_eq_left hx,hx]
    apply net_len_main _ _ _ _ h (hg hx).2
    have HH := (hg hx).1
    unfold testIx; omega
  unfold cutBook; rw [ite_eq_right hx]
  rw [show g.main=false from Bool.eq_false_iff.mpr hx]
  exact net_len_scalar _ _ hp.fit.ready hp.deep hp.fit.pos hp.tight (fun i => (hs.sub i).trans (hF i))

open Plot

lemma burst_pos (p : Plot) (s : Scene M) (j : ℕ) (l : Path M) :
    0 ≤ burst p s j l :=
  Finset.sum_nonneg fun i _ => le_trans (by norm_num) (rec_one (grade p) i l)
lemma show_one (p : Plot) (c : Board M) (j : ℕ) (l : Path M) :
    1 ≤ showScore p c j l := by
  induction l generalizing c with
  | nil => exact le_rfl
  | cons b l ih =>
    rw [showScore]
    split; exact le_trans (ih _) (le_add_of_nonneg_left (by split; apply burst_pos; norm_num))
    exact le_rfl

/-- summing conditional estimate-envelope costs over births. -/
lemma paint_birth :
    ∀ᶠ j : ℕ in atTop, ∀ (M J : ℕ) (s : Scene M)
      (t : Thread M s) (f : Grid M → ℝ) (p : Plot),
      Following j J f t → Fit s → entitled (grade p) s j →
      (∀ x, f x ≤ exp (height j)) → ∀ c : Board M,
        stats t (showScore p c j) ≤ 1+sticker s (grade p) j*stats t (minted p c) := by
  filter_upwards [Run.Streak.expected_bling] with j hB M J s t f p h hh hG hF c
  let g := grade p
  induction t generalizing c with
  | blank s =>
    rw [stats_nil,stats_nil]
    change (1:ℝ) ≤ 1+_*0; ring_nf; exact le_rfl
  | ran s q k ih =>
    let t := ran s q k
    let v := turn p c q
    let R := sticker s g j
    let h₀ := h
    have hK := jump_ideal h hh.lift
    have hC : cutBook g q j=cutBook g s j := by unfold cutBook scLimit; rw [hK.lower.flat]
    have HE : amount q j=amount s j := by unfold amount; rw [hK.lower.flat]
    have hR (b : Bool) : sticker (q.smaller b) g j=R := by change sticker q g j=R; unfold R sticker; rw [hC, HE]
    have hz : entitled g q j := fun hi => ⟨(hG hi).1,hK.lower.mode.trans (hG hi).2⟩
    obtain ⟨ha,hb,hc,hd,ht,hk⟩ := h
    let x := amount s j; let C (l : Path M) := burst p q j l
    have Hc : stats t C ≤ R := by
      let e := net q j p.ix p.main
      have HX : (e.card:ℝ) ≤ exp (cutBook g s j) := hC ▸ cover_limit q g j J hc hK.climb ht hz hF
      have Hi (u) : stats t (recital g u) ≤ 10^30*x^3 := by
        have h1 : 1 ≤ x ∧ height j ≤ x := amount_limits s j
        have h3 : 1 ≤ x^3 := one_le_pow₀ h1.1
        unfold recital
        by_cases H : g.main=true
        · simp_rw [ite_eq_left H]
          apply le_trans (hB M J s q f k h₀ hh (hz H).2 hF (rose g u) (hG H).1)
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (d_pos j).le h1.2 _) (by norm_num)
        simp_rw [ite_eq_right H]
        exact le_trans (cold_mean _ _ t h₀) (by linarith)
      calc
        _ = ∑ y∈e, stats t (recital g y) := Ex_finset_sum _ _ _
        _ ≤ ∑ _y∈e, (10:ℝ)^30*x^3 := Finset.sum_le_sum fun y _ => Hi y
        _ ≤ _ := by
          simp only [Finset.sum_const,nsmul_eq_mul]
          unfold R sticker; change (e.card:ℝ)*_ ≤ 10^30*x^3*_
          rw [mul_comm (10^30*x^3)]
          apply mul_le_mul_of_nonneg_right HX
          have h1 : 1 ≤ x := (amount_limits s j).1; positivity
    have HV := stats_cons h₀
    rw [stats_cons h₀,stats_cons h₀]
    have HI (b : Bool) : stats (k b) (showScore p v j) ≤ 1+R*stats (k b) (minted p v) :=
      let H := ih b (hk b) (hK.climb.child b) (show entitled g _ j from hz) v
      hR b ▸ H
    let U := uniform Bool
    have H := U.Ex_mono HI
    rw [Ex_add (f:=fun _ => _),Ex_const,Ex_lmul] at H
    change stats (ran s q k) C ≤ R at Hc
    rw [stats_cons h₀] at Hc
    by_cases HA : cardStep p (turn p c q) <;> by_cases HP : freshAt p c q
    all_goals
      simp_rw [showScore, boom, minted]
      simp only [HA,HP,birth,ite_false, if_false,ite_true, if_true]
      unfold t v R C U at *
      unfold stats at *
      try simp_rw [Ex_add]
      simp_rw [Ex_const]
      unfold g grade at *
      linarith

end Troupe


end FourierLLogL.Dyadic.Procedure.Paths

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Paths_Ticket
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # The uniform output path -/

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section

namespace OAI

namespace FourierLLogL.Dyadic.Procedure.Paths
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Wire Pulse Thread Capture Chart Snapshot
variable {M j J : ℕ} {s q : Scene M} {f : Grid M → ℝ}
open scoped Classical


namespace Troupe
open Plot

lemma entry_share {s : Scene M} (h : Fit s) (e : entry s) : share s=1 := by
  unfold share entry at *; rw [←e,div_self h.pos.ne']

lemma old_budget :
    ∀ᶠ j : ℕ in atTop,
      (minimumT j)⁻¹ ≤ height j ∧
      ∀ M J : ℕ, ∀ s : Scene M, ∀ f : Grid M → ℝ,
        s.Safe j J f → Fit s → entry s →
        (∀ x, f x ≤ exp (height j)) →
        ∀ b : Bool, deficit s (channel (optic s b))+(minimumT j)⁻¹ ≤ 10^24*amount s j := by
  filter_upwards [side_deficit,hpoly 12800 32] with j ht hh
  have H : (minimumT j)⁻¹ ≤ height j := by unfold minimumT; rw [one_div,inv_inv]; exact hh
  refine ⟨H,?_⟩
  intro M J s f h hp e hf b
  let x := height j; let y := amount s j
  have hm : 0 < s.mass := e ▸ hp.pos
  have hx := (amount_limits s j).2
  have hy : -log s.mass ≤ y := by
    unfold entry at e; rw [←e]; unfold y amount
    linarith [d_pos j,le_max_left (-log s.norm) 0]
  have hZ := ht M J s f h hf hm
  cases b
  · unfold optic; rw [ite_eq_right (by simp),funext no_label]
    have H₁ := local_deficit_dry s (uniform (Grid M)) hp.ready.1 hp.ready.2 hm x
      (fun i => (h.sub i).trans (hf i))
    unfold y x at *
    linarith [d_pos j]
  · simp only [optic,ite_true, if_true]
    unfold y at *; linarith [d_pos j]

lemma scale_one (i : ℕ) : 1 ≤ scaleC i := one_le_pow₀ (by norm_num)
lemma scale_pos (i : ℕ) : 0 < scaleC i := lt_of_lt_of_le zero_lt_one (scale_one i)
lemma scale_side (i : ℕ) : side i = (scaleC i)⁻¹ := by unfold scaleC; rw [side_pow_two]

lemma prescale (p : Plot) : (precision p.ix p.cap:ℝ) ≤ 100*(scaleC p.ix* scaleC p.cap) := by
  have H (i : ℕ) : (i:ℝ) ≤ scaleC i := by
    unfold scaleC; exact_mod_cast Nat.lt_two_pow_self.le
  have hi := scale_one p.cap; have he := scale_one p.ix
  unfold precision
  push_cast <;> nlinarith [H p.cap,H p.ix]

lemma marker_one (p : Plot) : p.marker ≤ 1 ∧ 1/p.marker ≤ 10^14 * (scaleC p.ix)^12 := by
  let x := side p.ix; let v := scaleC p.ix
  have hx : 0 < x := side_pos _; have hv : 0 < v := scale_pos _
  have ht : x = v⁻¹ := scale_side _
  have he₁ : x^6 ≤ 1 := pow_le_one₀ hx.le (side_le _)
  unfold marker sharp; change (x^6/32768)^2/16 ≤ 1 ∧ _ ≤ _
  constructor
  · nlinarith [pow_pos hx 6]
  · change 1/((x^6/32768)^2/16) ≤ 10^14*v^12
    rw [ht]
    field_simp
    nlinarith [pow_pos hv 12]

lemma prelude_ :
    ∀ᶠ j : ℕ in atTop,
      ∀ M J : ℕ, ∀ s : Scene M, ∀ f : Grid M → ℝ, ∀ t : Thread M s,
        t.Following j J f → Fit s → entry s →
        (∀ x, f x ≤ exp (height j)) →
        ∀ p : Plot,
          let x := amount s j
          let g := grade p
          let B := scaleC p.ix
          let D := scaleC p.cap
          stats t (minted p (vacant M)) ≤ 10^50*B^14*x*D^4 ∧
            stats t (fun l => (broadMass l g:ℝ)) ≤ 10^31*B^6*x := by
  filter_upwards [old_budget] with j hj M J s f t h hp hh hF p x g B D
  have he : 1 ≤ x := (amount_limits s j).1
  have HD : 1 ≤ D := scale_one p.cap; have HB : 1 ≤ B := scale_one p.ix
  let c := vacant M
  have hc : c.chart.Sound := classic_sound M
  have hS : share s=1 := entry_share hp hh
  have HT := mint_small p c s t h hc
    (show soundPrev c from fun s hs => by cases hs)
    (show p.cardStep c from by simp [cardStep,c,vacant,classic,Chart.size]) hp.pos
  have HP : deficit s (channel (optic s p.main))+(minimumT j)⁻¹ ≤ 10^24*x :=
    hj.2 M J s f (Thread.rooted _ h) hp hh hF _
  have hh : (p.creditsC c)=D := by simp [creditsC,c,vacant,classic,rangeIx,D,scaleC,Chart.size]
  constructor
  · have HH : p.debtC c s j ≤ 10^24*x+100*(B*D^3) := by
      have H₁ := (sight_budget s p.main c.chart.items (precision p.ix p.cap)).2
      change deficit s (p.kObs c s) ≤ _ at H₁
      rw [show c.chart.items.card=0 by simp [c,vacant,classic],Nat.cast_zero,zero_mul,add_zero] at H₁
      unfold debtC; rw [hh]
      have hF₁ : D*p.coinC ≤ 100*(B*D^3) := by
        have H := prescale p
        have hZ : p.coinC = D*(precision p.ix p.cap) := by simp [coinC,rangeIx,D,scaleC]
        rw [hZ]
        change _ ≤ 100*(B*D) at H
        have hv := mul_le_mul_of_nonneg_left H (sq_nonneg D); linarith
      linarith
    have hh₂ : p.slotC c ≤ D+1 := by
      unfold slotC; rw [hh,ite_eq_left (show c.previous=none from rfl)]
      exact mul_le_of_le_one_left (by positivity) (marker_one p).1
    have hh₃ : p.expenses c s j ≤ 10^26* (B*x*D^4) := by
      unfold expenses; rw [hS,show p.deltaC c s=0 from rfl]
      have HX : 0 ≤ B*D^3 := by positivity
      have HL : B*D^3 ≤ B*x*D^4 := by gcongr; all_goals nlinarith
      have HT : D ≤ B*D^3 := (by calc
        D ≤ D^3 := by simpa using pow_le_pow_right₀ HD (show 1 ≤ 3 by omega)
        _ ≤ _ := by nlinarith [pow_nonneg (le_trans (by norm_num) HD) 3])
      have HZ : x ≤ B*x*D^4 := by apply le_trans (b:=B*x) (by nlinarith); exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ HD)
      nlinarith
    have HI : stats t (minted p c) ≤ (1/p.marker)*p.expenses c s j := by
      rw [one_div,← div_eq_inv_mul]
      apply (le_div_iff₀ (p.marker_pos)).mpr
      rw [mul_comm]; exact HT
    apply HI.trans
    have hz := (marker_one p).2
    calc
      _ ≤ (10^14*B^12)*(10^26*(B*x*D^4)) := by
        exact mul_le_mul hz hh₃ (expenses_nonneg p c _ j
          (show p.cardStep c from by simp [cardStep,c,vacant,classic,Chart.size]) hp.ready
          (show soundPrev c from fun s hs => by cases hs) hp.pos) (by positivity)
      _ ≤ _ := by
        have HV := pow_le_pow_right₀ HB (show 13≤14 by omega)
        nlinarith [mul_le_mul_of_nonneg_right HV (show 0 ≤ x*D^4 by positivity),
          show 0 ≤ B^14*x*D^4 by positivity]
  · have H := buildup_total s t f h p.main p.ix c.chart hc hp.pos
    let r := amp p.ix p.main; let m := stats t (fun l => (broadMass l g:ℝ))
    have hr := amp_pos p.ix p.main; change 0 < r at hr
    have Heq (x' : Grid M) :
        buildup p.ix p.main c.chart (t.stream x')=(broadMass (t.stream x') g:ℝ) := by
      unfold buildup; rw [show c.chart.size=0 by simp [c,vacant,classic,Chart.size]]
      simp only [Nat.cast_zero,sub_zero]; rfl
    simp_rw [Heq] at H
    rw [show s.mass/s.norm=_ from hS,one_mul
      ] at H
    have hh : chartDebt s j c.chart p.main ≤ 10^24*x := by
      unfold chartDebt; apply le_trans _ HP
      change flex s p.main (fun _ _ => 1)+_ ≤ _; rw [flex_one]
    change (r/2*(r^2/2048))*m ≤ _ at H
    have hi : 1/B^2 ≤ r := by
      have HE := (strength_bounds p.main (side_pos p.ix) (side_le p.ix)).2.2
      rw [scale_side] at HE
      unfold r amp; rw [scale_side]; unfold B; simpa only [one_div,inv_pow] using HE
    change m ≤ _
    have hT : 4096 * 10^24*x / r^3 ≤ 4096*10^24*x*B^6 := by
      have hB : 0 < B := by positivity
      calc
        _ ≤ 4096*10^24*x/(1/B^2)^3 := by gcongr
        _ = _ := by field_simp
    apply le_trans (le_trans ?_ hT)
    · have H : 0 ≤ x*B^6 := by positivity
      linarith
    apply (le_div_iff₀ (pow_pos hr _)).mpr; nlinarith

end Troupe


end FourierLLogL.Dyadic.Procedure.Paths

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Paths_Encore
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # The uniform output path -/

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section

namespace OAI

namespace FourierLLogL.Dyadic.Procedure.Paths
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Wire Pulse Thread Capture Chart Snapshot
variable {M j J : ℕ} {s q : Scene M} {f : Grid M → ℝ}
open scoped Classical


namespace Troupe

lemma choice_bounds (g : Grade) (l : Path M) :
    let x := chooseCap g l
    x ≤ M+2 ∧ broadMass l g ≤ rangeIx x ∧ scaleC x ≤ 2*((broadMass l g:ℝ)+1) := by
  intro x
  let n := broadMass l g
  have hx : 2^x ≤ 2*(n+1) := (by
    change 2^(Nat.log 2 n+1) ≤ _
    have H := Nat.pow_log_le_add_one 2 n
    rw [pow_add]; omega)
  have H : n ≤ 2^M := by
    apply le_trans (Finset.card_le_univ _) (by rw [ZMod.card])
  refine ⟨?_,(Nat.lt_pow_succ_log_self (show 1 < 2 by norm_num) _).le,?_⟩
  · by_contra! hh
    have HI : 2^(M+2) < 2^x := Nat.pow_lt_pow_right (by omega) hh
    have HF : 0 < 2^M := by positivity
    rw [pow_add] at HI
    norm_num at HI; omega
  · unfold scaleC
    change (2:ℝ)^x ≤ 2*((n:ℝ)+1)
    exact_mod_cast hx

lemma booking :
    ∀ᶠ j : ℕ in atTop,
      ∀ M J : ℕ, ∀ s : Scene M, ∀ f : Grid M → ℝ, ∀ t : Thread M s,
        t.Following j J f → Fit s → entry s →
        (∀ x,f x ≤ exp (height j)) →
        ∀ g : Grade, entitled g s j → ∀ m : ℕ,
          stats t (showScore (stage g m) (vacant M) j) ≤ heartP s g j* scaleC m^4 := by
  filter_upwards [paint_birth,prelude_] with j h₁ h₂ M J s f t h hh he hf g hg m
  apply (h₁ M J _ _ f (stage g m) h hh hg hf _).trans
  let x := scaleC g.i; let y := scaleC m; let L := amount s j; let z := exp (cutBook g s j)
  have hx : 1 ≤ x := scale_one _; have hy : 1 ≤ y := scale_one _
  have hL : 1 ≤ L := (amount_limits _ _).1
  have hz : 1 ≤ z := one_le_exp (cut_nonneg _ _ _)
  have HV := (h₂ M J s f t h hh he hf (stage g m)).1
  change stats t _ ≤ 10^50*x^14*L*y^4 at HV
  change 1+10^30*L^3*z*_ ≤ 10^82*x^14*L^4*z*y^4
  apply le_trans (add_le_add_right (mul_le_mul_of_nonneg_left HV (by positivity : 0 ≤ 10^30*L^3*z)) 1)
  let r : ℝ := x^14*L^4*z*y^4
  have hR : 1 ≤ r := by
    unfold r
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hx) (one_le_pow₀ hL)) hz) (one_le_pow₀ hy)
  nlinarith [show r=x^14*L^4*z*y^4 from rfl]

lemma hush_pos (g : Grade) (j m : ℕ) (l : Path M) :
    0 < hush g j m l := div_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1)
      (show_one _ _ _ _)) (pow_pos (scale_pos _) _)
lemma spill_share (g : Grade) (j : ℕ) (l : Path M) :
    let k := chooseCap g l
    let S := spillScore g j l
    1 ≤ S ∧ showScore (stage g k) (vacant M) j l ≤ S*scaleC k^5 := by
  intro k S
  have ha : ∀ m, 0 ≤ hush g j m l := fun _ => (hush_pos _ _ _ _).le
  constructor
  · exact le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => ha _))
  · apply (div_le_iff₀ (pow_pos (scale_pos k) _)).mp
    change hush g j k l ≤ _
    unfold S spillScore
    have h := (choice_bounds g l).1
    have he : k∈Finset.range (M+3) := Finset.mem_range.mpr (by unfold k; omega)
    exact le_trans (Finset.single_le_sum (f:=fun i => hush g j i l) (fun _ _ => ha _) he) (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1))

lemma spill_bound :
    ∀ᶠ j : ℕ in atTop,
      ∀ M J : ℕ, ∀ s : Scene M, ∀ f : Grid M → ℝ, ∀ t : Thread M s,
        t.Following j J f → Fit s → entry s →
        (∀ x,f x ≤ exp (height j)) →
        ∀ g : Grade, entitled g s j → stats t (spillScore g j) ≤ 4*heartP s g j := by
  filter_upwards [booking] with j hj M J s f t h hh he hf g hg
  let x := heartP s g j
  have HI : 1 ≤ x := by
    unfold x heartP
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (scale_one _))) (one_le_pow₀ (amount_limits _ _).1)) (one_le_exp (cut_nonneg _ _ _))
  have HA (m) : stats t (hush g j m) ≤ x * side m := by
    let B := scaleC m
    have HE := hj M J s f t h hh he hf g hg m
    have hp : 0 < B := scale_pos _
    calc
      _ = stats t (showScore (stage g m) _ j) / B^5 := by
        unfold hush stats B; simp_rw [div_eq_mul_inv,Ex_mul]
      _ ≤ x * B^4 / B^5 := div_le_div_of_nonneg_right HE (pow_nonneg hp.le _)
      _ = x * side m := by rw [scale_side]; unfold B; have := scale_pos m; field_simp
  let R := Finset.range (M+3)
  have H (k : ℕ) : ∑ i∈Finset.range k, side i ≤ 2 := by
    have h₁ := geom_sum_mul_neg ((1:ℝ)/2) k
    unfold side; nlinarith [pow_nonneg (show (0:ℝ) ≤ 1/2 by norm_num) k]
  calc
    _ = 1+∑ i∈R,stats t (hush g j i) := by
      unfold stats spillScore; rw [Ex_add (f:=fun _ => 1),Ex_const,Ex_finset_sum]
    _ ≤ 1+∑ i∈R,x*side i := by apply add_le_add_right; exact Finset.sum_le_sum fun i _ => HA i
    _ ≤ _ := by rw [← Finset.mul_sum]; unfold R; change _ ≤ 4*x; nlinarith [H (M+3)]

lemma stat_jensen (t : Thread M s) (f : Path M→ℝ) (hp : ∀ l, 0 < f l)
    (x : ℝ) (hh : 0 < x) (h : stats t f ≤ x) :
    stats t (fun l => log (f l)) ≤ log x := by
  let P := s.here.dice M
  have HE (l) : log (f l) ≤ log x + (x⁻¹ * f l-1) := by
    have H := log_le_sub_one_of_pos (div_pos (hp l) hh)
    rw [log_div (hp l).ne' hh.ne',div_eq_inv_mul] at H; linarith
  have HC := P.Ex_mono (fun x => HE (t.stream x))
  rw [Ex_add _ (f:=fun _ => _),Ex_sub,Ex_const,Ex_lmul,Ex_const] at HC
  change _ ≤ log x +(x⁻¹*stats t f-1) at HC
  apply HC.trans; nlinarith [inv_pos.2 hh,inv_mul_cancel₀ hh.ne']

lemma paid_levels :
    ∀ᶠ j : ℕ in atTop,
      ∀ M J : ℕ, ∀ s : Scene M, ∀ f : Grid M → ℝ, ∀ t : Thread M s,
        t.Following j J f → Fit s → entry s →
        (∀ x,f x ≤ exp (height j)) →
        ∀ g : Grade, entitled g s j →
          stats t (timex g j) ≤ 10^7*(dBase g s j+cutBook g s j) ∧
          stats t (fun l => (chooseCap g l:ℝ)) ≤ 10^6*dBase g s j := by
  filter_upwards [spill_bound,prelude_] with j h₁ h₂ M J s f t h hh he hf g hg
  let x := amount s j; let y := scaleC g.i; let z := cutBook g s j
  let B := spillScore (M:=M) g j; let Q (l : Path M) := scaleC (chooseCap g l)
  have hx : 1 ≤ x := (amount_limits _ _).1; have hy : 1 ≤ y := scale_one _
  have hz : 0 ≤ z := cut_nonneg _ _ _
  have hH := (h₂ M J s f t h hh he hf (stage g 0)).2
  change stats t (fun l => (broadMass l g:ℝ)) ≤ 10^31*y^6*x at hH
  have he₁ : stats t Q ≤ 10^33*y^6*x := by
    let C (l : Path M) := (broadMass l g:ℝ)
    calc
      _ ≤ stats t (fun l => 2*(C l+1)) := by
        apply Ex_mono; intro i; exact (choice_bounds g (t.stream i)).2.2
      _ = 2*(stats t C+1) := by unfold stats; rw [Ex_lmul,Ex_add,Ex_const]
      _ ≤ _ := by unfold C; nlinarith [one_le_pow₀ hy (n:=6)]
  let T := dBase g s j
  have hi : log y ≤ g.i := by
    unfold y scaleC; rw [log_pow]
    have Hx : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_of_le_one_right (by positivity) Hx
  have HI : 1 ≤ T := by unfold T dBase; linarith [log_nonneg hx,Nat.cast_nonneg (α:=ℝ) g.i]
  have hQ : stats t (fun l => log (Q l)) ≤ 10000*T := by
    apply (stat_jensen t Q (fun _ => scale_pos _) _ (by positivity) he₁).trans
    rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_pow,log_pow]; push_cast
    change _ ≤ 10000*(1+log x+_)
    linarith [log_nonneg hx,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10),Nat.cast_nonneg (α:=ℝ) g.i]
  have HR : stats t (fun l => log (B l)) ≤ z+10000*T := by
    have hh' := h₁ M J s f t h hh he hf g hg
    change stats t B ≤ 4*(10^82*y^14*x^4*exp z) at hh'
    apply (stat_jensen t B (fun l => lt_of_lt_of_le (by norm_num : (0:ℝ)<1) (spill_share g j l).1)
      _ (by positivity) hh').trans
    rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_pow,log_pow,log_pow,log_exp]; push_cast
    change _ ≤ z+10000*(1+log x+_)
    linarith [log_nonneg hx,Nat.cast_nonneg (α:=ℝ) g.i, log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4),log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10)]
  constructor
  · change stats t (fun l => 2*(log (B l)+5*log (Q l))) ≤ 10^7*(T+z)
    unfold stats at *; rw [Ex_lmul,Ex_add,Ex_lmul]; linarith
  have HB (l : Path M) : (chooseCap g l:ℝ) ≤ 2*log (Q l) := by
    unfold Q scaleC; rw [log_pow]
    nlinarith [log_two_gt_d9,Nat.cast_nonneg (α:=ℝ) (chooseCap g l)]
  apply le_trans (b:=stats t (fun l => 2*log (Q l))) (Ex_mono _ (fun i => HB (t.stream i)))
  unfold stats at *; rw [Ex_lmul]; change _ ≤ 10^6*T; linarith

end Troupe


end FourierLLogL.Dyadic.Procedure.Paths

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Assembly_Rail
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # The uniform output path -/

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section

namespace OAI

namespace FourierLLogL.Dyadic.Procedure.Paths
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Wire Pulse Thread Capture Chart Snapshot
variable {M j J : ℕ} {s q : Scene M} {f : Grid M → ℝ}
open scoped Classical


namespace Troupe

lemma blend (l : Path M) {E : Type*} [AddCommMonoid E] (f g : Beat M → E) :
    subtotal (fun b => f b+g b) l = subtotal f l + subtotal g l := by
  induction l with
  | nil => change 0=0+(0:E); simp
  | cons b l ih => simp only [subtotal_cons,ih]; ac_rfl
lemma subtR (l : Path M) (f : Beat M → ℝ) (c : ℝ) :
    subtotal (fun b => c*f b) l=c*subtotal f l := by
  induction l with
  | nil => change 0=c*0; simp
  | cons b l ih => rw [subtotal_cons,subtotal_cons,ih,mul_add]

end Troupe


end FourierLLogL.Dyadic.Procedure.Paths

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Assembly_Duration
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # The uniform output path -/

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section

namespace OAI

namespace FourierLLogL.Dyadic.Procedure.Paths
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Wire Pulse Thread Capture Chart Snapshot
variable {M j J : ℕ} {s q : Scene M} {f : Grid M → ℝ}
open scoped Classical


namespace Troupe
open Plot Run Streak Beam

lemma rate_easy (i) : 0 < depthRate i ∧ depthRate i ≤ 1 ∧ (depthRate i)^2=side i :=
    thick_rate (M:=0) (rose (tagM i) 0)

end Troupe


end FourierLLogL.Dyadic.Procedure.Paths

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Assembly_Tokens
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # The uniform output path -/

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section

namespace OAI

namespace FourierLLogL.Dyadic.Procedure.Paths
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Wire Pulse Thread Capture Chart Snapshot
variable {M j J : ℕ} {s q : Scene M} {f : Grid M → ℝ}
open scoped Classical


namespace Troupe
open Run Streak

lemma side_ant (i j : ℕ) (h : i ≤ j) : side j ≤ side i :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) h

lemma cross_subtotal (l : Path M) (s : Finset ℕ) (f : Beat M → ℕ → ℝ) :
    subtotal (fun b => ∑ i∈s,f b i) l=∑ i∈s,subtotal (fun b => f b i) l := by
  induction l with
  | nil => simp only [subtotal_nil,Finset.sum_const_zero]
  | cons b l ih =>
    rw [subtotal_cons,ih]; simp_rw [subtotal_cons,Finset.sum_add_distrib]

end Troupe


end FourierLLogL.Dyadic.Procedure.Paths

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Assembly_Festival
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # The uniform output path -/

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section

namespace OAI

namespace FourierLLogL.Dyadic.Procedure.Paths
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Wire Pulse Thread Capture Chart Snapshot
variable {M j J : ℕ} {s q : Scene M} {f : Grid M → ℝ}
open scoped Classical


namespace Troupe

lemma start_ico (t n : ℕ) (h : n < t) (f : ℕ → ℝ) :
    ∑ i∈Finset.Ico n t,f i = f n+∑ i∈Finset.Ico (n+1) t,f i := by
  have he : Finset.Ico n t=insert n (Finset.Ico (n+1) t) := by
    ext i; simp only [Finset.mem_insert, Finset.mem_Ico]; omega
  rw [he, Finset.sum_insert (by simp)]

end Troupe


end FourierLLogL.Dyadic.Procedure.Paths

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Assembly_Series
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # The uniform output path -/

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section

namespace OAI

namespace FourierLLogL.Dyadic.Procedure.Paths
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Wire Pulse Thread Capture Chart Snapshot
variable {M j J : ℕ} {s q : Scene M} {f : Grid M → ℝ}
open scoped Classical


namespace Troupe
open Plot

lemma decayed (n : ℕ) : depthRate (n+1) ≤ 3/4*depthRate n := by
  let x := depthRate (n+1); let y := depthRate n
  have h := rate_easy (n+1); have hv := rate_easy n
  obtain ⟨ha,hb,hc⟩ := h
  rw [side_succ] at hc
  nlinarith

lemma weight_decay (x : ℝ) (hx : 0 ≤ x) (n m : ℕ) (h : n ≤ m) :
    ∑ i∈Finset.Ico n m, depthRate i*(x+1+i) ≤ 10*depthRate n*(x+10+n) := by
  suffices hh : ∀ k n : ℕ, n+k=m →
      ∑ i∈Finset.Ico n m, depthRate i*(x+1+i) ≤ 10*depthRate n*(x+10+n) from hh (m-n) n (by omega)
  intro k; induction k with
  | zero =>
    intro n he; simp only [Nat.add_zero] at he
    rw [he]; simp only [Finset.Ico_self,Finset.sum_empty]
    have := (rate_easy m).1; positivity
  | succ k ih =>
    intro n he
    rw [start_ico _ n (by omega)]
    apply le_trans (add_le_add_right (ih (n+1) (by omega)) (depthRate n*(x+1+n)))
    push_cast
    have H := decayed n; have hp := (rate_easy n).1
    nlinarith [Nat.cast_nonneg (α:=ℝ) n]

lemma waiting_fee {g : Grade} {t : Thread M s} {j : ℕ}
    (h : stats t (fun l => (chooseCap g l:ℝ)) ≤ 10^6*dBase g s j) :
    stats t (fun l => (billWait g j l:ℝ)) ≤ 10^10*(dBase g s j+Thermal.H j) := by
  let U := s.here.dice M; let f (x : Grid M) := (↑(chooseCap g (t.stream x)):ℝ)
  have HE : stats t (fun l => (billWait g j l:ℝ)) =
      1000*(1+U.Ex f+g.i+(ell j:ℝ)) := by
    unfold stats billWait latency
    push_cast
    simp_rw [heroPlot,stage]
    rw [Ex_lmul,Ex_add,Ex_add,Ex_add (f:=fun _ => 1)]
    simp only [Ex_const]
    rfl
  rw [HE]
  change U.Ex f ≤ _ at h
  have Hi : (ell j:ℝ) ≤ Thermal.H j := by unfold Thermal.H; exact_mod_cast ell_le_h j
  have H := log_nonneg (amount_limits s j).1
  unfold dBase at *; linarith [H_pos j,Nat.cast_nonneg (α:=ℝ) g.i]

lemma size_stat {t : Thread M s} (h : t.Following j J f) (hh : Fit s) (hv : entry s) :
    stats t fullKills ≤ 1 :=
  le_trans (deaths t h hh.pos) (entry_share hh hv).le

lemma rooms_fee :
    ∀ᶠ j : ℕ in atTop, ∀ M J : ℕ, ∀ s : Scene M, ∀ f : Grid M → ℝ, ∀ t : Thread M s,
      t.Following j J f → Fit s → entry s →
        (∀ x, f x ≤ exp (height j)) →
       ∀ c : Bool, stats t (rooms c j) ≤ 1 + 10^30*depthRate (lowI j c)*amount s j := by
  filter_upwards [paid_levels,hpoly 20 1] with j hj hv M J s f t h hh hx hf c
  let n := lowI j c; let m := highI j M c
  let A := amount s j
  have hP : 1 ≤ A ∧ height j ≤ A := amount_limits _ _
  have hz : 20*Thermal.H j ≤ height j := by rw [pow_one] at hv; exact hv
  have H (i : ℕ) : stats t (miniStage j i) ≤ 10^20*depthRate i*(A+1+i) := by
    let g := tagL i; let a := depthRate i
    let H := dBase g s j
    have hi := hj M J s f t h hh hx hf g (fun x => Bool.noConfusion x)
    obtain ⟨h₁,h₂⟩ := hi
    have HC : H ≤ 2*(A+1+i) := by
      change 1+log A+(i:ℝ) ≤ _
      linarith [Real.log_le_sub_one_of_pos (by linarith : 0<A),Nat.cast_nonneg (α:=ℝ) i]
    have HT : cutBook g s j ≤ 1000*(A+1+i) := by
      unfold g cutBook tagL scLimit
      simp only [↓reduceIte,Bool.false_eq_true]
      unfold A amount; linarith
    have HE : stats t (timex g j) ≤ 10^11*(A+1+i) := by
      change stats t _ ≤ _*(H+_) at h₁
      linarith [Nat.cast_nonneg (α:=ℝ) i]
    have HR := waiting_fee h₂
    change stats t _ ≤ 10^10*(H+_) at HR
    let f (l : Path M) := ((billWait g j l):ℝ)
    have HJ : stats t f ≤ 10^11*(A+1+i) := by
      apply HR.trans
      linarith [Nat.cast_nonneg (α:=ℝ) i]
    have hE : stats t (miniStage j i) =
        20000*(a*(1+stats t fullKills+stats t (timex g j)))+(4*side i)*stats t f := by
      change stats t (fun L => 20000*(a*(1+_+_)) +4*side i * _) = _
      unfold stats
      rw [Ex_add _ (f:=fun l => _),Ex_lmul,Ex_lmul,Ex_lmul,Ex_add,Ex_add (f:=fun l=>1),Ex_const]
    rw [hE]
    have ha : 0 < a ∧ a ≤ 1 ∧ a^2=side i := rate_easy _
    have HA : side i ≤ a := by nlinarith
    have hv := size_stat h hh hx
    have HL : side i * stats t f ≤ a*(10^11*(A+1+i)) :=
      (mul_le_mul_of_nonneg_left HJ (side_pos i).le).trans
        (mul_le_mul_of_nonneg_right HA (by have hh := le_trans (by norm_num : (0:ℝ)≤1) hP.1; positivity))
    change _ ≤ 10^20*a*_
    nlinarith [mul_le_mul_of_nonneg_left HE ha.1.le,Nat.cast_nonneg (α:=ℝ) i,
      mul_nonneg ha.1.le (Nat.cast_nonneg (α:=ℝ) i)]
  have Hn : (n:ℝ) ≤ 19*Thermal.H j := by
    unfold n lowI
    split
    · exact (main_bounds j (Nat.le_add_right _ 3)).2.1
    · simp only [Nat.cast_zero]; have := H_pos j; positivity
  calc
    _ = 1+∑ i∈Finset.Ico n m, stats t (miniStage j i) := by
      unfold stats rooms; rw [Ex_add (f:=fun _ => 1),Ex_const,Ex_finset_sum]
      rfl
    _ ≤ 1+∑ i∈Finset.Ico n m, (10^20*depthRate i*(A+1+i)) :=
      add_le_add_right (Finset.sum_le_sum (fun i _ => H i)) _
    _ ≤ _ := by
      simp_rw [mul_assoc (a:=(10:ℝ)^20) (b:=depthRate _),
        ← Finset.mul_sum]
      have HC := weight_decay A (by linarith) n m (by unfold m highI n; omega)
      have H : A+10+n ≤ 1000*A := by linarith
      change _ ≤ 1+10^30*depthRate n*A
      nlinarith [mul_le_mul_of_nonneg_left H (rate_easy n).1.le,show
        0 ≤ depthRate n*A by apply mul_nonneg (rate_easy n).1.le; linarith]

lemma depth_at_main (j : ℕ) : depthRate (mainIx j) = 1/(Thermal.H j)^8 := by
  unfold depthRate; rw [bottom_level]
  rw [show 1/Thermal.H j^16=(1/Thermal.H j^8)^2 by ring]; rw [Real.sqrt_sq (by positivity)]

lemma palaces_fee :
    ∀ᶠ j : ℕ in atTop, ∀ M J : ℕ, ∀ s : Scene M, ∀ f : Grid M → ℝ, ∀ t : Thread M s,
      t.Following j J f → Fit s → entry s →
        s.live=true → exp (-height j) ≤ s.norm →
        (∀ x, f x ≤ exp (height j)) →
       stats t (palaces j) ≤ 10^120*height j/Thermal.H j := by
  filter_upwards [paid_levels,hpoly_mix 1 11 1,eventually_ge_atTop 1] with j hj hT Hj
    M J s f t h hh hx he hhx hf
  let d := height j; let v := Thermal.H j; let k := mainIx j+1
  have hd : 1 ≤ d := one_le_pow₀ (by norm_num)
  have hV : 1 ≤ v := H_ge j
  have hv : 0 < v := by linarith
  have hk : (k:ℝ) ≤ 20*v := by
    unfold k; push_cast
    linarith [(main_bounds j (Nat.le_add_right (mainIx j) 3)).2.1,show Thermal.H j=v from rfl]
  let A := amount s j
  have hl : A ≤ 4*d := by
    have H := log_le_log (exp_pos _) hhx
    rw [log_exp] at H
    change d+max _ 0 + 2 ≤ _
    have he' : max (-log s.norm) 0 ≤ d := max_le (by unfold d; linarith) (by linarith)
    linarith
  let m := (j:ℝ)
  have hm : 1 ≤ m := by unfold m; exact_mod_cast Hj
  have HP : v^11*m ≤ d := by simpa only [pow_one,one_mul] using hT
  have hA : log A ≤ 4+m := by
    have Hx : 1 ≤ A := (amount_limits _ _).1
    apply (log_le_log (show 0 < A by linarith) hl).trans
    unfold d; rw [log_mul (by positivity) (d_pos j).ne',height, log_pow]
    unfold m
    have hU : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    nlinarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4),Nat.cast_nonneg (α:=ℝ) j]
  have hP (i : ℕ) (hK : i < k) := hj M J s f t h hh hx hf (tagM i) (fun _ =>
    ⟨(by change i ≤ mainIx j; unfold k at hK; omega),he⟩)
  have HR (i : ℕ) (hi : i<k) :
      stats t (fun l => (billWait (tagM i) j l:ℝ)) ≤ 10^12*(v+m) := by
    apply (waiting_fee (hP i hi).2).trans
    change (10:ℝ)^10*(1+log A+(i:ℝ)+v) ≤ _
    have HH : (i:ℝ) ≤ k := Nat.cast_le.mpr hi.le
    linarith
  have HX : m ≤ d/v := (le_div_iff₀ hv).mpr (by
    have HL : v ≤ v^11 := by simpa using pow_le_pow_right₀ hV (by omega : 1 ≤ 11)
    nlinarith)
  have HU (i : ℕ) (hi : i<k) :
      stats t (timex (tagM i) j) ≤ 10^35*(d/v)*(1+(i:ℝ)) := by
    apply (hP i hi).1.trans
    let y := (i:ℝ); let W := codeWeight capA
    have HH : 1 ≤ W ∧ W ≤ 10^25 := by unfold W codeWeight capA reserve; norm_num
    have HE : cutBook (tagM i) s j = W*(d/v)*(2+y) := by
      unfold cutBook _root_.OAI.FourierLLogL.Dyadic.Thermal.kappa
      simp only [tagM,↓reduceIte]
      push_cast; unfold W d v y; ring
    rw [HE]
    change _ *(1+log A+y+W*(d/v)*(2+y)) ≤ _*(d/v)*(1+y)
    have hY : 0 ≤ y := by unfold y; positivity
    nlinarith [show W*(d/v)*(2+y) ≤ 10^25*((d/v)*(2+y)) by
      rw [mul_assoc]; gcongr; linarith, mul_le_mul_of_nonneg_right HX hY]
  have hcost (i : ℕ) (hi : i < k) :
      stats t (nakedStage i j) ≤
        2*v^8 + 10^12*(v+m) + 10^35*(d/v)*(depthRate i * (1+(i:ℝ))) := by
    let a := depthRate i
    have ha := (rate_easy i).1
    have HE : stats t (nakedStage i j) =
        (1+stats t fullKills)/a+a*stats t (timex (tagM i) j)+
          stats t (fun L => (↑(billWait (tagM (i-1)) j L):ℝ)) := by
      unfold stats nakedStage
      simp_rw [Ex_add,Ex_lmul,div_eq_mul_inv,Ex_mul,
        Ex_add (f:=fun _ => 1),Ex_const]
      rfl
    have hb : 1/a ≤ v^8 := by
      have hn : i ≤ mainIx j := by unfold k at hi; omega
      have HH : depthRate (mainIx j) ≤ a := sqrt_le_sqrt (side_ant _ _ hn)
      rw [depth_at_main] at HH
      apply (div_le_iff₀ ha).mpr
      have H' := (div_le_iff₀ (show 0 < v^8 by positivity)).mp HH
      linarith
    rw [HE]
    have HH : (1+stats t fullKills)/a ≤ 2/a := div_le_div_of_nonneg_right (by linarith [size_stat h hh hx]) ha.le
    have ht := HR (i-1) (by omega)
    unfold a at *; linarith [mul_le_mul_of_nonneg_left (HU i hi) ha.le,show
      (2:ℝ)/depthRate i=2*(1/depthRate i) by ring]
  let F (i) := depthRate i*(1+(i:ℝ))
  let V := 2*v^8+10^12*(v+m); let S := 10^35*(d/v)
  have HS : 0 ≤ S := by unfold S; positivity
  let R := Finset.Ico 0 k
  have HI : ∑ i∈R,stats t (nakedStage i j) ≤ k*V+100*S := by
    have H : ∑ i∈R,F i ≤ 100 := by
      have HI := weight_decay 0 le_rfl 0 k (by omega)
      unfold F R
      norm_num [depthRate,side] at HI ⊢; exact HI
    calc
      _ ≤ ∑ i∈R,(V+S*F i) := Finset.sum_le_sum fun i hi => hcost i (Finset.mem_Ico.mp hi).2
      _ ≤ _ := by
        unfold R; rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Nat.card_Ico,nsmul_eq_mul,Nat.sub_zero]
        unfold R at H; nlinarith
  have hΦ : (v:ℝ)^10 *m ≤ d/v := (le_div_iff₀ hv).mpr (by apply le_trans _ HP; exact le_of_eq (by ring))
  have HQ : k*V ≤ 10^16*(d/v) := by
    have he' : v^9 ≤ v^10*m := le_trans (pow_le_pow_right₀ hV (by omega))
      (le_mul_of_one_le_right (by positivity) hm)
    have ht' : v^2 ≤ v^9 := pow_le_pow_right₀ hV (by omega)
    have hh' : v*m ≤ v^10*m := mul_le_mul_of_nonneg_right
      (by simpa using pow_le_pow_right₀ hV (by omega : 1 ≤ 10)) (by linarith)
    have hv' : 0 ≤ V := by unfold V; positivity
    apply (mul_le_mul_of_nonneg_right hk hv').trans
    unfold V; nlinarith
  have H₁ : stats t (fun l => (billWait (tagM (mainIx j)) j l:ℝ)) ≤ 10^14*(d/v) := by
    apply (HR (mainIx j) (by unfold k; omega)).trans
    have HH : v ≤ d/v := le_trans (by
      have HE : v ≤ v^10 := by simpa using pow_le_pow_right₀ hV (by omega : 1 ≤ 10)
      exact le_trans HE (le_mul_of_one_le_right (by positivity) hm)) hΦ
    linarith
  have HHH : stats t (palaces j) =
      4*stats t (fun l => (billWait (tagM (mainIx j)) j l:ℝ))+
      10^20*∑ i∈R,stats t (nakedStage i j) := by
    unfold stats palaces; rw [Ex_add _ (f:=fun _ => _),Ex_lmul,Ex_lmul,Ex_finset_sum]
  rw [HHH]
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left H₁ (by norm_num)) (mul_le_mul_of_nonneg_left HI (by norm_num)))
  change _ ≤10^120*d/v
  unfold S at *; nlinarith [show 10^120*d/v=10^120*(d/v) by ring]

end Troupe


end FourierLLogL.Dyadic.Procedure.Paths

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Assembly_Receipt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # The uniform output path -/

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section

namespace OAI

namespace FourierLLogL.Dyadic.Procedure.Paths
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Wire Pulse Thread Capture Chart Snapshot
variable {M j J : ℕ} {s q : Scene M} {f : Grid M → ℝ}
open scoped Classical


namespace Troupe
open Run Streak

private lemma chamber_fee (c j) (L : Path M) :
    tokenCost j c L + crumb (lowI j c) (highI j M c) j L =
      rooms c j L+512*subtotal (fun b => mutedR b.post j c) L+
        (if c then 4*(subtotal (special j) L+(billWait (tagM (mainIx j)) j L:ℝ)) else 0) := by
  unfold tokenCost crumb rooms miniStage playsL
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  ring

lemma receipt_main (j : ℕ) (L : Path M) :
    souvenir true j L=rooms true j L+palaces j L + subtotal (fun b => stamp b.post j) L := by
  simp only [souvenir,chamber_fee]
  simp only [↓reduceIte]
  unfold palaces stamp stampAux bigCrumb
  simp_rw [blend _ (f:=fun _ => _) (g:=fun _ => _),subtR]
  let m := Finset.Ico 0 (mainIx j+1)
  let F (b : Beat M) (i : ℕ) := parody b.post i / depthRate i
  have H (i : ℕ) : mainSticker i j L = nakedStage i j L + subtotal (fun b => F b i) L := by
    unfold F mainSticker nakedStage mainRatio parody flagged
    simp_rw [div_eq_mul_inv,mul_comm _ (depthRate i)⁻¹,subtR]
    ring
  simp_rw [H,Finset.sum_add_distrib]
  have HH := cross_subtotal L m F
  unfold F m at HH
  rw [blend L (fun b => fax b.post),HH]; unfold F
  rw [show subtotal (fun b => fax b.post) L=fullFax L from rfl]

  have HV : special j = fun b : Beat M => parody b.post (mainIx j+1) := rfl
  rw [HV]

  linarith
lemma receipt_static (j : ℕ) (L : Path M) :
    souvenir false j L=rooms false j L+512*subtotal (fun b => mutedR b.post j false) L := by
  simp only [souvenir,chamber_fee] <;> simp

lemma receipt_paid :
    ∀ᶠ j : ℕ in atTop, ∀ M J : ℕ, ∀ s : Scene M, ∀ t : Thread M s, ∀ f : Grid M → ℝ,
      t.Following j J f → Fit s → entry s →
      (s.live=true → exp (-height j) ≤ s.norm) →
      (∀ x, f x ≤ exp (height j)) →
      stats t (souvenir s.live j) ≤ gateTax s j +
        (if s.live then stats t (subtotal (fun b => stamp b.post j)) else 0) := by
  filter_upwards [rooms_fee,palaces_fee,segment_cost,hpoly 1 1] with j hr hp hv hT
    M J s t f h hh hx he hf
  let d := height j
  let k := amount s j; let v := Thermal.H j
  have hV : 1 ≤ v := H_ge _
  have hk : 1 ≤ k := (amount_limits _ _).1
  have hd : 1 ≤ d := one_le_pow₀ (by norm_num)
  have HG := stats_plus t
  have HS := hr M J s f t h hh hx hf
  unfold gateTax
  split
  · rename_i hE
    have Ht := HS true
    have HH := hp M J s f t h hh hx hE (he hE) hf
    have hK : k ≤ 4*d := by
      have H := log_le_log (exp_pos _) (he hE)
      rw [log_exp] at H
      change d+max _ 0+2 ≤ _
      have he' : max (-log s.norm) 0 ≤ d := max_le (by unfold d; linarith) (by linarith)
      linarith
    rw [hE]
    rw [show souvenir (M:=M) true j=
      fun L => rooms true j L+palaces j L+subtotal (fun b => stamp b.post j) L from funext (receipt_main _)]
    rw [HG (f:=fun L => _),HG (f:=fun L => _)]
    have heq : lowI j true=mainIx j := rfl
    rw [heq,depth_at_main] at Ht
    have hi : 0 < v := H_pos j
    have HE : 1/v^8 ≤ 1/v := one_div_le_one_div_of_le hi
      (by simpa using pow_le_pow_right₀ hV (by omega : 1 ≤ 8))
    have HT : 1+10^30*(1/v^8)*k ≤ 10^31*(d/v) := by
      have hΦ : 1 ≤ d/v := (one_le_div hi).mpr (by simpa using hT)
      have hh := mul_le_mul HE hK (by positivity) (by positivity)
      rw [show 1/v*(4*d)=4*(d/v) by ring] at hh; nlinarith
    change stats t _ ≤ 1+10^30*(1/v^8)*k at Ht
    unfold v d at *
    nlinarith [show 0 ≤ height j/Thermal.H j by have := H_pos j; have := d_pos j; positivity,
      show 10^140*height j/Thermal.H j=10^140*(height j/Thermal.H j) by ring,
      show 10^120*height j/Thermal.H j=10^120*(height j/Thermal.H j) by ring]
  · rename_i hE
    have Ht := HS false
    rw [show lowI j false=0 from rfl,show depthRate 0=1 by simp [depthRate,side]] at Ht
    have HM := hv M J s f t h hf (show 0 < s.mass from hx ▸ hh.pos) hh.pos (fun q => priciest q j false) false
    rw [show s.mass/s.norm=1 from entry_share hh hx, one_mul] at HM
    rw [show s.live=false from Bool.eq_false_iff.mpr hE]
    simp only [add_zero]
    rw [show souvenir (M:=M) false j =
      fun L => rooms false j L+512* subtotal (fun b => mutedR b.post j false) L from funext (receipt_static _)]
    change stats t _ ≤ _*k
    rw [HG]
    have HE : stats t (fun L => 512*subtotal (fun b => mutedR b.post j false) L) =
        512* t.fee (fun b => mutedR b.post j false) :=
      Ex_lmul (s.here.dice M) _ 512
    rw [HE]
    change _≤ 1+_*_*k at Ht
    have hp : height j ≤ k := (amount_limits _ _).2
    have hh0 : -log s.mass ≤ k := by unfold entry at hx; rw [← hx]; unfold k amount; linarith [le_max_left (-log s.norm) 0,d_pos j]
    unfold mutedR; linarith

/-- pointwise price comparison for expected flags. -/
lemma parody_fee (s : Scene M) (j : ℕ) (i : ℕ) (h : i ≤ mainIx j+1) :
    parody s i ≤ 10^6*Thermal.H j^32*surcharge s true (i-1) := by
  have hE : 0 < Thermal.H j := H_pos _
  by_cases he : (rose (tagM i) (0:Grid M)).rogue s
  · have hx := he.1
    have hp : 0 < i := hx
    have HH := he.2
    have HC := (bottom_level j)
    have HT : side (mainIx j) ≤ side (i-1) :=
      side_ant _ _ (by omega)
    rw [HC] at HT
    change hazard s true (i-1) at HH
    rw [show parody s i=1 from ite_eq_left he,surcharge,ite_eq_left HH]
    change side (i-1)^2/128 ≤ _ at HH
    let v := Thermal.H j
    have Hb : 1/v^32/128 ≤ edgeW s (i-1) := by
      have Hi : 0 ≤ 1/(Thermal.H j)^16 := by positivity
      apply le_trans _ HH
      have HT := div_le_div_of_nonneg_right (pow_le_pow_left₀ Hi HT 2) (by norm_num : (0:ℝ)≤128)
      rw [show (1/Thermal.H j^16)^2=1/v^32 by unfold v; ring] at HT; exact HT
    have hx' : 0 < v^32 := pow_pos hE _
    change 1 ≤ 10^6*v^32*_
    nlinarith [mul_le_mul_of_nonneg_left Hb hx'.le,
      show v^32*(1/v^32/128)=1/128 by have Hx : 0 < v := hE; field_simp]
  · rw [show parody s i=0 from ite_eq_right he]
    exact mul_nonneg (by positivity) (surcharge_nonneg _ _ _)

lemma depth_rate_fee (i j : ℕ) (h : i ≤ mainIx j) :
    1/depthRate i ≤ Thermal.H j^8 := by
  have H : depthRate (mainIx j) ≤ depthRate i := sqrt_le_sqrt (side_ant i _ h)
  rw [depth_at_main] at H
  apply (div_le_iff₀ (rate_easy _).1).mpr
  have HE := (div_le_iff₀ (show 0 < Thermal.H j^8 by have := H_pos j; positivity)).mp H
  linarith

end Troupe


end FourierLLogL.Dyadic.Procedure.Paths

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Assembly_Gross
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # The uniform output path -/

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section

namespace OAI

namespace FourierLLogL.Dyadic.Procedure.Paths
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Wire Pulse Thread Capture Chart Snapshot
variable {M j J : ℕ} {s q : Scene M} {f : Grid M → ℝ}
open scoped Classical


namespace CastShow
open Troupe

lemma fit_ticket {s : Scene M} {t : Play j M s.reset} (h : (Play.ticket s t).Follows J f) :
    Fit s.reset ∧ entry s.reset ∧ (s.live=true → exp (-height j) ≤ s.reset.norm) := by
  obtain ⟨ha,hb,hc,hd,he⟩ := h
  have hh := hb.2.2
  refine ⟨⟨⟨ha.within,ha.positive⟩,hh,?_⟩,rfl, fun H => le_of_not_gt (fun h => hc ⟨H,Or.inr h⟩)⟩
  change s.mass/s.mass ≤ 4; rw [div_self hh.ne']; norm_num

lemma dueEmpty {s : Scene M} {t : Play j M s} (h : project t=blank s) : overdue t=0 := by
  unfold overdue; rw [h]
  split; simp only [stats_nil,subtotal_nil,mul_zero]; rfl
lemma due_restart {s : Scene M} {t : Play j M s} (h : s.norm=0) : overdue t=0 := by simp [overdue,h]

lemma cost_jump (s : Scene M) (l : Play j M (s.smaller false)) (r : Play j M (s.smaller true))
    (h : (Play.jump s l r).Follows J f) :
    let a := s.norm*(if s.live then stamp s j else 0)
    yieldA (Play.jump s l r) + overdue (Play.jump s l r) =
      ((yieldA l+overdue l)+(yieldA r+overdue r))/2+a :=
by
  intro a
  let t := Play.jump s l r

  let k (b : Bool) : Thread M (s.smaller b) := match b with | false => project l | true => project r
  have HG : Following j J f (ran s s k) := projected _ h
  obtain ⟨ha,hb,hc,hd,he⟩ := h
  let v (b : Thread.Beat M) := stamp b.post j
  let U (q : Scene M) := q.here.dice M
  have hM : s.here.lev < M := (Play.first hd).within.2
  have HH : yieldA t=(yieldA l+yieldA r)/2 := by
    unfold yieldA
    rw [dice_child s.here ha.within.1 hM]
    have H (b : Bool) (x : Grid M) (hx : 0 < (U (s.smaller b)) x) :
        (step s).bit x=b := step_dice_child s.here ha.within.1 hM b hx
    have HE : (U (s.smaller false)).Ex (fun x => annual x t)=yieldA l := by
      apply Ex_congr_mem; intro x hx; unfold t; rw [annual,H false x hx]; rfl
    have HF : (U (s.smaller true)).Ex (fun x => annual x t)=yieldA r := by
      apply Ex_congr_mem; intro x hx; unfold t; rw [annual,H true x hx]; rfl
    change ((U (s.smaller false)).Ex (fun x => annual x t) + (U (s.smaller true)).Ex (fun x => annual x t))/2=(yieldA l+yieldA r)/2
    rw [HE,HF]
  have HF : (project t).fee v=stamp s j+((project l).fee v+(project r).fee v)/2 := by
    change (ran s s k).fee v=_
    rw [Thread.fee_ran k HG,fair_av]
    change (stamp s j+_+(stamp s j+_))/2=_
    unfold k; ring
  change yieldA t+_ = _
  rw [HH]
  unfold a overdue
  change (yieldA l+yieldA r)/2 +(if s.live=true then s.norm*(project t).fee v else 0) =
    ((yieldA l+(if s.live=true then s.norm*(project l).fee v else 0))+
      (yieldA r+(if s.live=true then s.norm*(project r).fee v else 0)))/2+
        s.norm*(if s.live then _ else 0)
  rw [HF]; split <;> ring

lemma cost_attempt (s : Scene M) (u : Update j M s.here)
    (l : Play j M (s.lose u)) (r : Play j M (s.win u)) :
    yieldA (Play.attempt s u l r)+overdue (Play.attempt s u l r) =
      yieldA l+overdue l+(yieldA r+overdue r) := by
  rw [due_restart (s:=s.win u) rfl]
  have h₁ : yieldA (Play.attempt s u l r)=yieldA l+yieldA r :=
    Ex_add (s.here.dice M) _ _
  have h₂ : overdue (Play.attempt s u l r)=overdue l := by
    unfold overdue; rw [project]
    cases project l <;> rfl
  rw [h₁,h₂]; ring

lemma cost_overall :
    ∀ᶠ j : ℕ in atTop, ∀ M J : ℕ, ∀ f : Grid M → ℝ, ∀ s : Scene M,
      ∀ t : Play j M s, t.Follows J f → (∀ x, f x ≤ exp (height j)) →
        yieldA t+overdue t ≤ s.mass*netGross t := by
  filter_upwards [receipt_paid] with j hj M J f s t h hf
  induction t with
  | rest s =>
    rw [netGross,trace,flat_finish,dueEmpty rfl]
    simp_rw [yieldA,annual,Ex_const] <;> simp
  | ticket s t ih =>
    let v := s.reset
    have hs := fit_ticket h
    obtain ⟨ha,hb,hc,hd,he⟩ := h
    have HE := hj M J v (project t) f (projected _ he) hs.1 hs.2.1 hs.2.2 hf
    have HA : yieldA (Play.ticket s t)=
        v.norm*stats (project t) (souvenir v.live j)+yieldA t := by
      unfold yieldA
      simp_rw [annual,jackpot]; rw [Ex_add,Ex_lmul]
      rfl
    rw [HA, netGross, trace, flat_push,dueEmpty rfl,add_zero]
    let x := stats (project t) (souvenir v.live j)
    change v.norm*x+_ ≤ s.mass*(gateTax s.reset j+netGross t)
    let a : ℝ := if v.live then stats (project t) (subtotal (fun b => stamp b.post j)) else 0
    change x ≤ gateTax v j+a at HE
    have Hi := ih he
    rw [show overdue t = s.mass*a by unfold overdue a v; split <;> first|rfl|simp] at Hi
    change yieldA t+s.mass*a ≤ s.mass*_ at Hi
    change s.mass*x+_ ≤ s.mass*(gateTax v j+_)
    nlinarith [hb.2.2]
  | freeze s t ih =>
    rw [dueEmpty rfl,netGross,trace]
    rw [ite_eq_left rfl,flat_push]
    have HH := ih h.2.2.2
    rw [due_restart (s:=s.out) rfl] at HH
    change yieldA t+0 ≤ s.mass*(0+netGross t)
    rw [zero_add]; exact HH
  | jump s l r il ir =>
    let t := Play.jump s l r
    rw [cost_jump _ _ _ h]
    have H₁ := traced t true h
    unfold netGross; rw [trace,flat_fork _ _ H₁]
    obtain ⟨ha,hb,hc,hd,he⟩ := h
    let g (b : Bool) := if b then netGross r else netGross l

    let v : Bool → ℝ := fun b => match b with
      | false => netGross l
      | true => netGross r
    let w : ∀ b, Road j M (s.smaller b) := fun b => match b with
      | false => trace true l
      | true => trace true r
    let P := (step s).probs
    let m := s.mass; let x := s.norm*(if s.live then stamp s j else 0)
    have HV (b : Bool) : (w b).flatFee billOf = v b := by cases b <;> rfl
    have heq : P.Ex (fun b : Bool => normStamp s j+(w b).flatFee billOf) = normStamp s j+P.Ex v := by
      simp_rw [HV,Ex_add _ (f:=fun _ => _),Ex_const]
    change _ + x ≤ s.mass*P.Ex (fun b => normStamp s j+(w b).flatFee billOf)
    rw [heq,mul_add]
    have hM : s.here.lev < M := (Play.first hd).within.2
    have hi := output_split s ha.within.1 hM ha.positive hb.1.2.2 v
    have hm := hb.1.2.2
    rw [show s.mass*normStamp s j=x by unfold x normStamp; split; field_simp; simp]
    change s.mass*P.Ex v=_ at hi
    rw [hi,fair_av]
    have HI : (fun b => (s.smaller b).mass*v b) false = (s.smaller false).mass*netGross l := rfl
    change _/2+x ≤ x+ ((s.smaller false).mass*netGross l+(s.smaller true).mass*netGross r)/2
    linarith [il hd,ir he]
  | attempt s u l r il ir =>
    let t := Play.attempt s u l r
    let v := toss s u; let P := v.probs
    have H := traced t true h
    rw [cost_attempt,netGross,trace,flat_fork _ _ H]
    obtain ⟨ha,hb,hc,hd,he,hx⟩ := h
    let w : ∀ b, Road j M (v.dst b) := fun b => match b with
      | false => trace true l
      | true => trace true r
    change _ ≤ s.mass*P.Ex (fun b => 0+(w b).flatFee billOf)
    simp only [zero_add,Ex,Fintype.sum_bool]
    have Hi := toss_true u ha.within ha.positive hb.1.2.2
    have HH : (s.lose u).mass = P false*s.mass := toss_mass Hi false
    have HJ : (s.win u).mass = P true*s.mass := toss_mass Hi true
    change _ ≤ s.mass*(P true*netGross r+P false*netGross l)
    have Hi₁ := il he; have Hi₂ := ir hx
    rw [HH] at Hi₁; rw [HJ] at Hi₂; linarith

end CastShow


end FourierLLogL.Dyadic.Procedure.Paths

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Assembly_Chill
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # The uniform output path -/

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section

namespace OAI

namespace FourierLLogL.Dyadic.Procedure.Paths
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Wire Pulse Thread Capture Chart Snapshot
variable {M j J : ℕ} {s q : Scene M} {f : Grid M → ℝ}
open scoped Classical


namespace CastShow
open Troupe

lemma drought_pos (m : ℝ) : 0 ≤ drought m := le_max_right _ _
lemma charge_pos (j : ℕ) (m : ℝ) : 0 ≤ chargeStatic j m := by
  unfold chargeStatic
  have := H_pos j
  have := d_pos j
  have := drought_pos m
  positivity

lemma chill_descendants :
    ∀ᶠ j : ℕ in atTop, ∀ M J : ℕ, ∀ f : Grid M → ℝ,
    ∀ s : Scene M, ∀ t : Play j M s, Play.Follows J f t →
      s.live=false → s.norm=0 → 0 < s.mass →
        netGross t ≤ chargeStatic j s.mass := by
  filter_upwards [cutoff_log] with j h M J f s t hF he hx hm
  let x := s.mass
  let A := height j+2+drought x
  let v := Thermal.H j; let U := 20000*v
  have HV : 1 ≤ v := H_ge j
  have hA : 0 ≤ A := by unfold A; have := d_pos j; have := drought_pos x; positivity
  have HE (q : Scene M) (hh : Safe q j J f) (h : 0 < q.mass) :
      log q.mass ≤ U :=
    le_trans (log_le_log h hh.budget) (by assumption)
  let K : ℝ := 10^140*A
  have hK : 0 ≤ K := by unfold K; positivity
  have HT (s : Scene M) (hh : x ≤ s.mass) (ht : s.live=false) :
      gateTax s.reset j ≤ K := by
    unfold gateTax amount; simp only [reset,ht, Bool.false_eq_true, ↓reduceIte]
    have hi : max (-log s.mass) 0 ≤ drought x := max_le_max_right 0 (neg_le_neg (log_le_log hm hh))
    unfold K A; linarith

  have HI {q : Scene M} (t : Play j M q) (h : Play.Follows J f t) (he : q.live=false)
      (hE : x ≤ q.norm) (hL : log q.norm ≤ U) :
      netGross t ≤ 2*K*(U-log q.norm) := by
    induction t with
    | rest q =>
      rw [netGross,trace,flat_finish]; nlinarith
    | ticket q z ih =>
      obtain ⟨ha,hb,hc,hd,hf⟩ := h
      have he₁ := hb.2.2
      have he₂ : 0 < q.norm := hm.trans_le hE
      have hv : x ≤ q.mass := by unfold enter at hd; linarith
      have HE' := ih hf he hv (HE q ha he₁)
      unfold netGross
      rw [trace,flat_push]
      change gateTax _ j+netGross z ≤ _
      have he₃ : log q.norm+1/2 ≤ log q.mass := by
        have HH := log_le_log (show 0 < 2*q.norm by positivity) (le_of_lt (show 2*q.norm < q.mass from hd))
        rw [log_mul (by norm_num) he₂.ne'] at HH
        linarith [Real.log_two_gt_d9]
      change netGross z ≤ 2*K*(U-log q.mass) at HE'
      linarith [mul_le_mul_of_nonneg_left he₃ hK,HT q hv he]
    | jump q l r il ir =>
      have HG := traced _ true h
      rw [netGross,trace,flat_fork _ _ HG]
      obtain ⟨ha,hb,hc,hd,hf⟩ := h
      rw [← Ex_const (Turn.fork (Turn.move (j:=j) (s:=q))).probs (2*K*(U-log q.norm))]
      apply Ex_mono; intro b
      cases b
      · change normStamp q j+netGross l ≤ _
        rw [normStamp,ite_eq_right (by rw [he]; simp),zero_add]
        exact il hd he hE hL
      change normStamp q j+netGross r ≤ _
      rw [normStamp,ite_eq_right (by rw [he]; simp),zero_add]
      exact ir hf he hE hL
    | attempt q u l r =>
      have HH := h.2.2.1
      rw [he] at HH; cases HH
    | freeze q w ih =>
      have HH := h.2.2.1.1
      rw [he] at HH; cases HH
  cases t with
  | rest s =>
    rw [netGross,trace,flat_finish]; exact charge_pos _ _
  | freeze s w =>
    have HH := hF.2.2.1.1
    rw [he] at HH; cases HH
  | attempt s u l r =>
    have HH := hF.2.2.1
    rw [he] at HH; cases HH
  | jump s l r =>
    have HH := share_small hF.2.1
    rw [hx] at HH
    linarith [HH.1]
  | ticket s w =>
    rw [netGross,trace,flat_push]
    have HC := HI w hF.2.2.2.2 he (le_refl _) (HE s hF.1 hm)
    change netGross w ≤ 2*K*(U-log x) at HC
    change gateTax s.reset j+netGross w ≤ 10^150*(v+1+drought x)*A
    have hz := drought_pos x
    have hx' : -log x ≤ drought x := le_max_left _ _
    apply le_trans (add_le_add (HT s le_rfl he) HC)
    unfold K U; nlinarith

/-- Every coast including virtual ends of the true live processing bills only once for static
descendants. -/
lemma frostCompare :
    ∀ᶠ j : ℕ in atTop, ∀ M J : ℕ, ∀ f : Grid M → ℝ, ∀ s : Scene M,
    ∀ t : Play j M s, Play.Follows J f t → s.live=true →

      netGross t ≤ (trace false t).flatFee billOf + coldFee (trace false t) := by
  filter_upwards [chill_descendants] with j h M J f s t hh he
  induction t with
  | rest s =>
    unfold coldFee netGross; simp only [trace,flat_finish,zero_add]
    simp [expHike,hike,Ex_const,coldLump]
  | freeze s t ih =>
    have HX := hh.2.2.2
    have H := h M J f s.out t HX rfl rfl hh.2.1.2.2
    unfold netGross coldFee
    rw [trace,ite_eq_left rfl, flat_push]
    simp only [trace,Bool.false_eq_true,ite_false, if_false,flat_finish,zero_add]
    simp only [expHike,hike,coldLump, ↓reduceIte,Ex_const]
    change 0+netGross t ≤ _
    rw [zero_add]; exact H
  | ticket s t ih =>
    have H := ih hh.2.2.2.2 he
    unfold netGross coldFee
    rw [trace,flat_push]
    simp only [trace,flat_push]
    rw [Ex_hike_push]
    apply le_trans (add_le_add_right H _)
    rw [← add_assoc]; exact le_rfl
  | jump s l r il ir =>
    have HF := traced _ true hh
    have HG := traced _ false hh
    unfold netGross coldFee
    rw [trace,flat_fork _ _ HF]
    simp only [trace,flat_fork _ _ HG]
    rw [Ex_hike_fork HG, ← Ex_add]
    apply Ex_mono; intro b
    cases b
    · apply le_trans (add_le_add_right (il hh.2.2.2.1 he) _)
      rw [←add_assoc]; exact le_rfl
    · apply le_trans (add_le_add_right (ir hh.2.2.2.2 he) _)
      rw [←add_assoc]; exact le_rfl
  | attempt s u l r il ir =>
    have HF := traced _ true hh
    have HG := traced _ false hh
    unfold netGross coldFee; rw [trace,flat_fork _ _ HF]
    simp only [trace,flat_fork _ _ HG]
    rw [Ex_hike_fork HG, ← Ex_add]
    apply Ex_mono; intro b
    cases b
    · apply le_trans (add_le_add_right (il hh.2.2.2.2.1 he) _)
      rw [← add_assoc]; exact le_rfl
    · apply le_trans (add_le_add_right (ir hh.2.2.2.2.2 he) _)
      rw [← add_assoc]; exact le_rfl

end CastShow


end FourierLLogL.Dyadic.Procedure.Paths

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Assembly_Verdict
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # The uniform output path -/

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section

namespace OAI

namespace FourierLLogL.Dyadic.Procedure.Paths
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Wire Pulse Thread Capture Chart Snapshot
variable {M j J : ℕ} {s q : Scene M} {f : Grid M → ℝ}
open scoped Classical


namespace CastShow
open Troupe

lemma stamp_upper (s : Scene M) (j : ℕ) :
    stamp s j ≤ 512*mutedR s j true + 10^20*fax s+
      10^40*Thermal.H j^40*(∑ i∈holders j,bouts i j s) := by
  let R := holders j; let n := mainIx j; let a := Thermal.H j
  let f (i) := bouts i j s
  have he : 1 ≤ a := H_ge j
  have hp : 0 < a := H_pos j
  have hi (i) : 0 ≤ f i := surcharge_nonneg _ _ _
  have HR : 0 ≤ ∑ i∈R,f i := Finset.sum_nonneg fun i _ => hi _
  let K := Finset.Ico 0 (n+1)
  have HH :
      ∑ i∈K, parody s i/depthRate i ≤ (10^6*a^40)*∑ i∈R, f i := by
    have he' : 0 ≤ 10^6*a^40 := by positivity
    apply le_trans (b:=(10^6*a^40)*∑ i∈K,f i)
    · rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro i hv
      have hI : i ≤ n := by
        have hx : i < n+1 := (Finset.mem_Ico.mp hv).2; omega
      have Hx : parody s i ≤ 10^6*a^32*f i := parody_fee s j i (hI.trans (Nat.le_add_right _ _))
      have Hv := depth_rate_fee i j hI
      rw [div_eq_mul_one_div]
      apply le_trans (mul_le_mul Hx Hv (by have := (rate_easy i).1; positivity)
        (by have := hi i; positivity)); change 10^6*a^32*f i*a^8 ≤ _
      exact le_of_eq (by ring)
    · apply mul_le_mul_of_nonneg_left _ he'
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => hi i
      unfold K R holders n; intro i hi
      obtain ⟨ha,hb⟩ := Finset.mem_Ico.mp hi; exact Finset.mem_Ico.mpr ⟨ha,by omega⟩
  have HK : f (n+1) ≤ ∑ i∈R,f i := Finset.single_le_sum (fun i _ => hi i)
    (Finset.mem_Ico.mpr ⟨by omega,by unfold n; omega⟩)
  have HT : parody s (n+1) ≤ (10^6*a^40)*∑ i∈R, f i := by
    apply (parody_fee s j (n+1) le_rfl).trans
    change 10^6*a^32*f (n+1) ≤ _
    gcongr <;> first| omega| apply hi
  unfold stamp stampAux
  change _ + (4*parody s (n+1)+10^20*(fax s+∑ i∈K,_)) ≤ _+_+10^40*a^40*(∑ i∈R,f i)
  nlinarith [mul_nonneg (show 0 ≤ a^40 by positivity) HR]

private lemma bound_bit (s : Scene M) (k : Bool)
    (h : Safe s j J f) (he : s.live=true) (hp : work s j J f) :
    let b := Event.march s (Turn.move (j:=j)) k
    billOf b ≤ upperFare b := by
  intro b
  unfold b upperFare
  let r := s.norm/s.mass
  have ht : normStamp s j=r*stamp s j := ite_eq_left he
  have h1 : edgeFee (picker j M) false b=r*mutedR s j true := by
    unfold b edgeFee toll
    simp only [true_and,ite_eq_left hp.2.2, r, picker,mutedR]
  have h2 (i) : aura i b=r*bouts i j s := by
    unfold aura b edgeFee toll
    simp only [true_and,ite_eq_left hp.2.2,r,bouts]
  have HH : 0 ≤ r := div_nonneg h.norm_ok h.mass_lower
  change normStamp s j ≤ _*0+512*edgeFee (picker j M) false b+
    4*10^20*(1/4*r*fax s)+ 10^40* Thermal.H j^40*(∑ i∈holders j,aura i b)
  simp_rw [h2,h1,ht,← Finset.mul_sum]
  apply le_trans (mul_le_mul_of_nonneg_left (stamp_upper s j) HH)
  exact le_of_eq (by ring)

lemma short_trace_bound (t : Play j M s) (h : t.Follows J f) (he : s.live=true) :
    let v := trace false t
    v.flatFee billOf ≤ v.flatFee upperFare := by
  induction t with
  | rest s => simp only [trace,flat_finish,le_refl]
  | freeze s t ih =>
    intro v
    change flatFee (.finish s true : Road j M s) billOf ≤ flatFee (.finish s true) upperFare
    rw [flat_finish,flat_finish]
  | ticket s t ih =>
    simp only [trace,flat_push]
    apply add_le_add _ (ih h.2.2.2.2 he)
    unfold upperFare billOf beginFee edgeFee infoFee gateTax
    have H : ∀ i, aura i (.pace s .renew : Event j M)=0 := fun i => rfl
    simp only [H,reset,he,↓reduceIte,Finset.sum_const_zero]
    exact le_of_eq (by ring)
  | jump s l r il ir =>
    simp only [trace, flat_fork _ _ (traced _ false h)]
    apply Ex_mono; intro b
    apply add_le_add (bound_bit s b h.1 he h.2.1)
    cases b
    exact il h.2.2.2.1 he
    exact ir h.2.2.2.2 he
  | attempt s u l r il ir =>
    simp only [trace,flat_fork _ _ (traced _ false h)]
    apply Ex_mono; intro b
    apply add_le_add
    · have H : ∀ i, aura i (.march s (.ask u) b)=0 := fun i => rfl
      simp [upperFare,H,beginFee,edgeFee,infoFee,billOf]
    · cases b; exact il h.2.2.2.2.1 he; exact ir h.2.2.2.2.2 he

lemma linear_fee (t : Road j M s) (A B : Event j M → ℝ) (a : ℝ) :
    flatFee t (fun i => A i+B i)=flatFee t A+flatFee t B ∧
      flatFee t (fun i => a*A i)=a*flatFee t A := by
  have HE (l : List (Event j M)) :
      (l.map (fun i => A i+B i)).sum=(l.map A).sum+(l.map B).sum ∧
      (l.map (fun i => a*A i)).sum=a*(l.map A).sum := by
    induction l with
    | nil => simp
    | cons b l ih =>
      simp only [List.map_cons,List.sum_cons, ih.1, ih.2]
      constructor <;> ring
  constructor
  · unfold flatFee expHike Journal.fee; simp_rw [(HE _).1, Ex_add]
  unfold flatFee expHike Journal.fee; simp_rw [(HE _).2, Ex_lmul]

lemma sum_fee (t : Road j M s) (p : Finset ℕ) (f : ℕ → Event j M → ℝ) :
    t.flatFee (fun i => ∑ z∈p,f z i)=∑ z∈p,t.flatFee (f z) := by
  induction p using Finset.induction_on with
  | empty =>
    have H (s : Journal j M) : s.fee (fun _ => 0)=0 := by
      unfold Journal.fee; induction s.events with
      | nil => simp
      | cons a l ih => simp
    simp only [Finset.sum_empty,flatFee,expHike,H,Ex_const]
  | @insert a p ha ih =>
    simp only [Finset.sum_insert ha]
    rw [(linear_fee t (f a) (fun i => _) 0).1,ih]

lemma upper_total :
    ∀ᶠ j : ℕ in atTop, ∀ M J : ℕ, ∀ f : Grid M → ℝ,
      (∀ x,f x ≤ exp (height j)) →
      let s := beginPlay f true
      ∀ t : Road j M s, t.Trusted J f → 1/Thermal.H j ≤ s.mass →
        t.flatFee upperFare ≤ 10^190*height j := by
  filter_upwards [global_edges, fisher_bound, final_coarse,hpoly 1 42] with j he hq ht hk
    M J f hF s t h hp
  let a := Thermal.H j; let d := height j; let phi := t.flatFee
  let x := limitC
  obtain ⟨H1,H2⟩ := he M J f hF t h hp
  have H₃ := hq M J f hF t h hp
  have H₄ := (ht M J s f t h hp).2.2 rfl
  let R := holders j
  have HH : ∑ i∈R,phi (aura i) ≤ 300000*x*a^2 := by
    calc
      _ ≤ ∑ _i∈R,10000*x*a := Finset.sum_le_sum fun i hi => by
        have hh := (Finset.mem_Ico.mp hi).2
        apply H2
        unfold testIx; omega
      _ ≤ _ := by
        unfold R holders
        simp only [Finset.sum_const,Nat.card_Ico,Nat.sub_zero,nsmul_eq_mul]
        have he : ((mainIx j:ℕ):ℝ) ≤ 19*a := (main_bounds j (Nat.le_add_right _ 3)).2.1
        push_cast
        have HX : 1 ≤ a := H_ge _
        unfold x limitC; nlinarith
  let f₁ := edgeFee (picker j M) false (j:=j)
  let C := 10^140*(d/a)
  let Y := 10^40*a^40
  have HY : 0 ≤ C ∧ 0 ≤ Y := by
    have hi : 0 < a := H_pos _
    have hh : 0 < d := d_pos j
    unfold C Y; constructor <;> positivity

  have HE (A B : Event j M → ℝ) : phi (fun i => A i+B i)=phi A+phi B := (linear_fee t A B 1).1
  have HM (A : Event j M → ℝ) (c : ℝ) : phi (fun i => c*A i)=c*phi A := (linear_fee t A A c).2
  have H := H1 (picker j M)
  unfold upperFare
  change phi (fun e => C*beginFee e+512*f₁ e+4*10^20*infoFee e + Y*(∑ i∈R,aura i e)) ≤ _
  simp_rw [HE (fun _ => _) (fun _ => _),HM]
  rw [show phi (fun e => ∑ i∈R,aura i e) = ∑ i∈R,phi (aura i) from sum_fee t R aura]
  have Ha : 1 ≤ a := H_ge _
  have hd : 0 ≤ d := (d_pos j).le
  change phi f₁ ≤ 1000*d at H
  change phi infoFee ≤ x*d at H₃
  change phi beginFee ≤ 100*x*a at H₄
  have HZ : a^42 ≤ d := by simpa using hk
  have HC : C*(100*x*a) ≤ 10^180*d := by
    have He : 0<a := by linarith
    unfold x limitC C
    rw [show 10^140*(d/a)*(100*10^30*a)=10^172*d by field_simp; ring]
    linarith
  have HL : Y*(300000*x*a^2) ≤ 10^78*d := by
    apply le_trans _ (mul_le_mul_of_nonneg_left HZ (by norm_num : (0:ℝ)≤10^78))
    unfold Y x limitC
    nlinarith [pow_nonneg (lt_of_lt_of_le zero_lt_one Ha).le 42]
  change _ ≤ 10^190*d
  have HH' := mul_le_mul_of_nonneg_left HH HY.2
  have H₄' := mul_le_mul_of_nonneg_left H₄ HY.1
  unfold x limitC at *
  linarith

end CastShow


end FourierLLogL.Dyadic.Procedure.Paths

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Thermal_Alarm
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Probability cost of clone evidence under the comparison model -/
open Set Function Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic.Thermal
open Law Node Real Period Compress.Params

variable {M j : ℕ}
open scoped Classical

namespace Update
variable {p : Node}

lemma alarm_le (u : Update j M p) (A : Form M) (z y : Grid M) :
    alarmQ u A z y ≤ clones j * singleQ u A z y := by
  classical
  let T := clones j
  let L := fresh A (u.next A) j y
  let F (i : Fin T) (w : Clutch j M) : ℝ := if u.single A z w.1 (w.2 i) then 1 else 0
  have hi (i : Fin T) : L.Ex (F i) = u.singleQ A z y := by
    unfold L fresh F singleQ prob; rw [Ex_tensorP]
    refine congrArg _ (funext fun v => ?_)
    let f (z' : Grid M) := if u.single A z v z' then (1:ℝ) else 0
    exact Ex_pack_proj (fun _ => channel A y) i f
  unfold alarmQ prob; apply le_trans (b:=L.Ex (fun w => ∑ i, F i w))
  · apply Ex_mono
    intro w
    split_ifs with H
    · obtain ⟨i,hi⟩ := H
      have HE := Finset.single_le_sum (f:=fun i => F i w) (fun i _ => by
        unfold F; split_ifs <;> norm_num) (Finset.mem_univ i)
      rwa [show F i w=1 from ite_eq_left hi] at HE
    exact Finset.sum_nonneg fun i _ => by unfold F; split_ifs <;> norm_num
  rw [Ex_finset_sum]
  simp_rw [hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin,nsmul_eq_mul]
  exact le_rfl

lemma shift_app (u : Update j M p) (x y z : Grid M) :
    u.app (x+y) z = ply (snap_le (M:=M) j p) u.V
      (fun i => u.v i z * chi (raise (snap_le (M:=M) j p) i) y) x := by
  unfold app ply
  refine congrArg _ ?_; funext i
  rw [chi_add]; ring

private lemma one_moment {A : Form M} {p : Node} (hp : p.ok M) (hA : 0 ≤ A)
    {P : Law (Grid M)} {C : ℝ} (u : Update j M p) (HG : u.Good C A P) (HR : u.regular)
    (s : Profile M) (hS : ∀ i∈s, 0 ≤ i.1)
    (HH : A+place p M + mixForm s ≤ tilde (H j) A p)
    (z' d : Grid M) :
    expU (fun y => prefixE s p y * boltz A (z'-y) * ‖u.app (y+d) z'‖^(2*sLen j)) ≤
      exp (32 -F (A+place p M)-u.credit/4) := by
  let t := p.start M
  let B := place p M; let U := A+B; let V := tilde (H j) A p
  let W : Profile M := (B,t)::(A,z')::s
  have he (y : Grid M) : prefixE s p y * boltz A (z'-y) ≤ exp 32 * tune W y := by
    unfold prefixE; split_ifs with hi
    · have H : form B (t-y) ≤ 32 := place_internal (start_mem hp.1 hp.2) hi
      have HH : 1 ≤ exp 32 * boltz B (t-y) := by unfold boltz; rw [← exp_add]; apply one_le_exp; linarith
      unfold W; rw [tune_cons,tune_cons]
      have hx : 0 ≤ tune s y * boltz A (z'-y) := mul_nonneg (tune_pos _ _).le (boltz_pos _ _).le
      apply le_trans (le_mul_of_one_le_left hx HH)
      exact le_of_eq (by ring)
    · rw [zero_mul]
      exact mul_nonneg (exp_nonneg _) (tune_pos _ _).le
  let f (i) := u.v i z' * chi (raise (snap_le (M:=M) j p) i) d
  have hf (i) : ‖f i‖ ≤ 1 := by
    unfold f; rw [norm_mul,norm_chi,mul_one]; exact HG.unit _ _
  have hi (i : Grid M) : ‖expU (fun y => (↑(tune W y):ℂ)*chi i y)‖ ≤ exp (-F U)*cred V i := by
    have HB := place_valid p M
    rw [expU_coeff (fun y => (↑(tune W y):ℂ))]
    apply le_trans (profile_envelope (s:=W) ?_ _)
    · rw [q_even _ _]
      have Heq : mixForm W = U+mixForm s := by unfold W U; rw [mix_cons,mix_cons]; abel
      rw [Heq]
      exact q_compare (add_nonneg hA HB) (le_add_of_nonneg_right (mix_nonneg hS)) HH _
    intro z hz
    simp only [W,List.mem_cons] at hz
    rcases hz with hh|hh|hh <;>
      first | exact hS z hh | (subst z; first | exact HB | exact hA)
  have hN := weighted_envelope (sLen j) (snap_le _ _) V u.V f hf (tune W) _ hi
  let T := sLen j
  calc
    _ ≤ exp 32 * expU (fun y => tune W y * ‖u.app (y+d) z'‖^(2*T)) := by
      rw [expU_ex,expU_ex,← Ex_lmul]; apply Ex_mono; intro x
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (he x) (by positivity)
    _ = exp 32 * expU (fun y => tune W y * ‖ply (snap_le _ _) u.V f y‖^(2*T)) := by
      simp only [shift_app]; rfl
    _ ≤ exp 32*(exp (-F U)*HeatM (snap_le _ _) V u.V T) :=
      mul_le_mul_of_nonneg_left hN (exp_nonneg _)
    _ ≤ _ := by
      rw [← heat_exp,← exp_add,← exp_add]; apply exp_monotone
      have H : u.credit/4 ≤ levelCost (snap_le _ _) V u.V T := HG.evidence HR
      unfold U B; linarith

private lemma consistent_length (u : Update j M p) (z : Grid M) (A : Form M) :
    (uniform (Grid M)).prob (u.consistent A z) ≤ exp (4*cushion j-F A) := by
  unfold consistent
  rw [prob_translate (fun w => form A w ≤ 4*cushion j)]
  unfold prob
  let f := 4*cushion j
  have hi : (uniform _).Ex (fun w => exp (-f)*(if form A w ≤ 4*cushion j then 1 else 0)) ≤
      q A 0 := by
    rw [q_origin,expU_ex]; refine Ex_mono _ fun i => ?_
    split_ifs with H
    · rw [mul_one]; exact exp_monotone (neg_le_neg H)
    rw [mul_zero]; exact (boltz_pos _ _).le
  rw [Ex_lmul,← F_origin] at hi

  refine le_of_mul_le_mul_left ?_ (exp_pos (-f))
  rw [← exp_add]
  rw [show -f+(4*cushion j-F A)=-F A by unfold f; ring]
  simpa only using hi

theorem one_clone_tail {A : Form M} {p : Node} (hp : p.ok M) (hA : 0 ≤ A)
    {P : Law (Grid M)} {C : ℝ} (u : Update j M p) (HG : u.Good C A P) (HR : u.regular)
    (s : Profile M) (hS : ∀ i∈s, 0 ≤ i.1)
    (HH : A+place p M + mixForm s ≤ tilde (H j) A p) (z : Grid M) :
    (beta u.ix/4)^(2*sLen j) * expU (fun y => prefixE s p y * singleQ u A z y) ≤
      exp (32 - F (A+place p M)-u.credit/4+4*cushion j) := by
  let f := prefixE s p
  let L := label (u.next A)
  let V := uniform (Grid M)
  let b := beta u.ix/4
  let N := 2*sLen j
  let M0 := fun y d => u.single A z (y+d)
  let S := fun z' : Grid M => if u.consistent A z z' then (1:ℝ) else 0
  have he (y : Grid M) : b^N * (f y*singleQ u A z y) ≤ exp (F A) *
      L.Ex (fun d => V.Ex fun z' => S z' * (f y * boltz A (z'-y) * ‖u.app (y+d) z'‖^N)) := by
    unfold singleQ; rw [ch_ex]
    have hc (y z : Grid M) : channel A y z = exp (F A) * (V z * boltz A (z-y)) := by
      rw [ch_K,K_eq,boltz,show V z = side M from uniform_side z,
        sub_eq_add_neg,exp_add]
      ring
    rw [← mul_assoc]
    change (b^N*f y)*L.Ex _ ≤ _
    simp_rw [← Ex_lmul L]
    refine Ex_mono _ fun d => ?_
    unfold prob Ex
    rw [Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_le_sum fun z' _ => ?_
    have hp := prefixE_nonneg s p y
    change 0 ≤ f y at hp
    dsimp
    split_ifs with H
    · unfold S; obtain ⟨h1,h2⟩ := H
      simp only [ite_eq_left h1,mul_one,one_mul]
      have hf : b^N ≤ ‖u.app (y+d) z'‖^N :=
        pow_le_pow_left₀ (by have := beta_pos u.ix; positivity) h2 _
      convert mul_le_mul_of_nonneg_left hf
        (mul_nonneg hp ((channel A y).nonneg z')) using 1 <;>
        (simp only [hc] <;> ring)
    rw [mul_zero,mul_zero]
    unfold S
    split_ifs <;> (have := V.nonneg z'; have := boltz_pos A (z'-y); positivity)
  let E := 32-F (A+place p M)-u.credit/4
  have hm (d z' : Grid M) :
      V.Ex (fun y => f y * boltz A (z'-y) * ‖u.app (y+d) z'‖^N) ≤ exp E := by
    unfold V; rw [←expU_ex]
    exact one_moment hp hA u HG HR s hS HH z' d
  rw [expU_ex]; change b^N * V.Ex (fun y => f y * u.singleQ A z y) ≤ _
  rw [← Ex_lmul]
  apply le_trans (V.Ex_mono he)
  rw [Ex_lmul,Ex_swap V L]
  have hiD (d : Grid M) :
      V.Ex (fun y => V.Ex fun z' => S z' * (f y * boltz A (z'-y) * ‖u.app (y+d) z'‖^N))
        ≤ exp (4*cushion j-F A)*exp E := by
    rw [Ex_swap V V]; simp_rw [Ex_lmul]
    apply le_trans (b:=V.Ex fun z' => S z'*exp E)
    · exact V.Ex_mono fun z' => mul_le_mul_of_nonneg_left (hm d z') (by unfold S; split_ifs <;> norm_num)
    rw [Ex_mul]
    have hC : V.Ex S = V.prob _ := rfl
    exact mul_le_mul_of_nonneg_right (hC.le.trans (consistent_length u z A)) (exp_nonneg E)
  calc
    _ ≤ exp (F A)*L.Ex (fun _ => exp (4*cushion j-F A)*exp E) :=
      mul_le_mul_of_nonneg_left (L.Ex_mono hiD) (exp_nonneg _)
    _ = _ := by rw [Ex_const,←exp_add,←exp_add]; unfold E; congr 1; ring

end Update
end FourierLLogL.Dyadic.Thermal

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Thermal_Reference
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Asymptotic evidence in the comparison experiment -/
open Set Function Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic.Thermal
open Law Node Real Period Compress.Params

lemma clones_eq (j : ℕ) : (clones j:ℝ)= H j^120 := by
  unfold clones H; push_cast; rfl
lemma clones_pos (j : ℕ) : 0 < clones j := pow_pos (slow_pos _) _

lemma obs_scale (C : ℝ) (hC : 1 ≤ C) :
    ∀ᶠ j : ℕ in atTop, 2+2*observationBudget C j ≤ H j^130 := by
  filter_upwards [h_large (10*C)] with j h
  let a := H j
  have hp := H_ge j
  have hm : (clones j:ℝ)=a^120 := clones_eq _
  unfold observationBudget; rw [hm]
  change 2+2*(1+C*a*(1+a^120)) ≤ a^130
  change 10*C ≤ a at h; change 1 ≤ a at hp
  have h1 : a^122 ≤ a^130 := pow_le_pow_right₀ hp (by omega)
  have h2 : 1 ≤ a^120 := one_le_pow₀ hp
  have h3 : 10*C*a*(a^120) ≤ a^122 :=
    calc
      _ ≤ a*a*a^120 := by gcongr
      _ = _ := by ring
  have hs : 1 ≤ C*a := one_le_mul_of_one_le_of_one_le hC hp
  have h4 : C*a ≤ C*a*a^120 := le_mul_of_one_le_right (by linarith) h2
  linarith

private lemma alarm_scale :
    ∀ᶠ j : ℕ in atTop, ∀ i, i ≤ testIx j → ∀ c : ℝ,
      height j/H j^2 ≤ c →
        log (clones j)+log 4+32+6*cushion j+height j/H j^4 -
          (2*(sLen j):ℕ)*log (beta i/4) ≤ c/8 := by
  filter_upwards [Tk_bounds,h_large 100000,hpoly 1000000 123] with j ⟨hx,hy⟩ hp1 hp2 i hi c hh
  let d := height j; let a := H j
  have h := H_ge j; have hp := H_pos j
  have he := (main_bounds j hi).2.2
  have hz := log_le_sub_one_of_pos (show 0 < (clones j:ℝ) by rw [clones_eq]; positivity)
  rw [clones_eq] at *
  have h4 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)
  rw [Real.log_div (beta_pos i).ne' (by norm_num)]
  push_cast
  let t : ℝ := sLen j
  have ht : 0 ≤ t := by unfold t; positivity
  change 1 ≤ a at h; change 0 < a at hp; change 100000 ≤ a at hp1
  change t*a^6=d at hx
  change -log (beta i) ≤ 200*a at he
  change 1000000*a^123 ≤ d at hp2
  have h₁ : log (a^120)+log 4+32 ≤ d/(64*a^2) := by
    change log (a^120) ≤ _ at hz
    apply (le_div_iff₀ (by positivity : 0<64*a^2)).mpr
    have hr : a^122 ≤ a^123 := pow_le_pow_right₀ h (by omega)
    calc
      _ ≤ (100*a^120)*(64*a^2) := by gcongr; linarith [one_le_pow₀ h (n:=120)]
      _ ≤ _ := by nlinarith [one_le_pow₀ h (n:=122)]
  have h₂ : 6*d/a^100 + d/a^4 ≤ d/(64*a^2) := by
    have hd : 0 ≤ d := by unfold d; exact (d_pos _).le
    calc
      _ ≤ 6*d/a^4+d/a^4 := by gcongr; norm_num
      _ = 7/(a^4)*d := by ring
      _ ≤ _ := by
        rw [div_eq_mul_inv d,mul_comm d]
        have hi : 7/a^4 ≤ (64*a^2)⁻¹ := by field_simp <;> nlinarith
        exact mul_le_mul_of_nonneg_right hi hd
  have h₃ : -(2*t)*(log (beta i)-log 4) ≤ d/(64*a^2) := by
    calc
      _ ≤ 500*t*a := by nlinarith
      _ ≤ _ := by
        apply (le_div_iff₀ (by positivity : 0<64*a^2)).mpr
        rw [← hx]
        rw [show 500*t*a*(64*a^2)=t*(32000*a^3) by ring]
        gcongr
        calc
          _ ≤ a*a^3 := by gcongr; linarith
          _ = a^4 := by ring
          _ ≤ _ := pow_le_pow_right₀ h (by omega)
  change log (a^120)+_+32+6*(d/a^100)+d/a^4-2*t*(log _-_) ≤ _
  have ht : d/(64*a^2)*64 ≤ c := by apply le_trans _ hh; exact le_of_eq (by ring)
  rw [← mul_div_assoc]
  have : 0 ≤ d/(64*a^2) := by unfold d; have := d_pos j; positivity
  linarith

/-- Probability form: unnormalized comparison weights are tune × 1_p -/
theorem conditional_bound (C : ℝ) (hC : 1 ≤ C) :
    ∀ᶠ j : ℕ in atTop, ∀ M : ℕ, ∀ p : Node,
    ∀ A : Form M, Press C j p A → 1000*p.invlen ≤ 2^M →
    ∀ P : Law (Grid M), ∀ u : Update j M p, u.Good C A P →
      u.regular → ∀ s : Profile M,
      (∀ i∈s, 0 ≤ i.1 ∧ i.1 ≤ A) → s.length ≤ observationBudget C j →
      admissible s p (cushion j) → ∀ z : Grid M,
      expU (fun x => prefixE s p x * u.alarmQ A z x) ≤
        exp (-(u.credit/8)) * expU (prefixE s p) := by
  filter_upwards [obs_scale C hC,alarm_scale,paid_tighten C hC] with j h ht hC'
  intro M p A hP hq P u Hu Hr s hS hn hs z
  let a := H j
  let E := u.credit
  let Q := tilde a A p
  have hp := hP.fits
  have hh : 1 ≤ a := H_ge j
  have hA : 0 ≤ A := by obtain ⟨_,_,_,ha,_⟩ := hP.cap; exact ha.nonneg
  have hZ : 2+2*(s.length:ℝ) ≤ a^130 := by linarith [show _ ≤ a^130 from h]
  have hM (x : Grid M) : mixForm s x ≤ s.length*A x := mix_bound (fun i hi => (hS i hi).2) x
  have hR : 0 ≤ p.invlen := p.invlen_pos.le
  have hX : S M (1000*p.invlen) ≤ Q := by
    apply le_add_of_nonneg_left
    intro i; exact mul_nonneg (pow_nonneg (by linarith : 0 ≤ a) _) (hA i)
  have hS' (i) (hi:i∈s) : 0 ≤ i.1 := (hS i hi).1
  have hF₁ : (2:ℝ) • mixForm s ≤ Q := by
    intro i
    have hh := hM i
    have h2 := S_nonneg M (1000*p.invlen) i
    have h3 : 0 ≤ A i := hA i
    change 0 ≤ S M (1000*p.invlen) i at h2
    change 2*mixForm s i ≤ a^130*A i+_
    nlinarith
  have hF₂ : A+place p M+mixForm s ≤ Q := by
    intro i
    have hh := hM i
    have h₂ := S_mono (M:=M) (b:=1000*p.invlen) hR (by linarith) i
    have h3 : 0 ≤ A i := hA i
    change A i+S M _ i + _ ≤ a^130*A i+S M (1000*p.invlen) i
    have hi : 0 ≤ (s.length:ℝ) := by positivity
    nlinarith
  have hlo := posterior_denominator hp hX hq s hs hS' hF₁
  have hhi := u.one_clone_tail hp hA Hu Hr s hS' hF₂ z
  let D := cushion j
  let L := clones j
  let T := 2*sLen j
  let b := beta u.ix/4
  have hL : 0 < (L:ℝ) := by unfold L; exact_mod_cast clones_pos j
  have hb : 0 < b := div_pos (beta_pos _) (by norm_num)
  apply le_of_mul_le_mul_left _ (pow_pos hb T)
  have H₀ : expU (fun x => prefixE s p x * u.alarmQ A z x) ≤
      L * expU (fun x => prefixE s p x * u.singleQ A z x) := by
    rw [expU_ex,expU_ex,← Ex_lmul]; refine Ex_mono _ fun x => ?_
    exact le_trans (mul_le_mul_of_nonneg_left (u.alarm_le _ _ _) (prefixE_nonneg _ _ _)) (le_of_eq (by ring))
  calc
    _ ≤ b^T*(L * expU (fun x => prefixE s p x * u.singleQ A z x)) := by gcongr
    _ ≤ ↑L * exp (32-F (A+place p M)-E/4+4*D) := by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left hhi hL.le
    _ ≤ b^T*(exp (- (E/8)) * (exp (- (2*D)-F Q)/4)) := by
      have hc := exp_pos
      apply le_of_not_gt
      intro he
      have hz₀ := log_lt_log (show 0 < b^T*(exp ( - (E/8))*(exp (- (2*D)-F Q)/4)) by positivity) he
      rw [log_mul,log_pow,log_mul,Real.log_div (x:=exp (-(2*D)-F Q)) (y:=4),log_mul] at hz₀
      · simp_rw [log_exp] at hz₀
        have hY : log (L:ℝ)+ log 4 +32+6*D+height j / a^4 - (T:ℝ)*log b ≤ E/8 :=
          ht u.ix Hu.ix_ok _ Hu.reserves.1
        have hh' : F Q - F (A+place p M) ≤ height j/a^4 := hC' M p A hP
        linarith
      all_goals positivity
    _ ≤ _ := by
      gcongr

end FourierLLogL.Dyadic.Thermal

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Thermal_True
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # True-law estimates used to supervise all attempts -/
open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic.Thermal
open Law Node Real Period Compress.Params

namespace Update
variable {p : Node} {j M : ℕ}

lemma consistent_triangle {A : Form M} (u : Update j M p) (hA : 0 ≤ A) {x : Clutch j M}
    {y z : Grid M} (h : form A (z-y) ≤ cushion j)
    (h' : ∀ i, form A (x.2 i-y) ≤ cushion j)
    (H : ¬ u.quiet x) : u.alarm A z x := by
  unfold quiet at H
  push Not at H
  obtain ⟨i,hi⟩ := H
  refine ⟨i,?_,hi⟩
  unfold consistent
  have he := form_triangle hA (x.2 i-y) (-(z-y))
  rw [form_even _ _,show x.2 i-y+ -(z-y)=x.2 i-z by ring] at he
  linarith [h' i]

private lemma diff_cost (u : Update j M p) (hv : ∀ i z, ‖u.v i z‖ ≤ 1) (x z d : Grid M) :
    (‖u.app x z‖- ‖u.app (x+d) z‖)^2 ≤ 2*form u.adjust d := by
  let P := u.V; let r := raise (snap_le (M:=M) j p); let f := fun i => u.v i z
  let c := chi (r u.x) d
  have hn (x : Grid M) : u.app x z = P.Cx (fun i => f i * chi (r i) x) := rfl
  have he (i : Grid (snapGrid j p M)) : c*chi (r (i-u.x)) d = chi (r i) d := by
    unfold c; rw [← chi_add',← map_add]
    congr 2; ring
  let F (i : Grid (snapGrid j p M)) := f i * chi (r i) x * c *
      (1-chi (r (i-u.x)) d)
  have HQ : c*u.app x z-u.app (x+d) z=P.Cx F := by
    simp_rw [hn,← Cx_lmul,Cx,← Finset.sum_sub_distrib,chi_add _ x]
    exact Finset.sum_congr rfl fun i _ => by
      rw [← he]; unfold F; ring
  have hi (i) : ‖F i‖ ≤ ‖1-chi (r (i-u.x)) d‖ := by
    unfold F c; simp_rw [norm_mul,norm_chi,mul_one]
    exact mul_le_of_le_one_left (by positivity) (hv _ z)
  have H := abs_norm_sub_norm_le (c*u.app x z) (u.app (x+d) z)
  rw [HQ,norm_mul,show ‖c‖=1 from norm_chi _ _,one_mul] at H
  calc
    _ ≤ ‖P.Cx F‖^2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) H _
    _ ≤ _ := sq_Cx_norm P F
    _ ≤ P.Ex fun i => ‖1-chi (r (i-u.x)) d‖^2 := Ex_mono P (fun i => by gcongr; exact hi i)
    _ = _ := by simp_rw [norm_phase_sq, Ex_lmul, adjust,average_form]; rfl

open scoped Classical

lemma quiet_scale (C : ℝ) (hC : 1 ≤ C) :
    ∀ᶠ j : ℕ in atTop, ∀ M : ℕ, ∀ p : Node, ∀ P : Law (Grid M),
      ∀ (A : Form M) (u : Update j M p), u.Good C A P → u.regular → ∀ x : Grid M,
        u.take A x → (fresh A (u.next A) j x).prob (quiet u) ≤ 2/H j^40 := by
  filter_upwards [h_large (10^16*reserve C)] with j hh M p P A u hu hr x hx
  let b := beta u.ix; let a := H j; let d := height j; let D := reserve C
  let V := u.next A
  let L := clones j
  have hL : (L:ℝ) = a^120 := clones_eq j
  have hb : 0 < b := beta_pos _
  have hI : 1 ≤ a := H_ge _
  have ha : 0 < a := H_pos _
  have hD : 1 ≤ D := reserve_ge hC
  change 10^16*D ≤ a at hh
  have he : (1/6400)/a^32 ≤ b := (main_bounds _ hu.ix_ok).1
  let T := channel A x
  let G := channel V x

  let bad (i) : Prop := ‖u.app x i‖ < 3*b/8
  have hi : 1/a^33 ≤ 1-T.prob bad := by
    unfold take at hx
    rw [ite_eq_left hr] at hx
    have hu' := hx.trans (Cx_norm T _)
    have hE := lowerTail T (fun x => ¬ bad x) (3*b/8) 1 (fun i => ‖u.app x i‖)
      (fun i _ => by
        have HE : ‖u.app x i‖ ≤ 1 := ply_unit _ _ _ (fun j => hu.unit j _) _
        linarith)
      (fun i hi => (show ‖u.app x i‖ < 3*b/8 from Classical.byContradiction (p:=bad i) hi).le)
    rw [prob_compl] at hE
    apply le_trans (b:=b/8) _ (by change b/2 ≤ _ at hu'; linarith)
    apply le_trans (b:= ((1/6400)/a^32)/8) ?_ (by linarith)
    field_simp
    nlinarith
  have hf : (T.prob bad)^L ≤ 1/a^40 := by
    let t := T.prob bad
    have he' := bernoulli_trial (prob_nonneg T bad) (prob_le_one T bad) L
    rw [hL] at he'
    change a^120*t^L*(1-t) ≤ _ at he'
    have ht : 0 ≤ t^L := pow_nonneg (prob_nonneg _ _) _
    change t^L ≤ _
    have he : a^120*t^L * (1/a^33) ≤ 1 :=
      (mul_le_mul_of_nonneg_left hi (mul_nonneg (pow_nonneg ha.le 120) ht)).trans he'
    have hZZ : a^40 ≤ a^87 := pow_le_pow_right₀ hI (by omega)
    rw [show a^120*t^L*(1/a^33)=a^87*t^L by
      rw [show a^120=a^87*a^33 by ring]; field_simp] at he
    apply (le_div_iff₀ (by positivity : 0 < a^40)).mpr
    nlinarith

  let other (z : Grid M) := (b/8)^2 ≤ 2*form u.adjust (z-x)
  have hM : G.prob other ≤ 1/a^40 := by
    have hp := upperTail G other (fun z => 2*form u.adjust (z-x)) (fun i =>
      mul_nonneg (by norm_num) (form_nonneg (averageCost_pos _ _ _) _)) ((b/8)^2) (fun i hi => hi)
    rw [Ex_lmul, show G.Ex (fun z => form u.adjust (z-x)) =
      (label V).Ex (form u.adjust) from ch_noise _ _ _] at hp
    have hc := hu.high
    have HE : (b/8)^2*G.prob other ≤ 800*D/a^200 := by
      apply hp.trans
      have HT : 0 < d*a^200 := mul_pos (d_pos j) (pow_pos ha 200)
      apply le_trans (b:=2*(400*u.credit/u.scale)) (mul_le_mul_of_nonneg_left hu.energy (by norm_num))
      calc
        _ ≤ 2*(400*(D*d)/(d*a^200)) := by
          have H₁ : d*a^200 ≤ u.scale := hu.high
          have H₂ : u.credit ≤ D*d := hu.reserves.2
          have hx : 0 < d := d_pos _
          gcongr
        _ = _ := by have hx : 0 < d := d_pos _; field_simp <;> norm_num
    apply le_of_mul_le_mul_left _ (show 0 < (b/8)^2 by positivity)
    calc
      _ ≤ _ := HE
      _ ≤ (((1/6400)/a^32)/8)^2 * (1/a^40) := by
          have Ht : a ≤ a^96 := by
            have := pow_le_pow_right₀ hI (show 1 ≤ 96 by omega); simpa using this
          field_simp
          nlinarith
      _ ≤ _ := by gcongr
  let Q := fresh A V j x
  have heQ : Q.prob (quiet u) ≤ G.prob other + (T.prob bad)^L := by
    let S : Law (Fin L → Grid M) := pack fun _ => T
    have HH (y z : Grid M) (hy : ¬ other y) (hz : ¬ bad z) : b/4 ≤ ‖u.app y z‖ := by
      have HE := diff_cost u hu.unit x z (y-x)
      rw [show x+(y-x)=y by ring] at HE
      unfold other bad b at *; nlinarith
    calc
      Q.prob (quiet u) ≤ Q.prob (fun xz => other xz.1 ∨ ∀ i, bad (xz.2 i)) :=
        prob_mono Q _ _ fun x hx => by
          by_contra! H
          obtain ⟨i,hi⟩ := H.2
          exact (hx i).not_ge (HH _ _ H.1 hi)
      _ ≤ Q.prob (fun x => other x.1) + Q.prob (fun x => ∀ i, bad (x.2 i)) := Q.prob_union _ _
      _ = _ := by
        rw [← prob_send Q Prod.fst other, ← prob_send Q Prod.snd (fun x => ∀ i, bad (x i))]
        unfold Q fresh
        rw [send_fst_tensorP,send_snd_tensorP]; congr 1
        exact independent T bad L
  change Q.prob _ ≤ 2/a^40
  apply heQ.trans; rw [show 2/a^40=1/a^40+1/a^40 by ring]; linarith

end Update
end FourierLLogL.Dyadic.Thermal

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Procedure_Memory
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Observation records in the comparison proof -/
open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic.Procedure
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal
variable {M J j : ℕ} {s : Scene M} {f : Grid M → ℝ}
open scoped Classical

namespace Memory

lemma stash_ready (m : Memory M) {s : Scene M} (h : Ready m j s.fund)
    (u : Update j M s.here) (hD : 0 ≤ u.changeForm) (hA : 0 ≤ s.fund.mood) (w : Clutch j M) :
    Ready (m.stash s.fund.mood (u.next s.fund.mood) w) j (s.fund.advance s.here u) := by
  let B := u.next s.fund.mood
  have H : s.fund.mood ≤ B :=
    (le_add_of_nonneg_right (place_valid _ _)).trans (le_add_of_nonneg_right hD)
  constructor
  · intro t ht
    simp only [stash,piece,List.mem_append,List.mem_cons,List.mem_ofFn] at ht
    rcases ht with (he|he)|he
    · subst t; exact ⟨hA.trans H,le_rfl⟩
    · obtain ⟨i,rfl⟩ := he; exact ⟨hA,H⟩
    obtain ⟨hl,hr⟩ := h.ordered t he
    exact ⟨hl,hr.trans H⟩
  · simp [advance,stash,piece]
  · simp only [stash,List.length_append,piece,List.length_cons,List.length_ofFn,h.num,advance]
    ring

lemma stash_length_bound (m : Memory M) {s : Scene M} (h : Ready m j s.fund)
    (hg : Safe s j J f) :
    ↑(m.profile.length) ≤ observationBudget capA j := by
  rw [h.num,observationBudget]
  push_cast; gcongr
  exact hg.capital.under

lemma sumE_piece (A B : Form M) (w : Clutch j M) (x : Grid M) :
    sumE (piece A B w) x = loadE A B w x := by
  simp only [sumE,piece,List.map_cons,List.map_ofFn,Function.comp_def,
    List.sum_cons,List.sum_ofFn,loadE]

lemma sumE_stash (m : Memory M) (A B : Form M) (w : Clutch j M) (x : Grid M) :
    sumE (m.stash A B w).profile x = loadE A B w x + sumE m.profile x := by
  rw [←sumE_piece]
  simp only [stash,sumE,List.map_append,List.sum_append]

lemma form_in_past (m : Memory M) (p : Form M × Grid M)
    (h : ∀ i∈m.profile, 0 ≤ i.1) (hp : p ∈ m.profile) (x : Grid M) :
    form p.1 (p.2-x) ≤ sumE m.profile x := by
  suffices HH : ∀ l : Profile M, (∀ i∈l, 0 ≤ i.1) → p∈l →
      form p.1 (p.2-x) ≤ sumE l x from HH _ h hp
  intro l; induction l with
  | nil => simp
  | cons i l ih =>
    intro h h'
    have he : 0 ≤ i.1 := h i List.mem_cons_self
    have hh : ∀ i∈l, 0 ≤ i.1 := fun i hi => h i (List.mem_cons_of_mem _ hi)
    simp only [sumE,List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp h' with rfl|H
    · apply le_add_of_nonneg_right
      apply List.sum_nonneg
      intro i hi
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
      exact form_nonneg (hh _ hx) _
    exact (ih hh H).trans (le_add_of_nonneg_left (form_nonneg he _))

lemma multiply_stash (m : Memory M) (A B : Form M) (p : Node) (x : Grid M)
    (w : Clutch j M) :
    prefixE m.profile p x * fresh A B j x w =
      stashRate A B j * prefixE (m.stash A B w).profile p x := by
  have hi (A : Form M) (v) :
      channel A x v = (side M*exp (F A)) * exp (-form A (v-x)) := by
    rw [ch_K,K_eq,sub_eq_add_neg,exp_add,mul_assoc]
  have H (v : Fin (clones j) → Grid M) :
      ∏ i, channel A x (v i) = (side M*exp (F A))^(clones j) *
        exp (-(∑ i, form A (v i-x))) := by
    simp_rw [hi,Finset.prod_mul_distrib,← Real.exp_sum,Finset.sum_neg_distrib]
    simp [mul_pow,exp_nat_mul]
  unfold prefixE
  split_ifs with hh
  · obtain ⟨v,c⟩ := w
    rw [fresh,tensorP_apply,pack_apply,H,hi,stashRate]
    simp_rw [tune,sumE_stash,loadE,neg_add,Real.exp_add]
    ring
  · ring

lemma rate_positive (j : ℕ) (A B : Form M) : 0 ≤ stashRate A B j := by
  unfold stashRate; have := side_pos M; positivity

lemma batch_expected (A B : Form M) (x : Grid M) (j : ℕ) :
    (fresh A B j x).Ex (fun w => loadE A B w x) =
      (label B).Ex (form B) + clones j * (label A).Ex (form A) := by
  simp_rw [fresh,Ex_tensorP,loadE,Ex_add,Ex_const,Ex_finset_sum,
    Ex_pack_proj (fun _ => channel A x) _ (fun z => form A (z-x))]
  rw [ch_noise B (form B)]
  simp_rw [ch_noise A (form A)]
  simp

lemma batch_scale :
    ∀ᶠ j : ℕ in atTop, ∀ M J : ℕ, ∀ s : Scene M, ∀ f : Grid M → ℝ, ∀ x : Grid M,
      ∀ u : Update j M s.here, s.Safe j J f → (s.win u).Safe j J f →
        let A := s.fund.mood
        let B := u.next A
        (fresh A B j x).prob (fun w => temp j < loadE A B w x) ≤ 1/4 := by
  filter_upwards [h_large (100000*capA^2),hpoly (100000*capA^2) 230] with j h1 h2 M J s f x u ha hb A B
  let T := fresh A B j x
  have hA : 0 ≤ A := ha.capital.effects.nonneg
  have hB : 0 ≤ B := hb.capital.effects.nonneg
  have hT (w : Clutch j M) : 0 ≤ loadE A B w x := add_nonneg (form_nonneg hB _)
      (Finset.sum_nonneg fun i _ => form_nonneg hA _)
  let p (w : Clutch j M) : Prop := temp j < loadE A B w x
  have he := upperTail T p (fun w => loadE A B w x) hT (temp j) fun _ hx => hx.le
  let h := H j
  have hh : 1 ≤ h := H_ge j
  have hc := cap_ok; have hp : 0 < h := H_pos j
  let d := height j; have hd : 0 < d := d_pos j
  have ht : 0 < temp j := by
    have he : 0 < capA := by linarith
    change 0 < d/h^100/(capA*h)
    positivity
  let L := 2*plateErr j +100
  have hL : 0 ≤ L := by
    change 0 ≤ 2*(d/h^400)+100; positivity
  have Hx (s : Scene M) (hS : s.Safe j J f) :
      (label s.fund.mood).Ex (form s.fund.mood) ≤ capA*h*L :=
    hS.capital.effects.energy.trans (mul_le_mul_of_nonneg_right hS.capital.under hL)
  have hw :
      temp j * T.prob p ≤ capA*h*L+h^120*(capA*h*L) := by
    apply he.trans
    unfold T; rw [batch_expected,clones_eq]
    exact add_le_add (Hx (s.win u) hb) (mul_le_mul_of_nonneg_left (Hx s ha) (by positivity))
  change _ ≤ (1/4:ℝ)
  refine le_of_mul_le_mul_left (hw.trans ?_) ht
  have hP : 1 ≤ h^120 := one_le_pow₀ hh
  have HC : 0 < capA := by linarith
  change capA*h*L+h^120*(capA*h*L) ≤ d/h^100/(capA*h)*(1/4)
  have h3 : 8*capA^2*h^222*L ≤ d := by
    unfold L
    change 8*capA^2*h^222*(2*(d/h^400)+100) ≤ d
    have Hz : 100000*capA^2 ≤ h^178 := by
      change 100000*capA^2 ≤ h at h1
      exact h1.trans (by simpa using pow_le_pow_right₀ hh (by omega : 1 ≤ 178))
    have Hi : 8*capA^2*h^222 * (2*(d/h^400)) ≤ d/2 := by
      rw [show h^400=h^222*h^178 by ring]
      field_simp
      nlinarith
    rw [mul_add]
    change 100000*capA^2*h^230 ≤ d at h2
    have Hx := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hh (show 222 ≤ 230 by omega))
      (show 0 ≤ 100000*capA^2 by positivity)
    nlinarith
  calc
    _ ≤ 2*(h^120*(capA*h*L)) := by
      have h1 : 0 ≤ capA*h*L := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hP h1]
    _ ≤ _ := by field_simp <;> nlinarith

end Memory
end FourierLLogL.Dyadic.Procedure

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Procedure_Score
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Scoring surviving reference histories. We require evidence at successes only,
zeroing the score for regular successes without it. -/
open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic.Procedure
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Memory
variable {M J j : ℕ} {s : Scene M}
open scoped Classical

namespace Road

lemma score_nonneg {s : Scene M} (t : Road j M s) (m : Memory M) (x : Grid M) :
    0 ≤ score t m x := by
  induction t generalizing m x with
  | finish => change (0:ℝ)≤1; norm_num
  | push s v t ih => exact ih m x
  | fork s v t ih =>
    cases v
    · unfold score turnScore; dsimp only
      split_ifs
      · apply mul_nonneg (Law.nonneg _ _)
        unfold sampleWinner; dsimp only
        apply mul_nonneg (exp_nonneg _)
        refine Ex_nonneg _ fun z => ?_; split_ifs
        · exact ih true _ _
        · norm_num
      exact mul_nonneg (Law.nonneg _ _) (ih false _ _)
    exact ih _ _ _

private lemma total_gate {m : Memory M} (s : Scene M) (u : Update j M s.here) (f : Memory M → Grid M → ℝ)
    (hh : ∀ w : Clutch j M,
      let t := m.stash s.fund.mood (u.next s.fund.mood) w
      expU (fun x => prefixE t.profile s.here x * f t x) ≤ expU (prefixE t.profile s.here)) :
    let A := s.fund.mood; let B := u.next A
    let N := prefixE m.profile s.here
    expU (fun x => N x * sampleWinner s u m x f) ≤ exp (u.bill/8) *
      expU (fun x => N x*(fresh A B j x).prob (gate m s u)) := by
  intro A B N
  let c := exp (u.bill/8)
  let rate := stashRate A B j
  have he (x : Grid M) (w : Clutch j M) :
      N x * fresh A B j x w = rate * prefixE (stash m A B w).profile s.here x := multiply_stash _ _ _ _ _ _
  let U := uniform (Grid M)
  have step (w : Clutch j M) :
      U.Ex (fun x => N x*(fresh A B j x w * (if gate m s u w then f (stash m A B w) x else 0))) ≤
        U.Ex (fun x => N x * (fresh A B j x w * (if gate m s u w then 1 else 0))) := by
    by_cases H : gate m s u w
    · simp_rw [ite_eq_left H, ← mul_assoc,he,mul_assoc,mul_one,Ex_lmul]
      have Hh := hh w
      simp_rw [expU_ex] at Hh
      exact mul_le_mul_of_nonneg_left Hh (rate_positive _ _ _)
    simp [H]
  have H0 (x : Grid M) :
      N x*sampleWinner s u m x f =
        c*∑ w, N x*(fresh A B j x w * if gate m s u w then f (stash m A B w) x else 0) := by
    unfold sampleWinner; dsimp only
    rw [← Finset.mul_sum]; unfold Ex
    dsimp only [B,A,c]; rw [mul_left_comm]
  have H1 (x : Grid M) :
      N x*(fresh A B j x).prob (gate m s u) =
        ∑ w, N x * (fresh A B j x w * if gate m s u w then 1 else 0) := by
    unfold prob Ex; rw [Finset.mul_sum]
  simp_rw [expU_ex,H0,H1,Ex_lmul,Ex_finset_sum]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => step i) (exp_nonneg _)

lemma stake_upper :
    ∀ᶠ j : ℕ in atTop, ∀ M J : ℕ, 1000*((2:ℝ)^J) ≤ 2^M →
      ∀ (s : Scene M) (f : Grid M → ℝ) (t : Road j M s),
        Trusted J f t → ∀ m : Memory M, m.Ready j s.fund →
          let g := prefixE m.profile s.here
          expU (fun x => g x*score t m x) ≤ expU g := by
  filter_upwards [conditional_bound capA cap_ok,Fund.fund_est] with j hu hf
  intro M J hJ s f t h m he
  induction t generalizing m with
  | finish s b =>
    intro g; simp [score]
  | push s v t ih =>
    obtain ⟨ha,hb,hc,hd⟩ := h
    have hF : (s.pace v).fund = s.fund := by cases v <;> rfl
    have hP : (s.pace v).here = s.here := by cases v <;> rfl
    have HH := ih hd m (hF.symm ▸ he)
    rw [hP] at HH
    exact HH
  | fork s v t ih =>
    obtain ⟨ha,hb,hc,hd⟩ := h
    intro g
    let V := uniform (Grid M)
    cases v with
    | move =>
      let Q (b : Bool) := prefixE m.profile (s.smaller b).here
      have h1 (b : Bool) :
          V.Ex (fun x => Q b x * score (t b) m x) ≤ V.Ex (Q b) := by
        have H := ih b (hd b) m (show Ready m _ _ from he)
        simp_rw [expU_ex] at H
        exact H
      have hi (x : Grid M) :
          g x*score (.fork s .move t) m x =
            Q false x*score (t false) m x + Q true x*score (t true) m x ∧
          g x = Q false x+Q true x := by
        have hh : x∈s.here.L.block M → x∈s.here.R.block M → False :=
          fun h h' => Set.disjoint_left.mp (s.here.block_separate M) h h'
        change (g x*score (t ((step s).bit x)) m x = _ ∧ _)
        unfold g Q
        unfold prefixE
        by_cases hl : x∈s.here.L.block M <;> by_cases hr : x∈s.here.R.block M
        all_goals
          first
            | exact (hh hl hr).elim
            | have hx : x∈s.here.block M ↔ _ := Set.ext_iff.mp (block_union _ _) x
              first
              | rw [show (step s).bit x = true from decide_eq_true hr]
                simp [smaller,child,hx, hl,hr]
              | rw [show (step s).bit x = false from decide_eq_false hr]
                simp [smaller,child,hx, hl,hr]
      rw [funext (fun x => (hi x).1),funext (fun x => (hi x).2)]
      simp_rw [expU_ex,Ex_add]
      unfold V at h1
      exact add_le_add (h1 false) (h1 true)
    | ask u =>
      let A := s.fund.mood
      let B := u.next A
      have hA : 0 ≤ A := ha.capital.effects.nonneg
      let T := toss s u
      let P := T.probs
      let F (b : Bool) := score (t b)
      have HI : V.Ex (fun x => g x*F false m x) ≤ V.Ex g := by
        have H := ih false (hd _) m (show Ready _ _ _ from he)
        simp_rw [expU_ex] at H; exact H
      have HH : V.Ex (fun x => g x* sampleWinner s u m x (F true)) ≤ V.Ex g := by
        unfold V; simp_rw [← expU_ex]
        have hG := total_gate s u (F true) (m:=m) (by
          intro w; exact ih true (hd true) _ (stash_ready m (s:=s) he u hc.2.positive hA w))
        apply hG.trans
        cases H : u.regular with
        | false =>
          change u.regular=false at H
          have Hp (x : Grid M) : (fresh A B j x).prob (gate m s u)=1 := by
            unfold prob; simp [gate,H,Ex_const]
          change exp (u.bill/8) * expU (fun x => g x * (fresh A B j x).prob _) ≤ _
          simp_rw [Hp,mul_one]
          simp [Update.bill,H]
        | true =>
          have Hh : u.bill=u.credit := by simp [Update.bill,H]
          change exp (u.bill/8) * expU (fun x => g x * (fresh A B j x).prob _) ≤ _
          rw [Hh]
          by_cases hN : admissible m.profile s.here (cushion j)
          · have HE : gate m s u = u.alarm A m.current := by
              funext w; simp [gate,H,hN]; rfl
            rw [HE]
            have HP := ((hf M).2 s.fund s.here ha.capital).2
              (fun h => hb.2.1 ⟨hc.1,Or.inl h⟩) ha.within |>.1
            have Ht := hu M s.here s.fund.mood HP (by
              apply le_trans _ hJ
              gcongr
              exact pow_le_pow_right₀ (by norm_num) ha.depth_ok)
              s.actor u hc.2 H m.profile he.ordered (stash_length_bound m he ha) hN m.current
            apply le_trans (mul_le_mul_of_nonneg_left Ht (Real.exp_nonneg _))
            rw [← mul_assoc,← exp_add,add_neg_cancel,exp_zero,one_mul]
          · have Hp (x : Grid M) : (fresh A B j x).prob (gate m s u)=0 := by
              unfold gate prob
              simp [hN,H,Ex_const]
            simp_rw [Hp,mul_zero,expU_ex,Ex_const,mul_zero]
            exact Ex_nonneg _ fun i => prefixE_nonneg _ _ _
      rw [expU_ex,expU_ex]
      let R (x) := sampleWinner s u m x (F true)
      calc
        _ ≤ V.Ex fun x => P false * (g x * F false m x) + P true * (g x * R x) :=
          Ex_mono _ fun x => by
            change g x * (if u.take A x then P true*R x else P false*F false m x) ≤ _
            have h1 : 0 ≤ F false m x := score_nonneg _ _ _
            have h2 : 0 ≤ R x := by
              unfold R sampleWinner; dsimp only
              apply mul_nonneg (exp_nonneg _) (Ex_nonneg _ _)
              intro i
              split_ifs <;> first | exact score_nonneg _ _ _ | exact le_rfl
            have hG : 0 ≤ g x := prefixE_nonneg _ _ _
            split_ifs
            · rw [mul_left_comm]; exact le_add_of_nonneg_left (mul_nonneg (P.nonneg _) (mul_nonneg hG h1))
            · rw [mul_left_comm]; exact le_add_of_nonneg_right (mul_nonneg (P.nonneg _) (mul_nonneg hG h2))
        _ = P false*(V.Ex (fun x => g x*F false m x)) + P true*(V.Ex (fun x => g x*R x)) := by
          rw [Ex_add,Ex_lmul,Ex_lmul]
        _ ≤ P false*V.Ex g + P true*V.Ex g :=
          add_le_add (mul_le_mul_of_nonneg_left HI (P.nonneg _)) (mul_le_mul_of_nonneg_left HH (P.nonneg _))
        _ = _ := by rw [← add_mul,show P false + P true = 1 by simpa only [Fintype.sum_bool,add_comm] using P.total,one_mul]

end Road
end FourierLLogL.Dyadic.Procedure

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Procedure_Rating
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The score includes sizeable payments even conditional on the actual input -/

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic.Procedure
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Memory
variable {M J j : ℕ} {s : Scene M}
open scoped Classical

namespace Road

lemma temperature (m : Memory M) {f : Grid M → ℝ} (s : Scene M)
    (h : s.Safe j J f) (x : Grid M) (hh : tempered m j s x) :
    sumE m.profile x ≤ cushion j := by
  have hi : 0 < capA*H j := mul_pos (by norm_num [capA]) (H_pos _)
  have hp : 0 ≤ cushion j := by unfold cushion; have := d_pos j; positivity
  calc
    _ ≤ s.fund.uses*temp j := hh
    _ ≤ (capA*H j)*temp j := mul_le_mul_of_nonneg_right h.capital.under (div_nonneg hp hi.le)
    _ = cushion j := by unfold temp; rw [mul_comm,div_mul_cancel₀ _ hi.ne']

private lemma good_payment :
    ∀ᶠ j : ℕ in atTop, ∀ M J : ℕ, ∀ s : Scene M, ∀ m : Memory M, ∀ x : Grid M,
      ∀ f : Grid M → ℝ, ∀ u : Update j M s.here, Safe s j J f → Safe (s.win u) j J f →
      u.Good capA s.fund.mood s.actor →
      Ready m j s.fund → x∈s.here.block M → u.take s.fund.mood x → tempered m j s x →
      1/2 ≤ (fresh s.fund.mood (u.next s.fund.mood) j x).prob (fun w => gate m s u w ∧
        tempered (stash m s.fund.mood (u.next s.fund.mood) w) j (s.win u) x) := by
  filter_upwards [Memory.batch_scale,Update.quiet_scale capA cap_ok,h_large 16]
    with j hj hl hp M J s m x f u hs hw hu hm hx he ht
  let A := s.fund.mood; let B := u.next A
  let Q := fresh A B j x
  let E (w : Clutch j M) := temp j < loadE A B w x
  let L (w : Clutch j M) := u.regular=true ∧ Update.quiet u w
  have hE : Q.prob E ≤ 1/4 := hj M J s f x u hs hw
  have hL : Q.prob L ≤ 1/4 := by
    by_cases h : u.regular=true
    · have H : L= u.quiet := by simp [L,h]
      rw [H]
      refine le_trans (hl _ _ _ _ u hu h _ he) ?_
      have hh : Thermal.H j ≤ Thermal.H j ^40 := by
        have ht := pow_le_pow_right₀ (H_ge j) (show 1 ≤ 40 by omega)
        simpa using ht
      field_simp <;> linarith
    unfold prob L; simp [h, Ex_const]
  let p (w : Clutch j M) := gate m s u w ∧ tempered (stash m A B w) j (s.win u) x
  have HA := hs.capital.effects.nonneg
  have hStash w : Ready (stash m A B w) j (s.win u).fund := stash_ready m hm u hu.positive HA _
  have hR : ∀ i∈m.profile, 0 ≤ i.1 := fun i hi => (hm.ordered i hi).1
  have hU (w) (hh : ¬ E w ∧ ¬ L w) : p w := by
    let m' := stash m A B w
    have he' : tempered m' j (s.win u) x := by
      unfold tempered at *
      have Hg : loadE A B w x ≤ temp j := not_lt.mp hh.1
      unfold m'; rw [sumE_stash]
      change _+_ ≤ ((s.fund.uses+1:ℕ):ℝ)*_
      push_cast <;> linarith
    refine ⟨?_,he'⟩
    unfold gate; split
    case isTrue h1 =>
      have HX := temperature m s hs x ht
      refine ⟨⟨x,hx,HX⟩,Update.consistent_triangle u HA (y:=x) ?_ ?_
        (fun H => hh.2 ⟨h1,H⟩)⟩
      · apply le_trans _ HX
        exact form_in_past m (A,m.current) hR hm.has x
      intro i
      apply le_trans _ (temperature m' (s.win u) hw x he')
      have hz := hStash w
      apply form_in_past m' (A,w.2 i) (fun i hi => (hz.ordered i hi).1) ?_ x
      simp only [m',stash,piece,List.mem_append,List.mem_cons,List.mem_ofFn]
      exact Or.inl (Or.inr ⟨i,rfl⟩)
    trivial
  change 1/2 ≤ Q.prob p
  have H : Q.prob (fun w => ¬ p w) ≤ 1/4+1/4 := by
    apply le_trans (b:=Q.prob (fun w => E w ∨ L w))
    · exact Q.prob_mono _ _ fun w hi => by by_contra! ht; exact hi (hU _ ht)
    apply le_trans (prob_union Q E L) (add_le_add hE hL)
  rw [prob_compl] at H; linarith

lemma stake_lower :
    ∀ᶠ j : ℕ in atTop, ∀ M J : ℕ, ∀ s : Scene M, ∀ f : Grid M → ℝ,
      ∀ t : Road j M s, Trusted J f t → ∀ (m : Memory M), Ready m j s.fund →
      0 < s.mass → ∀ x : Grid M, 0 < s.actor x → tempered m j s x →
        exp (rating s (t.hike x)) ≤ t.score m x := by
  filter_upwards [good_payment] with j hj M J s f t h m ht hm x hx he
  induction t generalizing m with
  | finish s b => simp [hike,rating,membership,fee,score]
  | push s v t ih =>
    obtain ⟨ha,hb,hc,hd⟩ := h
    have hS : (s.pace v).fund=s.fund := by cases v <;> rfl
    have Hi := ih hd m (by rw [hS]; exact ht) (by rw [pace_mass]; exact hm)
      (by rw [pace_actor]; exact hx) (by unfold tempered;rw [hS]; exact he)
    rw [show rating s ((push s v t).hike x) = rating (s.pace v) (t.hike x) by
      simp [rating,hike,prepend,membership,fee,count,hS,memFee,failFee,winFee]]
    exact Hi
  | fork s v t ih =>
    have hB := branchTrusted h
    obtain ⟨hx1,hx2⟩ := Fork.branch_pos hB (x:=x) (by rw [v.source]; exact hx)
    have hx3 := (true_mass hB).mp hx1
    obtain ⟨ha,hb,hc,hd⟩ := h
    cases v with
    | move =>
      let b := (step s).bit x
      have Hi := ih b (hd b) m ht hx3 hx2 he
      change exp (rating s (((t b).hike x).prepend (.march s .move b))) ≤ _
      apply le_trans _ Hi
      dsimp only [rating]
      simp [prepend,membership,fee, count, memFee,failFee,winFee,Turn.fork,step,smaller]
    | ask u =>
      let v : Turn j s := .ask u
      let T := toss s u
      let A := s.fund.mood
      let B := u.next A
      let P := T.probs
      let Z := fresh A B j x
      have Hx (b : Bool) (hv : v.fork.bit x=b) :
          exp (rating s ((fork s v t).hike x)) =
            P b * exp (rating (v.fork.dst b) ((t b).hike x) + (if b then u.bill/8-1 else 0)) := by
        change 0 < P (v.fork.bit x) at hx1
        rw [hv] at hx1
        let w := (t b).hike x
        have Hz (b : Bool) : memFee (.march s v b) = -log (P b) := by
          cases b <;> simp only [memFee,v,winFee,failFee,surprise,zero_add,add_zero] <;> rfl
        have Heq (q : Journal j M) (b) :
            rating s (q.prepend (.march s v b)) =
              log (P b)+ (rating (v.fork.dst b) q + if b then u.bill/8-1 else 0) := by
          unfold rating membership
          rw [fee_pre,fee_pre,Hz]
          cases b
          · change (q.done.fund.bank-s.fund.bank)/8 - (- log (P false) + _) - (0+q.fee _) =
              log (P false)+((q.done.fund.bank-s.fund.bank)/8-_-_+0)
            ring
          · change (q.done.fund.bank-s.fund.bank)/8 - (- log (P true) + _) - (1+q.fee _) =
              log (P true)+((q.done.fund.bank-(s.fund.bank+u.bill))/8-_-_+(u.bill/8-1))
            ring
        have H1 :
            (fork s v t).hike x = w.prepend (.march s v b) := by
          unfold w
          let F (b : Bool) := ((t b).hike x).prepend (.march s v b)
          change F (v.fork.bit x)=F b
          exact congrArg _ hv
        rw [H1,Heq,exp_add,exp_log hx1]
      by_cases H : u.take A x
      · have hb' : v.fork.bit x=true := decide_eq_true H
        have hu' : u.Good capA A s.actor := hc.2
        have HY : x∈s.here.block M :=
          piece_support ha.within (actor_def ha.within ha.positive hm) _ hx
        let Q (w : Clutch j M) := gate m s u w ∧ tempered (stash m A B w) j (s.win u) x
        have HHq : 1/2 ≤ Z.prob Q := hj M J s m x f u ha (rootSafe (hd true)) hu' ht HY H he
        let d := exp (rating (s.win u) ((t true).hike x))
        let W (w : Clutch j M) := stash m A B w
        have HN (w) (hw : Q w) : d ≤ score (t true) (W w) x := by
          change 0 < (v.fork.dst (v.fork.bit x)).mass at hx3
          change 0 < (v.fork.dst (v.fork.bit x)).actor x at hx2
          rw [hb'] at hx3 hx2
          exact ih _ (hd _) _ (stash_ready m ht u hu'.positive ha.capital.effects.nonneg w)
            hx3 hx2 hw.2
        let M' (w : Clutch j M) := if gate m s u w then score (t true) (W w) x else 0
        have HE' : d/2 ≤ Z.Ex M' := by
          have hpos (w) : 0 ≤ M' w := by unfold M'; split_ifs; exact score_nonneg _ _ _; norm_num
          have Ht := Z.upperTail Q M' hpos d (by intro i hi; unfold M'; rw [ite_eq_left hi.1]; exact HN i hi)
          have hh : 0 ≤ d := exp_nonneg _
          nlinarith
        have Heq : exp (-1) ≤ 1/2 := by rw [exp_neg,← one_div]; exact one_div_le_one_div_of_le (by norm_num) exp_one_gt_two.le
        rw [Hx _ hb']
        change P true * exp (rating (s.win u) ((t true).hike x) + (if _ then _ else _)) ≤
          (if u.take A x then P true * (exp (u.bill/8)*Z.Ex M') else _)
        rw [ite_eq_left rfl,ite_eq_left H,exp_add,sub_eq_add_neg,exp_add]
        apply mul_le_mul_of_nonneg_left _ (P.nonneg _)
        change d * _ ≤ _
        rw [mul_left_comm]
        have hh : d * exp (-1) ≤ Z.Ex M' := by have hh : 0 ≤ d := exp_nonneg _; nlinarith
        exact mul_le_mul_of_nonneg_left hh (exp_nonneg _)
      have hb' : v.fork.bit x=false := decide_eq_false H
      change 0 < (v.fork.dst (v.fork.bit x)).mass at hx3
      change 0 < (v.fork.dst (v.fork.bit x)).actor x at hx2
      rw [hb'] at hx3 hx2
      have HX := ih false (hd false) m ht hx3 hx2 he
      rw [Hx _ hb']
      change P false * _ ≤ (if u.take A x then _ else P false * score (t false) m x)
      rw [ite_eq_right H,ite_eq_right (by decide),add_zero]
      exact mul_le_mul_of_nonneg_left HX (P.nonneg _)

end Road
end FourierLLogL.Dyadic.Procedure

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Procedure_Rare
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Weight of transfers to static processing -/
open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic.Procedure
open Law Real Node Period Compress.Params Thermal Fund Scene Fork Road Event Journal Memory

variable {M J j : ℕ} {s : Scene M}
open scoped Classical

namespace Road
lemma prior_ready (j M : ℕ) : Ready (prior M) j (initial M) := by
  constructor <;> simp [prior,initial]
lemma prior_tempered (j : ℕ) (f : Grid M → ℝ) (x) :
    tempered (prior M) j (beginPlay f true) x := by
  simp [prior,tempered,initial,beginPlay,sumE,form_zero]
lemma prior_weight (x : Grid M) : prefixE (prior M).profile root x = 1 := by
  have h : x ∈ root.block M := (mem_group _ _).mp (by rw [group_top]; exact Finset.mem_univ _)
  unfold prefixE; simp [h,tune,prior,sumE,form_zero]

theorem rating_bound :
    ∀ᶠ j : ℕ in atTop, ∀ M J : ℕ, 1000*((2:ℝ)^J) ≤ 2^M →
      ∀ f : Grid M → ℝ, (∀ x, f x ≤ exp (height j)) →
      let s := beginPlay f true
      ∀ t : Road j M s, Trusted J f t → 1/H j ≤ s.mass →
      t.expHike (fun l _ => exp (rating s l)) ≤ H j * exp (height j) := by
  filter_upwards [stake_upper,stake_lower] with j hi h M J hJ f hF s t ht hm
  have hv := rootSafe ht
  have he := H_pos j
  have hx : 0 < s.mass := lt_of_lt_of_le (by positivity : 0<1/H j) hm
  let m := prior M
  have hu : expU (t.score m) ≤ 1 := by
    have H := hi M J hJ _ f t ht m (prior_ready j M)
    have HC : prefixE m.profile s.here = fun _ => 1 := funext prior_weight
    simp_rw [HC,one_mul,expU_ex,Ex_const] at H
    exact (expU_ex _).le.trans H
  let F := fun x => t.score m x
  have HX (x) : s.actor x ≤ (H j * exp (height j))* side M := by
    have H := mass_actor (s:=s) hv.within hv.positive x
    have HH : x∈s.here.block M := (mem_group _ _).mp (by
      change x∈root.group M; rw [group_top]; exact Finset.mem_univ _)
    rw [dice_apply hv.within,ite_eq_left HH,show s.here=root from rfl,len_top,inv_one,mul_one] at H
    apply le_of_mul_le_mul_left _ hx
    have h0 := side_pos M; have h1 := exp_pos (height j)
    calc
      _ ≤ side M*exp (height j) :=
        H.le.trans (mul_le_mul_of_nonneg_left (hF _) h0.le)
      _ = (1/Thermal.H j)*(Thermal.H j*exp (height j)*side M) := by field_simp
      _ ≤ _ := by gcongr
  have HN : s.actor.Ex F ≤ H j* exp (height j) := calc
    _ ≤ ∑ i, Thermal.H j * exp (height j) * side M * F i :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (HX _) (score_nonneg _ _ _)
    _ = (H j * exp (height j)) * expU F := by
      simp [expU,smul_eq_mul,Finset.mul_sum,mul_assoc]
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hu
  unfold expHike
  apply le_trans _ HN
  exact Ex_mono_mem _ fun x hh =>
    h M J s f t ht m (prior_ready _ _) hx x hh (prior_tempered _ _ _)

theorem rare :
    ∀ᶠ j : ℕ in atTop, ∀ M J : ℕ, 1000*((2:ℝ)^J) ≤ 2^M →
      ∀ f : Grid M → ℝ, (∀ x, f x ≤ exp (height j)) →
      let s := beginPlay f true
      ∀ t : Road j M s, Trusted J f t → 1/H j ≤ s.mass →
      s.actor.prob (fun x => (t.hike x).froze = true) ≤ 1/H j^10 := by
  classical
  let C := limitC
  have hC : 1 ≤ C := by unfold C limitC; norm_num
  filter_upwards [rating_bound,mem_budget,log_mass_budget,hpoly capA 1,hpoly (1000*C) 11]
    with j hi hh h ht h' M J hJ f hx s t hT hm
  let a := H j; let d := height j
  have he : 1 ≤ a := H_ge _
  have hp : 0 < a := H_pos _
  have hd : 0 < d := d_pos _
  let Q := s.actor
  have hM : 0 < s.mass := lt_of_lt_of_le (by positivity : 0<1/a) hm
  let V (x : Grid M) := (t.hike x).membership
  let W (x : Grid M) := max (-log (t.hike x).done.mass) 0
  let Y (x : Grid M) := rating s (t.hike x)
  have HE (x : Grid M) (hv : 0 < Q x) :
      (if (t.hike x).froze = true then (1:ℝ) else 0) ≤
        (V x^2+W x^2)*(d^2)⁻¹ + exp (-4*d)*exp (Y x) := by
    split_ifs with H
    · obtain ⟨h1,h2,h3,h4,h5,H6⟩ := final_sound hT hM hv
      rcases (h2 H).2 with Hh|Hh
      · by_cases HB : d ≤ V x
        · apply le_trans (b:=(V x^2+W x^2)*(d^2)⁻¹)
          · rw [← div_eq_mul_inv]
            apply (le_div_iff₀ (by positivity)).mpr; nlinarith [sq_nonneg (W x)]
          linarith [show 0 ≤ exp (-4*d)*exp (Y x) by positivity]
        apply le_trans (b:= exp (-4*d)*exp (Y x))
        · rw [←exp_add]
          apply one_le_exp
          unfold Y rating
          have hX := h1.capital.under
          rw [pow_one] at ht
          change capA*a ≤ d at ht
          change 1000*d < _ at Hh
          change -4*d+(((_-0)/8 - V x)-_) ≥ 0
          rw [show s.fund.uses=0 from rfl,Nat.cast_zero] at h5
          unfold a d at *; unfold V at *; linarith
        exact le_add_of_nonneg_left (by positivity)
      · apply le_trans (b:=(V x^2+W x^2)*(d^2)⁻¹)
        · unfold W
          let v := log (t.hike x).done.mass
          have he' : d ≤ max (-v) 0 := by
            apply le_trans _ (le_max_left _ _)
            have hh := log_lt_log h3 Hh
            rw [Real.log_exp] at hh
            unfold v d; linarith
          rw [← div_eq_mul_inv]
          apply (le_div_iff₀ (by positivity)).mpr
          change _ ≤ _+max (-v) 0 ^2
          nlinarith [sq_nonneg (V x)]
        linarith [show 0 ≤ exp (-4*d)*exp (Y x) by positivity]
    positivity
  have hV : Q.Ex (fun x => V x^2) ≤ (C*a)^2 := (hh M J s f t hT hM).1
  have hW : Q.Ex (fun x => W x^2) ≤ (10*C*a)^2 := h M J s f t hT hm
  have hY : Q.Ex (fun x => exp (Y x)) ≤ a * exp d := hi M J hJ f hx t hT hm
  have hZ := Q.Ex_mono_mem HE
  have HH :
      (Q.Ex (fun x => V x^2) + Q.Ex (fun x => W x^2))*(d^2)⁻¹ ≤ (1/2)/a^10 := by
    have Hp := add_le_add hV hW
    refine (mul_le_mul_of_nonneg_right Hp (by positivity)).trans ?_
    change 1000*C*a^11 ≤ d at h'
    have hv : 1000*C*a^6 ≤ d :=
      (calc
       _ ≤ 1000*C*a^11 := by gcongr; norm_num
       _ ≤ _ := h')
    rw [← div_eq_mul_inv]
    field_simp
    nlinarith [show 0 ≤ C*a^6 by positivity,
      pow_le_pow_left₀ (show 0 ≤ 1000*C*a^6 by positivity) hv 2]
  have HY : exp (-4*d)*Q.Ex (fun x => exp (Y x)) ≤ (1/2)/a^10 := by
    change 1000*C*a^11 ≤ d at h'
    calc
      _ ≤ exp (-4*d)*(a*exp d) := mul_le_mul_of_nonneg_left hY (exp_nonneg _)
      _ = a*(exp (3*d))⁻¹ := by
        rw [mul_left_comm,←exp_add,←Real.exp_neg]; congr 2; ring
      _ ≤ _ := by
        rw [← div_eq_mul_inv]
        apply (div_le_div_iff₀ (exp_pos _) (by positivity)).mpr
        have hz := add_one_le_exp (3*d)
        nlinarith [show 0 ≤ a^11 by positivity]
  unfold prob

  have HZ : Q.prob (fun x => (t.hike x).froze=true)=
      Q.Ex (fun x => if (t.hike x).froze=true then 1 else 0) := by rw [prob_eq]; simp [Ex]
  change Q.prob _ ≤ _
  rw [HZ]
  rw [Ex_add,Ex_mul,Ex_add,Ex_lmul] at hZ
  apply hZ.trans
  apply (add_le_add HH HY).trans
  exact le_of_eq (by unfold a; ring)

end Road
end FourierLLogL.Dyadic.Procedure

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Assembly_Weighted
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # The uniform output path -/

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section

namespace OAI

namespace FourierLLogL.Dyadic.Procedure.Paths
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Wire Pulse Thread Capture Chart Snapshot
variable {M j J : ℕ} {s q : Scene M} {f : Grid M → ℝ}
open scoped Classical


namespace CastShow
open Troupe

lemma burn_rate :
    ∀ᶠ j : ℕ in atTop, ∀ M J : ℕ, 1000*((2:ℝ)^J) ≤ 2^M →
      ∀ f : Grid M → ℝ, (∀ x, f x ≤ exp (height j)) →
      let s := beginPlay f true
      ∀ t : Road j M s, Trusted J f t → 1/Thermal.H j ≤ s.mass →
        coldFee t ≤ 10^220*height j := by
  filter_upwards [rare,log_mass_budget,hpoly 1 4] with j h1 h2 hd M J hm f hf s t h hh
  let a := Thermal.H j; let d := height j; let P := s.actor
  let c := 10*limitC
  have hp : 1 ≤ a := H_ge j
  have ha : 0 < a := H_pos j
  have he : a^4 ≤ d := by simpa using hd
  have hD : 1 ≤ d := one_le_pow₀ (by norm_num)
  let k (x : Grid M) := t.hike x
  let w (x : Grid M) := if (k x).froze then (1:ℝ) else 0
  let y (x : Grid M) := drought (k x).done.mass
  have HX : P.Ex w ≤ 1/a^10 := by
    apply le_trans _ (h1 M J hm f hf t h hh)
    apply Ex_mono; intro x; unfold w
    cases he : (k x).froze <;> simp_all only [k,Bool.false_eq_true,↓reduceIte,le_refl]
  have HH : P.Ex (fun i => y i^2) ≤ (c*a)^2 := h2 M J s f t h hh
  let L := fun i => w i*y i
  let K := fun i => w i*y i^2
  have hw (i) : w i ≤ 1 ∧ w i^2=w i := by unfold w; split <;> norm_num
  have H : P.Ex K ≤ (c*a)^2 := le_trans (Ex_mono _ fun i =>
    mul_le_of_le_one_left (sq_nonneg (y i)) (hw _).1) HH
  have HC : P.Ex L ≤ c := by
    have Heq := Law.sq_Ex_mul P w y
    simp_rw [(hw _).2] at Heq
    have HJ : P.Ex w * P.Ex (fun i => y i^2) ≤ (1/a^10)*(c*a)^2 :=
      mul_le_mul HX HH (Ex_nonneg _ (fun _ => sq_nonneg _)) (by positivity)
    have HF : (1/a^10)*(c*a)^2 ≤ c^2 := by
      apply le_trans (b:=(1/a^2)*(c*a)^2)
      · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hp (by omega))
      exact le_of_eq (by field_simp)
    change (P.Ex L)^2 ≤ _ at Heq
    have hP : 0 < c := by unfold c limitC; norm_num
    nlinarith
  have heq (x : Grid M) : coldLump (k x) =
      10^150* ((a+1)*(d+2)*w x+(a+d+3)*L x+K x) := by
    unfold coldLump chargeStatic
    unfold L K w y
    split_ifs <;> unfold d a <;> ring
  unfold coldFee expHike
  change P.Ex (fun i => coldLump (k i)) ≤ 10^220*d
  simp_rw [heq,Ex_lmul,Ex_add,Ex_lmul]
  have HR : a ≤ d := le_trans (by simpa using pow_le_pow_right₀ hp (by omega : 1≤4)) he
  have Hs : a^2 ≤ d := le_trans (pow_le_pow_right₀ hp (by omega)) he
  have HS : (a+1)*(d+2)*P.Ex w ≤ 6*d :=
    le_trans (mul_le_mul_of_nonneg_left HX (by positivity)) (by
      have H : 1/a^10 ≤ 1/a := one_div_le_one_div_of_le ha (by simpa using pow_le_pow_right₀ hp (by omega : 1≤10))
      apply (mul_le_mul_of_nonneg_left H (show 0 ≤ (a+1)*(d+2) by positivity)).trans
      rw [mul_one_div]
      apply (div_le_iff₀ ha).mpr; nlinarith)
  have HT : (a+d+3)*P.Ex L ≤ 5*d*c :=
    le_trans (mul_le_mul_of_nonneg_left HC (by positivity)) (by
      have H : 0 ≤ c := by unfold c limitC; norm_num
      nlinarith)
  unfold c limitC at *
  nlinarith

lemma grossOur_oai :
    ∀ᶠ j : ℕ in atTop, ∀ M J : ℕ, 1000*((2:ℝ)^J) ≤ 2^M →
      ∀ f : Grid M → ℝ, (∀ x, f x ≤ exp (height j)) →
      let s := beginPlay f true
      ∀ t : Play j M s, t.Follows J f → 1/Thermal.H j ≤ s.mass →
        yieldA t ≤ s.mass*(10^221*height j) := by
  filter_upwards [cost_overall,burn_rate,upper_total,frostCompare] with j h1 h2 h3 h4 M J hC f hf s t h hm
  have H := traced t false h
  have HP := (Play.first h).mass_lower
  let v := trace false t
  have hE := h1 M J f s t h hf
  rw [due_restart rfl,add_zero] at hE
  apply le_trans hE (mul_le_mul_of_nonneg_left ?_ HP)
  have hc := h2 M J hC f hf v H hm
  have he := h3 M J f hf v H hm
  have HH := short_trace_bound t h rfl
  apply (h4 M J f s t h rfl).trans
  change v.flatFee billOf ≤ v.flatFee upperFare at HH
  change v.flatFee billOf+coldFee v ≤ _
  linarith [d_pos j]

end CastShow


end FourierLLogL.Dyadic.Procedure.Paths

end OAI
end
end

theorem solution : type_of% @OAI.FourierLLogL.Dyadic.Procedure.Paths.CastShow.grossOur_oai := @OAI.FourierLLogL.Dyadic.Procedure.Paths.CastShow.grossOur_oai
