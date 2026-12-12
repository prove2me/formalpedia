-- Prove2me | solution 1 for DynStochMatching.Reward.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-12T19:12:14.480503+00:00
-- url     : https://prove2.me/submissions/af211ad0-3cc4-4013-8516-171753ce54e4

import Mathlib
import Definitions.hex_ee.hex_5b.Def_DynStochMatching_Reward_Algorithm
import Definitions.hex_ba.hex_8f.Def_DynStochMatching_Reward_Compatibility
import Definitions.hex_4a.hex_c5.Def_DynStochMatching_Reward_Counts

section

namespace DynStochMatching.Reward
namespace LP
open Matrix MatousekLP.BFS
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option linter.all false
noncomputable section
variable {n : ℕ} (D : Instance n)
abbrev V (n : ℕ) := Fin (n*n+(n+n*n)) → ℝ
def proj (v : V n) : Flow n :=
  ⟨fun i j => v (columnEquiv n (.inl (i,j))),fun i => v (columnEquiv n (.inr (.inl i))),fun _ => 0⟩
def slack (v : V n) (i j : Fin n) : ℝ := v (columnEquiv n (.inr (.inr (i,j))))

lemma dot_expand (f v : V n) :
    f ⬝ᵥ v = (∑ i, ∑ j, f (columnEquiv n (.inl (i,j))) * (proj v).edge i j) +
    ((∑ i, f (columnEquiv n (.inr (.inl i))) * (proj v).abandon i) +
      ∑ i, ∑ j, f (columnEquiv n (.inr (.inr (i,j)))) * slack v i j) := by
  rw [dotProduct,← Equiv.sum_comp (columnEquiv n)]
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,proj,slack]

lemma dot_obj (v : V n) :
    (rbProgram D).objective ⬝ᵥ v = flowReward D (proj v) := by
  erw [dot_expand (n:=n)]
  simp [rbProgram,flowReward]

lemma row_bal (v : V n) (i : Fin n) :
    ((rbProgram D).matrix *ᵥ v) (rowEquiv n (.inl i)) =
      incoming (proj v) i + outgoing (proj v) i + (proj v).abandon i := by
  simp only [mulVec];erw [dot_expand (n:=n)]
  simp [rbProgram,rbCoefficient,add_mul,Finset.sum_add_distrib,ite_mul,incoming,outgoing]
  ring

def residual (i j : Fin n) (x : Flow n) :=
  match D.lifetime i with
  | .immediate => -x.edge i j
  | .exponential μ _ => D.arrivalRate j * x.abandon i - μ * x.edge i j

lemma row_rate (v : V n) (i j : Fin n) :
    ((rbProgram D).matrix *ᵥ v) (rowEquiv n (.inr (i,j))) =
      slack v i j - residual D i j (proj v) := by
  simp only [mulVec];erw [dot_expand (n:=n)]
  cases hl : D.lifetime i <;>
    simp [rbProgram,rbCoefficient,ite_mul,ite_and,residual,hl] <;> ring


lemma equations (v : V n) :
    (rbProgram D).matrix *ᵥ v = (rbProgram D).rhs ↔
    (∀ i, incoming (proj v) i + outgoing (proj v) i + (proj v).abandon i = D.arrivalRate i) ∧
    (∀ i j, slack v i j = residual D i j (proj v)) := by
  constructor
  · intro h
    constructor
    · intro i
      rw [← row_bal D v i,h];simp [rbProgram]
    · intro i j
      rw [← sub_eq_zero,← row_rate D v i j,h]
      simp [rbProgram]
  · rintro ⟨a,b⟩
    funext r
    obtain ⟨i,rfl⟩ := (rowEquiv n).surjective r
    rcases i with i|⟨i,j⟩
    · rw [row_bal,a];simp [rbProgram]
    · rw [row_rate,b];simp [rbProgram]

lemma project {v : V n} (hf : (rbProgram D).feasible v) : rbFeasible D (proj v) := by
  obtain ⟨he,hv⟩ := hf
  obtain ⟨hbal,hsl⟩ := (equations D v).mp he
  have edge (i j) : 0 ≤ (proj v).edge i j := hv _
  refine ⟨edge,fun i => hv _,hbal,fun i j => ?_, fun _ => rfl⟩
  have h : 0 ≤ residual D i j (proj v) := hsl i j ▸ (show 0 ≤ slack v i j from hv _)
  cases hL : D.lifetime i <;> simp only [residual,hL,rateConstraint] at h ⊢
  · exact sub_nonneg.mp h
  exact le_antisymm (neg_nonneg.mp h) (edge i j)

def vector (x : Flow n) : V n := fun k => match (columnEquiv n).symm k with
  | .inl (i,j) => x.edge i j
  | .inr (.inl i) => x.abandon i
  | .inr (.inr (i,j)) => residual D i j x

lemma retract {x : Flow n} (hx : rbFeasible D x) : proj (vector D x) = x := by
  rcases x with ⟨e,a,u⟩
  have : u = fun _ => 0 := funext hx.2.2.2.2
  subst u;simp [proj,vector]


lemma lift {x : Flow n} (hx : rbFeasible D x) : (rbProgram D).feasible (vector D x) := by
  constructor
  · apply (equations D _).mpr
    rw [retract D hx]
    refine ⟨hx.2.2.1,fun i j => ?_⟩
    simp [slack,vector]
  intro k
  change 0 ≤ vector D x k
  obtain ⟨a,rfl⟩ := (columnEquiv n).surjective k
  rcases a with ⟨i,j⟩|i|⟨i,j⟩
  · simpa [vector] using hx.1 i j
  · simpa [vector] using hx.2.1 i
  have h := hx.2.2.2.1 i j
  cases hl : D.lifetime i <;> simp [vector,residual,rateConstraint,hl] at h ⊢ <;> linarith

def empty : Flow n := ⟨fun _ _ => 0,D.arrivalRate,fun _ => 0⟩
lemma empty_ok : rbFeasible D (empty D) := by
  refine ⟨fun _ _ => le_rfl, fun i => (D.positive i).le,fun i => ?_,fun i j => ?_,fun _ => rfl⟩
  · simp [empty,incoming,outgoing]
  cases D.lifetime i <;> simp [rateConstraint,empty, (mul_pos (D.positive j) (D.positive i)).le]

variable {D}
lemma in_nn {x : Flow n} (he : ∀ i j, 0 ≤ x.edge i j) (j : Fin n) : 0 ≤ incoming x j :=
  Finset.sum_nonneg fun i _ => he i j

lemma out_nn {x : Flow n} (he : ∀ i j, 0 ≤ x.edge i j) (i : Fin n) : 0 ≤ outgoing x i :=
  Finset.sum_nonneg fun j _ => he i j

lemma cap {x : Flow n} (hx : rbFeasible D x) (i j : Fin n) : x.edge i j ≤ D.arrivalRate i := by
  have h : x.edge i j ≤ outgoing x i := Finset.single_le_sum (fun k _ => hx.1 i k) (Finset.mem_univ j)
  linarith [hx.2.2.1 i,hx.2.1 i,in_nn hx.1 i]

variable (D)
lemma bounded : IsBoundedAbove (rbProgram D).matrix (rbProgram D).rhs (rbProgram D).objective := by
  refine ⟨∑ i, ∑ j, |D.reward i j| * D.arrivalRate i,fun v hv => ?_⟩
  rw [dot_obj D v,flowReward]
  have h := project D hv
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    mul_le_mul (le_abs_self _) (cap h i j) (h.1 i j) (abs_nonneg _)

lemma optimal (O : LinearOracle) :
    rbFeasible D (solveRB O D) ∧ ∀ y, rbFeasible D y → flowReward D y ≤ flowReward D (solveRB O D) := by
  have h := O.correct (rbProgram D) ⟨_,lift D (empty_ok D)⟩ (bounded D)
  refine ⟨project D h.1,fun y hy => ?_⟩
  have h1 := h.2 _ (lift D hy)
  erw [dot_obj D, dot_obj D (O.solve (rbProgram D)),retract D hy] at h1
  exact h1

lemma optval (O : LinearOracle) : rbValue D = (flowReward D (solveRB O D) : EReal) := by
  apply le_antisymm
  · apply iSup_le
    intro y
    exact EReal.coe_le_coe_iff.mpr ((optimal D O).2 _ y.property)
  exact le_iSup (fun y : {x : Flow n // rbFeasible D x} => (flowReward D y.val : EReal))
    ⟨_,(optimal D O).1⟩
end
end LP
end DynStochMatching.Reward
end
section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical
namespace DynCore
open DynStochMatching.Reward
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1000000
noncomputable section


variable {n : ℕ}
abbrev Active (n : ℕ) := Fin n × Fin n

def labelRate (D : Instance n) (x : Flow n) (i : Fin n) (lab : VertexLabel) : ℝ :=
  D.arrivalRate i * (((expMeasure 1).prod (expMeasure 1))
    {p | labelVertex D x i (Real.exp (-p.1)) (Real.exp (-p.2)) = lab}).toReal

def aRate (D : Instance n) (x : Flow n) (a : Active n) : ℝ :=
  labelRate D x a.1 (.active a.2.val)

def candidates (x : Flow n) (j : Fin n) (B : Finset (Fin n)) : Finset (Active n) :=
  Finset.univ.filter fun a => a.1 ∈ B ∧ a.2.val < (support x a.1).length ∧
    j ∈ compatibility x a.1 a.2.val

structure Quality (D : Instance n) (x : Flow n) : Prop where
  edge : ∀ i j, 0 ≤ x.edge i j
  incoming_le : ∀ j, incoming x j ≤ passiveRate x j
  reward : ∀ i j, 0 < x.edge i j → 0 ≤ D.reward i j
  death : ∀ i j, 0 < x.edge i j → 0 < finiteDeathRate (D.lifetime i)
  passive : ∀ j, labelRate D x j .passive = passiveRate x j
  mass : ∀ j B, (∑ i ∈ B, x.edge i j) ≤ passiveRate x j *
      ∑ a ∈ candidates x j B, aRate D x a / decompositionDenominator D x a.1 a.2.val

structure Guarantee (D : Instance n) (x : Flow n) : Prop where
  quality : Quality D x
  general : rbValue D ≤ ((4 * flowReward D x : ℝ) : EReal)
  bip : (∃ side, IsBipartition D side) → rbValue D ≤ ((2 * flowReward D x : ℝ) : EReal)
  asym : (∃ side, IsAsymmetric D side) → rbValue D ≤ ((flowReward D x : ℝ) : EReal)

abbrev State (n : ℕ) := Fin n → ℕ
abbrev Batch (n : ℕ) := Fin n → Fin n → ℕ
def deg (b : Batch n) (i : Fin n) := (∑ j, b i j) + ∑ j, b j i
def earn (D : Instance n) (b : Batch n) : ℝ := ∑ i, ∑ j, D.reward i j * b i j

def normal (D : Instance n) (s : State n) : State n :=
  fun i => if D.lifetime i = .immediate then 0 else s i
def residual (D : Instance n) (s : State n) (b : Batch n) := normal D (s - deg b)
def incr {α : Type} [DecidableEq α] (s : α → ℕ) (i : α) := Function.update s i (s i + 1)
def decr {α : Type} [DecidableEq α] (s : α → ℕ) (i : α) := Function.update s i (s i - 1)
def gen (D : Instance n) (V : State n → ℝ) (s : State n) : ℝ :=
  (∑ i, D.arrivalRate i * (V (incr s i) - V s)) +
  ∑ i, finiteDeathRate (D.lifetime i) * s i * (V (decr s i) - V s)

structure Bellman (D : Instance n) where
  g : ℝ
  V : State n → ℝ
  R : ℝ
  rule : State n → Batch n
  zero : V 0 = 0
  nonneg : 0 ≤ R
  lip : ∀ s i, V s ≤ V (incr s i) ∧ V (incr s i) ≤ V s + R
  wait : ∀ s, normal D s = s → gen D V s ≤ g
  act : ∀ s b, deg b ≤ s → earn D b + V (residual D s b) ≤ V s
  legal : ∀ s, deg (rule s) ≤ s
  tight : ∀ s, earn D (rule s) + V (residual D s (rule s)) = V s
  next : ∀ s, gen D V (residual D s (rule s)) = g
  init : gen D V 0 = g

end
end DynCore
end
section
open DynStochMatching.Reward DynStochMatching.Reward.LP
open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
noncomputable section
namespace DynCore
namespace Static
set_option maxHeartbeats 1000000
set_option linter.all false
variable {n : ℕ} {D : Instance n} {x : Flow n}

def allowed (D : Instance n) (x : Flow n) (i j : Fin n) := if 0 ≤ D.reward i j then x.edge i j else 0

lemma opt_pos (O : LinearOracle) (D : Instance n) (i j : Fin n) (hij : 0 < (solveRB O D).edge i j) :
    0 ≤ D.reward i j := by
  let u := solveRB O D
  obtain ⟨h,ho⟩ := optimal D O
  change rbFeasible D u at h
  let v : Flow n := ⟨allowed D u,fun i => 0,fun i => 0⟩
  let y : Flow n := ⟨v.edge,fun i => D.arrivalRate i - incoming v i - outgoing v i,fun _ => 0⟩
  have le (a b) : y.edge a b ≤ u.edge a b := by
    change allowed _ _ a b ≤ _
    unfold allowed;split
    · exact le_rfl
    exact h.1 _ _
  have ge (a b) : 0 ≤ y.edge a b := by
    change 0 ≤ allowed _ _ a b
    unfold allowed;split
    · exact h.1 _ _
    exact le_rfl
  have ha (a) : u.abandon a ≤ y.abandon a := by
    have hl : incoming v a ≤ incoming u a := Finset.sum_le_sum fun b _ => le b a
    have hr : outgoing v a ≤ outgoing u a := Finset.sum_le_sum fun b _ => le a b
    change _ ≤ D.arrivalRate a - incoming v a - outgoing v a
    linarith [h.2.2.1 a]
  have hy : rbFeasible D y := by
    refine ⟨ge,fun a => (h.2.1 _).trans (ha a),?_,?_,fun _ => rfl⟩
    · intro a
      change incoming v a + outgoing v a + (D.arrivalRate a - incoming v a - outgoing v a)=_
      ring
    intro a b
    have ht := h.2.2.2.1 a b
    cases e : D.lifetime a with
    | immediate =>
      rw [e] at ht
      change u.edge a b=0 at ht
      exact le_antisymm ((le a b).trans ht.le) (ge a b)
    | exponential μ hp =>
      rw [e] at ht
      exact (mul_le_mul_of_nonneg_left (le a b) hp.le).trans
        (le_trans ht (mul_le_mul_of_nonneg_left (ha a) (D.positive b).le))
  by_contra! hn
  apply not_lt_of_ge (ho y hy)
  have he (a b) : D.reward a b * u.edge a b ≤ D.reward a b * y.edge a b := by
    change _ ≤ _ * allowed D u a b
    unfold allowed;split
    · exact le_rfl
    · rw [mul_zero];exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (h.1 a b)
  unfold flowReward
  apply Finset.sum_lt_sum (fun a _ => Finset.sum_le_sum (fun b _ => he a b))
  refine ⟨i,Finset.mem_univ _,Finset.sum_lt_sum (fun b _ => he i b) ⟨j,Finset.mem_univ _,?_⟩⟩
  change _ < D.reward i j * allowed D u i j
  rw [allowed,if_neg (not_le_of_gt hn),mul_zero]
  exact mul_neg_of_neg_of_pos hn hij

lemma quarter (h : rbFeasible D x) : qbFeasible D (quarterFlow D x) ∧
    flowReward D x = 4*flowReward D (quarterFlow D x) := by
  have hi (i) : incoming (quarterFlow D x) i=incoming x i/4 := by
    simp [incoming,quarterFlow,Finset.sum_div]
  have he (i) : outgoing (quarterFlow D x) i=outgoing x i/4 := by
    simp [outgoing,quarterFlow,Finset.sum_div]
  have hp (i) : passiveRate (quarterFlow D x) i=D.arrivalRate i/2 := by
    change D.arrivalRate i/2 - incoming x i/4 + incoming (quarterFlow D x) i=_
    rw [hi];ring
  constructor
  · refine ⟨fun i j => div_nonneg (h.1 i j) (by norm_num : (0:ℝ) ≤ 4),?_,?_,?_⟩
    · intro i
      simp only [quarterFlow]
      constructor <;> linarith [h.2.2.1 i,h.2.1 i,in_nn h.1 i,out_nn h.1 i]
    · intro i;rw [hi,he];simp only [quarterFlow];ring
    · intro i j
      have h1 := h.2.2.2.1 i j
      have h2 : x.abandon i ≤ D.arrivalRate i - outgoing x i/2 := by
        linarith [h.2.2.1 i,in_nn h.1 i,out_nn h.1 i]
      rw [hp]
      cases e : D.lifetime i <;> simp only [e,rateConstraint,quarterFlow] at h1 ⊢
      · linarith [mul_le_mul_of_nonneg_left h2 (D.positive j).le]
      · rw [h1,zero_div]
  · simp only [flowReward,quarterFlow,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma bip (h : rbFeasible D x) (s : Fin n → Bool) : qbFeasible D (bipartiteFlow D x s) ∧
    flowReward D (bipartiteFlow D x s)=directedReward D x s := by
  let y := bipartiteFlow D x s
  have hl (i j) : y.edge i j ≤ x.edge i j := by
    simp only [y,bipartiteFlow];split <;> first | exact le_rfl | exact h.1 i j
  have ha (i) : 0 ≤ y.abandon i ∧ y.abandon i ≤ x.abandon i := by
    simp only [y,bipartiteFlow];split <;> simp [h.2.1 i]
  have eq (i) : y.unused i = D.arrivalRate i - y.abandon i - incoming y i - outgoing y i := rfl
  constructor
  · change qbFeasible D y
    refine ⟨?_,?_,?_,?_⟩
    · intro i j;simp only [y,bipartiteFlow];split <;> first | exact h.1 i j | exact le_rfl
    · intro i
      have l : incoming y i ≤ incoming x i := Finset.sum_le_sum fun j _ => hl j i
      have r : outgoing y i ≤ outgoing x i := Finset.sum_le_sum fun j _ => hl i j
      exact ⟨(ha i).1,by rw [eq];linarith [(ha i).2,h.2.2.1 i]⟩
    · intro i;rw [eq];ring
    intro i j
    by_cases he : s i = true ∧ s j = false
    · have po : outgoing y j=0 := by simp [y,outgoing,bipartiteFlow,he.2]
      have hp : passiveRate y j=D.arrivalRate j := by
        change y.unused j+incoming y j=_
        rw [eq,po,show y.abandon j=0 by simp [y,bipartiteFlow,he.2]];ring
      rw [hp];simpa [y,bipartiteFlow,he.1,he.2] using h.2.2.2.1 i j
    · have hj : 0 ≤ passiveRate y j := by
        change 0 ≤ y.unused j+incoming y j
        rw [eq]
        have r : outgoing y j ≤ outgoing x j := Finset.sum_le_sum fun k _ => hl j k
        linarith [h.2.2.1 j,(ha j).2,in_nn h.1 j]
      rw [show y.edge i j=0 by simp [y,bipartiteFlow,he]]
      cases D.lifetime i <;> simp [rateConstraint,mul_nonneg hj (ha i).1]
  · simp [flowReward,bipartiteFlow,directedReward,mul_ite]
end Static
end DynCore
end
end
section
open DynStochMatching.Reward DynStochMatching.Reward.LP
open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
noncomputable section
namespace DynCore
namespace Static
set_option maxHeartbeats 1000000
set_option linter.all false
variable {n : ℕ} {D : Instance n} {x : Flow n}

lemma canonical :
    match canonicalPartition D with
    | none => ¬ ∃ s, IsBipartition D s
    | some s => IsBipartition D s := by
  unfold canonicalPartition
  cases h : (List.range (2^n)).find? (fun k => decide (IsBipartition D (fun i => k.testBit i.val))) with
  | some k => have hh := List.find?_some h; exact of_decide_eq_true hh
  | none =>
    change ¬ ∃ s, IsBipartition D s
    rintro ⟨s,hs⟩
    let a := List.ofFn s
    let v := BitVec.ofBoolListLE a
    have hv : v.toNat < 2^n := by simpa [a] using v.isLt
    have he : (fun i : Fin n => v.toNat.testBit i.val) = s := by
      funext i
      change v.getLsbD i.val=_
      rw [BitVec.getLsbD_ofBoolListLE]
      simp [a,List.getD]
    apply List.find?_eq_none.mp h _ (List.mem_range.mpr hv)
    exact decide_eq_true (he.symm ▸ hs : IsBipartition D (fun i : Fin n => v.toNat.testBit i.val))

lemma directed_half (x : Flow n) {s : Fin n → Bool} (hs : IsBipartition D s) :
    flowReward D x ≤ 2*directedReward D x (orientSide D x s) := by
  have h : flowReward D x=directedReward D x s + directedReward D x (fun i => !(s i)) := by
    unfold flowReward directedReward
    rw [←Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [←Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases e : D.reward i j=0
    · simp [e]
    have := hs i j e
    cases hi : s i <;> cases hj : s j <;> simp_all
  unfold orientSide
  split <;> linarith

lemma finite_eq {s : Fin n → Bool} (hs : IsAsymmetric D s) : finiteSide D = s := by
  funext i
  cases h : s i with
  | true =>
    obtain ⟨μ,hμ,e⟩ := (hs.2 i).2 h
    simp [finiteSide,e]
  | false => simp [finiteSide,(hs.2 i).1 h]

lemma direct_all (h : rbFeasible D x) {s : Fin n → Bool} (hs : IsAsymmetric D s) :
    directedReward D x (finiteSide D) = flowReward D x := by
  rw [finite_eq hs]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases he : D.reward i j = 0
  · simp [he]
  have hne := hs.1 i j he
  cases hi : s i with
  | true => simp [hi,show s j=false by cases hj : s j <;> simp_all]
  | false =>
    have ht := h.2.2.2.1 i j
    rw [(hs.2 i).1 hi] at ht
    change x.edge i j=0 at ht
    simp [ht]

lemma no_edges (h : IsOrdinary D) {s : Fin n → Bool} (hs : IsAsymmetric D s) (x : Flow n) :
    flowReward D x=0 := by
  have ht (i) : s i=true := by
    obtain ⟨μ,hμ,e⟩ := h i
    cases hi : s i
    · rw [(hs.2 i).1 hi] at e;cases e
    rfl
  have he (i j) : D.reward i j=0 := by
    by_contra hn
    exact hs.1 i j hn ((ht i).trans (ht j).symm)
  simp [flowReward,he]

structure Selected (D : Instance n) (x : Flow n) : Prop where
  qb : qbFeasible D x
  pos : ∀ i j, 0 < x.edge i j → 0 ≤ D.reward i j
  gen : rbValue D ≤ ((4*flowReward D x : ℝ) : EReal)
  bip : (∃ s, IsBipartition D s) → rbValue D ≤ ((2*flowReward D x : ℝ) : EReal)
  asym : (∃ s, IsAsymmetric D s) → rbValue D ≤ ((flowReward D x : ℝ) : EReal)

lemma select (O : LinearOracle) (D : Instance n) (h : sourceDomain D) : Selected D (chosenFlow O D) := by
  let u := solveRB O D
  have hu : rbFeasible D u := (optimal D O).1
  have op : rbValue D = (flowReward D u : EReal) := optval D O
  have nn : 0 ≤ flowReward D u := by
    have g := (optimal D O).2 _ (empty_ok D)
    simpa [empty,flowReward,u] using g
  have pos (s : Fin n → Bool) (i j) (hp : 0 < (bipartiteFlow D u s).edge i j) : 0 ≤ D.reward i j := by
    simp only [bipartiteFlow] at hp
    split at hp
    · exact opt_pos O D i j hp
    · exact False.elim (lt_irrefl _ hp)
  unfold chosenFlow
  by_cases ha : IsOrdinary D
  · have hc := canonical (D:=D)
    cases e : canonicalPartition D with
    | none =>
      rw [e] at hc
      simp only [if_pos ha,e]
      obtain ⟨a,b⟩ := quarter hu
      refine ⟨a,fun i j hi => opt_pos O D i j ?_,?_,fun k => False.elim (hc k),?_⟩
      · change 0 < u.edge i j /4 at hi
        change 0 < u.edge i j
        linarith
      · exact (op.trans (congrArg (fun a : ℝ => (a : EReal)) b)).le
      rintro ⟨s,hs⟩
      exact False.elim (hc ⟨s,hs.1⟩)
    | some s =>
      rw [e] at hc
      simp only [if_pos ha,e]
      obtain ⟨a,b⟩ := bip hu (orientSide D u s)
      have he := directed_half u (s:=s) (D:=D) hc
      rw [←b] at he
      refine ⟨a,pos _,?_,fun _ => ?_,?_⟩
      · rw [op];apply EReal.coe_le_coe_iff.mpr
        change flowReward D u ≤ 4*flowReward D (bipartiteFlow D u (orientSide D u s))
        linarith
      · rw [op];exact EReal.coe_le_coe_iff.mpr he
      rintro ⟨v,hv⟩
      rw [op,no_edges ha hv,no_edges ha hv]
  · obtain ⟨s,hs⟩ := h.resolve_left ha
    simp only [if_neg ha]
    obtain ⟨a,b⟩ := bip hu (finiteSide D)
    rw [direct_all hu hs] at b
    refine ⟨a,pos _,?_,fun _ => ?_,fun _ => ?_⟩
    all_goals rw [op];apply EReal.coe_le_coe_iff.mpr
    all_goals unfold u at *;linarith
end Static
end DynCore
end
end
section
open DynStochMatching.Reward DynStochMatching.Reward.LP
open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
noncomputable section
namespace DynCore
namespace Static
set_option maxHeartbeats 1000000
set_option linter.all false
variable {n : ℕ} {D : Instance n} {x : Flow n}

variable {i j : Fin n} {l m : ℕ}

lemma pass_ge (h : qbFeasible D x) (j : Fin n) : incoming x j ≤ passiveRate x j :=
  le_add_of_nonneg_left (h.2.1 j).2
lemma pass_nn (h : qbFeasible D x) (j : Fin n) : 0 ≤ passiveRate x j :=
  (in_nn h.1 j).trans (pass_ge h j)
lemma pass_pos (h : qbFeasible D x) (e : 0 < x.edge i j) : 0 < passiveRate x j :=
  e.trans_le ((show x.edge i j ≤ incoming x j from Finset.single_le_sum
    (fun k _ => h.1 k j) (Finset.mem_univ i)).trans (pass_ge h j))
lemma pass_le (h : qbFeasible D x) (j : Fin n) :
    passiveRate x j + outgoing x j + x.abandon j = D.arrivalRate j := by
  change x.unused j+incoming x j+_+_ = _
  linarith [h.2.2.1 j]

lemma death_pos (h : qbFeasible D x) (e : 0 < x.edge i j) : 0 < finiteDeathRate (D.lifetime i) := by
  have ht := h.2.2.2 i j
  cases a : D.lifetime i with
  | exponential μ hm => exact hm
  | immediate => rw [a] at ht;exact False.elim (e.ne' ht)

lemma sup_mem : j ∈ support x i ↔ 0 < x.edge i j := by simp [support]

lemma sup_len (x : Flow n) (i : Fin n) : (support x i).length ≤ n := by
  simp only [support,List.length_mergeSort]
  exact (List.length_filter_le _ _).trans (List.length_finRange.le)

lemma sup_unique (x : Flow n) (i : Fin n) : (support x i).Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.mpr ((List.nodup_finRange n).filter _)

lemma sup_order {k : ℕ} (hl : l < (support x i).length) (hk : k < (support x i).length) (hle : l < k) :
    x.edge i (support x i)[k] / passiveRate x (support x i)[k] ≤
      x.edge i (support x i)[l] / passiveRate x (support x i)[l] := by
  have h : (support x i).Pairwise
      (fun a b => decide (x.edge i a / passiveRate x a ≥ x.edge i b / passiveRate x b) = true) := by
    apply List.pairwise_mergeSort
    · simp only [decide_eq_true_eq];intros;order
    · simp only [Bool.or_eq_true,decide_eq_true_eq];intro a b;exact le_total _ _
  exact of_decide_eq_true (List.pairwise_iff_getElem.mp h _ _ hl hk hle)

lemma comp_iff {k : ℕ} (hk : k < (support x i).length) :
    (support x i)[k] ∈ compatibility x i l ↔ k ≤ l := by
  rw [compatibility,List.mem_toFinset,List.mem_take_iff_getElem]
  constructor
  · rintro ⟨r,hr,he⟩
    have ht := List.nodup_iff_injective_getElem.mp (sup_unique x i)
      (a₁:=⟨r,by omega⟩) (a₂:=⟨k,hk⟩) he
    have : r=k := congrArg Fin.val ht
    omega
  exact fun h => ⟨k,by omega,rfl⟩

lemma den_pos (h : qbFeasible D x) (hl : l < (support x i).length) :
    0 < decompositionDenominator D x i l := by
  have e := sup_mem.mp (List.getElem_mem hl)
  exact add_pos_of_pos_of_nonneg (death_pos h e)
    (Finset.sum_nonneg fun j _ => pass_nn h j)

lemma back_eval (F : ℕ → (ℕ → ℝ) → ℝ)
    (hF : ∀ l a b, (∀ q, l < q → a q=b q) → F l a=F l b)
    (L : List ℕ) (hs : L.Pairwise (· < ·)) (a : ℕ → ℝ) :
    let y := L.foldr (fun l v => Function.update v l (F l v)) a
    ∀ l ∈ L, y l = F l y := by
  induction L with
  | nil => simp
  | cons k L ih =>
    obtain ⟨hk,hl⟩ := List.pairwise_cons.mp hs
    let v := L.foldr (fun l v => Function.update v l (F l v)) a
    change ∀ l ∈ k::L, Function.update v k (F k v) l = F l (Function.update v k (F k v))
    intro l h
    rcases List.mem_cons.mp h with rfl|h
    · rw [Function.update_self];apply hF;intro q hq;rw [Function.update_of_ne (by omega : q ≠ l)]
    have hkl := hk l h
    rw [Function.update_of_ne hkl.ne']
    exact (ih hl l h).trans (hF _ _ _ fun q hq => by rw [Function.update_of_ne (by omega : q ≠ k)])

def weight (D : Instance n) (x : Flow n) (i : Fin n) (l : ℕ) :=
    decomposition D x i l / decompositionDenominator D x i l

def suffixW (D : Instance n) (x : Flow n) (i : Fin n) (l : ℕ) :=
    ∑ q ∈ (Finset.range (support x i).length).filter (l ≤ ·), weight D x i q

lemma dec_eq (hl : l < (support x i).length) :
    let j := (support x i)[l]
    decomposition D x i l = decompositionDenominator D x i l / passiveRate x j *
      (x.edge i j - passiveRate x j*suffixW D x i (l+1)) := by
  let L := support x i
  let F := fun l (a : ℕ → ℝ) => match L[l]? with
    | none => a l
    | some j => decompositionDenominator D x i l / passiveRate x j *
        (x.edge i j - ∑ q ∈ (Finset.range L.length).filter (fun q => l < q),
          passiveRate x j / decompositionDenominator D x i q * a q)
  let G := fun l (a : ℕ → ℝ) => if l < L.length then F l a else 0
  have hG : ∀ l a b, (∀ q, l < q → a q=b q) → G l a=G l b := by
    intro k a b h
    by_cases hk : k < L.length
    · simp only [G,hk,if_true,F,List.getElem?_eq_getElem hk]
      congr 2
      exact Finset.sum_congr rfl fun q hq => by rw [h _ (Finset.mem_filter.mp hq).2]
    simp [G,hk]
  have h0 : decomposition D x i = (List.range L.length).foldr
      (fun k a => Function.update a k (G k a)) (fun _ => 0) := by
    unfold decomposition
    generalize he : List.range (support x i).length = r
    have h : ∀ k ∈ r, k < L.length := by rw [←he];exact fun k hk => List.mem_range.mp hk
    clear he
    induction r with
    | nil => rfl
    | cons k r ih =>
      have hk := h k (by simp)
      simp only [List.foldr_cons]
      rw [ih (fun q hq => h q (List.mem_cons_of_mem _ hq))]
      simp only [G,hk,if_true,F,L, List.getElem?_eq_getElem (show k < (support x i).length from hk)]
  have hv : decomposition D x i l=G l (decomposition D x i) := by
    rw [h0]
    exact back_eval G hG _ List.pairwise_lt_range _ l (List.mem_range.mpr hl)
  apply hv.trans
  simp only [G, F,L, hl,if_true,List.getElem?_eq_getElem hl,suffixW, Finset.mul_sum]
  congr 2
  exact Finset.sum_congr rfl fun q _ => by unfold weight;ring
end Static
end DynCore
end
end
section
open DynStochMatching.Reward DynStochMatching.Reward.LP
open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
noncomputable section
namespace DynCore
namespace Static
set_option maxHeartbeats 1000000
set_option linter.all false
variable {n : ℕ} {D : Instance n} {x : Flow n}

variable {i j : Fin n} {l k : ℕ}

lemma suffix_step (hl : l < (support x i).length) :
    suffixW D x i l=weight D x i l+suffixW D x i (l+1) := by
  let m := (support x i).length
  have he : (Finset.range m).filter (l ≤ ·) = insert l ((Finset.range m).filter (l+1 ≤ ·)) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_range]
    unfold m;omega
  unfold suffixW
  rw [he,Finset.sum_insert (by simp)]

lemma suffix_eq (h : qbFeasible D x) (hl : l < (support x i).length) :
    let j := (support x i)[l]
    suffixW D x i l=x.edge i j/passiveRate x j := by
  have hp := pass_pos h (sup_mem.mp (List.getElem_mem hl))
  have hd := den_pos h hl
  rw [suffix_step hl, weight,dec_eq hl]
  dsimp only
  field_simp
  ring

lemma suffix_zero (hl : (support x i).length ≤ l) : suffixW D x i l = 0 := by
  apply Finset.sum_eq_zero
  intro j hj
  simp at hj
  omega

lemma dec_nn (h : qbFeasible D x) (hl : l < (support x i).length) :
    0 ≤ decomposition D x i l := by
  have he := suffix_step (D:=D) hl
  have hm : suffixW D x i (l+1) ≤ suffixW D x i l := by
    rw [suffix_eq h hl]
    by_cases ht : l+1 < (support x i).length
    · rw [suffix_eq h ht];exact sup_order hl ht (by omega)
    rw [suffix_zero (not_lt.mp ht)]
    exact div_nonneg (h.1 _ _) (pass_nn h _)
  have hw : 0 ≤ weight D x i l := by linarith
  unfold weight at hw;rw [le_div_iff₀ (den_pos h hl),zero_mul] at hw;exact hw

lemma recover (h : qbFeasible D x) (i j : Fin n) :
    (∑ l ∈ Finset.range (support x i).length,
      if j ∈ compatibility x i l then passiveRate x j * weight D x i l else 0) = x.edge i j := by
  by_cases e : 0 < x.edge i j
  · obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp (sup_mem.mpr e)
    simp_rw [comp_iff hk]
    rw [←Finset.sum_filter,←Finset.mul_sum]
    change _ * suffixW D x i k=_
    rw [suffix_eq h hk,mul_div_cancel₀ _ (pass_pos h e).ne']
  rw [le_antisymm (not_lt.mp e) (h.1 i j)]
  refine Finset.sum_eq_zero fun l _ => if_neg fun he => e (sup_mem.mp ?_)
  exact List.mem_of_mem_take (List.mem_toFinset.mp he)

lemma mass_id (h : qbFeasible D x) (i : Fin n) :
    activeMass D x i = finiteDeathRate (D.lifetime i)*suffixW D x i 0+outgoing x i := by
  unfold activeMass
  have he (l) (hl : l ∈ Finset.range (support x i).length) :
      decomposition D x i l = finiteDeathRate (D.lifetime i)*weight D x i l +
        ∑ j, if j ∈ compatibility x i l then passiveRate x j * weight D x i l else 0 := by
    rw [←Finset.sum_filter,Finset.filter_mem_eq_inter, Finset.univ_inter,
      ←Finset.sum_mul,←add_mul]
    change _=decompositionDenominator D x i l*weight D x i l
    rw [weight,mul_div_cancel₀ _ (den_pos h (Finset.mem_range.mp hl)).ne']
  rw [Finset.sum_congr rfl he,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_comm (s:=Finset.range _)]
  simp only [recover h,suffixW,Nat.zero_le,Finset.filter_true,outgoing]

lemma mass_le (h : qbFeasible D x) (i : Fin n) :
    activeMass D x i ≤ D.arrivalRate i-passiveRate x i := by
  rw [mass_id h]
  have ht : finiteDeathRate (D.lifetime i)*suffixW D x i 0 ≤ x.abandon i := by
    by_cases hl : 0 < (support x i).length
    · rw [suffix_eq h hl]
      have hp := pass_pos h (sup_mem.mp (List.getElem_mem hl))
      have hr := h.2.2.2 i (support x i)[0]
      have hd := death_pos h (sup_mem.mp (List.getElem_mem hl))
      rw [←mul_div_assoc,div_le_iff₀ hp,mul_comm (x.abandon i)]
      cases he : D.lifetime i <;> simp [he,finiteDeathRate,rateConstraint] at hd hr ⊢
      exact hr
    rw [suffix_zero (not_lt.mp hl),mul_zero]
    exact (h.2.1 _).1
  linarith [pass_le h i]
end Static
end DynCore
end
end
section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical
namespace DynCore
open DynStochMatching.Reward
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1000000
noncomputable section


abbrev Seed := ℕ × ℕ
abbrev unitLaw := expMeasure 1
instance unit_prob : IsProbabilityMeasure unitLaw := isProbabilityMeasure_expMeasure (by norm_num)
instance seed_prob : IsProbabilityMeasure seedLaw := by unfold seedLaw;infer_instance

def setAt (i : Seed) (ω : RandomSeeds) (x : ℝ) := Function.update ω i x

@[fun_prop] lemma measurable_setAt (i : Seed) :
    Measurable (fun p : RandomSeeds × ℝ => setAt i p.1 p.2) := by
  refine measurable_pi_iff.mpr fun j => ?_
  by_cases e : j=i
  · simp [setAt,e]
    exact measurable_snd
  simp [setAt,Function.update_of_ne e]
  fun_prop

lemma pres_setAt (i : Seed) :
    MeasurePreserving (fun p : RandomSeeds × ℝ => setAt i p.1 p.2)
      (seedLaw.prod unitLaw) seedLaw := by
  refine ⟨measurable_setAt i, Measure.eq_infinitePi (fun _ : Seed => unitLaw) ?_⟩
  intro s t h
  rw [Measure.map_apply (measurable_setAt i) (MeasurableSet.pi s.countable_toSet fun j hj => h j)]
  have hM (u : Finset Seed) : seedLaw ((u : Set Seed).pi t) = ∏ j ∈ u, unitLaw (t j) :=
    Measure.infinitePi_pi (fun _ : Seed => unitLaw) (fun j _ => h j)
  by_cases hi : i ∈ s
  · have he : (fun p : RandomSeeds × ℝ => setAt i p.1 p.2) ⁻¹' (s : Set Seed).pi t =
        ((s.erase i : Finset Seed) : Set Seed).pi t ×ˢ t i := by
      ext p
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, Finset.mem_coe, Finset.mem_erase]
      constructor
      · intro hp
        exact ⟨fun j hj => by simpa [setAt,Function.update_of_ne hj.1] using hp j hj.2,
          by simpa [setAt] using hp i hi⟩
      · rintro ⟨ha, hb⟩ j hj
        by_cases e : j = i
        · subst j; simpa [setAt] using hb
        · simpa [setAt,Function.update_of_ne e] using ha j ⟨e,hj⟩
    rw [he, Measure.prod_prod, hM, Finset.prod_erase_mul _ _ hi]
  have he : (fun p : RandomSeeds × ℝ => setAt i p.1 p.2) ⁻¹' (s : Set Seed).pi t =
        (s : Set Seed).pi t ×ˢ (Set.univ : Set ℝ) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, Finset.mem_coe, Set.mem_univ, and_true]
    refine forall_congr' fun j => forall_congr' fun hj => ?_
    simp [setAt,Function.update_of_ne (show j ≠ i by rintro rfl;contradiction)]
  rw [he, Measure.prod_prod, hM, measure_univ, mul_one]

lemma tail {x : ℝ} (hx : 0 ≤ x) : unitLaw.real (Set.Ioi x) = Real.exp (-x) := by
  rw [←Set.compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ,
    ← cdf_eq_real, cdf_expMeasure_eq (by norm_num), if_pos hx, one_mul]
  ring

theorem coin {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    ((expMeasure 1) {x : ℝ | Real.exp (-x) < u}).toReal = u := by
  rcases hu.eq_or_lt with e|hu
  · subst u
    simp [Real.exp_pos, not_lt_of_ge (Real.exp_pos _).le]
  have h : {x : ℝ | Real.exp (-x) < u} = Set.Ioi (-Real.log u) := by
    ext x; simp only [Set.mem_setOf_eq,Set.mem_Ioi]
    rw [←Real.exp_log hu,Real.log_exp,Real.exp_lt_exp];constructor <;>intro h <;>linarith
  rw [h,←measureReal_def,tail (neg_nonneg.mpr (Real.log_nonpos hu.le hu')),neg_neg,Real.exp_log hu]
lemma cat_spec {n : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i) (i : Fin n) {u : ℝ}
    (hu : 0 ≤ u) :
    categorical n p u = some i ↔
      u < ∑ j ∈ Finset.Iic i, p j ∧ ¬u < ∑ j ∈ Finset.Iio i, p j := by
  have he (b : Fin n) : (Finset.univ.filter fun j => j ≤ b) = Finset.Iic b := by ext; simp
  have ha (a b : List (Fin n)) (h : List.finRange n = a ++ i :: b) (j : Fin n) :
      j ∈ a ↔ j < i := by
    have H := List.pairwise_lt_finRange n
    rw [h,List.pairwise_append,List.pairwise_cons] at H
    refine ⟨fun hj => H.2.2 j hj i (by simp),fun hj => ?_⟩
    have hm := List.mem_finRange j
    rw [h,List.mem_append,List.mem_cons] at hm
    exact hm.resolve_right (fun e => hj.not_ge (e.elim Eq.ge fun e' => (H.2.1.1 j e').le))
  simp only [categorical,List.find?_eq_some_iff_append, decide_eq_true_eq, he,
    Bool.not_eq_true',decide_eq_false_iff_not]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · rintro ⟨a,b,h,hb⟩
    by_cases hi : (Finset.Iio i).Nonempty
    · let j := (Finset.Iio i).max' hi
      have hj : j < i := Finset.mem_Iio.mp (Finset.max'_mem _ hi)
      have h' : Finset.Iio i = Finset.Iic j := by
        ext k
        exact ⟨fun hk => Finset.mem_Iic.mpr (Finset.le_max' _ _ hk),
          fun hk => Finset.mem_Iio.mpr (lt_of_le_of_lt (Finset.mem_Iic.mp hk) hj)⟩
      rw [h'];exact hb j ((ha a b h j).mpr hj)
    rw [Finset.not_nonempty_iff_eq_empty.mp hi,Finset.sum_empty]; exact hu.not_gt
  · intro h
    obtain ⟨a,b,e⟩ := List.append_of_mem (List.mem_finRange i)
    refine ⟨a,b,e, fun j hj hlt => h (lt_of_lt_of_le hlt ?_)⟩
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun k hk => Finset.mem_Iio.mpr ((Finset.mem_Iic.mp hk).trans_lt ((ha a b e j).mp hj)))
      (fun k _ _ => hp k)

theorem cat_prob {n : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (i : Fin n) :
    ((expMeasure 1) {x : ℝ | categorical n p (Real.exp (-x)) = some i}).toReal = p i := by
  let L (s : Finset (Fin n)) := {x : ℝ | Real.exp (-x) < ∑ j ∈ s, p j}
  have hL (s : Finset (Fin n)) : unitLaw.real (L s) = ∑ j ∈ s, p j :=
    coin (Finset.sum_nonneg fun j _ => hp j)
      ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
        fun j _ _ => hp j).trans hs.le)
  have e : {x : ℝ | categorical n p (Real.exp (-x)) = some i} =
      L (Finset.Iic i) \ L (Finset.Iio i) := by
    ext x;exact cat_spec hp i (Real.exp_pos _).le
  have hsub : L (Finset.Iio i) ⊆ L (Finset.Iic i) := fun _ hx =>
    lt_of_lt_of_le hx (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Iio_subset_Iic_self) (fun j _ _ => hp j))
  rw [e, ←measureReal_def, measureReal_diff hsub
    (measurableSet_lt (by fun_prop) measurable_const),hL,hL,Finset.Iic_eq_cons_Iio,
    Finset.sum_cons,add_sub_cancel_right]

lemma pos_seed : ∀ᵐ x ∂unitLaw, 0 < x := by
  rw [ae_iff_prob_eq_one (show Measurable (fun x : ℝ => 0 < x) by fun_prop)]
  apply (ENNReal.toReal_eq_one_iff _).mp
  exact (tail (x:=0) le_rfl).trans (by simp)

lemma pos_all : ∀ᵐ ω ∂seedLaw, ∀ i, 0 < ω i := by
  rw [ae_all_iff];intro i
  have h := (pres_setAt i).quasiMeasurePreserving
  have hp : MeasurePreserving (fun ω : RandomSeeds => ω i) seedLaw unitLaw :=
    measurePreserving_eval_infinitePi (fun _ : Seed => unitLaw) i
  exact hp.quasiMeasurePreserving.ae pos_seed
end
end DynCore
end
section
open DynStochMatching.Reward DynStochMatching.Reward.LP
open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
noncomputable section
namespace DynCore
namespace Static
set_option maxHeartbeats 1000000
set_option linter.all false
variable {n : ℕ} {D : Instance n} {x : Flow n}

lemma pass_prob (h : qbFeasible D x) (i : Fin n) :
    (unitLaw {y : ℝ | Real.exp (-y) < passiveRate x i / D.arrivalRate i}).toReal =
      passiveRate x i / D.arrivalRate i := by
  apply coin (div_nonneg (pass_nn h _) (D.positive _).le)
  rw [div_le_iff₀ (D.positive i)]
  linarith [pass_le h i,(h.2.1 i).1,out_nn h.1 i]

lemma label_pass (h : qbFeasible D x) (i : Fin n) :
    labelRate D x i .passive=passiveRate x i := by
  have he : {p : ℝ × ℝ | labelVertex D x i (Real.exp (-p.1)) (Real.exp (-p.2)) = .passive} =
      {y : ℝ | Real.exp (-y) < passiveRate x i / D.arrivalRate i} ×ˢ (Set.univ : Set ℝ) := by
    ext p
    simp only [Set.mem_setOf_eq,Set.mem_prod,Set.mem_univ,and_true,labelVertex]
    split_ifs <;> simp_all
    split <;> simp <;> assumption
  unfold labelRate
  rw [he,Measure.prod_prod,ENNReal.toReal_mul,pass_prob h,measure_univ,ENNReal.toReal_one,mul_one]
  exact mul_div_cancel₀ _ (D.positive i).ne'

lemma active_ge (h : qbFeasible D x) (i : Fin n) (l : ℕ) (hl : l < (support x i).length) :
    decomposition D x i l ≤ labelRate D x i (.active l) := by
  let m := (support x i).length
  let f : Fin m → ℝ := fun k => decomposition D x i k / activeMass D x i
  have hn := dec_nn h hl
  have hm : decomposition D x i l ≤ activeMass D x i :=
    Finset.single_le_sum (fun q hq => dec_nn h (Finset.mem_range.mp hq)) (Finset.mem_range.mpr hl)
  by_cases hz : activeMass D x i=0
  · exact (hm.trans hz.le).trans (mul_nonneg (D.positive i).le ENNReal.toReal_nonneg)
  have hp := lt_of_le_of_ne (hn.trans hm) (Ne.symm hz)
  have hf (k : Fin m) : 0 ≤ f k := div_nonneg (dec_nn h k.isLt) hp.le
  have hs : ∑ k, f k=1 := by
    unfold f
    rw [←Finset.sum_div,Fin.sum_univ_eq_sum_range (fun k => decomposition D x i k)]
    exact div_self hz
  let E := {y : ℝ | Real.exp (-y) < passiveRate x i / D.arrivalRate i}
  let U := {y : ℝ | categorical m f (Real.exp (-y)) = some ⟨l,hl⟩}
  have e : {p : ℝ × ℝ | labelVertex D x i (Real.exp (-p.1)) (Real.exp (-p.2)) = .active l} =
      Eᶜ ×ˢ U := by
    ext p
    have he : (support x i).isEmpty=false := by
      rw [List.isEmpty_eq_false_iff]
      intro he;rw [he] at hl;simp at hl
    simp only [E,U,Set.mem_setOf_eq,Set.mem_prod,Set.mem_compl_iff,labelVertex,hz,he,Bool.false_eq_true,
      or_self,if_false]
    by_cases g : Real.exp (-p.1) < passiveRate x i / D.arrivalRate i
    · simp [g]
    rw [if_neg g,and_iff_right g]
    unfold f m
    split <;> rename_i eq <;> simp [eq,Fin.ext_iff]
  have hu : (unitLaw U).toReal = f ⟨l,hl⟩ := cat_prob hf hs _
  have hc : (unitLaw Eᶜ).toReal = 1 - passiveRate x i / D.arrivalRate i := by
    have hr : MeasurableSet E := measurableSet_lt (by fun_prop) measurable_const
    rw [←measureReal_def,measureReal_compl hr,probReal_univ,measureReal_def,pass_prob h]
  unfold labelRate
  rw [e,Measure.prod_prod,ENNReal.toReal_mul,hc,hu]
  change _ ≤ _ * (_ * (decomposition D x i l/activeMass D x i))
  rw [←mul_assoc,mul_sub,mul_one,mul_div_cancel₀ _ (D.positive i).ne']
  exact (show decomposition D x i l = activeMass D x i * (decomposition D x i l/activeMass D x i)
    from (mul_div_cancel₀ _ hz).symm).le.trans (mul_le_mul_of_nonneg_right (mass_le h i) (div_nonneg hn hp.le))
end Static
end DynCore
end
end
section
open DynStochMatching.Reward DynStochMatching.Reward.LP
open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
noncomputable section
namespace DynCore
namespace Static
set_option maxHeartbeats 1000000
set_option linter.all false
variable {n : ℕ} {D : Instance n} {x : Flow n}

lemma part_mass (h : qbFeasible D x) (i j : Fin n) :
    x.edge i j ≤ passiveRate x j * ∑ l : Fin n,
       if l.val < (support x i).length ∧ j ∈ compatibility x i l.val then
          aRate D x (i,l) / decompositionDenominator D x i l.val else 0 := by
  let f := fun l : ℕ =>
    if l < (support x i).length ∧ j ∈ compatibility x i l then
      labelRate D x i (.active l)/decompositionDenominator D x i l else 0
  change _ ≤ passiveRate x j * ∑ l : Fin n, f l.val
  have eq : ∑ l ∈ Finset.range (support x i).length, f l = ∑ l ∈ Finset.range n, f l := by
    apply Finset.sum_subset (Finset.range_mono (sup_len x i))
    intro l _ hl
    simp [f,show ¬ l < (support x i).length from fun he => hl (Finset.mem_range.mpr he)]
  rw [Fin.sum_univ_eq_sum_range f,←eq,Finset.mul_sum,←recover h i j]
  refine Finset.sum_le_sum fun l hl => ?_
  have ht := Finset.mem_range.mp hl
  by_cases he : j ∈ compatibility x i l
  · simp only [he,if_true,f,ht,and_self]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (active_ge h i l ht) (den_pos h ht).le) (pass_nn h j)
  simp [he,f]

lemma full_mass (h : qbFeasible D x) (j : Fin n) (B : Finset (Fin n)) :
    (∑ i ∈ B, x.edge i j) ≤ passiveRate x j *
      ∑ a ∈ candidates x j B, aRate D x a / decompositionDenominator D x a.1 a.2.val := by
  rw [candidates,Finset.sum_filter,Fintype.sum_prod_type]
  have he (i : Fin n) :
      (∑ l : Fin n, if i ∈ B ∧ l.val < (support x i).length ∧ j ∈ compatibility x i l.val then
        aRate D x (i,l) / decompositionDenominator D x i l.val else 0) =
      if i ∈ B then ∑ l : Fin n, if l.val < (support x i).length ∧ j ∈ compatibility x i l.val then
          aRate D x (i,l) / decompositionDenominator D x i l.val else 0 else 0 := by
    by_cases hi : i ∈ B <;> simp [hi]
  simp_rw [he]
  rw [← Finset.sum_filter,Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => part_mass h i j

theorem quality (h : Selected D x) : Quality D x :=
  ⟨h.qb.1,pass_ge h.qb,h.pos,fun _ _ e => death_pos h.qb e,label_pass h.qb,full_mass h.qb⟩

end Static

theorem guarantee {n : ℕ} (O : LinearOracle) (D : Instance n) (h : sourceDomain D) :
    Guarantee D (chosenFlow O D) := by
  have s := Static.select O D h
  exact ⟨Static.quality s,s.gen,s.bip,s.asym⟩
end DynCore
end
end
section
open DynStochMatching.Reward
open Filter Topology
open scoped Classical
noncomputable section
namespace DynCore
namespace DP
set_option maxHeartbeats 1000000
set_option linter.all false
variable {n H : ℕ} {D : Instance n} {s z u : State n} {b c : Batch n} {R β : ℝ}


@[simp] lemma deg_zero : deg (0 : Batch n) = 0 := by ext;simp [deg]
@[simp] lemma earn_zero (D : Instance n) : earn D 0=0 := by simp [earn]
lemma deg_add (b c : Batch n) : deg (b+c) = deg b+deg c := by
  ext i;simp [deg,Finset.sum_add_distrib];ring
lemma earn_add (D : Instance n) (b c : Batch n) : earn D (b+c)=earn D b+earn D c := by
  simp [earn,mul_add,Finset.sum_add_distrib]
lemma nrm (D : Instance n) (s : State n) : normal D s ≤ s := by
  intro i;unfold normal;split
  · exact Nat.zero_le _
  · exact le_rfl
@[simp] lemma nrm_zero (D : Instance n) : normal D 0=0 := by ext;simp [normal]
@[simp] lemma nrm_nrm (D : Instance n) (s : State n) : normal D (normal D s) = normal D s := by
  ext i;unfold normal;split <;> rfl

def Cap (H : ℕ) (z : State n) := ∀ i, z i ≤ H
structure Legal (D : Instance n) (H : ℕ) (s : State n) (b : Batch n) (z : State n) : Prop where
  use : deg b + z ≤ s
  cap : Cap H z
  fixed : normal D z=z

lemma zero_legal (D : Instance n) (H : ℕ) (s : State n) : Legal D H s 0 0 :=
  ⟨by intro i;simp,fun i => Nat.zero_le _,nrm_zero D⟩

lemma state_le (h : Legal D H s b z) : z ≤ residual D s b := by
  intro i
  have hu := h.use i
  have ht := congrFun h.fixed i
  simp only [Pi.add_apply] at hu
  simp only [residual,normal,Pi.sub_apply] at ht ⊢
  split_ifs at * <;> omega

lemma bounded (h : Legal D H s b z) : deg b ≤ s := by
  intro i
  exact (Nat.le_add_right (deg b i) (z i)).trans (h.use i)

lemma legal_res (hb : deg b ≤ s) (hc : Cap H s) : Legal D H s b (residual D s b) := by
  have hu := nrm D (s-deg b)
  refine ⟨?_,?_,nrm_nrm _ _⟩
  · intro i;have hi := hu i;have := hb i
    change deg b i + normal D (s-deg b) i ≤ _
    exact (Nat.add_le_add_left hi _).trans (Nat.add_sub_of_le (hb i)).le
  · intro i;exact (hu i).trans ((Nat.sub_le _ _).trans (hc i))

def single (i j : Fin n) : Batch n := fun a b => if a=i ∧ b=j then 1 else 0
lemma single_deg (i j k : Fin n) :
    deg (single i j) k=(if i=k then 1 else 0)+(if j=k then 1 else 0) := by
  by_cases hi : i=k <;> by_cases hj : j=k <;> simp [deg,single,hi,hj,eq_comm,ite_and]
lemma single_earn (D : Instance n) (i j : Fin n) : earn D (single i j)=D.reward i j := by
  simp [earn,single,ite_and]

lemma pop_edge (i : Fin n) (hi : 0 < deg b i) :
    ∃ a d : Fin n, ∃ c : Batch n, b=c+single a d ∧ (a=i ∨ d=i) := by
  have h : ∃ a d, 0 < b a d ∧ (a=i ∨ d=i) := by
    by_contra hn
    have he (a d : Fin n) (h : a=i ∨ d=i) : b a d ≤ 0 := le_of_not_gt fun hp => hn ⟨a,d,hp,h⟩
    have h1 (j) : b i j=0 := Nat.eq_zero_of_le_zero (he i j (Or.inl rfl))
    have h2 (j) : b j i=0 := Nat.eq_zero_of_le_zero (he j i (Or.inr rfl))
    simp [deg,h1,h2] at hi
  obtain ⟨a,d,hp,ht⟩ := h
  refine ⟨a,d,b-single a d,?_,ht⟩
  ext u v
  simp only [Pi.add_apply,Pi.sub_apply,single]
  split
  · rename_i h;obtain ⟨rfl,rfl⟩ := h;omega
  omega

lemma inc_le (s : State n) (i : Fin n) : s ≤ incr s i := by
  intro j;simp only [incr,Function.update_apply];split <;> subst_vars <;> omega

lemma pop (i : Fin n) (h : Legal D H (incr s i) b z) :
    (Legal D H s b z) ∨
    (∃ v, Legal D H s b v ∧ z=incr v i) ∨
    (∃ a d c, Legal D H s c z ∧ b=c+single a d) := by
  by_cases he : deg b i+z i ≤ s i
  · left
    refine ⟨fun j => ?_,h.cap,h.fixed⟩
    by_cases hj : j=i
    · subst j;exact he
    simpa [incr,hj] using h.use j
  right
  have hi : deg b i+z i ≤ s i+1 := by simpa [incr] using h.use i
  by_cases hz : 0 < z i
  · left
    refine ⟨decr z i,⟨fun j => ?_,fun j => ?_,?_⟩,?_⟩
    · by_cases hj : j=i
      · subst j;simp [decr];omega
      simpa [decr,incr,hj] using h.use j
    · by_cases hj : j=i
      · subst j;simp [decr];have := h.cap i;omega
      simpa [decr,hj] using h.cap j
    · ext j
      have hf := congrFun h.fixed j
      by_cases hj : j=i
      · subst j;simp only [normal,decr,Function.update_self] at *
        split_ifs at * <;> omega
      simpa [normal,decr,hj] using hf
    · ext j
      by_cases hj : j=i
      · subst j;simp [decr,incr];omega
      simp [decr,incr,hj]
  right
  obtain ⟨a,d,c,rfl,ht⟩ := pop_edge (b:=b) i (by omega)
  refine ⟨a,d,c,⟨fun j => ?_,h.cap,h.fixed⟩,rfl⟩
  have hj := h.use j
  simp only [deg_add,Pi.add_apply,single_deg,incr,Function.update_apply] at hj
  simp only [Pi.add_apply]
  by_cases he : j=i
  · subst j;rcases ht with rfl|rfl <;> simp at hj <;> omega
  rw [if_neg he] at hj
  omega

def popn (s : State n) : ℕ := ∑ i, s i
lemma popn_inc (s : State n) (i : Fin n) : popn (incr s i)=popn s+1 := by
  have h (j) : incr s i j=s j+if j=i then 1 else 0 := by
    simp only [incr, Function.update_apply];split <;> subst_vars <;> simp
  simp [popn,h,Finset.sum_add_distrib]
lemma can_dec (h : s ≠ 0) : ∃ i, incr (decr s i) i = s := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  refine ⟨i,?_⟩
  ext j
  by_cases e : j=i
  · subst j;simp [incr,decr];simp at hi;omega
  simp [incr,decr,e]
end DP
end DynCore
end
end
section
open DynStochMatching.Reward
open Filter Topology
open scoped Classical
noncomputable section
namespace DynCore
namespace DP
set_option maxHeartbeats 1000000
set_option linter.all false
variable {n H : ℕ} {D : Instance n} {s z u : State n} {b c : Batch n} {R β : ℝ}

variable {V U : State n → ℝ}
def Lip (R : ℝ) (V : State n → ℝ) : Prop :=
  ∀ s i, V s ≤ V (incr s i) ∧ V (incr s i) ≤ V s + R

lemma Lip.mono (h : Lip R V) : Monotone V := by
  intro a b hab
  induction b using WellFounded.induction (measure (popn (n:=n))).wf generalizing a with
  | h b ih =>
    by_cases he : a=b
    · exact (congrArg V he).le
    obtain ⟨i,hi⟩ := Function.ne_iff.mp he
    have hii : a i < b i := lt_of_le_of_ne (hab i) hi
    have ht : a ≤ decr b i := by
      intro j
      have := hab j
      by_cases hji : j=i
      · subst j;simp [decr];omega
      simpa [decr,hji]
    have hb : incr (decr b i) i=b := by
      ext j
      by_cases hji : j=i
      · subst j;simp [decr,incr];have := hab i;omega
      simp [decr,incr,hji]
    have p := popn_inc (decr b i) i
    rw [hb] at p
    have t := (h (decr b i) i).1
    rw [hb] at t
    exact (ih _ (show popn (decr b i)<popn b by omega) ht).trans t

lemma Lip.bound (h : Lip R V) (s : State n) : V s ≤ V 0 + popn s * R := by
  induction s using WellFounded.induction (measure (popn (n:=n))).wf with
  | h s ih =>
    by_cases he : s=0
    · simp [he,popn]
    obtain ⟨i,hi⟩ := can_dec he
    have p := popn_inc (decr s i) i
    rw [hi] at p
    have t := (h (decr s i) i).2
    rw [hi] at t
    have h1 := ih _ (show popn (decr s i)<popn s by omega)
    rw [p];push_cast;linarith

def mu (D : Instance n) (i : Fin n) := finiteDeathRate (D.lifetime i)
lemma mu_nn (D : Instance n) (i : Fin n) : 0 ≤ mu D i := by
  unfold mu;cases D.lifetime i with
  | immediate => exact le_rfl
  | exponential _ h => exact h.le

def intensity (D : Instance n) (H : ℕ) := ∑ i, (D.arrivalRate i+mu D i*H)
lemma intensity_nn (D : Instance n) (H : ℕ) : 0 ≤ intensity D H :=
  Finset.sum_nonneg fun i _ => add_nonneg (D.positive i).le (mul_nonneg (mu_nn _ _) (by positivity))

def deathStep (H : ℕ) (V : State n → ℝ) (s : State n) (i : Fin n) :=
  s i * V (decr s i) + ((H:ℝ)-s i)*V s
def block (D : Instance n) (H : ℕ) (V : State n → ℝ) (s : State n) (i : Fin n) :=
  D.arrivalRate i * V (incr s i) + mu D i * deathStep H V s i
def J (D : Instance n) (H : ℕ) (β : ℝ) (V : State n → ℝ) (s : State n) :=
  (∑ i, block D H V s i)/(intensity D H+β)

lemma j_eq (D : Instance n) (H : ℕ) (β : ℝ) (V : State n → ℝ) (s : State n) :
    J D H β V s=(intensity D H*V s+gen D V s)/(intensity D H+β) := by
  unfold J gen
  congr 1
  simp only [intensity, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by unfold block deathStep mu;ring

lemma j_mono (D : Instance n) (hb : 0 < β) (hc : Cap H s) (h : V ≤ U) :
    J D H β V s ≤ J D H β U s := by
  apply div_le_div_of_nonneg_right _ (add_nonneg (intensity_nn _ _) hb.le)
  refine Finset.sum_le_sum fun i _ => add_le_add (mul_le_mul_of_nonneg_left (h _) (D.positive _).le)
    (mul_le_mul_of_nonneg_left ?_ (mu_nn _ _))
  exact add_le_add (mul_le_mul_of_nonneg_left (h _) (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_left (h _) (sub_nonneg.mpr (by exact_mod_cast hc i)))

lemma shifted (h : Lip R V) (i k : Fin n) (s : State n) :
    V (incr s i) ≤ V (incr (incr s k) i) ∧ V (incr (incr s k) i) ≤ V (incr s i)+R := by
  have he : incr (incr s k) i = incr (incr s i) k := by
    ext j
    simp only [incr,Function.update_apply]
    split_ifs <;> subst_vars <;> simp_all
  rw [he];exact h _ _

lemma shift_death (h : Lip R V) (hr : 0 ≤ R) (k i : Fin n) (hc : Cap H (incr s k)) :
    deathStep H V s i ≤ deathStep H V (incr s k) i ∧
    deathStep H V (incr s k) i ≤ deathStep H V s i + H*R := by
  have hd : V (decr s i) ≤ V (decr (incr s k) i) ∧
      V (decr (incr s k) i) ≤ V (decr s i)+R := by
    by_cases e : i=k ∧ s k=0
    · obtain ⟨rfl,hz⟩ := e
      have he : decr s i = decr (incr s i) i := by
        ext j;by_cases hj : j=i <;> simp [incr,decr,hj,hz]
      rw [he];exact ⟨le_rfl,le_add_of_nonneg_right hr⟩
    have he : decr (incr s k) i = incr (decr s i) k := by
      ext j;simp only [decr,incr,Function.update_apply]
      split_ifs <;> subst_vars <;> omega
    rw [he];exact h _ _
  obtain ⟨h1,h2⟩ := h s k
  have hc' : ((incr s k i):ℝ) ≤ H := by exact_mod_cast hc i
  have hd1 := mul_le_mul_of_nonneg_left hd.1 (Nat.cast_nonneg (α:=ℝ) (s i))
  have hd2 := mul_le_mul_of_nonneg_left hd.2 (Nat.cast_nonneg (α:=ℝ) (s i))
  have hs1 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hc')
  have hs2 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hc')
  unfold deathStep
  by_cases he : i=k
  · subst i
    have he : decr (incr s k) k=s := by ext j;by_cases hj : j=k <;> simp [incr,decr,hj]
    rw [he] at hd1 hd2 ⊢
    have e : ((incr s k k):ℝ)=s k+1 := by simp [incr]
    rw [e] at hs1 hs2 ⊢
    constructor <;> linarith
  · have e : incr s k i=s i := by simp [incr,he]
    rw [e] at hs1 hs2 ⊢
    constructor <;> linarith

lemma j_lip (D : Instance n) (hb : 0 < β) (hr : 0 ≤ R) (h : Lip R V) (k : Fin n) (hc : Cap H (incr s k)) :
    J D H β V s ≤ J D H β V (incr s k) ∧ J D H β V (incr s k) ≤ J D H β V s+R := by
  have pos := add_pos_of_nonneg_of_pos (intensity_nn D H) hb
  constructor
  · apply div_le_div_of_nonneg_right _ pos.le
    exact Finset.sum_le_sum fun i _ => add_le_add
      (mul_le_mul_of_nonneg_left (shifted h i k s).1 (D.positive _).le)
      (mul_le_mul_of_nonneg_left (shift_death h hr k i hc).1 (mu_nn _ _))
  unfold J
  rw [div_le_iff₀ pos,add_mul,div_mul_cancel₀ _ pos.ne']
  apply le_trans _ (add_le_add le_rfl (show R*intensity D H ≤ R*(intensity D H+β) by
    gcongr;linarith))
  rw [intensity,Finset.mul_sum,←Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  unfold block
  linarith [mul_le_mul_of_nonneg_left (shifted h i k s).2 (D.positive i).le,
    mul_le_mul_of_nonneg_left (shift_death h hr k i hc).2 (mu_nn D i)]
end DP
end DynCore
end
end
section
open DynStochMatching.Reward
open Filter Topology
open scoped Classical
noncomputable section
namespace DynCore
namespace DP
set_option maxHeartbeats 1000000
set_option linter.all false
variable {n H : ℕ} {D : Instance n} {s z u : State n} {b c : Batch n} {R β : ℝ}

variable {V U : State n → ℝ}

lemma legal_fin (D : Instance n) (H : ℕ) (s : State n) :
    {p : Batch n × State n | Legal D H s p.1 p.2}.Finite := by
  apply (Set.finite_Iic ((fun i _ => s i : Batch n),s)).subset
  rintro ⟨b,z⟩ (h : Legal D H s b z)
  have hu := h.use
  refine ⟨fun i j => ?_,fun i => ?_⟩
  · have he : b i j ≤ ∑ k, b i k := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    exact he.trans ((Nat.le_add_right _ _).trans (bounded h i))
  · exact (Nat.le_add_left _ _).trans (hu i)

lemma maximize (D : Instance n) (H : ℕ) (β : ℝ) (V : State n → ℝ) (s : State n) :
    ∃ t, (∃ b z, Legal D H s b z ∧ earn D b + J D H β V z=t) ∧
    ∀ b z, Legal D H s b z → earn D b+J D H β V z ≤ t := by
  obtain ⟨⟨b,z⟩,h,ht⟩ := Set.exists_max_image _
    (fun p : Batch n × State n => earn D p.1+J D H β V p.2) (legal_fin D H s) ⟨(0,0),zero_legal D H s⟩
  exact ⟨_,⟨b,z,h,rfl⟩,fun c u hcu => ht (c,u) hcu⟩

def best (D : Instance n) (H : ℕ) (β : ℝ) (V : State n → ℝ) (s : State n) :=
  (maximize D H β V s).choose

lemma attains (D : Instance n) (H : ℕ) (β : ℝ) (V : State n → ℝ) (s : State n) :
    ∃ b z, Legal D H s b z ∧ earn D b + J D H β V z=best D H β V s :=
  (maximize D H β V s).choose_spec.1
lemma compete (β : ℝ) (V : State n → ℝ) (h : Legal D H s b z) :
    earn D b+J D H β V z ≤ best D H β V s :=
  (maximize D H β V s).choose_spec.2 b z h

lemma best_mono (D : Instance n) (H : ℕ) (hb : 0 < β) (h : V ≤ U) :
    best D H β V ≤ best D H β U := by
  intro s
  obtain ⟨b,z,hz,e⟩ := attains D H β V s
  rw [←e]
  exact le_trans (add_le_add le_rfl (j_mono D hb hz.cap h)) (compete β U hz)

lemma best_lip (hr : 0 ≤ R) (hR : ∀ i j, D.reward i j ≤ R) (H : ℕ)
    (hb : 0 < β) (h : Lip R V) : Lip R (best D H β V) := by
  intro s i
  constructor
  · obtain ⟨b,z,hz,e⟩ := attains D H β V s
    rw [←e];exact compete β V ⟨hz.use.trans (inc_le s i),hz.cap,hz.fixed⟩
  obtain ⟨b,z,hz,e⟩ := attains D H β V (incr s i)
  rw [←e]
  rcases pop i hz with hu|⟨v,hv,rfl⟩|⟨a,d,c,hc,rfl⟩
  · exact le_trans (compete β V hu) (le_add_of_nonneg_right hr)
  · linarith [(j_lip D hb hr h i hz.cap).2,compete β V hv]
  · rw [earn_add,single_earn];linarith [hR a d,compete β V hc]

lemma at_zero (D : Instance n) (H : ℕ) (β : ℝ) (V : State n → ℝ) :
    best D H β V 0 = J D H β V 0 := by
  obtain ⟨b,z,h,e⟩ := attains D H β V 0
  have hb : b=0 := by
    ext i j
    have hu := bounded h i
    have he : b i j ≤ ∑ k, b i k := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    exact Nat.eq_zero_of_le_zero (he.trans ((Nat.le_add_right _ _).trans hu))
  have hz : z=0 := by
    ext i
    exact Nat.eq_zero_of_le_zero ((Nat.le_add_left _ _).trans (h.use i))
  simpa [hb,hz] using e.symm

def income (D : Instance n) (R : ℝ) := ∑ i, D.arrivalRate i * R

structure Sub (D : Instance n) (H : ℕ) (β R : ℝ) (V : State n → ℝ) : Prop where
  lip : Lip R V
  low : V ≤ best D H β V

lemma sub_zero (D : Instance n) (H : ℕ) (β : ℝ) (hr : 0 ≤ R) : Sub D H β R 0 := by
  refine ⟨fun s i => ⟨le_rfl,le_add_of_nonneg_right hr⟩,fun s => ?_⟩
  simpa [J,block,deathStep] using compete β (0 : State n → ℝ) (zero_legal D H s)

lemma Sub.upper (h : Sub D H β R V) (hb : 0 < β) : β*V 0 ≤ income D R := by
  have ht := h.low 0
  rw [at_zero,j_eq,le_div_iff₀ (add_pos_of_nonneg_of_pos (intensity_nn _ _) hb)] at ht
  have he : gen D V 0 ≤ income D R := by
    simp only [gen,Pi.zero_apply,Nat.cast_zero,mul_zero,zero_mul,Finset.sum_const_zero,add_zero]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (by linarith [(h.lip 0 i).2]) (D.positive i).le
  linarith
end DP
end DynCore
end
end
section
open DynStochMatching.Reward
open Filter Topology
open scoped Classical
noncomputable section
namespace DynCore
namespace DP
set_option maxHeartbeats 1000000
set_option linter.all false
variable {n H : ℕ} {D : Instance n} {s z u : State n} {b c : Batch n} {R β : ℝ}

variable {V U : State n → ℝ}

abbrev Values (D : Instance n) (H : ℕ) (β R : ℝ) := {V : State n → ℝ // Sub D H β R V}
def val (D : Instance n) (H : ℕ) (β R : ℝ) (s : State n) :=
  ⨆ V : Values D H β R, V.val s

lemma below (hb : 0 < β) (h : Sub D H β R V) : V ≤ val D H β R := by
  intro s
  refine le_ciSup (f:=fun W : Values D H β R => W.val s) ?_ ⟨V,h⟩
  refine ⟨income D R / β + popn s * R,?_⟩
  rintro _ ⟨W,rfl⟩
  exact (W.property.lip.bound s).trans (add_le_add
    ((le_div_iff₀ hb).mpr (by rw [mul_comm];exact W.property.upper hb)) le_rfl)

lemma val_sub (hr : 0 ≤ R) (D : Instance n) (H : ℕ) (hb : 0 < β) :
    Sub D H β R (val D H β R) := by
  letI : Nonempty (Values D H β R) := ⟨⟨_,sub_zero D H β hr⟩⟩
  constructor
  · intro s i
    constructor
    · apply ciSup_le
      exact fun W => ((W.property.lip s i).1).trans (below hb W.property _)
    apply ciSup_le
    exact fun W => ((W.property.lip s i).2).trans (add_le_add (below hb W.property s) le_rfl)
  intro s
  apply ciSup_le
  exact fun W => (W.property.low s).trans (best_mono D H hb (below hb W.property) s)

lemma fixed (hr : 0 ≤ R) (hR : ∀ i j, D.reward i j ≤ R) (H : ℕ) (hb : 0 < β) :
    val D H β R = best D H β (val D H β R) := by
  have sub := val_sub hr D H hb
  exact le_antisymm sub.low (below hb ⟨best_lip hr hR H hb sub.lip,best_mono D H hb sub.low⟩)

lemma j_increase (D : Instance n) (hb : 0 < β) (hr : 0 ≤ R) (h : Lip R V)
    (hc : Cap H z) (hle : s ≤ z) : J D H β V s ≤ J D H β V z := by
  induction z using WellFounded.induction (measure (popn (n:=n))).wf with
  | h z ih =>
    by_cases e : s=z
    · rw [e]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp e
    have hii : s i < z i := lt_of_le_of_ne (hle i) hi
    have he : incr (decr z i) i=z := by
      ext j;by_cases hj : j=i
      · subst j;simp [decr,incr];omega
      simp [incr,decr,hj]
    have hs : s ≤ decr z i := by
      intro j
      by_cases hj : j=i
      · subst j;simp [decr];omega
      simpa [decr,hj] using hle j
    have ht := popn_inc (decr z i) i
    rw [he] at ht
    have hc' : Cap H (incr (decr z i) i) := he.symm ▸ hc
    have hi' := (j_lip D hb hr h i hc').1
    rw [he] at hi'
    have hd := (inc_le (decr z i) i).trans he.le
    exact (ih _ (show popn (decr z i)<popn z by omega) (fun j => (hd j).trans (hc j)) hs).trans hi'

lemma legal_comp (h : deg b ≤ s) (k : Legal D H (residual D s b) c z) :
    Legal D H s (b+c) z := by
  refine ⟨fun i => ?_,k.cap,k.fixed⟩
  have ht : deg c i + z i ≤ s i - deg b i := (k.use i).trans (nrm D (s-deg b) i)
  have hb : deg b i ≤ s i := h i
  rw [Pi.add_apply,deg_add,Pi.add_apply];change deg b i + deg c i + z i ≤ s i;omega

lemma optimal_act (e : V = best D H β V) (h : deg b ≤ s) :
    earn D b + V (residual D s b) ≤ V s := by
  obtain ⟨c,z,k,t⟩ := attains D H β V (residual D s b)
  have h1 := compete β V (legal_comp h k)
  rw [earn_add,add_assoc,t,←e] at h1
  exact h1

lemma optimal_wait (e : V = best D H β V) (hs : normal D s=s) (hc : Cap H s) :
    J D H β V s ≤ V s := by
  have h := compete β V (show Legal D H s 0 s from ⟨by simp,hc,hs⟩)
  rwa [earn_zero,zero_add,←e] at h

lemma optimal_rule (e : V = best D H β V) (hb : 0 < β) (hr : 0 ≤ R) (h : Lip R V)
    (hc : Cap H s) :
    ∃ b, deg b ≤ s ∧ earn D b + V (residual D s b) = V s ∧
      J D H β V (residual D s b) = V (residual D s b) := by
  obtain ⟨b,z,k,t⟩ := attains D H β V s
  have ht := legal_res (D:=D) (bounded k) hc
  have h1 := j_increase D hb hr h ht.cap (state_le k)
  have h2 := optimal_act e (bounded k)
  have h3 := optimal_wait e ht.fixed ht.cap
  have e' : best D H β V s=V s := (congrFun e s).symm
  refine ⟨b,bounded k,?_,?_⟩ <;> linarith
end DP
end DynCore
end
end
section
open DynStochMatching.Reward
open Filter Topology
open scoped Classical
noncomputable section
namespace DynCore
namespace DP
set_option maxHeartbeats 1000000
set_option linter.all false
variable {n H : ℕ} {D : Instance n} {s z u : State n} {b c : Batch n} {R β : ℝ}

def rate (H : ℕ) : ℝ := 1/((H:ℝ)+1)
lemma rate_pos (H : ℕ) : 0 < rate H := by unfold rate;positivity
def normV (D : Instance n) (R : ℝ) (H : ℕ) (s : State n) :=
  val D H (rate H) R s-val D H (rate H) R 0
lemma norm_zero (D : Instance n) (R : ℝ) (H : ℕ) : normV D R H 0=0 := by simp [normV]
lemma norm_lip (D : Instance n) (hr : 0 ≤ R) (H : ℕ) : Lip R (normV D R H) := by
  intro u i;unfold normV
  obtain ⟨a,b⟩ := (val_sub hr D H (rate_pos H)).lip u i
  constructor <;> linarith

lemma norm_sub (D : Instance n) (H : ℕ) (R : ℝ) (s : State n) :
    gen D (normV D R H) s = gen D (val D H (rate H) R) s := by
  simp only [gen,normV,sub_sub_sub_cancel_right]

lemma offset (hr : 0 ≤ R) (hR : ∀ i j, D.reward i j ≤ R) (H : ℕ) :
    gen D (normV D R H) 0=rate H * val D H (rate H) R 0 := by
  have h := congrFun (fixed hr hR H (rate_pos H)) 0
  rw [at_zero,j_eq,eq_div_iff (add_pos_of_nonneg_of_pos (intensity_nn _ _) (rate_pos _)).ne'] at h
  rw [norm_sub];linarith

lemma norm_act (hr : 0 ≤ R) (hR : ∀ i j, D.reward i j ≤ R) (H : ℕ) (hs : deg b ≤ s) :
    earn D b+normV D R H (residual D s b) ≤ normV D R H s := by
  unfold normV
  linarith [optimal_act (fixed hr hR H (rate_pos H)) hs]

lemma norm_wait (hr : 0 ≤ R) (hR : ∀ i j, D.reward i j ≤ R) (hs : normal D s=s) (hc : Cap H s) :
    gen D (normV D R H) s ≤ gen D (normV D R H) 0 + rate H * normV D R H s := by
  have h := optimal_wait (fixed hr hR H (rate_pos H)) hs hc
  rw [j_eq,div_le_iff₀ (add_pos_of_nonneg_of_pos (intensity_nn _ _) (rate_pos _))] at h
  rw [offset hr hR,norm_sub,normV];linarith

lemma norm_rule (hr : 0 ≤ R) (hR : ∀ i j, D.reward i j ≤ R) (hc : Cap H s) :
    ∃ b, deg b ≤ s ∧ earn D b+normV D R H (residual D s b)=normV D R H s ∧
    gen D (normV D R H) (residual D s b) =
      gen D (normV D R H) 0 + rate H * normV D R H (residual D s b) := by
  obtain ⟨b,hb,e,he⟩ := optimal_rule (fixed hr hR H (rate_pos H)) (rate_pos H) hr
    (val_sub hr D H (rate_pos H)).lip hc
  refine ⟨b,hb,?_,?_⟩
  · unfold normV;linarith
  rw [j_eq,div_eq_iff (add_pos_of_nonneg_of_pos (intensity_nn _ _) (rate_pos _)).ne'] at he
  rw [offset hr hR,norm_sub,normV];linarith

lemma cluster (D : Instance n) (hr : 0 ≤ R) :
    ∃ V : State n → ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
    ∀ s, Tendsto (fun k => normV D R (φ k) s) atTop (𝓝 (V s)) := by
  have h : ∀ H, normV D R H ∈ Set.Icc (0 : State n → ℝ) (fun s => (popn s:ℝ)*R) := by
    intro H
    have ht := norm_lip D hr H
    constructor
    · intro s
      have h0 : (0 : State n) ≤ s := fun i => Nat.zero_le _
      simpa [norm_zero] using ht.mono h0
    · intro s
      simpa [norm_zero] using ht.bound s
  obtain ⟨V,_,φ,hφ,c⟩ := isCompact_Icc.tendsto_subseq h
  exact ⟨V,φ,hφ,tendsto_pi_nhds.mp c⟩
end DP
end DynCore
end
end
section
open DynStochMatching.Reward
open Filter Topology
open scoped Classical
noncomputable section
namespace DynCore
namespace DP
set_option maxHeartbeats 1000000
set_option linter.all false
variable {n H : ℕ} {D : Instance n} {s z u : State n} {b c : Batch n} {R β : ℝ}

lemma feasible_fin (s : State n) : {b : Batch n | deg b ≤ s}.Finite := by
  apply (Set.finite_Iic (fun i _ => s i : Batch n)).subset
  intro b hb i j
  have he : b i j ≤ ∑ k, b i k := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  exact he.trans ((Nat.le_add_right _ _).trans (show deg b i ≤ s i from hb i))

variable {φ : ℕ → ℕ} {V : State n → ℝ}
lemma eventually_cap (h : StrictMono φ) (s : State n) : ∀ᶠ k in atTop, Cap (φ k) s := by
  apply (eventually_ge_atTop (popn s)).mono
  intro k hk i
  exact le_trans (Finset.single_le_sum (f:=s) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    (hk.trans (h.id_le _))

lemma gen_limit (c : ∀ s, Tendsto (fun k => normV D R (φ k) s) atTop (𝓝 (V s))) (s : State n) :
    Tendsto (fun k => gen D (normV D R (φ k)) s) atTop (𝓝 (gen D V s)) := by
  unfold gen
  apply Tendsto.add
  · exact tendsto_finsetSum _ fun i _ => tendsto_const_nhds.mul ((c _).sub (c _))
  · exact tendsto_finsetSum _ fun i _ => tendsto_const_nhds.mul ((c _).sub (c _))

lemma rhs_limit (h : StrictMono φ)
    (c : ∀ s, Tendsto (fun k => normV D R (φ k) s) atTop (𝓝 (V s))) (s : State n) :
    Tendsto (fun k => gen D (normV D R (φ k)) 0 + rate (φ k)*normV D R (φ k) s)
      atTop (𝓝 (gen D V 0)) := by
  have ht : Tendsto (fun k => rate (φ k)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp h.tendsto_atTop
  simpa using (gen_limit c 0).add (ht.mul (c s))

lemma limit_rule (hr : 0 ≤ R) (hR : ∀ i j, D.reward i j ≤ R) (h : StrictMono φ)
    (c : ∀ s, Tendsto (fun k => normV D R (φ k) s) atTop (𝓝 (V s))) (s : State n) :
    ∃ b, deg b ≤ s ∧ earn D b+V (residual D s b)=V s ∧ gen D V (residual D s b)=gen D V 0 := by
  have he : ∃ᶠ k in atTop, ∃ b ∈ {b : Batch n | deg b ≤ s},
      earn D b+normV D R (φ k) (residual D s b)=normV D R (φ k) s ∧
      gen D (normV D R (φ k)) (residual D s b) =
        gen D (normV D R (φ k)) 0+rate (φ k)*normV D R (φ k) (residual D s b) :=
    ((eventually_cap h s).mono fun _ hk => norm_rule hr hR hk).frequently
  obtain ⟨b,hb,ht⟩ := (frequently_exists_finite (feasible_fin s)).mp he
  refine ⟨b,hb,?_,?_⟩
  · exact tendsto_nhds_unique_of_frequently_eq (tendsto_const_nhds.add (c _)) (c _)
      (ht.mono fun _ he => he.1)
  exact tendsto_nhds_unique_of_frequently_eq (gen_limit c _) (rhs_limit h c _)
    (ht.mono fun _ he => he.2)

theorem construct (hr : 0 ≤ R) (hR : ∀ i j, D.reward i j ≤ R) : Nonempty (Bellman D) := by
  obtain ⟨V,φ,h,c⟩ := cluster D hr
  choose B legal tight nxt using limit_rule hr hR h c
  refine ⟨⟨gen D V 0,V,R,B,?_,hr,?_,?_,?_,legal,tight,nxt,rfl⟩⟩
  · exact tendsto_nhds_unique_of_frequently_eq (c 0) tendsto_const_nhds
      (Eventually.frequently (Eventually.of_forall (fun _ => norm_zero _ _ _)))
  · intro s i
    exact ⟨le_of_tendsto_of_tendsto' (c _) (c _) (fun k => (norm_lip D hr (φ k) s i).1),
      le_of_tendsto_of_tendsto' (c _) ((c _).add tendsto_const_nhds)
        (fun k => (norm_lip D hr (φ k) s i).2)⟩
  · intro s hs
    exact le_of_tendsto_of_tendsto (gen_limit c s) (rhs_limit h c s)
      ((eventually_cap h s).mono fun k hk => norm_wait hr hR hs hk)
  intro s b hb
  exact le_of_tendsto_of_tendsto' (tendsto_const_nhds.add (c _)) (c s)
    fun _ => norm_act hr hR _ hb
end DP

theorem bellman {n : ℕ} (D : Instance n) (_ : 0 < n) : Nonempty (Bellman D) := by
  apply DP.construct (R:=∑ i, ∑ j, |D.reward i j|) (by positivity)
  intro i j
  exact (le_abs_self _).trans ((Finset.single_le_sum (f:=fun k => |D.reward i k|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f:=fun a => ∑ b, |D.reward a b|) (fun _ _ => by positivity) (Finset.mem_univ i)))
end DynCore
end
end
section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical
namespace DynCore
open DynStochMatching.Reward
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1000000
noncomputable section

lemma affine_lintegral {r : ℝ} (hr : 0 < r) (a : ℝ)
    {F : ℝ → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ x, F (a + x / r)) = ENNReal.ofReal r * ∫⁻ t, F t := by
  have he : Measure.map (fun x : ℝ => a + x / r) volume =
      ENNReal.ofReal r • (volume : Measure ℝ) := by
    simp only [div_eq_mul_inv]
    change Measure.map ((fun x : ℝ => a + x) ∘ fun x => x * r⁻¹) volume = _
    rw [←Measure.map_map (by fun_prop) (by fun_prop),Real.map_volume_mul_right
      (inv_ne_zero hr.ne'),inv_inv,abs_of_pos hr, Measure.map_smul, map_add_left_eq_self]
  rw [←lintegral_map hf (by fun_prop),he,lintegral_smul_measure];rfl

lemma density_meas : Measurable (exponentialPDF 1) := (measurable_exponentialPDFReal 1).ennreal_ofReal

lemma ae_ne_const (c : ℝ) : ∀ᵐ x ∂unitLaw, x ≠ c := by
  exact (ae_withDensity_iff density_meas).2 <|
    (show ∀ᵐ x : ℝ, x ≠ c by simp [ae_iff]).mono fun _ hx _ => hx

lemma hazard {r : ℝ} (hr : 0 < r) (a : ℝ) {F : ℝ → ℝ → ℝ≥0∞}
    (hf : Measurable (Function.uncurry F))
    (h : ∀ᵐ x ∂unitLaw, ∀ᵐ y ∂unitLaw, x < y → F (a+x/r) y = F (a+x/r) x) :
    (∫⁻ x, F (a+x/r) x ∂unitLaw) =
      ENNReal.ofReal r * ∫⁻ t, ∫⁻ y, (if a < t ∧ t < a+y/r then F t y else 0) ∂unitLaw := by
  have Hm : Measurable (fun q : ℝ × ℝ =>
      if a < q.1 ∧ q.1 < a+q.2/r then F q.1 q.2 else 0) := by
    exact Measurable.ite (by measurability) hf measurable_const
  have hmp := Measurable.lintegral_prod_right (ν:=unitLaw)
    (f:=fun t y => if a < t ∧ t < a+y/r then F t y else 0) Hm
  have hmf : Measurable (fun x => F (a+x/r) x) :=
    hf.comp (show Measurable fun x : ℝ => (a+x/r,x) by fun_prop)
  rw [←affine_lintegral hr a hmp]
  change (∫⁻ x, F (a+x/r) x ∂volume.withDensity (exponentialPDF 1)) = _
  rw [lintegral_withDensity_eq_lintegral_mul volume density_meas hmf]
  apply lintegral_congr_ae
  filter_upwards [(ae_withDensity_iff (μ := volume) density_meas).mp h,
    (show ∀ᵐ x : ℝ, x ≠ 0 by simp [ae_iff])] with x hx hx0
  simp only [Pi.mul_apply]
  rcases lt_or_gt_of_ne hx0 with hl|hl
  · simp [exponentialPDF_of_neg hl,show ¬a < a+x/r by
       have := div_neg_of_neg_of_pos hl hr;linarith]
  have hx' := hx (by rw [exponentialPDF_of_nonneg hl.le];positivity)
  have he : exponentialPDF 1 x = unitLaw (Set.Ioi x) := by
    rw [exponentialPDF_of_nonneg hl.le, one_mul, one_mul, ←tail hl.le, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have he' : (∫⁻ y, (if x < y then F (a+x/r) x else 0) ∂unitLaw) =
      F (a+x/r) x * unitLaw (Set.Ioi x) := by
    change (∫⁻ y, (Set.Ioi x).indicator (fun _ => F (a+x/r) x) y ∂unitLaw) = _
    rw [lintegral_indicator measurableSet_Ioi, setLIntegral_const]
  rw [he,mul_comm,←he']
  apply lintegral_congr_ae
  filter_upwards [hx'] with y hy
  simp only [add_lt_add_iff_left,div_lt_div_iff_of_pos_right hr, lt_add_iff_pos_right,
    div_pos hl hr, true_and]
  by_cases e : x < y
  · simp [e,hy e]
  simp [e]

lemma refresh (i : Seed) {g : RandomSeeds → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ ω, g ω ∂seedLaw) = ∫⁻ ω, ∫⁻ x, g (setAt i ω x) ∂unitLaw ∂seedLaw := by
  rw [← (pres_setAt i).lintegral_comp hg]
  exact lintegral_prod _ (hg.comp (measurable_setAt i)).aemeasurable

lemma refreshed (i : Seed) {P : RandomSeeds → Prop} (h : ∀ᵐ ω ∂seedLaw, P ω) :
    ∀ᵐ ω ∂seedLaw, ∀ᵐ x ∂unitLaw, P (setAt i ω x) :=
  Measure.ae_ae_of_ae_prod ((pres_setAt i).quasiMeasurePreserving.ae h)

lemma compensate (i : Seed) {r : ℝ} (hr : 0 < r)
    {A : RandomSeeds → ℝ} (ha : Measurable A)
    (e : ∀ ω x, A (setAt i ω x) = A ω)
    {F : ℝ → RandomSeeds → ℝ≥0∞} (hf : Measurable (Function.uncurry F))
    (h : ∀ᵐ ω ∂seedLaw, ∀ᵐ x ∂unitLaw, ∀ᵐ y ∂unitLaw, x < y →
      F (A ω+x/r) (setAt i ω y) = F (A ω+x/r) (setAt i ω x)) :
    (∫⁻ ω, F (A ω+ω i/r) ω ∂seedLaw) =
      ENNReal.ofReal r * ∫⁻ t, ∫⁻ ω, (if A ω < t ∧ t < A ω+ω i/r then F t ω else 0) ∂seedLaw := by
  let f (t : ℝ) (ω : RandomSeeds) :=
    if A ω < t ∧ t < A ω+ω i/r then F t ω else 0
  have mf : Measurable (Function.uncurry f) := by
    exact Measurable.ite (by measurability) hf measurable_const
  have mg : Measurable (fun ω : RandomSeeds => F (A ω+ω i/r) ω) :=
    hf.comp (show Measurable (fun ω : RandomSeeds => (A ω+ω i/r,ω)) by fun_prop)
  have mz : Measurable (fun ω => ∫⁻ t, f t ω) :=
    Measurable.lintegral_prod_right (f:=fun ω t => f t ω) (mf.comp measurable_swap)
  rw [lintegral_lintegral_swap (f:=f) mf.aemeasurable, refresh i mg, refresh i mz,
    ← lintegral_const_mul _ (Measurable.lintegral_prod_right (ν:=unitLaw)
      (f:=fun ω x => ∫⁻ t, f t (setAt i ω x)) (mz.comp (measurable_setAt i)))]
  apply lintegral_congr_ae
  filter_upwards [h] with ω hω
  let g (t y : ℝ) := F t (setAt i ω y)
  have me : Measurable (fun y => setAt i ω y) :=
    (measurable_setAt i).comp (measurable_const.prodMk measurable_id)
  have mg' : Measurable (Function.uncurry g) :=
    hf.comp (measurable_fst.prodMk (me.comp measurable_snd))
  have mf' : Measurable (Function.uncurry fun y t => f t (setAt i ω y)) :=
    mf.comp (measurable_snd.prodMk (me.comp measurable_fst))
  rw [lintegral_lintegral_swap mf'.aemeasurable]
  simpa only [f,g,e,show ∀ v, setAt i ω v i = v by simp [setAt]]
    using hazard hr (A ω) mg' hω

lemma factor (i : Seed) {G : RandomSeeds → ℝ≥0∞} (hg : Measurable G)
    (h : ∀ᵐ ω ∂seedLaw, ∀ᵐ u ∂unitLaw, G (setAt i ω u) = G ω)
    {P : ℝ → Prop} [DecidablePred P] (hp : MeasurableSet {u | P u}) :
    (∫⁻ ω, (if P (ω i) then G ω else 0) ∂seedLaw) =
      unitLaw {u | P u} * ∫⁻ ω, G ω ∂seedLaw := by
  have mp : MeasurableSet {ω : RandomSeeds | P (ω i)} := hp.preimage (measurable_pi_apply i)
  have mq : Measurable (fun ω : RandomSeeds => if P (ω i) then G ω else 0) := Measurable.ite mp hg measurable_const
  rw [refresh i mq,
    ←lintegral_const_mul _ hg]
  apply lintegral_congr_ae
  filter_upwards [h] with ω hω
  have he : (∫⁻ u, {u | P u}.indicator (fun _ => G ω) u ∂unitLaw) =
      unitLaw {u | P u} * G ω := by
    rw [lintegral_indicator hp,setLIntegral_const,mul_comm]
  rw [←he]
  apply lintegral_congr_ae
  filter_upwards [hω] with u hu
  rw [hu];simp [setAt,Set.indicator]

lemma factor_pair (i j : Seed) (hij : i ≠ j) {G : RandomSeeds → ℝ≥0∞} (hg : Measurable G)
    (h : ∀ᵐ ω ∂seedLaw, ∀ᵐ u ∂unitLaw, ∀ᵐ v ∂unitLaw, G (setAt j (setAt i ω u) v) = G ω)
    {P : ℝ → ℝ → Prop} [∀ u v, Decidable (P u v)]
    (hp : MeasurableSet {p : ℝ × ℝ | P p.1 p.2}) :
    (∫⁻ ω, (if P (ω i) (ω j) then G ω else 0) ∂seedLaw) =
      (unitLaw.prod unitLaw) {p : ℝ × ℝ | P p.1 p.2} * ∫⁻ ω, G ω ∂seedLaw := by
  let Q (ω : RandomSeeds) := if P (ω i) (ω j) then G ω else 0
  have mq : Measurable Q := Measurable.ite
    (hp.preimage (show Measurable (fun ω : RandomSeeds => (ω i,ω j)) by fun_prop)) hg measurable_const
  have mp : Measurable (fun ω => ∫⁻ v, Q (setAt j ω v) ∂unitLaw) :=
    Measurable.lintegral_prod_right (f:=fun ω v => Q (setAt j ω v)) (mq.comp (measurable_setAt j))
  rw [refresh j mq,refresh i mp,←lintegral_const_mul _ hg]
  apply lintegral_congr_ae
  filter_upwards [h] with ω hω
  have he : (∫⁻ p, {p : ℝ × ℝ | P p.1 p.2}.indicator (fun _ => G ω) p ∂unitLaw.prod unitLaw) =
      (unitLaw.prod unitLaw) {p : ℝ × ℝ | P p.1 p.2} * G ω := by
    rw [lintegral_indicator hp,setLIntegral_const,mul_comm]
  rw [←he,lintegral_prod _ (Measurable.indicator measurable_const hp).aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [hω] with u hu
  apply lintegral_congr_ae
  filter_upwards [hu] with v hv
  unfold Q;rw [hv];simp [setAt,Set.indicator,Function.update_of_ne hij]
end
end DynCore
end
section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical
namespace DynCore
open DynStochMatching.Reward
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1000000
noncomputable section

variable {n : ℕ} {D : Instance n} {ω : RandomSeeds}

abbrev total (D : Instance n) := totalArrivalRate D.toMarkedPoissonData
abbrev arr (D : Instance n) := arrivalTime D.toMarkedPoissonData
abbrev kind (D : Instance n) := arrivalType D.toMarkedPoissonData
abbrev dep (D : Instance n) := departureTime D
abbrev μ (D : Instance n) (i : Fin n) := finiteDeathRate (D.lifetime i)
def beginAt (D : Instance n) (ω : RandomSeeds) (k : ℕ) :=
  ∑ q ∈ Finset.range k, ω (q,0) / total D

def Positive (ω : RandomSeeds) := ∀ i, 0 < ω i

structure Path (D : Instance n) (ω : RandomSeeds) : Prop where
  pos : Positive ω
  birth : ∀ k, 0 < arr D ω k
  strict : StrictMono (arr D ω)
  typ : ∀ k, ∃ i, kind D ω k = some i
  grows : Tendsto (arr D ω) atTop atTop
  dep_arr : ∀ k m, k ≠ m → dep D ω k ≠ arr D ω m
  dep_dep : ∀ k m, k ≠ m → dep D ω k ≠ dep D ω m
lemma total_pos (D : Instance n) (hn : 0 < n) : 0 < total D := by
  letI : NeZero n := ⟨hn.ne'⟩
  exact Finset.sum_pos (fun i _ => D.positive i) Finset.univ_nonempty

lemma arr_eq (D : Instance n) (ω : RandomSeeds) (k : ℕ) :
    arr D ω k = beginAt D ω k + ω (k,0) / total D :=
  Finset.sum_range_succ _ k

lemma arr_pos (D : Instance n) (hn : 0 < n) (hω : Positive ω) (k : ℕ) : 0 < arr D ω k := by
  rw [arr_eq]
  exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun j _ =>
    (div_pos (hω _) (total_pos D hn)).le) (div_pos (hω _) (total_pos D hn))

lemma arr_strict (D : Instance n) (hn : 0 < n) (hω : Positive ω) : StrictMono (arr D ω) := by
  apply strictMono_nat_of_lt_succ;intro k
  rw [arr_eq D ω (k+1)]
  exact lt_add_of_pos_right _ (div_pos (hω _) (total_pos D hn))

lemma kind_some (D : Instance n) (hn : 0 < n) (hω : Positive ω) (k : ℕ) :
    ∃ i, kind D ω k = some i := by
  by_contra! h
  have hn' : kind D ω k = none := by
    cases e : kind D ω k with
    | some i => exact False.elim (h i e)
    | none => rfl
  let i : Fin n := ⟨n-1,by omega⟩
  unfold kind arrivalType categorical at hn'
  rw [List.find?_eq_none] at hn'
  have hi := hn' i (List.mem_finRange i)
  have he : Finset.univ.filter (fun j => j ≤ i) = Finset.univ := by
    ext j;simp [i,Fin.le_def];omega
  simp only [he, ←Finset.sum_div,decide_eq_true_eq] at hi
  change ¬Real.exp (-ω (k,1)) < total D / total D at hi
  rw [div_self (total_pos D hn).ne',Real.exp_lt_one_iff,neg_neg_iff_pos] at hi
  exact hi (hω _)

lemma dep_eq {i : Fin n} {k : ℕ} (h : kind D ω k = some i) :
    dep D ω k = arr D ω k + ω (k,2) / μ D i := by
  unfold dep departureTime
  rw [show arrivalType _ _ _ = some i from h]
  cases e : D.lifetime i <;> simp [arr,μ,e,finiteDeathRate,lifetimeDuration]

lemma dep_ge (D : Instance n) (hω : Positive ω) (k : ℕ) :
    arr D ω k ≤ dep D ω k := by
  unfold dep departureTime
  split
  · rename_i i _
    cases D.lifetime i with
    | immediate => simp [lifetimeDuration,arr]
    | exponential r hr => exact le_add_of_nonneg_right (div_pos (hω _) hr).le
  · simp [arr]

instance vl_meas : MeasurableSpace VertexLabel := ⊤
instance vl_smc : MeasurableSingletonClass VertexLabel := ⟨fun _ => trivial⟩
instance vl_count : Countable VertexLabel := by
  refine Function.Injective.countable (f:=fun l => match l with
    | .isolated => 0 | .passive => 1 | .active k => k+2) ?_
  rintro (_|_|_) (_|_|_) <;> simp

instance opt_meas {α : Type} : MeasurableSpace (Option α) := ⊤
instance opt_smc {α : Type} : MeasurableSingletonClass (Option α) := ⟨fun _ => trivial⟩

@[fun_prop] lemma arr_meas (D : Instance n) (k : ℕ) :
    Measurable (fun ω => arr D ω k) := by unfold arr arrivalTime;fun_prop

@[fun_prop] lemma begin_meas (D : Instance n) (k : ℕ) :
    Measurable (fun ω => beginAt D ω k) := by unfold beginAt;fun_prop

@[fun_prop] lemma cat_meas (n : ℕ) (p : Fin n → ℝ) :
    Measurable (categorical n p) := by
  unfold categorical
  induction List.finRange n with
  | nil => exact measurable_const
  | cons i l ih =>
    simp only [List.find?_cons,Bool.decide_eq_true]
    have hb (z : Prop) [Decidable z] (v : Option (Fin n)) :
        (match decide z with | true => some i | false => v) = if z then some i else v := by
      by_cases hz : z <;> simp [hz]
    convert (Measurable.ite (p:=fun u => u < ∑ j ∈ Finset.univ.filter (fun j => j ≤ i), p j)
      (by measurability) (measurable_const (a:=some i)) ih) using 1
    funext u; split <;> simp_all
    infer_instance

@[fun_prop] lemma kind_meas (D : Instance n) (k : ℕ) :
    Measurable (fun ω => kind D ω k) := by unfold kind arrivalType;fun_prop
@[fun_prop] lemma dep_meas (D : Instance n) (k : ℕ) :
    Measurable (fun ω => dep D ω k) := by
  let f (p : ℝ × Option (Fin n)) := match p.2 with
    | some i => lifetimeDuration (D.lifetime i) p.1
    | none => (0 : ℝ)
  have mf : Measurable f := by
    apply measurable_from_prod_countable_left
    rintro (_|i)
    · exact measurable_const
    · cases e : D.lifetime i <;>simp [f,e,lifetimeDuration] <;> fun_prop
  exact (arr_meas D k).add (mf.comp ((measurable_pi_apply (k,2)).prodMk (kind_meas D k)))

@[fun_prop] lemma label_meas (D : Instance n) (x : Flow n) (i : Fin n) :
    Measurable (fun p : ℝ × ℝ => labelVertex D x i p.1 p.2) := by
  unfold labelVertex
  refine Measurable.ite (by measurability) measurable_const (Measurable.ite
    (by measurability) measurable_const ?_)
  exact (measurable_of_countable (fun l : Option (Fin (support x i).length) =>
    match l with | some j => VertexLabel.active j.val | none => .isolated)).comp
      ((cat_meas _ _).comp measurable_snd)

@[fun_prop] lemma label_agent_meas (D : Instance n) (x : Flow n) (k : ℕ) :
    Measurable (fun ω => agentLabel D x ω k) := by
  let f (p : (ℝ × ℝ) × Option (Fin n)) := match p.2 with
    | none => VertexLabel.isolated
    | some i => labelVertex D x i p.1.1 p.1.2
  have mf : Measurable f := by
    apply measurable_from_prod_countable_left
    rintro (_|i)
    · exact measurable_const
    exact label_meas D x i
  exact mf.comp (show Measurable (fun ω : RandomSeeds =>
    ((Real.exp (-ω (k,3)),Real.exp (-ω (k,4))), kind D ω k)) by fun_prop)

lemma seed_large : ∀ᵐ ω ∂seedLaw, ∀ m : ℕ, ∃ k : ℕ, (m : ℝ) < ω (k,0) := by
  apply ae_all_iff.mpr;intro m
  rw [ae_iff]
  have hp : unitLaw (Set.Iic m) < 1 := by
    rw [←ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.one_ne_top,ENNReal.toReal_one,
      ← measureReal_def,←cdf_eq_real, cdf_expMeasure_eq (by norm_num), if_pos (Nat.cast_nonneg _)]
    exact sub_lt_self _ (Real.exp_pos _)
  apply le_zero_iff.mp
  apply ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hp)
  intro j
  let s := (Finset.range j).image (fun k : ℕ => (k,(0 : ℕ)))
  have h := Measure.infinitePi_pi (fun _ : Seed => unitLaw)
    (s:=s) (t:=fun _ => Set.Iic (m : ℝ)) (fun _ _ => measurableSet_Iic)
  have sc : s.card = j := by simp [s,Finset.card_image_of_injective _ (show Function.Injective
    (fun k : ℕ => (k,(0 : ℕ))) from fun _ _ h => (Prod.mk.inj h).1)]
  rw [Finset.prod_const,sc] at h
  rw [←h]
  apply measure_mono
  intro ω hω i hi
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hi
  exact le_of_not_gt fun hk => hω ⟨k,hk⟩

lemma grows_seed (D : Instance n) (hn : 0 < n) :
    ∀ᵐ ω ∂seedLaw, Tendsto (arr D ω) atTop atTop := by
  filter_upwards [pos_all,seed_large] with ω hw hm
  refine tendsto_atTop.2 fun t => ?_
  obtain ⟨m, hmt⟩ := exists_nat_gt (t * total D)
  obtain ⟨k, hkm⟩ := hm m
  filter_upwards [eventually_ge_atTop k] with j hj
  apply le_trans _ ((arr_strict D hn hw).monotone hj)
  rw [arr_eq]
  apply le_add_of_nonneg_of_le
  · exact Finset.sum_nonneg fun _ _ => (div_pos (hw _) (total_pos D hn)).le
  exact (le_div_iff₀ (total_pos D hn)).2 (hmt.trans hkm).le

lemma avoids (i : Seed) (A : RandomSeeds → ℝ) (ha : Measurable A)
    (e : ∀ ω x, A (setAt i ω x) = A ω) :
    ∀ᵐ ω ∂seedLaw, ω i ≠ A ω := by
  have hm : MeasurableSet {ω : RandomSeeds | ω i ≠ A ω} :=
    (measurableSet_eq_fun (measurable_pi_apply i) ha).compl
  rw [←(pres_setAt i).map_eq,ae_map_iff (measurable_setAt i).aemeasurable hm,
    Measure.ae_prod_iff_ae_ae (p:=fun z => setAt i z.1 z.2 i ≠ A (setAt i z.1 z.2)) (hm.preimage (measurable_setAt i))]
  simp only [e,show ∀ ω v, setAt i ω v i = v by simp [setAt]]
  exact Eventually.of_forall fun ω => ae_ne_const (A ω)

lemma begin_set (D : Instance n) (ω : RandomSeeds) (k : ℕ) (v : ℝ) :
    beginAt D (setAt (k,0) ω v) k = beginAt D ω k := by
  apply Finset.sum_congr rfl
  intro j hj
  simp [setAt,Function.update_of_ne (show (j,0) ≠ (k,(0:ℕ)) by
    simp [(Finset.mem_range.mp hj).ne])]

lemma arr_set (D : Instance n) (ω : RandomSeeds) {k m b : ℕ} (v : ℝ)
    (h : b ≠ 0 ∨ m < k) : arr D (setAt (k,b) ω v) m = arr D ω m := by
  apply Finset.sum_congr rfl
  intro j hj
  have := Finset.mem_range.mp hj
  simp [setAt,Function.update_of_ne (show (j,0) ≠ (k,b) by simp;omega)]

lemma kind_set (D : Instance n) (ω : RandomSeeds) {k m b : ℕ} (v : ℝ)
    (h : b ≠ 1 ∨ m ≠ k) : kind D (setAt (k,b) ω v) m = kind D ω m := by
  simp [kind, arrivalType,setAt,Function.update_of_ne (show (m,1) ≠ (k,b) by simp;omega)]

lemma dep_set (D : Instance n) (ω : RandomSeeds) {k m b : ℕ} (v : ℝ)
    (h : b ≠ 0 ∨ m < k) (h' : b ≠ 1 ∨ m ≠ k) (h'' : b ≠ 2 ∨ m ≠ k) :
    dep D (setAt (k,b) ω v) m = dep D ω m := by
  unfold dep departureTime
  rw [show arrivalTime _ _ _ = _ from arr_set (m:=m) (k:=k) (b:=b) D ω v h,
      show arrivalType _ _ _ = _ from kind_set (m:=m) (k:=k) (b:=b) D ω v h']
  simp [setAt,Function.update_of_ne (show (m,2) ≠ (k,b) by simp;omega),arr,kind]

lemma collision_ae (D : Instance n) (k : ℕ) (A : RandomSeeds → ℝ) (ha : Measurable A)
    (e : ∀ ω x, A (setAt (k,2) ω x) = A ω) :
    ∀ᵐ ω ∂seedLaw, ∀ i, kind D ω k = some i → 0 < μ D i → dep D ω k ≠ A ω := by
  apply ae_all_iff.mpr;intro i
  filter_upwards [avoids (k,2) (fun ω => (A ω-arr D ω k)*μ D i) (by fun_prop)
    (by intro ω x; rw [e,arr_set D ω x (Or.inl (by decide))])] with ω h hi hh
  rw [dep_eq hi]
  intro he
  exact h ((div_eq_iff hh.ne').mp (show ω (k,2)/μ D i = A ω-arr D ω k by linarith))

lemma dep_dichotomy {k : ℕ} {i : Fin n} (hi : kind D ω k = some i) :
    dep D ω k = arr D ω k ∨ 0 < μ D i := by
  rw [dep_eq hi];cases e : D.lifetime i <;> simp [μ,e,finiteDeathRate, *]

theorem path_ae (D : Instance n) (hn : 0 < n) : ∀ᵐ ω ∂seedLaw, Path D ω := by
  have ha : ∀ᵐ ω ∂seedLaw, ∀ k m, k ≠ m → dep D ω k ≠ arr D ω m := by
    apply ae_all_iff.mpr;intro k;apply ae_all_iff.mpr;intro m
    filter_upwards [pos_all,collision_ae D k (fun ω => arr D ω m) (arr_meas D m)
      (fun ω x => arr_set D ω x (.inl (by decide)))] with ω hω hs hkm
    obtain ⟨i,hi⟩ := kind_some D hn hω k
    rcases dep_dichotomy hi with h|h
    · rw [h];exact (arr_strict D hn hω).injective.ne hkm
    exact hs i hi h
  have hb : ∀ᵐ ω ∂seedLaw, ∀ k m, k ≠ m → dep D ω k ≠ dep D ω m := by
    apply ae_all_iff.mpr;intro k;apply ae_all_iff.mpr;intro m
    by_cases e : k = m
    · simp [e]
    filter_upwards [pos_all,ha,collision_ae D k (fun ω => dep D ω m) (dep_meas D m)
      (fun ω x => dep_set D ω x (.inl (by decide)) (.inl (by decide)) (.inr (Ne.symm e)))]
      with ω hω hh hs hkm
    obtain ⟨i,hi⟩ := kind_some D hn hω k
    rcases dep_dichotomy hi with h|h
    · rw [h];exact (hh m k (Ne.symm e)).symm
    exact hs i hi h
  filter_upwards [pos_all,grows_seed D hn, ha,hb] with ω hw hg ha' hb'
  exact ⟨hw,arr_pos D hn hw,arr_strict D hn hw,kind_some D hn hw,hg,ha',hb'⟩

lemma compensate_le (i : Seed) {r : ℝ} (hr : 0 < r)
    {A : RandomSeeds → ℝ} (ha : Measurable A)
    (e : ∀ ω x, A (setAt i ω x) = A ω)
    {F : ℝ → RandomSeeds → ℝ≥0∞} (hf : Measurable (Function.uncurry F))
    (h : ∀ᵐ ω ∂seedLaw, ∀ᵐ x ∂unitLaw, ∀ᵐ y ∂unitLaw, x < y →
      F (A ω+x/r) (setAt i ω y) = F (A ω+x/r) (setAt i ω x)) :
    (∫⁻ ω, F (A ω+ω i/r) ω ∂seedLaw) =
      ENNReal.ofReal r * ∫⁻ t, ∫⁻ ω, (if A ω < t ∧ t ≤ A ω+ω i/r then F t ω else 0) ∂seedLaw := by
  rw [compensate i hr ha e hf h]
  congr 1
  refine lintegral_congr_ae (Eventually.of_forall fun t => lintegral_congr_ae ?_)
  filter_upwards [avoids i (fun ω => (t-A ω)*r) (by fun_prop)
    (fun ω x => by rw [e])] with ω hω
  have hne : t ≠ A ω + ω i/r := fun he =>
    hω ((div_eq_iff hr.ne').mp (by linarith))
  simp only [le_iff_lt_or_eq,or_iff_left hne]
end
end DynCore
end
section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical
namespace DynCore
open DynStochMatching.Reward
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1000000
noncomputable section

variable {n : ℕ}

def actNow (D : Instance n) (π : MatchingPolicy) (ω : RandomSeeds) (t : ℝ) :=
  let S := Finset.range (arrivalCutoff D ω t)
  (S ×ˢ S).filter fun e => π e ω = ENNReal.ofReal t

def preNow (D : Instance n) (π : MatchingPolicy) (ω : RandomSeeds) (t : ℝ) : State n :=
  fun i => ((availableBefore D π ω t).filterMap (kind D ω)).count i

def postNow (D : Instance n) (π : MatchingPolicy) (ω : RandomSeeds) (t : ℝ) : State n :=
  fun i => ((Finset.range (arrivalCutoff D ω t)).filter fun k =>
    kind D ω k = some i ∧ t < dep D ω k ∧ unmatchedAt π ω k t).card

def event (D : Instance n) (ω : RandomSeeds) (t : ℝ) : Prop :=
  (∃ k, arr D ω k = t) ∨ ∃ k, dep D ω k = t

def follows (D : Instance n) (π : MatchingPolicy) (B : Bellman D) : Prop :=
  ∀ᵐ ω ∂seedLaw, ∀ t, event D ω t →
    (∑ e ∈ actNow D π ω t, pairReward D ω e) + B.V (postNow D π ω t) = B.V (preNow D π ω t) ∧
      gen D B.V (postNow D π ω t) = B.g

end
end DynCore
end
section
open DynStochMatching.Reward
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical
noncomputable section
namespace DynCore
namespace Fire
set_option linter.all false
set_option maxHeartbeats 1200000
variable {n : ℕ} {D : Instance n} {ω : RandomSeeds} {s : State n} {b : Batch n}

abbrev Edge := ℕ × ℕ
abbrev Pairs := Finset Edge
abbrev Types (n : ℕ) := ℕ → Option (Fin n)

def free (E : Pairs) (k : ℕ) := ∀ e ∈ E, e.1 ≠ k ∧ e.2 ≠ k
def left (A : Finset ℕ) (E : Pairs) := A.filter (free E)
def counts (K : Types n) (A : Finset ℕ) : State n := fun i => (A.filter (fun k => K k=some i)).card
def valEdge (D : Instance n) (K : Types n) (e : Edge) : ℝ :=
  match K e.1, K e.2 with
  | some i, some j => D.reward i j
  | _, _ => 0

structure Play (D : Instance n) (K : Types n) (A : Finset ℕ) (E : Pairs) (b : Batch n) : Prop where
  valid : ∀ e ∈ E, e.1 ∈ A ∧ e.2 ∈ A ∧ e.1 < e.2
  disj : ∀ e ∈ E, ∀ f ∈ E, sharesAgent e f → e=f
  pay : ∑ e ∈ E, valEdge D K e = earn D b
  rest : counts K (left A E) + deg b = counts K A

variable {K : Types n} {A : Finset ℕ} {E : Pairs} {i j : Fin n} {u v : ℕ}

lemma counts_erase (hu : u ∈ A) (hk : K u=some i) (j : Fin n) :
    counts K (A.erase u) j + (if i=j then 1 else 0) = counts K A j := by
  unfold counts
  rw [Finset.filter_erase]
  by_cases e : i=j
  · subst j;rw [if_pos rfl]
    exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨hu,hk⟩)
  rw [if_neg e,add_zero,Finset.erase_eq_of_notMem (by simp [hk,e])]

lemma pick (h : 0 < counts K A i) : ∃ u ∈ A, K u=some i := by
  obtain ⟨u,hu⟩ := Finset.card_pos.mp h
  exact ⟨u,Finset.mem_filter.mp hu⟩

lemma pair (K : Types n) (ha : deg (DP.single i j) ≤ counts K A) :
    ∃ u v, u ∈ A ∧ v ∈ A ∧ u<v ∧
    (K u=some i ∧ K v=some j ∨ K u=some j ∧ K v=some i) ∧
    counts K ((A.erase u).erase v)+deg (DP.single i j) = counts K A := by
  have h : 0 < counts K A i := by
    have t : deg (DP.single i j) i ≤ counts K A i := ha i
    rw [DP.single_deg,if_pos rfl] at t;omega
  obtain ⟨u,hu,ku⟩ := pick h
  have h2 : 0 < counts K (A.erase u) j := by
    have t : deg (DP.single i j) j ≤ counts K A j := ha j
    rw [DP.single_deg,if_pos rfl] at t
    have := counts_erase hu ku j;omega
  obtain ⟨v,hv,kv⟩ := pick h2
  have he : counts K ((A.erase u).erase v)+deg (DP.single i j) = counts K A := by
    ext k
    rw [Pi.add_apply,DP.single_deg]
    have := counts_erase hu ku k
    have := counts_erase hv kv k
    omega
  obtain ⟨hne,hva⟩ := Finset.mem_erase.mp hv
  rcases lt_or_gt_of_ne hne with hlt|hlt
  · exact ⟨v,u,hva,hu,hlt,Or.inr ⟨kv,ku⟩,by rw [Finset.erase_right_comm];exact he⟩
  exact ⟨u,v,hu,hva,hlt,Or.inl ⟨ku,kv⟩,he⟩

lemma extend {c : Batch n} (hu : u ∈ A) (hv : v ∈ A) (hlt : u<v)
    (hk : K u=some i ∧ K v=some j ∨ K u=some j ∧ K v=some i)
    (he : counts K ((A.erase u).erase v)+deg (DP.single i j) = counts K A)
    (h : Play D K ((A.erase u).erase v) E c) :
    Play D K A (insert (u,v) E) (c+DP.single i j) := by
  have hd (e) (hm : e ∈ E) : ¬ sharesAgent (u,v) e := by
    have hh := h.valid e hm
    simp only [Finset.mem_erase] at hh
    simp only [sharesAgent];grind
  have hf : (u,v) ∉ E := fun hh => hd _ hh (Or.inl rfl)
  refine ⟨?_,?_,?_,?_⟩
  · intro e hm
    rcases Finset.mem_insert.mp hm with rfl|h1
    · exact ⟨hu,hv,hlt⟩
    have := h.valid e h1
    simp only [Finset.mem_erase] at this
    exact ⟨this.1.2.2,this.2.1.2.2,this.2.2⟩
  · intro e hm f ht sh
    rcases Finset.mem_insert.mp hm with rfl|h1 <;> rcases Finset.mem_insert.mp ht with rfl|h2
    · rfl
    · exact False.elim (hd _ h2 sh)
    · exact False.elim (hd _ h1 (by unfold sharesAgent at *;grind))
    exact h.disj _ h1 _ h2 sh
  · rw [Finset.sum_insert hf,h.pay,DP.earn_add,DP.single_earn,add_comm]
    rcases hk with ⟨a,d⟩|⟨a,d⟩ <;> simp [valEdge,a,d,D.symmetric i j]
  · have hleft : left A (insert (u,v) E)=left ((A.erase u).erase v) E := by
      ext k;simp [left,free];grind
    rw [hleft,DP.deg_add,←add_assoc,h.rest,he]

lemma realize (D : Instance n) (K : Types n) (A : Finset ℕ) (b : Batch n) (hb : deg b ≤ counts K A) :
    ∃ E, Play D K A E b := by
  induction A using Finset.strongInductionOn generalizing b with
  | _ A ih =>
    by_cases ht : ∃ i, 0 < deg b i
    · obtain ⟨k,hk⟩ := ht
      obtain ⟨i,j,c,rfl,_⟩ := DP.pop_edge k hk
      rw [DP.deg_add] at hb
      obtain ⟨u,v,hu,hv,hlt,hk,he⟩ := pair (i:=i) (j:=j) (A:=A) K
        (fun a => (Nat.le_add_left _ _).trans (hb a))
      have hs : (A.erase u).erase v ⊂ A :=
        (Finset.erase_subset _ _).trans_ssubset (Finset.erase_ssubset hu)
      rw [←he] at hb
      obtain ⟨E,hE⟩ := ih _ hs c (le_of_add_le_add_right hb)
      exact ⟨_,extend hu hv hlt hk he hE⟩
    have he : b=0 := by
      ext i j
      have hu : b i j ≤ ∑ k, b i k := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      exact Nat.eq_zero_of_le_zero ((hu.trans (Nat.le_add_right _ _)).trans
        (le_of_not_gt (fun hi => ht ⟨i,hi⟩)))
    subst b
    exact ⟨∅,by constructor <;> simp [left,show free ∅ = fun _ => True by ext;simp [free]]⟩
end Fire
end DynCore
end
end
section
open DynStochMatching.Reward
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical
noncomputable section
namespace DynCore
namespace Fire
set_option linter.all false
set_option maxHeartbeats 1200000
variable {n : ℕ} {D : Instance n} {ω : RandomSeeds} {s : State n} {b : Batch n}

def onEdge (f : ℕ → ℕ) (e : Edge) : Edge := (f e.1,f e.2)
variable {K T : Types n} {A : Finset ℕ} {E : Pairs} {f : ℕ → ℕ}
lemma rename_counts (hf : Set.InjOn f A) (he : ∀ i ∈ A, K (f i)=T i) :
    counts K (A.image f)=counts T A := by
  ext i
  have heq : (A.image f).filter (fun k => K k=some i)=(A.filter (fun k => T k=some i)).image f := by
    ext k
    simp only [Finset.mem_filter,Finset.mem_image]
    constructor
    · rintro ⟨⟨j,hj,rfl⟩,h⟩;exact ⟨j,⟨hj,(he j hj).symm.trans h⟩,rfl⟩
    rintro ⟨j,⟨hj,h⟩,rfl⟩;exact ⟨⟨j,hj,rfl⟩,(he _ hj).trans h⟩
  unfold counts;rw [heq]
  exact Finset.card_image_of_injOn (hf.mono (Finset.filter_subset _ _))

lemma rename_play (h : Play D T A E b) (hf : StrictMonoOn f A)
    (he : ∀ i ∈ A, K (f i)=T i) :
    Play D K (A.image f) (E.image (onEdge f)) b := by
  have hi := hf.injOn
  have ie : Set.InjOn (onEdge f) E := by
    intro e he f' hf' heq
    have a := h.valid _ he
    have b := h.valid _ hf'
    exact Prod.ext (hi a.1 b.1 (congrArg Prod.fst heq)) (hi a.2.1 b.2.1 (congrArg Prod.snd heq))
  have hleft : left (A.image f) (E.image (onEdge f))=(left A E).image f := by
    ext k
    simp only [left,Finset.mem_filter,Finset.mem_image]
    constructor
    · rintro ⟨⟨i,hai,rfl⟩,h1⟩
      refine ⟨i,⟨hai,fun e he => ?_⟩,rfl⟩
      obtain ⟨a,b⟩ := h1 (onEdge f e) (Finset.mem_image_of_mem _ he)
      exact ⟨fun h => a (congrArg f h),fun h => b (congrArg f h)⟩
    rintro ⟨i,⟨hai,hi'⟩,rfl⟩
    refine ⟨⟨i,hai,rfl⟩,fun e he => ?_⟩
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨m,n,_⟩ := h.valid _ ha
    exact ⟨fun e => (hi' _ ha).1 (hi m hai e),fun e => (hi' _ ha).2 (hi n hai e)⟩
  constructor
  · intro e he
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨m,n,l⟩ := h.valid _ ha
    exact ⟨Finset.mem_image_of_mem _ m,Finset.mem_image_of_mem _ n,hf m n l⟩
  · intro e he g hg sh
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hg
    obtain ⟨p,q,_⟩ := h.valid _ ha
    obtain ⟨r,t,_⟩ := h.valid _ hd
    apply congrArg _ (h.disj a ha d hd ?_)
    rcases sh with e|e|e|e
    · exact Or.inl (hi p r e)
    · exact Or.inr (Or.inl (hi p t e))
    · exact Or.inr (Or.inr (Or.inl (hi q r e)))
    exact Or.inr (Or.inr (Or.inr (hi q t e)))
  · rw [Finset.sum_image ie,←h.pay]
    refine Finset.sum_congr rfl fun e hm => ?_
    obtain ⟨p,q,_⟩ := h.valid _ hm
    simp [valEdge,onEdge,he _ p,he _ q]
  rw [hleft,rename_counts hi he,rename_counts (A:=left A E) (T:=T) (hi.mono (Finset.filter_subset _ _))
    (fun i hi => he i (Finset.mem_filter.mp hi).1),h.rest]
end Fire
end DynCore
end
end
section
open DynStochMatching.Reward
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical
noncomputable section
namespace DynCore
namespace Fire
set_option linter.all false
set_option maxHeartbeats 1200000
variable {n : ℕ} {D : Instance n} {ω : RandomSeeds} {s : State n} {b : Batch n}

def idx (a : List ℕ) (k : ℕ) := a.getD k 0
def size (T : List (Fin n)) : State n := fun i => T.count i
def ref (T : List (Fin n)) : Types n := fun k => T[k]?

lemma by_range (T : List (Fin n)) : counts (ref T) (Finset.range T.length)=size T := by
  ext i
  simp only [counts, size, Finset.card_filter]
  induction T with
  | nil => simp
  | cons a T ih =>
    rw [List.length_cons,Finset.sum_range_succ',List.count_cons]
    simp [ref,beq_iff_eq] at ih ⊢
    exact ih

lemma rule_ex (B : Bellman D) (T : List (Fin n)) :
    ∃ E, Play D (ref T) (Finset.range T.length) E (B.rule (size T)) :=
  realize D _ _ _ (by rw [by_range];apply B.legal)

def rule (B : Bellman D) (T : List (Fin n)) := (rule_ex B T).choose
def play (B : Bellman D) (K : Types n) (a : List ℕ) :=
  (rule B (a.filterMap K)).image (onEdge (idx a))

lemma map_all (K : Types n) (a : List ℕ) (ht : ∀ i, ∃ j, K i=some j) :
    (a.filterMap K).length=a.length ∧ ∀ i < a.length, K (idx a i)=ref (a.filterMap K) i := by
  induction a with
  | nil => simp
  | cons b a ih =>
    obtain ⟨j,hj⟩ := ht b
    rw [List.filterMap_cons,hj]
    refine ⟨by simp [ih.1],fun i hi => ?_⟩
    cases i
    · simpa [idx,ref] using hj
    · simpa [idx,ref,List.getD] using ih.2 _ (Nat.lt_of_succ_lt_succ hi)

lemma idx_eq (a : List ℕ) : (Finset.range a.length).image (idx a) = a.toFinset := by
  ext i
  rw [Finset.mem_image,List.mem_toFinset,List.mem_iff_getElem]
  constructor
  · rintro ⟨k,hk,rfl⟩
    have hl := Finset.mem_range.mp hk
    exact ⟨k,hl,(List.getD_eq_getElem _ _ hl).symm⟩
  rintro ⟨k,hk,rfl⟩
  exact ⟨k,Finset.mem_range.mpr hk,List.getD_eq_getElem _ _ hk⟩

lemma idx_mono (a : List ℕ) (hs : a.Pairwise (· < ·)) :
    StrictMonoOn (idx a) (Finset.range a.length : Finset ℕ) := by
  intro i hi j hj e
  have hl := Finset.mem_range.mp hi
  have hr := Finset.mem_range.mp hj
  rw [idx,idx,List.getD_eq_getElem _ _ hl,List.getD_eq_getElem _ _ hr]
  exact List.pairwise_iff_getElem.mp hs i j hl hr e

lemma plays (B : Bellman D) (K : Types n) (a : List ℕ)
    (ht : ∀ i, ∃ j, K i=some j) (hs : a.Pairwise (· < ·)) :
    Play D K a.toFinset (play B K a) (B.rule (size (a.filterMap K))) ∧
    counts K a.toFinset = size (a.filterMap K) := by
  obtain ⟨he,h⟩ := map_all K a ht
  have hf : StrictMonoOn (idx a) (Finset.range (a.filterMap K).length : Finset ℕ) := by
    rw [he];exact idx_mono a hs
  have hm (i) (hi : i ∈ Finset.range (a.filterMap K).length) :
      K (idx a i) = ref (a.filterMap K) i := h _ (he ▸ Finset.mem_range.mp hi)
  have hg : (Finset.range (a.filterMap K).length).image (idx a)=a.toFinset := by
    rw [he,idx_eq]
  exact ⟨hg ▸ rename_play (rule_ex B _).choose_spec hf hm,
    by rw [←hg,rename_counts hf.injOn hm,by_range]⟩

lemma plays_iff (B : Bellman D) (K : Types n) (a : List ℕ)
    (ht : ∀ i, ∃ j, K i=some j) (e : Edge) :
    e ∈ play B K a ↔ ∃ u ∈ rule B (a.filterMap K), a[u.1]?=some e.1 ∧ a[u.2]?=some e.2 := by
  rw [play,Finset.mem_image]
  refine exists_congr fun u => and_congr_right fun hu => ?_
  have h := (rule_ex B (a.filterMap K)).choose_spec.valid u hu
  simp only [Finset.mem_range,(map_all K a ht).1] at h
  simp [onEdge,Prod.ext_iff,idx,List.getD,List.getElem?_eq_getElem h.1,List.getElem?_eq_getElem h.2.1]
end Fire
end DynCore
end
end
section
open DynStochMatching.Reward
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical
noncomputable section
namespace DynCore
namespace Fire
set_option linter.all false
set_option maxHeartbeats 1200000
variable {n : ℕ} {D : Instance n} {ω : RandomSeeds} {s : State n} {b : Batch n}

structure Log (n : ℕ) where
  a : ℕ → ℝ≥0∞
  d : ℕ → ℝ≥0∞
  ty : ℕ → Option (Fin n)

def raw (D : Instance n) (ω : RandomSeeds) : Log n :=
  ⟨fun i => ENNReal.ofReal (arr D ω i),fun i => ENNReal.ofReal (dep D ω i),kind D ω⟩
def times (L : Log n) := Set.range L.a ∪ Set.range L.d
def after (L : Log n) (t : ℝ≥0∞) := {r | r ∈ times L ∧ t < r}
def tick (L : Log n) : ℕ → ℝ≥0∞
  | 0 => 0
  | q+1 => sInf (after L (tick L q))

variable {L : Log n} {t r : ℝ≥0∞} {k l : ℕ}

lemma tick_mono (L : Log n) : Monotone (tick L) := by
  apply monotone_nat_of_le_succ
  intro k
  change tick L k ≤ sInf (after L (tick L k))
  exact le_sInf fun _ h => h.2.le

lemma tick_min (h : r ∈ times L) (ht : tick L k < r) : tick L (k+1) ≤ r :=
  sInf_le (show r ∈ after L (tick L k) from ⟨h,ht⟩)

lemma ext_pos (h : Path D ω) (ht : t ∈ times (raw D ω)) : 0 < t ∧ t ≠ ⊤ := by
  rcases ht with ⟨i,rfl⟩|⟨i,rfl⟩
  · exact ⟨ENNReal.ofReal_pos.mpr (h.birth i),ENNReal.ofReal_ne_top⟩
  exact ⟨ENNReal.ofReal_pos.mpr ((h.birth i).trans_le (dep_ge D h.pos i)),ENNReal.ofReal_ne_top⟩

lemma bounded_time (h : Path D ω) (ht : t ≠ ⊤) :
    ∃ i, t < (raw D ω).a i ∧
    {u | u ∈ times (raw D ω) ∧ u ≤ (raw D ω).a i}.Finite := by
  obtain ⟨i,hi⟩ := (h.grows.eventually (eventually_gt_atTop t.toReal)).exists
  refine ⟨i,(ENNReal.ofReal_toReal ht) ▸ ?_,?_⟩
  · exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).mpr hi
  let L := raw D ω
  let I := Set.Iic i
  have ha (k : ℕ) (hk : L.a k ≤ L.a i) : k ≤ i :=
    h.strict.le_iff_le.mp ((ENNReal.ofReal_le_ofReal_iff (h.birth i).le).mp hk)
  apply (((Set.finite_Iic i).image L.a).union ((Set.finite_Iic i).image L.d)).subset
  rintro u ⟨(⟨j,rfl⟩|⟨j,rfl⟩),hj⟩
  · exact Or.inl ⟨j,ha j hj,rfl⟩
  exact Or.inr ⟨j,ha j ((ENNReal.ofReal_le_ofReal (dep_ge D h.pos j)).trans hj),rfl⟩

lemma least (h : Path D ω) (ht : t ≠ ⊤) :
    sInf (after (raw D ω) t) ∈ after (raw D ω) t := by
  obtain ⟨i,hi,hf⟩ := bounded_time h ht
  let L := raw D ω
  let S := {u | u ∈ times L ∧ u ≤ L.a i ∧ t < u}
  have fin : S.Finite := hf.subset fun _ hu => ⟨hu.1,hu.2.1⟩
  have ha : L.a i ∈ S := ⟨Or.inl ⟨i,rfl⟩,le_rfl,hi⟩
  obtain ⟨r,hr,hl⟩ := Set.exists_min_image S id fin ⟨_,ha⟩
  have hm : r ∈ after L t := ⟨hr.1,hr.2.2⟩
  suffices sInf (after L t)=r by rw [this];exact hm
  refine le_antisymm (sInf_le hm) (le_sInf ?_)
  intro b hb
  rcases le_total b (L.a i) with e|e
  · exact hl b ⟨hb.1,e,hb.2⟩
  exact hr.2.1.trans e

lemma tick_mem (h : Path D ω) (k : ℕ) :
    tick (raw D ω) (k+1) ∈ after (raw D ω) (tick (raw D ω) k) := by
  induction k with
  | zero => exact least h ENNReal.zero_ne_top
  | succ k ih => exact least h (ext_pos h ih.1).2

lemma tick_strict (h : Path D ω) : StrictMono (tick (raw D ω)) :=
  strictMono_nat_of_lt_succ fun k => (tick_mem h k).2

lemma epoch_eq (h : Path D ω) (k : ℕ) : epoch D ω k=tick (raw D ω) (k+1) := by
  induction k with
  | zero =>
    rw [epoch,tick,tick]
    have he : externalEpochs D ω=after (raw D ω) 0 := Set.ext fun t =>
      ⟨fun h1 => ⟨h1,(ext_pos h h1).1⟩,fun h1 => h1.1⟩
    rw [he]
  | succ k ih => rw [epoch,ih];rfl

lemma cover (h : Path D ω) (ht : t ∈ times (raw D ω)) :
    ∃ k, tick (raw D ω) (k+1)=t := by
  let L := raw D ω
  have hu : ∃ k, t ≤ tick L k := by
    by_contra! hh
    obtain ⟨i,hi,hf⟩ := bounded_time h (ext_pos h ht).2
    have hk : (Set.range (fun k : ℕ => tick L (k+1))).Finite := by
      apply hf.subset
      rintro _ ⟨k,rfl⟩
      exact ⟨(tick_mem h k).1,((hh (k+1)).trans hi).le⟩
    have hs : StrictMono (fun k : ℕ => tick L (k+1)) := fun i j hij => tick_strict h (by omega)
    exact (Set.infinite_range_of_injective hs.injective) hk
  have hb := Nat.find_spec hu
  cases e : Nat.find hu with
  | zero =>
    rw [e] at hb
    exact False.elim ((ext_pos h ht).1.not_ge hb)
  | succ k =>
    rw [e] at hb
    exact ⟨k,le_antisymm (tick_min ht (lt_of_not_ge (Nat.find_min hu (m:=k) (by omega)))) hb⟩
end Fire
end DynCore
end
end
section
open DynStochMatching.Reward
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical
noncomputable section
namespace DynCore
namespace Fire
set_option linter.all false
set_option maxHeartbeats 1200000
variable {n : ℕ} {D : Instance n} {ω : RandomSeeds} {s : State n} {b : Batch n}

variable {L : Log n} {k l : ℕ} {e f : Edge} {t r : ℝ≥0∞} {E : Pairs}

def cutoff (L : Log n) (t : ℝ≥0∞) := if h : ∃ k, t < L.a k then Nat.find h else 0
def alive (L : Log n) (t : ℝ≥0∞) (i : ℕ) :=
  L.a i ≤ t ∧ (t < L.d i ∨ t=L.a i)
def agents (L : Log n) (t : ℝ≥0∞) (E : Pairs) :=
  (List.range (cutoff L t)).filter fun i => alive L t i ∧ free E i
def update (B : Bellman D) (L : Log n) (t : ℝ≥0∞) (E : Pairs) :=
  play B L.ty (agents L t E)
def used (B : Bellman D) (L : Log n) : ℕ → Pairs
  | 0 => ∅
  | k+1 => used B L k ∪ update B L (tick L (k+1)) (used B L k)
def move (B : Bellman D) (L : Log n) (k : ℕ) :=
  update B L (tick L (k+1)) (used B L k)
def time (B : Bellman D) (L : Log n) (e : Edge) := ⨅ k, if e ∈ move B L k then tick L (k+1) else ⊤
def policy (B : Bellman D) : MatchingPolicy := fun e ω => time B (raw D ω) e

variable {B : Bellman D}
lemma step_order (L : Log n) (t : ℝ≥0∞) (E : Pairs) : (agents L t E).Pairwise (· < ·) :=
  List.Pairwise.filter _ List.pairwise_lt_range
lemma at_move (h : Path D ω) (k : ℕ) (B : Bellman D) :
    let A := agents (raw D ω) (tick (raw D ω) (k+1)) (used B (raw D ω) k)
    Play D (kind D ω) A.toFinset (move B (raw D ω) k)
      (B.rule (size (A.filterMap (kind D ω)))) ∧
      counts (kind D ω) A.toFinset=size (A.filterMap (kind D ω)) :=
  plays B _ _ h.typ (step_order _ _ _)

lemma earlier :
    e ∈ used B L k ↔ ∃ j < k, e ∈ move B L j := by
  induction k with
  | zero => simp [used]
  | succ k ih =>
    rw [used,Finset.mem_union,ih]
    exact ⟨fun h => h.elim (fun ⟨j,hj,h⟩ => ⟨j,by omega,h⟩) (fun h => ⟨k,by omega,h⟩),
      fun ⟨j,hj,h⟩ => if he : j=k then Or.inr (he ▸ h) else Or.inl ⟨j,by omega,h⟩⟩

lemma mem_agents :
    k ∈ (agents L t E).toFinset ↔ k < cutoff L t ∧ alive L t k ∧ free E k := by
  simp [agents]

lemma disjoint (h : Path D ω) (he : e ∈ move B (raw D ω) k)
    (hf : f ∈ move B (raw D ω) l) (hs : sharesAgent e f) : k=l ∧ e=f := by
  have aux {e f : Edge} {k l : ℕ} (he : e ∈ move B (raw D ω) k)
      (hf : f ∈ move B (raw D ω) l) (hs : sharesAgent e f) : k ≤ l := by
    by_contra! hl
    have hu := earlier.mpr (show ∃ j < k, f ∈ move B (raw D ω) j from ⟨l,hl,hf⟩)
    obtain ⟨a,b,_⟩ := (at_move h k B).1.valid e he
    have ha := (mem_agents.mp a).2.2 f hu
    have hb := (mem_agents.mp b).2.2 f hu
    unfold sharesAgent at hs;grind
  have ht := le_antisymm (aux he hf hs) (aux hf he (by unfold sharesAgent at *;grind))
  subst l
  exact ⟨rfl,(at_move h k B).1.disj e he f hf hs⟩

lemma at_time (h : Path D ω) (he : e ∈ move B (raw D ω) k) :
    policy B e ω = tick (raw D ω) (k+1) := by
  apply le_antisymm
  · exact iInf_le_of_le k (by rw [if_pos he])
  apply le_iInf;intro j
  split
  · rename_i hj
    rw [(disjoint h he hj (Or.inl rfl)).1]
  exact le_top

lemma has_time (he : policy B e ω ≠ ⊤) : ∃ k, e ∈ move B (raw D ω) k := by
  by_contra! hh;exact he (by simp [policy,time,hh])

lemma occurs (h : Path D ω) :
    policy B e ω=tick (raw D ω) (k+1) ↔ e ∈ move B (raw D ω) k := by
  refine ⟨fun he => ?_,at_time h⟩
  obtain ⟨j,hj⟩ := has_time (he ▸ (ext_pos h (tick_mem h k).1).2 : policy B e ω ≠ ⊤)
  have hk := (tick_strict h).injective ((at_time h hj).symm.trans he)
  rwa [Nat.succ.inj hk] at hj

lemma before (h : Path D ω) :
    e ∈ used B (raw D ω) k ↔ policy B e ω < tick (raw D ω) (k+1) := by
  rw [earlier]
  constructor
  · rintro ⟨j,hj,h1⟩
    rw [at_time h h1];exact tick_strict h (by omega)
  intro he
  obtain ⟨j,hj⟩ := has_time (ne_of_lt (lt_of_lt_of_le he le_top))
  rw [at_time h hj] at he
  exact ⟨j,Nat.succ_lt_succ_iff.mp ((tick_strict h).lt_iff_lt.mp he),hj⟩
end Fire
end DynCore
end
end
section
open DynStochMatching.Reward
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical
noncomputable section
namespace DynCore
namespace Fire
set_option linter.all false
set_option maxHeartbeats 1200000
variable {n : ℕ} {D : Instance n} {ω : RandomSeeds} {s : State n} {b : Batch n}

variable {Ω α β : Type} [MeasurableSpace Ω] {a : Ω → α} {b : Ω → β}
def Disc (f : Ω → α) := ∀ x, MeasurableSet {ω | f ω=x}
lemma Disc.const (x : α) : Disc (fun _ : Ω => x) := by intro y;by_cases e : x=y <;> simp [e]
lemma Disc.test [Countable α] (ha : Disc a) (p : α → Ω → Prop)
    (h : ∀ x, MeasurableSet {ω | p x ω}) : MeasurableSet {ω | p (a ω) ω} := by
  have he : {ω | p (a ω) ω}=⋃ x, {ω | a ω=x} ∩ {ω | p x ω} := by ext;simp
  rw [he];exact MeasurableSet.iUnion fun x => (ha x).inter (h x)
lemma Disc.bind [Countable α] (ha : Disc a) (f : α → Ω → β) (h : ∀ x, Disc (f x)) :
    Disc (fun ω => f (a ω) ω) :=
  fun y => ha.test (fun x ω => f x ω=y) (fun x => h x y)
lemma Disc.map [Countable α] (ha : Disc a) (f : α → β) : Disc (fun ω => f (a ω)) :=
  ha.bind (fun x _ => f x) (fun x => Disc.const _)

lemma disc_if {p : Ω → Prop} [DecidablePred p] (hp : MeasurableSet {ω | p ω})
    (ha : Disc a) {a' : Ω → α} (hb : Disc a') :
    Disc (fun ω => if p ω then a ω else a' ω) := by
  intro x
  have h : {ω | (if p ω then a ω else a' ω)=x} =
      ({ω | p ω} ∩ {ω | a ω=x}) ∪ ({ω | p ω}ᶜ ∩ {ω | a' ω=x}) := by
    ext ω;by_cases he : p ω <;> simp [he]
  rw [h];exact (hp.inter (ha x)).union (hp.compl.inter (hb x))

structure Seen (f : Ω → Log n) : Prop where
  a : ∀ k, Measurable (fun ω => (f ω).a k)
  d : ∀ k, Measurable (fun ω => (f ω).d k)
  ty : ∀ k, Disc (fun ω => (f ω).ty k)
variable {f : Ω → Log n} {t : Ω → ℝ≥0∞}

def waitTime (t : ℝ≥0∞) (a : ℕ → ℝ≥0∞) := ⨅ k, if t < a k then a k else ⊤
lemma next_eq (L : Log n) (t : ℝ≥0∞) :
    sInf (after L t) = waitTime t L.a ⊓ waitTime t L.d := by
  apply le_antisymm
  · apply le_inf <;> apply le_iInf <;> intro k <;> split
    · rename_i h; exact sInf_le (show L.a k ∈ after L t from ⟨Or.inl ⟨k,rfl⟩,h⟩)
    · exact le_top
    · rename_i h; exact sInf_le (show L.d k ∈ after L t from ⟨Or.inr ⟨k,rfl⟩,h⟩)
    exact le_top
  apply le_sInf
  rintro _ ⟨(⟨k,rfl⟩|⟨k,rfl⟩),hk⟩
  · exact inf_le_of_left_le (iInf_le_of_le k (by rw [if_pos hk]))
  exact inf_le_of_right_le (iInf_le_of_le k (by rw [if_pos hk]))

lemma Seen.ticks (h : Seen f) (k : ℕ) : Measurable (fun ω => tick (f ω) k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    simp only [tick,next_eq,waitTime]
    exact (Measurable.iInf fun i => Measurable.ite (measurableSet_lt ih (h.a i)) (h.a i) measurable_const).inf
      (Measurable.iInf fun i => Measurable.ite (measurableSet_lt ih (h.d i)) (h.d i) measurable_const)

lemma Seen.cuts (h : Seen f) (ht : Measurable t) : Disc (fun ω => cutoff (f ω) (t ω)) := by
  intro i
  let A := fun k => {ω | t ω < (f ω).a k}
  have hA (k) : MeasurableSet (A k) := measurableSet_lt ht (h.a k)
  have he : {ω | cutoff (f ω) (t ω) = i} =
      (A i ∩ ⋂ k < i, (A k)ᶜ) ∪ ({ω : Ω | 0=i} ∩ ⋂ k, (A k)ᶜ) := by
    ext ω
    simp only [Set.mem_setOf_eq,Set.mem_union,Set.mem_inter_iff,Set.mem_iInter,Set.mem_compl_iff,A,cutoff]
    split
    · rename_i hx
      have hh : ¬ ∀ k, ¬ t ω < (f ω).a k := not_forall.mpr (by simpa using hx)
      simp [Nat.find_eq_iff,hh]
      intro _ hu;obtain ⟨k,hk⟩ := hx;exact False.elim (hk.not_ge (hu k))
    rename_i hx
    push Not at hx
    simp [not_lt_of_ge (hx i),fun k => not_lt_of_ge (hx k)]
  rw [he]
  exact ((hA i).inter (MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => (hA k).compl)).union
    ((Disc.const (0:ℕ) i).inter (MeasurableSet.iInter fun k => (hA k).compl))

lemma Seen.agent (h : Seen f) (ht : Measurable t) (E : Pairs) :
    Disc (fun ω => agents (f ω) (t ω) E) := by
  refine (h.cuts ht).bind (fun k ω => (List.range k).filter fun i =>
    decide (alive (f ω) (t ω) i ∧ free E i)) ?_
  intro k
  generalize List.range k = l
  induction l with
  | nil => exact Disc.const []
  | cons i l ih =>
    have h1 : MeasurableSet {ω | alive (f ω) (t ω) i} :=
      (measurableSet_le (h.a i) ht).inter
        ((measurableSet_lt ht (h.d i)).union (measurableSet_eq_fun ht (h.a i)))
    by_cases he : free E i
    · simp only [List.filter_cons,he,and_true,decide_eq_true_eq]
      exact disc_if h1 (ih.map (List.cons i)) ih
    simp only [List.filter_cons,he,and_false,decide_false,Bool.false_eq_true,if_false]
    exact ih

lemma Seen.mapType (h : Seen f) (l : List ℕ) : Disc (fun ω => l.filterMap (f ω).ty) := by
  induction l with
  | nil => exact Disc.const []
  | cons i l ih =>
    simp only [List.filterMap_cons]
    let g := fun (o : Option (Fin n)) (ω : Ω) => match o with
      | none => l.filterMap (f ω).ty
      | some a => a::l.filterMap (f ω).ty
    have hg : ∀ o, Disc (g o) := by
      intro o;cases o with
      | none => exact ih
      | some a => exact ih.map (List.cons a)
    convert (h.ty i).bind g hg using 1
    funext ω;unfold g;cases (f ω).ty i <;> rfl

lemma Seen.up (h : Seen f) (ht : Measurable t) (B : Bellman D) (E : Pairs) :
    Disc (fun ω => update B (f ω) (t ω) E) :=
  (h.agent ht E).bind (fun a ω => play B (f ω).ty a) fun a =>
    (h.mapType a).map (fun types => (rule B types).image (onEdge (idx a)))

lemma Seen.history (h : Seen f) (B : Bellman D) (k : ℕ) : Disc (fun ω => used B (f ω) k) := by
  induction k with
  | zero => exact Disc.const ∅
  | succ k ih =>
    exact ih.bind (fun E ω => E ∪ update B (f ω) (tick (f ω) (k+1)) E)
      (fun E => (h.up (h.ticks _) B E).map (fun a => E ∪ a))

lemma Seen.decides (h : Seen f) (B : Bellman D) (e : Edge) :
    Measurable (fun ω => time B (f ω) e) := by
  apply Measurable.iInf
  intro k
  have hm : Disc (fun ω => move B (f ω) k) := (h.history B k).bind
    (fun E ω => update B (f ω) (tick (f ω) (k+1)) E) (fun E => h.up (h.ticks _) B E)
  apply Measurable.ite _ (h.ticks _) measurable_const
  exact hm.test (fun E _ => e ∈ E) fun E => by by_cases he : e ∈ E <;> simp [he]

end Fire
end DynCore
end
end
section
open DynStochMatching.Reward
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical
noncomputable section
namespace DynCore
namespace Fire
set_option linter.all false
set_option maxHeartbeats 1200000
variable {n : ℕ} {D : Instance n} {ω : RandomSeeds} {s : State n} {b : Batch n}

variable {L : Log n} {t r : ℝ≥0∞} {k : ℕ}
def cap (t r : ℝ≥0∞) := if r ≤ t then r else ⊤
def clip (L : Log n) (t : ℝ≥0∞) : Log n :=
  ⟨fun i => cap t (L.a i),fun i => cap t (L.d i),fun i => if L.a i ≤ t then L.ty i else none⟩

lemma cap_eq (hr : r ≤ t) : cap t r = r := if_pos hr

lemma time_sub (L : Log n) (t : ℝ≥0∞) {r : ℝ≥0∞} (h : r ∈ times (clip L t)) :
    r=⊤ ∨ r ∈ times L := by
  rcases h with ⟨i,rfl⟩|⟨i,rfl⟩
  · simp only [clip,cap]
    split
    · exact Or.inr (Or.inl ⟨i,rfl⟩)
    exact Or.inl rfl
  simp only [clip,cap]
  split
  · exact Or.inr (Or.inr ⟨i,rfl⟩)
  exact Or.inl rfl

lemma tick_ge (L : Log n) (t : ℝ≥0∞) (k : ℕ) : tick L k ≤ tick (clip L t) k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    apply le_sInf;intro r hr
    rcases time_sub L t hr.1 with e|e
    · rw [e];exact le_top
    exact tick_min e (ih.trans_lt hr.2)

lemma tick_eq (h : Path D ω) (ht : tick (raw D ω) k ≤ t) :
    tick (clip (raw D ω) t) k = tick (raw D ω) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    apply le_antisymm _ (tick_ge _ _ _)
    apply tick_min
    · have hm := (tick_mem h k).1
      generalize tick (raw D ω) (k+1)=r at hm ht ⊢
      rcases hm with ⟨i,rfl⟩|⟨i,rfl⟩
      · exact Or.inl ⟨i,cap_eq ht⟩
      exact Or.inr ⟨i,cap_eq ht⟩
    have hl := (tick_mem h k).2
    rw [ih (hl.le.trans ht)]
    exact hl

lemma cap_le (hr : r ≤ t) (ht : t ≠ ⊤) (w : ℝ≥0∞) : cap t w ≤ r ↔ w ≤ r := by
  by_cases e : w ≤ t
  · rw [cap_eq e]
  have ne : ¬ ⊤ ≤ r := fun h => ht (top_unique (h.trans hr))
  simp only [cap,if_neg e]
  exact iff_of_false ne (fun h => e (h.trans hr))

lemma agents_eq (L : Log n) (hr : r ≤ t) (ht : t ≠ ⊤) (E : Pairs) :
    agents (clip L t) r E=agents L r E := by
  have gt (w : ℝ≥0∞) : r < cap t w ↔ r < w := by rw [←not_le,←not_le (a:=w),cap_le hr ht]
  have he (w : ℝ≥0∞) : r=cap t w ↔ r=w := by
    by_cases hw : w ≤ t
    · rw [cap_eq hw]
    rw [cap,if_neg hw]
    exact iff_of_false (fun h => ht (top_unique (h ▸ hr))) (fun h => hw (h ▸ hr))
  have hc : cutoff (clip L t) r = cutoff L r := by
    unfold cutoff
    simp only [clip,gt]
  rw [agents,agents,hc]
  apply List.filter_congr
  intro i _
  apply decide_eq_decide.mpr
  simp only [alive,clip,gt,he,cap_le hr ht]

lemma update_eq (B : Bellman D) (L : Log n) (hr : r ≤ t) (ht : t ≠ ⊤) (E : Pairs) :
    update B (clip L t) r E=update B L r E := by
  unfold update play
  rw [agents_eq L hr ht]
  have he : (agents L r E).filterMap (clip L t).ty = (agents L r E).filterMap L.ty := by
    apply List.filterMap_congr
    intro i hi
    exact if_pos ((mem_agents.mp (List.mem_toFinset.mpr hi)).2.1.1.trans hr)
  rw [he]

lemma used_eq (B : Bellman D) (h : Path D ω) (hr : tick (raw D ω) k ≤ t) (ht : t ≠ ⊤) :
    used B (clip (raw D ω) t) k=used B (raw D ω) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [used,used,tick_eq h hr,ih ((tick_mem h k).2.le.trans hr),update_eq B _ hr ht]

lemma exists_move (B : Bellman D) (L : Log n) (e : Edge) (ht : t ≠ ⊤) :
    time B L e ≤ t ↔ ∃ k, tick L (k+1) ≤ t ∧ e ∈ move B L k := by
  constructor
  · intro h
    have hx : ∃ k, e ∈ move B L k := by
      by_contra! hu
      exact ht (top_unique (by simpa [time,hu] using h))
    refine ⟨Nat.find hx,le_trans ?_ h,Nat.find_spec hx⟩
    apply le_iInf;intro j
    split
    · rename_i hj;exact tick_mono _ (Nat.succ_le_succ (Nat.find_min' hx hj))
    exact le_top
  rintro ⟨k,hk,he⟩
  exact iInf_le_of_le k (by rw [if_pos he];exact hk)

lemma masked (B : Bellman D) (e : Edge) (h : Path D ω) (ht : t ≠ ⊤) :
    time B (clip (raw D ω) t) e ≤ t ↔ policy B e ω ≤ t := by
  rw [policy,exists_move _ _ _ ht,exists_move _ _ _ ht]
  apply exists_congr;intro k
  by_cases he : tick (raw D ω) (k+1) ≤ t
  · simp only [move,tick_eq h he,used_eq B h ((tick_mem h k).2.le.trans he) ht,update_eq B _ he ht]
  exact iff_of_false (fun e => he ((tick_ge _ _ _).trans e.1)) (fun e => he e.1)
end Fire
end DynCore
end
end
section
open DynStochMatching.Reward
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical
noncomputable section
namespace DynCore
namespace Fire
set_option linter.all false
set_option maxHeartbeats 1200000
variable {n : ℕ} {D : Instance n} {ω : RandomSeeds} {s : State n} {b : Batch n}

variable {B : Bellman D} {k i : ℕ} {t : ℝ} {e : Edge}

lemma cutoff_eq (h : Path D ω) (ht : 0 ≤ t) :
    cutoff (raw D ω) (ENNReal.ofReal t)=arrivalCutoff D ω t := by
  unfold cutoff arrivalCutoff
  simp only [raw,ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht,arr]

lemma alive_iff (h : Path D ω) (ht : 0 ≤ t) (k : ℕ) :
    alive (raw D ω) (ENNReal.ofReal t) k ↔ present D ω t k := by
  obtain ⟨j,hj⟩ := h.typ k
  have a : 0 < dep D ω k := (h.birth k).trans_le (dep_ge _ h.pos k)
  have e : ENNReal.ofReal t=ENNReal.ofReal (arr D ω k) ↔ t=arr D ω k :=
    (ENNReal.ofReal_eq_ofReal_iff ht (h.birth _).le)
  simp only [alive,raw,ENNReal.ofReal_le_ofReal_iff ht,ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht,e]
  constructor
  · rintro ⟨ha,hd⟩
    refine ⟨ht,ha,j,hj,?_⟩
    rcases hd with hd|rfl
    · exact Or.inl hd
    cases he : D.lifetime j with
    | immediate => exact Or.inr ⟨rfl,rfl⟩
    | exponential r hr =>
      left
      change arr D ω k < dep D ω k
      rw [dep_eq hj,μ,he,finiteDeathRate]
      exact lt_add_of_pos_right _ (div_pos (h.pos _) hr)
  rintro ⟨_,ha,u,hu,hd⟩
  exact ⟨ha,hd.imp_right And.right⟩

lemma tick_real (h : Path D ω) (k : ℕ) :
    ENNReal.ofReal (tick (raw D ω) (k+1)).toReal=tick (raw D ω) (k+1) :=
  ENNReal.ofReal_toReal (ext_pos h (tick_mem h k).1).2

lemma feasible (h : Path D ω) (B : Bellman D) : feasiblePath D (policy B) ω := by
  constructor
  · intro e he
    obtain ⟨k,hk⟩ := has_time he
    rw [at_time h hk]
    obtain ⟨a,b,c⟩ := (at_move h k B).1.valid e hk
    refine ⟨c,?_,?_⟩
    · rw [←alive_iff h ENNReal.toReal_nonneg,tick_real h]
      exact (mem_agents.mp a).2.1
    rw [←alive_iff h ENNReal.toReal_nonneg,tick_real h]
    exact (mem_agents.mp b).2.1
  intro e f he hf hs
  obtain ⟨k,hk⟩ := has_time he
  obtain ⟨j,hj⟩ := has_time hf
  exact (disjoint h hk hj hs).2

lemma free_before (h : Path D ω) (i k : ℕ) :
    free (used B (raw D ω) k) i ↔
    ∀ e, e.1=i ∨ e.2=i → tick (raw D ω) (k+1) ≤ policy B e ω := by
  unfold free
  simp_rw [before h]
  constructor
  · intro hy e he;exact le_of_not_gt fun hl => (not_or.mpr (hy e hl)) he
  intro hy e he;exact not_or.mp (fun hi => he.not_ge (hy e hi))

lemma available (h : Path D ω) (B : Bellman D) (ht : 0 ≤ t)
    (he : ENNReal.ofReal t=tick (raw D ω) (k+1)) :
    availableBefore D (policy B) ω t =
      agents (raw D ω) (tick (raw D ω) (k+1)) (used B (raw D ω) k) := by
  rw [availableBefore,agents,←he,cutoff_eq h ht]
  apply List.filter_congr
  intro i _
  apply decide_eq_decide.mpr
  rw [alive_iff h ht,free_before h,he]

theorem stationary_rule (B : Bellman D) (hn : 0 < n) : stationary D (policy B) := by
  constructor
  · refine ⟨rule B,?_⟩
    filter_upwards [path_ae D hn] with ω h
    intro k hk
    dsimp only
    intro e
    rw [epoch_eq h,available h B ENNReal.toReal_nonneg (tick_real h k),occurs h]
    exact plays_iff B (kind D ω) _ h.typ e
  filter_upwards [path_ae D hn] with ω h
  intro e he
  obtain ⟨k,hk⟩ := has_time he
  rw [at_time h hk]
  exact (tick_mem h k).1

lemma acted (h : Path D ω) (B : Bellman D) (ht : 0 ≤ t)
    (he : ENNReal.ofReal t=tick (raw D ω) (k+1)) : actNow D (policy B) ω t=move B (raw D ω) k := by
  ext e
  simp only [actNow,Finset.mem_filter,Finset.mem_product,Finset.mem_range,he,occurs h]
  refine and_iff_right_of_imp ?_
  intro hm
  obtain ⟨a,b,c⟩ := (at_move h k B).1.valid e hm
  rw [←cutoff_eq h ht,he]
  exact ⟨(mem_agents.mp a).1,(mem_agents.mp b).1⟩
end Fire
end DynCore
end
end
section
open DynStochMatching.Reward
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical
noncomputable section
namespace DynCore
namespace Fire
set_option linter.all false
set_option maxHeartbeats 1200000
variable {n : ℕ} {D : Instance n} {ω : RandomSeeds} {s : State n} {b : Batch n}

variable {t : ℝ} {i : ℕ} {π : MatchingPolicy}

lemma cutoff_lt (h : Path D ω) (t : ℝ) (i : ℕ) : i < arrivalCutoff D ω t ↔ arr D ω i ≤ t := by
  obtain ⟨k,hk⟩ := (h.grows.eventually (eventually_gt_atTop t)).exists
  have he : ∃ j, t < arr D ω j := ⟨k,hk⟩
  change i < (if g : ∃ j, t < arr D ω j then Nat.find g else 0) ↔ _
  rw [dif_pos he]
  refine ⟨fun hi => le_of_not_gt (Nat.find_min he hi),fun hi => ?_⟩
  exact h.strict.lt_iff_lt.mp (hi.trans_lt (Nat.find_spec he))

lemma matches_now (h : Path D ω) (hf : feasiblePath D π ω) (ht : 0 ≤ t) (e : Edge) :
    e ∈ actNow D π ω t ↔ π e ω = ENNReal.ofReal t := by
  simp only [actNow,Finset.mem_filter,Finset.mem_product,Finset.mem_range,cutoff_lt h]
  refine ⟨And.right,fun he => ⟨?_,he⟩⟩
  obtain ⟨a,b,c⟩ := hf.1 e (he.symm ▸ ENNReal.ofReal_ne_top)
  rw [he,ENNReal.toReal_ofReal ht] at b c
  exact ⟨b.2.1,c.2.1⟩

lemma live_left (h : Path D ω) (hf : feasiblePath D π ω) (ht : 0 ≤ t) (i : ℕ) :
    i ∈ left (availableBefore D π ω t).toFinset (actNow D π ω t) ↔
      i < arrivalCutoff D ω t ∧ present D ω t i ∧ unmatchedAt π ω i t := by
  simp only [left,Finset.mem_filter,List.mem_toFinset,availableBefore,List.mem_filter,
    List.mem_range,decide_eq_true_eq,free,matches_now h hf ht,unmatchedAt]
  constructor
  · rintro ⟨⟨hi,hp,hb⟩,hs⟩
    refine ⟨hi,hp,fun e he => Or.inr (lt_of_le_of_ne (hb e he) ?_)⟩
    exact fun h' => (not_or.mpr (hs e h'.symm)) he
  rintro ⟨hi,hp,hb⟩
  have ht' (e) (he : e.1=i ∨ e.2=i) : ENNReal.ofReal t < π e ω := by
    rcases hb _ he with h'|h'
    · rw [h'];exact ENNReal.ofReal_lt_top
    exact h'
  exact ⟨⟨hi,hp,fun e he => (ht' e he).le⟩,fun e he =>
    not_or.mp (fun h' => (ht' _ h').ne' he)⟩

lemma post_eq (h : Path D ω) (hf : feasiblePath D π ω) (ht : 0 ≤ t) :
    postNow D π ω t = normal D (counts (kind D ω) (left (availableBefore D π ω t).toFinset (actNow D π ω t))) := by
  ext i
  unfold postNow normal counts
  split
  · rename_i hl
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_of_forall_notMem
    intro j hj
    obtain ⟨hj,hk,hd,_⟩ := Finset.mem_filter.mp hj
    have ha := (cutoff_lt h t j).mp (Finset.mem_range.mp hj)
    rw [dep_eq hk,μ,hl] at hd
    simp [finiteDeathRate] at hd
    exact ha.not_gt hd
  rename_i hl
  apply congrArg Finset.card
  ext k
  simp only [Finset.mem_filter,Finset.mem_range,live_left h hf ht]
  constructor
  · rintro ⟨a,b,c,d⟩
    exact ⟨⟨a,⟨ht,(cutoff_lt h t k).mp a,i,b,Or.inl c⟩,d⟩,b⟩
  rintro ⟨⟨a,⟨_,_,j,hj,hd⟩,d⟩,b⟩
  have he : j=i := Option.some.inj (hj.symm.trans b)
  subst j
  exact ⟨a,b,hd.resolve_right (fun h' => hl h'.1),d⟩
end Fire
end DynCore
end
end
section
open DynStochMatching.Reward
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical
noncomputable section
namespace DynCore
namespace Fire
set_option linter.all false
set_option maxHeartbeats 1200000
variable {n : ℕ} {D : Instance n} {ω : RandomSeeds} {s : State n} {b : Batch n}

theorem optimal (B : Bellman D) (hn : 0 < n) : follows D (policy B) B := by
  filter_upwards [path_ae D hn] with ω h
  intro t ht
  have he : ENNReal.ofReal t ∈ times (raw D ω) := by
    rcases ht with ⟨j,rfl⟩|⟨j,rfl⟩
    · exact Or.inl ⟨j,rfl⟩
    exact Or.inr ⟨j,rfl⟩
  have h0 := (ENNReal.ofReal_pos.mp (ext_pos h he).1).le
  obtain ⟨k,hk⟩ := cover h he
  have a := available h B h0 hk.symm
  have b := acted h B h0 hk.symm
  let A := availableBefore D (policy B) ω t
  let E := actNow D (policy B) ω t
  let s := preNow D (policy B) ω t
  have hp : Play D (kind D ω) A.toFinset E (B.rule s) ∧ counts (kind D ω) A.toFinset=s := by
    unfold A E s preNow
    rw [a,b];exact at_move h k B
  have hu : postNow D (policy B) ω t=residual D s (B.rule s) := by
    rw [post_eq h (feasible h B) h0]
    unfold residual
    have hc : counts (kind D ω) (left A.toFinset E)=s-deg (B.rule s) := by
      have hr := hp.1.rest.trans hp.2
      ext i
      have hi := congrFun hr i
      rw [Pi.add_apply] at hi
      rw [Pi.sub_apply];omega
    exact congrArg (normal D) hc
  have hr : (∑ e ∈ E, pairReward D ω e)=earn D (B.rule s) := hp.1.pay
  rw [hu,hr]
  exact ⟨B.tight s,B.next s⟩
end Fire
end DynCore
end
end
section
open DynStochMatching.Reward
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical
noncomputable section
namespace DynCore
namespace Fire
set_option linter.all false
set_option maxHeartbeats 1200000
variable {n : ℕ} {D : Instance n} {ω : RandomSeeds} {s : State n} {b : Batch n}


lemma seen_raw (D : Instance n) : Seen (raw D) :=
  ⟨fun i => (arr_meas D i).ennreal_ofReal,fun i => (dep_meas D i).ennreal_ofReal,
    fun i x => measurableSet_eq_fun (kind_meas D i) measurable_const⟩

lemma seen_clip (D : Instance n) {t : ℝ} (ht : 0 ≤ t) :
    @Seen n _ (observableSpace D t) (fun ω => clip (raw D ω) (ENNReal.ofReal t)) := by
  have obs : Measurable[observableSpace D t] (observation D t) := by
    rw [measurable_iff_comap_le];exact le_rfl
  letI : MeasurableSpace RandomSeeds := observableSpace D t
  constructor
  · intro k
    have hm := obs.fst.eval (a:=k)
    have e : (fun ω => (clip (raw D ω) (ENNReal.ofReal t)).a k) =
        fun ω => if ((observation D t ω).1 k).1 then ENNReal.ofReal ((observation D t ω).1 k).2.1 else ⊤ := by
      funext ω
      simp only [clip,raw,arr,cap,observation,ENNReal.ofReal_le_ofReal_iff ht]
      split <;> simp
    rw [e]
    exact Measurable.ite (hm.fst (measurableSet_singleton true)) hm.snd.fst.ennreal_ofReal measurable_const
  · intro k
    have hm := obs.snd.fst.eval (a:=k)
    have e : (fun ω => (clip (raw D ω) (ENNReal.ofReal t)).d k) =
        fun ω => if ((observation D t ω).2.1 k).1 then ENNReal.ofReal ((observation D t ω).2.1 k).2 else ⊤ := by
      funext ω
      simp only [clip,raw,dep,cap,observation,ENNReal.ofReal_le_ofReal_iff ht]
      split <;> simp
    rw [e]
    exact Measurable.ite (hm.fst (measurableSet_singleton true)) hm.snd.ennreal_ofReal measurable_const
  intro k y
  let code := fun a : Option (Fin n) => (a.map Fin.val).getD n
  have hi : Function.Injective code := by intro a b;cases a <;> cases b <;> simp [code] <;> omega
  have he : {ω | (clip (raw D ω) (ENNReal.ofReal t)).ty k=y} =
      {ω | ((observation D t ω).1 k).2.2=code y} := by
    ext ω
    simp only [Set.mem_setOf_eq,clip,raw,arr,kind,observation,ENNReal.ofReal_le_ofReal_iff ht]
    split <;> exact hi.eq_iff.symm
  rw [he]
  exact (obs.fst.eval (a:=k)).snd.snd (measurableSet_singleton _)

lemma adm (B : Bellman D) (hn : 0 < n) : admissible D (policy B) := by
  refine ⟨fun e => (seen_raw D).decides B e,?_,?_⟩
  · intro e t ht
    refine ⟨{ω | time B (clip (raw D ω) (ENNReal.ofReal t)) e ≤ ENNReal.ofReal t},?_,?_⟩
    · letI : MeasurableSpace RandomSeeds := observableSpace D t
      exact measurableSet_le ((seen_clip D ht).decides B e) measurable_const
    filter_upwards [path_ae D hn] with ω h
    exact masked B e h ENNReal.ofReal_ne_top
  filter_upwards [path_ae D hn] with ω h
  exact feasible h B
end Fire

theorem realizes {n : ℕ} (D : Instance n) (hn : 0 < n) (B : Bellman D) :
    ∃ π, admissible D π ∧ stationary D π ∧ follows D π B :=
  ⟨Fire.policy B,Fire.adm B hn,Fire.stationary_rule B hn,Fire.optimal B hn⟩
end DynCore
end
end
section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical
namespace DynCore
open DynStochMatching.Reward
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1000000
noncomputable section

variable {n : ℕ} {D : Instance n} {ω η : RandomSeeds} {t : ℝ}

structure Prior (D : Instance n) (b : Bool) (t : ℝ) (ω η : RandomSeeds) : Prop where
  birth : ∀ k, arr D ω k < t ∨ arr D η k < t →
    arr D ω k = arr D η k ∧ kind D ω k = kind D η k
  leave : ∀ k, dep D ω k < t ∨ dep D η k < t → dep D ω k = dep D η k
  coins : ∀ k l, b = false ∨ arr D ω k < t → ω (k,l+3) = η (k,l+3)

structure Predict {α : Type} [MeasurableSpace α] (D : Instance n) (b : Bool)
    (F : ℝ → RandomSeeds → α) : Prop where
  meas : Measurable (Function.uncurry F)
  inv : ∃ S : Set RandomSeeds, (∀ᵐ ω ∂seedLaw, ω ∈ S) ∧
    ∀ t ω η, ω ∈ S → η ∈ S → Prior D b t ω η → F t ω = F t η

lemma Prior.of_birth {b : Bool} {k : ℕ} (hw : Path D ω) (he : Path D η)
    (h : t ≤ arr D ω k) (h' : t ≤ arr D η k)
    (h1 : ∀ l < k, arr D ω l = arr D η l)
    (h2 : ∀ l < k, kind D ω l = kind D η l)
    (h3 : ∀ l < k, dep D ω l = dep D η l)
    (h4 : ∀ m l, b = false ∨ m < k → ω (m,l+3) = η (m,l+3)) :
    Prior D b t ω η := by
  have hc {m : ℕ} (ha : arr D ω m < t ∨ arr D η m < t) : m < k := by
    rcases ha with hm|hm
    · exact hw.strict.lt_iff_lt.mp (hm.trans_le h)
    · exact he.strict.lt_iff_lt.mp (hm.trans_le h')
  exact ⟨fun m hm => ⟨h1 m (hc hm),h2 m (hc hm)⟩,fun m hm => h3 m (hc
    (hm.imp (lt_of_le_of_lt (dep_ge D hw.pos m)) (lt_of_le_of_lt (dep_ge D he.pos m)))),
    fun m l hm => h4 m l (hm.imp_right (fun hm' => hc (.inl hm')))⟩

lemma Prior.trans {b : Bool} {ζ : RandomSeeds} (h : Prior D b t ω η)
    (e : Prior D b t η ζ) : Prior D b t ω ζ := by
  have hh (k : ℕ) (hh' : arr D ω k < t ∨ arr D ζ k < t) : arr D η k < t := by
    rcases hh' with a|a
    · rwa [← (h.birth k (.inl a)).1]
    rwa [(e.birth k (.inr a)).1]
  refine ⟨fun k hk => ?_,fun k hk => ?_,fun k l hk => (h.coins _ _ hk).trans
    (e.coins _ _ (hk.imp_right fun hm => hh k (.inl hm)))⟩
  · exact ⟨((h.birth k (.inr (hh k hk))).1).trans (e.birth k (.inl (hh k hk))).1,
      ((h.birth k (.inr (hh k hk))).2).trans (e.birth k (.inl (hh k hk))).2⟩
  · have ha : dep D η k < t := by
      rcases hk with a|a
      · rwa [← h.leave k (.inl a)]
      rwa [e.leave k (.inr a)]
    exact (h.leave k (.inr ha)).trans (e.leave k (.inl ha))

lemma Prior.change {b : Bool} {k c : ℕ} (v : ℝ) (hw : Path D ω)
    (he : Path D (setAt (k,c) ω v)) (h : t ≤ arr D ω k)
    (h' : t ≤ arr D (setAt (k,c) ω v) k) (hc : c < 3 ∨ b = true) :
    Prior D b t (setAt (k,c) ω v) ω := by
  apply of_birth he hw h' h
  · exact fun m hm => arr_set D ω v (.inr hm)
  · exact fun m hm => kind_set D ω v (.inr hm.ne)
  · exact fun m hm => dep_set D ω v (.inr hm) (.inr hm.ne) (.inr hm.ne)
  · intro m l hm
    exact Function.update_of_ne (show (m,l+3) ≠ (k,c) by
      simp;rcases hc with hc|hc
      · omega
      · simp [hc] at hm;omega) _ _

lemma Prior.swap {b : Bool} (h : Prior D b t ω η) : Prior D b t η ω :=
  ⟨fun k hk => ⟨(h.birth k hk.symm).1.symm,(h.birth k hk.symm).2.symm⟩,
   fun k hk => (h.leave k hk.symm).symm, fun k l hk =>
     (h.coins k l (hk.imp_right fun a => ((h.birth k (.inr a)).1.symm ▸ a))).symm⟩

lemma birth_comp {b : Bool} (hn : 0 < n) {F : ℝ → RandomSeeds → ℝ≥0∞}
    (hF : Predict D b F) (k : ℕ) :
    (∫⁻ ω, F (arr D ω k) ω ∂seedLaw) =
      ENNReal.ofReal (total D) * ∫⁻ t, ∫⁻ ω, (if beginAt D ω k < t ∧ t ≤ arr D ω k
        then F t ω else 0) ∂seedLaw := by
  have hr := total_pos D hn
  simp only [arr_eq]
  refine compensate_le (k,0) hr (begin_meas D k) (fun ω x => begin_set D ω k x) hF.meas ?_
  obtain ⟨S,hS,h⟩ := hF.inv
  filter_upwards [path_ae D hn,refreshed (k,0) ((path_ae D hn).and hS)] with ω hw hω
  filter_upwards [hω] with x hx
  filter_upwards [hω] with y hy hxy
  apply h _ _ _ hy.2 hx.2
  apply Prior.of_birth (k:=k) hy.1 hx.1
  · simp [arr_eq,begin_set,show setAt (k,0) ω y (k,0) = y by simp [setAt],
      (div_le_div_of_nonneg_right hxy.le hr.le)]
  · simp [arr_eq,begin_set,show setAt (k,0) ω x (k,0) = x by simp [setAt]]
  · intro m hm;rw [arr_set D ω y (.inr hm),arr_set D ω x (.inr hm)]
  · intro m hm;rw [kind_set D ω y (.inr hm.ne),kind_set D ω x (.inr hm.ne)]
  · intro m hm
    rw [dep_set D ω y (.inr hm) (.inr hm.ne) (.inr hm.ne),
        dep_set D ω x (.inr hm) (.inr hm.ne) (.inr hm.ne)]
  · intro m l hm; simp [setAt,Function.update_of_ne (show (m,l+3) ≠ (k,(0:ℕ)) by simp)]

lemma windows (h : Path D ω) (t : ℝ) (x : ℝ≥0∞) :
    (∑' k, if beginAt D ω k < t ∧ t ≤ arr D ω k then x else 0) =
      if 0 < t then x else 0 := by
  by_cases ht : 0 < t
  · have he := (h.grows.eventually (eventually_ge_atTop t)).exists
    let k := Nat.find he
    have hk : t ≤ arr D ω k := Nat.find_spec he
    have hb : beginAt D ω k < t := by
      cases eq : k with
      | zero => simpa [beginAt]
      | succ j =>
        change arr D ω j < t
        exact lt_of_not_ge (Nat.find_min he (show j < k by omega))
    rw [if_pos ht,tsum_eq_single k,if_pos ⟨hb,hk⟩]
    intro j hj
    apply if_neg
    rintro ⟨h1,h2⟩
    have hk' : k ≤ j := Nat.find_min' he h2
    cases j with
    | zero => omega
    | succ j =>
      change arr D ω j < t at h1
      exact h1.not_ge (hk.trans (h.strict.monotone (by omega)))
  rw [if_neg ht]
  refine (tsum_congr ?_).trans (tsum_zero (β:=ℕ) (α:=ℝ≥0∞))
  intro k
  apply if_neg;intro hk;exact ht (lt_of_le_of_lt (Finset.sum_nonneg fun j _ =>
    div_nonneg (h.pos (j,0)).le (Finset.sum_nonneg fun i _ => (D.positive i).le)) hk.1)

lemma Predict.at_arr {b : Bool} {F : ℝ → RandomSeeds → ℝ≥0∞}
    (hF : Predict D b F) (k : ℕ) : Measurable (fun ω => F (arr D ω k) ω) :=
  hF.meas.comp ((arr_meas D k).prodMk measurable_id)

lemma birth_all {b : Bool} (hn : 0 < n) {F : ℝ → RandomSeeds → ℝ≥0∞}
    (hF : Predict D b F) :
    (∑' k, ∫⁻ ω, F (arr D ω k) ω ∂seedLaw) =
      ENNReal.ofReal (total D) * ∫⁻ t, ∫⁻ ω, (if 0 < t then F t ω else 0) ∂seedLaw := by
  let f (k : ℕ) (t : ℝ) (ω : RandomSeeds) :=
    if beginAt D ω k < t ∧ t ≤ arr D ω k then F t ω else 0
  have hm (k : ℕ) : Measurable (Function.uncurry (f k)) := by
    exact Measurable.ite (by measurability) hF.meas measurable_const
  simp_rw [birth_comp hn hF]
  rw [ENNReal.tsum_mul_left,←lintegral_tsum (μ:=volume)
    (f:=fun k t => ∫⁻ ω, f k t ω ∂seedLaw)
    (fun k => ((hm k).lintegral_prod_right).aemeasurable)]
  congr 1
  apply lintegral_congr
  intro t
  rw [←lintegral_tsum (f:=fun k => f k t) (fun k =>
    ((hm k).comp (measurable_const.prodMk measurable_id)).aemeasurable)]
  apply lintegral_congr_ae
  filter_upwards [path_ae D hn] with ω hω
  exact windows hω _ _

lemma kind_factor (hn : 0 < n) (k : ℕ) (i : Fin n)
    {G : RandomSeeds → ℝ≥0∞} (hg : Measurable G)
    (h : ∀ᵐ ω ∂seedLaw, ∀ᵐ u ∂unitLaw, G (setAt (k,1) ω u) = G ω) :
    (∫⁻ ω, (if kind D ω k = some i then G ω else 0) ∂seedLaw) =
      ENNReal.ofReal (D.arrivalRate i / total D) * ∫⁻ ω, G ω ∂seedLaw := by
  let p := fun i => D.arrivalRate i / total D
  let P := fun u => categorical n p (Real.exp (-u)) = some i
  have mp : MeasurableSet {u|P u} :=
    measurableSet_eq_fun (show Measurable (fun u => categorical n p (Real.exp (-u))) by fun_prop)
      measurable_const
  have hr := total_pos D hn
  have hp : unitLaw {u|P u} = ENNReal.ofReal (D.arrivalRate i / total D) := by
    have hprob : (unitLaw {u|P u}).toReal = p i :=
      cat_prob (p:=p) (fun i => (div_pos (D.positive i) hr).le)
        (by unfold p; rw [←Finset.sum_div]; exact div_self hr.ne') i
    rw [show D.arrivalRate i / total D = _ from hprob.symm,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [← hp]
  exact factor (k,1) hg h (P:=P) mp

lemma predict_mark {b : Bool} (hn : 0 < n) {F : ℝ → RandomSeeds → ℝ≥0∞}
    (hF : Predict D b F) (k : ℕ) :
    ∀ᵐ ω ∂seedLaw, ∀ᵐ u ∂unitLaw, F (arr D (setAt (k,1) ω u) k) (setAt (k,1) ω u) =
      F (arr D ω k) ω := by
  obtain ⟨S,hS,h⟩ := hF.inv
  filter_upwards [(path_ae D hn).and hS,refreshed (k,1) ((path_ae D hn).and hS)] with ω hω he
  filter_upwards [he] with u hu
  have eq := arr_set D ω (m:=k) (k:=k) (b:=1) u (.inl (by decide))
  rw [eq]
  exact h _ _ _ hu.2 hω.2 (Prior.change u hω.1 hu.1 le_rfl eq.ge (.inl (by decide)))

lemma birth_type {b : Bool} (hn : 0 < n) {F : ℝ → RandomSeeds → ℝ≥0∞}
    (hF : Predict D b F) (i : Fin n) :
    (∫⁻ ω, ∑' k, (if kind D ω k = some i then F (arr D ω k) ω else 0) ∂seedLaw) =
      ENNReal.ofReal (D.arrivalRate i) * ∫⁻ t, ∫⁻ ω, (if 0 < t then F t ω else 0) ∂seedLaw := by
  rw [lintegral_tsum (f:=fun k ω => if kind D ω k = some i then F (arr D ω k) ω else 0)
    (fun k => (Measurable.ite (measurableSet_eq_fun (kind_meas D k) measurable_const)
      (hF.at_arr k) measurable_const).aemeasurable)]
  refine (tsum_congr (fun k => kind_factor (D:=D) hn k i (hF.at_arr k) (predict_mark hn hF k))).trans ?_
  rw [ENNReal.tsum_mul_left,birth_all hn hF,←mul_assoc,←ENNReal.ofReal_mul
    (div_pos (D.positive i) (total_pos D hn)).le, div_mul_cancel₀ _ (total_pos D hn).ne']

lemma labelled_factor (hn : 0 < n) {F : ℝ → RandomSeeds → ℝ≥0∞}
    (hF : Predict D true F) (i : Fin n) (l : VertexLabel) (x : Flow n) (k : ℕ) :
    (∫⁻ ω, (if kind D ω k = some i ∧ agentLabel D x ω k = l then F (arr D ω k) ω else 0) ∂seedLaw) =
      ((unitLaw.prod unitLaw) {p|labelVertex D x i (Real.exp (-p.1)) (Real.exp (-p.2)) = l}) *
        ∫⁻ ω, (if kind D ω k = some i then F (arr D ω k) ω else 0) ∂seedLaw := by
  let P := fun u v => labelVertex D x i (Real.exp (-u)) (Real.exp (-v)) = l
  let G (ω : RandomSeeds) := if kind D ω k = some i then F (arr D ω k) ω else 0
  have mg : Measurable G := Measurable.ite (measurableSet_eq_fun (kind_meas D k)
    measurable_const) (hF.at_arr k) measurable_const
  have mp : MeasurableSet {p : ℝ × ℝ | P p.1 p.2} :=
    measurableSet_eq_fun ((label_meas D x i).comp (show Measurable (fun p : ℝ × ℝ =>
      (Real.exp (-p.1),Real.exp (-p.2))) by fun_prop)) measurable_const
  have h : ∀ᵐ ω ∂seedLaw, ∀ᵐ u ∂unitLaw, ∀ᵐ v ∂unitLaw, G (setAt (k,4) (setAt (k,3) ω u) v) = G ω := by
    obtain ⟨S,hS,h⟩ := hF.inv
    have hi (b : ℕ) (hb : 3 ≤ b) : ∀ᵐ ω ∂seedLaw, ∀ᵐ u ∂unitLaw, G (setAt (k,b) ω u) = G ω := by
      filter_upwards [(path_ae D hn).and hS,refreshed (k,b) ((path_ae D hn).and hS)] with ω hω he
      filter_upwards [he] with u hu
      have eq := arr_set D ω (m:=k) (k:=k) (b:=b) u (.inl (by omega))
      unfold G
      rw [eq,kind_set D ω u (.inl (by omega)),h _ _ _ hu.2 hω.2
        (Prior.change u hω.1 hu.1 le_rfl eq.ge (.inr rfl))]
    filter_upwards [hi 3 le_rfl, refreshed (k,3) (hi 4 (by decide))] with ω hw hω
    filter_upwards [hw,hω] with u hu he
    filter_upwards [he] with v hv using hv.trans hu
  refine Eq.trans ?_ (factor_pair (k,3) (k,4) (by simp) mg h (P:=P) mp)
  apply lintegral_congr;intro ω
  by_cases e : kind D ω k = some i
  · simp [agentLabel,show arrivalType _ _ _ = some i from e,e,P,G]
  simp [e,G]

lemma birth_label (hn : 0 < n) {F : ℝ → RandomSeeds → ℝ≥0∞}
    (hF : Predict D true F) (i : Fin n) (l : VertexLabel) (x : Flow n) :
    (∫⁻ ω, ∑' k, (if kind D ω k = some i ∧ agentLabel D x ω k = l then F (arr D ω k) ω else 0) ∂seedLaw) =
      ENNReal.ofReal (labelRate D x i l) * ∫⁻ t, ∫⁻ ω, (if 0 < t then F t ω else 0) ∂seedLaw := by
  rw [lintegral_tsum (f:=fun k ω => if kind D ω k = some i ∧ agentLabel D x ω k = l
       then F (arr D ω k) ω else 0) (fun k => (Measurable.ite (by measurability)
       (hF.at_arr k) measurable_const).aemeasurable)]
  refine (tsum_congr (labelled_factor hn hF i l x)).trans ?_
  rw [ENNReal.tsum_mul_left,←lintegral_tsum
    (f:=fun k ω => if kind D ω k = some i then F (arr D ω k) ω else 0)
    (fun k => (Measurable.ite (measurableSet_eq_fun (kind_meas D k) measurable_const)
      (hF.at_arr k) measurable_const).aemeasurable),birth_type hn hF,←mul_assoc,
      labelRate, ENNReal.ofReal_mul (D.positive _).le,
      ENNReal.ofReal_toReal (measure_ne_top _ _),mul_comm (ENNReal.ofReal _)]

lemma Prior.obs {q : ℝ} (h : Prior D false t ω η) (hq : q < t) :
    observation D q ω = observation D q η := by
  unfold observation
  congr 1
  · funext k
    by_cases e : arr D ω k < t ∨ arr D η k < t
    · rw [show arrivalTime _ _ _ = _ from (h.birth k e).1,show arrivalType _ _ _ = _ from (h.birth k e).2]
    push Not at e
    simp [show ¬arrivalTime D.toMarkedPoissonData ω k ≤ q from (hq.trans_le e.1).not_ge,
      show ¬arrivalTime D.toMarkedPoissonData η k ≤ q from (hq.trans_le e.2).not_ge]
  · congr 1
    · funext k
      by_cases e : dep D ω k < t ∨ dep D η k < t
      · rw [show departureTime _ _ _ = _ from h.leave k e]
      push Not at e
      simp [show ¬departureTime D ω k ≤ q from (hq.trans_le e.1).not_ge,
        show ¬departureTime D η k ≤ q from (hq.trans_le e.2).not_ge]
    · funext k; exact h.coins _ _ (.inl rfl)

def Earlier (π : MatchingPolicy) (ω : RandomSeeds) (t : ℝ) (e : ℕ × ℕ) :=
  π e ω < ENNReal.ofReal t

def Fresh (π : MatchingPolicy) (ω : RandomSeeds) (t : ℝ) (k : ℕ) :=
  ∀ e, e.1 = k ∨ e.2 = k → ¬ Earlier π ω t e

def Adapt (D : Instance n) (b : Bool) (π : MatchingPolicy) : Prop :=
  ∃ S : Set RandomSeeds, (∀ᵐ ω ∂seedLaw, ω ∈ S) ∧
    ∀ t ω η, ω ∈ S → η ∈ S → Prior D b t ω η → ∀ e, Earlier π ω t e ↔ Earlier π η t e

lemma earlier_rat {π : MatchingPolicy} {e : ℕ × ℕ} :
    Earlier π ω t e ↔ ∃ q : ℚ, 0 ≤ q ∧ (q : ℝ) < t ∧ π e ω ≤ ENNReal.ofReal q := by
  constructor
  · intro h
    have hm := h.trans_le le_top
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show (π e ω).toReal < t by
      exact (ENNReal.toReal_lt_of_lt_ofReal h))
    exact ⟨q,by exact_mod_cast (ENNReal.toReal_nonneg.trans hq.le),hq',
      (ENNReal.ofReal_toReal hm.ne).symm.le.trans (ENNReal.ofReal_le_ofReal hq.le)⟩
  · rintro ⟨q,hq,hq',h⟩
    exact lt_of_le_of_lt h (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by exact_mod_cast hq) |>.mpr hq')

lemma adapt {π : MatchingPolicy} (h : admissible D π) : Adapt D false π := by
  let Q := {q : ℚ // 0 ≤ q}
  choose A hA hπ using fun e (q : Q) => h.2.1 e q.val (by exact_mod_cast q.property)
  let S := {ω | ∀ e (q : Q), ω ∈ A e q ↔ π e ω ≤ ENNReal.ofReal q.val}
  refine ⟨S,ae_all_iff.mpr fun e => ae_all_iff.mpr (hπ e),?_⟩
  intro t ω η hw he hp e
  rw [earlier_rat,earlier_rat]
  refine exists_congr fun q => and_congr_right fun hq => and_congr_right fun hq' => ?_
  let r : Q := ⟨q,hq⟩
  obtain ⟨U,hU,ha⟩ := hA e r
  rw [← hw e r,← he e r,←ha,Set.mem_preimage,Set.mem_preimage,hp.obs hq']
end
end DynCore
end
section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical
namespace DynCore
open DynStochMatching.Reward
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1000000
noncomputable section

variable {n : ℕ} {D : Instance n} {ω η : RandomSeeds} {t : ℝ}
  {π : MatchingPolicy} {b : Bool}

def Live (D : Instance n) (π : MatchingPolicy) (i : Fin n) (t : ℝ) (ω : RandomSeeds) (k : ℕ) :=
  kind D ω k = some i ∧ arr D ω k < t ∧ t ≤ dep D ω k ∧ Fresh π ω t k

def liveCount (D : Instance n) (π : MatchingPolicy) (i : Fin n) (t : ℝ) (ω : RandomSeeds) : ℝ≥0∞ :=
  ∑' k, if Live D π i t ω k then 1 else 0

def pop (D : Instance n) (π : MatchingPolicy) (t : ℝ) (ω : RandomSeeds) : State n :=
  fun i => ⌊(liveCount D π i t ω).toReal⌋₊
lemma Prior.live (hp : Prior D b t ω η)
    (hπ : ∀ e, Earlier π ω t e ↔ Earlier π η t e) (i : Fin n) (k : ℕ) :
    Live D π i t ω k ↔ Live D π i t η k := by
  have hd : t ≤ dep D ω k ↔ t ≤ dep D η k := by
    by_cases e : dep D ω k < t ∨ dep D η k < t
    · rw [hp.leave k e]
    push Not at e; exact iff_of_true e.1 e.2
  unfold Live Fresh;simp only [hd,hπ]
  by_cases e : arr D ω k < t ∨ arr D η k < t
  · rw [(hp.birth k e).1,(hp.birth k e).2]
  simp only [not_or] at e;simp [e.1,e.2]

lemma fresh_meas (h : admissible D π) (k : ℕ) :
    MeasurableSet {p : ℝ × RandomSeeds | Fresh π p.2 p.1 k} := by
  unfold Fresh Earlier
  have hm := h.1
  simp only [Set.setOf_forall]
  exact MeasurableSet.iInter fun e => MeasurableSet.iInter fun _ =>
    (measurableSet_lt ((hm e).comp measurable_snd) (measurable_fst.ennreal_ofReal)).compl

lemma live_meas (h : admissible D π) (i : Fin n) (k : ℕ) :
    MeasurableSet {p : ℝ × RandomSeeds | Live D π i p.1 p.2 k} := by
  unfold Live
  exact (measurableSet_eq_fun ((kind_meas D k).comp measurable_snd) measurable_const).inter
    ((measurableSet_lt ((arr_meas D k).comp measurable_snd) measurable_fst).inter
      ((measurableSet_le measurable_fst ((dep_meas D k).comp measurable_snd)).inter (fresh_meas h k)))

lemma live_predict (h : admissible D π) (ha : Adapt D b π) (i : Fin n) :
    Predict D b (liveCount D π i) := by
  constructor
  · exact Measurable.ennreal_tsum (fun k => Measurable.ite (live_meas h i k)
      measurable_const measurable_const)
  obtain ⟨S,hS,hπ⟩ := ha
  refine ⟨S,hS,fun t ω η hw he hp => ?_⟩
  unfold liveCount;apply tsum_congr;intro k;simp only [hp.live (hπ t ω η hw he hp) i k]

lemma pop_predict (h : admissible D π) (ha : Adapt D b π) :
    Predict D b (pop D π) := by
  constructor
  · apply measurable_pi_iff.mpr;intro i
    exact (live_predict h ha i).meas.ennreal_toReal.nat_floor
  obtain ⟨S,hS,hπ⟩ := ha
  refine ⟨S,hS,fun t ω η hw he hp => ?_⟩
  funext i
  simp only [pop,liveCount,hp.live (hπ t ω η hw he hp) i]

lemma prior_dep {k : ℕ} (i : Fin n) (hm : 0 < μ D i) (x y : ℝ)
    (hxy : x < y) (ht : kind D ω k = some i) :
    Prior D b (arr D ω k + x / μ D i) (setAt (k,2) ω y) (setAt (k,2) ω x) := by
  constructor
  · intro m _
    rw [arr_set D ω y (.inl (by decide)),arr_set D ω x (.inl (by decide)),
      kind_set D ω y (.inl (by decide)),kind_set D ω x (.inl (by decide))]
    exact ⟨rfl,rfl⟩
  · intro m h
    by_cases e : m=k
    · subst m
      have he (z : ℝ) : dep D (setAt (k,2) ω z) k = arr D ω k + z / μ D i := by
        rw [dep_eq ((kind_set D ω z (.inl (by decide))).trans ht),
          arr_set D ω z (.inl (by decide)),show setAt (k,2) ω z (k,2) = z by simp [setAt]]
      rw [he,he] at h
      simp [(div_lt_div_of_pos_right hxy hm).not_gt] at h
    rw [dep_set D ω y (.inl (by decide)) (.inl (by decide)) (.inr e),
        dep_set D ω x (.inl (by decide)) (.inl (by decide)) (.inr e)]
  · intro m l _
    simp [setAt,Function.update_of_ne (show (m,l+3) ≠ (k,(2:ℕ)) by simp)]

lemma death_one (i : Fin n) (k : ℕ)
    {F : ℝ → RandomSeeds → ℝ≥0∞} (hF : Predict D b F)
    (hz : ∀ t ω, F t ω ≠ 0 → kind D ω k = some i ∧ arr D ω k < t ∧ t ≤ dep D ω k) :
    (∫⁻ ω, F (dep D ω k) ω ∂seedLaw) =
      ENNReal.ofReal (μ D i) * ∫⁻ t, ∫⁻ ω, F t ω ∂seedLaw := by
  by_cases hm : 0 < μ D i
  case neg =>
    rw [ENNReal.ofReal_eq_zero.mpr (not_lt.mp hm), zero_mul]
    refine (lintegral_congr_ae ?_).trans (lintegral_zero)
    exact Eventually.of_forall fun ω => by
      by_contra h
      obtain ⟨h1,h2,_⟩ := hz _ _ h
      exact (dep_dichotomy h1).elim h2.ne.symm hm
  let G (t : ℝ) (ω : RandomSeeds) := if kind D ω k = some i then F t ω else 0
  have mg : Measurable (Function.uncurry G) :=
    Measurable.ite (measurableSet_eq_fun ((kind_meas D k).comp measurable_snd) measurable_const)
      hF.meas measurable_const
  have hp : ∀ᵐ ω ∂seedLaw, ∀ᵐ x ∂unitLaw, ∀ᵐ y ∂unitLaw, x < y →
      G (arr D ω k + x / μ D i) (setAt (k,2) ω y) =
      G (arr D ω k + x / μ D i) (setAt (k,2) ω x) := by
    obtain ⟨S,hS,h⟩ := hF.inv
    filter_upwards [refreshed (k,2) hS] with ω hw
    filter_upwards [hw] with x hx
    filter_upwards [hw] with y hy hxy
    unfold G
    rw [kind_set D ω y (.inl (by decide)),kind_set D ω x (.inl (by decide))]
    split
    · rename_i he
      exact h _ _ _ hy hx (prior_dep i hm x y hxy he)
    · rfl
  have h := compensate_le (k,2) hm (arr_meas D k) (fun ω x => arr_set D ω x
    (.inl (by decide))) mg hp
  refine Eq.trans ?_ (h.trans ?_)
  · apply lintegral_congr;intro ω
    unfold G;split
    · rename_i he;rw [dep_eq he]
    · rename_i he;by_contra h;exact he (hz _ _ h).1
  congr 1;apply lintegral_congr;intro t;apply lintegral_congr;intro ω
  by_cases he : kind D ω k = some i
  · by_cases hc : arr D ω k < t ∧ t ≤ arr D ω k + ω (k,2) / μ D i
    · simp [hc,G,he]
    · rw [if_neg hc];symm;by_contra h
      exact hc (by simpa [dep_eq he] using (hz _ _ h).2)
  · have hs : F t ω = 0 := by by_contra h;exact he (hz _ _ h).1
    simp [G,he,hs]

lemma death_all (i : Fin n) {F : ℕ → ℝ → RandomSeeds → ℝ≥0∞}
    (hF : ∀ k, Predict D b (F k))
    (hz : ∀ k t ω, F k t ω ≠ 0 → kind D ω k = some i ∧ arr D ω k < t ∧ t ≤ dep D ω k) :
    (∫⁻ ω, ∑' k, F k (dep D ω k) ω ∂seedLaw) =
      ENNReal.ofReal (μ D i) * ∫⁻ t, ∫⁻ ω, ∑' k, F k t ω ∂seedLaw := by
  rw [lintegral_tsum (f:=fun k ω => F k (dep D ω k) ω)
    (fun k => ((hF k).meas.comp ((dep_meas D k).prodMk measurable_id)).aemeasurable)]
  refine (tsum_congr (fun k => death_one i k (hF k) (hz k))).trans ?_
  rw [ENNReal.tsum_mul_left,←lintegral_tsum (f:=fun k t => ∫⁻ ω, F k t ω ∂seedLaw)
    (fun k => ((hF k).meas.lintegral_prod_right).aemeasurable)]
  congr 1;apply lintegral_congr;intro t
  exact (lintegral_tsum (f:=fun k => F k t)
    (fun k => ((hF k).meas.comp (measurable_const.prodMk measurable_id)).aemeasurable)).symm
lemma Predict.restrict {F : ℝ → RandomSeeds → ℝ≥0∞} (hF : Predict D b F) (T : ℝ) :
    Predict D b (fun t ω => if t ∈ Set.Ioc 0 T then F t ω else 0) := by
  constructor
  · exact Measurable.ite (measurableSet_Ioc.preimage measurable_fst) hF.meas measurable_const
  obtain ⟨S,hS,h⟩ := hF.inv
  exact ⟨S,hS,fun t ω η hw he hp => by rw [h t ω η hw he hp]⟩

lemma Predict.const (D : Instance n) (b : Bool) (c : ℝ≥0∞) :
    Predict D b (fun _ _ => c) :=
  ⟨measurable_const,Set.univ,Eventually.of_forall (fun _ => trivial),by intros;rfl⟩

lemma Predict.live {F : ℝ → RandomSeeds → ℝ≥0∞} (hF : Predict D b F)
    (h : admissible D π) (ha : Adapt D b π) (i : Fin n) (k : ℕ) :
    Predict D b (fun t ω => if Live D π i t ω k then F t ω else 0) := by
  constructor
  · exact Measurable.ite (live_meas h i k) hF.meas measurable_const
  obtain ⟨S,hS,h1⟩ := hF.inv
  obtain ⟨U,hU,h2⟩ := ha
  refine ⟨S∩U,hS.and hU,fun t ω η hw he hp => ?_⟩
  simp only [h1 t ω η hw.1 he.1 hp, hp.live (h2 t ω η hw.2 he.2 hp) i k]

def span (T : ℝ) := ((volume : Measure ℝ).restrict (Set.Ioc 0 T)).prod seedLaw
instance span_fin (T : ℝ) : IsFiniteMeasure (span T) := by unfold span; infer_instance

lemma span_total (T : ℝ) : span T Set.univ = ENNReal.ofReal T := by
  unfold span;rw [←Set.univ_prod_univ,Measure.prod_prod];simp

lemma span_apply {F : ℝ → RandomSeeds → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) (T : ℝ) :
    (∫⁻ t, ∫⁻ ω, (if t ∈ Set.Ioc 0 T then F t ω else 0) ∂seedLaw) =
      ∫⁻ p, F p.1 p.2 ∂span T := by
  unfold span
  refine Eq.trans ?_ (lintegral_prod _ hF.aemeasurable).symm
  rw [←lintegral_indicator measurableSet_Ioc]
  apply lintegral_congr;intro t
  by_cases ht : t ∈ Set.Ioc 0 T <;> simp [Set.indicator,ht]

lemma span_birth (hn : 0 < n) {F : ℝ → RandomSeeds → ℝ≥0∞}
    (hF : Predict D b F) (T : ℝ) (i : Fin n) :
    (∫⁻ ω, ∑' k, (if kind D ω k = some i ∧ arr D ω k ≤ T then F (arr D ω k) ω else 0) ∂seedLaw) =
      ENNReal.ofReal (D.arrivalRate i) * ∫⁻ p, F p.1 p.2 ∂span T := by
  refine Eq.trans ?_ ((birth_type hn (hF.restrict T) i).trans ?_)
  · apply lintegral_congr_ae;filter_upwards [path_ae D hn] with ω hω
    apply tsum_congr;intro k;simp [Set.mem_Ioc,hω.birth,ite_and]
  rw [←span_apply hF.meas T]
  congr 1;apply lintegral_congr;intro t;apply lintegral_congr;intro ω
  by_cases ht : 0 < t <;> simp [Set.mem_Ioc,ht]

lemma span_label (hn : 0 < n) {F : ℝ → RandomSeeds → ℝ≥0∞}
    (hF : Predict D true F) (T : ℝ) (i : Fin n) (l : VertexLabel) (x : Flow n) :
    (∫⁻ ω, ∑' k, (if kind D ω k = some i ∧ agentLabel D x ω k = l ∧ arr D ω k ≤ T
        then F (arr D ω k) ω else 0) ∂seedLaw) =
      ENNReal.ofReal (labelRate D x i l) * ∫⁻ p, F p.1 p.2 ∂span T := by
  refine Eq.trans ?_ ((birth_label hn (hF.restrict T) i l x).trans ?_)
  · apply lintegral_congr_ae;filter_upwards [path_ae D hn] with ω hω
    apply tsum_congr;intro k;simp [Set.mem_Ioc,hω.birth,ite_and]
  rw [←span_apply hF.meas T]
  congr 1;apply lintegral_congr;intro t;apply lintegral_congr;intro ω
  by_cases ht : 0 < t <;> simp [Set.mem_Ioc,ht]

lemma span_death (h : admissible D π) (ha : Adapt D b π)
    {F : ℝ → RandomSeeds → ℝ≥0∞} (hF : Predict D b F) (T : ℝ) (i : Fin n) :
    (∫⁻ ω, ∑' k, (if Live D π i (dep D ω k) ω k ∧ dep D ω k ≤ T
        then F (dep D ω k) ω else 0) ∂seedLaw) =
      ENNReal.ofReal (μ D i) * ∫⁻ p, liveCount D π i p.1 p.2 * F p.1 p.2 ∂span T := by
  have mF : Measurable (Function.uncurry fun t ω => liveCount D π i t ω * F t ω) :=
    (live_predict h ha i).meas.mul hF.meas
  refine Eq.trans ?_ ((death_all i (fun k => (hF.restrict T).live h ha i k) ?_).trans ?_)
  · apply lintegral_congr_ae
    have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
    filter_upwards [path_ae D hn] with ω hw
    apply tsum_congr;intro k
    simp [Set.mem_Ioc, (hw.birth k).trans_le (dep_ge D hw.pos k),ite_and]
  · intro k t ω ht
    by_cases e : Live D π i t ω k
    · exact ⟨e.1,e.2.1,e.2.2.1⟩
    simp [e] at ht
  rw [←span_apply mF T]
  congr 1;apply lintegral_congr;intro t;apply lintegral_congr;intro ω
  by_cases ht : t ∈ Set.Ioc 0 T
  · simp only [if_pos ht,liveCount,←ENNReal.tsum_mul_right,ite_mul,one_mul,zero_mul]
  simp [ht]

def births (D : Instance n) (T : ℝ) (ω : RandomSeeds) : ℝ≥0∞ :=
  ∑' k, if arr D ω k ≤ T then 1 else 0

@[fun_prop] lemma births_meas (D : Instance n) (T : ℝ) : Measurable (births D T) :=
  Measurable.ennreal_tsum fun k => Measurable.ite
    (measurableSet_le (arr_meas D k) measurable_const) measurable_const measurable_const

lemma exp_births (D : Instance n) (hn : 0 < n) (T : ℝ) :
    (∫⁻ ω, births D T ω ∂seedLaw) = ENNReal.ofReal (total D) * ENNReal.ofReal T := by
  have hf := Predict.const D false 1
  refine Eq.trans ?_ ((birth_all hn (hf.restrict T)).trans ?_)
  · refine Eq.trans ?_ (lintegral_tsum (f:=fun k ω =>
      if arr D ω k ∈ Set.Ioc 0 T then (1:ℝ≥0∞) else 0)
      (fun k => ((hf.restrict T).at_arr k).aemeasurable))
    apply lintegral_congr_ae;filter_upwards [path_ae D hn] with ω hω
    unfold births; apply tsum_congr;intro k;simp [Set.mem_Ioc,hω.birth]
  congr 1
  refine Eq.trans ?_ ((span_apply hf.meas T).trans ?_)
  · apply lintegral_congr;intro t;apply lintegral_congr;intro ω
    by_cases ht : 0 < t <;> simp [Set.mem_Ioc,ht]
  simp [span_total]

def born (D : Instance n) (T : ℝ) (ω : RandomSeeds) :=
  Finset.range (arrivalCutoff D ω T)

lemma Path.mem_born (h : Path D ω) {k : ℕ} : k ∈ born D t ω ↔ arr D ω k ≤ t := by
  have he := (h.grows.eventually (eventually_gt_atTop t)).exists
  unfold born arrivalCutoff
  rw [dif_pos he,Finset.mem_range]
  exact ⟨fun hk => not_lt.mp (Nat.find_min he hk),fun ha =>
    h.strict.lt_iff_lt.mp (ha.trans_lt (Nat.find_spec he))⟩

lemma Path.births_eq (h : Path D ω) (T : ℝ) : births D T ω = (born D T ω).card := by
  unfold births
  rw [tsum_eq_sum (s:=born D T ω) (fun k hk => if_neg (mt h.mem_born.mpr hk))]
  simp [Finset.sum_ite_of_true (s:=born D T ω) (p:=fun k => arr D ω k ≤ T)
    (fun _ hk => h.mem_born.mp hk)]
end
end DynCore
end
section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical
namespace DynCore
open DynStochMatching.Reward
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1000000
noncomputable section

variable {n : ℕ} {D : Instance n} {ω η : RandomSeeds} {t T : ℝ} {π : MatchingPolicy}
abbrev Edge := ℕ × ℕ

def edges (D : Instance n) (π : MatchingPolicy) (T : ℝ) (ω : RandomSeeds) : Finset Edge :=
  ((born D T ω) ×ˢ (born D T ω)).filter fun e => π e ω ≤ ENNReal.ofReal T

def kindEdges (D : Instance n) (π : MatchingPolicy) (i j : Fin n) (T : ℝ) (ω : RandomSeeds) :=
  (edges D π T ω).filter fun e => kind D ω e.1 = some i ∧ kind D ω e.2 = some j

def bornType (D : Instance n) (i : Fin n) (T : ℝ) (ω : RandomSeeds) : ℝ≥0∞ :=
  ∑' k, if kind D ω k = some i ∧ arr D ω k ≤ T then 1 else 0

def died (D : Instance n) (π : MatchingPolicy) (i : Fin n) (T : ℝ) (ω : RandomSeeds) : ℝ≥0∞ :=
  ∑' k, if Live D π i (dep D ω k) ω k ∧ dep D ω k ≤ T then 1 else 0

def diedSet (D : Instance n) (π : MatchingPolicy) (i : Fin n) (T : ℝ) (ω : RandomSeeds) :=
  (born D T ω).filter fun k => Live D π i (dep D ω k) ω k ∧ dep D ω k ≤ T

def liveSet (D : Instance n) (π : MatchingPolicy) (i : Fin n) (t : ℝ) (ω : RandomSeeds) :=
  (born D t ω).filter fun k => Live D π i t ω k

lemma Path.edges_iff (h : Path D ω) (hf : feasiblePath D π ω) (hT : 0 ≤ T) (e : Edge) :
    e ∈ edges D π T ω ↔ π e ω ≤ ENNReal.ofReal T := by
  simp only [edges,Finset.mem_filter,Finset.mem_product,h.mem_born]
  refine and_iff_right_of_imp fun he => ?_
  have h' := hf.1 e (ne_top_of_le_ne_top ENNReal.ofReal_ne_top he)
  have hs := ENNReal.toReal_mono ENNReal.ofReal_ne_top he
  rw [ENNReal.toReal_ofReal hT] at hs
  exact ⟨h'.2.1.2.1.trans hs,h'.2.2.2.1.trans hs⟩

lemma edge_finite {e : Edge} (he : e ∈ edges D π T ω) : π e ω ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (Finset.mem_filter.mp he).2

lemma edge_lt (hf : feasiblePath D π ω) {e : Edge} (he : e ∈ edges D π T ω) :
    e.1 < e.2 := (hf.1 e (edge_finite he)).1

lemma inj_fst (hf : feasiblePath D π ω) :
    Set.InjOn Prod.fst (↑(edges D π T ω) : Set Edge) :=
  fun e he f hf' eq => hf.2 e f (edge_finite he) (edge_finite hf') (.inl eq)

lemma inj_snd (hf : feasiblePath D π ω) :
    Set.InjOn Prod.snd (↑(edges D π T ω) : Set Edge) :=
  fun e he f hf' eq => hf.2 e f (edge_finite he) (edge_finite hf') (.inr (.inr (.inr eq)))

lemma edges_card (hf : feasiblePath D π ω) :
    (edges D π T ω).card ≤ (born D T ω).card := by
  refine Finset.card_le_card_of_injOn Prod.fst (fun _ he => ?_) (inj_fst hf)
  exact (Finset.mem_product.mp (Finset.mem_filter.mp he).1).1

lemma Path.kindEdges_count (h : Path D ω) (hf : feasiblePath D π ω) (hT : 0 ≤ T) (i j : Fin n) :
    matchCount D π i j T ω = (kindEdges D π i j T ω).card := by
  let s := kindEdges D π i j T ω
  have he (e : Edge) : typedPair D ω e i j ∧ π e ω ≠ ⊤ ∧ π e ω ≤ ENNReal.ofReal T ↔ e ∈ s := by
    simp only [s,kindEdges,Finset.mem_filter]
    constructor
    · exact fun ha => ⟨(h.edges_iff hf hT e).mpr ha.2.2,ha.1.2⟩
    rintro ⟨he,hs⟩
    exact ⟨⟨edge_lt hf he,hs⟩,edge_finite he,(h.edges_iff hf hT e).mp he⟩
  unfold matchCount
  simp only [he]
  rw [tsum_eq_sum (s:=s) (fun _ e => if_neg e)]
  simp [s]

lemma Path.live_count (h : Path D ω) (π : MatchingPolicy) (i : Fin n) (t : ℝ) :
    liveCount D π i t ω = (liveSet D π i t ω).card := by
  unfold liveCount liveSet
  rw [tsum_eq_sum (s:=born D t ω) (fun k hk =>
    if_neg (fun (e : Live D π i t ω k) => hk (h.mem_born.mpr e.2.1.le))),←Finset.sum_filter]
  simp

lemma Path.died_count (h : Path D ω) (π : MatchingPolicy) (i : Fin n) (T : ℝ) :
    died D π i T ω = (diedSet D π i T ω).card := by
  unfold died diedSet
  rw [tsum_eq_sum (s:=born D T ω) (fun k hk =>
    if_neg (fun (e : Live D π i (dep D ω k) ω k ∧ dep D ω k ≤ T) =>
      hk (h.mem_born.mpr (e.1.2.1.le.trans e.2)))),←Finset.sum_filter]
  simp

lemma Path.born_count (h : Path D ω) (i : Fin n) (T : ℝ) :
    bornType D i T ω = ((born D T ω).filter fun k => kind D ω k = some i).card := by
  unfold bornType
  rw [tsum_eq_sum (s:=born D T ω) (fun k hk =>
    if_neg (fun (e : kind D ω k = some i ∧ arr D ω k ≤ T) => hk (h.mem_born.mpr e.2)))]
  simp only [← h.mem_born,←Finset.sum_filter]
  simp;congr 1;ext k;simp;tauto

lemma Path.pop_eq (h : Path D ω) (π : MatchingPolicy) (i : Fin n) (T : ℝ) :
    pop D π T ω i = (liveSet D π i T ω).card := by simp [pop,h.live_count]

lemma live_mem (h : Path D ω) {k : ℕ} {i : Fin n} :
    k ∈ liveSet D π i t ω ↔ Live D π i t ω k :=
  Finset.mem_filter.trans (and_iff_right_of_imp fun hl => h.mem_born.mpr hl.2.1.le)

lemma earlier_real {e : Edge} (hne : π e ω ≠ ⊤) :
    Earlier π ω t e ↔ (π e ω).toReal < t := by
  unfold Earlier
  exact ⟨ENNReal.toReal_lt_of_lt_ofReal,fun ht => by
    simpa [ENNReal.ofReal_toReal hne] using
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).mpr ht⟩

lemma edge_live (h : Path D ω) (hf : feasiblePath D π ω) {e : Edge}
    (he : e ∈ edges D π T ω) {i : Fin n} (hi : kind D ω e.1 = some i) :
    Live D π i (arr D ω e.2) ω e.1 := by
  have hn := edge_finite he
  obtain ⟨hlt,ha,hb⟩ := hf.1 e hn
  have hk := h.strict hlt
  have hb' := hb.2.1
  refine ⟨hi,hk,?_,?_⟩
  · obtain ⟨j,hj,hd⟩ := ha.2.2
    rcases hd with hd|hd
    · exact hb'.trans hd.le
    exact False.elim (hk.not_ge (hb'.trans hd.2.le))
  intro f hfe hp
  have hm : π f ω ≠ ⊤ := (lt_of_lt_of_le hp le_top).ne
  have ee : f=e := hf.2 f e hm hn (hfe.imp_right fun h' => .inr (.inl h'))
  subst f
  exact hb'.not_gt ((earlier_real hn).mp hp)

lemma prevented (hf : feasiblePath D π ω) {e : Edge} (he : e ∈ edges D π T ω)
    {k : ℕ} (hk : e.1 = k ∨ e.2 = k) {i : Fin n} :
    k ∉ diedSet D π i T ω := by
  intro hd
  have hl := (Finset.mem_filter.mp hd).2.1
  have hn := edge_finite he
  obtain ⟨hlt,ha,hb⟩ := hf.1 e hn
  have hp : present D ω (π e ω).toReal k := hk.elim (fun eq => eq ▸ ha) (fun eq => eq ▸ hb)
  obtain ⟨j,hj,hlt⟩ := hp.2.2
  apply hl.2.2.2 e hk
  apply (earlier_real hn).mpr
  rcases hlt with hlt|hlt
  · exact hlt
  exact hlt.2.trans_lt hl.2.1

lemma capacity (h : Path D ω) (hf : feasiblePath D π ω) (hT : 0 ≤ T) (i : Fin n) :
    (∑ j, matchCount D π j i T ω) + (∑ j, matchCount D π i j T ω) +
      died D π i T ω ≤ bornType D i T ω := by
  let E := edges D π T ω
  let I := E.filter fun e => kind D ω e.2 = some i
  let O := E.filter fun e => kind D ω e.1 = some i
  let A := I.image Prod.snd
  let B := O.image Prod.fst
  let C := diedSet D π i T ω
  have hA : (∑ j, (kindEdges D π j i T ω).card) = A.card := by
    unfold A
    rw [Finset.card_image_of_injOn ((inj_snd hf).mono (Finset.filter_subset _ _))]
    have eq (j) : kindEdges D π j i T ω = I.filter (fun e => kind D ω e.1 = some j) := by
      ext e;simp [kindEdges,I,E];tauto
    simp_rw [eq,Finset.card_filter]
    rw [Finset.sum_comm]
    rw [← Finset.card_filter];refine (Finset.sum_const_nat (m:=1) ?_).trans (Nat.mul_one _)
    intro e he;obtain ⟨j,hj⟩ := h.typ e.1;simp [hj]
  have hB : (∑ j, (kindEdges D π i j T ω).card) = B.card := by
    unfold B
    rw [Finset.card_image_of_injOn ((inj_fst hf).mono (Finset.filter_subset _ _))]
    have eq (j) : kindEdges D π i j T ω = O.filter (fun e => kind D ω e.2 = some j) := by
      ext e;simp [kindEdges,O,E];tauto
    simp_rw [eq,Finset.card_filter]
    rw [Finset.sum_comm]
    rw [← Finset.card_filter];refine (Finset.sum_const_nat (m:=1) ?_).trans (Nat.mul_one _)
    intro e he;obtain ⟨j,hj⟩ := h.typ e.2;simp [hj]
  have ab : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro k ha hb
    obtain ⟨e,he,ee⟩ := Finset.mem_image.mp ha
    obtain ⟨f,hf',ef⟩ := Finset.mem_image.mp hb
    have he' := (Finset.mem_filter.mp he).1
    have hf'' := (Finset.mem_filter.mp hf').1
    have eq := hf.2 e f (edge_finite he') (edge_finite hf'') (.inr (.inr (.inl (ee.trans ef.symm))))
    subst f
    exact (edge_lt hf he').ne (ef.trans ee.symm)
  have abc : Disjoint (A ∪ B) C := by
    rw [Finset.disjoint_left]
    intro k hk
    rcases Finset.mem_union.mp hk with ha|hb
    · obtain ⟨e,he,ee⟩ := Finset.mem_image.mp ha
      exact prevented hf (Finset.mem_filter.mp he).1 (.inr ee)
    · obtain ⟨e,he,ee⟩ := Finset.mem_image.mp hb
      exact prevented hf (Finset.mem_filter.mp he).1 (.inl ee)
  simp only [h.kindEdges_count hf hT, h.died_count,h.born_count,←Nat.cast_sum,hA,hB]
  rw [←Nat.cast_add,←Nat.cast_add,←Finset.card_union_of_disjoint ab,
      ←Finset.card_union_of_disjoint abc,Nat.cast_le]
  apply Finset.card_le_card
  intro k hk
  rcases Finset.mem_union.mp hk with hk|hc
  · rcases Finset.mem_union.mp hk with ha|hb
    · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨he',hkind⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp (Finset.mem_filter.mp he').1).2,hkind⟩
    · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨he',hkind⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp (Finset.mem_filter.mp he').1).1,hkind⟩
  obtain ⟨he',hkind⟩ := Finset.mem_filter.mp hc
  exact Finset.mem_filter.mpr ⟨he',hkind.1.1⟩

lemma acceptance (h : Path D ω) (hf : feasiblePath D π ω) (hT : 0 ≤ T) (i j : Fin n) :
    matchCount D π i j T ω ≤
    ∑' k, if kind D ω k = some j ∧ arr D ω k ≤ T then liveCount D π i (arr D ω k) ω else 0 := by
  let E := kindEdges D π i j T ω
  let f (k : ℕ) := if kind D ω k = some j ∧ arr D ω k ≤ T then liveCount D π i (arr D ω k) ω else 0
  rw [h.kindEdges_count hf hT]
  refine le_trans ?_ (ENNReal.sum_le_tsum (E.image Prod.snd))
  change (E.card : ℝ≥0∞) ≤ ∑ k ∈ E.image Prod.snd, f k
  rw [Finset.sum_image (s:=E) (f:=f) ((inj_snd hf).mono (Finset.filter_subset _ _))]
  conv_lhs => rw [← nsmul_one,←Finset.sum_const]
  apply Finset.sum_le_sum
  intro e he
  obtain ⟨h1,h2,h3⟩ := Finset.mem_filter.mp he
  have h4 := h.mem_born.mp (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).2
  unfold f
  rw [if_pos ⟨h3,h4⟩,h.live_count]
  exact_mod_cast Finset.card_pos.mpr ⟨e.1,(live_mem h).mpr (edge_live h hf h1 h2)⟩

abbrev M (D : Instance n) (π : MatchingPolicy) (i j : Fin n) (T : ℝ) :=
  ∫⁻ ω, matchCount D π i j T ω ∂seedLaw
abbrev L (D : Instance n) (π : MatchingPolicy) (i : Fin n) (T : ℝ) :=
  ∫⁻ p, liveCount D π i p.1 p.2 ∂span T

lemma match_meas (h : admissible D π) (i j : Fin n) (T : ℝ) :
    Measurable (matchCount D π i j T) := by
  have hm := h.1
  unfold matchCount typedPair
  refine Measurable.ennreal_tsum (fun e => Measurable.ite ?_ measurable_const measurable_const)
  have hi := kind_meas D e.1;have hj := kind_meas D e.2
  simp only [kind] at hi hj;measurability

lemma died_meas (h : admissible D π) (i : Fin n) (T : ℝ) :
    Measurable (died D π i T) := by
  refine Measurable.ennreal_tsum (fun k => Measurable.ite ?_ measurable_const measurable_const)
  exact ((live_meas h i k).preimage ((dep_meas D k).prodMk measurable_id)).inter
    (measurableSet_le (dep_meas D k) measurable_const)

lemma L_finite (D : Instance n) (π : MatchingPolicy) (i : Fin n) (T : ℝ) :
    L D π i T ≠ ⊤ := by
  have hm : ∀ᵐ p ∂span T, p.1 ≤ T := by
    have hp : ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T)), t ≤ T :=
      (ae_restrict_mem measurableSet_Ioc).mono fun _ h => h.2
    exact Measure.quasiMeasurePreserving_fst.ae hp
  have hle : L D π i T ≤ ∫⁻ p, births D T p.2 ∂span T := by
    apply lintegral_mono_ae
    filter_upwards [hm] with p hp
    unfold births liveCount
    apply ENNReal.tsum_le_tsum;intro k;split
    · rename_i h;rw [if_pos (h.2.1.le.trans hp)]
    exact bot_le
  refine ne_top_of_le_ne_top ?_ hle
  unfold span
  rw [lintegral_prod (fun p => births D T p.2)
    ((births_meas D T).comp measurable_snd).aemeasurable]
  simp [exp_births D (Nat.zero_lt_of_lt i.isLt)]
  finiteness

lemma capacity_exp (h : admissible D π) (hT : 0 ≤ T) (i : Fin n) :
    (∑ j, M D π j i T) + (∑ j, M D π i j T) + ENNReal.ofReal (μ D i) * L D π i T ≤
      ENNReal.ofReal (D.arrivalRate i) * ENNReal.ofReal T := by
  have hn := Nat.zero_lt_of_lt i.isLt
  have he : (∫⁻ ω, died D π i T ω ∂seedLaw) = ENNReal.ofReal (μ D i) * L D π i T := by
    simpa [died,L] using span_death h (adapt h) (Predict.const D false 1) T i
  have hb : (∫⁻ ω, bornType D i T ω ∂seedLaw) =
      ENNReal.ofReal (D.arrivalRate i) * ENNReal.ofReal T := by
    simpa [bornType,span_total] using span_birth hn (Predict.const D false 1) T i
  rw [←he,←hb]
  have ha : (∫⁻ ω, (∑ j, matchCount D π j i T ω) + (∑ j, matchCount D π i j T ω) +
        died D π i T ω ∂seedLaw) ≤ ∫⁻ ω, bornType D i T ω ∂seedLaw := by
    apply lintegral_mono_ae;filter_upwards [path_ae D hn,h.2.2] with ω hω hf using capacity hω hf hT i
  rw [lintegral_add_right _ (died_meas h i T),lintegral_add_left
    (Finset.measurable_fun_sum _ (fun j _ => match_meas h j i T)),
    lintegral_finsetSum _ (fun j _ => match_meas h j i T),
    lintegral_finsetSum _ (fun j _ => match_meas h i j T)] at ha
  exact ha

lemma accept_exp (h : admissible D π) (hT : 0 ≤ T) (i j : Fin n) :
    M D π i j T ≤ ENNReal.ofReal (D.arrivalRate j) * L D π i T := by
  have hn := Nat.zero_lt_of_lt i.isLt
  unfold L;rw [←span_birth hn (live_predict h (adapt h) i) T j]
  apply lintegral_mono_ae
  filter_upwards [path_ae D hn,h.2.2] with ω hω hf using acceptance hω hf hT i j

lemma M_finite (h : admissible D π) (hT : 0 ≤ T) (i j : Fin n) : M D π i j T ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (L_finite _ _ _ _)) (accept_exp h hT i j)

lemma μ_nonneg (D : Instance n) (i : Fin n) : 0 ≤ μ D i := by
  cases e : D.lifetime i with
  | immediate => simp [μ,e,finiteDeathRate]
  | exponential r hr => simpa [μ,e,finiteDeathRate] using hr.le

lemma immediate_live {i : Fin n} (hi : D.lifetime i = .immediate) (t : ℝ)
    (π : MatchingPolicy) (ω : RandomSeeds) : liveCount D π i t ω = 0 := by
  have e (k : ℕ) : ¬ Live D π i t ω k := by
    intro h
    have he := dep_eq h.1
    simp [μ,hi,finiteDeathRate] at he
    exact h.2.1.not_ge (h.2.2.1.trans he.le)
  simp [liveCount,e]

lemma cap_real (h : admissible D π) (hT : 0 ≤ T) (i : Fin n) :
    (∑ j, expectedMatchCount D π j i T) + (∑ j, expectedMatchCount D π i j T)
      + μ D i * (L D π i T).toReal ≤ D.arrivalRate i * T := by
  have he := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    (capacity_exp h hT i)
  have f1 : ∑ j, M D π j i T ≠ ⊤ := ENNReal.sum_ne_top.mpr (fun j _ => M_finite h hT j i)
  have f2 : ∑ j, M D π i j T ≠ ⊤ := ENNReal.sum_ne_top.mpr (fun j _ => M_finite h hT i j)
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨f1,f2⟩)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (L_finite _ _ _ _)),
    ENNReal.toReal_add f1 f2,
    ENNReal.toReal_sum (fun j _ => M_finite h hT j i),
    ENNReal.toReal_sum (fun j _ => M_finite h hT i j),ENNReal.toReal_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (μ_nonneg _ _),ENNReal.toReal_ofReal (D.positive _).le,
    ENNReal.toReal_ofReal hT] at he
  exact he

def empirical (D : Instance n) (π : MatchingPolicy) (T : ℝ) : Flow n where
  edge i j := expectedMatchCount D π i j T / T
  abandon i := D.arrivalRate i - ((∑ j, expectedMatchCount D π j i T) +
    (∑ j, expectedMatchCount D π i j T)) / T
  unused _ := 0

lemma empirical_feasible (h : admissible D π) (hT : 0 < T) : rbFeasible D (empirical D π T) := by
  have he (i) : μ D i * (L D π i T).toReal / T ≤ (empirical D π T).abandon i := by
    simp only [empirical]
    rw [le_sub_iff_add_le,←add_div,div_le_iff₀ hT,add_comm]
    exact cap_real h hT.le i
  refine ⟨fun i j => div_nonneg ENNReal.toReal_nonneg hT.le,
    fun i => (div_nonneg (mul_nonneg (μ_nonneg D i) ENNReal.toReal_nonneg) hT.le).trans (he i),
    fun i => ?_,fun i j => ?_,fun i => rfl⟩
  · simp only [incoming,outgoing,empirical,← Finset.sum_div,←add_div]; ring
  have ha := accept_exp h hT.le i j
  cases e : D.lifetime i with
  | immediate =>
    have hz : L D π i T = 0 := by simp [L,immediate_live e]
    rw [hz,mul_zero] at ha
    change (M D π i j T).toReal/T = 0
    simp [le_zero_iff.mp ha]
  | exponential r hr =>
    have hc := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (L_finite _ _ _ _)) ha
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (D.positive _).le] at hc
    change r * ((M D π i j T).toReal/T) ≤ D.arrivalRate j * _
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (he i) (D.positive j).le)
    simp only [μ,e,finiteDeathRate]
    calc
      _ ≤ r * (D.arrivalRate j * (L D π i T).toReal / T) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hc hT.le) hr.le
      _ = _ := by ring

def signed (b : Bool) (r : ℝ) := ENNReal.ofReal (if b then r else -r)

lemma part_split (h : Path D ω) (π : MatchingPolicy) (T : ℝ) (b : Bool) :
    accumulatedRewardPart D π b T ω =
      ∑ i, ∑ j, signed b (D.reward i j) * matchCount D π i j T ω := by
  unfold accumulatedRewardPart matchCount
  simp only [←ENNReal.tsum_mul_left,←Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  apply tsum_congr;intro e
  obtain ⟨i,hi⟩ := h.typ e.1
  obtain ⟨j,hj⟩ := h.typ e.2
  unfold kind at hi hj
  by_cases hc : e.1 < e.2 ∧ π e ω ≠ ⊤ ∧ π e ω ≤ ENNReal.ofReal T
  · simp [hc.1,hc.2.1,hc.2.2,pairReward,typedPair,hi,hj,signed,ite_and]
  · by_cases he : e.1 < e.2
    · have := not_and.mp hc he
      simp [he,this,typedPair,and_assoc]
    simp [he,typedPair]

lemma part_exp (hn : 0 < n) (h : admissible D π) (T : ℝ) (b : Bool) :
    (∫⁻ ω, accumulatedRewardPart D π b T ω ∂seedLaw) =
      ∑ i, ∑ j, signed b (D.reward i j) * M D π i j T := by
  have hm (i j) : Measurable (fun ω => signed b (D.reward i j) * matchCount D π i j T ω) :=
    measurable_const.mul (match_meas h i j T)
  rw [lintegral_congr_ae ((path_ae D hn).mono (fun ω hω => part_split hω π T b)),
    lintegral_finsetSum _ (fun i _ => Finset.measurable_fun_sum _ (fun j _ => hm i j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lintegral_finsetSum _ (fun j _ => hm i j)]
  exact Finset.sum_congr rfl fun j _ => lintegral_const_mul _ (match_meas h i j T)

lemma ereal_real {x : ℝ≥0∞} (hx : x ≠ ⊤) : x.toEReal = (x.toReal : EReal) := by
  rw [←EReal.toReal_coe_ennreal,EReal.coe_toReal
    (mt EReal.coe_ennreal_eq_top_iff.mp hx) (EReal.coe_ennreal_ne_bot _)]

lemma reward_exp (hn : 0 < n) (h : admissible D π) (hT : 0 ≤ T) :
    expectedReward D π T =
      ((∑ i, ∑ j, D.reward i j * expectedMatchCount D π i j T : ℝ) : EReal) := by
  have hf (b : Bool) (i j) : signed b (D.reward i j) * M D π i j T ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (M_finite h hT i j)
  have he (b : Bool) : (∫⁻ ω, accumulatedRewardPart D π b T ω ∂seedLaw).toEReal =
      ((∑ i, ∑ j, max (if b then D.reward i j else -D.reward i j) 0 *
        expectedMatchCount D π i j T : ℝ) : EReal) := by
    rw [part_exp hn h,ereal_real (ENNReal.sum_ne_top.mpr
      fun i _ => ENNReal.sum_ne_top.mpr fun j _ => hf b i j)]
    simp only [ENNReal.toReal_sum (fun i _ => ENNReal.sum_ne_top.mpr fun j _ => hf b i j),
      ENNReal.toReal_sum (fun j _ => hf b _ j), ENNReal.toReal_mul]
    simp [signed, ENNReal.toReal_ofReal',M,expectedMatchCount]
  unfold expectedReward
  rw [he,he,←EReal.coe_sub,←Finset.sum_sub_distrib]
  congr 1;refine Finset.sum_congr rfl fun i _ => ?_
  rw [←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Bool.false_eq_true,↓reduceIte,←sub_mul]
  congr 1; rcases le_total 0 (D.reward i j) with hp|hp
  · simp [max_eq_left hp,max_eq_right (neg_nonpos.mpr hp)]
  simp [max_eq_right hp,max_eq_left (neg_nonneg.mpr hp)]

theorem optimal_le_rb (D : Instance n) (hn : 0 < n) : optimalReward D ≤ rbValue D := by
  apply iSup_le
  rintro ⟨π,h⟩
  refine liminf_le_of_frequently_le ?_
  apply Eventually.frequently
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  refine le_trans ?_ (le_iSup (fun x : {x : Flow n // rbFeasible D x} =>
    (flowReward D x.val : EReal)) ⟨empirical D π T, empirical_feasible h hT⟩)
  dsimp only
  rw [reward_exp hn h hT.le,←EReal.coe_mul,EReal.coe_le_coe_iff]
  apply le_of_eq
  simp only [empirical,flowReward,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

def paid (D : Instance n) (π : MatchingPolicy) (T : ℝ) (ω : RandomSeeds) :=
  ∑ e ∈ edges D π T ω, pairReward D ω e

lemma paid_sum (h : Path D ω) (hf : feasiblePath D π ω) (hT : 0 ≤ T) :
    paid D π T ω = ∑ i, ∑ j, D.reward i j * (matchCount D π i j T ω).toReal := by
  simp only [h.kindEdges_count hf hT, ENNReal.toReal_natCast,kindEdges]
  have e (i j) : D.reward i j * (((edges D π T ω).filter fun e =>
      kind D ω e.1 = some i ∧ kind D ω e.2 = some j).card : ℝ) =
      ∑ e ∈ edges D π T ω, if kind D ω e.1 = some i ∧ kind D ω e.2 = some j
        then D.reward i j else 0 := by rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm]
  simp_rw [e,Finset.sum_comm (s:=Finset.univ) (t:=edges D π T ω)]
  refine Finset.sum_congr rfl fun e _ => ?_
  obtain ⟨i,hi⟩ := h.typ e.1
  obtain ⟨j,hj⟩ := h.typ e.2
  unfold kind at hi hj
  simp [pairReward,kind,hi,hj,ite_and]

lemma paid_ae (hn : 0 < n) (h : admissible D π) (hT : 0 ≤ T) :
    paid D π T =ᵐ[seedLaw] fun ω => ∑ i, ∑ j, D.reward i j * (matchCount D π i j T ω).toReal := by
  filter_upwards [path_ae D hn,h.2.2] with ω hω hf using paid_sum hω hf hT

lemma integr_match (h : admissible D π) (hT : 0 ≤ T) (i j : Fin n) :
    Integrable (fun ω => D.reward i j * (matchCount D π i j T ω).toReal) seedLaw :=
  (integrable_toReal_of_lintegral_ne_top (match_meas h i j T).aemeasurable
    (M_finite h hT i j)).const_mul _

lemma integr_paid (hn : 0 < n) (h : admissible D π) (hT : 0 ≤ T) :
    Integrable (paid D π T) seedLaw :=
  (integrable_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun j _ => integr_match h hT i j).congr (paid_ae hn h hT).symm

lemma reward_paid (hn : 0 < n) (h : admissible D π) (hT : 0 ≤ T) :
    expectedReward D π T = ((∫ ω, paid D π T ω ∂seedLaw : ℝ) : EReal) := by
  rw [reward_exp hn h hT, integral_congr_ae (paid_ae hn h hT),
    integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => integr_match h hT i j)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => integr_match h hT i j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul,integral_toReal (match_meas h i j T).aemeasurable
    (ae_lt_top (match_meas h i j T) (M_finite h hT i j))]
  rfl
end
end DynCore
end
section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical
namespace DynCore
open DynStochMatching.Reward
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1000000
noncomputable section


variable {n : ℕ} {D : Instance n} {ω η : RandomSeeds} {t T : ℝ} {π : MatchingPolicy} {b : Bool}
abbrev Point := ℝ × RandomSeeds

structure Transfer (T : ℝ) (X : RandomSeeds → ℝ) (Y : Point → ℝ) : Prop where
  lhs : Integrable X seedLaw
  rhs : Integrable Y (span T)
  eq : (∫ ω, X ω ∂seedLaw) = ∫ p, Y p ∂span T

def tally (D : Instance n) (T : ℝ) (p : ℕ → RandomSeeds → Prop) [∀ k ω, Decidable (p k ω)]
    (Y : ℕ → RandomSeeds → ℝ) (ω : RandomSeeds) :=
  ∑ k ∈ born D T ω, if p k ω then Y k ω else 0

lemma Transfer.sum {ι : Type} [Fintype ι] {X : ι → RandomSeeds → ℝ} {Y : ι → Point → ℝ}
    (h : ∀ i, Transfer T (X i) (Y i)) :
    Transfer T (fun ω => ∑ i, X i ω) (fun p => ∑ i, Y i p) := by
  constructor
  · exact integrable_finsetSum _ fun i _ => (h i).lhs
  · exact integrable_finsetSum _ fun i _ => (h i).rhs
  rw [integral_finsetSum _ (fun i _ => (h i).lhs),integral_finsetSum _ (fun i _ => (h i).rhs)]
  exact Finset.sum_congr rfl fun i _ => (h i).eq

variable {X X' : RandomSeeds → ℝ} {Y Y' : Point → ℝ}

lemma Transfer.add (h : Transfer T X Y) (h' : Transfer T X' Y') :
    Transfer T (fun ω => X ω + X' ω) (fun p => Y p + Y' p) := by
  refine ⟨h.lhs.add h'.lhs,h.rhs.add h'.rhs,?_⟩
  rw [integral_add h.lhs h'.lhs,integral_add h.rhs h'.rhs,h.eq,h'.eq]

lemma Transfer.sub (h : Transfer T X Y) (h' : Transfer T X' Y') :
    Transfer T (fun ω => X ω - X' ω) (fun p => Y p - Y' p) := by
  refine ⟨h.lhs.sub h'.lhs,h.rhs.sub h'.rhs,?_⟩
  rw [integral_sub h.lhs h'.lhs,integral_sub h.rhs h'.rhs,h.eq,h'.eq]

lemma Transfer.congr (h : Transfer T X Y) (e : X =ᵐ[seedLaw] X') (f : Y =ᵐ[span T] Y') :
    Transfer T X' Y' :=
  ⟨h.lhs.congr e,h.rhs.congr f,by rw [←integral_congr_ae e,h.eq,integral_congr_ae f]⟩

lemma transfer_nn {A : RandomSeeds → ℝ≥0∞} {B : Point → ℝ≥0∞}
    (ma : Measurable A) (mb : Measurable B)
    (hf : (∫⁻ ω, A ω ∂seedLaw) ≠ ⊤)
    (h : (∫⁻ ω, A ω ∂seedLaw) = ∫⁻ p, B p ∂span T) :
    Transfer T (fun ω => (A ω).toReal) (fun p => (B p).toReal) := by
  have hg := h ▸ hf
  refine ⟨integrable_toReal_of_lintegral_ne_top ma.aemeasurable hf,
    integrable_toReal_of_lintegral_ne_top mb.aemeasurable hg,?_⟩
  rw [integral_toReal ma.aemeasurable (ae_lt_top ma hf),
    integral_toReal mb.aemeasurable (ae_lt_top mb hg),h]

lemma predict_signed {F : ℝ → RandomSeeds → ℝ} (hF : Predict D b F) (s : Bool) :
    Predict D b (fun t ω => signed s (F t ω)) := by
  obtain ⟨hm,S,hS,h⟩ := hF
  constructor
  · cases s
    · exact hm.neg.ennreal_ofReal
    · exact hm.ennreal_ofReal
  exact ⟨S,hS,fun t ω η hw he hp => by rw [h t ω η hw he hp]⟩

lemma signed_real (x : ℝ) : (signed true x).toReal - (signed false x).toReal = x := by
  simp [signed,ENNReal.toReal_ofReal']

lemma transfer_signed (hn : 0 < n) (D : Instance n) (T : ℝ)
    (P : ℕ → RandomSeeds → Prop) [∀ k ω, Decidable (P k ω)] (mp : ∀ k, MeasurableSet {ω|P k ω})
    (hp : ∀ ω, Path D ω → ∀ k, P k ω → arr D ω k ≤ T)
    (F : ℕ → RandomSeeds → ℝ) (mf : ∀ k, Measurable (F k))
    (hb : ∃ R, ∀ k ω, |F k ω| ≤ R)
    (B : Bool → Point → ℝ≥0∞) (mb : ∀ s, Measurable (B s))
    (law : ∀ s, (∫⁻ ω, ∑' k, (if P k ω then signed s (F k ω) else 0) ∂seedLaw) =
      ∫⁻ p, B s p ∂span T)
    (he : ∀ᵐ p ∂span T, (B true p).toReal - (B false p).toReal = Y p) :
    Transfer T (tally D T P F) Y := by
  let A (s : Bool) (ω : RandomSeeds) :=
    ∑' k, if P k ω then signed s (F k ω) else 0
  have ma (s) : Measurable (A s) := by
    refine Measurable.ennreal_tsum (fun k => Measurable.ite (mp k) ?_ measurable_const)
    cases s
    · exact (mf k).neg.ennreal_ofReal
    · exact (mf k).ennreal_ofReal
  have eq (s) (ω) (hω : Path D ω) :
      A s ω = ∑ k ∈ born D T ω, if P k ω then signed s (F k ω) else 0 :=
    tsum_eq_sum fun k hk => if_neg fun h => hk (hω.mem_born.mpr (hp ω hω k h))
  obtain ⟨R,hR⟩ := hb
  have tr (s) : Transfer T (fun ω => (A s ω).toReal) (fun p => (B s p).toReal) := by
    refine transfer_nn (ma s) (mb s) ?_ (law s)
    have le : (∫⁻ ω, A s ω ∂seedLaw) ≤ ∫⁻ ω, births D T ω * ENNReal.ofReal R ∂seedLaw := by
      apply lintegral_mono_ae;filter_upwards [path_ae D hn] with ω hω
      rw [eq s ω hω,hω.births_eq,←nsmul_eq_mul,←Finset.sum_const]
      apply Finset.sum_le_sum;intro k _
      split
      · apply ENNReal.ofReal_le_ofReal;split
        · exact (le_abs_self _).trans (hR k ω)
        · exact (neg_le_abs _).trans (hR k ω)
      exact bot_le
    rw [lintegral_mul_const _ (births_meas D T),exp_births D hn] at le
    exact ne_top_of_le_ne_top (by finiteness) le
  refine ((tr true).sub (tr false)).congr ?_ he
  filter_upwards [path_ae D hn] with ω hω
  have hfin (s k) : (if P k ω then signed s (F k ω) else 0) ≠ ⊤ := by
    unfold signed;split <;>simp
  simp only [eq _ ω hω, ENNReal.toReal_sum (fun k _ => hfin true k),
    ENNReal.toReal_sum (fun k _ => hfin false k),←Finset.sum_sub_distrib,tally]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : P k ω <;> simp [h,signed_real]
variable {F : ℝ → RandomSeeds → ℝ}

lemma transfer_birth (T : ℝ) (i : Fin n) (hF : Predict D b F) (hb : ∃ R, ∀ t ω, |F t ω| ≤ R) :
    Transfer T (tally D T (fun k ω => kind D ω k = some i ∧ arr D ω k ≤ T)
      (fun k ω => F (arr D ω k) ω)) (fun p => D.arrivalRate i * F p.1 p.2) := by
  have hn := Nat.zero_lt_of_lt i.isLt
  obtain ⟨R,h⟩ := hb
  refine transfer_signed hn D T _ (fun k => by measurability) (fun _ _ _ hp => hp.2)
    _ (fun k => hF.meas.comp ((arr_meas D k).prodMk measurable_id)) ⟨R,fun _ ω => h _ ω⟩
    (fun s p => ENNReal.ofReal (D.arrivalRate i) * signed s (F p.1 p.2))
      (fun s => measurable_const.mul (predict_signed hF s).meas) ?_ ?_
  · intro s
    exact (span_birth hn (predict_signed hF s) T i).trans (lintegral_const_mul _ (predict_signed hF s).meas).symm
  filter_upwards with p
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (D.positive i).le,
    ←mul_sub,signed_real]

lemma labelRate_nonneg (D : Instance n) (x : Flow n) (i : Fin n) (l : VertexLabel) :
    0 ≤ labelRate D x i l := mul_nonneg (D.positive i).le ENNReal.toReal_nonneg

lemma transfer_label (T : ℝ) (x : Flow n) (i : Fin n) (l : VertexLabel)
    (hF : Predict D true F) (hb : ∃ R, ∀ t ω, |F t ω| ≤ R) :
    Transfer T (tally D T (fun k ω => kind D ω k = some i ∧ agentLabel D x ω k = l ∧ arr D ω k ≤ T)
      (fun k ω => F (arr D ω k) ω)) (fun p => labelRate D x i l * F p.1 p.2) := by
  have hn := Nat.zero_lt_of_lt i.isLt
  obtain ⟨R,h⟩ := hb
  refine transfer_signed hn D T _ (fun k => by measurability) (fun _ _ _ hp => hp.2.2)
    _ (fun k => hF.meas.comp ((arr_meas D k).prodMk measurable_id)) ⟨R,fun _ ω => h _ ω⟩
    (fun s p => ENNReal.ofReal (labelRate D x i l) * signed s (F p.1 p.2))
      (fun s => measurable_const.mul (predict_signed hF s).meas) ?_ ?_
  · intro s
    exact (span_label hn (predict_signed hF s) T i l x).trans (lintegral_const_mul _ (predict_signed hF s).meas).symm
  filter_upwards with p
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (labelRate_nonneg _ _ _ _),
    ←mul_sub,signed_real]

variable {Q : ℕ → ℝ → RandomSeeds → Prop}
def census (Q : ℕ → ℝ → RandomSeeds → Prop) (t : ℝ) (ω : RandomSeeds) : ℝ≥0∞ :=
  ∑' k, if Q k t ω then 1 else 0

lemma census_pred (hQ : ∀ k, Predict D b (fun t ω => if Q k t ω then (1 : ℝ≥0∞) else 0)) :
    Predict D b (census Q) := by
  constructor
  · exact Measurable.ennreal_tsum (fun k => (hQ k).meas)
  choose S hS h using fun k => (hQ k).inv
  exact ⟨{ω | ∀ k, ω ∈ S k},ae_all_iff.mpr hS,fun t ω η hw he hp =>
    tsum_congr fun k => h k t _ _ (hw k) (he k) hp⟩

lemma Predict.mul {F G : ℝ → RandomSeeds → ℝ≥0∞}
    (hF : Predict D b F) (hG : Predict D b G) :
    Predict D b (fun t ω => F t ω * G t ω) := by
  obtain ⟨S,hS,h⟩ := hF.inv
  obtain ⟨U,hU,h'⟩ := hG.inv
  exact ⟨hF.meas.mul hG.meas,S∩U,hS.and hU,fun t ω η hw he hp =>
    congrArg₂ _ (h t ω η hw.1 he.1 hp) (h' t ω η hw.2 he.2 hp)⟩

lemma span_marked (i : Fin n) {G : ℝ → RandomSeeds → ℝ≥0∞} (hg : Predict D b G) (T : ℝ)
    (hQ : ∀ k, Predict D b (fun t ω => if Q k t ω then (1 : ℝ≥0∞) else 0))
    (hz : ∀ k t ω, Q k t ω → kind D ω k = some i ∧ arr D ω k < t ∧ t ≤ dep D ω k) :
    (∫⁻ ω, ∑' k, (if Q k (dep D ω k) ω ∧ dep D ω k ≤ T
        then G (dep D ω k) ω else 0) ∂seedLaw) =
      ENNReal.ofReal (μ D i) * ∫⁻ p, census Q p.1 p.2 * G p.1 p.2 ∂span T := by
  refine Eq.trans ?_ ((death_all i (fun k => (hQ k).mul (hg.restrict T)) ?_).trans ?_)
  · apply lintegral_congr_ae
    filter_upwards [path_ae D (Nat.zero_lt_of_lt i.isLt)] with ω hw
    apply tsum_congr;intro k
    simp [Set.mem_Ioc, (hw.birth k).trans_le (dep_ge D hw.pos k),ite_and,ite_mul];split_ifs <;>simp_all
  · intro k t ω ht
    by_cases e : Q k t ω
    · exact hz k t ω e
    simp [e] at ht
  rw [←span_apply ((census_pred hQ).mul hg).meas T]
  congr 1;apply lintegral_congr;intro t;apply lintegral_congr;intro ω
  by_cases ht : t ∈ Set.Ioc 0 T
  · simp only [if_pos ht,census,←ENNReal.tsum_mul_right]
  simp [ht]

lemma transfer_death (T : ℝ) (i : Fin n) (hF : Predict D b F) (hb : ∃ R, ∀ t ω, |F t ω| ≤ R)
    (hQ : ∀ k, Predict D b (fun t ω => if Q k t ω then (1 : ℝ≥0∞) else 0))
    (hz : ∀ k t ω, Q k t ω → kind D ω k = some i ∧ arr D ω k < t ∧ t ≤ dep D ω k) :
    Transfer T (tally D T (fun k ω => Q k (dep D ω k) ω ∧ dep D ω k ≤ T)
      (fun k ω => F (dep D ω k) ω))
      (fun p => μ D i * (census Q p.1 p.2).toReal * F p.1 p.2) := by
  have hn := Nat.zero_lt_of_lt i.isLt
  have mp (k : ℕ) : MeasurableSet {ω | Q k (dep D ω k) ω} := by
    have e : {ω | Q k (dep D ω k) ω} =
        {ω | (if Q k (dep D ω k) ω then (1:ℝ≥0∞) else 0) = 1} := by ext;simp
    rw [e]
    exact measurableSet_eq_fun ((hQ k).meas.comp ((dep_meas D k).prodMk measurable_id))
      measurable_const
  obtain ⟨R,h⟩ := hb
  refine transfer_signed hn D T (fun k ω => Q k (dep D ω k) ω ∧ dep D ω k ≤ T) (fun k => (mp k).inter
    (measurableSet_le (dep_meas D k) measurable_const))
    (fun ω hw k hp => (dep_ge D hw.pos k).trans hp.2)
    _ (fun k => hF.meas.comp ((dep_meas D k).prodMk measurable_id)) ⟨R,fun _ ω => h _ ω⟩
    (fun s p => ENNReal.ofReal (μ D i) * (census Q p.1 p.2 * signed s (F p.1 p.2)))
      (fun s => measurable_const.mul ((census_pred hQ).mul (predict_signed hF s)).meas) ?_ ?_
  · intro s
    exact (span_marked i (predict_signed hF s) T hQ hz).trans
      (lintegral_const_mul _ ((census_pred hQ).mul (predict_signed hF s)).meas).symm
  filter_upwards with p
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (μ_nonneg D i),←mul_sub,signed_real,
    mul_assoc]

def survival (D : Instance n) (i : Fin n) (T : ℝ) (ω : RandomSeeds) : ℝ≥0∞ :=
  ∑' k, if kind D ω k = some i ∧ arr D ω k ≤ T ∧ T < dep D ω k then 1 else 0

lemma survival_meas (D : Instance n) (i : Fin n) (T : ℝ) : Measurable (survival D i T) :=
  Measurable.ennreal_tsum fun k => Measurable.ite (by measurability) measurable_const measurable_const

lemma surv_one (D : Instance n) (i : Fin n) (T : ℝ) (k : ℕ) (hm : 0 < μ D i) :
    (∫⁻ ω, (if kind D ω k = some i ∧ arr D ω k ≤ T ∧ T < dep D ω k then (1:ℝ≥0∞) else 0) ∂seedLaw) =
    (∫⁻ ω, (if kind D ω k = some i ∧ arr D ω k ≤ T
        then ENNReal.ofReal (Real.exp (-(μ D i * (T-arr D ω k)))) else 0) ∂seedLaw) := by
  have hg : Measurable (fun ω => if kind D ω k = some i ∧ arr D ω k ≤ T ∧ T < dep D ω k
      then (1:ℝ≥0∞) else 0) := Measurable.ite (by measurability) measurable_const measurable_const
  rw [refresh (k,2) hg]
  apply lintegral_congr;intro ω
  simp only [kind_set D ω (k:=k) (b:=2) _ (.inl (by decide)),
    arr_set D ω (k:=k) (b:=2) _ (.inl (by decide))]
  by_cases hi : kind D ω k = some i
  · by_cases ht : arr D ω k ≤ T
    · have e (u : ℝ) : T < dep D (setAt (k,2) ω u) k ↔ μ D i * (T-arr D ω k) < u := by
        rw [dep_eq ((kind_set D ω u (.inl (by decide))).trans hi),
          arr_set D ω u (.inl (by decide)),show setAt (k,2) ω u (k,2) = u by simp [setAt],
          ←sub_lt_iff_lt_add',lt_div_iff₀ hm,mul_comm]
      simp only [hi,ht,true_and,e,if_true]
      rw [←tail (mul_nonneg hm.le (sub_nonneg.mpr ht)),measureReal_def,ENNReal.ofReal_toReal
        (measure_ne_top _ _)]
      let s := Set.Ioi (μ D i * (T - arr D ω k))
      change (∫⁻ u, s.indicator (fun _ => (1:ℝ≥0∞)) u ∂unitLaw) = unitLaw s
      rw [lintegral_indicator measurableSet_Ioi,setLIntegral_const,one_mul]
    simp [ht]
  simp [hi]

lemma surv_time {r : ℝ} (hr : 0 < r) (T : ℝ) :
    (∫⁻ p, ENNReal.ofReal (Real.exp (-(r * (T-p.1)))) ∂span T) ≤ ENNReal.ofReal (1/r) := by
  rw [span,lintegral_prod _ (Measurable.aemeasurable (by fun_prop))]
  simp only [lintegral_const,measure_univ,mul_one]
  refine le_trans (lintegral_mono' (Measure.restrict_mono (s:=Set.Ioc 0 T) (s':=Set.Iic T)
    (fun _ h => h.2) le_rfl) le_rfl) ?_
  have e : (fun x => Real.exp (-(r * (T-x)))) =
      (fun x => Real.exp (r*x) / Real.exp (r*T)) := by
    funext x;rw [←Real.exp_sub];congr 1;ring
  simp_rw [show ∀ x, Real.exp (-(r * (T-x))) =
    Real.exp (r*x) / Real.exp (r*T) from congrFun e]
  rw [←ofReal_integral_eq_lintegral_ofReal
    ((integrableOn_exp_mul_Iic hr T).div_const _) (Eventually.of_forall fun x => by
      show 0 ≤ _; positivity),integral_div,integral_exp_mul_Iic hr T]
  apply ENNReal.ofReal_le_ofReal;apply le_of_eq;field_simp

lemma surv_bound (D : Instance n) (i : Fin n) (T : ℝ) :
    (∫⁻ ω, survival D i T ω ∂seedLaw) ≤ ENNReal.ofReal (D.arrivalRate i * (1 / μ D i)) := by
  by_cases hm : 0 < μ D i
  case neg =>
    have h (ω : RandomSeeds) (k : ℕ) : ¬(kind D ω k = some i ∧ arr D ω k ≤ T ∧ T < dep D ω k) :=
      fun e => (dep_dichotomy e.1).elim (fun he => e.2.2.not_ge (he.le.trans e.2.1)) hm
    simp [survival,h]
  let F (t : ℝ) (_ : RandomSeeds) := ENNReal.ofReal (Real.exp (-(μ D i * (T-t))))
  have hF : Predict D false F :=
    ⟨by unfold Function.uncurry F;fun_prop,Set.univ,Eventually.of_forall (fun _ => trivial),
      by intros;rfl⟩
  unfold survival
  rw [lintegral_tsum (f:=fun k ω => if kind D ω k = some i ∧ arr D ω k ≤ T ∧ T < dep D ω k
    then (1:ℝ≥0∞) else 0) (fun k => (Measurable.ite (by measurability)
      measurable_const measurable_const).aemeasurable)]
  refine le_of_eq_of_le (tsum_congr (fun k => surv_one D i T k hm)) ?_
  refine le_of_eq_of_le (lintegral_tsum (f:=fun k ω => if kind D ω k = some i ∧ arr D ω k ≤ T
      then F (arr D ω k) ω else 0) (fun k => (Measurable.ite (by measurability)
      (hF.at_arr k) measurable_const).aemeasurable)).symm ?_
  rw [span_birth (Nat.zero_lt_of_lt i.isLt) hF,ENNReal.ofReal_mul (D.positive i).le]
  exact mul_le_mul_right (surv_time hm T) _

lemma Predict.comp {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    [Countable α] [MeasurableSingletonClass α] {G : ℝ → RandomSeeds → α}
    (h : Predict D b G) (g : α → β) : Predict D b (fun t ω => g (G t ω)) := by
  obtain ⟨S,hS,hp⟩ := h.inv
  exact ⟨(measurable_of_countable g).comp h.meas, S,hS,fun t ω η hw he h' =>
    congrArg g (hp t ω η hw he h')⟩

def dplus (B : Bellman D) (i : Fin n) (s : State n) := B.V (incr s i) - B.V s
def dminus (B : Bellman D) (i : Fin n) (s : State n) := B.V (decr s i) - B.V s

lemma incr_decr {α : Type} [DecidableEq α] {s : α → ℕ} {i : α} (h : 0 < s i) :
    incr (decr s i) i = s := by
  funext j; by_cases e : j=i
  · subst j; simp [incr,decr,Nat.sub_add_cancel h]
  simp [incr,decr,e]

lemma decr_zero {α : Type} [DecidableEq α] {s : α → ℕ} {i : α} (h : s i = 0) :
    decr s i = s := by
  unfold decr; rw [show s i - 1 = s i by omega,Function.update_eq_self]

lemma dplus_bound (B : Bellman D) (i : Fin n) (s : State n) :
    |dplus B i s| ≤ B.R := by
  rw [dplus,abs_of_nonneg (sub_nonneg.mpr (B.lip s i).1)]
  linarith [(B.lip s i).2]

lemma dminus_bound (B : Bellman D) (i : Fin n) (s : State n) :
    |dminus B i s| ≤ B.R := by
  by_cases e : s i = 0
  · rw [dminus,decr_zero e,sub_self,abs_zero];exact B.nonneg
  have h := dplus_bound B i (decr s i)
  rwa [dplus,incr_decr (Nat.pos_of_ne_zero e),abs_sub_comm] at h

def shock (π : MatchingPolicy) (B : Bellman D) (T : ℝ) (ω : RandomSeeds) :=
  (∑ i, tally D T (fun k ω => kind D ω k = some i ∧ arr D ω k ≤ T)
    (fun k ω => dplus B i (pop D π (arr D ω k) ω)) ω)
  + ∑ i, tally D T (fun k ω => Live D π i (dep D ω k) ω k ∧ dep D ω k ≤ T)
    (fun k ω => dminus B i (pop D π (dep D ω k) ω)) ω

lemma gen_transfer (h : admissible D π) (B : Bellman D) (T : ℝ) :
    Transfer T (shock π B T) (fun p => gen D B.V (pop D π p.1 p.2)) := by
  apply Transfer.add
  · exact Transfer.sum fun i => transfer_birth T i ((pop_predict h (adapt h)).comp (dplus B i))
      ⟨B.R,fun t ω => dplus_bound B i _⟩
  apply Transfer.sum;intro i
  let Q := fun k t ω => Live D π i t ω k
  have hq (k) : Predict D false (fun t ω => if Q k t ω then (1:ℝ≥0∞) else 0) :=
    (Predict.const D false 1).live h (adapt h) i k
  refine (transfer_death (Q:=Q) T i ((pop_predict h (adapt h)).comp (dminus B i))
    ⟨B.R,fun t ω => dminus_bound B i _⟩ hq (fun _ _ _ ha => ⟨ha.1,ha.2.1,ha.2.2.1⟩)).congr
    EventuallyEq.rfl ?_
  have hn := Nat.zero_lt_of_lt i.isLt
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (path_ae D hn)] with p hp
  change Path D p.2 at hp
  change μ D i * (liveCount D π i p.1 p.2).toReal * _ = _
  rw [hp.live_count,hp.pop_eq,ENNReal.toReal_natCast];rfl
end
end DynCore
end
section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical
namespace DynCore
open DynStochMatching.Reward
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1000000
noncomputable section

variable {n : ℕ} {D : Instance n} {ω : RandomSeeds} {s t T : ℝ} {π : MatchingPolicy}

def history (D : Instance n) (π : MatchingPolicy) (ω : RandomSeeds) (T : ℝ) : Finset ℝ :=
  (born D T ω).image (arr D ω) ∪
    (((born D T ω).filter fun k => dep D ω k ≤ T).image (dep D ω)) ∪
    ((edges D π T ω).image fun e => (π e ω).toReal)

def action (π : MatchingPolicy) (ω : RandomSeeds) (t : ℝ) : Prop :=
  ∃ e, π e ω = ENNReal.ofReal t

def livePool (D : Instance n) (π : MatchingPolicy) (ω : RandomSeeds) (t : ℝ) :=
  (born D t ω).filter fun k =>
    arr D ω k < t ∧ t ≤ dep D ω k ∧ Fresh π ω t k

def nowPool (D : Instance n) (π : MatchingPolicy) (ω : RandomSeeds) (t : ℝ) :=
  (born D t ω).filter fun k => present D ω t k ∧ Fresh π ω t k

def postPool (D : Instance n) (π : MatchingPolicy) (ω : RandomSeeds) (t : ℝ) :=
  (born D t ω).filter fun k => t < dep D ω k ∧ unmatchedAt π ω k t

def role {α : Type} (p : ℕ → α → Prop) (s : Finset ℕ) (i : α) :=
  (s.filter fun k => p k i).card

def types (D : Instance n) (ω : RandomSeeds) (k : ℕ) (i : Fin n) :=
  kind D ω k = some i

lemma Path.livePool (h : Path D ω) (π : MatchingPolicy) (t : ℝ) (k : ℕ) :
    k ∈ livePool D π ω t ↔ arr D ω k < t ∧ t ≤ dep D ω k ∧ Fresh π ω t k :=
  Finset.mem_filter.trans (and_iff_right_of_imp fun e => h.mem_born.mpr e.1.le)

lemma Path.postPool (h : Path D ω) (π : MatchingPolicy) (t : ℝ) (k : ℕ) :
    k ∈ postPool D π ω t ↔ arr D ω k ≤ t ∧ t < dep D ω k ∧ unmatchedAt π ω k t :=
  Finset.mem_filter.trans (and_congr_left fun _ => h.mem_born)

lemma Path.nowPool (h : Path D ω) (π : MatchingPolicy) (t : ℝ) (k : ℕ) :
    k ∈ nowPool D π ω t ↔ present D ω t k ∧ Fresh π ω t k :=
  Finset.mem_filter.trans (and_iff_right_of_imp fun e => h.mem_born.mpr e.1.2.1)

lemma Path.pop_role (h : Path D ω) (π : MatchingPolicy) (t : ℝ) :
    pop D π t ω = role (types D ω) (DynCore.livePool D π ω t) := by
  funext i;rw [h.pop_eq]
  unfold role;congr 1
  ext k;rw [live_mem h,Finset.mem_filter,h.livePool]
  unfold Live types;tauto

lemma post_role (D : Instance n) (π : MatchingPolicy) (ω : RandomSeeds) (t : ℝ) :
    postNow D π ω t = role (types D ω) (postPool D π ω t) := by
  funext i;unfold postNow role;congr 1
  ext k; rw [Finset.mem_filter,Finset.mem_filter];unfold types postPool born;rw [Finset.mem_filter];tauto

lemma no_action_before (h : Path D ω) (hf : feasiblePath D π ω)
    {e : Edge} (he : π e ω ≠ ⊤) :
    0 < (π e ω).toReal :=
  (h.birth _).trans_le (hf.1 e he).2.1.2.1

lemma hist_mem (h : Path D ω) (hf : feasiblePath D π ω) (hT : 0 ≤ T) :
    t ∈ history D π ω T ↔ 0 < t ∧ t ≤ T ∧ (event D ω t ∨ action π ω t) := by
  unfold history
  simp only [Finset.mem_union,Finset.mem_image,Finset.mem_filter]
  constructor
  · rintro ((⟨k,hk,rfl⟩|⟨k,⟨_,hk⟩,rfl⟩)|⟨e,he,rfl⟩)
    · exact ⟨h.birth _,h.mem_born.mp hk,.inl (.inl ⟨k,rfl⟩)⟩
    · exact ⟨(h.birth k).trans_le (dep_ge D h.pos k),hk,.inl (.inr ⟨k,rfl⟩)⟩
    · exact ⟨no_action_before h hf (edge_finite he),
        (ENNReal.toReal_mono ENNReal.ofReal_ne_top ((h.edges_iff hf hT e).mp he)).trans
          (ENNReal.toReal_ofReal hT).le,
        .inr ⟨e,(ENNReal.ofReal_toReal (edge_finite he)).symm⟩⟩
  rintro ⟨ht,hT',((⟨k,rfl⟩|⟨k,rfl⟩)|⟨e,he⟩)⟩
  · exact .inl (.inl ⟨k,h.mem_born.mpr hT',rfl⟩)
  · exact .inl (.inr ⟨k,⟨h.mem_born.mpr ((dep_ge D h.pos k).trans hT'),hT'⟩,rfl⟩)
  exact .inr ⟨e,(h.edges_iff hf hT _).mpr (he.le.trans (ENNReal.ofReal_le_ofReal hT')),
    by rw [he,ENNReal.toReal_ofReal ht.le]⟩

def poolAt (D : Instance n) (π : MatchingPolicy) (ω : RandomSeeds) (S : Finset ℝ) :=
  (S.filter fun _ => True).biUnion fun t =>
    (born D t ω).filter fun k =>
      arr D ω k = t ∧ dep D ω k ∉ S ∧
      ∀ e, e.1 = k ∨ e.2 = k → π e ω ≠ ⊤ → (π e ω).toReal ∉ S

lemma mem_pool (h : Path D ω) (π : MatchingPolicy) (S : Finset ℝ) (k : ℕ) :
    k ∈ poolAt D π ω S ↔ arr D ω k ∈ S ∧ dep D ω k ∉ S ∧
      ∀ e, e.1 = k ∨ e.2 = k → π e ω ≠ ⊤ → (π e ω).toReal ∉ S := by
  simp only [poolAt,Finset.mem_biUnion,Finset.mem_filter,and_true,h.mem_born]
  constructor
  · rintro ⟨_,h1,_,rfl,h2⟩;exact ⟨h1,h2⟩
  intro e;exact ⟨_,e.1,le_rfl,rfl,e.2⟩

lemma pool_post (h : Path D ω) (hf : feasiblePath D π ω) (hT : 0 ≤ T) :
    poolAt D π ω (history D π ω T) = postPool D π ω T := by
  ext k
  have h1 : event D ω (arr D ω k) := .inl ⟨k,rfl⟩
  have h2 : event D ω (dep D ω k) := .inr ⟨k,rfl⟩
  rw [mem_pool h,h.postPool,hist_mem h hf hT,hist_mem h hf hT]
  simp only [h.birth,true_and,h1,h2,true_or,(h.birth k).trans_le (dep_ge D h.pos k),and_true,not_le]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro he e hk
    by_cases ha : π e ω = ⊤
    · exact .inl ha
    right
    by_contra! hlt
    exact he e hk ha ((hist_mem h hf hT).mpr ⟨no_action_before h hf ha,
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlt).trans (ENNReal.toReal_ofReal hT).le,
      .inr ⟨e,(ENNReal.ofReal_toReal ha).symm⟩⟩)
  intro he e hk ha hm
  have hh := ((hist_mem h hf hT).mp hm).2.1
  exact ((he e hk).resolve_left ha).not_ge ((ENNReal.ofReal_toReal ha).symm.le.trans
    (ENNReal.ofReal_le_ofReal hh))

lemma pool_live (h : Path D ω) (hf : feasiblePath D π ω) (hT : 0 ≤ T) (ht : t ≤ T) :
    poolAt D π ω ((history D π ω T).filter (· < t)) = livePool D π ω t := by
  ext k
  rw [mem_pool h,h.livePool,Finset.mem_filter, Finset.mem_filter]
  have ha : arr D ω k < t → arr D ω k ∈ history D π ω T :=
    fun he => (hist_mem h hf hT).mpr ⟨h.birth _,he.le.trans ht,.inl (.inl ⟨k,rfl⟩)⟩
  have hb : dep D ω k < t → dep D ω k ∈ history D π ω T :=
    fun he => (hist_mem h hf hT).mpr ⟨(h.birth k).trans_le (dep_ge D h.pos k),
      he.le.trans ht,.inl (.inr ⟨k,rfl⟩)⟩
  rw [and_iff_right_of_imp ha,and_iff_right_of_imp hb,not_lt]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro e f hk he
    have hm : π f ω ≠ ⊤ := (lt_of_lt_of_le he le_top).ne
    have hf' := (earlier_real hm).mp he
    exact e f hk hm (Finset.mem_filter.mpr ⟨(hist_mem h hf hT).mpr ⟨no_action_before h hf hm,
      hf'.le.trans ht,.inr ⟨f,(ENNReal.ofReal_toReal hm).symm⟩⟩,hf'⟩)
  intro he e hk ha hm
  exact he e hk ((earlier_real ha).mpr (Finset.mem_filter.mp hm).2)

lemma sum_telescope (S : Finset ℝ) (f : Finset ℝ → ℝ) :
    (∑ t ∈ S, (f (S.filter (· ≤ t)) - f (S.filter (· < t)))) = f S - f ∅ := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a S ha ih =>
    have hn : a ∉ S := fun h => (ha a h).false
    have e1 : (insert a S).filter (· ≤ a) = insert a S := by
      ext k;simp;intro h;exact h.elim Eq.le fun h' => (ha _ h').le
    have e2 : (insert a S).filter (· < a) = S := by
      ext k;simp;constructor
      · rintro ⟨h,h'⟩;exact h.resolve_left h'.ne
      · exact fun h => ⟨.inr h,ha _ h⟩
    rw [Finset.sum_insert hn,e1,e2]
    refine Eq.trans (congrArg (fun x => f (insert a S) - f S + x) ?_) (show
      f (insert a S) - f S + (f S - f ∅) = _ by ring)
    refine Eq.trans (Finset.sum_congr rfl ?_) ih
    intro t ht
    simp [Finset.filter_insert,(ha t ht).not_ge,(ha t ht).not_gt]

lemma telescope (h : Path D ω) (hf : feasiblePath D π ω) (hT : 0 ≤ T)
    (f : Finset ℕ → ℝ) :
    (∑ t ∈ history D π ω T, (f (postPool D π ω t) - f (livePool D π ω t))) =
      f (postPool D π ω T) - f ∅ := by
  have e (t : ℝ) (ht : t ∈ history D π ω T) :
      (history D π ω T).filter (· ≤ t) = history D π ω t := by
    obtain ⟨h1,h2,_⟩ := (hist_mem h hf hT).mp ht
    ext u;rw [Finset.mem_filter,hist_mem h hf hT,hist_mem h hf h1.le]
    exact ⟨fun e => ⟨e.1.1,e.2,e.1.2.2⟩,fun e =>
      ⟨⟨e.1,e.2.1.trans h2,e.2.2⟩,e.2.1⟩⟩
  have ht := sum_telescope (history D π ω T) (fun S => f (poolAt D π ω S))
  rw [pool_post h hf hT,show poolAt D π ω ∅ = ∅ by simp [poolAt]] at ht
  refine Eq.trans (Finset.sum_congr rfl ?_) ht
  intro t hm
  obtain ⟨h1,h2,_⟩ := (hist_mem h hf hT).mp hm
  rw [e t hm,pool_post h hf h1.le,pool_live h hf hT h2]

lemma history_prev (h : Path D ω) (hf : feasiblePath D π ω) (ht : 0 < t) :
    livePool D π ω t = ∅ ∨
      ∃ s, 0 < s ∧ (event D ω s ∨ action π ω s) ∧ livePool D π ω t = postPool D π ω s := by
  let S := (history D π ω t).filter (· < t)
  rw [←pool_live h hf ht.le le_rfl]
  by_cases hs : S.Nonempty
  · let s := S.max' hs
    have hmem : s ∈ S := Finset.max'_mem S hs
    obtain ⟨h1,h2,h3⟩ := (hist_mem h hf ht.le).mp (Finset.mem_filter.mp hmem).1
    have e : S = history D π ω s := by
      ext u;constructor
      · intro hu;have hu' := (hist_mem h hf ht.le).mp (Finset.mem_filter.mp hu).1
        exact (hist_mem h hf h1.le).mpr ⟨hu'.1,Finset.le_max' _ _ hu,hu'.2.2⟩
      intro hu; obtain ⟨hu1,hu2,hu3⟩ := (hist_mem h hf h1.le).mp hu
      exact Finset.mem_filter.mpr ⟨(hist_mem h hf ht.le).mpr ⟨hu1,hu2.trans h2,hu3⟩,
        hu2.trans_lt (Finset.mem_filter.mp hmem).2⟩
    exact .inr ⟨s,h1,h3,(congrArg (poolAt D π ω) e).trans (pool_post h hf h1.le)⟩
  left;change poolAt D π ω S = ∅
  rw [Finset.not_nonempty_iff_eq_empty.mp hs];simp [poolAt]

lemma pool_miss (h : Path D ω) (π : MatchingPolicy) (k : ℕ) :
    k ∉ livePool D π ω (arr D ω k) := by simp [h.livePool]

lemma arrival_fresh (h : Path D ω) (hf : feasiblePath D π ω) (k : ℕ) :
    Fresh π ω (arr D ω k) k := by
  intro e he hl
  have hn := (lt_of_lt_of_le hl le_top).ne
  have hm := (hf.1 e hn).2
  have he' := (earlier_real hn).mp hl
  rcases he with rfl|rfl
  · exact he'.not_ge hm.1.2.1
  exact he'.not_ge hm.2.2.1

lemma arrival_present (h : Path D ω) (k : ℕ) :
    present D ω (arr D ω k) k := by
  obtain ⟨i,hi⟩ := h.typ k
  refine ⟨(h.birth k).le,le_rfl,i,hi,?_⟩
  rw [show departureTime _ _ _ = _ from dep_eq hi]
  cases e : D.lifetime i with
  | immediate => exact .inr ⟨rfl,rfl⟩
  | exponential r hr =>
    left;exact lt_add_of_pos_right _ (by simpa [μ,e,finiteDeathRate] using div_pos (h.pos (k,2)) hr)

lemma pool_unaffected (h : Path D ω) (π : MatchingPolicy) {k : ℕ} (ha : arr D ω k ≠ t)
    (hd : dep D ω k ≠ t) : k ∈ nowPool D π ω t ↔ k ∈ livePool D π ω t := by
  rw [h.nowPool,h.livePool]
  constructor
  · rintro ⟨⟨_,he,i,hi,h'⟩,hf⟩
    exact ⟨he.lt_of_ne ha,((h').resolve_right (fun hh => ha hh.2.symm)).le,hf⟩
  rintro ⟨he,h',hf⟩;obtain ⟨i,hi⟩ := h.typ k
  exact ⟨⟨(h.birth k).le.trans he.le,he.le,i,hi,.inl (h'.lt_of_ne hd.symm)⟩,hf⟩

lemma pool_birth (h : Path D ω) (hf : feasiblePath D π ω) (k : ℕ) :
    nowPool D π ω (arr D ω k) = insert k (livePool D π ω (arr D ω k)) := by
  ext m;rw [Finset.mem_insert]
  by_cases e : m=k
  · subst m;exact iff_of_true ((h.nowPool _ _ _).mpr
      ⟨arrival_present h k,arrival_fresh h hf k⟩) (.inl rfl)
  rw [or_iff_right e];exact pool_unaffected h π (h.strict.injective.ne e) (h.dep_arr m k e)

lemma pool_depart (h : Path D ω) (π : MatchingPolicy) {k : ℕ}
    (he : arr D ω k < dep D ω k) :
    nowPool D π ω (dep D ω k) = (livePool D π ω (dep D ω k)).erase k := by
  ext m;rw [Finset.mem_erase]
  by_cases e : m=k
  · subst m
    rw [h.nowPool];apply iff_of_false _ (fun hm => hm.1 rfl)
    rintro ⟨⟨_,_,i,hi,hp⟩,_⟩
    exact hp.elim (lt_irrefl _) (fun e => he.ne e.2.symm)
  rw [and_iff_right e]
  exact pool_unaffected h π (h.dep_arr k m (Ne.symm e)).symm (h.dep_dep m k e)

lemma pool_none (h : Path D ω) (π : MatchingPolicy) (he : ¬event D ω t) :
    nowPool D π ω t = livePool D π ω t := by
  ext k;exact pool_unaffected h π (fun ha => he (.inl ⟨k,ha⟩)) (fun hd => he (.inr ⟨k,hd⟩))

variable {α : Type} [DecidableEq α] {p : ℕ → α → Prop}
lemma role_insert {k : ℕ} {S : Finset ℕ} (hk : k ∉ S)
    {i : α} (hi : ∀ j, p k j ↔ j=i) : role p (insert k S) = incr (role p S) i := by
  funext j
  by_cases e : j=i
  · subst j;simp [role,incr,Finset.filter_insert,hi,hk]
  simp [role,incr,Finset.filter_insert,hi,e]
lemma role_erase {k : ℕ} {S : Finset ℕ} (hk : k ∈ S)
    {i : α} (hi : ∀ j, p k j ↔ j=i) : role p (S.erase k) = decr (role p S) i := by
  have he := role_insert (Finset.notMem_erase k S) hi
  rw [Finset.insert_erase hk] at he
  rw [he];simp [decr,incr,Function.update_idem]

def pulse (D : Instance n) (ω : RandomSeeds) (T : ℝ) (K : ℕ → ℝ) (Y : ℕ → ℝ) (t : ℝ) :=
  ∑ k ∈ born D T ω, if K k = t then Y k else 0

lemma pulse_none (D : Instance n) (ω : RandomSeeds) {K : ℕ → ℝ} (Y : ℕ → ℝ) (T : ℝ)
    (he : ¬∃ k, K k = t) : pulse D ω T K Y t = 0 := by
  exact Finset.sum_eq_zero fun k _ => if_neg fun h => he ⟨k,h⟩

lemma pulse_one {K : ℕ → ℝ} (hk : Function.Injective K) (Y : ℕ → ℝ)
    {k : ℕ} (hb : k ∈ born D T ω) : pulse D ω T K Y (K k) = Y k := by
  unfold pulse;rw [Finset.sum_eq_single_of_mem k hb,if_pos rfl]
  intro m _ hm;exact if_neg (hk.ne hm)

lemma pulse_dep (h : Path D ω) (Y : ℕ → ℝ) {k : ℕ} (hk : dep D ω k ≤ T) :
    pulse D ω T (dep D ω) Y (dep D ω k) = Y k :=
  pulse_one (fun j m he => by_contra fun e => h.dep_dep j m e he) Y
    (h.mem_born.mpr ((dep_ge D h.pos k).trans hk))

lemma pulse_sum (h : Path D ω) (hf : feasiblePath D π ω) (hT : 0 ≤ T)
    (K : ℕ → ℝ) (hk : ∀ k, 0 < K k ∧ event D ω (K k)) (Y : ℕ → ℝ) :
    (∑ t ∈ history D π ω T, pulse D ω T K Y t) =
    ∑ k ∈ born D T ω, if K k ≤ T then Y k else 0 := by
  unfold pulse;rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro k _
  have e : K k ∈ history D π ω T ↔ K k ≤ T := by
    rw [hist_mem h hf hT];simp [(hk k).1,(hk k).2]
  simp [e]

lemma act_iff (h : Path D ω) (hf : feasiblePath D π ω) (ht : 0 ≤ t) (e : Edge) :
    e ∈ actNow D π ω t ↔ π e ω = ENNReal.ofReal t := by
  exact Finset.mem_filter.trans (and_iff_right_of_imp fun he =>
    (Finset.mem_filter.mp ((h.edges_iff hf ht e).mpr he.le)).1)

lemma paid_split (h : Path D ω) (hf : feasiblePath D π ω) (hT : 0 ≤ T) :
    paid D π T ω = ∑ t ∈ history D π ω T, ∑ e ∈ actNow D π ω t, pairReward D ω e := by
  have e (t) (ht : t ∈ history D π ω T) :
      actNow D π ω t = (edges D π T ω).filter (fun e => (π e ω).toReal = t) := by
    obtain ⟨h1,h2,_⟩ := (hist_mem h hf hT).mp ht
    ext e;rw [act_iff h hf h1.le,Finset.mem_filter]
    exact ⟨fun he => ⟨(h.edges_iff hf hT e).mpr (he.le.trans (ENNReal.ofReal_le_ofReal h2)),
        by rw [he,ENNReal.toReal_ofReal h1.le]⟩,fun he =>
          he.2 ▸ (ENNReal.ofReal_toReal (edge_finite he.1)).symm⟩
  refine Eq.trans ?_ (Finset.sum_congr rfl (fun t ht => congrArg (fun S =>
    ∑ e ∈ S, pairReward D ω e) (e t ht))).symm
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e he => ?_
  simp [show (π e ω).toReal ∈ history D π ω T by
    unfold history;exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ he)]
end
end DynCore
end
section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical
namespace DynCore
open DynStochMatching.Reward
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1000000
noncomputable section

variable {n : ℕ} {D : Instance n} {ω : RandomSeeds} {s t T : ℝ} {π : MatchingPolicy}

lemma available_eq (D : Instance n) (π : MatchingPolicy) (ω : RandomSeeds) (t : ℝ) :
    (availableBefore D π ω t).toFinset = nowPool D π ω t := by
  ext k;simp [availableBefore,nowPool,born,Fresh,Earlier]

lemma counts_list (K : ℕ → Option (Fin n)) (l : List ℕ) (hl : l.Nodup) (i : Fin n) :
    (l.filterMap K).count i = Fire.counts K l.toFinset i := by
  induction l with
  | nil => simp [Fire.counts]
  | cons k l ih =>
    obtain ⟨hk,hl'⟩ := List.nodup_cons.mp hl
    specialize ih hl'
    unfold Fire.counts at *
    cases e : K k with
    | none => simp [List.filterMap_cons,e,Finset.filter_insert,ih]
    | some j =>
      by_cases eq : j=i
      · subst i;simp [List.filterMap_cons,e,Finset.filter_insert,ih,hk]
      simp [List.filterMap_cons,e,Finset.filter_insert,ih,eq]

lemma pre_eq (D : Instance n) (π : MatchingPolicy) (ω : RandomSeeds) (t : ℝ) :
    preNow D π ω t = Fire.counts (kind D ω) (availableBefore D π ω t).toFinset :=
  funext fun i => counts_list _ _ (List.nodup_range.filter _) i

lemma pre_role (D : Instance n) (π : MatchingPolicy) (ω : RandomSeeds) (t : ℝ) :
    preNow D π ω t = role (types D ω) (nowPool D π ω t) := by
  rw [pre_eq,available_eq];funext i;unfold role Fire.counts;congr 1
  ext k;rw [Finset.mem_filter,Finset.mem_filter];rfl

lemma plays {A : Finset ℕ} (h : Path D ω) {E : Fire.Pairs}
    (hv : ∀ e ∈ E, e.1 ∈ A ∧ e.2 ∈ A ∧ e.1 < e.2)
    (hd : ∀ e ∈ E, ∀ f ∈ E, sharesAgent e f → e=f) :
    ∃ b, Fire.Play D (kind D ω) A E b := by
  induction E using Finset.induction_on generalizing A with
  | empty =>
    exact ⟨0,by constructor <;> simp [Fire.left,show Fire.free ∅ = fun _ => True by ext;simp [Fire.free]]⟩
  | @insert e E he ih =>
    rcases e with ⟨u,v⟩
    obtain ⟨hu,hv',hlt⟩ := hv (u,v) (Finset.mem_insert_self _ _)
    obtain ⟨i,hi⟩ := h.typ u
    obtain ⟨j,hj⟩ := h.typ v
    have ht : v ∈ A.erase u := Finset.mem_erase.mpr ⟨hlt.ne',hv'⟩
    have hb : ∀ e ∈ E, e.1 ∈ (A.erase u).erase v ∧ e.2 ∈ (A.erase u).erase v ∧ e.1 < e.2 := by
      intro e he'
      have hvalid := hv e (Finset.mem_insert_of_mem he')
      have hn : ¬ sharesAgent e (u,v) := fun sh =>
        he ((hd e (Finset.mem_insert_of_mem he') _ (Finset.mem_insert_self _ _) sh) ▸ he')
      simp only [sharesAgent] at hn
      simp only [Finset.mem_erase];tauto
    obtain ⟨c,hc⟩ := ih hb (fun a ha b hb => hd a (Finset.mem_insert_of_mem ha) b
      (Finset.mem_insert_of_mem hb))
    refine ⟨_,Fire.extend hu hv' hlt (Or.inl ⟨hi,hj⟩) ?_ hc⟩
    ext k;rw [Pi.add_apply,DP.single_deg]
    have h1 := Fire.counts_erase hu hi k
    have h2 := Fire.counts_erase ht hj k
    rw [add_comm (if i=k then 1 else 0),←add_assoc,h2];exact h1

lemma bell_action (h : Path D ω) (hf : feasiblePath D π ω) (ht : 0 ≤ t) (B : Bellman D) :
    (∑ e ∈ actNow D π ω t, pairReward D ω e) + B.V (postNow D π ω t) ≤
      B.V (preNow D π ω t) := by
  have hm (e) (he : e ∈ actNow D π ω t) := (act_iff h hf ht e).mp he
  have hn (e) (he : e ∈ actNow D π ω t) : π e ω ≠ ⊤ := (hm _ he).trans_ne ENNReal.ofReal_ne_top
  have hd (e) (he : e ∈ actNow D π ω t) (f) (hf' : f ∈ actNow D π ω t) :=
    hf.2 e f (hn _ he) (hn _ hf')
  let A := (availableBefore D π ω t).toFinset
  have hv (e) (he : e ∈ actNow D π ω t) : e.1 ∈ A ∧ e.2 ∈ A ∧ e.1 < e.2 := by
    obtain ⟨he',h1,h2⟩ := hf.1 e (hn _ he)
    rw [hm e he,ENNReal.toReal_ofReal ht] at h1 h2
    have hfr (k : ℕ) (hk : e.1=k ∨ e.2=k) : Fresh π ω t k := by
      intro f hfk ha
      have hm' := (lt_of_lt_of_le ha le_top).ne
      have eq := hf.2 f e hm' (hn _ he) (by unfold sharesAgent;grind)
      subst f
      exact ha.ne (hm _ he)
    unfold A;rw [available_eq,h.nowPool,h.nowPool]
    exact ⟨⟨h1,hfr _ (.inl rfl)⟩,⟨h2,hfr _ (.inr rfl)⟩,he'⟩
  obtain ⟨b,hb⟩ := plays h hv hd
  rw [pre_eq,Fire.post_eq h hf ht]
  have he := hb.rest
  have hl : deg b ≤ Fire.counts (kind D ω) A := by
    rw [←he];exact fun i => Nat.le_add_left _ _
  have e : Fire.counts (kind D ω) A - deg b = Fire.counts (kind D ω) (Fire.left A (actNow D π ω t)) := by
    rw [←he];ext i;simp
  have ha := B.act _ _ hl
  rw [residual,e,←hb.pay] at ha
  exact ha

def bShock (π : MatchingPolicy) (B : Bellman D) (ω : RandomSeeds) (i : Fin n) (k : ℕ) :=
  if kind D ω k = some i then dplus B i (pop D π (arr D ω k) ω) else 0
def dShock (π : MatchingPolicy) (B : Bellman D) (ω : RandomSeeds) (i : Fin n) (k : ℕ) :=
  if Live D π i (dep D ω k) ω k then dminus B i (pop D π (dep D ω k) ω) else 0

lemma pulse_change (h : Path D ω) (hf : feasiblePath D π ω) (ht : t ≤ T) (B : Bellman D) :
    (∑ i, pulse D ω T (arr D ω) (bShock π B ω i) t) +
      (∑ i, pulse D ω T (dep D ω) (dShock π B ω i) t) =
    B.V (preNow D π ω t) - B.V (pop D π t ω) := by
  rw [pre_role]
  by_cases ha : ∃ k, arr D ω k = t
  · obtain ⟨k,rfl⟩ := ha
    obtain ⟨i,hi⟩ := h.typ k
    have hb : ∀ j, pulse D ω T (arr D ω) (bShock π B ω j) (arr D ω k) = bShock π B ω j k :=
      fun _ => pulse_one h.strict.injective _ (h.mem_born.mpr ht)
    have hd (j) : pulse D ω T (dep D ω) (dShock π B ω j) (arr D ω k) = 0 := by
      by_cases e : ∃ m, dep D ω m = arr D ω k
      · obtain ⟨m,hm⟩ := e
        have eq : m=k := by_contra fun h' => h.dep_arr _ _ h' hm
        subst m
        rw [←hm,pulse_dep h _ (hm.le.trans ht)]
        simp [dShock,Live,hm]
      exact pulse_none _ _ _ _ e
    rw [pool_birth h hf,role_insert (pool_miss h π k)
      (i:=i) (fun j => by simp [types,hi,eq_comm])]
    simp [hb,hd,bShock,hi,dplus,h.pop_role]
  simp only [fun i => pulse_none D ω (bShock π B ω i) T ha,Finset.sum_const_zero,zero_add]
  by_cases hd : ∃ k, dep D ω k = t
  · obtain ⟨k,rfl⟩ := hd
    obtain ⟨i,hi⟩ := h.typ k
    have hb (j) := pulse_dep h (dShock π B ω j) ht
    have hk : arr D ω k < dep D ω k :=
      (dep_ge D h.pos k).lt_of_ne (fun e => ha ⟨k,e⟩)
    rw [pool_depart h π hk]
    by_cases hl : k ∈ livePool D π ω (dep D ω k)
    · have hf' := ((h.livePool _ _ _).mp hl).2.2
      rw [role_erase hl (i:=i) (fun j => by simp [types,hi,eq_comm])]
      simp [hb,dShock,Live,hi,hk,hf',dminus,h.pop_role]
    · have hf' : ¬Fresh π ω (dep D ω k) k := by simpa [h.livePool,hk] using hl
      simp [hb,dShock,Live,hf',Finset.erase_eq_of_notMem hl,h.pop_role]
  have he : ¬event D ω t := not_or.mpr ⟨ha,hd⟩
  simp [fun i => pulse_none D ω (dShock π B ω i) T hd,pool_none h π he,h.pop_role]

lemma shock_eq (h : Path D ω) (hf : feasiblePath D π ω) (hT : 0 ≤ T) (B : Bellman D) :
    shock π B T ω = ∑ t ∈ history D π ω T, (B.V (preNow D π ω t) - B.V (pop D π t ω)) := by
  have hs (t) (ht : t ∈ history D π ω T) :=
    pulse_change h hf ((hist_mem h hf hT).mp ht).2.1 B
  refine Eq.trans ?_ (Finset.sum_congr rfl hs)
  rw [Finset.sum_add_distrib,Finset.sum_comm,
      Finset.sum_comm (s:=history D π ω T)]
  unfold shock
  congr 1
  · apply Finset.sum_congr rfl;intro i _
    rw [pulse_sum h hf hT _ (fun k => ⟨h.birth k,.inl ⟨k,rfl⟩⟩)]
    unfold tally
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold bShock;split_ifs <;> first | rfl | tauto
  apply Finset.sum_congr rfl;intro i _
  rw [pulse_sum h hf hT _ (fun k => ⟨(h.birth k).trans_le (dep_ge D h.pos k),.inr ⟨k,rfl⟩⟩)]
  unfold tally
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold dShock;split_ifs <;> first | rfl | tauto

lemma shock_balance (h : Path D ω) (hf : feasiblePath D π ω) (hT : 0 ≤ T) (B : Bellman D) :
    paid D π T ω + B.V (postNow D π ω T) - shock π B T ω =
      ∑ t ∈ history D π ω T, ((∑ e ∈ actNow D π ω t, pairReward D ω e)
        + B.V (postNow D π ω t) - B.V (preNow D π ω t)) := by
  have he := telescope h hf hT (fun S => B.V (role (types D ω) S))
  simp only [←post_role,← h.pop_role,show role (types D ω) ∅ = 0 by ext;simp [role],
    B.zero,sub_zero] at he
  rw [paid_split h hf hT,shock_eq h hf hT,←he,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma bellman_lip (B : Bellman D) (s : State n) :
    0 ≤ B.V s ∧ B.V s ≤ ∑ i, B.R * (s i : ℝ) := by
  induction s using WellFounded.induction (measure fun s : State n => ∑ i, s i).wf with
  | h s ih =>
    by_cases e : ∃ i, 0 < s i
    · obtain ⟨i,hi⟩ := e
      have he : (∑ j, s j) = (∑ j, decr s i j) + 1 := by
        have he' : (∑ j : Fin n, if j=i then (1:ℕ) else 0) = 1 := by simp
        rw [←he',←Finset.sum_add_distrib]
        apply Finset.sum_congr rfl;intro j _
        by_cases e : j=i
        · subst j;simp [decr,Nat.sub_add_cancel hi]
        simp [decr,e]
      obtain ⟨ha,hb⟩ := ih (decr s i) (show (∑ j, decr s i j) < ∑ j, s j by omega)
      have h := B.lip (decr s i) i
      rw [incr_decr hi] at h
      refine ⟨ha.trans h.1,h.2.trans ((add_le_add_left hb _).trans ?_)⟩
      simp only [←Finset.mul_sum,←Nat.cast_sum,he,Nat.cast_add,Nat.cast_one,mul_add,mul_one,le_refl]
    have eq : s = 0 := by ext i;exact Nat.eq_zero_of_le_zero (not_lt.mp fun hi => e ⟨i,hi⟩)
    simp [eq,B.zero]

lemma paid_le_shock (h : Path D ω) (hf : feasiblePath D π ω) (hT : 0 ≤ T) (B : Bellman D) :
    paid D π T ω ≤ shock π B T ω := by
  have hs := shock_balance h hf hT B
  have hn : paid D π T ω + B.V (postNow D π ω T) - shock π B T ω ≤ 0 := by
    rw [hs];exact Finset.sum_nonpos fun t ht =>
      sub_nonpos.mpr (bell_action h hf ((hist_mem h hf hT).mp ht).1.le B)
  linarith [(bellman_lip B (postNow D π ω T)).1]

lemma pop_normal (D : Instance n) (π : MatchingPolicy) (ω : RandomSeeds) (t : ℝ) :
    normal D (pop D π t ω) = pop D π t ω := by
  ext i
  unfold normal
  split
  · rename_i hi; simp [pop,immediate_live hi]
  rfl

lemma span_const (c : ℝ) (hT : 0 ≤ T) :
    (∫ _ : Point, c ∂span T) = c * T := by
  simp [integral_const, Measure.real,span_total,ENNReal.toReal_ofReal hT,mul_comm]

lemma step_reward (hn : 0 < n) (h : admissible D π) (hT : 0 < T) :
    ((T⁻¹ : ℝ) : EReal) * expectedReward D π T =
      (((∫ ω, paid D π T ω ∂seedLaw) / T : ℝ) : EReal) := by
  rw [reward_paid hn h hT.le,←EReal.coe_mul,div_eq_mul_inv,mul_comm]

theorem bellman_upper (B : Bellman D) (hn : 0 < n) (h : admissible D π) :
    averageReward D π ≤ (B.g : EReal) := by
  refine liminf_le_of_frequently_le (Eventually.frequently ?_)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  have r := gen_transfer h B T
  rw [step_reward hn h hT,EReal.coe_le_coe_iff,div_le_iff₀ hT]
  refine le_trans (integral_mono_ae (integr_paid hn h hT.le) r.lhs ?_) ?_
  · filter_upwards [path_ae D hn,h.2.2] with ω hw hf using paid_le_shock hw hf hT.le B
  rw [r.eq,←span_const B.g hT.le]
  exact integral_mono r.rhs (integrable_const _) (fun p => B.wait _ (pop_normal _ _ _ _))

def ExactPath (D : Instance n) (π : MatchingPolicy) (B : Bellman D) (ω : RandomSeeds) :=
  Path D ω ∧ feasiblePath D π ω ∧ (∀ t, 0 ≤ t → action π ω t → event D ω t) ∧
    ∀ t, event D ω t →
    (∑ e ∈ actNow D π ω t, pairReward D ω e) + B.V (postNow D π ω t) = B.V (preNow D π ω t) ∧
      gen D B.V (postNow D π ω t) = B.g

lemma exact_ae (hn : 0 < n) (h : admissible D π) (hs : stationary D π) {B : Bellman D}
    (hb : follows D π B) : ∀ᵐ ω ∂seedLaw, ExactPath D π B ω := by
  filter_upwards [path_ae D hn,h.2.2,hs.2,hb] with ω hw hf hs' hb'
  refine ⟨hw,hf,?_,hb'⟩
  rintro t ht ⟨e,he⟩
  have hm := hs' e (he.trans_ne ENNReal.ofReal_ne_top)
  rw [he] at hm
  rcases hm with ⟨k,hk⟩ | ⟨k,hk⟩
  · left; exact ⟨k,(ENNReal.ofReal_eq_ofReal_iff (hw.birth k).le ht).mp hk⟩
  right; exact ⟨k,(ENNReal.ofReal_eq_ofReal_iff
    ((hw.birth k).le.trans (dep_ge D hw.pos k)) ht).mp hk⟩

lemma exact_gen {B : Bellman D} (h : ExactPath D π B ω) (ht : 0 < t) :
    gen D B.V (pop D π t ω) = B.g := by
  rw [h.1.pop_role]
  rcases history_prev h.1 h.2.1 ht with e|⟨s,hs,hs',e⟩
  · rw [e,show role (types D ω) ∅ = 0 by ext;simp [role]];exact B.init
  rw [e,←post_role]
  exact (h.2.2.2 s (hs'.elim id (h.2.2.1 s hs.le))).2

lemma exact_shock {B : Bellman D} (h : ExactPath D π B ω) (ht : 0 ≤ T) :
    paid D π T ω + B.V (postNow D π ω T) = shock π B T ω := by
  rw [← sub_eq_zero,shock_balance h.1 h.2.1 ht B]
  apply Finset.sum_eq_zero;intro t hm
  obtain ⟨ha,_,hb⟩ := (hist_mem h.1 h.2.1 ht).mp hm
  exact sub_eq_zero.mpr (h.2.2.2 t (hb.elim id (h.2.2.1 t ha.le))).1

lemma post_le_survival (h : Path D ω) (π : MatchingPolicy) (T : ℝ) (i : Fin n) :
    (postNow D π ω T i : ℝ) ≤ (survival D i T ω).toReal := by
  unfold survival
  rw [tsum_eq_sum (s:=born D T ω) (fun k hk =>
    if_neg (fun (e : kind D ω k = some i ∧ arr D ω k ≤ T ∧ T < dep D ω k) =>
      hk (h.mem_born.mpr e.2.1))),←Finset.sum_filter,Finset.sum_const,nsmul_one,ENNReal.toReal_natCast]
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro k hk
  obtain ⟨ha,hb,hc,_⟩ := Finset.mem_filter.mp hk
  exact Finset.mem_filter.mpr ⟨ha,hb,h.mem_born.mp ha,hc⟩

lemma lower_avg (hn : 0 < n) (h : admissible D π) {g c : ℝ}
    (he : ∀ T, 0 < T → g*T ≤ (∫ ω, paid D π T ω ∂seedLaw) + c) :
    (g : EReal) ≤ averageReward D π := by
  have ht : Tendsto (fun t : ℝ => g - c/t) atTop (nhds g) := by
    simpa using (tendsto_const_nhds (x:=g)).sub
      ((tendsto_const_nhds (x:=c)).div_atTop (tendsto_id (α:=ℝ)))
  have he' := EReal.tendsto_coe.mpr ht
  refine le_trans (le_of_eq he'.liminf_eq.symm) (liminf_le_liminf ?_)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  rw [step_reward hn h hT]
  change ((g - c/T : ℝ) : EReal) ≤ _
  rw [EReal.coe_le_coe_iff,le_div_iff₀ hT,sub_mul,div_mul_cancel₀ _ hT.ne',sub_le_iff_le_add]
  exact he T hT

lemma expected_survival_bound (D : Instance n) (i : Fin n) (T : ℝ) :
    Integrable (fun ω => (survival D i T ω).toReal) seedLaw ∧
    (∫ ω, (survival D i T ω).toReal ∂seedLaw) ≤ D.arrivalRate i * (1 / μ D i) := by
  have hf := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (surv_bound D i T)
  have hm := survival_meas D i T
  refine ⟨integrable_toReal_of_lintegral_ne_top hm.aemeasurable hf,?_⟩
  rw [integral_toReal hm.aemeasurable (ae_lt_top hm hf)]
  refine le_trans (ENNReal.toReal_mono ENNReal.ofReal_ne_top (surv_bound D i T)) ?_
  rw [ENNReal.toReal_ofReal (mul_nonneg (D.positive i).le (one_div_nonneg.mpr (μ_nonneg D i)))]

theorem bellman_lower (hn : 0 < n) (h : admissible D π) (hs : stationary D π) {B : Bellman D}
    (hb : follows D π B) : (B.g : EReal) ≤ averageReward D π := by
  apply lower_avg hn h (c:=∑ i, B.R * (D.arrivalRate i * (1 / μ D i)))
  intro T hT
  have r := gen_transfer h B T
  have hw := exact_ae hn h hs hb
  have he : (∫ p, gen D B.V (pop D π p.1 p.2) ∂span T) = B.g * T := by
    rw [←span_const B.g hT.le]
    apply integral_congr_ae
    have hT' : ∀ᵐ p : Point ∂span T, 0 < p.1 :=
      Measure.quasiMeasurePreserving_fst.ae ((ae_restrict_mem measurableSet_Ioc).mono
        (fun _ h => h.1))
    filter_upwards [hT', Measure.quasiMeasurePreserving_snd.ae hw] with p hp hω using exact_gen hω hp
  rw [←he,←r.eq]
  have hm (i) := ((expected_survival_bound D i T).1).const_mul B.R
  refine le_trans (integral_mono_ae r.lhs ((integr_paid hn h hT.le).add
    (integrable_finsetSum Finset.univ (fun i _ => hm i))) ?_) ?_
  · filter_upwards [hw] with ω hω
    rw [←exact_shock hω hT.le]
    exact add_le_add le_rfl ((bellman_lip B _).2.trans
      (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (post_le_survival hω.1 π T i) B.nonneg))
  simp only [Pi.add_apply]
  rw [integral_add (integr_paid hn h hT.le) (integrable_finsetSum _ (fun i _ => hm i)),
    integral_finsetSum _ (fun i _ => hm i)]
  refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (expected_survival_bound D i T).2 B.nonneg

theorem optimal_of_follows (hn : 0 < n) (h : admissible D π) (hs : stationary D π)
    {B : Bellman D} (hb : follows D π B) : averageReward D π = optimalReward D := by
  refine le_antisymm (le_iSup (fun q : {q : MatchingPolicy // admissible D q} =>
      averageReward D q.val) ⟨π,h⟩) ?_
  exact (iSup_le (fun q : {q : MatchingPolicy // admissible D q} =>
    bellman_upper B hn q.property)).trans (bellman_lower hn h hs hb)
end
end DynCore
end
section
open MeasureTheory Filter
open scoped ENNReal Classical
open DynStochMatching.Reward
namespace DynCore
set_option linter.all false
set_option maxHeartbeats 1300000
lemma zeroAvg (D : Instance 0) (π : MatchingPolicy) : averageReward D π = 0 := by
  have emp (ω : RandomSeeds) (i) : arrivalType D.toMarkedPoissonData ω i = none := by
    cases arrivalType D.toMarkedPoissonData ω i with
    | none => rfl
    | some i => exact Fin.elim0 i
  simp [averageReward,expectedReward,accumulatedRewardPart,pairReward,emp,liminf_const]

lemma zeroStat (D : Instance 0) {π : MatchingPolicy} (ha : admissible D π) : stationary D π := by
  have ht : ∀ᵐ ω ∂seedLaw, ∀ e, π e ω = ⊤ := by
    filter_upwards [ha.2.2] with ω hw e
    by_contra he
    obtain ⟨i,_⟩ := (hw.1 e he).2.1.2.2
    exact Fin.elim0 i
  constructor
  · refine ⟨fun _ => ∅,?_⟩
    filter_upwards [ht] with ω hw q hq e
    simp [hw,Ne.symm hq]
  filter_upwards [ht] with ω hw e he
  exact (he (hw e)).elim

lemma gain {a b c : EReal} {r t : ℝ}
    (ha : a ≤ b) (hb : b ≤ ((t * r : ℝ) : EReal)) (ht : 0 < t)
    (hc : (((1 - 1 / Real.exp 1)*r : ℝ) : EReal) ≤ c) :
    (((Real.exp 1 - 1)/(t*Real.exp 1) : ℝ) : EReal) * a ≤ c := by
  have h : 0 < Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
  apply le_trans (mul_le_mul_of_nonneg_left (ha.trans hb) (by exact EReal.coe_nonneg.mpr (by positivity)))
  rw [←EReal.coe_mul]
  convert hc using 2
  field_simp
  <;> ring

theorem combine
    (adm : ∀ {n : ℕ} (D : Instance n) (x : Flow n), admissible D (compatibilityPolicy D x))
    (lower : ∀ {n : ℕ} {D : Instance n} {x : Flow n}, 0 < n → Quality D x →
      admissible D (compatibilityPolicy D x) →
      (((1 - 1 / Real.exp 1) * flowReward D x : ℝ) : EReal) ≤ averageReward D (compatibilityPolicy D x))
    (n : ℕ) (D : Instance n) (O : LinearOracle) (h : sourceDomain D) :
      (∃ π : MatchingPolicy, admissible D π ∧ stationary D π ∧ averageReward D π = optimalReward D) ∧
      admissible D (algorithmPolicy O D) ∧
      averageReward D (algorithmPolicy O D) ≥
        ((Real.exp 1 - 1) / (4 * Real.exp 1) : ℝ) * optimalReward D ∧
      ((∃ side, IsBipartition D side) → averageReward D (algorithmPolicy O D) ≥
        ((Real.exp 1 - 1) / (2 * Real.exp 1) : ℝ) * optimalReward D) ∧
      ((∃ side, IsAsymmetric D side) → averageReward D (algorithmPolicy O D) ≥
        (1 - 1 / Real.exp 1 : ℝ) * optimalReward D) := by
  have ha : admissible D (algorithmPolicy O D) := adm D (chosenFlow O D)
  rcases Nat.eq_zero_or_pos n with he|hn
  · subst n
    have ho : optimalReward D = 0 := by
      apply le_antisymm
      · unfold optimalReward
        apply iSup_le
        intro q
        exact (zeroAvg D q.val).le
      rw [←zeroAvg D (algorithmPolicy O D)]
      exact le_iSup (fun q : {π : MatchingPolicy // admissible D π} => averageReward D q.val)
        ⟨_,ha⟩
    refine ⟨⟨_,ha,zeroStat D ha,(zeroAvg D _).trans ho.symm⟩,ha,?_⟩
    rw [ho,zeroAvg]
    simp
  obtain ⟨B⟩ := bellman D hn
  obtain ⟨π,hπ,hs,hf⟩ := realizes D hn B
  have g := guarantee O D h
  have l := lower hn g.quality ha
  have u := optimal_le_rb D hn
  refine ⟨⟨_,hπ,hs,optimal_of_follows hn hπ hs hf⟩,ha,gain u g.general (by norm_num) l,
    fun hp => gain u (g.bip hp) (by norm_num) l,fun hp => ?_⟩
  have ht : 0 ≤ 1-1/Real.exp 1 := by
    have hh := Real.add_one_le_exp (1:ℝ)
    rw [sub_nonneg,div_le_iff₀ (Real.exp_pos _)]
    linarith
  apply le_trans (mul_le_mul_of_nonneg_left (u.trans (g.asym hp)) (EReal.coe_nonneg.mpr ht))
  rw [←EReal.coe_mul]
  exact l
end DynCore
end
section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical
namespace DynCore
open DynStochMatching.Reward
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1000000
noncomputable section

variable {n : ℕ}

abbrev AState (n : ℕ) := Active n → ℕ

def dm (D : Instance n) (x : Flow n) (a : Active n) :=
  decompositionDenominator D x a.1 a.2.val

def keepSet (A : Finset (Active n)) (z : AState n) :=
  ∃ a ∈ A, 0 < z a

structure Potential (D : Instance n) (x : Flow n) (j : Fin n) (B : Finset (Fin n)) (ε : ℝ) where
  V : AState n → ℝ
  R : ℝ
  bound : ∀ z, 0 ≤ V z ∧ V z ≤ R
  mono : ∀ z a, V z ≤ V (decr z a)
  flat : ∀ z a, a ∉ candidates x j B → V z = V (decr z a)
  gen : ∀ z,
    (∑ a, aRate D x a * (V (incr z a) - V z)) +
      (∑ a, dm D x a * z a * (V (decr z a) - V z)) ≤
    (if keepSet (candidates x j B) z then (1 : ℝ) else 0) + ε -
      (1 - Real.exp (-(∑ a ∈ candidates x j B, aRate D x a / dm D x a)))

end
end DynCore
end
section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical
namespace DynCore
open DynStochMatching.Reward
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1000000
noncomputable section

variable {n : ℕ}
def chance (D : Instance n) (x : Flow n) (j : Fin n) (B : Finset (Fin n)) : ℝ :=
  1 - Real.exp (-(∑ a ∈ candidates x j B, aRate D x a / dm D x a))

structure Layers (D : Instance n) (x : Flow n) where
  w : Fin n → Finset (Fin n) → ℝ
  nonneg : ∀ j B, 0 ≤ w j B
  absorb : ∀ j (i : Fin n), 0 < x.edge i j → ∀ U : Finset (Finset (Fin n)),
    (∀ B ∈ U, ∃ m ∈ B, 0 < x.edge m j ∧ D.reward m j ≤ D.reward i j) →
      (∑ B ∈ U, w j B) ≤ D.reward i j
  total : (1 - 1 / Real.exp 1) * flowReward D x ≤
    ∑ j, ∑ B, w j B * (passiveRate x j * chance D x j B)
end
end DynCore
end
section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical
namespace DynCore
open DynStochMatching.Reward
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1000000
noncomputable section

variable {n : ℕ} {D : Instance n} {x : Flow n} {ω η : RandomSeeds} {s t T : ℝ} {π : MatchingPolicy}
namespace Chrono
-- Agreement lemmas adapted from the proof of compatibility_admissible.
lemma merge_agree {f g : ℕ → ℕ → Bool} {p : ℕ → Prop}
    (h : ∀ i, p i → ∀ j, p j → f i j = g i j) (a b : List ℕ)
    (ha : ∀ i ∈ a, p i) (hb : ∀ i ∈ b, p i) :
    a.merge b f = a.merge b g := by
  induction a generalizing b with
  | nil => simp
  | cons i a ih =>
    induction b with
    | nil => simp
    | cons j b ih' =>
      rw [List.merge,List.merge.eq_def _ _ g,h i (ha _ (by simp)) j (hb _ (by simp))]
      dsimp only;split
      · rw [ih _ (fun k hk => ha k (by simp [hk])) hb]
      · rw [ih' (fun k hk => hb k (by simp [hk]))]

lemma sort_agree {f g : ℕ → ℕ → Bool} {p : ℕ → Prop}
    (h : ∀ i, p i → ∀ j, p j → f i j = g i j) (a : List ℕ)
    (ha : ∀ i ∈ a, p i) : a.mergeSort f = a.mergeSort g := by
  induction a, f using List.mergeSort.induct with
  | case1 | case2 => simp
  | case3 i j a f lr _ _ ih1 ih2 =>
    have hp : ∀ i ∈ lr.1.1 ++ lr.2.1, p i := by
      unfold lr; rw [List.MergeSort.Internal.splitInTwo_fst_append_splitInTwo_snd];exact ha
    have h1 : ∀ i ∈ lr.1.1, p i := fun i hi => hp _ (List.mem_append_left _ hi)
    have h2 : ∀ i ∈ lr.2.1, p i := fun i hi => hp _ (List.mem_append_right _ hi)
    rw [List.mergeSort,List.mergeSort.eq_def _ g]
    dsimp only
    rw [ih1 h h1,ih2 h h2]
    exact merge_agree h _ _ (fun i hi => h1 _ (List.mem_mergeSort.mp hi))
      (fun i hi => h2 _ (List.mem_mergeSort.mp hi))



lemma greedy_agree {η : RandomSeeds} {k : ℕ} {U : Finset ℕ}
    (ht : ∀ i ≤ k, arrivalType D.toMarkedPoissonData ω i=arrivalType D.toMarkedPoissonData η i)
    (hl : ∀ i ≤ k, agentLabel D x ω i=agentLabel D x η i)
    (hp : ∀ i ≤ k, DynStochMatching.Reward.present D ω (arrivalTime D.toMarkedPoissonData ω k) i =
      DynStochMatching.Reward.present D η (arrivalTime D.toMarkedPoissonData η k) i) :
    greedyPartner D x ω k U=greedyPartner D x η k U := by
  unfold greedyPartner
  rw [hl _ le_rfl]
  split
  · rfl
  dsimp only
  apply congrArg List.head?
  refine' Eq.trans ?_ (sort_agree (p:=fun i => i ≤ k) ?_ _ ?_)
  · apply congrArg (fun l => List.mergeSort l _)
    apply List.filter_congr
    intro i hi
    have hi' := (List.mem_range.mp hi).le
    simp only [hp _ hi',ht _ hi',ht _ le_rfl,hl _ hi']
  · intro i hi j hj
    simp only [pairReward,agentOrderKey,ht _ hi,ht _ hj,ht _ le_rfl,hl _ hi,hl _ hj]
    rfl
  · intro i hi
    exact (List.mem_range.mp (List.mem_filter.mp hi).1).le

abbrev cp (D : Instance n) (x : Flow n) := compatibilityPolicy D x

def chosen (D : Instance n) (x : Flow n) (ω : RandomSeeds) (k : ℕ) :=
  let H := matchingHistory D x ω k
  greedyPartner D x ω k (H.image Prod.fst ∪ H.image Prod.snd)

lemma label_same (x : Flow n) (h : Prior D true t ω η) {k : ℕ} (ha : arr D ω k < t) :
    agentLabel D x ω k = agentLabel D x η k := by
  have e := (h.birth k (.inl ha)).2
  unfold agentLabel
  rw [show arrivalType _ _ _ = _ from e,show ω (k,3) = _ from h.coins k 0 (.inr ha),
    show ω (k,4) = _ from h.coins k 1 (.inr ha)]

lemma hist_agree (x : Flow n) (hw : Path D ω) (h : Prior D true t ω η) {k : ℕ}
    (ha : arr D ω k < t) :
    matchingHistory D x ω (k+1) = matchingHistory D x η (k+1) := by
  have hs (q : ℕ) (hq : arr D ω q < t)
      (he : matchingHistory D x ω q = matchingHistory D x η q) :
      matchingHistory D x ω (q+1) = matchingHistory D x η (q+1) := by
    have heq (m) (hm : m ≤ q) := h.birth m (.inl ((hw.strict.monotone hm).trans_lt hq))
    have hg (U) : greedyPartner D x ω q U = greedyPartner D x η q U := by
      apply greedy_agree (fun m hm => (heq m hm).2)
        (fun m hm => label_same x h ((hw.strict.monotone hm).trans_lt hq))
      intro m hm
      have hd : arr D ω q < dep D ω m ↔ arr D ω q < dep D η m := by
        by_cases e : dep D ω m < t ∨ dep D η m < t
        · rw [h.leave m e]
        push Not at e
        exact iff_of_true (hq.trans_le e.1) (hq.trans_le e.2)
      unfold present
      rw [←show arrivalTime _ _ _ = arrivalTime _ _ _ from (heq q le_rfl).1, ←show arrivalTime _ _ _ = arrivalTime _ _ _ from (heq m hm).1,
        ←show arrivalType _ _ _ = arrivalType _ _ _ from (heq m hm).2]
      unfold arr dep at hd; simp [hd]
    rw [matchingHistory,matchingHistory.eq_2 (ω:=η),he]
    simp only [hg]
  induction k with
  | zero => exact hs 0 ha rfl
  | succ k ih => exact hs _ ha (ih ((hw.strict (Nat.lt_succ_self k)).trans ha))

lemma prior_match (x : Flow n) (hw : Path D ω) (h : Prior D true t ω η) (e : Edge)
    (hm : Earlier (cp D x) ω t e) : Earlier (cp D x) η t e := by
  have hn := (lt_of_lt_of_le hm le_top).ne
  have h' := (earlier_real hn).mp hm
  unfold cp compatibilityPolicy at hn h'
  split at hn
  · rename_i he
    rw [if_pos he,ENNReal.toReal_ofReal (hw.birth _).le] at h'
    unfold Earlier cp compatibilityPolicy
    rw [← hist_agree x hw h h',if_pos he,←show arrivalTime _ _ _ = arrivalTime _ _ _ from (h.birth _ (.inl h')).1]
    simpa [cp,compatibilityPolicy,he] using (show cp D x e ω < ENNReal.ofReal t from hm)
  contradiction

lemma adapt_true (hn : 0 < n) (D : Instance n) (x : Flow n) : Adapt D true (cp D x) :=
  ⟨{ω | Path D ω},path_ae D hn,fun t _ _ hw he h e =>
    ⟨prior_match x hw h e,prior_match x he h.swap e⟩⟩

lemma hist_succ (D : Instance n) (x : Flow n) (ω : RandomSeeds) (k : ℕ) :
    matchingHistory D x ω (k+1) = match chosen D x ω k with
    | none => matchingHistory D x ω k
    | some m => insert (m,k) (matchingHistory D x ω k) := by
  rw [matchingHistory];rfl

lemma hist_mem_cp (D : Instance n) (x : Flow n) (ω : RandomSeeds) (k : ℕ) (e : Edge) :
    e ∈ matchingHistory D x ω k ↔ e.2 < k ∧ chosen D x ω e.2 = some e.1 := by
  induction k with
  | zero => simp [matchingHistory]
  | succ k ih =>
    rw [hist_succ];cases he : chosen D x ω k
    · rw [ih]
      by_cases hm : e.2=k
      · simp [hm,he]
      exact and_congr_left fun _ => by omega
    · rename_i m
      simp only [Finset.mem_insert,ih]
      by_cases hm : e.2=k
      · simp [hm,he,Prod.ext_iff,eq_comm]
      rw [or_iff_right (fun e' => hm (congrArg Prod.snd e'))]
      exact and_congr_left fun _ => by omega

lemma cp_iff (h : Path D ω) (x : Flow n) {e : Edge} (ht : 0 ≤ t) :
    cp D x e ω = ENNReal.ofReal t ↔ chosen D x ω e.2 = some e.1 ∧ arr D ω e.2 = t := by
  unfold cp compatibilityPolicy
  simp only [hist_mem_cp,Nat.lt_succ_self,true_and]
  split
  · rename_i he;exact (ENNReal.ofReal_eq_ofReal_iff (h.birth _).le ht).trans
      (and_iff_right he).symm
  · rename_i he;simp [he]

lemma early_iff (h : Path D ω) (x : Flow n) (k : ℕ) (e : Edge) :
    Earlier (cp D x) ω (arr D ω k) e ↔ e ∈ matchingHistory D x ω k := by
  unfold Earlier cp compatibilityPolicy
  simp only [hist_mem_cp,Nat.lt_succ_self,true_and]
  split
  · rename_i he
    rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg (h.birth _).le,
      and_iff_left he]
    exact h.strict.lt_iff_lt
  rename_i he;simp [he]

def used (D : Instance n) (x : Flow n) (ω : RandomSeeds) (k : ℕ) :=
  (matchingHistory D x ω k).image Prod.fst ∪ (matchingHistory D x ω k).image Prod.snd

lemma fresh_iff (h : Path D ω) (x : Flow n) (k m : ℕ) :
    Fresh (cp D x) ω (arr D ω k) m ↔ m ∉ used D x ω k := by
  simp only [Fresh,early_iff h,used,Finset.mem_union,Finset.mem_image]
  grind

lemma merge_best {f : ℕ → ℕ → Bool} {r : ℕ → ℝ}
    (h : ∀ i j, (f i j = true → r j ≤ r i) ∧ (f i j = false → r i ≤ r j))
    {a b : List ℕ} (ha : ∀ i ∈ a, ∀ m, a.head? = some m → r i ≤ r m)
    (hb : ∀ i ∈ b, ∀ m, b.head? = some m → r i ≤ r m)
    (i : ℕ) (hi : i ∈ a.merge b f) (m : ℕ) (hm : (a.merge b f).head? = some m) :
    r i ≤ r m := by
  rw [List.mem_merge] at hi
  cases a with
  | nil => exact hb i (by simpa using hi) m (by simpa using hm)
  | cons j a =>
    cases b with
    | nil => exact ha i (by simpa using hi) m (by simpa using hm)
    | cons k b =>
      cases e : f j k <;> simp [List.merge,e] at hm <;> subst m
      · exact hi.elim (fun h' => (ha i h' j rfl).trans ((h j k).2 e)) (fun h' => hb i h' k rfl)
      · exact hi.elim (fun h' => ha i h' j rfl) (fun h' => (hb i h' k rfl).trans ((h j k).1 e))

lemma sort_best {f : ℕ → ℕ → Bool} {r : ℕ → ℝ}
    (h : ∀ i j, (f i j = true → r j ≤ r i) ∧ (f i j = false → r i ≤ r j))
    (a : List ℕ) : ∀ i ∈ a.mergeSort f, ∀ m, (a.mergeSort f).head? = some m → r i ≤ r m := by
  induction a, f using List.mergeSort.induct with
  | case1 | case2 => simp
  | case3 i j a f lr _ _ ih1 ih2 =>
    rw [List.mergeSort]
    exact merge_best h (ih1 h) (ih2 h)

def cand (D : Instance n) (x : Flow n) (ω : RandomSeeds) (k m : ℕ) :=
  m < k ∧ m ∉ used D x ω k ∧ present D ω (arr D ω k) m ∧
    match kind D ω m, kind D ω k, agentLabel D x ω m with
    | some i, some j, .active l => j ∈ compatibility x i l
    | _,_,_ => False

lemma choose_spec (D : Instance n) (x : Flow n) (ω : RandomSeeds) (k : ℕ)
    (hp : agentLabel D x ω k = .passive) :
    (chosen D x ω k = none ∧ ∀ m, ¬cand D x ω k m) ∨
    ∃ m, chosen D x ω k = some m ∧ cand D x ω k m ∧
      ∀ a, cand D x ω k a → pairReward D ω (a,k) ≤ pairReward D ω (m,k) := by
  unfold chosen greedyPartner
  simp only [hp,ne_eq,not_true_eq_false,if_false]
  generalize he : List.filter _ (List.range k) = L
  have hm (m : ℕ) : m ∈ L ↔ cand D x ω k m := by
    rw [←he,List.mem_filter,List.mem_range,decide_eq_true_eq];rfl
  let f := fun m j => if pairReward D ω (m,k) = pairReward D ω (j,k) then
      identityKeyLE (agentOrderKey D x ω m) (agentOrderKey D x ω j)
    else decide (pairReward D ω (m,k) > pairReward D ω (j,k))
  have hf (m j : ℕ) : (f m j = true → pairReward D ω (j,k) ≤ pairReward D ω (m,k)) ∧
      (f m j = false → pairReward D ω (m,k) ≤ pairReward D ω (j,k)) := by
    unfold f;split <;> simp_all <;> grind
  cases eq : (L.mergeSort f).head? with
  | none =>
    left;refine ⟨rfl,?_⟩
    intro m hc
    have : m ∈ L.mergeSort f := List.mem_mergeSort.mpr ((hm m).mpr hc)
    simp [List.head?_eq_none_iff.mp eq] at this
  | some m =>
    right
    exact ⟨m,rfl,(hm _).mp (List.mem_mergeSort.mp (List.mem_of_mem_head? (Option.mem_def.mpr eq))),
      fun a ha => sort_best hf L a (List.mem_mergeSort.mpr ((hm a).mpr ha)) m eq⟩

def tag (D : Instance n) (x : Flow n) (ω : RandomSeeds) (k : ℕ) (a : Active n) :=
  kind D ω k = some a.1 ∧ agentLabel D x ω k = .active a.2.val

def AQ (D : Instance n) (x : Flow n) (a : Active n) (k : ℕ) (t : ℝ) (ω : RandomSeeds) :=
  Live D (cp D x) a.1 t ω k ∧ agentLabel D x ω k = .active a.2.val

def stock (D : Instance n) (x : Flow n) (t : ℝ) (ω : RandomSeeds) : AState n :=
  fun a => ⌊(census (AQ D x a) t ω).toReal⌋₊

lemma aq_predict (hn : 0 < n) (h : admissible D (cp D x)) (a : Active n) (k : ℕ) :
    Predict D true (fun t ω => if AQ D x a k t ω then (1 : ℝ≥0∞) else 0) := by
  constructor
  · exact Measurable.ite ((live_meas h a.1 k).inter
      (measurableSet_eq_fun ((label_agent_meas D x k).comp measurable_snd) measurable_const))
      measurable_const measurable_const
  obtain ⟨S,hS,hp⟩ := adapt_true hn D x
  refine ⟨S,hS,fun t ω η hw he ht => ?_⟩
  have hl := ht.live (hp t ω η hw he ht) a.1 k
  by_cases e : Live D (cp D x) a.1 t ω k
  · simp [AQ,e,hl.mp e,label_same x ht e.2.1]
  simp [AQ,e,mt hl.mpr e]

lemma stock_predict (hn : 0 < n) (h : admissible D (cp D x)) :
    Predict D true (stock D x) := by
  have hp (a : Active n) := census_pred (Q:=AQ D x a) (aq_predict hn h a)
  constructor
  · exact measurable_pi_iff.mpr fun a => (hp a).meas.ennreal_toReal.nat_floor
  choose S hS he using fun a => (hp a).inv
  refine ⟨{ω | ∀ a, ω ∈ S a},ae_all_iff.mpr hS,fun t ω η hw he' ht => ?_⟩
  funext a;unfold stock;rw [he a t ω η (hw a) (he' a) ht]

lemma aq_count (h : Path D ω) (x : Flow n) (a : Active n) (t : ℝ) :
    census (AQ D x a) t ω =
      (role (tag D x ω) (livePool D (cp D x) ω t) a : ℝ≥0∞) := by
  unfold census role
  let U := livePool D (cp D x) ω t
  have e (k) : AQ D x a k t ω ↔ k ∈ U ∧ tag D x ω k a := by
    unfold AQ Live tag U;rw [h.livePool];tauto
  rw [tsum_eq_sum (s:=U) (fun k hk => if_neg (fun ha => hk ((e k).mp ha).1)),←Finset.sum_filter,
      Finset.sum_const,nsmul_one]
  congr 2;ext k;rw [Finset.mem_filter,Finset.mem_filter,e];tauto

lemma stock_eq (h : Path D ω) (x : Flow n) (t : ℝ) :
    stock D x t ω = role (tag D x ω) (livePool D (cp D x) ω t) := by
  funext a;simp [stock,aq_count h]

lemma label_bound {l k : ℕ} {i : Fin n} (hi : kind D ω k = some i)
    (he : agentLabel D x ω k = .active l) : l < (support x i).length ∧ l < n := by
  have hb : (support x i).length ≤ n := by
    simp only [support,List.length_mergeSort]
    exact List.length_filter_le _ _ |>.trans (by simp)
  unfold agentLabel at he;unfold kind at hi
  rw [hi] at he;dsimp only [labelVertex] at he
  split at he
  · contradiction
  split at he
  · contradiction
  split at he
  · rename_i a _;cases he;exact ⟨a.isLt,a.isLt.trans_le hb⟩
  contradiction

lemma tag_only {k : ℕ} {a : Active n} (ha : tag D x ω k a) :
    ∀ b, tag D x ω k b ↔ b=a := by
  intro b
  constructor
  · intro hb
    exact Prod.ext (Option.some.inj (hb.1.symm.trans ha.1))
      (Fin.ext (VertexLabel.active.inj (hb.2.symm.trans ha.2)))
  exact fun e => e.symm ▸ ha

lemma edge_pos {l : ℕ} {i j : Fin n} (hc : j ∈ compatibility x i l) : 0 < x.edge i j := by
  have e : j ∈ support x i := List.mem_of_mem_take (List.mem_toFinset.mp hc)
  simpa [support] using e

lemma cand_iff (h : Path D ω) {k m : ℕ} {j : Fin n} (hj : kind D ω k = some j) :
    cand D x ω k m ↔ m ∈ livePool D (cp D x) ω (arr D ω k) ∧
      ∃ a, tag D x ω m a ∧ j ∈ compatibility x a.1 a.2.val := by
  rw [h.livePool,fresh_iff h]
  obtain ⟨i,hi⟩ := h.typ m
  unfold cand;rw [hi,hj]
  constructor
  · rintro ⟨hm,hu,hp,ht⟩
    have hm' := h.strict hm
    obtain ⟨_,_,_,_,hd⟩ := hp
    have hd' := hd.resolve_right fun e => hm'.ne e.2.symm
    cases e : agentLabel D x ω m with
    | passive | isolated => simp [e] at ht
    | active l =>
      exact ⟨⟨hm',hd'.le,hu⟩,(i,⟨l,(label_bound hi e).2⟩),⟨hi,e⟩,by simpa [e] using ht⟩
  rintro ⟨⟨hm,hd,hu⟩,a,ha,hc⟩
  have hl : m < k := h.strict.lt_iff_lt.mp hm
  have e := Option.some.inj (ha.1.symm.trans hi)
  refine ⟨hl,hu,⟨(h.birth _).le,hm.le,i,hi,.inl (hd.lt_of_ne (h.dep_arr m k hl.ne).symm)⟩,?_⟩
  rw [ha.2];simpa only [e] using hc

lemma tag_live {a : Active n} {k : ℕ} (h : Path D ω) (hq : Quality D x) (ha : tag D x ω k a) :
    arr D ω k < dep D ω k := by
  have hb := (label_bound ha.1 ha.2).1
  have he : (support x a.1)[a.2.val] ∈ support x a.1 := List.getElem_mem hb
  have hm : 0 < μ D a.1 := hq.death _ ((support x a.1)[a.2.val]) (of_decide_eq_true (List.mem_filter.mp (List.mem_mergeSort.mp he)).2)
  rw [dep_eq ha.1];exact lt_add_of_pos_right _ (div_pos (h.pos _) hm)

lemma post_stock (h : Path D ω) (hq : Quality D x) (hf : feasiblePath D (cp D x) ω)
    (ht : 0 ≤ t) :
    role (tag D x ω) (postPool D (cp D x) ω t) =
    role (tag D x ω) (Fire.left (nowPool D (cp D x) ω t) (actNow D (cp D x) ω t)) := by
  funext a;unfold role
  congr 1;ext k
  rw [Finset.mem_filter, Finset.mem_filter,←available_eq, Fire.live_left h hf ht,
    Fire.cutoff_lt h,h.postPool]
  refine and_congr_left fun hk => ?_
  constructor
  · exact fun e => ⟨e.1,⟨ht,e.1,a.1,hk.1,.inl e.2.1⟩,e.2.2⟩
  rintro ⟨ha,⟨_,_,i,hi,hp⟩,hu⟩
  exact ⟨ha,hp.elim id (fun e => e.2.trans_lt (tag_live h hq hk)),hu⟩

lemma act_birth (h : Path D ω) (hf : feasiblePath D (cp D x) ω) (k : ℕ) :
    actNow D (cp D x) ω (arr D ω k) = match chosen D x ω k with
      | none => ∅
      | some m => {(m,k)} := by
  ext e;rw [act_iff h hf (h.birth k).le,cp_iff h x (h.birth k).le,h.strict.injective.eq_iff]
  cases eq : chosen D x ω k <;> simp [Prod.ext_iff] <;> grind

lemma act_empty (h : Path D ω) (hf : feasiblePath D (cp D x) ω) (ht : 0 ≤ t)
    (ha : ¬∃ k, arr D ω k = t) :
    actNow D (cp D x) ω t = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro e he
  exact ha ⟨e.2,((cp_iff h x ht).mp ((act_iff h hf ht _).mp he)).2⟩

lemma no_picked {k : ℕ} (he : agentLabel D x ω k ≠ .passive) :
    chosen D x ω k = none := by simp [chosen,greedyPartner,he]

lemma post_birth (h : Path D ω) (hq : Quality D x) (hf : feasiblePath D (cp D x) ω)
    {k : ℕ} (he : chosen D x ω k = none) :
    role (tag D x ω) (postPool D (cp D x) ω (arr D ω k)) =
      role (tag D x ω) (insert k (livePool D (cp D x) ω (arr D ω k))) := by
  rw [post_stock h hq hf (h.birth _).le,pool_birth h hf,act_birth h hf,he]
  congr 1;apply Finset.filter_true_of_mem;intro k hk;simp [Fire.free]

lemma post_hit (h : Path D ω) (hq : Quality D x) (hf : feasiblePath D (cp D x) ω)
    {k m : ℕ} (he : chosen D x ω k = some m) (hm : m < k) :
    role (tag D x ω) (postPool D (cp D x) ω (arr D ω k)) =
      role (tag D x ω) ((livePool D (cp D x) ω (arr D ω k)).erase m) := by
  rw [post_stock h hq hf (h.birth _).le,pool_birth h hf,act_birth h hf,he]
  congr 1;ext u;simp [Fire.left,Fire.free];have := pool_miss h (cp D x) k;grind

lemma role_skip {α : Type} (p : ℕ → α → Prop) (S : Finset ℕ) (k : ℕ) (h : ∀ a, ¬p k a) :
    role p (insert k S) = role p S := by
  ext i;unfold role;congr 1
  ext j;rw [Finset.mem_filter,Finset.mem_filter,Finset.mem_insert];grind
lemma role_skip_erase {α : Type} (p : ℕ → α → Prop) (S : Finset ℕ) (k : ℕ) (h : ∀ a, ¬p k a) :
    role p (S.erase k) = role p S := by
  ext i;unfold role;congr 1
  ext j;rw [Finset.mem_filter,Finset.mem_filter,Finset.mem_erase];grind

def hit (x : Flow n) (j : Fin n) (B : Finset (Fin n)) (z : AState n) : ℝ :=
  if keepSet (candidates x j B) z then 1 else 0

lemma on_list (h : Path D ω) {k : ℕ} {j : Fin n} (hj : kind D ω k = some j)
    {B : Finset (Fin n)} (ha : keepSet (candidates x j B) (stock D x (arr D ω k) ω)) :
    ∃ m i, cand D x ω k m ∧ i ∈ B ∧ 0 < x.edge i j ∧ pairReward D ω (m,k) = D.reward i j := by
  obtain ⟨a,ha,hb⟩ := ha
  rw [stock_eq h] at hb
  obtain ⟨m,hm⟩ := Finset.card_pos.mp hb
  obtain ⟨hm,he⟩ := Finset.mem_filter.mp hm
  obtain ⟨_,hi,_,hc⟩ := Finset.mem_filter.mp ha
  refine ⟨m,a.1,(cand_iff h hj).mpr ⟨hm,a,he,hc⟩,hi,edge_pos hc,?_⟩
  have hi' := he.1
  unfold kind at hi' hj;simp [pairReward,hi',hj]

lemma passive_earns (h : Path D ω) (hf : feasiblePath D (cp D x) ω)
    (L : Layers D x) {k : ℕ} {j : Fin n} (hj : kind D ω k = some j)
    (hp : agentLabel D x ω k = .passive) :
    (∑ B, L.w j B * hit x j B (stock D x (arr D ω k) ω)) ≤
      ∑ e ∈ actNow D (cp D x) ω (arr D ω k), pairReward D ω e := by
  let z := stock D x (arr D ω k) ω
  let U := Finset.univ.filter (fun B => keepSet (candidates x j B) z)
  have e : (∑ B, L.w j B * hit x j B z) = ∑ B ∈ U, L.w j B := by
    simp [hit,U,mul_ite,Finset.sum_filter]
  rw [e,act_birth h hf]
  rcases choose_spec D x ω k hp with ⟨he,hn⟩|⟨m,he,hm,hg⟩
  · have hu : U = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro B hB;obtain ⟨m,_,hc,_⟩ := on_list h hj (Finset.mem_filter.mp hB).2
      exact hn m hc
    simp [he,hu]
  obtain ⟨_,a,ha,hc⟩ := (cand_iff h hj).mp hm
  have hr : pairReward D ω (m,k) = D.reward a.1 j := by
    have hi := ha.1; unfold kind at hi hj;simp [pairReward,hi,hj]
  simp only [he,Finset.sum_singleton,hr]
  apply L.absorb _ _ (edge_pos hc)
  intro B hB
  obtain ⟨v,i,hv,hi,hp,he⟩ := on_list h hj (Finset.mem_filter.mp hB).2
  exact ⟨i,hi,hp,by rw [←he,←hr];exact hg v hv⟩

def offered (D : Instance n) (x : Flow n) (j : Fin n) (B : Finset (Fin n)) (T : ℝ) :=
  tally D T (fun k ω => kind D ω k = some j ∧ agentLabel D x ω k = .passive ∧ arr D ω k ≤ T)
    (fun k ω => hit x j B (stock D x (arr D ω k) ω))

end Chrono

def OfferGain (D : Instance n) (x : Flow n) : Prop :=
  ∀ L : Layers D x, ∀ T, 0 < T →
  (∑ j, ∑ B, L.w j B * ∫ ω, Chrono.offered D x j B T ω ∂seedLaw) ≤
    ∫ ω, paid D (compatibilityPolicy D x) T ω ∂seedLaw

def OfferBound (D : Instance n) (x : Flow n) : Prop :=
  ∀ (j : Fin n) (B : Finset (Fin n)) (ε : ℝ), 0 < ε → ∃ C : ℝ, ∀ T : ℝ, 0 < T →
    passiveRate x j * (chance D x j B - ε) * T ≤
      (∫ ω, Chrono.offered D x j B T ω ∂seedLaw) + C

namespace Chrono
end Chrono
end
end DynCore
end
section
open DynStochMatching.Reward
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Classical
noncomputable section
namespace DynCore
namespace Pot
set_option linter.all false
set_option maxHeartbeats 1100000
variable {n : ℕ} {D : Instance n} {x : Flow n} {A : Finset (Active n)} {a : Active n}

structure Split (r : Fin n → ℝ) where
  w : Finset (Fin n) → ℝ
  nn : ∀ B, 0 ≤ w B
  rep : ∀ i, (∑ B : Finset (Fin n), if i ∈ B then w B else 0) = r i
  up : ∀ B, 0 < w B → ∀ i ∈ B, ∀ j, r i ≤ r j → j ∈ B

def supp (r : Fin n → ℝ) := Finset.univ.filter (fun i => 0 < r i)
lemma supp_iff {r : Fin n → ℝ} {i : Fin n} : i ∈ supp r ↔ 0 < r i := by simp [supp]

lemma split_exists (r : Fin n → ℝ) (hr : ∀ i, 0 ≤ r i) : Nonempty (Split r) := by
  induction r using WellFounded.induction (measure (fun r : Fin n → ℝ => (supp r).card)).wf with
  | h r ih =>
    by_cases he : (supp r).Nonempty
    · obtain ⟨k,hk,hmin⟩ := Finset.exists_min_image (supp r) r he
      have hp := supp_iff.mp hk
      let q := fun i => max (r i-r k) 0
      have ht : supp q ⊂ supp r := by
        refine ⟨fun i hi => supp_iff.mpr ?_,fun hh => ?_⟩
        · by_contra! hn
          exact (supp_iff.mp hi).not_ge (max_le (by linarith) le_rfl)
        · simpa [supp_iff,q] using hh hk
      obtain ⟨p⟩ := ih q (Finset.card_lt_card ht) (fun i => le_max_right _ _)
      refine ⟨⟨fun B => p.w B+if B=supp r then r k else 0,fun B => add_nonneg (p.nn B)
        (by split <;> linarith),?_,?_⟩⟩
      · intro i
        rw [show (∑ B : Finset (Fin n), if i ∈ B then p.w B+(if B=supp r then r k else 0) else 0) =
          (∑ B : Finset (Fin n), if i ∈ B then p.w B else 0) +
          ∑ B : Finset (Fin n), if B=supp r then (if i ∈ B then r k else 0) else 0 by
          rw [←Finset.sum_add_distrib];exact Finset.sum_congr rfl fun B _ => by split_ifs <;> ring]
        rw [p.rep,Finset.sum_ite_eq',if_pos (Finset.mem_univ _)]
        by_cases hi : i ∈ supp r
        · rw [if_pos hi,show q i=r i-r k from max_eq_left (sub_nonneg.mpr (hmin _ hi))];ring
        have z := le_antisymm (not_lt.mp (mt supp_iff.mpr hi)) (hr i)
        simp [q,z,hi,hp.le]
      intro B hB i hi j hij
      by_cases e : B=supp r
      · subst B;exact supp_iff.mpr ((supp_iff.mp hi).trans_le hij)
      rw [if_neg e,add_zero] at hB
      exact p.up B hB i hi j (max_le_max (sub_le_sub_right hij _) le_rfl)
    refine ⟨⟨fun _ => 0,fun _ => le_rfl,fun i => ?_,fun B h => by exact False.elim (lt_irrefl _ h)⟩⟩
    have hi : r i ≤ 0 := le_of_not_gt fun h => he ⟨i,supp_iff.mpr h⟩
    simp [le_antisymm hi (hr i)]

lemma capacity (hq : Quality D x) (j : Fin n) (B : Finset (Fin n)) :
    (1-1/Real.exp 1) * (∑ i ∈ B, x.edge i j) ≤ passiveRate x j * chance D x j B := by
  let y := ∑ i ∈ B, x.edge i j
  let p := passiveRate x j
  let t := ∑ a ∈ candidates x j B, aRate D x a/dm D x a
  have hy : 0 ≤ y := Finset.sum_nonneg fun i _ => hq.edge i j
  have hp : y ≤ p := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B)
    (fun i _ _ => hq.edge i j)).trans (hq.incoming_le j)
  have ht : y ≤ p*t := hq.mass j B
  change _*y ≤ p*(1-Real.exp (-t))
  rcases (hy.trans hp).eq_or_lt with he|he
  · have : y=0 := by linarith
    rw [←he,this];ring_nf;exact le_rfl
  have h1 : 0 ≤ y/p := div_nonneg hy he.le
  have h2 : y/p ≤ 1 := (div_le_one he).mpr hp
  have h3 : y/p ≤ t := (div_le_iff₀ he).mpr (by rw [mul_comm];exact ht)
  have h4 := convexOn_exp.2 (Set.mem_univ (-1:ℝ)) (Set.mem_univ (0:ℝ)) h1 (sub_nonneg.mpr h2)
    (by ring)
  simp only [smul_eq_mul,mul_neg,mul_one,mul_zero,add_zero,Real.exp_neg,Real.exp_zero] at h4
  have he' : (1-1/Real.exp 1)*(y/p) ≤ 1-Real.exp (-t) := by
    rw [one_div]
    linarith [Real.exp_le_exp.mpr (neg_le_neg h3),Real.exp_neg (y/p)]
  rw [←mul_div_assoc,div_le_iff₀ he,mul_comm _ p] at he'
  exact he'
end Pot
end DynCore
end
end
section
open DynStochMatching.Reward
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Classical
noncomputable section
namespace DynCore
namespace Pot
set_option linter.all false
set_option maxHeartbeats 1100000
variable {n : ℕ} {D : Instance n} {x : Flow n} {A : Finset (Active n)} {a : Active n}

def rwd (D : Instance n) (x : Flow n) (j i : Fin n) :=
  if 0 < x.edge i j then D.reward i j else 0

lemma repr (hq : Quality D x) (j : Fin n) (p : Split (rwd D x j)) :
    (1-1/Real.exp 1) * (∑ i, D.reward i j * x.edge i j) ≤
      ∑ B, p.w B * (passiveRate x j * chance D x j B) := by
  have eq (i) : D.reward i j * x.edge i j =
      ∑ B : Finset (Fin n), if i ∈ B then p.w B*x.edge i j else 0 := by
    have h1 := congrArg (fun r => r*x.edge i j) (p.rep i)
    simp only [Finset.sum_mul,ite_mul,zero_mul] at h1
    rw [h1]
    by_cases h : 0 < x.edge i j
    · simp [rwd,h]
    rw [le_antisymm (not_lt.mp h) (hq.edge i j)];ring
  simp_rw [eq]
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_le_sum fun B _ => ?_
  rw [←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,←Finset.mul_sum,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (capacity hq j B) (p.nn B)

end Pot
open Pot in
theorem layers {n : ℕ} {D : Instance n} {x : Flow n} (hq : Quality D x) :
    Nonempty (Layers D x) := by
  have ex (j : Fin n) : Nonempty (Split (rwd D x j)) := by
    apply split_exists
    intro i
    unfold rwd
    split
    · exact hq.reward i j (by assumption)
    exact le_rfl
  let p := fun j => Classical.choice (ex j)
  refine ⟨⟨fun j => (p j).w,fun j => (p j).nn,?_,?_⟩⟩
  · intro j i hij U he
    have e : D.reward i j = rwd D x j i := (if_pos hij).symm
    rw [e,←(p j).rep i]
    apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U)
      (f:=fun B => if i ∈ B then (p j).w B else 0)
      (fun B _ _ => by split;exact (p j).nn B;exact le_rfl))
    refine Finset.sum_le_sum fun B hb => ?_
    obtain ⟨m,hm,hp,hle⟩ := he B hb
    rcases ((p j).nn B).eq_or_lt with ht|ht
    · simp [←ht]
    rw [if_pos ((p j).up _ ht m hm i (by simpa [rwd,hp,hij] using hle))]
  unfold flowReward
  rw [Finset.sum_comm,Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => repr hq j (p j)
end DynCore
end
end
section
open MeasureTheory Filter Topology
open scoped ENNReal Classical
open DynStochMatching.Reward
namespace DynCore
set_option linter.all false
set_option maxHeartbeats 1000000

theorem algorithm_lower {n : ℕ} {D : Instance n} {x : Flow n}
    (hn : 0 < n) (hq : Quality D x) (h : admissible D (compatibilityPolicy D x))
    (hg : OfferGain D x) (hb : OfferBound D x) :
    (((1 - 1 / Real.exp 1) * flowReward D x : ℝ) : EReal) ≤ averageReward D (compatibilityPolicy D x) := by
  obtain ⟨L⟩ := layers hq
  let g := fun ε : ℝ => ∑ j, ∑ B, L.w j B * (passiveRate x j * (chance D x j B - ε))
  have ht : Tendsto g (𝓝[>] (0:ℝ)) (𝓝 (g 0)) := by
    have hc : Continuous g := by unfold g;fun_prop
    exact hc.continuousWithinAt
  apply le_trans (b:=((g 0 : ℝ) : EReal))
  · rw [EReal.coe_le_coe_iff]
    simpa [g] using L.total
  apply le_of_tendsto (EReal.tendsto_coe.mpr ht)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  choose c hc using fun j B => hb j B ε hε
  apply lower_avg hn h (c:=∑ j, ∑ B, L.w j B * c j B)
  intro T hT
  apply le_trans _ (add_le_add (hg L T hT) le_rfl)
  unfold g
  simp only [Finset.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun B _ => ?_
  rw [mul_assoc,←mul_add]
  exact mul_le_mul_of_nonneg_left (hc j B T hT) (L.nonneg j B)
end DynCore
end
section
open DynStochMatching.Reward
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Classical
noncomputable section
namespace DynCore
namespace Pot
set_option linter.all false
set_option maxHeartbeats 1100000
variable {n : ℕ} {D : Instance n} {x : Flow n} {A : Finset (Active n)} {a : Active n}

def base (d t : ℝ) := 1 - Real.exp (-d*t)
def coord (b d : ℝ) (k : ℕ) (t : ℝ) := Real.exp (-(b/d)*base d t) * base d t ^ k

lemma diff (b d : ℝ) (hd : 0 < d) (k : ℕ) (t : ℝ) :
    HasDerivAt (coord b d k)
      (b*(coord b d (k+1) t-coord b d k t) +
       d*k*(coord b d (k-1) t-coord b d k t)) t := by
  have ht : HasDerivAt (base d) (d*(1-base d t)) t := by
    unfold base
    simpa [mul_comm] using (((hasDerivAt_id' t).const_mul (-d)).exp.const_sub (1:ℝ))
  have he := ((ht.const_mul (-(b/d))).exp).mul (ht.pow k)
  convert! he using 1
  unfold coord
  cases k with
  | zero => simp;field_simp;ring
  | succ k => simp only [Nat.succ_sub_one,Nat.cast_succ,pow_succ,Pi.mul_apply,Pi.pow_apply];field_simp;ring

lemma base_range {d t : ℝ} (hd : 0 < d) (ht : 0 ≤ t) :
    0 ≤ base d t ∧ base d t ≤ 1 := by
  unfold base
  exact ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)),
    sub_le_self _ (Real.exp_pos _).le⟩

lemma coord_range {d b t : ℝ} (hb : 0 ≤ b) (hd : 0 < d) (ht : 0 ≤ t) (k : ℕ) :
    0 ≤ coord b d k t ∧ coord b d k t ≤ 1 := by
  obtain ⟨a,c⟩ := base_range hd ht
  unfold coord
  exact ⟨by positivity, mul_le_one₀ (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_nonneg hb hd.le)) a))
      (pow_nonneg a _) (pow_le_one₀ a c)⟩

def prob (D : Instance n) (x : Flow n) (A : Finset (Active n)) (z : AState n) (t : ℝ) :=
  ∏ a ∈ A, coord (aRate D x a) (dm D x a) (z a) t
def part (D : Instance n) (x : Flow n) (A : Finset (Active n)) (z : AState n) (a : Active n) (t : ℝ) :=
  aRate D x a * (prob D x A (incr z a) t-prob D x A z t) +
  dm D x a * z a * (prob D x A (decr z a) t-prob D x A z t)

lemma pos_birth (D : Instance n) (x : Flow n) (a : Active n) : 0 ≤ aRate D x a :=
  mul_nonneg (D.positive _).le ENNReal.toReal_nonneg

lemma pos_death (hq : Quality D x) (j : Fin n) (B : Finset (Fin n)) (ha : a ∈ candidates x j B) :
    0 < dm D x a := by
  have hl := (Finset.mem_filter.mp ha).2.2.1
  have hm : (support x a.1)[a.2.val] ∈ support x a.1 := List.getElem_mem hl
  have e : 0 < x.edge a.1 (support x a.1)[a.2.val] := by
    have eq (i j : Fin n) : j ∈ support x i ↔ 0 < x.edge i j := by simp [support]
    exact (eq _ _).mp hm
  refine add_pos_of_pos_of_nonneg (hq.death _ _ e) (Finset.sum_nonneg ?_)
  intro i _
  exact (show 0 ≤ incoming x i from Finset.sum_nonneg fun r _ => hq.edge r i).trans (hq.incoming_le i)

lemma outside (D : Instance n) (x : Flow n) (z : AState n) (ha : a ∉ A) :
    prob D x A (incr z a) = prob D x A z ∧ prob D x A (decr z a) = prob D x A z := by
  constructor <;> ext t <;> apply Finset.prod_congr rfl <;> intro i hi <;>
    simp [decr,incr,show i ≠ a by rintro rfl;contradiction]

lemma deriv (D : Instance n) (x : Flow n) (ha : ∀ a ∈ A, 0 < dm D x a)
    (z : AState n) (t : ℝ) : HasDerivAt (prob D x A z) (∑ a, part D x A z a t) t := by
  have hp := HasDerivAt.fun_finsetProd (u:=A)
    (f:=fun a => coord (aRate D x a) (dm D x a) (z a))
    (f':=fun a => aRate D x a * (coord (aRate D x a) (dm D x a) (z a+1) t -
      coord (aRate D x a) (dm D x a) (z a) t) + dm D x a*z a*
      (coord (aRate D x a) (dm D x a) (z a-1) t - coord (aRate D x a) (dm D x a) (z a) t))
    (fun a h => diff _ _ (ha a h) _ t)
  convert! hp using 1
  rw [←Finset.sum_subset (Finset.subset_univ A) (f:=fun a => part D x A z a t)
    (fun i _ hi => by simp [part,(outside D x z hi).1,(outside D x z hi).2])]
  apply Finset.sum_congr rfl
  intro i hi
  have e (u : AState n) (h : ∀ j, j ≠ i → u j=z j) : prob D x A u t =
      prob D x (A.erase i) z t * coord (aRate D x i) (dm D x i) (u i) t := by
    rw [prob,←Finset.prod_erase_mul _ _ hi]
    congr 1
    exact Finset.prod_congr rfl fun j hj => by rw [h j (Finset.mem_erase.mp hj).1]
  rw [part,e (incr z i) (by intros;simp [incr, *]),e (decr z i) (by intros;simp [decr, *]),e z (by simp)]
  simp only [smul_eq_mul,incr,decr,Function.update_self,prob];ring
end Pot
end DynCore
end
end
section
open DynStochMatching.Reward
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Classical
noncomputable section
namespace DynCore
namespace Pot
set_option linter.all false
set_option maxHeartbeats 1100000
variable {n : ℕ} {D : Instance n} {x : Flow n} {A : Finset (Active n)} {a : Active n}

variable {t H : ℝ}

lemma prob_nn (hd : ∀ a ∈ A, 0 < dm D x a) (z : AState n) (ht : 0 ≤ t) :
    0 ≤ prob D x A z t :=
  Finset.prod_nonneg fun i hi => (coord_range (pos_birth _ _ i) (hd _ hi) ht _).1

lemma prob_one (hd : ∀ a ∈ A, 0 < dm D x a) (z : AState n) (ht : 0 ≤ t) :
    prob D x A z t ≤ 1 :=
  Finset.prod_le_one (fun i hi => (coord_range (pos_birth _ _ i) (hd _ hi) ht _).1)
    (fun i hi => (coord_range (pos_birth _ _ i) (hd _ hi) ht _).2)

lemma prob_anti (hd : ∀ a ∈ A, 0 < dm D x a) {z w : AState n} (he : w ≤ z) (ht : 0 ≤ t) :
    prob D x A z t ≤ prob D x A w t := by
  apply Finset.prod_le_prod (fun i hi => (coord_range (pos_birth _ _ i) (hd _ hi) ht _).1)
  intro i hi
  have p := base_range (hd _ hi) ht
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one p.1 p.2 (he i)) (Real.exp_pos _).le

lemma prob_zero (D : Instance n) (x : Flow n) (A : Finset (Active n)) (z : AState n) :
    prob D x A z 0 = 1 - (if keepSet A z then (1:ℝ) else 0) := by
  by_cases e : keepSet A z
  · rw [if_pos e,sub_self]
    obtain ⟨i,hi,he⟩ := e
    exact Finset.prod_eq_zero hi (by simp [coord,base,zero_pow he.ne'])
  rw [if_neg e,sub_zero]
  apply Finset.prod_eq_one
  intro i hi
  have ht : z i=0 := Nat.eq_zero_of_not_pos fun h => e ⟨i,hi,h⟩
  simp [coord,base,ht]

lemma prob_limit (hd : ∀ a ∈ A, 0 < dm D x a) :
    Tendsto (prob D x A 0) atTop (𝓝 (Real.exp (-(∑ a ∈ A, aRate D x a/dm D x a)))) := by
  simp only [prob,coord,Pi.zero_apply,pow_zero,mul_one,←Finset.sum_neg_distrib,Real.exp_sum]
  apply tendsto_finsetProd
  intro i hi
  have ht : Tendsto (fun t : ℝ => -(dm D x i)*t) atTop atBot :=
    tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos (hd _ hi))
  have he : Tendsto (base (dm D x i)) atTop (𝓝 1) := by
    unfold base
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub (Real.tendsto_exp_atBot.comp ht)
  unfold coord
  simpa using ((he.const_mul (-(aRate D x i/dm D x i))).rexp)

lemma cont (D : Instance n) (x : Flow n) (A : Finset (Active n)) (z : AState n) :
    Continuous (prob D x A z) := by unfold prob coord base;fun_prop

def V (D : Instance n) (x : Flow n) (A : Finset (Active n)) (H : ℝ) (z : AState n) :=
  ∫ t in (0:ℝ)..H, prob D x A z t

lemma bound (hd : ∀ a ∈ A, 0 < dm D x a) (h : 0 ≤ H) (z : AState n) :
    0 ≤ V D x A H z ∧ V D x A H z ≤ H := by
  refine ⟨intervalIntegral.integral_nonneg h (fun _ ht => prob_nn hd z ht.1),?_⟩
  have he := intervalIntegral.integral_mono_on (μ:=volume) h
    ((cont D x A z).intervalIntegrable _ _) (intervalIntegrable_const (c:=(1:ℝ)))
    (fun t ht => prob_one hd z ht.1)
  simpa [V] using he

lemma mono (hd : ∀ a ∈ A, 0 < dm D x a) (h : 0 ≤ H) (z : AState n) (i : Active n) :
    V D x A H z ≤ V D x A H (decr z i) := by
  have hl : decr z i ≤ z := by
    intro j;by_cases he : j=i
    · subst j;simp [decr]
    simp [decr,he]
  exact intervalIntegral.integral_mono_on h
    ((cont _ _ _ _).intervalIntegrable _ _) ((cont _ _ _ _).intervalIntegrable _ _)
    fun t ht => prob_anti hd hl ht.1
end Pot
end DynCore
end
end
section
open DynStochMatching.Reward
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Classical
noncomputable section
namespace DynCore
namespace Pot
set_option linter.all false
set_option maxHeartbeats 1100000
variable {n : ℕ} {D : Instance n} {x : Flow n} {A : Finset (Active n)} {a : Active n}

lemma generator (hd : ∀ a ∈ A, 0 < dm D x a) (z : AState n) (H : ℝ) :
    (∑ a, aRate D x a * (V D x A H (incr z a) - V D x A H z)) +
      (∑ a, dm D x a * z a * (V D x A H (decr z a) - V D x A H z)) =
      prob D x A z H - prob D x A z 0 := by
  have pc (i) : Continuous (part D x A z i) :=
    (continuous_const.mul ((cont _ _ _ _).sub (cont _ _ _ _))).add
      (continuous_const.mul ((cont _ _ _ _).sub (cont _ _ _ _)))
  have sc : Continuous (fun t => ∑ i, part D x A z i t) := continuous_finsetSum _ fun i _ => pc i
  rw [←intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => deriv D x hd z t)
      (sc.intervalIntegrable 0 H),intervalIntegral.integral_finsetSum (f:=part D x A z)
        (fun i _ => (pc i).intervalIntegrable _ _),←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have h1 := cont D x A (incr z i)
  have h2 := cont D x A (decr z i)
  have h3 := cont D x A z
  unfold V part
  rw [intervalIntegral.integral_add
      (f:=fun t => aRate D x i*(prob D x A (incr z i) t-prob D x A z t))
      (g:=fun t => dm D x i*z i*(prob D x A (decr z i) t-prob D x A z t))
      ((continuous_const.mul (h1.sub h3)).intervalIntegrable _ _)
      ((continuous_const.mul (h2.sub h3)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (h1.intervalIntegrable _ _) (h3.intervalIntegrable _ _),
    intervalIntegral.integral_sub (h2.intervalIntegrable _ _) (h3.intervalIntegrable _ _)]

end Pot

theorem potential {n : ℕ} {D : Instance n} {x : Flow n} (hq : Quality D x) (j : Fin n)
    (B : Finset (Fin n)) (ε : ℝ) (hε : 0 < ε) : Nonempty (Potential D x j B ε) := by
  let A := candidates x j B
  have hd : ∀ a ∈ A, 0 < dm D x a := fun _ ha => Pot.pos_death hq j B ha
  let L := Real.exp (-(∑ a ∈ A, aRate D x a / dm D x a))
  obtain ⟨H,hH,he⟩ := ((eventually_ge_atTop (0:ℝ)).and
    ((Pot.prob_limit hd).eventually (gt_mem_nhds (show L < L + ε by linarith)))).exists
  refine ⟨⟨Pot.V D x A H,H,Pot.bound hd hH,Pot.mono hd hH,?_,?_⟩⟩
  · intro z a ha
    unfold Pot.V;rw [(Pot.outside D x z ha).2]
  intro z
  rw [Pot.generator hd,Pot.prob_zero]
  have hu : Pot.prob D x A z H ≤ L+ε := (Pot.prob_anti hd
    (show (0:AState n) ≤ z from fun i => Nat.zero_le _) hH).trans he.le
  change _ ≤ (if keepSet A z then (1:ℝ) else 0) + ε - (1-L)
  linarith
end DynCore
end
end
section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical
namespace DynCore
open DynStochMatching.Reward
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1000000
noncomputable section

namespace Chrono
variable {n : ℕ} {D : Instance n} {x : Flow n} {ω : RandomSeeds} {t T ε : ℝ}
  {j : Fin n} {B : Finset (Fin n)}

def up (P : Potential D x j B ε) (a : Active n) (z : AState n) := P.V (incr z a) - P.V z
def down (P : Potential D x j B ε) (a : Active n) (z : AState n) := P.V (decr z a) - P.V z
def slip (P : Potential D x j B ε) (m : Fin n) (a : Active n) (z : AState n) :=
  if m ∈ compatibility x a.1 a.2.val ∧ 0 < z a then down P a z else 0
def toll (P : Potential D x j B ε) (m : Fin n) (z : AState n) := ∑ a, slip P m a z

def actPrice (P : Potential D x j B ε) (a : Active n) (ω : RandomSeeds) (k : ℕ) :=
  if tag D x ω k a then up P a (stock D x (arr D ω k) ω) else 0
def passPrice (P : Potential D x j B ε) (m : Fin n) (ω : RandomSeeds) (k : ℕ) :=
  if kind D ω k = some m ∧ agentLabel D x ω k = .passive then toll P m (stock D x (arr D ω k) ω) else 0
def diePrice (P : Potential D x j B ε) (a : Active n) (ω : RandomSeeds) (k : ℕ) :=
  if AQ D x a k (dep D ω k) ω then down P a (stock D x (dep D ω k) ω) else 0

lemma slip_nonneg (P : Potential D x j B ε) (m : Fin n) (a : Active n) (z : AState n) :
    0 ≤ slip P m a z := by
  unfold slip;split
  · exact sub_nonneg.mpr (P.mono z a)
  exact le_rfl

lemma tag_decl {k : ℕ} {i : Fin n} {l : ℕ} (hi : kind D ω k = some i)
    (he : agentLabel D x ω k = .active l) : ∃ a, tag D x ω k a :=
  ⟨(i,⟨l,(label_bound hi he).2⟩),hi,he⟩

lemma birth_price (P : Potential D x j B ε) (hq : Quality D x) (h : Path D ω)
    (hf : feasiblePath D (cp D x) ω) (k : ℕ) :
    P.V (role (tag D x ω) (postPool D (cp D x) ω (arr D ω k))) - P.V (stock D x (arr D ω k) ω)
    ≤ (∑ a, actPrice P a ω k) + ∑ m, passPrice P m ω k := by
  obtain ⟨m,hm⟩ := h.typ k
  by_cases ha : ∃ a, tag D x ω k a
  · obtain ⟨a,ha⟩ := ha
    have hn : agentLabel D x ω k ≠ .passive := by simp [ha.2]
    rw [post_birth h hq hf (no_picked hn),role_insert (pool_miss h _ k) (tag_only ha),
      Finset.sum_eq_single a]
    · simp [actPrice,passPrice,ha,hn,up,stock_eq h]
    · exact fun b _ hb => if_neg (fun h' => hb ((tag_only ha b).mp h'))
    simp
  have hn : (∑ a, actPrice P a ω k) = 0 :=
    Finset.sum_eq_zero fun a _ => if_neg fun hh => ha ⟨a,hh⟩
  rw [hn,zero_add]
  by_cases hp : agentLabel D x ω k = .passive
  · have he : (∑ i, passPrice P i ω k) = toll P m (stock D x (arr D ω k) ω) := by
      simp [passPrice,hm,hp]
    rw [he]
    rcases choose_spec D x ω k hp with ⟨he,_⟩|⟨u,he,hu,hg⟩
    · rw [post_birth h hq hf he,role_skip _ _ _ (not_exists.mp ha),←stock_eq h,sub_self]
      exact Finset.sum_nonneg fun a _ => slip_nonneg _ _ _ _
    obtain ⟨hu',a,hat,hc⟩ := (cand_iff h hm).mp hu
    rw [post_hit h hq hf he hu.1,role_erase hu' (tag_only hat),←stock_eq h]
    have hz : 0 < stock D x (arr D ω k) ω a := by
      rw [stock_eq h];exact Finset.card_pos.mpr ⟨u,Finset.mem_filter.mpr ⟨hu',hat⟩⟩
    refine le_trans ?_ (Finset.single_le_sum (f:=fun a => slip P m a (stock D x (arr D ω k) ω))
      (fun _ _ => slip_nonneg P m _ _) (Finset.mem_univ a))
    rw [slip,if_pos ⟨hc,hz⟩];exact le_rfl
  rw [post_birth h hq hf (no_picked hp),role_skip _ _ _ (not_exists.mp ha),←stock_eq h]
  simp [passPrice,hp]

lemma die_zero (P : Potential D x j B ε) (h : Path D ω) (k : ℕ) (a : Active n) :
    pulse D ω T (dep D ω) (diePrice P a ω) (arr D ω k) = 0 := by
  refine Finset.sum_eq_zero fun m _ => ?_
  split
  · rename_i he
    have e : m=k := by_contra fun hn => h.dep_arr m k hn he
    subst m;simp [diePrice,AQ,Live,he]
  rfl

lemma aq_mem (h : Path D ω) (x : Flow n) (k : ℕ) (a : Active n) (t : ℝ) :
    AQ D x a k t ω ↔ k ∈ livePool D (cp D x) ω t ∧ tag D x ω k a := by
  unfold AQ Live tag;rw [h.livePool];tauto

lemma price_bound (P : Potential D x j B ε) (hq : Quality D x) (h : Path D ω)
    (hf : feasiblePath D (cp D x) ω) (ht : 0 ≤ t) (ht' : t ≤ T) :
    P.V (role (tag D x ω) (postPool D (cp D x) ω t)) -
      P.V (role (tag D x ω) (livePool D (cp D x) ω t)) ≤
    (∑ a, pulse D ω T (arr D ω) (actPrice P a ω) t) +
      (∑ m, pulse D ω T (arr D ω) (passPrice P m ω) t) +
      (∑ a, pulse D ω T (dep D ω) (diePrice P a ω) t) := by
  rw [←stock_eq h]
  by_cases ha : ∃ k, arr D ω k = t
  · obtain ⟨k,rfl⟩ := ha
    simp only [die_zero P h,Finset.sum_const_zero,add_zero,
      fun Y => pulse_one h.strict.injective Y (h.mem_born.mpr ht')]
    exact birth_price P hq h hf k
  rw [post_stock h hq hf ht, act_empty h hf ht ha]
  have h0 (S : Finset ℕ) : Fire.left S ∅ = S := by
    apply Finset.filter_true_of_mem;intro k _;simp [Fire.free]
  rw [h0]
  simp only [fun Y => pulse_none D ω Y T ha,Finset.sum_const_zero,zero_add]
  by_cases hd : ∃ k, dep D ω k = t
  · obtain ⟨k,rfl⟩ := hd
    have hk : arr D ω k < dep D ω k := (dep_ge D h.pos k).lt_of_ne fun e => ha ⟨k,e⟩
    rw [pool_depart h _ hk]
    simp only [fun Y => pulse_dep h Y ht']
    have hnn : 0 ≤ ∑ a, diePrice P a ω k := by
      apply Finset.sum_nonneg;intro a _
      unfold diePrice;split
      · exact sub_nonneg.mpr (P.mono _ _)
      exact le_rfl
    by_cases he : k ∈ livePool D (cp D x) ω (dep D ω k)
    · by_cases hv : ∃ a, tag D x ω k a
      · obtain ⟨a,hv⟩ := hv
        rw [role_erase he (tag_only hv),←stock_eq h,Finset.sum_eq_single a]
        · rw [diePrice,if_pos ((aq_mem h _ _ _ _).mpr ⟨he,hv⟩)];exact le_rfl
        · exact fun b _ hb => if_neg fun hb' => hb
            ((tag_only hv b).mp ((aq_mem h _ _ _ _).mp hb').2)
        simp
      rw [role_skip_erase _ _ _ (not_exists.mp hv),←stock_eq h,sub_self];exact hnn
    · rw [Finset.erase_eq_of_notMem he,←stock_eq h,sub_self];exact hnn
  rw [pool_none h _ (not_or.mpr ⟨ha,hd⟩),←stock_eq h,sub_self]
  simp [fun Y => pulse_none D ω Y T hd]

def cost (P : Potential D x j B ε) (T : ℝ) (ω : RandomSeeds) :=
  (∑ a : Active n, tally D T (fun k ω => kind D ω k = some a.1 ∧
    agentLabel D x ω k = .active a.2.val ∧ arr D ω k ≤ T)
    (fun k ω => up P a (stock D x (arr D ω k) ω)) ω) +
  (∑ m, tally D T (fun k ω => kind D ω k = some m ∧
    agentLabel D x ω k = .passive ∧ arr D ω k ≤ T)
    (fun k ω => toll P m (stock D x (arr D ω k) ω)) ω) +
  ∑ a, tally D T (fun k ω => AQ D x a k (dep D ω k) ω ∧ dep D ω k ≤ T)
    (fun k ω => down P a (stock D x (dep D ω k) ω)) ω

def slope (P : Potential D x j B ε) (z : AState n) :=
  (∑ a, aRate D x a * up P a z) +
  (∑ m, labelRate D x m .passive * toll P m z) +
  ∑ a, μ D a.1 * (z a : ℝ) * down P a z

lemma cost_lower (P : Potential D x j B ε) (hq : Quality D x) (h : Path D ω)
    (hf : feasiblePath D (cp D x) ω) (hT : 0 ≤ T) : -P.R ≤ cost P T ω := by
  have hs := Finset.sum_le_sum (s:=history D (cp D x) ω T) fun t ht =>
    price_bound P hq h hf ((hist_mem h hf hT).mp ht).1.le ((hist_mem h hf hT).mp ht).2.1
  rw [telescope h hf hT (fun S => P.V (role (tag D x ω) S)),
    Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_comm,
    Finset.sum_comm (s:=history D (cp D x) ω T),Finset.sum_comm (s:=history D (cp D x) ω T)] at hs
  refine le_trans (le_trans (show -P.R ≤ P.V (role (tag D x ω) (postPool D (cp D x) ω T)) -
    P.V (role (tag D x ω) ∅) by
    linarith [(P.bound (role (tag D x ω) (postPool D (cp D x) ω T))).1,
      (P.bound (role (tag D x ω) ∅)).2]) hs) ?_
  apply le_of_eq
  unfold cost
  have ha (k) : 0 < arr D ω k ∧ event D ω (arr D ω k) := ⟨h.birth _,.inl ⟨k,rfl⟩⟩
  have hd (k) : 0 < dep D ω k ∧ event D ω (dep D ω k) :=
    ⟨(h.birth k).trans_le (dep_ge D h.pos k),.inr ⟨k,rfl⟩⟩
  simp_rw [pulse_sum h hf hT (arr D ω) ha,pulse_sum h hf hT (dep D ω) hd]
  unfold tally actPrice passPrice diePrice tag
  congr 1
  · congr 1
    all_goals
      apply Finset.sum_congr rfl;intro i _
      apply Finset.sum_congr rfl;intro k hk
      split_ifs <;> first | rfl | tauto
  apply Finset.sum_congr rfl;intro i _
  apply Finset.sum_congr rfl;intro k hk
  split_ifs <;> first | rfl | tauto

lemma slope_upper (P : Potential D x j B ε) (hq : Quality D x) (z : AState n) :
    slope P z ≤ hit x j B z + ε - chance D x j B := by
  have hp (m) : 0 ≤ passiveRate x m := (hq.passive m) ▸ labelRate_nonneg D x m .passive
  have h (a : Active n) :
      (∑ m, passiveRate x m * slip P m a z) + μ D a.1 * (z a : ℝ) * down P a z ≤
      dm D x a * (z a : ℝ) * down P a z := by
    unfold dm decompositionDenominator μ
    rw [add_mul,add_mul,add_comm,add_le_add_iff_left,Finset.sum_mul,Finset.sum_mul]
    rw [← Finset.sum_filter_of_ne (p:=fun m => m ∈ compatibility x a.1 a.2.val)
      (s:=Finset.univ) (f:=fun m => passiveRate x m * slip P m a z)
      (fun m _ hm => by by_contra hh;simp [slip,hh] at hm), Finset.filter_mem_eq_inter, Finset.univ_inter]
    refine Finset.sum_le_sum fun m hm => ?_
    unfold slip
    by_cases e : 0 < z a
    · rw [if_pos ⟨hm,e⟩,mul_assoc]
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (sub_nonneg.mpr (P.mono z a))
        (by exact_mod_cast e)) (hp m)
    rw [if_neg (fun he => e he.2),mul_zero]
    exact mul_nonneg (mul_nonneg (hp _) (Nat.cast_nonneg _)) (sub_nonneg.mpr (P.mono z a))
  refine le_trans ?_ (P.gen z)
  unfold slope toll
  simp_rw [hq.passive,Finset.mul_sum]
  rw [add_assoc,Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)
      (f:=fun m a => passiveRate x m * slip P m a z),←Finset.sum_add_distrib]
  exact add_le_add le_rfl (Finset.sum_le_sum fun a _ => h a)

lemma transfer_cost (P : Potential D x j B ε) (hn : 0 < n)
    (h : admissible D (cp D x)) (T : ℝ) :
    Transfer T (cost P T) (fun p => slope P (stock D x p.1 p.2)) := by
  have hp := stock_predict hn h
  have hd (a : Active n) (z : AState n) : |down P a z| ≤ P.R := by
    rw [down,abs_of_nonneg (sub_nonneg.mpr (P.mono _ _))]
    exact (sub_le_self _ (P.bound z).1).trans (P.bound _).2
  apply Transfer.add
  · apply Transfer.add
    · exact Transfer.sum fun a => transfer_label T x a.1 (.active a.2.val) (hp.comp (up P a))
        ⟨P.R,fun t ω => by
          unfold up;rw [abs_sub_le_iff]
          exact ⟨(sub_le_self _ (P.bound _).1).trans (P.bound _).2,
            (sub_le_self _ (P.bound _).1).trans (P.bound _).2⟩⟩
    apply Transfer.sum; intro m
    apply transfer_label T x m .passive (hp.comp (toll P m))
    refine ⟨∑ _a : Active n, P.R,fun t ω => ?_⟩
    unfold toll
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun a _ => ?_)
    unfold slip;split
    · exact hd a _
    rw [abs_zero];exact (P.bound 0).1.trans (P.bound 0).2
  apply Transfer.sum;intro a
  refine (transfer_death (Q:=AQ D x a) T a.1 (hp.comp (down P a))
    ⟨P.R,fun t ω => hd a _⟩ (aq_predict hn h a)
    (fun _ _ _ e => ⟨e.1.1,e.1.2.1,e.1.2.2.1⟩)).congr EventuallyEq.rfl ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (path_ae D hn)] with p hω
  change Path D p.2 at hω
  simp only [stock_eq hω,aq_count hω,ENNReal.toReal_natCast]

lemma offer_lower (P : Potential D x j B ε) (hn : 0 < n) (hq : Quality D x)
    (h : admissible D (cp D x)) (hT : 0 < T) :
    passiveRate x j * (chance D x j B - ε) * T ≤
      (∫ ω, offered D x j B T ω ∂seedLaw) + passiveRate x j * P.R := by
  have r := transfer_cost P hn h T
  have a := transfer_label T x j .passive ((stock_predict hn h).comp (hit x j B))
    ⟨1, by intros;unfold hit;split <;> norm_num⟩
  rw [hq.passive] at a
  have hp : 0 ≤ passiveRate x j := (hq.passive j) ▸ labelRate_nonneg D x j .passive
  have hl : -P.R ≤ ∫ ω, cost P T ω ∂seedLaw := by
    have e : (∫ _ : RandomSeeds, -P.R ∂seedLaw) = -P.R := by simp
    refine le_trans e.ge (integral_mono_ae (integrable_const _) r.lhs ?_)
    filter_upwards [path_ae D hn,h.2.2] with ω hω hf using cost_lower P hq hω hf hT.le
  rw [r.eq] at hl
  have hs : (∫ p, passiveRate x j * slope P (stock D x p.1 p.2) +
      passiveRate x j * (chance D x j B - ε) ∂span T) ≤
      ∫ ω, offered D x j B T ω ∂seedLaw := by
    refine le_trans ?_ a.eq.ge
    refine integral_mono ((r.rhs.const_mul _).add (integrable_const _)) a.rhs ?_
    intro p;dsimp only [Pi.add_apply]
    rw [←mul_add]
    apply mul_le_mul_of_nonneg_left _ hp
    have := slope_upper P hq (stock D x p.1 p.2);linarith
  rw [integral_add (r.rhs.const_mul _) (integrable_const _),integral_const_mul,
    span_const _ hT.le] at hs
  linarith [mul_le_mul_of_nonneg_left hl hp]

end Chrono

theorem offerBound {n : ℕ} {D : Instance n} {x : Flow n} (hn : 0 < n) (hq : Quality D x)
    (h : admissible D (compatibilityPolicy D x)) : OfferBound D x := by
  intro j B ε hε
  obtain ⟨P⟩ := potential hq j B ε hε
  exact ⟨passiveRate x j * P.R, fun _ hT => Chrono.offer_lower P hn hq h hT⟩
end
end DynCore
end
section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical
namespace DynCore
open DynStochMatching.Reward
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1000000
noncomputable section
variable {n : ℕ} {D : Instance n} {x : Flow n} {ω : RandomSeeds} {T t : ℝ}
namespace Chrono

def ticket (D : Instance n) (x : Flow n) (ω : RandomSeeds) (j : Fin n) (B : Finset (Fin n)) (k : ℕ) :=
  if kind D ω k = some j ∧ agentLabel D x ω k = .passive then
    hit x j B (stock D x (arr D ω k) ω) else 0

lemma offered_eq (h : Path D ω) (hf : feasiblePath D (cp D x) ω) (hT : 0 ≤ T)
    (j : Fin n) (B : Finset (Fin n)) :
    offered D x j B T ω =
      ∑ t ∈ history D (cp D x) ω T, pulse D ω T (arr D ω) (ticket D x ω j B) t := by
  rw [pulse_sum h hf hT _ (fun k => ⟨h.birth k,.inl ⟨k,rfl⟩⟩)]
  unfold offered tally
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [if_pos (h.mem_born.mp hk)]
  unfold ticket
  have hat := h.mem_born.mp hk
  split_ifs <;> first | rfl | tauto

lemma offer_at (h : Path D ω) (hf : feasiblePath D (cp D x) ω)
    (L : Layers D x) (ht : 0 ≤ t) (ht' : t ≤ T) :
    (∑ j, ∑ B, L.w j B * pulse D ω T (arr D ω) (ticket D x ω j B) t) ≤
      ∑ e ∈ actNow D (cp D x) ω t, pairReward D ω e := by
  by_cases ha : ∃ k, arr D ω k = t
  · obtain ⟨k,rfl⟩ := ha
    have hk := h.mem_born.mpr ht'
    simp_rw [pulse_one h.strict.injective _ hk]
    by_cases hp : agentLabel D x ω k = .passive
    · obtain ⟨j,hj⟩ := h.typ k
      rw [Finset.sum_eq_single j]
      · simpa only [ticket,hj,hp,and_self,if_true] using passive_earns h hf L hj hp
      · intro i _ hi;simp [ticket,hj,hi.symm]
      simp
    rw [act_birth h hf,no_picked hp]
    simp [ticket,hp]
  rw [act_empty h hf ht ha]
  simp [fun j B => pulse_none D ω (ticket D x ω j B) T ha]

lemma offer_pay (h : Path D ω) (hf : feasiblePath D (cp D x) ω)
    (L : Layers D x) (hT : 0 ≤ T) :
    (∑ j, ∑ B, L.w j B * offered D x j B T ω) ≤ paid D (cp D x) T ω := by
  rw [paid_split h hf hT]
  simp_rw [offered_eq h hf hT, Finset.mul_sum,
    Finset.sum_comm (s := Finset.univ) (t := history D (cp D x) ω T)]
  apply Finset.sum_le_sum
  intro t ht
  obtain ⟨ht0,ht',_⟩ := (hist_mem h hf hT).mp ht
  exact offer_at h hf L ht0.le ht'

end Chrono

theorem offerGain (hn : 0 < n) (hq : Quality D x) (h : admissible D (compatibilityPolicy D x)) :
    OfferGain D x := by
  intro L T hT
  have hi (j : Fin n) (B : Finset (Fin n)) :
      Integrable (Chrono.offered D x j B T) seedLaw :=
    (transfer_label T x j .passive ((Chrono.stock_predict hn h).comp (Chrono.hit x j B))
      ⟨1,by intros;unfold Chrono.hit;split <;>norm_num⟩).lhs
  let f := fun (j : Fin n) (B : Finset (Fin n)) ω => L.w j B * Chrono.offered D x j B T ω
  have hf (j B) : Integrable (f j B) seedLaw := (hi j B).const_mul _
  have hg (j) : Integrable (fun ω => ∑ B, f j B ω) seedLaw :=
    integrable_finsetSum _ (fun B _ => hf j B)
  have he : (∫ ω, ∑ j, ∑ B, f j B ω ∂seedLaw) =
      ∑ j, ∑ B, L.w j B * ∫ ω, Chrono.offered D x j B T ω ∂seedLaw := by
    rw [integral_finsetSum _ (fun j _ => hg j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ (fun B _ => hf j B)]
    exact Finset.sum_congr rfl fun B _ => integral_const_mul _ _
  rw [← he]
  apply integral_mono_ae (integrable_finsetSum _ (fun j _ => hg j)) (integr_paid hn h hT.le)
  filter_upwards [path_ae D hn,h.2.2] with ω hω hf' using Chrono.offer_pay hω hf' L hT.le
end
end DynCore
end
section

open MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal
namespace DynAd
open DynStochMatching.Reward
set_option autoImplicit false
set_option maxHeartbeats 700000
variable {n : ℕ} {D : Instance n} {x : Flow n} {ω : RandomSeeds}

def Good (ω : RandomSeeds) := ∀ i, 0 < ω i

lemma goodAE : ∀ᵐ ω ∂seedLaw, Good ω := by
  let : IsProbabilityMeasure (expMeasure 1) :=
    isProbabilityMeasure_expMeasure (by norm_num)
  apply ae_all_iff.mpr
  intro i
  have h : seedLaw.map (fun ω => ω i) = expMeasure 1 :=
    Measure.infinitePi_map_eval (X:=fun _ : ℕ × ℕ => ℝ) (fun _ => expMeasure 1) _
  have h' : expMeasure 1 (Set.Iic 0) = 0 := by
    rw [expMeasure,gammaMeasure,withDensity_apply _ measurableSet_Iic]
    rw [Measure.restrict_congr_set Iio_ae_eq_Iic.symm]
    exact lintegral_exponentialPDF_of_nonpos le_rfl
  rw [←h,Measure.map_apply (measurable_pi_apply i) measurableSet_Iic] at h'
  rw [ae_iff]
  simp only [not_lt];exact h'

section
variable {m : MeasurableSpace RandomSeeds} {S : Set RandomSeeds} {α β : Type}
def Known (m : MeasurableSpace RandomSeeds) (S : Set RandomSeeds) (f : RandomSeeds → α) :=
  ∀ a, ∃ U, @MeasurableSet _ m U ∧ ∀ ω ∈ S, ω ∈ U ↔ f ω = a

lemma Known.pull {f : RandomSeeds → α} {g : RandomSeeds → β}
    [Countable α] (h : Known m S f)
    (hg : ∀ ω ∈ S, ∀ η ∈ S, f ω=f η → g ω=g η) : Known m S g := by
  intro b
  choose U hU hU' using h
  refine ⟨⋃ a : {a | ∃ ω ∈ S, f ω=a ∧ g ω=b}, U a,
    @MeasurableSet.iUnion _ _ m _ _ (fun _ => hU _),?_⟩
  intro ω hω
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨⟨a,η,hη,ha,hb⟩,hw⟩
    exact (hg _ hω _ hη (((hU' _ _ hω).mp hw).trans ha.symm)).trans hb
  · intro hb
    exact ⟨⟨f ω,ω,hω,rfl,hb⟩,(hU' _ _ hω).mpr rfl⟩

lemma Known.pair {f : RandomSeeds → α} {g : RandomSeeds → β} (h : Known m S f) (hg : Known m S g) :
    Known m S (fun ω => (f ω,g ω)) := by
  rintro ⟨a,b⟩
  obtain ⟨A,hA,hA'⟩ := h a
  obtain ⟨B,hB,hB'⟩ := hg b
  refine ⟨A∩B,hA.inter hB,?_⟩
  intro ω hω;rw [Set.mem_inter_iff,hA' _ hω,hB' _ hω,Prod.mk.injEq]

lemma Known.vec {ι : Type} [Countable ι] {f : RandomSeeds → ι → α}
    (h : ∀ i, Known m S (fun ω => f ω i)) : Known m S f := by
  intro a
  choose U hU hU' using fun i => h i (a i)
  refine ⟨⋂ i, U i,@MeasurableSet.iInter _ _ m _ _ hU,?_⟩
  intro ω hω
  simp only [Set.mem_iInter,fun i => hU' i ω hω,funext_iff]

end




lemma merge_agree {f g : ℕ → ℕ → Bool} {p : ℕ → Prop}
    (h : ∀ i, p i → ∀ j, p j → f i j = g i j) (a b : List ℕ)
    (ha : ∀ i ∈ a, p i) (hb : ∀ i ∈ b, p i) :
    a.merge b f = a.merge b g := by
  induction a generalizing b with
  | nil => simp
  | cons i a ih =>
    induction b with
    | nil => simp
    | cons j b ih' =>
      rw [List.merge,List.merge.eq_def _ _ g,h i (ha _ (by simp)) j (hb _ (by simp))]
      dsimp only;split
      · rw [ih _ (fun k hk => ha k (by simp [hk])) hb]
      · rw [ih' (fun k hk => hb k (by simp [hk]))]

lemma sort_agree {f g : ℕ → ℕ → Bool} {p : ℕ → Prop}
    (h : ∀ i, p i → ∀ j, p j → f i j = g i j) (a : List ℕ)
    (ha : ∀ i ∈ a, p i) : a.mergeSort f = a.mergeSort g := by
  induction a, f using List.mergeSort.induct with
  | case1 | case2 => simp
  | case3 i j a f lr _ _ ih1 ih2 =>
    have hp : ∀ i ∈ lr.1.1 ++ lr.2.1, p i := by
      unfold lr; rw [List.MergeSort.Internal.splitInTwo_fst_append_splitInTwo_snd];exact ha
    have h1 : ∀ i ∈ lr.1.1, p i := fun i hi => hp _ (List.mem_append_left _ hi)
    have h2 : ∀ i ∈ lr.2.1, p i := fun i hi => hp _ (List.mem_append_right _ hi)
    rw [List.mergeSort,List.mergeSort.eq_def _ g]
    dsimp only
    rw [ih1 h h1,ih2 h h2]
    exact merge_agree h _ _ (fun i hi => h1 _ (List.mem_mergeSort.mp hi))
      (fun i hi => h2 _ (List.mem_mergeSort.mp hi))



section Feasible
lemma presentArrival (D : Instance n) (hω : Good ω) (k : ℕ)
    (hty : arrivalType D.toMarkedPoissonData ω k ≠ none) :
    present D ω (arrivalTime D.toMarkedPoissonData ω k) k := by
  obtain ⟨i,hi⟩ := Option.ne_none_iff_exists'.mp hty
  refine ⟨?_,le_rfl,i,hi,?_⟩
  · exact Finset.sum_nonneg fun q _ => div_nonneg (hω _).le (Finset.sum_nonneg fun j _ => (D.positive j).le)
  · unfold departureTime
    rw [hi]
    cases hl : D.lifetime i with
    | immediate => exact Or.inr ⟨rfl,rfl⟩
    | exponential r hr => dsimp only;rw [hl];exact Or.inl (lt_add_of_pos_right _ (div_pos (hω _) hr))

lemma greedySafe {k i : ℕ} {used : Finset ℕ} (hω : Good ω)
    (h : greedyPartner D x ω k used = some i) :
    i<k ∧ i ∉ used ∧ present D ω (arrivalTime D.toMarkedPoissonData ω k) i ∧
    present D ω (arrivalTime D.toMarkedPoissonData ω k) k := by
  unfold greedyPartner at h
  split at h
  · contradiction
  rename_i ha
  have hp := List.mem_filter.mp (List.mem_mergeSort.mp (List.mem_of_mem_head? (Option.mem_def.mpr h)))
  simp only [List.mem_range,decide_eq_true_eq] at hp
  refine ⟨hp.1,hp.2.1,hp.2.2.1,presentArrival _ hω _ ?_⟩
  intro hn
  exact ha (by simp [agentLabel,hn])

def valid (D : Instance n) (ω : RandomSeeds) (e : ℕ × ℕ) :=
  e.1 < e.2 ∧ present D ω (arrivalTime D.toMarkedPoissonData ω e.2) e.1 ∧
    present D ω (arrivalTime D.toMarkedPoissonData ω e.2) e.2

lemma historySafe (D : Instance n) (x : Flow n) (hω : Good ω) (k : ℕ) :
    (∀ e ∈ matchingHistory D x ω k, e.2 < k ∧ valid D ω e) ∧
    ∀ e ∈ matchingHistory D x ω k, ∀ f ∈ matchingHistory D x ω k, sharesAgent e f → e=f := by
  induction k with
  | zero => simp [matchingHistory]
  | succ k ih =>
    let old := matchingHistory D x ω k
    let used := old.image Prod.fst ∪ old.image Prod.snd
    cases he : greedyPartner D x ω k used with
    | none =>
      have hst : matchingHistory D x ω (k+1) = old := by
        rw [matchingHistory];change (match greedyPartner D x ω k used with
          | none => old | some m => insert (m,k) old) = _
        rw [he]
      rw [hst]
      exact ⟨fun e h => ⟨Nat.lt_succ_of_lt (ih.1 _ h).1,(ih.1 _ h).2⟩,ih.2⟩
    | some i =>
      obtain ⟨hi,hn,ha,hb⟩ := greedySafe hω he
      have hsep (e) (h : e ∈ old) : i ≠ e.1 ∧ i ≠ e.2 ∧ k ≠ e.1 ∧ k ≠ e.2 := by
        have hm := (ih.1 e h).1
        have hlt := (ih.1 e h).2.1
        exact ⟨fun h' => hn (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_,h,h'.symm⟩)),
          fun h' => hn (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,h,h'.symm⟩)),by omega,by omega⟩
      have hst : matchingHistory D x ω (k+1) = insert (i,k) old := by
        rw [matchingHistory];change (match greedyPartner D x ω k used with
          | none => old | some m => insert (m,k) old) = _
        rw [he]
      rw [hst]
      simp only [Finset.mem_insert]
      constructor
      · rintro e (rfl|h)
        · exact ⟨Nat.lt_succ_self _,hi,ha,hb⟩
        exact ⟨Nat.lt_succ_of_lt (ih.1 _ h).1,(ih.1 _ h).2⟩
      · rintro e (rfl|h) f (rfl|h') hs
        · rfl
        · simp only [sharesAgent] at hs;have := hsep _ h';tauto
        · simp only [sharesAgent] at hs;have := hsep _ h;grind
        · exact ih.2 _ h _ h' hs


lemma historyMono (D : Instance n) (x : Flow n) (ω : RandomSeeds) :
    Monotone (matchingHistory D x ω) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [matchingHistory]
  split
  · exact le_rfl
  · exact Finset.subset_insert _ _

lemma feasible (D : Instance n) (x : Flow n) (hω : Good ω) :
    feasiblePath D (compatibilityPolicy D x) ω := by
  have h (e : ℕ × ℕ) (he : compatibilityPolicy D x e ω ≠ ⊤) :
      e ∈ matchingHistory D x ω (e.2+1) := by
    by_contra h
    exact he (by rw [compatibilityPolicy,if_neg h])
  constructor
  · intro e he
    have hv := ((historySafe D x hω _).1 _ (h e he)).2
    rw [compatibilityPolicy,if_pos (h e he),ENNReal.toReal_ofReal hv.2.1.1]
    exact hv
  · intro e f he hf hs
    exact (historySafe D x hω (max (e.2+1) (f.2+1))).2 _
      (historyMono D x ω (le_max_left _ _) (h e he)) _
      (historyMono D x ω (le_max_right _ _) (h f hf)) hs
end Feasible

section Info
variable {m : MeasurableSpace RandomSeeds} {S : Set RandomSeeds} {α β : Type}
def Read (m : MeasurableSpace RandomSeeds) (S : Set RandomSeeds) (f : RandomSeeds → ℝ) :=
  ∃ g, Measurable[m] g ∧ ∀ ω ∈ S, g ω = f ω
lemma Known.cond {h : RandomSeeds → Prop} (hh : Known m S h)
    {f g : RandomSeeds → α} (hf : Known m S f) (hg : Known m S g) :
    Known m S (fun ω => if h ω then f ω else g ω) := by
  intro a
  obtain ⟨U,hU,hU'⟩ := hh True
  obtain ⟨P,hP,hP'⟩ := hf a
  obtain ⟨Q,hQ,hQ'⟩ := hg a
  refine ⟨_,hU.ite hP hQ,?_⟩
  intro ω hω
  simp only [Set.ite,Set.mem_union,Set.mem_inter_iff,Set.mem_sdiff,hU' _ hω,eq_iff_iff,iff_true,hP' _ hω,hQ' _ hω]
  split <;> tauto
lemma Known.ofSet {p : RandomSeeds → Prop} {U : Set RandomSeeds}
    (hU : @MeasurableSet _ m U) (h : ∀ ω ∈ S, ω ∈ U ↔ p ω) : Known m S p := by
  intro a
  by_cases ha : a
  · exact ⟨_,hU,fun ω hω => by simp [ha,h _ hω]⟩
  · exact ⟨_,hU.compl,fun ω hω => by simp [ha,h _ hω]⟩
lemma Known.const (a : α) : Known m S (fun _ => a) := by
  intro b
  by_cases h : a=b
  · exact ⟨Set.univ,@MeasurableSet.univ _ m,fun _ _ => by simp [h]⟩
  · exact ⟨∅,@MeasurableSet.empty _ m,fun _ _ => by simp [h]⟩
lemma Read.lt {f g : RandomSeeds → ℝ} (hf : Read m S f) (hg : Read m S g) :
    Known m S (fun ω => f ω < g ω) := by
  obtain ⟨u,hu,hu'⟩ := hf
  obtain ⟨v,hv,hv'⟩ := hg
  exact Known.ofSet (measurableSet_lt hu hv) (fun ω hω => by simp [hu' _ hω,hv' _ hω])
lemma Read.const (a : ℝ) : Read m S (fun _ => a) := ⟨_,@measurable_const _ _ _ m a,fun _ _ => rfl⟩


lemma Known.branch {f : RandomSeeds → α} [Countable α] (h : Known m S f)
    {g : RandomSeeds → β} (h' : ∀ a : α, Known m (S ∩ {ω | f ω = a}) g) : Known m S g := by
  intro b
  choose U hU hU' using h
  choose V hV hV' using fun a => h' a b
  refine ⟨⋃ a, U a ∩ V a,@MeasurableSet.iUnion _ _ m _ _ (fun i => (hU i).inter (hV i)),?_⟩
  intro ω hω
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨a,hu,hv⟩
    exact (hV' a _ ⟨hω,(hU' a _ hω).mp hu⟩).mp hv
  · intro hg
    exact ⟨f ω,(hU' _ _ hω).mpr rfl,(hV' _ _ ⟨hω,rfl⟩).mpr hg⟩

lemma Known.congr {f g : RandomSeeds → α} (hf : Known m S f)
    (h : ∀ ω ∈ S, g ω=f ω) : Known m S g := by
  intro a; obtain ⟨U,hU,hU'⟩ := hf a
  exact ⟨U,hU,fun ω hω => by rw [hU' _ hω,h _ hω]⟩

lemma Read.subset {f : RandomSeeds → ℝ} (hf : Read m S f) {T : Set RandomSeeds}
    (h : T ⊆ S) : Read m T f := by
  obtain ⟨g,hg,hg'⟩ := hf
  exact ⟨g,hg,fun ω hω => hg' _ (h hω)⟩

lemma Read.toss {f : RandomSeeds → ℝ} (hf : Read m S f) :
    Read m S (fun ω => Real.exp (-f ω)) := by
  obtain ⟨g,hg,hg'⟩ := hf
  exact ⟨_,hg.neg.exp,fun ω hω => by simp only [Pi.neg_apply]; rw [hg' _ hω]⟩

lemma Known.cat {f : RandomSeeds → ℝ} (hf : Read m S f) (r : ℕ) (p : Fin r → ℝ) :
    Known m S (fun ω => categorical r p (f ω)) := by
  unfold categorical
  induction List.finRange r with
  | nil => exact Known.const none
  | cons i is ih =>
    let q := ∑ j ∈ Finset.univ.filter (fun j : Fin r => j ≤ i), p j
    apply Known.congr ((hf.lt (Read.const q)).cond (Known.const (some i)) ih)
    intro ω _
    rw [List.find?_cons]
    by_cases h : f ω < q <;> unfold q at h ⊢ <;> simp [h]

lemma Known.label (D : Instance n) (x : Flow n) (k : ℕ)
    (ht : Known m S (fun ω => arrivalType D.toMarkedPoissonData ω k))
    (hu : Read m S (fun ω => ω (k,3))) (hv : Read m S (fun ω => ω (k,4))) :
    Known m S (fun ω => agentLabel D x ω k) := by
  apply ht.branch
  intro a
  let T := S ∩ {ω | arrivalType D.toMarkedPoissonData ω k = a}
  have hs : T ⊆ S := Set.inter_subset_left
  cases a with
  | none =>
    apply Known.congr (Known.const .isolated)
    intro ω hω
    rw [agentLabel,hω.2]
  | some i =>
    have hl := (hu.subset hs).toss.lt (Read.const (passiveRate x i / D.arrivalRate i))
    have hr := Known.cat (hv.subset hs).toss (support x i).length
      (fun l => decomposition D x i l.val / activeMass D x i)
    apply (hl.pair hr).pull
    rintro ω hω η hη h
    rw [Prod.mk.injEq] at h
    unfold agentLabel;rw [hω.2,hη.2];simp only [labelVertex,h.1,h.2]


lemma Known.present (D : Instance n) (j k : ℕ)
    (ht : Known m S (fun ω => arrivalType D.toMarkedPoissonData ω j))
    (hj : Read m S (fun ω => arrivalTime D.toMarkedPoissonData ω j))
    (hk : Read m S (fun ω => arrivalTime D.toMarkedPoissonData ω k))
    (hd : Known m S (fun ω => arrivalTime D.toMarkedPoissonData ω k < departureTime D ω j)) :
    Known m S (fun ω => DynStochMatching.Reward.present D ω (arrivalTime D.toMarkedPoissonData ω k) j) := by
  apply (ht.pair ((hk.lt (Read.const 0)).pair ((hk.lt hj).pair ((hj.lt hk).pair hd)))).pull
  intro ω _ η _ hh
  simp only [Prod.mk.injEq] at hh
  unfold DynStochMatching.Reward.present
  simp only [←not_lt,le_antisymm_iff,hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.1,hh.2.2.2.2]

lemma greedy_agree {η : RandomSeeds} {k : ℕ} {U : Finset ℕ}
    (ht : ∀ i ≤ k, arrivalType D.toMarkedPoissonData ω i=arrivalType D.toMarkedPoissonData η i)
    (hl : ∀ i ≤ k, agentLabel D x ω i=agentLabel D x η i)
    (hp : ∀ i ≤ k, DynStochMatching.Reward.present D ω (arrivalTime D.toMarkedPoissonData ω k) i =
      DynStochMatching.Reward.present D η (arrivalTime D.toMarkedPoissonData η k) i) :
    greedyPartner D x ω k U=greedyPartner D x η k U := by
  unfold greedyPartner
  rw [hl _ le_rfl]
  split
  · rfl
  dsimp only
  apply congrArg List.head?
  refine' Eq.trans ?_ (sort_agree (p:=fun i => i ≤ k) ?_ _ ?_)
  · apply congrArg (fun l => List.mergeSort l _)
    apply List.filter_congr
    intro i hi
    have hi' := (List.mem_range.mp hi).le
    simp only [hp _ hi',ht _ hi',ht _ le_rfl,hl _ hi']
  · intro i hi j hj
    simp only [pairReward,agentOrderKey,ht _ hi,ht _ hj,ht _ le_rfl,hl _ hi,hl _ hj]
    rfl
  · intro i hi
    exact (List.mem_range.mp (List.mem_filter.mp hi).1).le

instance vertexCount : Countable VertexLabel := by
  let f : VertexLabel → ℕ := fun l => match l with | .passive => 0 | .isolated => 1 | .active i => i+2
  exact Function.Injective.countable (f:=f) (by intro i j;cases i <;> cases j <;> simp [f])

lemma Known.history (D : Instance n) (x : Flow n) (k : ℕ)
    (ht : ∀ j < k, Known m S (fun ω => arrivalType D.toMarkedPoissonData ω j))
    (hl : ∀ j < k, Known m S (fun ω => agentLabel D x ω j))
    (hp : ∀ i < k, ∀ j ≤ i,
      Known m S (fun ω => DynStochMatching.Reward.present D ω (arrivalTime D.toMarkedPoissonData ω i) j)) :
    Known m S (fun ω => matchingHistory D x ω k) := by
  induction k with
  | zero => simpa only [matchingHistory] using (Known.const (m:=m) (S:=S) (∅ : Finset (ℕ × ℕ)))
  | succ k ih =>
    have hh := ih (fun j hj => ht j (by omega)) (fun j hj => hl j (by omega)) (fun i hi => hp i (by omega))
    have hv := Known.vec (m:=m) (S:=S) (f:=fun ω (j : Fin (k+1)) =>
      (arrivalType D.toMarkedPoissonData ω j,agentLabel D x ω j,
        DynStochMatching.Reward.present D ω (arrivalTime D.toMarkedPoissonData ω k) j))
      (fun j => (ht j j.isLt).pair ((hl j j.isLt).pair (hp k (by omega) j (Nat.le_of_lt_succ j.isLt))))
    apply (hh.pair hv).pull
    intro ω _ η _ he
    rw [Prod.mk.injEq] at he
    have e (j : ℕ) (hj : j≤k) := congrFun he.2 ⟨j,by omega⟩
    simp only [Prod.mk.injEq] at e
    simp only [matchingHistory,he.1]
    rw [greedy_agree (fun j hj => (e _ hj).1) (fun j hj => (e _ hj).2.1) (fun j hj => (e _ hj).2.2)]


end Info

section Raw
abbrev raw : MeasurableSpace RandomSeeds := inferInstance

lemma readArrival (D : Instance n) (k : ℕ) :
    Measurable (fun ω => arrivalTime D.toMarkedPoissonData ω k) := by
  unfold arrivalTime
  fun_prop

lemma readType (D : Instance n) (k : ℕ) :
    Known raw Set.univ (fun ω => arrivalType D.toMarkedPoissonData ω k) :=
  Known.cat (Read.toss (f:=fun ω => ω (k,1)) ⟨_,measurable_pi_apply _,fun _ _ => rfl⟩) _ _

lemma readPast (D : Instance n) (j k : ℕ) :
    Known raw Set.univ (fun ω => arrivalTime D.toMarkedPoissonData ω k < departureTime D ω j) := by
  apply (readType D j).branch
  intro a
  let f := fun ω : RandomSeeds => arrivalTime D.toMarkedPoissonData ω j +
    match a with | some i => lifetimeDuration (D.lifetime i) (ω (j,2)) | none => 0
  have hf : Measurable f := by
    unfold f
    apply Measurable.add (readArrival _ _)
    cases a with
    | none => exact measurable_const
    | some i =>
      dsimp only
      unfold lifetimeDuration
      cases D.lifetime i with
      | immediate => exact measurable_const
      | exponential r hr => exact (measurable_pi_apply _).div_const _
  apply Known.ofSet (measurableSet_lt (readArrival D k) hf)
  intro ω hω
  simp only [Set.mem_ofPred_eq,f,departureTime]
  rw [hω.2];rfl

lemma measurablePolicy (D : Instance n) (x : Flow n) (e : ℕ × ℕ) :
    Measurable (compatibilityPolicy D x e) := by
  have ha (k : ℕ) : Read raw Set.univ (fun ω => arrivalTime D.toMarkedPoissonData ω k) :=
    ⟨_,readArrival _ _,fun _ _ => rfl⟩
  have hu (k : ℕ × ℕ) : Read raw Set.univ (fun ω => ω k) :=
    ⟨_,measurable_pi_apply _,fun _ _ => rfl⟩
  have hh := Known.history D x (e.2+1) (fun j _ => readType D j)
    (fun j _ => Known.label D x j (readType D j) (hu _) (hu _))
    (fun i _ j _ => Known.present D j i (readType D j) (ha j) (ha i) (readPast D j i))
  obtain ⟨U,hU,hU'⟩ := (hh.pull (g:=fun ω => e ∈ matchingHistory D x ω (e.2+1))
    (by intro ω _ η _ h; rw [h])) True
  have he : U={ω | e ∈ matchingHistory D x ω (e.2+1)} := by
    ext ω;rw [hU' _ (Set.mem_univ _)];simp
  rw [he] at hU
  exact Measurable.ite hU (readArrival D e.2).ennreal_ofReal measurable_const
end Raw

section Reveal
variable (D : Instance n) (t : ℝ) (k : ℕ)
def occurred : Set RandomSeeds :=
  {ω | arrivalTime D.toMarkedPoissonData ω k ≤ t}
def domain : Set RandomSeeds := {ω | Good ω} ∩ occurred D t k

lemma observed : Measurable[observableSpace D t] (observation D t) := by
  rw [measurable_iff_comap_le]
  exact le_rfl



lemma earlier {j : ℕ} (hj : j ≤ k) (hω : ω ∈ domain D t k) :
    arrivalTime D.toMarkedPoissonData ω j ≤ t := by
  apply le_trans _ hω.2
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hj))
    (fun i _ _ => div_nonneg (hω.1 _).le (Finset.sum_nonneg fun l _ => (D.positive l).le))

lemma occurred_meas : @MeasurableSet _ (observableSpace D t) (occurred D t k) := by
  let : MeasurableSpace RandomSeeds := observableSpace D t
  have h := ((observed D t).fst.eval (a:=k)).fst
  have he : occurred D t k = {ω | ((observation D t ω).1 k).1=true} := by
    ext ω
    simp only [occurred,Set.mem_ofPred_eq,observation]
    split <;> simp_all
  rw [he]
  exact h (measurableSet_singleton _)

lemma obsArrival {j : ℕ} (hj : j ≤ k) :
    Read (observableSpace D t) (domain D t k) (fun ω => arrivalTime D.toMarkedPoissonData ω j) := by
  let : MeasurableSpace RandomSeeds := observableSpace D t
  refine ⟨_,((observed D t).fst.eval (a:=j)).snd.fst,?_⟩
  intro ω hω
  simp only [observation,if_pos (earlier D t k hj hω)]

lemma obsType {j : ℕ} (hj : j ≤ k) :
    Known (observableSpace D t) (domain D t k) (fun ω => arrivalType D.toMarkedPoissonData ω j) := by
  let : MeasurableSpace RandomSeeds := observableSpace D t
  let code := fun a : Option (Fin n) => (a.map Fin.val).getD n
  have hinj : Function.Injective code := by
    intro a b
    cases a <;> cases b <;> simp [code] <;> omega
  intro a
  refine ⟨_,((observed D t).fst.eval (a:=j)).snd.snd (measurableSet_singleton (code a)),?_⟩
  intro ω hω
  simp only [Set.mem_preimage,Set.mem_singleton_iff,observation,if_pos (earlier D t k hj hω)]
  exact hinj.eq_iff

lemma obsPast {i : ℕ} (hi : i ≤ k) (j : ℕ) :
    Known (observableSpace D t) (domain D t k)
      (fun ω => arrivalTime D.toMarkedPoissonData ω i < departureTime D ω j) := by
  obtain ⟨f,hf,hf'⟩ := obsArrival D t k hi
  let : MeasurableSpace RandomSeeds := observableSpace D t
  have hg := (observed D t).snd.fst.eval (a:=j)
  apply Known.ofSet ((hg.fst (measurableSet_singleton false)).union (measurableSet_lt hf hg.snd))
  intro ω hω
  simp only [Set.mem_union,Set.mem_preimage,Set.mem_singleton_iff,Set.mem_ofPred_eq,hf' _ hω,observation]
  split
  · simp
  · rename_i h
    simp [lt_of_le_of_lt (earlier D t k hi hω) (not_le.mp h)]

lemma obsCoin (j r : ℕ) :
    Read (observableSpace D t) (domain D t k) (fun ω => ω (j,r+3)) := by
  let : MeasurableSpace RandomSeeds := observableSpace D t
  exact ⟨_,(observed D t).snd.snd.eval (a:=(j,r)),fun _ _ => rfl⟩

lemma obsHistory (x : Flow n) : Known (observableSpace D t) (domain D t k)
    (fun ω => matchingHistory D x ω (k+1)) :=
  Known.history D x (k+1) (fun j hj => obsType D t k (Nat.le_of_lt_succ hj))
    (fun j hj => Known.label D x j (obsType D t k (Nat.le_of_lt_succ hj))
      (obsCoin D t k j 0) (obsCoin D t k j 1))
    (fun i hi j hj => Known.present D j i (obsType D t k (by omega)) (obsArrival D t k (by omega))
      (obsArrival D t k (by omega)) (obsPast D t k (by omega) j))



lemma stopped (x : Flow n) (e : ℕ × ℕ) (ht : 0 ≤ t) :
    ∃ A : Set RandomSeeds, @MeasurableSet RandomSeeds (observableSpace D t) A ∧
      ∀ᵐ ω ∂seedLaw, ω ∈ A ↔ compatibilityPolicy D x e ω ≤ ENNReal.ofReal t := by
  obtain ⟨U,hU,hU'⟩ := ((obsHistory D t e.2 x).pull
    (g:=fun ω => e ∈ matchingHistory D x ω (e.2+1)) (by intro ω _ η _ h;rw [h])) True
  have hA := (occurred_meas D t e.2).inter hU
  refine ⟨_,hA,?_⟩
  filter_upwards [goodAE] with ω hω
  rw [Set.mem_inter_iff,compatibilityPolicy]
  by_cases h : ω ∈ occurred D t e.2
  · rw [hU' ω ⟨hω,h⟩]
    split <;> simp_all only [eq_iff_iff,iff_true,true_and,and_false,
      ENNReal.ofReal_le_ofReal_iff ht,occurred,Set.mem_ofPred_eq,ENNReal.ofReal_ne_top,
      top_le_iff]
  · have h₀ : ¬ arrivalTime D.toMarkedPoissonData ω e.2 ≤ t := h
    split <;> simp [h,ENNReal.ofReal_le_ofReal_iff ht,h₀]

end Reveal
end DynAd
open DynStochMatching.Reward
theorem dynAdm {n : ℕ} (D : Instance n) (x : Flow n) :
    admissible D (compatibilityPolicy D x) := by
  exact ⟨DynAd.measurablePolicy D x,fun e t ht => DynAd.stopped D t x e ht,
    DynAd.goodAE.mono (fun _ h => DynAd.feasible D x h)⟩

end
section
open DynStochMatching.Reward
open scoped Classical

namespace DM
noncomputable section

/-- Machine state without the program counter. -/
structure Reg where
  n : ℕ → ℕ
  r : ℕ → ℝ

def Reg.pc (s : Reg) (p : ℕ) : MachineState := ⟨p,s.n,s.r⟩
def Reg.N (s : Reg) (i v : ℕ) : Reg := ⟨Function.update s.n i v,s.r⟩
def Reg.R (s : Reg) (i : ℕ) (v : ℝ) : Reg := ⟨s.n,Function.update s.r i v⟩
variable {s t u : Reg} {i j k l d : ℕ}

@[simp] lemma nN (s : Reg) (i j : ℕ) : (s.N i j).n i = j := by simp [Reg.N]
@[simp] lemma rR (s : Reg) (i : ℕ) (v : ℝ) : (s.R i v).r i = v := by simp [Reg.R]
@[simp] lemma nR (s : Reg) (i : ℕ) (v : ℝ) : (s.R i v).n = s.n := rfl
@[simp] lemma rN (s : Reg) (i j : ℕ) : (s.N i j).r = s.r := rfl
lemma nN_ne (h : i ≠ j) : (s.N j k).n i = s.n i := Function.update_of_ne h _ _
lemma rR_ne {v : ℝ} (h : i ≠ j) : (s.R j v).r i = s.r i := Function.update_of_ne h _ _

/-- Straight-line fragments and structured control flow without any oracle. -/
inductive Cmd where
  | atom (ins : Instruction)
  | seq (a b : Cmd)
  | cond (i j : ℕ) (a b : Cmd)
  | loop (i j : ℕ) (body : Cmd)

infixr:60 " ;;ₘ " => Cmd.seq

def Cmd.len : Cmd → ℕ
  | .atom _ => 1
  | .seq a b => a.len+b.len
  | .cond _ _ a b => 1+a.len+1+b.len
  | .loop _ _ a => 1+a.len+1

def Cmd.code : Cmd → ℕ → List Instruction
  | .atom ins,_ => [ins]
  | .seq a b,p => a.code p ++ b.code (p+a.len)
  | .cond i j a b,p => [.branchRealLE i j (p+1) (p+1+a.len+1)] ++ a.code (p+1) ++
      [.jump (p+1+a.len+1+b.len)] ++ b.code (p+1+a.len+1)
  | .loop i j a,p => [.branchNatLE j i (p+1+a.len+1) (p+1)] ++ a.code (p+1) ++ [.jump p]

@[simp] theorem Cmd.length (a : Cmd) (p : ℕ) : (a.code p).length = a.len := by
  induction a generalizing p <;> simp_all only [code,len,List.length_append,List.length_singleton]

inductive Ev : Cmd → Reg → Reg → ℕ → Prop where
  | nc (s : Reg) (d v : ℕ) : Ev (.atom (.natConst d v)) s (s.N d v) 1
  | rc (s : Reg) (d : ℕ) (v : ℚ) : Ev (.atom (.realConst d v)) s (s.R d v) 1
  | nd (s : Reg) (d i : ℕ) : Ev (.atom (.natCopy d i)) s (s.N d (s.n i)) 1
  | rd (s : Reg) (d i : ℕ) : Ev (.atom (.realCopy d i)) s (s.R d (s.r i)) 1
  | na (s : Reg) (d i j : ℕ) : Ev (.atom (.natAdd d i j)) s (s.N d (s.n i + s.n j)) 1
  | ns (s : Reg) (d i j : ℕ) : Ev (.atom (.natSub d i j)) s (s.N d (s.n i - s.n j)) 1
  | nm (s : Reg) (d i j : ℕ) : Ev (.atom (.natMul d i j)) s (s.N d (s.n i * s.n j)) 1
  | ra (s : Reg) (d i j : ℕ) : Ev (.atom (.realAdd d i j)) s (s.R d (s.r i + s.r j)) 1
  | rs (s : Reg) (d i j : ℕ) : Ev (.atom (.realSub d i j)) s (s.R d (s.r i - s.r j)) 1
  | rm (s : Reg) (d i j : ℕ) : Ev (.atom (.realMul d i j)) s (s.R d (s.r i * s.r j)) 1
  | rq (s : Reg) (d i j : ℕ) : Ev (.atom (.realDiv d i j)) s (s.R d (s.r i / s.r j)) 1
  | load (s : Reg) (d i : ℕ) : Ev (.atom (.realLoad d i)) s (s.R d (s.r (s.n i))) 1
  | store (s : Reg) (i d : ℕ) : Ev (.atom (.realStore i d)) s (s.R (s.n i) (s.r d)) 1
  | cast (s : Reg) (d i : ℕ) : Ev (.atom (.natToReal d i)) s (s.R d (s.n i)) 1
  | seq {a b s t u k l} : Ev a s t k → Ev b t u l → Ev (a ;;ₘ b) s u (k+l)
  | yes {i j a b s t k} : s.r i ≤ s.r j → Ev a s t k → Ev (.cond i j a b) s t (1+k+1)
  | no {i j a b s t k} : ¬s.r i ≤ s.r j → Ev b s t k → Ev (.cond i j a b) s t (1+k)
  | stop {i j a s} : s.n j ≤ s.n i → Ev (.loop i j a) s s 1
  | step {i j a s t u k l} : s.n i < s.n j → Ev a s t k → Ev (.loop i j a) t u l →
      Ev (.loop i j a) s u (1+k+1+l)
  | mono {a s t k l} : Ev a s t k → k ≤ l → Ev a s t l

def Has (p : List Instruction) (i : ℕ) (a : List Instruction) : Prop :=
  ∃ l r, p = l ++ a ++ r ∧ l.length = i

variable {p a b : List Instruction} {O : LinearOracle}

lemma Has.left (h : Has p i (a++b)) : Has p i a := by
  obtain ⟨l,r,h,hi⟩ := h
  exact ⟨l,b++r,by rw [h];simp,hi⟩
lemma Has.right (h : Has p i (a++b)) : Has p (i+a.length) b := by
  obtain ⟨l,r,h,hi⟩ := h
  exact ⟨l++a,r,by rw [h];simp,by simp [hi]⟩
lemma Has.get {x : Instruction} (h : Has p i [x]) : p[i]? = some x := by
  obtain ⟨l,r,rfl,rfl⟩ := h
  simp

def Trace (O : LinearOracle) (p : List Instruction) (i j : ℕ) (s t : Reg) (k : ℕ) : Prop :=
  ∃ l ≤ k, ∀ f, machineRun O p (l+f) (s.pc i) = machineRun O p f (t.pc j)

lemma Trace.trans {m : ℕ} (h : Trace O p i j s t k) (g : Trace O p j m t u l) :
    Trace O p i m s u (k+l) := by
  obtain ⟨a,ha,ea⟩ := h
  obtain ⟨b,hb,eb⟩ := g
  exact ⟨a+b,by omega,fun f => by rw [Nat.add_assoc,ea,eb]⟩
lemma Trace.mono (h : Trace O p i j s t k) (hle : k ≤ l) : Trace O p i j s t l := by
  obtain ⟨a,ha,ea⟩ := h
  exact ⟨a,by omega,ea⟩
lemma Trace.jump (h : Has p i [.jump j]) : Trace O p i j s s 1 := by
  refine ⟨1,le_rfl,fun f => ?_⟩
  rw [Nat.add_comm,machineRun]
  simp [Reg.pc,h.get,machineStep]
lemma Trace.real (h : Has p i [.branchRealLE k l j d]) :
    Trace O p i (if s.r k ≤ s.r l then j else d) s s 1 := by
  refine ⟨1,le_rfl,fun f => ?_⟩
  rw [Nat.add_comm,machineRun]
  by_cases hl : s.r k ≤ s.r l <;> simp [Reg.pc,h.get,machineStep,hl]
lemma Trace.nat (h : Has p i [.branchNatLE k l j d]) :
    Trace O p i (if s.n k ≤ s.n l then j else d) s s 1 := by
  refine ⟨1,le_rfl,fun f => ?_⟩
  rw [Nat.add_comm,machineRun]
  by_cases hl : s.n k ≤ s.n l <;> simp [Reg.pc,h.get,machineStep,hl]

set_option maxHeartbeats 1200000 in
theorem realize {c : Cmd} (e : Ev c s t k) (O : LinearOracle) (h : Has p i (c.code i)) :
    Trace O p i (i+c.len) s t k := by
  induction e generalizing i with
  | seq e f ih jh =>
    rw [Cmd.code] at h
    rw [Cmd.len,← Nat.add_assoc]
    exact (ih h.left).trans (jh (by simpa only [Cmd.length] using h.right))
  | @yes _ _ _ _ v _ _ hl e ih =>
    rw [Cmd.code] at h
    have y := Trace.real (O := O) (s := v) h.left.left.left
    rw [if_pos hl] at y
    have z := y.trans (ih h.left.left.right)
    have j := h.left.right
    simp only [List.length_append,List.length_singleton,Cmd.length,← Nat.add_assoc] at j
    rw [Cmd.len]
    simpa only [Nat.add_assoc] using z.trans (Trace.jump j)
  | @no _ _ _ _ v _ _ hl e ih =>
    rw [Cmd.code] at h
    have y := Trace.real (O := O) (s := v) h.left.left.left
    rw [if_neg hl] at y
    have j := h.right
    simp only [List.length_append,List.length_singleton,Cmd.length,← Nat.add_assoc] at j
    rw [Cmd.len]
    simpa only [Nat.add_assoc] using y.trans (ih j)
  | @stop _ _ _ v hl =>
    rw [Cmd.code] at h
    have y := Trace.nat (O := O) (s := v) h.left.left
    rw [if_pos hl] at y
    rw [Cmd.len]
    simpa only [Nat.add_assoc] using y
  | @step _ _ _ v _ _ _ _ hl e f ih jh =>
    have g := h
    rw [Cmd.code] at g
    have y := Trace.nat (O := O) (s := v) g.left.left
    rw [if_neg (not_le.mpr hl)] at y
    have j := g.right
    simp only [List.length_append,List.length_singleton,Cmd.length,← Nat.add_assoc] at j
    exact ((y.trans (ih g.left.right)).trans (Trace.jump j)).trans (jh h)
  | mono e hle ih => exact (ih h).mono hle
  | _ =>
    refine ⟨1,le_rfl,fun f => ?_⟩
    rw [Nat.add_comm,machineRun]
    rw [Cmd.code] at h
    simp [Reg.pc,h.get,machineStep,Cmd.len,Reg.N,Reg.R]

end
end DM
end
section

namespace DM
noncomputable section
open scoped Classical

def pitch (x : ℕ) := 100*(x+1)^8
def addr (x h b i : ℕ) := h + b * pitch x + i
lemma addr_lt {x h a b i j : ℕ} (hab : a < b) (hi : i < pitch x) :
    addr x h a i < addr x h b j := by
  have hp := Nat.mul_le_mul_right (pitch x) hab
  rw [Nat.succ_mul] at hp
  unfold addr;omega

inductive Poly : (ℕ → ℕ) → Prop where
  | num (n) : Poly (fun _ => n)
  | size : Poly pitch
  | add {f g} : Poly f → Poly g → Poly (fun x => f x + g x)
  | mul {f g} : Poly f → Poly g → Poly (fun x => f x * g x)

lemma Poly.bound {f} (hf : Poly f) : ∃ c d : ℕ, ∀ x, f x ≤ c * (x+1)^d := by
  induction hf with
  | num n => exact ⟨n,0,by simp⟩
  | size => exact ⟨100,8,fun _ => le_rfl⟩
  | add ha hb ih jh =>
    obtain ⟨c,d,h⟩ := ih
    obtain ⟨a,b,g⟩ := jh
    refine ⟨c+a,d+b,fun x => ?_⟩
    rw [add_mul]
    exact Nat.add_le_add ((h x).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))))
      ((g x).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))))
  | mul ha hb ih jh =>
    obtain ⟨c,d,h⟩ := ih
    obtain ⟨a,b,g⟩ := jh
    exact ⟨c*a,d+b,fun x => (Nat.mul_le_mul (h x) (g x)).trans (by rw [pow_add];apply le_of_eq;ring)⟩

structure Frame (k x h : ℕ) (s t : Reg) : Prop where
  n : ∀ i < k, t.n i = s.n i
  r : ∀ i < k, t.r i = s.r i
  heap : ∀ b < k, ∀ i < pitch x, t.r (addr x h b i) = s.r (addr x h b i)

variable {k i j l x h : ℕ} {s t u : Reg}
lemma Frame.refl : Frame k x h s s := ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ _ _ => rfl⟩
lemma Frame.le (f : Frame k x h s t) (hl : l ≤ k) : Frame l x h s t :=
  ⟨fun i hi => f.n i (by omega),fun i hi => f.r i (by omega),
    fun b hb => f.heap b (by omega)⟩
lemma Frame.trans (f : Frame k x h s t) (g : Frame k x h t u) : Frame k x h s u :=
  ⟨fun i hi => (g.n i hi).trans (f.n i hi),fun i hi => (g.r i hi).trans (f.r i hi),
    fun b hb i hi => (g.heap b hb i hi).trans (f.heap b hb i hi)⟩
lemma Frame.N (hj : k ≤ j) : Frame k x h s (s.N j i) :=
  ⟨fun _ _ => nN_ne (by omega),fun _ _ => rfl,fun _ _ _ _ => rfl⟩
lemma Frame.R {v : ℝ} (hj : k ≤ j) (h' : j < h) : Frame k x h s (s.R j v) :=
  ⟨fun _ _ => rfl, fun _ _ => rR_ne (by omega),fun _ _ _ _ => rR_ne (by unfold addr;omega)⟩
lemma Frame.store {v : ℝ} (hk : k ≤ h) (hj : k ≤ j) : Frame k x h s (s.R (addr x h j i) v) :=
  ⟨fun _ _ => rfl, fun _ _ => rR_ne (by unfold addr;omega),
    fun _ _ _ hq => rR_ne (addr_lt (by omega) hq).ne⟩

structure Ctx (α : Type) where
  sz : α → ℕ
  cap : ℕ
  min : 4 ≤ cap
  ok : α → ℕ → Reg → Prop
  stable : ∀ {a h s t}, ok a h s → Frame cap (sz a) h s t → ok a h t
  pos : ∀ {a h s}, ok a h s → s.n 2 = pitch (sz a) ∧ s.n 3 = h

variable {α β γ : Type} {C : Ctx α} {D : Ctx β} {E : Ctx γ} {p : β → α} {q : γ → β}
structure Ext (D : Ctx β) (C : Ctx α) (p : β → α) : Prop where
  sz : ∀ b, D.sz b = C.sz (p b)
  cap : C.cap ≤ D.cap
  ok : ∀ {b h s}, D.ok b h s → C.ok (p b) h s
lemma Ext.id : Ext C C id := ⟨fun _ => rfl,le_rfl,fun h => h⟩
lemma Ext.comp (e : Ext D C p) (f : Ext E D q) : Ext E C (fun z => p (q z)) :=
  ⟨fun z => (f.sz z).trans (e.sz _),e.cap.trans f.cap,fun h => e.ok (f.ok h)⟩

def Can {δ : Type} (C : Ctx α) (get : Reg → ℕ → δ) (f : α → δ) : Prop :=
  ∀ k ≥ C.cap, ∃ (a : Cmd) (W : ℕ) (T : ℕ → ℕ), Poly T ∧
    ∀ x h s, W ≤ h → C.ok x h s → ∃ t,
      Ev a s t (T (C.sz x)) ∧ Frame k (C.sz x) h s t ∧ get t k = f x

abbrev N (C : Ctx α) (f : α → ℕ) := Can C Reg.n f
abbrev R (C : Ctx α) (f : α → ℝ) := Can C Reg.r f
def tag (p : Prop) : ℝ := if p then 1 else 0
abbrev B (C : Ctx α) (f : α → Prop) := R C (fun x => tag (f x))
lemma Can.ext {δ : Type} {get : Reg → ℕ → δ} {f : α → δ} (F : Can C get f) (e : Ext D C p) :
    Can D get (fun x => f (p x)) := by
  intro k hk
  obtain ⟨a,W,T,hT,g⟩ := F k (e.cap.trans hk)
  refine ⟨a,W,T,hT,fun x h s hw hs => ?_⟩
  rw [e.sz]
  exact g _ _ _ hw (e.ok hs)

lemma Can.congr {δ : Type} {get : Reg → ℕ → δ} {f g : α → δ} (F : Can C get f)
    (e : ∀ x, f x = g x) : Can C get g := funext e ▸ F
lemma B.iff {f g : α → Prop} (F : B C f) (e : ∀ x, f x ↔ g x) : B C g := by
  have h : f = g := funext (fun x => propext (e x))
  exact h ▸ F
lemma B.ext {f : α → Prop} (F : B C f) (e : Ext D C p) : B D (fun x => f (p x)) := Can.ext (f := fun a => tag (f a)) F e
end
end DM
end
section
namespace DM
noncomputable section
open DynStochMatching.Reward
open scoped Classical
variable {α β : Type} {C : Ctx α} {D : Ctx β} {f g : α → ℕ} {x y : α → ℝ} {p q : α → Prop}

lemma N.const (C : Ctx α) (i : ℕ) : N C (fun _ => i) :=
  fun k _ => ⟨.atom (.natConst k i),0,_,Poly.num 1,fun _ _ s _ _ => ⟨_,Ev.nc s _ _,Frame.N le_rfl,by simp⟩⟩
lemma R.rat (C : Ctx α) (i : ℚ) : R C (fun _ => i) :=
  fun k _ => ⟨.atom (.realConst k i),k+1,_,Poly.num 1,fun _ _ s hw _ =>
    ⟨_,Ev.rc s _ _,Frame.R le_rfl hw,by simp⟩⟩
lemma R.zero (C : Ctx α) : R C (fun _ => 0) := by simpa using R.rat C 0
lemma R.one (C : Ctx α) : R C (fun _ => 1) := by simpa using R.rat C 1

lemma N.reg (i : ℕ) (h : ∀ a h s, C.ok a h s → s.n i = f a) : N C f :=
  fun k _ => ⟨.atom (.natCopy k i),0,_,Poly.num 1,fun a h' s _ hs =>
    ⟨_,Ev.nd s _ _,Frame.N le_rfl,by simp [h a h' s hs]⟩⟩
lemma R.reg (i : ℕ) (h : ∀ a h s, C.ok a h s → s.r i = x a) : R C x :=
  fun k _ => ⟨.atom (.realCopy k i),k+1,_,Poly.num 1,fun a h' s hw hs =>
    ⟨_,Ev.rd s _ _,Frame.R le_rfl hw,by simp [h a h' s hs]⟩⟩

lemma N.cast (F : N C f) : R C (fun a => (f a : ℝ)) := by
  intro k hk
  obtain ⟨a,W,T,hT,H⟩ := F k hk
  refine ⟨a ;;ₘ .atom (.natToReal k k),W+k+1,_,hT.add (.num 1),fun b h s hw hs => ?_⟩
  obtain ⟨u,e,hu,ht⟩ := H b h s (by omega) hs
  exact ⟨_,e.seq (Ev.cast u _ _),hu.trans (Frame.R le_rfl (by omega)),by simp [ht]⟩
lemma R.nat (C : Ctx α) (i : ℕ) : R C (fun _ => (i:ℝ)) := (N.const C i).cast

lemma N.op (F : N C f) (G : N C g) (o : ℕ → ℕ → ℕ) (I : ℕ → ℕ → ℕ → Instruction)
    (e : ∀ s d i j, Ev (.atom (I d i j)) s (s.N d (o (s.n i) (s.n j))) 1) :
    N C (fun a => o (f a) (g a)) := by
  intro k hk
  obtain ⟨a,W,T,hT,H⟩ := F k hk
  obtain ⟨b,V,U,hU,G⟩ := G (k+1) (by omega)
  refine ⟨a ;;ₘ b ;;ₘ .atom (I k k (k+1)),W+V,_,hT.add (hU.add (.num 1)),fun z h s hw hs => ?_⟩
  obtain ⟨u,ea,hu,ht⟩ := H z h s (by omega) hs
  obtain ⟨v,eb,hv,hr⟩ := G z h u (by omega) (C.stable hs (hu.le hk))
  refine ⟨_,ea.seq (eb.seq (e _ _ _ _)),hu.trans ((hv.le (by omega)).trans (Frame.N le_rfl)),?_⟩
  rw [nN,hv.n _ (by omega),ht,hr]

lemma N.add (F : N C f) (G : N C g) : N C (fun a => f a + g a) := F.op G (·+·) .natAdd Ev.na
lemma N.sub (F : N C f) (G : N C g) : N C (fun a => f a - g a) := F.op G (·-·) .natSub Ev.ns
lemma N.mul (F : N C f) (G : N C g) : N C (fun a => f a * g a) := F.op G (·*·) .natMul Ev.nm
lemma N.succ (F : N C f) : N C (fun a => f a + 1) := F.add (.const C 1)

lemma R.op (F : R C x) (G : R C y) (o : ℝ → ℝ → ℝ) (I : ℕ → ℕ → ℕ → Instruction)
    (e : ∀ s d i j, Ev (.atom (I d i j)) s (s.R d (o (s.r i) (s.r j))) 1) :
    R C (fun a => o (x a) (y a)) := by
  intro k hk
  obtain ⟨a,W,T,hT,H⟩ := F k hk
  obtain ⟨b,V,U,hU,G⟩ := G (k+1) (by omega)
  refine ⟨a ;;ₘ b ;;ₘ .atom (I k k (k+1)),W+V+k+1,_,hT.add (hU.add (.num 1)),fun z h s hw hs => ?_⟩
  obtain ⟨u,ea,hu,ht⟩ := H z h s (by omega) hs
  obtain ⟨v,eb,hv,hr⟩ := G z h u (by omega) (C.stable hs (hu.le hk))
  refine ⟨_,ea.seq (eb.seq (e _ _ _ _)),hu.trans ((hv.le (by omega)).trans (Frame.R le_rfl (by omega))),?_⟩
  rw [rR,hv.r _ (by omega),ht,hr]

lemma R.add (F : R C x) (G : R C y) : R C (fun a => x a + y a) := F.op G (·+·) .realAdd Ev.ra
lemma R.sub (F : R C x) (G : R C y) : R C (fun a => x a - y a) := F.op G (·-·) .realSub Ev.rs
lemma R.mul (F : R C x) (G : R C y) : R C (fun a => x a * y a) := F.op G (·*·) .realMul Ev.rm
lemma R.div (F : R C x) (G : R C y) : R C (fun a => x a / y a) := F.op G (·/·) .realDiv Ev.rq
lemma R.neg (F : R C x) : R C (fun a => -x a) := by simpa using (R.zero C).sub F

lemma R.branch {δ : Type} {get : Reg → ℕ → δ} {v z : α → δ}
    (F : R C x) (G : R C y) (V : Can C get v) (Z : Can C get z) :
    Can C get (fun a => if x a ≤ y a then v a else z a) := by
  intro k hk
  obtain ⟨a,W,T,hT,H⟩ := F k hk
  obtain ⟨b,U,L,hL,G⟩ := G (k+1) (by omega)
  obtain ⟨c,I,M,hM,P⟩ := V k hk
  obtain ⟨d,J,Q,hQ,Y⟩ := Z k hk
  refine ⟨a ;;ₘ b ;;ₘ .cond k (k+1) c d,W+U+I+J,_,
    hT.add (hL.add ((Poly.num 2).add (hM.add hQ))),fun w h s hw hs => ?_⟩
  obtain ⟨u,ea,hu,ht⟩ := H w h s (by omega) hs
  obtain ⟨l,eb,hl,hr⟩ := G w h u (by omega) (C.stable hs (hu.le hk))
  have ha := hu.trans (hl.le (by omega))
  have hb := C.stable hs (ha.le hk)
  by_cases hxy : x w ≤ y w
  · simp only [if_pos hxy]
    obtain ⟨t,ec,hc,hd⟩ := P w h l (by omega) hb
    have hle : l.r k ≤ l.r (k+1) := by rw [hl.r _ (by omega),ht,hr]; exact hxy
    exact ⟨_,ea.seq (eb.seq ((Ev.yes hle ec).mono (by omega))),ha.trans hc,hd⟩
  · simp only [if_neg hxy]
    obtain ⟨t,ec,hc,hd⟩ := Y w h l (by omega) hb
    have hle : ¬l.r k ≤ l.r (k+1) := by rw [hl.r _ (by omega),ht,hr]; exact hxy
    exact ⟨_,ea.seq (eb.seq ((Ev.no hle ec).mono (by omega))),ha.trans hc,hd⟩

lemma R.le (F : R C x) (G : R C y) : B C (fun a => x a ≤ y a) :=
  F.branch G (R.one C) (R.zero C)
lemma B.ite {δ : Type} {get : Reg → ℕ → δ} {v z : α → δ} [∀ a, Decidable (p a)]
    (P : B C p) (V : Can C get v) (Z : Can C get z) :
    Can C get (fun a => if p a then v a else z a) := by
  have h := (R.one C).branch P V Z
  exact h.congr (fun a => by by_cases e : p a <;> simp [tag,e])

lemma B.not (P : B C p) : B C (fun a => ¬p a) := by
  exact (P.ite (R.zero C) (R.one C)).congr (fun a => by by_cases h : p a <;> simp [tag,h])
lemma B.and (P : B C p) (Q : B C q) : B C (fun a => p a ∧ q a) := by
  exact (P.ite Q (R.zero C)).congr (fun a => by by_cases h : p a <;> simp [tag,h])
lemma B.or (P : B C p) (Q : B C q) : B C (fun a => p a ∨ q a) := by
  exact (P.ite (R.one C) Q).congr (fun a => by by_cases h : p a <;> simp [tag,h])
lemma B.imp (P : B C p) (Q : B C q) : B C (fun a => p a → q a) :=
  (P.not.or Q).iff (fun a => by tauto)
lemma B.same (P : B C p) (Q : B C q) : B C (fun a => p a ↔ q a) :=
  ((P.imp Q).and (Q.imp P)).iff (fun a => by tauto)
lemma R.lt (F : R C x) (G : R C y) : B C (fun a => x a < y a) :=
  (G.le F).not.iff (fun _ => not_le)
lemma R.eq (F : R C x) (G : R C y) : B C (fun a => x a = y a) :=
  ((F.le G).and (G.le F)).iff (fun _ => le_antisymm_iff.symm)
lemma N.le (F : N C f) (G : N C g) : B C (fun a => f a ≤ g a) := by
  exact (F.cast.le G.cast).iff (fun _ => by exact_mod_cast Iff.rfl)
lemma N.lt (F : N C f) (G : N C g) : B C (fun a => f a < g a) := by
  exact (F.cast.lt G.cast).iff (fun _ => by exact_mod_cast Iff.rfl)
lemma N.eq (F : N C f) (G : N C g) : B C (fun a => f a = g a) := by
  exact (F.cast.eq G.cast).iff (fun _ => by exact_mod_cast Iff.rfl)

end
end DM
end
section

namespace DM
noncomputable section
open scoped Classical
variable {α β : Type} {C : Ctx α} {D : Ctx β}
variable {k i j l x h : ℕ} {s t u : Reg}

lemma Ev.repeat {a : Cmd} {n T : ℕ} (I : ℕ → Reg → Prop)
    (start : I 0 s) (cond : ∀ b t, I b t → t.n i = b ∧ t.n j = n)
    (step : ∀ b t, b < n → I b t → ∃ u, Ev a t u T ∧ I (b+1) u)
    (hn : n ≤ l) : ∃ t, Ev (.loop i j a) s t (1+l*(T+2)) ∧ I n t := by
  suffices h : ∀ m b t, b+m=n → I b t →
      ∃ u, Ev (.loop i j a) t u (1+m*(T+2)) ∧ I n u by
    obtain ⟨u,e,g⟩ := h n 0 s (by omega) start
    exact ⟨u,e.mono (Nat.add_le_add_left (Nat.mul_le_mul_right _ hn) _),g⟩
  intro m
  induction m with
  | zero =>
    intro b t hm ht
    obtain ⟨hi,hj⟩ := cond b t ht
    rw [Nat.add_zero] at hm
    subst b
    simp only [Nat.zero_mul,Nat.add_zero]
    exact ⟨t,Ev.stop (by omega),ht⟩
  | succ m ih =>
    intro b t hm ht
    obtain ⟨hi,hj⟩ := cond b t ht
    obtain ⟨u,e,hu⟩ := step b t (by omega) ht
    obtain ⟨v,f,hv⟩ := ih _ _ (by omega) hu
    exact ⟨v,(Ev.step (by omega) e f).mono (by rw [Nat.succ_mul];omega),hv⟩

/-- Insert one loop counter at a specified fresh register. -/
def pin (C : Ctx α) (n : α → ℕ) (k : ℕ) (hk : C.cap ≤ k) : Ctx (Σ a, Fin (n a)) where
  sz a := C.sz a.1
  cap := k+3
  min := by have := C.min;omega
  ok a h s := C.ok a.1 h s ∧ s.n k = a.2.val
  stable := by
    intro a h s t hs f
    exact ⟨C.stable hs.1 (f.le (by omega)),(f.n k (by omega)).trans hs.2⟩
  pos := fun hs => C.pos hs.1

lemma pinExt {n : α → ℕ} {hk : C.cap ≤ k} : Ext (pin C n k hk) C Sigma.fst :=
  ⟨fun _ => rfl,show C.cap ≤ k+3 by omega,fun h => h.1⟩
lemma pinN {n : α → ℕ} {hk : C.cap ≤ k} : N (pin C n k hk) (fun a => a.2.val) :=
  N.reg k (fun _ _ _ h => h.2)

def Small (C : Ctx α) (n : α → ℕ) : Prop := ∀ a, n a ≤ pitch (C.sz a)
def Each (C : Ctx α) (n : α → ℕ) (f : (a : α) → Fin (n a) → ℝ) : Prop :=
  ∀ {β : Type} {D : Ctx β} {p : β → α}, Ext D C p → ∀ i : (b : β) → Fin (n (p b)),
    N D (fun b => (i b).val) → R D (fun b => f (p b) (i b))
variable {n : α → ℕ} {f : (a : α) → Fin (n a) → ℝ}
lemma Small.ext {p : β → α} (h : Small C n) (e : Ext D C p) : Small D (fun b => n (p b)) :=
  fun b => by rw [e.sz];exact h _
lemma Each.ext {p : β → α} (h : Each C n f) (e : Ext D C p) :
    Each D (fun b => n (p b)) (fun b => f (p b)) := fun g => h (e.comp g)

def init (k : ℕ) (b : Cmd) :=
  b ;;ₘ .atom (.natConst k 0) ;;ₘ .atom (.natConst (k+2) 1)
def inc (k : ℕ) : Cmd := .atom (.natAdd k k (k+2))

lemma init_ev {b : Cmd} {T n : ℕ} (e : Ev b s t T) (ft : Frame (k+1) x h s t)
    (ht : t.n (k+1) = n) : ∃ u, Ev (init k b) s u (T+2) ∧ Frame k x h s u ∧
      u.n k = 0 ∧ u.n (k+1) = n ∧ u.n (k+2) = 1 := by
  refine ⟨_,e.seq ((Ev.nc t k 0).seq (Ev.nc _ (k+2) 1)),?_,?_,?_,by simp⟩
  · exact (ft.le (by omega)).trans ((Frame.N le_rfl).trans (Frame.N (by omega)))
  · rw [nN_ne (by omega),nN]
  rw [nN_ne (by omega),nN_ne (by omega),ht]

def part {n : ℕ} (f : Fin n → ℝ) (m : ℕ) :=
  ∑ i ∈ Finset.range m, if h : i < n then f ⟨i,h⟩ else 0

lemma part_fin {n : ℕ} (f : Fin n → ℝ) : part f n = ∑ i, f i := by
  rw [part,Finset.sum_fin_eq_sum_range]

set_option maxHeartbeats 700000 in
lemma R.sum (hn : N C n) (hs : Small C n) (hf : Each C n f) :
    R C (fun a => ∑ i, f a i) := by
  intro k hk
  obtain ⟨b,W,T,hT,H⟩ := hn (k+1) (by omega)
  have body : R (pin C n k hk) (fun a => f a.1 a.2) := hf pinExt Sigma.snd pinN
  obtain ⟨a,U,L,hL,G⟩ := body (k+3) le_rfl
  let c := a ;;ₘ .atom (.realAdd k k (k+3)) ;;ₘ inc k
  refine ⟨init k b ;;ₘ .atom (.realConst k 0) ;;ₘ .loop k (k+1) c,W+U+k+1,_,
    (hT.add (.num 2)).add ((Poly.num 1).add ((Poly.num 1).add (Poly.size.mul
      ((hL.add (.num 2)).add (.num 2))))),fun z h s hw hz => ?_⟩
  obtain ⟨v,eb,fv,hv⟩ := H z h s (by omega) hz
  obtain ⟨t,et,ft,ht0,ht1,ht2⟩ := init_ev eb fv hv
  let I := fun i (v : Reg) => Frame k (C.sz z) h s v ∧ v.n k = i ∧ v.n (k+1) = n z ∧
    v.n (k+2) = 1 ∧ v.r k = part (f z) i
  have h0 : I 0 (t.R k ((0:ℚ):ℝ)) := by
    exact ⟨ft.trans (Frame.R le_rfl (by omega)),ht0,ht1,ht2,by simp [part]⟩
  have step : ∀ i v, i < n z → I i v → ∃ u, Ev c v u (L (C.sz z)+2) ∧ I (i+1) u := by
    intro i v hi g
    obtain ⟨fv,hv0,hv1,hv2,sum⟩ := g
    obtain ⟨u,eu,fu,hu⟩ := G ⟨z,i,hi⟩ h v (by omega) ⟨C.stable hz (fv.le hk),hv0⟩
    let l := u.R k (u.r k + u.r (k+3))
    refine ⟨_,eu.seq ((Ev.ra u k k (k+3)).seq (Ev.na l k k (k+2))),?_,?_,?_,?_,?_⟩
    · exact (fv.trans (fu.le (by omega))).trans ((Frame.R le_rfl (by omega)).trans (Frame.N le_rfl))
    · rw [nN,show l.n = u.n by rfl,fu.n k (by omega),fu.n (k+2) (by omega),hv0,hv2]
    · rw [nN_ne (by omega),show l.n = u.n by rfl,fu.n _ (by omega),hv1]
    · rw [nN_ne (by omega),show l.n = u.n by rfl,fu.n _ (by omega),hv2]
    rw [rN,show l.r k = _ from rR u k _,fu.r _ (by omega),sum,hu,part,part,Finset.sum_range_succ,dif_pos hi]
  obtain ⟨u,e,fu,_,_,_,hu⟩ := Ev.repeat (i := k) (j := k+1) I h0
    (fun _ _ g => ⟨g.2.1,g.2.2.1⟩) step (hs z)
  exact ⟨u,et.seq ((Ev.rc t _ _).seq e),fu,hu.trans (part_fin _)⟩
end
end DM
end
section
namespace DM
noncomputable section
open scoped Classical
variable {α β : Type} {C : Ctx α} {D : Ctx β}
variable {k i j l x h b : ℕ} {s t u : Reg}
variable {n : α → ℕ} {f : (a : α) → Fin (n a) → ℝ}

def pointer (b i j : ℕ) : Cmd :=
  .atom (.natConst i b) ;;ₘ .atom (.natMul i i 2) ;;ₘ .atom (.natAdd i 3 i) ;;ₘ .atom (.natAdd i i j)
@[simp] lemma nOverwrite (s : Reg) (d i j : ℕ) : (s.N d i).N d j = s.N d j := by simp [Reg.N]
lemma ptr_run (b : ℕ) (hi : 4 ≤ i) (hj : j ≠ i) (h2 : s.n 2 = pitch x) (h3 : s.n 3 = h) :
    Ev (pointer b i j) s (s.N i (addr x h b (s.n j))) 4 := by
  have e := (Ev.nc s i b).seq ((Ev.nm _ i i 2).seq ((Ev.na _ i 3 i).seq (Ev.na _ i i j)))
  simpa only [pointer,nOverwrite,nN,nN_ne (by omega : 2 ≠ i),nN_ne (by omega : 3 ≠ i),nN_ne hj,
    h2,h3,Nat.reduceAdd,addr] using e

lemma R.bank {i : α → ℕ} {v : α → ℝ} (b : ℕ) (hi : N C i)
    (hv : ∀ a h s, C.ok a h s → s.r (addr (C.sz a) h b (i a)) = v a) : R C v := by
  intro k hk
  obtain ⟨a,W,T,hT,H⟩ := hi k hk
  refine ⟨a ;;ₘ pointer b (k+1) k ;;ₘ .atom (.realLoad k (k+1)),W+k+1,_,hT.add (.num 5),
    fun y h s hw hs => ?_⟩
  obtain ⟨t,et,ft,ht⟩ := H y h s (by omega) hs
  have g := C.stable hs (ft.le hk)
  obtain ⟨h2,h3⟩ := C.pos g
  have e := ptr_run b (i := k+1) (j := k) (by have := C.min;omega) (by omega) h2 h3
  refine ⟨_,et.seq (e.seq (Ev.load _ k (k+1))),?_,?_⟩
  · exact ft.trans ((Frame.N (by omega)).trans (Frame.R le_rfl (by omega)))
  rw [rR,rN,nN,ht,hv _ _ _ g]

def Table (x h b : ℕ) (s : Reg) {m : ℕ} (v : Fin m → ℝ) : Prop :=
  ∀ i : Fin m, s.r (addr x h b i.val) = v i

lemma Table.move {m : ℕ} {v : Fin m → ℝ} (g : Table x h b s v) (f : Frame k x h s t)
    (hb : b < k) (hm : m ≤ pitch x) : Table x h b t v :=
  fun i => (f.heap b hb i.val (i.isLt.trans_le hm)).trans (g i)

def Maps (C : Ctx α) (k : ℕ) (n : α → ℕ) (v : (a : α) → Fin (n a) → ℝ) : Prop :=
  ∃ (a : Cmd) (W : ℕ) (T : ℕ → ℕ), Poly T ∧
    ∀ x h s, W ≤ h → C.ok x h s → ∃ t,
      Ev a s t (T (C.sz x)) ∧ Frame k (C.sz x) h s t ∧ Table (C.sz x) h k t (v x)

set_option maxHeartbeats 900000 in
lemma Each.maps (hn : N C n) (hs : Small C n) (hf : Each C n f) (hk : C.cap ≤ k) :
    Maps C k n f := by
  obtain ⟨b,W,T,hT,H⟩ := hn (k+1) (by omega)
  have body : R (pin C n k hk) (fun a => f a.1 a.2) := hf pinExt Sigma.snd pinN
  obtain ⟨a,U,L,hL,G⟩ := body (k+3) le_rfl
  let c := a ;;ₘ pointer k (k+3) k ;;ₘ .atom (.realStore (k+3) (k+3)) ;;ₘ inc k
  refine ⟨init k b ;;ₘ .loop k (k+1) c,W+U+k+1,_,
    (hT.add (.num 2)).add ((Poly.num 1).add (Poly.size.mul
      ((hL.add (.num 6)).add (.num 2)))),fun z h s hw hz => ?_⟩
  obtain ⟨v,eb,fv,hv⟩ := H z h s (by omega) hz
  obtain ⟨t,et,ft,ht0,ht1,ht2⟩ := init_ev eb fv hv
  let I := fun i (v : Reg) => Frame k (C.sz z) h s v ∧ v.n k = i ∧ v.n (k+1) = n z ∧
    v.n (k+2) = 1 ∧ ∀ j : Fin (n z), j.val < i → v.r (addr (C.sz z) h k j.val) = f z j
  have h0 : I 0 t := ⟨ft,ht0,ht1,ht2,by intro j hj; omega⟩
  have step : ∀ i v, i < n z → I i v → ∃ u, Ev c v u (L (C.sz z)+6) ∧ I (i+1) u := by
    intro i v hi g
    obtain ⟨fv,hv0,hv1,hv2,hg⟩ := g
    obtain ⟨u,eu,fu,hu⟩ := G ⟨z,i,hi⟩ h v (by omega) ⟨C.stable hz (fv.le hk),hv0⟩
    change Frame (k+3) (C.sz z) h v u at fu
    have fk := fv.trans (fu.le (by omega))
    have hki := (fu.n k (by omega)).trans hv0
    obtain ⟨h2,h3⟩ := C.pos (C.stable hz (fk.le hk))
    have ep := ptr_run k (i := k+3) (j := k) (by have := C.min;omega) (by omega) h2 h3
    rw [hki] at ep
    let l := u.N (k+3) (addr (C.sz z) h k i)
    have es := Ev.store l (k+3) (k+3)
    rw [show l.n (k+3) = _ from nN u _ _] at es
    let d := l.R (addr (C.sz z) h k i) (l.r (k+3))
    refine ⟨_,eu.seq (ep.seq (es.seq (Ev.na d k k (k+2)))),?_,?_,?_,?_,?_⟩
    · exact fk.trans ((Frame.N (by omega)).trans ((Frame.store (by omega) le_rfl).trans (Frame.N le_rfl)))
    · simp only [nN,d,l,nR,nN_ne (by omega : k ≠ k+3),nN_ne (by omega : k+2 ≠ k+3),
        hki,fu.n (k+2) (by omega),hv2]
    · rw [nN_ne (by omega),show d.n = l.n by rfl,nN_ne (by omega),fu.n _ (by omega),hv1]
    · rw [nN_ne (by omega),show d.n = l.n by rfl,nN_ne (by omega),fu.n _ (by omega),hv2]
    intro j hj
    rw [rN]
    by_cases he : j.val = i
    · rw [show j = ⟨i,hi⟩ from Fin.ext he]
      exact (rR l (addr (C.sz z) h k i) (l.r (k+3))).trans hu
    have hw' := hs z
    have hne : addr (C.sz z) h k j.val ≠ addr (C.sz z) h k i := by unfold addr;omega
    exact (rR_ne hne).trans ((fu.heap k (by omega) _ (by omega)).trans (hg j (by omega)))
  obtain ⟨u,e,fu,_,_,_,hu⟩ := Ev.repeat (i := k) (j := k+1) I h0
    (fun _ _ g => ⟨g.2.1,g.2.2.1⟩) step (hs z)
  exact ⟨u,et.seq e,fu,fun j => hu j j.isLt⟩

end
end DM
end
section
namespace DM
noncomputable section
open scoped Classical

variable {x h k n : ℕ} {s : Reg} {f : Fin n → ℝ}
def copyItem (k : ℕ) : Cmd :=
  pointer (k+3) (k+6) (k+3) ;;ₘ .atom (.realLoad (k+6) (k+6)) ;;ₘ
  pointer k (k+6) (k+3) ;;ₘ .atom (.realStore (k+6) (k+6)) ;;ₘ inc (k+3)
def copyBank (k : ℕ) : Cmd :=
  init (k+3) (.atom (.natCopy (k+4) 2)) ;;ₘ .loop (k+3) (k+4) (copyItem k)

set_option maxHeartbeats 1300000 in
lemma copy_run (hk : 4 ≤ k) (hw : k+6 < h) (hn : n ≤ pitch x) (h2 : s.n 2 = pitch x) (h3 : s.n 3 = h)
    (ht : Table x h (k+3) s f) :
    ∃ t, Ev (copyBank k) s t (3+(1+pitch x*(11+2))) ∧ Frame k x h s t ∧
      (∀ i < k+3, t.n i = s.n i) ∧ Table x h k t f := by
  have ea := Ev.nd s (k+4) 2
  let v := ((s.N (k+4) (s.n 2)).N (k+3) 0).N (k+5) 1
  have e := ea.seq ((Ev.nc _ (k+3) 0).seq (Ev.nc _ (k+5) 1))
  have fv : Frame (k+3) x h s v :=
    (Frame.N (by omega)).trans ((Frame.N le_rfl).trans (Frame.N (by omega)))
  let I := fun i (u : Reg) => Frame k x h s u ∧ (∀ j < k+3, u.n j = s.n j) ∧ u.n (k+3) = i ∧
    u.n (k+4) = pitch x ∧ u.n (k+5) = 1 ∧ Table x h (k+3) u f ∧
    ∀ j : Fin n, j.val < i → u.r (addr x h k j.val) = f j
  have hstart : I 0 v := by
    refine ⟨fv.le (by omega),fv.n,?_,?_,by simp [v],ht,by intro j hj; omega⟩
    · unfold v;rw [nN_ne (by omega),nN]
    · unfold v;rw [nN_ne (by omega),nN_ne (by omega),nN,h2]
  have step : ∀ i t, i < pitch x → I i t → ∃ u, Ev (copyItem k) t u 11 ∧ I (i+1) u := by
    intro i t hi g
    obtain ⟨ft,nt,ht0,ht1,htc,gt,hg⟩ := g
    have h2' := (ft.n 2 (by omega)).trans h2
    have h3' := (ft.n 3 (by omega)).trans h3
    have e1 := ptr_run (k+3) (i := k+6) (j := k+3) (by omega) (by omega) h2' h3'
    rw [ht0] at e1
    let a := t.N (k+6) (addr x h (k+3) i)
    have e2 := Ev.load a (k+6) (k+6)
    rw [show a.n (k+6) = _ from nN t _ _,show a.r = t.r by rfl] at e2
    let b := a.R (k+6) (t.r (addr x h (k+3) i))
    have fb : Frame (k+6) x h t b := (Frame.N le_rfl).trans (Frame.R le_rfl hw)
    have e3 := ptr_run k (i := k+6) (j := k+3) (by omega) (by omega)
      ((fb.n 2 (by omega)).trans h2') ((fb.n 3 (by omega)).trans h3')
    rw [fb.n _ (by omega),ht0] at e3
    let c := b.N (k+6) (addr x h k i)
    have fc : Frame (k+6) x h t c := fb.trans (Frame.N le_rfl)
    have e4 := Ev.store c (k+6) (k+6)
    rw [show c.n (k+6) = _ from nN b _ _,show c.r (k+6) = _ from rR a _ _] at e4
    let d := c.R (addr x h k i) (t.r (addr x h (k+3) i))
    have nd : ∀ j < k+6, d.n j = t.n j := fc.n
    refine ⟨_,e1.seq (e2.seq (e3.seq (e4.seq (Ev.na d (k+3) (k+3) (k+5))))),
      ?_,?_,?_,?_,?_,?_,?_⟩
    · exact ft.trans ((fc.le (by omega)).trans ((Frame.store (by omega) le_rfl).trans (Frame.N (by omega))))
    · intro j hj;rw [nN_ne (by omega),nd j (by omega),nt j hj]
    · rw [nN,nd _ (by omega),nd _ (by omega),ht0,htc]
    · rw [nN_ne (by omega),nd _ (by omega),ht1]
    · rw [nN_ne (by omega),nd _ (by omega),htc]
    · intro j
      have hne := (addr_lt (h := h) (j := j.val) (by omega : k < k+3) hi).ne.symm
      rw [rN]
      exact (rR_ne hne).trans ((fc.heap _ (by omega) _ (j.isLt.trans_le hn)).trans (gt j))
    intro j hj
    rw [rN]
    by_cases he : j.val = i
    · rw [he]
      exact (rR c _ _).trans (by rw [← he];exact gt j)
    have hne : addr x h k j.val ≠ addr x h k i := by unfold addr;omega
    exact (rR_ne hne).trans ((fc.heap _ (by omega) _ (j.isLt.trans_le hn)).trans (hg j (by omega)))
  obtain ⟨u,g,fu,nu,_,_,_,_,hu⟩ := Ev.repeat (i := k+3) (j := k+4) I hstart
    (fun _ _ z => ⟨z.2.2.1,z.2.2.2.1⟩) step le_rfl
  exact ⟨u,e.seq g,fu,nu,fun j => hu j (j.isLt.trans_le hn)⟩
end
end DM
end
section
namespace DM
noncomputable section
open scoped Classical

variable {α β : Type} {C : Ctx α} {D : Ctx β} {p : β → α}
variable {k : ℕ} {n m : α → ℕ} {f : (a : α) → Fin (n a) → ℝ}
variable {v : (a : α) → ℕ → Fin (n a) → ℝ}

lemma Maps.each (hs : Small C n) (h : ∀ k ≥ C.cap, Maps C k n f) : Each C n f := by
  intro β D p e i hi k hk
  obtain ⟨a,W,T,hT,H⟩ := h k (e.cap.trans hk)
  obtain ⟨b,U,L,hL,G⟩ := hi (k+1) (by omega)
  refine ⟨a ;;ₘ b ;;ₘ pointer k (k+2) (k+1) ;;ₘ .atom (.realLoad k (k+2)),W+U+k+1,_,
    hT.add (hL.add (.num 5)),fun z h s hw hz => ?_⟩
  obtain ⟨u,eu,fu,hu⟩ := H _ h s (by omega) (e.ok hz)
  rw [← e.sz] at eu fu hu
  obtain ⟨t,et,ft,ht⟩ := G z h u (by omega) (D.stable hz (fu.le hk))
  have fk := fu.trans (ft.le (by omega))
  obtain ⟨h2,h3⟩ := D.pos (D.stable hz (fk.le hk))
  have ep := ptr_run k (i := k+2) (j := k+1) (by have := D.min;omega) (by omega) h2 h3
  have hm : n (p z) ≤ pitch (D.sz z) := hs.ext e z
  refine ⟨_,eu.seq (et.seq (ep.seq (Ev.load _ k (k+2)))),?_,?_⟩
  · exact fk.trans ((Frame.N (by omega)).trans (Frame.R le_rfl (by omega)))
  rw [rR,rN,nN,ht]
  exact hu.move ft (by omega) hm (i z)

def history (C : Ctx α) (n m : α → ℕ) (v : (a : α) → ℕ → Fin (n a) → ℝ)
    (k : ℕ) (hk : C.cap ≤ k) (hs : Small C n) : Ctx (Σ a, Fin (m a)) where
  sz a := C.sz a.1
  cap := k+3
  min := by have := C.min;omega
  ok a h s := C.ok a.1 h s ∧ s.n k = a.2.val ∧ Table (C.sz a.1) h k s (v a.1 a.2.val)
  stable := by
    intro a h s t h0 ft
    exact ⟨C.stable h0.1 (ft.le (by omega)),(ft.n _ (by omega)).trans h0.2.1,
      h0.2.2.move ft (by omega) (hs _)⟩
  pos := fun h => C.pos h.1

def Steps (C : Ctx α) (n m : α → ℕ) (v : (a : α) → ℕ → Fin (n a) → ℝ) : Prop :=
  ∀ {β : Type} {D : Ctx β} {p : β → α}, Ext D C p → ∀ j : (b : β) → Fin (m (p b)),
    N D (fun b => (j b).val) → Each D (fun b => n (p b)) (fun b => v (p b) (j b).val) →
    Each D (fun b => n (p b)) (fun b => v (p b) ((j b).val+1))

set_option maxHeartbeats 1200000 in
lemma Each.iter (hn : N C n) (hs : Small C n) (hm : N C m) (hs' : Small C m)
    (base : Each C n (fun a => v a 0)) (next : Steps C n m v) :
    Each C n (fun a => v a (m a)) := by
  apply Maps.each hs
  intro k hk
  have hk0 := C.min
  obtain ⟨a,W,T,hT,H⟩ := base.maps hn hs hk
  obtain ⟨b,U,L,hL,G⟩ := hm (k+1) (by omega)
  let D := history C n m v k hk hs
  have e : Ext D C Sigma.fst := ⟨fun _ => rfl,show C.cap ≤ k+3 by omega,fun h => h.1⟩
  have hj : N D (fun y => y.2.val) := N.reg k (fun _ _ _ h => h.2.1)
  have hv : Each D (fun y => n y.1) (fun y => v y.1 y.2.val) := by
    intro γ E p e' i hi
    apply R.bank k hi
    intro y h s hz
    rw [e'.sz]
    exact (e'.ok hz).2.2 (i y)
  have hh : Each D (fun y => n y.1) (fun y => v y.1 (y.2.val+1)) := next e Sigma.snd hj hv
  obtain ⟨c,V,M,hM,F⟩ := hh.maps (hn.ext e) (hs.ext e) (show D.cap ≤ k+3 from le_rfl)
  let body := c ;;ₘ copyBank k ;;ₘ inc k
  have hcopy := (Poly.num 3).add ((Poly.num 1).add (Poly.size.mul (.num (11+2))))
  refine ⟨a ;;ₘ init k b ;;ₘ .loop k (k+1) body,W+U+V+k+7,_,
    hT.add ((hL.add (.num 2)).add ((Poly.num 1).add (Poly.size.mul
      ((hM.add (hcopy.add (.num 1))).add (.num 2))))),fun z h s hw hz => ?_⟩
  obtain ⟨t,et,ft,ht⟩ := H z h s (by omega) hz
  obtain ⟨u,eu,fu,hu⟩ := G z h t (by omega) (C.stable hz (ft.le hk))
  have ea := (Ev.nc u k 0).seq (Ev.nc _ (k+2) 1)
  let l := (u.N k 0).N (k+2) 1
  let I := fun i (d : Reg) => Frame k (C.sz z) h s d ∧ d.n k = i ∧ d.n (k+1) = m z ∧
    d.n (k+2) = 1 ∧ Table (C.sz z) h k d (v z i)
  have hl : I 0 l := by
    refine ⟨ft.trans ((fu.le (by omega)).trans ((Frame.N le_rfl).trans (Frame.N (by omega)))),
      ?_,?_,by simp [l],show Table (C.sz z) h k u (v z 0) from Table.move (b := k) ht fu (by omega) (hs z)⟩
    · unfold l;rw [nN_ne (by omega),nN]
    unfold l;rw [nN_ne (by omega),nN_ne (by omega),hu]
  have step : ∀ i t, i < m z → I i t → ∃ u,
      Ev body t u (M (C.sz z) + ((3+(1+pitch (C.sz z)*(11+2)))+1)) ∧ I (i+1) u := by
    intro i r hi g
    obtain ⟨fr,hr0,hr1,hr2,hr⟩ := g
    obtain ⟨j,ej,fj,hj'⟩ := F ⟨z,i,hi⟩ h r (by omega) ⟨C.stable hz (fr.le hk),hr0,hr⟩
    change Frame (k+3) (C.sz z) h r j at fj
    have f' := fr.trans (fj.le (by omega))
    obtain ⟨h2,h3⟩ := C.pos (C.stable hz (f'.le hk))
    obtain ⟨d,ed,fd,nd,hd⟩ := copy_run (by omega : 4 ≤ k) (by omega) (hs z) h2 h3 hj'
    refine ⟨_,ej.seq (ed.seq (Ev.na d k k (k+2))),f'.trans (fd.trans (Frame.N le_rfl)),
      ?_,?_,?_,hd⟩
    · rw [nN,nd _ (by omega),nd _ (by omega),fj.n _ (by omega),fj.n _ (by omega),hr0,hr2]
    · rw [nN_ne (by omega),nd _ (by omega),fj.n _ (by omega),hr1]
    rw [nN_ne (by omega),nd _ (by omega),fj.n _ (by omega),hr2]
  obtain ⟨w,ew,fw,_,_,_,hw'⟩ := Ev.repeat (i := k) (j := k+1) I hl
    (fun _ _ g => ⟨g.2.1,g.2.2.1⟩) step (hs' z)
  exact ⟨w,et.seq ((eu.seq ea).seq ew),fw,hw'⟩
end
end DM
end
section
namespace DM
noncomputable section
open DynStochMatching.Reward
open scoped Classical

variable {x h k W : ℕ} {s t : Reg}

/-- Bootstrap the heap and counters using only natural registers. -/
def boot (W : ℕ) : Cmd :=
  .atom (.natAdd 2 0 1) ;;ₘ .atom (.natConst 3 1) ;;ₘ .atom (.natAdd 2 2 3) ;;ₘ
  .atom (.natMul 2 2 2) ;;ₘ .atom (.natMul 2 2 2) ;;ₘ .atom (.natMul 2 2 2) ;;ₘ
  .atom (.natConst 3 100) ;;ₘ .atom (.natMul 2 3 2) ;;ₘ
  .atom (.natConst 3 W) ;;ₘ .atom (.natAdd 3 3 2)
def headReg (n m h : ℕ) (t : Reg) : Prop :=
  t.n 0 = n ∧ t.n 1 = m ∧ t.n 2 = pitch (n+m) ∧ t.n 3 = h

set_option maxHeartbeats 1000000 in
lemma boot_run (W : ℕ) (s : Reg) : ∃ t,
    Ev (boot W) s t 10 ∧ headReg (s.n 0) (s.n 1) (W+pitch (s.n 0+s.n 1)) t ∧ t.r=s.r := by
  refine ⟨_,(Ev.na s 2 0 1).seq ((Ev.nc _ 3 1).seq ((Ev.na _ 2 2 3).seq
    ((Ev.nm _ 2 2 2).seq ((Ev.nm _ 2 2 2).seq ((Ev.nm _ 2 2 2).seq
    ((Ev.nc _ 3 100).seq ((Ev.nm _ 2 3 2).seq ((Ev.nc _ 3 W).seq (Ev.na _ 3 3 2))))))))),?_,rfl⟩
  simp [headReg,Reg.N,pitch]
  ring

def beginIn : Cmd :=
  .atom (.natConst 4 0) ;;ₘ .atom (.natConst 5 1) ;;ₘ .loop 4 2 (
    .atom (.natAdd 6 3 4) ;;ₘ .atom (.realLoad 0 4) ;;ₘ
    .atom (.realStore 6 0) ;;ₘ .atom (.natAdd 4 4 5))

lemma in_run (n m : ℕ) (hs : headReg n m h s) (hw : pitch (n+m) ≤ h) :
    ∃ t, Ev beginIn s t (2+(1+pitch (n+m)*6)) ∧ headReg n m h t ∧
      ∀ i < pitch (n+m), t.r (addr (n+m) h 0 i) = s.r i := by
  let L := pitch (n+m)
  have hp : 0 < pitch (n+m) := by unfold pitch;positivity
  let I := fun i (t : Reg) => headReg n m h t ∧ t.n 4 = i ∧ t.n 5 = 1 ∧
    (∀ j, i ≤ j → j < L → t.r j = s.r j) ∧ (∀ j < i, t.r (h+j) = s.r j)
  let u := (s.N 4 0).N 5 1
  have h0 : I 0 u := by
    refine ⟨?_,by simp [u,Reg.N],by simp [u],fun _ _ _ => rfl,by simp⟩
    simpa [headReg,u,Reg.N] using hs
  let a : Cmd := .atom (.natAdd 6 3 4) ;;ₘ .atom (.realLoad 0 4) ;;ₘ
    .atom (.realStore 6 0) ;;ₘ .atom (.natAdd 4 4 5)
  have step : ∀ i t, i < L → I i t → ∃ v, Ev a t v 4 ∧ I (i+1) v := by
    intro i t hi ht
    obtain ⟨hh,h4,h5,hl,hu⟩ := ht
    have h3 := hh.2.2.2
    have e := (Ev.na t 6 3 4).seq ((Ev.load _ 0 4).seq ((Ev.store _ 6 0).seq (Ev.na _ 4 4 5)))
    simp only [rN,nR,nN,rR,nN_ne (by decide : 4 ≠ 6),nN_ne (by decide : 5 ≠ 6),
      h3,h4,h5,hl i le_rfl hi] at e
    refine ⟨_,e,?_,by simp,?_,?_,?_⟩
    · simpa [headReg,Reg.N,Reg.R] using hh
    · simp [Reg.N,Reg.R,h5]
    · intro j hj hj'
      unfold L at hj'
      rw [rN,rR_ne (by omega),rR_ne (by omega),rN,hl j (by omega) hj']
    intro j hj
    rw [rN]
    by_cases he : j=i
    · subst j;rw [rR]
    rw [rR_ne (by omega),rR_ne (by omega),rN,hu j (by omega)]
  obtain ⟨v,e,hv,_,_,_,g⟩ := Ev.repeat (i := 4) (j := 2) I h0
    (fun _ _ z => ⟨z.2.1,z.1.2.2.1⟩) step le_rfl
  refine ⟨v,(Ev.nc s 4 0).seq ((Ev.nc _ 5 1).seq e) |>.mono (by omega),hv,?_⟩
  simpa [addr,L] using g

def finish : Cmd :=
  .atom (.natConst 4 0) ;;ₘ .atom (.natConst 5 1) ;;ₘ .loop 4 2 (
    (.atom (.natSub 6 2 4) ;;ₘ .atom (.natSub 6 6 5)) ;;ₘ
    pointer 4 7 6 ;;ₘ .atom (.realLoad 0 7) ;;ₘ .atom (.realStore 6 0) ;;ₘ .atom (.natAdd 4 4 5))

set_option maxHeartbeats 1100000 in
lemma finish_run (h2 : s.n 2 = pitch x) (h3 : s.n 3 = h) (hw : pitch x ≤ h) :
    ∃ t, Ev finish s t (2+(1+pitch x*11)) ∧
      ∀ i < pitch x, t.r i = s.r (addr x h 4 i) := by
  let L := pitch x
  have hp : 0 < pitch x := by unfold pitch;positivity
  let I := fun i (t : Reg) => t.n 2 = L ∧ t.n 3 = h ∧ t.n 4 = i ∧ t.n 5 = 1 ∧
    (∀ j ≥ h, t.r j = s.r j) ∧ (∀ j, L ≤ j+i → j < L → t.r j = s.r (addr x h 4 j))
  let u := (s.N 4 0).N 5 1
  have h0 : I 0 u := by
    refine ⟨?_,?_,by simp [u,Reg.N],by simp [u],fun _ _ => rfl,?_⟩
    · simp [u,Reg.N,h2,L]
    · simp [u,Reg.N,h3]
    intro j hj hj';omega
  let a : Cmd := (.atom (.natSub 6 2 4) ;;ₘ .atom (.natSub 6 6 5)) ;;ₘ
    pointer 4 7 6 ;;ₘ .atom (.realLoad 0 7) ;;ₘ .atom (.realStore 6 0) ;;ₘ .atom (.natAdd 4 4 5)
  have step : ∀ i t, i < L → I i t → ∃ v, Ev a t v 9 ∧ I (i+1) v := by
    intro i t hi ht
    obtain ⟨ht2,ht3,h4,h5,hl,hu⟩ := ht
    let j := L-i-1
    have hj : j < h := by change L ≤ h at hw;unfold j;omega
    have e := (Ev.ns t 6 2 4).seq (Ev.ns _ 6 6 5)
    simp only [nN,nN_ne (by decide : 5 ≠ 6),ht2,h4,h5,nOverwrite] at e
    let b := t.N 6 j
    have ep := ptr_run 4 (s := b) (x := x) (h := h) (by decide : 4 ≤ 7) (by decide : 6 ≠ 7)
      (by simp [b,Reg.N,ht2,L]) (by simp [b,Reg.N,ht3])
    rw [show b.n 6 = j by simp [b]] at ep
    let c := b.N 7 (addr x h 4 j)
    have g := (Ev.load c 0 7).seq ((Ev.store _ 6 0).seq (Ev.na _ 4 4 5))
    simp only [c,b,rN,nR,nN,rR,nN_ne (by decide : 6 ≠ 7),nN_ne (by decide : 4 ≠ 7),
      nN_ne (by decide : 5 ≠ 7),nN_ne (by decide : 4 ≠ 6),nN_ne (by decide : 5 ≠ 6),h4,h5,
      hl (addr x h 4 j) (by unfold addr;omega)] at g
    refine ⟨_,e.seq (ep.seq g),?_,?_,by simp,?_,?_,?_⟩
    · simp [Reg.N,Reg.R,ht2]
    · simp [Reg.N,Reg.R,ht3]
    · simp [Reg.N,Reg.R,h5]
    · intro l hl'
      rw [rN,rR_ne (by omega),rR_ne (by omega),rN,rN,hl l hl']
    intro l hl' hl''
    rw [rN]
    by_cases he : l = j
    · subst l;rw [rR]
    unfold j at he
    rw [rR_ne (by unfold j;omega),rR_ne (by omega),rN,rN,hu l (by omega) hl'']
  obtain ⟨v,e,_,_,_,_,_,g⟩ := Ev.repeat (i := 4) (j := 2) I h0
    (fun _ _ z => ⟨z.2.2.1,z.1⟩) step le_rfl
  exact ⟨v,((Ev.nc s 4 0).seq ((Ev.nc _ 5 1).seq e)).mono (by omega),fun j hj => g j (by omega) hj⟩

end
end DM
end
section

namespace DM
noncomputable section
open DynStochMatching.Reward
open scoped Classical

structure Task (α : Type) where
  n : α → ℕ
  m : α → ℕ
  input : α → List ℝ
  output : α → List ℝ
  O : α → LinearOracle

variable {α : Type} (A : Task α)
def Task.sz (a : α) := A.n a + A.m a
def Task.start : Ctx α where
  sz := A.sz
  cap := 4
  min := le_rfl
  ok a h s := headReg (A.n a) (A.m a) h s ∧
    ∀ i < pitch (A.sz a), s.r (addr (A.sz a) h 0 i) = ((A.input a)[i]?).getD 0
  stable := by
    intro a h s t hs f
    exact ⟨⟨(f.n 0 (by decide)).trans hs.1.1,(f.n 1 (by decide)).trans hs.1.2.1,
      (f.n 2 (by decide)).trans hs.1.2.2.1,(f.n 3 (by decide)).trans hs.1.2.2.2⟩,
      fun i hi => (f.heap 0 (by decide) i hi).trans (hs.2 i hi)⟩
  pos := fun h => h.1.2.2

def Task.after (P : α → LinearProgram) (hP : Small A.start (fun a => (P a).cols)) : Ctx α where
  sz := A.sz
  cap := 4
  min := le_rfl
  ok a h s := A.start.ok a h s ∧ Table (A.sz a) h 1 s ((A.O a).solve (P a))
  stable := fun hs f => ⟨A.start.stable hs.1 f,hs.2.move f (by decide) (hP _)⟩
  pos := fun hs => A.start.pos hs.1

lemma Task.ext (P : α → LinearProgram) (hP : Small A.start (fun a => (P a).cols)) :
    Ext (A.after P hP) A.start id := ⟨fun _ => rfl,le_rfl,fun h => h.1⟩
lemma Task.Nn : N A.start A.n := N.reg 0 (fun _ _ _ h => h.1.1)
lemma Task.Nm : N A.start A.m := N.reg 1 (fun _ _ _ h => h.1.2.1)

def Task.endable (D : Ctx α) : Prop :=
  N D (fun a => (A.output a).length) ∧ Small D (fun a => (A.output a).length) ∧
    Each D (fun a => (A.output a).length) (fun a i => (A.output a).get i)

def Task.initial (ns : α → List ℕ) (a : α) : Reg :=
  ⟨fun i => ((ns a)[i]?).getD 0,fun i => ((A.input a)[i]?).getD 0⟩
def Task.source (ns : α → List ℕ) : Prop :=
  ∀ a, ((ns a)[0]?).getD 0 = A.n a ∧ ((ns a)[1]?).getD 0 = A.m a

def inCost (x : ℕ) := 10+(2+(1+pitch x*6))
lemma polyIn : Poly inCost :=
  (Poly.num 10).add ((Poly.num 2).add ((Poly.num 1).add (Poly.size.mul (.num 6))))
def outCost (x : ℕ) := 2+(1+pitch x*11)
lemma polyOut : Poly outCost :=
  (Poly.num 2).add ((Poly.num 1).add (Poly.size.mul (.num 11)))

lemma Task.enter {ns : α → List ℕ} (hns : A.source ns) (W : ℕ) (a : α) :
    ∃ t, Ev (boot W ;;ₘ beginIn) (A.initial ns a) t (inCost (A.sz a)) ∧
      A.start.ok a (W+pitch (A.sz a)) t := by
  obtain ⟨u,e,hu,gu⟩ := boot_run W (A.initial ns a)
  have hn : (A.initial ns a).n 0 = A.n a := (hns a).1
  have hm : (A.initial ns a).n 1 = A.m a := (hns a).2
  rw [hn,hm] at hu
  obtain ⟨t,g,ht,gt⟩ := in_run _ _ hu (by omega)
  exact ⟨t,e.seq g,ht,fun i hi => (gt i hi).trans (congrFun gu i)⟩

def Displays (t : Reg) (out : List ℝ) : Prop := ∀ i : Fin out.length, t.r i.val = out.get i

lemma Task.leave {D : Ctx α} (hd : D.cap = 4) (hD : Ext D A.start id) (hg : A.endable D) :
    ∃ (b : Cmd) (W : ℕ) (T : ℕ → ℕ), Poly T ∧
    ∀ a h s, W ≤ h → pitch (A.sz a) ≤ h → D.ok a h s → ∃ t,
      Ev b s t (T (A.sz a)) ∧ Displays t (A.output a) := by
  obtain ⟨hn,hs,hf⟩ := hg
  obtain ⟨b,W,T,hT,H⟩ := hf.maps hn hs hd.le
  refine ⟨b ;;ₘ finish,W,_,hT.add polyOut,fun a h s hw hp hs' => ?_⟩
  obtain ⟨t,e,ft,ht⟩ := H a h s hw hs'
  obtain ⟨h2,h3⟩ := D.pos (D.stable hs' (ft.le hd.le))
  have hh : D.sz a = A.sz a := hD.sz _
  rw [← hh] at hp ⊢
  obtain ⟨u,g,hu⟩ := finish_run h2 h3 hp
  exact ⟨u,e.seq g,fun i => (hu i.val (i.isLt.trans_le (hs a))).trans (ht i)⟩

variable {O : LinearOracle} {code : List Instruction} {i j k t : ℕ} {s u : Reg}

lemma Trace.halt (h : Trace O code i j s u k) (g : Has code j [.halt]) (ht : k < t) :
    machineRun O code t (s.pc i) = some (u.pc j,0,0) := by
  obtain ⟨l,hl,e⟩ := h
  rw [show t = l + (t-l-1+1) by omega,e,machineRun]
  simp [Reg.pc,g.get]

lemma Task.noLP {ns : α → List ℕ} (hns : A.source ns) (hg : A.endable A.start) :
    ∃ code T, Poly T ∧ ∀ a t, T (A.sz a) ≤ t → computesWithin (A.O a) code (ns a)
      (A.input a) (A.output a) t 0 0 := by
  obtain ⟨b,W,T,hT,H⟩ := A.leave rfl Ext.id hg
  let a := (boot W ;;ₘ beginIn) ;;ₘ b
  let code := a.code 0 ++ [.halt]
  refine ⟨code,_,(polyIn.add hT).add (.num 1),fun z t ht => ?_⟩
  obtain ⟨s,e,hs⟩ := A.enter hns W z
  obtain ⟨u,g,hu⟩ := H z _ s (by omega) (by omega) hs
  have ev : Ev a (A.initial ns z) u (inCost (A.sz z)+T (A.sz z)) := by
    change Ev ((boot W ;;ₘ beginIn) ;;ₘ b) _ _ _
    exact e.seq g
  have h : Has code 0 (a.code 0 ++ [.halt]) := ⟨[],[],by simp [code],rfl⟩
  have hz := (realize ev (A.O z) h.left).halt (by simpa only [Cmd.length] using h.right) (t := t) ht
  exact ⟨_,0,0,hz,le_rfl,le_rfl,hu⟩
end
end DM
end
section
namespace DM
noncomputable section
open DynStochMatching.Reward
open scoped Classical
variable {x h b i j k : ℕ} {s t u : Reg} {P : LinearProgram} {O : LinearOracle}

def entries (P : LinearProgram) (i : Fin (P.rows*P.cols)) :=
  P.matrix (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

def args : Cmd :=
  .atom (.natConst 9 0) ;;ₘ pointer 4 10 9 ;;ₘ pointer 5 11 9 ;;ₘ pointer 6 12 9 ;;ₘ pointer 1 13 9
def solve : Instruction := .lp 7 8 10 11 12 13
def prepared (s : Reg) (P : LinearProgram) (x h : ℕ) : Prop :=
  s.n 7 = P.rows ∧ s.n 8 = P.cols ∧ s.n 13 = addr x h 1 0 ∧ memoryLP (s.pc 0) 7 8 10 11 12 = P

lemma ptr0 (b i : ℕ) (hi : 10 ≤ i) (h2 : s.n 2 = pitch x) (h3 : s.n 3 = h)
    (h9 : s.n 9 = 0) : Ev (pointer b i 9) s (s.N i (addr x h b 0)) 4 := by
  simpa only [h9] using ptr_run b (i := i) (j := 9) (by omega) (by omega) h2 h3

lemma LP_eq (h7 : s.n 7 = P.rows) (h8 : s.n 8 = P.cols)
    (ha : ∀ i j, s.r (s.n 10 + i.val*P.cols+j.val) = P.matrix i j)
    (hb : ∀ i, s.r (s.n 11 + i.val) = P.rhs i)
    (hc : ∀ i, s.r (s.n 12 + i.val) = P.objective i) :
    memoryLP (s.pc 0) 7 8 10 11 12 = P := by
  cases P with
  | mk nr nc A B C =>
    dsimp only at h7 h8 ha hb hc
    subst nr nc
    have hm : (fun (i : Fin (s.n 7)) (j : Fin (s.n 8)) =>
        s.r (s.n 10 + i.val*s.n 8 + j.val)) = A := funext (fun i => funext (ha i))
    rw [← hm,← funext hb,← funext hc]
    rfl

set_option maxHeartbeats 900000 in
lemma args_run (h2 : s.n 2 = pitch x) (h3 : s.n 3 = h)
    (h7 : s.n 7 = P.rows) (h8 : s.n 8 = P.cols)
    (hm : Table x h 4 s (entries P)) (hb : Table x h 5 s P.rhs) (hc : Table x h 6 s P.objective) :
    ∃ t, Ev args s t 17 ∧ Frame 9 x h s t ∧ prepared t P x h := by
  let a := s.N 9 0
  have e := ptr0 4 10 (s := a) (x := x) (h := h) le_rfl (by simp [a,Reg.N,h2])
    (by simp [a,Reg.N,h3]) (by simp [a])
  let b := a.N 10 (addr x h 4 0)
  have f := ptr0 5 11 (s := b) (x := x) (h := h) (by decide) (by simp [b,a,Reg.N,h2])
    (by simp [b,a,Reg.N,h3]) (by simp [b,a,Reg.N])
  let c := b.N 11 (addr x h 5 0)
  have g := ptr0 6 12 (s := c) (x := x) (h := h) (by decide) (by simp [c,b,a,Reg.N,h2])
    (by simp [c,b,a,Reg.N,h3]) (by simp [c,b,a,Reg.N])
  let d := c.N 12 (addr x h 6 0)
  have p := ptr0 1 13 (s := d) (x := x) (h := h) (by decide) (by simp [d,c,b,a,Reg.N,h2])
    (by simp [d,c,b,a,Reg.N,h3]) (by simp [d,c,b,a,Reg.N])
  let t := d.N 13 (addr x h 1 0)
  have ft : Frame 9 x h s t := (Frame.N le_rfl).trans ((Frame.N (by decide)).trans
    ((Frame.N (by decide)).trans ((Frame.N (by decide)).trans (Frame.N (by decide)))))
  have hn := (ft.n 7 (by decide)).trans h7
  have hl := (ft.n 8 (by decide)).trans h8
  refine ⟨t,(Ev.nc s 9 0).seq (e.seq (f.seq (g.seq p))),ft,hn,hl,by simp [t],LP_eq hn hl ?_ ?_ ?_⟩
  · intro i j
    have he := hm (finProdFinEquiv (i,j))
    rw [entries,Equiv.symm_apply_apply] at he
    rw [show t.r = s.r by rfl,show t.n 10 = addr x h 4 0 by simp [t,d,c,b,Reg.N],← he]
    congr 1
    change addr x h 4 0+i.val*P.cols+j.val = addr x h 4 (j.val+P.cols*i.val)
    unfold addr;ring
  · intro i
    rw [show t.r = s.r by rfl,show t.n 11 = addr x h 5 0 by simp [t,d,c,Reg.N],← hb i]
    simp [addr]
  intro i
  rw [show t.r = s.r by rfl,show t.n 12 = addr x h 6 0 by simp [t,d,Reg.N],← hc i]
  simp [addr]

def solved (O : LinearOracle) (s : Reg) (P : LinearProgram) : Reg :=
  ⟨s.n,fun k => if g : s.n 13 ≤ k ∧ k-s.n 13 < P.cols then O.solve P ⟨k-s.n 13,g.2⟩ else s.r k⟩

lemma solve_step (O : LinearOracle) (hp : prepared s P x h) (i : ℕ) :
    machineStep O solve (s.pc i) = (solved O s P).pc (i+1) := by
  have he := hp.2.2.2
  change (solved O s (memoryLP (s.pc 0) 7 8 10 11 12)).pc (i+1) = _
  rw [he]

lemma solved_table (O : LinearOracle) (hp : prepared s P x h) :
    Table x h 1 (solved O s P) (O.solve P) := by
  intro i
  dsimp only [solved]
  have he : addr x h 1 i.val = s.n 13+i.val := by rw [hp.2.2.1];simp [addr]
  rw [he,dif_pos (by constructor <;> omega)]
  congr 1
  exact Fin.ext (by dsimp;omega)

lemma solved_preserves (O : LinearOracle) (hp : prepared s P x h) (hi : i < pitch x) :
    (solved O s P).r (addr x h 0 i) = s.r (addr x h 0 i) := by
  have ha : addr x h 0 i < s.n 13 := by rw [hp.2.2.1];exact addr_lt (by decide) hi
  exact dif_neg (by omega)
end
end DM
end
section
namespace DM
noncomputable section
open DynStochMatching.Reward
open scoped Classical

variable {α : Type} {C : Ctx α} {P : α → LinearProgram}

structure Ready (C : Ctx α) (P : α → LinearProgram) : Prop where
  nr : N C (fun a => (P a).rows)
  nc : N C (fun a => (P a).cols)
  sr : Small C (fun a => (P a).rows)
  sc : Small C (fun a => (P a).cols)
  sm : Small C (fun a => (P a).rows * (P a).cols)
  matrix : Each C (fun a => (P a).rows * (P a).cols) (fun a => entries (P a))
  rhs : Each C (fun a => (P a).rows) (fun a => (P a).rhs)
  obj : Each C (fun a => (P a).cols) (fun a => (P a).objective)

set_option maxHeartbeats 900000 in
lemma Ready.setup (r : Ready C P) (hc : C.cap = 4) :
    ∃ (a : Cmd) (W : ℕ) (T : ℕ → ℕ), Poly T ∧ ∀ x h s, W ≤ h → C.ok x h s →
      ∃ t, Ev a s t (T (C.sz x)) ∧ C.ok x h t ∧ prepared t (P x) (C.sz x) h := by
  obtain ⟨a,W,T,hT,H⟩ := Each.maps (r.nr.mul r.nc) r.sm (f := fun a => entries (P a)) (fun e => r.matrix e) hc.le
  obtain ⟨b,U,L,hL,G⟩ := Each.maps r.nr r.sr (f := fun a => (P a).rhs) (fun e => r.rhs e) (by omega : C.cap ≤ 5)
  obtain ⟨c,V,F,hF,M⟩ := Each.maps r.nc r.sc (f := fun a => (P a).objective) (fun e => r.obj e) (by omega : C.cap ≤ 6)
  obtain ⟨d,B,K,hK,A⟩ := r.nr 7 (by omega)
  obtain ⟨e,D,Q,hQ,R⟩ := r.nc 8 (by omega)
  refine ⟨a ;;ₘ b ;;ₘ c ;;ₘ d ;;ₘ e ;;ₘ args,W+U+V+B+D,_,
    hT.add (hL.add (hF.add (hK.add (hQ.add (.num 17))))),fun x h s hw hs => ?_⟩
  obtain ⟨t,et,ft,ht⟩ := H x h s (by omega) hs
  have ot := C.stable hs (ft.le hc.le)
  obtain ⟨u,eu,fu,hu⟩ := G x h t (by omega) ot
  have ou := C.stable ot (fu.le (by omega))
  obtain ⟨v,ev,fv,hv⟩ := M x h u (by omega) ou
  have ov := C.stable ou (fv.le (by omega))
  obtain ⟨j,ej,fj,hj⟩ := A x h v (by omega) ov
  have oj := C.stable ov (fj.le (by omega))
  obtain ⟨k,ek,fk,hk⟩ := R x h j (by omega) oj
  have ok := C.stable oj (fk.le (by omega))
  have fm : Frame 7 (C.sz x) h v k := fj.trans (fk.le (by decide))
  have fb : Frame 6 (C.sz x) h u k := fv.trans (fm.le (by decide))
  have fa : Frame 5 (C.sz x) h t k := fu.trans (fb.le (by decide))
  obtain ⟨h2,h3⟩ := C.pos ok
  obtain ⟨y,ey,fy,hy⟩ := args_run h2 h3 ((fk.n 7 (by decide)).trans hj) hk
    (ht.move fa (by decide) (r.sm x)) (hu.move fb (by decide) (r.sr x)) (hv.move fm (by decide) (r.sc x))
  exact ⟨y,et.seq (eu.seq (ev.seq (ej.seq (ek.seq ey)))),C.stable ok (fy.le (by omega)),hy⟩

def assemble (a b : Cmd) : List Instruction :=
  a.code 0 ++ [solve] ++ b.code (a.len+1) ++ [.halt]

lemma executeLP {O : LinearOracle} {a b : Cmd} {s t u : Reg} {P : LinearProgram} {x h k l f : ℕ}
    (e : Ev a s t k) (hp : prepared t P x h) (g : Ev b (solved O t P) u l) (hf : k+1+l+1 ≤ f) :
    machineRun O (assemble a b) f (s.pc 0) =
      some (u.pc (a.len+1+b.len),1,(P.rows+1)*(P.cols+1)) := by
  let c := assemble a b
  have ha : Has c 0 (a.code 0) := ⟨[],[solve]++b.code (a.len+1)++[.halt],by simp [c,assemble],rfl⟩
  have hl : Has c a.len [solve] := ⟨a.code 0,b.code (a.len+1)++[.halt],by simp [c,assemble],by simp⟩
  have hb : Has c (a.len+1) (b.code (a.len+1)++[.halt]) :=
    ⟨a.code 0++[solve],[],by simp [c,assemble],by simp⟩
  obtain ⟨m,hm,ea⟩ := (realize e O ha)
  rw [Nat.zero_add] at ea
  have eg := (realize g O hb.left).halt (by simpa only [Cmd.length] using hb.right)
    (t := f-m-1) (by omega)
  change machineRun O c f (s.pc 0) = _
  rw [show f=m+(f-m-1+1) by omega,ea,machineRun,show (t.pc a.len).pc = a.len from rfl,hl.get]
  have he := solve_step O hp a.len
  unfold solve at he
  simp only [solve]
  rw [he,eg]
  simp [Reg.pc,hp.1,hp.2.1]

def lpCost (x : ℕ) := (pitch x+1)*(pitch x+1)
lemma lpCost_poly : Poly lpCost := (Poly.size.add (.num 1)).mul (Poly.size.add (.num 1))

lemma Task.oneLP (A : Task α) {ns : α → List ℕ} (hns : A.source ns) (r : Ready A.start P)
    (hg : A.endable (A.after P r.sc)) :
    ∃ code T, Poly T ∧ ∀ a t, T (A.sz a) ≤ t → computesWithin (A.O a) code (ns a)
      (A.input a) (A.output a) t 1 t := by
  obtain ⟨a,W,T,hT,H⟩ := r.setup rfl
  obtain ⟨b,U,L,hL,G⟩ := A.leave rfl (A.ext P r.sc) hg
  let V := W+U
  refine ⟨assemble ((boot V ;;ₘ beginIn) ;;ₘ a) b,_,
    ((((polyIn.add hT).add (.num 1)).add hL).add (.num 1)).add lpCost_poly,fun z t ht => ?_⟩
  obtain ⟨s,e,hs⟩ := A.enter hns V z
  obtain ⟨u,g,hu,hp⟩ := H z _ s (by unfold V;omega) hs
  have ok : (A.after P r.sc).ok z (V+pitch (A.sz z)) (solved (A.O z) u (P z)) := by
    refine ⟨⟨hu.1,fun i hi => ?_⟩,solved_table _ hp⟩
    exact (solved_preserves _ hp hi).trans (hu.2 i hi)
  obtain ⟨v,j,hv⟩ := G z _ _ (by unfold V;omega) (by omega) ok
  have he := executeLP (e.seq g) hp j (f := t) (by change inCost (A.sz z)+T (A.sz z)+1+L (A.sz z)+1 ≤ t;omega)
  have he' : (P z).rows+1 ≤ pitch (A.sz z)+1 := Nat.succ_le_succ (r.sr z)
  have hf' : (P z).cols+1 ≤ pitch (A.sz z)+1 := Nat.succ_le_succ (r.sc z)
  have hle : lpCost (A.sz z) ≤ t := (Nat.le_add_left _ _).trans ht
  exact ⟨_,_,_,he,le_rfl,(Nat.mul_le_mul he' hf').trans hle,hv⟩
end
end DM
end
section
namespace DM
noncomputable section
open scoped Classical
variable {α β : Type} {C : Ctx α} {D : Ctx β} {n m : α → ℕ}
def times (n : ℕ) (f : Fin n → ℕ) (m : ℕ) :=
  ∑ i ∈ Finset.range m, if h : i < n then f ⟨i,h⟩ else 0
lemma times_fin (n : ℕ) (f : Fin n → ℕ) : times n f n = ∑ i, f i := by
  rw [times,Finset.sum_fin_eq_sum_range]

set_option maxHeartbeats 900000 in
lemma N.sum {f : (a : α) → Fin (n a) → ℕ} (hn : N C n) (hs : Small C n)
    (hf : ∀ {β : Type} {D : Ctx β} {p : β → α}, Ext D C p → ∀ i : (b : β) → Fin (n (p b)),
      N D (fun b => (i b).val) → N D (fun b => f (p b) (i b))) :
    N C (fun a => ∑ i, f a i) := by
  intro k hk
  obtain ⟨b,W,T,hT,H⟩ := hn (k+1) (by omega)
  have body : N (pin C n k hk) (fun a => f a.1 a.2) := hf pinExt Sigma.snd pinN
  obtain ⟨a,U,L,hL,G⟩ := body (k+4) (show k+3 ≤ k+4 by omega)
  let c := a ;;ₘ .atom (.natAdd (k+3) (k+3) (k+4)) ;;ₘ inc k
  refine ⟨init k b ;;ₘ .atom (.natConst (k+3) 0) ;;ₘ .loop k (k+1) c ;;ₘ .atom (.natCopy k (k+3)),
    W+U+k+1,_,(hT.add (.num 2)).add ((Poly.num 1).add (((Poly.num 1).add (Poly.size.mul
      ((hL.add (.num 2)).add (.num 2)))).add (.num 1))),fun z h s hw hz => ?_⟩
  obtain ⟨v,eb,fv,hv⟩ := H z h s (by omega) hz
  obtain ⟨t,et,ft,ht0,ht1,ht2⟩ := init_ev eb fv hv
  let I := fun i (v : Reg) => Frame k (C.sz z) h s v ∧ v.n k = i ∧ v.n (k+1) = n z ∧
    v.n (k+2) = 1 ∧ v.n (k+3) = times (n z) (f z) i
  have h0 : I 0 (t.N (k+3) 0) := by
    refine ⟨ft.trans (Frame.N (by omega)),?_,?_,?_,by simp [times]⟩
    · rw [nN_ne (by omega),ht0]
    · rw [nN_ne (by omega),ht1]
    rw [nN_ne (by omega),ht2]
  have step : ∀ i v, i < n z → I i v → ∃ u, Ev c v u (L (C.sz z)+2) ∧ I (i+1) u := by
    intro i v hi g
    obtain ⟨fv,hv0,hv1,hv2,sum⟩ := g
    obtain ⟨u,eu,fu,hu⟩ := G ⟨z,i,hi⟩ h v (by omega) ⟨C.stable hz (fv.le hk),hv0⟩
    let l := u.N (k+3) (u.n (k+3) + u.n (k+4))
    have fl : Frame (k+3) (C.sz z) h v l := (fu.le (by omega)).trans (Frame.N le_rfl)
    refine ⟨_,eu.seq ((Ev.na u (k+3) (k+3) (k+4)).seq (Ev.na l k k (k+2))),?_,?_,?_,?_,?_⟩
    · exact (fv.trans (fl.le (by omega))).trans (Frame.N le_rfl)
    · rw [nN,fl.n k (by omega),fl.n (k+2) (by omega),hv0,hv2]
    · rw [nN_ne (by omega),fl.n _ (by omega),hv1]
    · rw [nN_ne (by omega),fl.n _ (by omega),hv2]
    rw [nN_ne (by omega),show l.n (k+3) = _ from nN u (k+3) _,fu.n _ (by omega),sum,hu,
      times,times,Finset.sum_range_succ,dif_pos hi]
  obtain ⟨u,e,fu,_,_,_,hu⟩ := Ev.repeat (i := k) (j := k+1) I h0
    (fun _ _ g => ⟨g.2.1,g.2.2.1⟩) step (hs z)
  exact ⟨_,et.seq ((Ev.nc t _ _).seq (e.seq (Ev.nd u k (k+3)))),fu.trans (Frame.N le_rfl),
    by rw [nN,hu,times_fin]⟩

lemma N.of_cast (hn : R C (fun a => (n a : ℝ))) (hs : ∀ a, n a < pitch (C.sz a)) : N C n := by
  have hp : N C (fun a => pitch (C.sz a)) := N.reg 2 (fun _ _ _ h => (C.pos h).1)
  let f := fun a (i : Fin (pitch (C.sz a))) => if i.val=n a then i.val else 0
  have hf : N C (fun a => ∑ i, f a i) := by
    apply N.sum hp (fun _ => le_rfl)
    intro β D p e i hi
    have h := (hi.cast.eq (hn.ext e)).iff (g := fun b => (i b).val = n (p b))
      (fun _ => by exact_mod_cast Iff.rfl)
    exact h.ite hi (N.const _ 0)
  apply hf.congr
  intro a
  rw [Finset.sum_eq_single (⟨n a,hs a⟩ : Fin (pitch (C.sz a)))]
  · simp [f]
  · intro b _ h
    exact if_neg (fun he => h (Fin.ext he))
  simp

structure Dim (C : Ctx α) (n : α → ℕ) : Prop where
  val : N C n
  sml : Small C n
lemma Dim.ext {p : β → α} (h : Dim C n) (e : Ext D C p) : Dim D (fun b => n (p b)) :=
  ⟨h.val.ext e,h.sml.ext e⟩
lemma Small.mono (hn : Small C n) (h : ∀ a, m a ≤ n a) : Small C m := fun a => (h a).trans (hn a)
lemma Dim.full (C : Ctx α) : Dim C (fun a => pitch (C.sz a)) :=
  ⟨N.reg 2 (fun _ _ _ h => (C.pos h).1),fun _ => le_rfl⟩
lemma R.sumD {f : (a : α) → Fin (n a) → ℝ} (hn : Dim C n) (hf : Each C n f) :
    R C (fun a => ∑ i, f a i) := R.sum hn.val hn.sml hf

lemma tag_nonneg (p : Prop) : 0 ≤ tag p := by unfold tag;split <;> norm_num
lemma tag_eq_zero (p : Prop) : tag p = 0 ↔ ¬p := by unfold tag;split <;> simp_all

def All (C : Ctx α) (n : α → ℕ) (f : (a : α) → Fin (n a) → Prop) :=
  Each C n (fun a i => tag (f a i))

lemma B.all {f : (a : α) → Fin (n a) → Prop} (hn : Dim C n) (hf : All C n f) :
    B C (fun a => ∀ i, f a i) := by
  have hh : R C (fun a => ∑ i, tag (¬f a i)) := by
    apply R.sumD hn
    intro β D p e i hi
    exact B.not (p := fun b => f (p b) (i b)) (hf e i hi)
  apply (hh.eq (R.zero C)).iff
  intro a
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => tag_nonneg _)]
  simp [tag_eq_zero]
lemma B.ex {f : (a : α) → Fin (n a) → Prop} (hn : Dim C n) (hf : All C n f) :
    B C (fun a => ∃ i, f a i) := by
  have hh : B C (fun a => ∀ i, ¬f a i) := by
    apply B.all hn
    intro β D p e i hi
    exact B.not (p := fun b => f (p b) (i b)) (hf e i hi)
  exact hh.not.iff (fun a => by push Not; rfl)
end
end DM
end
section
namespace DM
noncomputable section
open scoped Classical

variable {α β δ : Type} {C : Ctx α} {D : Ctx β} {get : Reg → ℕ → δ} {p : α → Prop}
def restrict (C : Ctx α) (p : α → Prop) : Ctx (Subtype p) where
  sz x := C.sz x.val
  cap := C.cap
  min := C.min
  ok x := C.ok x.val
  pos := fun h => C.pos h
  stable := fun h f => C.stable h f
lemma rExt : Ext (restrict C p) C Subtype.val := ⟨fun _ => rfl,le_rfl,fun h => h⟩

lemma B.cases {v : α → δ} (P : B C p)
    (V : ∀ ⦃β : Type⦄ ⦃D : Ctx β⦄ ⦃q : β → α⦄, Ext D C q → (∀ a, p (q a)) →
      Can D get (fun a => v (q a)))
    (Z : ∀ ⦃β : Type⦄ ⦃D : Ctx β⦄ ⦃q : β → α⦄, Ext D C q → (∀ a, ¬p (q a)) →
      Can D get (fun a => v (q a))) : Can C get v := by
  intro k hk
  obtain ⟨a,W,T,hT,H⟩ := R.one C k hk
  obtain ⟨b,U,L,hL,G⟩ := P (k+1) (by omega)
  obtain ⟨c,I,M,hM,F⟩ := V (rExt (p := p)) Subtype.property k hk
  obtain ⟨d,J,Q,hQ,Y⟩ := Z (rExt (p := fun a => ¬p a)) Subtype.property k hk
  refine ⟨a ;;ₘ b ;;ₘ .cond k (k+1) c d,W+U+I+J,_,
    hT.add (hL.add ((Poly.num 2).add (hM.add hQ))),fun w h s hw hs => ?_⟩
  obtain ⟨u,ea,hu,ht⟩ := H w h s (by omega) hs
  obtain ⟨l,eb,hl,hr⟩ := G w h u (by omega) (C.stable hs (hu.le hk))
  have ha := hu.trans (hl.le (by omega))
  have hb := C.stable hs (ha.le hk)
  by_cases hxy : p w
  · obtain ⟨t,ec,hc,hd⟩ := F ⟨w,hxy⟩ h l (by omega) hb
    have hle : l.r k ≤ l.r (k+1) := by rw [hl.r _ (by omega),ht,hr]; simp [tag,hxy]
    change Ev c l t (M (C.sz w)) at ec
    exact ⟨_,ea.seq (eb.seq ((Ev.yes hle ec).mono (by omega))),ha.trans hc,hd⟩
  · obtain ⟨t,ec,hc,hd⟩ := Y ⟨w,hxy⟩ h l (by omega) hb
    have hle : ¬l.r k ≤ l.r (k+1) := by rw [hl.r _ (by omega),ht,hr]; simp [tag,hxy]
    change Ev d l t (Q (C.sz w)) at ec
    exact ⟨_,ea.seq (eb.seq ((Ev.no hle ec).mono (by omega))),ha.trans hc,hd⟩

lemma B.split {q : α → Prop} (P : B C p)
    (V : ∀ ⦃β : Type⦄ ⦃D : Ctx β⦄ ⦃u : β → α⦄, Ext D C u → (∀ a, p (u a)) →
      B D (fun a => q (u a)))
    (Z : ∀ ⦃β : Type⦄ ⦃D : Ctx β⦄ ⦃u : β → α⦄, Ext D C u → (∀ a, ¬p (u a)) →
      B D (fun a => q (u a))) : B C q :=
  P.cases (v := fun a => tag (q a)) (get := Reg.r) V Z

lemma B.const (C : Ctx α) (p : Prop) : B C (fun _ => p) := by
  by_cases h : p
  · exact (R.one C).congr (fun _ => by simp [tag,h])
  exact (R.zero C).congr (fun _ => by simp [tag,h])
lemma B.ofCast (F : R C (fun a => tag (p a))) : B C p := F

end
end DM
end
section

namespace DM
noncomputable section
open scoped Classical

variable {α β : Type} {C : Ctx α} {D : Ctx β} {n m : α → ℕ}
lemma N.ext {p : β → α} (h : N C n) (e : Ext D C p) : N D (fun b => n (p b)) :=
  Can.ext h e
lemma R.ext {p : β → α} {f : α → ℝ} (h : R C f) (e : Ext D C p) : R D (fun b => f (p b)) :=
  Can.ext h e
abbrev Idx (C : Ctx α) {n : α → ℕ} (i : (a : α) → Fin (n a)) := N C (fun a => (i a).val)
lemma Idx.eqI {i j : (a : α) → Fin (n a)} (hi : Idx C i) (hj : Idx C j) :
    B C (fun a => i a = j a) := (N.eq hi hj).iff (fun _ => Fin.ext_iff.symm)

lemma pair_val {n m : ℕ} (i : Fin n) (j : Fin m) :
    (finProdFinEquiv (i,j)).val = i.val*m+j.val := by
  change j.val+m*i.val = _;ring

lemma N.pair {i : (a : α) → Fin (n a)} {j : (a : α) → Fin (m a)}
    (hi : Idx C i) (hj : Idx C j) (hm : N C m) :
    N C (fun a => (finProdFinEquiv (i a,j a)).val) :=
  ((hi.mul hm).add hj).congr (fun a => (pair_val _ _).symm)

lemma N.select2 (hn : Dim C n) (hm : Dim C m) {k : (a : α) → Fin (n a * m a)}
    (hk : Idx C k) (g : ℕ → ℕ → ℕ)
    (hg : ∀ ⦃β : Type⦄ ⦃D : Ctx β⦄ ⦃i j : β → ℕ⦄, N D i → N D j → N D (fun b => g (i b) (j b))) :
    N C (fun a => g (finProdFinEquiv.symm (k a)).1.val (finProdFinEquiv.symm (k a)).2.val) := by
  let e := fun a (i : Fin (n a)) (j : Fin (m a)) =>
    if (finProdFinEquiv (i,j)).val = (k a).val then g i.val j.val else 0
  have h : N C (fun a => ∑ i, ∑ j, e a i j) := by
    apply N.sum hn.val hn.sml
    intro β D p ep i hi
    apply N.sum (hm.val.ext ep) (hm.sml.ext ep)
    intro γ E q eq j hj
    have t := N.pair (i := fun c => i (q c)) (j := j) (hi.ext eq) hj (hm.val.ext (ep.comp eq))
    exact (t.eq (hk.ext (ep.comp eq))).ite (hg (hi.ext eq) hj) (N.const _ 0)
  apply h.congr
  intro a
  rw [← Fintype.sum_prod_type',Finset.sum_eq_single (finProdFinEquiv.symm (k a))]
  · simp only [e,Prod.mk.eta,Equiv.apply_symm_apply,if_true]
  · intro z _ hz
    exact if_neg (fun he => hz (finProdFinEquiv.apply_eq_iff_eq_symm_apply.mp (Fin.ext he)))
  simp

lemma N.unpair (hn : Dim C n) (hm : Dim C m) {k : (a : α) → Fin (n a*m a)} (hk : Idx C k) :
    N C (fun a => (finProdFinEquiv.symm (k a)).1.val) ∧
    N C (fun a => (finProdFinEquiv.symm (k a)).2.val) :=
  ⟨N.select2 hn hm hk (fun i _ => i) (by intros;assumption),N.select2 hn hm hk (fun _ j => j) (by intros;assumption)⟩

lemma R.pair (hn : Dim C n) (hm : Dim C m) {k : (a : α) → Fin (n a*m a)} (hk : Idx C k)
    {v : (a : α) → Fin (n a*m a) → ℝ}
    (g : ∀ i : (a : α) → Fin (n a), ∀ j : (a : α) → Fin (m a), Idx C i → Idx C j →
      R C (fun a => v a (finProdFinEquiv (i a,j a)))) : R C (fun a => v a (k a)) := by
  obtain ⟨hi,hj⟩ := N.unpair hn hm hk
  apply (g (fun a => (finProdFinEquiv.symm (k a)).1) (fun a => (finProdFinEquiv.symm (k a)).2) hi hj).congr
  intro a;simp only [Prod.mk.eta,Equiv.apply_symm_apply]

lemma R.copair {k : (a : α) → Fin (n a+m a)} (hn : N C n) (hk : Idx C k)
    {v : (a : α) → Fin (n a+m a) → ℝ}
    (l : Each C n (fun a i => v a (Fin.castAdd (m a) i)))
    (r : Each C m (fun a j => v a (Fin.natAdd (n a) j))) : R C (fun a => v a (k a)) := by
  apply (N.lt hk hn).cases
  · intro β D p e h
    let i := fun b => (⟨(k (p b)).val,h b⟩ : Fin (n (p b)))
    exact (l e i (hk.ext e)).congr (fun b => by rfl)
  intro β D p e h
  let j := fun b => (⟨(k (p b)).val - n (p b),by have := h b;have := (k (p b)).isLt;omega⟩ : Fin (m (p b)))
  apply (r e j ((hk.ext e).sub (hn.ext e))).congr
  intro b;apply congrArg (v (p b));apply Fin.ext;change n (p b)+((k (p b)).val-n (p b)) = _
  exact Nat.add_sub_of_le (le_of_not_gt (h b))

lemma Each.atIdx {f : (a : α) → Fin (n a) → ℝ} (hf : Each C n f) {i : (a : α) → Fin (n a)}
    (hi : Idx C i) : R C (fun a => f a (i a)) := hf Ext.id i hi
lemma Each.congr {f g : (a : α) → Fin (n a) → ℝ} (hf : Each C n f)
    (h : ∀ a i, f a i = g a i) : Each C n g := by
  have hh : f = g := funext (fun a => funext (h a))
  rw [← hh];intro β D p e;exact hf e
end
end DM
end
section
namespace DM
noncomputable section
open scoped Classical

variable {α β : Type} {C : Ctx α} {D : Ctx β} {n m : α → ℕ} {p : β → α}

lemma flat_len {δ : Type} (l : List δ) (f : δ → List ℝ) {m : ℕ}
    (h : ∀ i, (f i).length = m) : (l.flatMap f).length = l.length*m := by
  induction l with
  | nil => simp
  | cons a t ih => simp [h,ih,Nat.succ_mul,Nat.add_comm]

lemma flat_at {δ : Type} (l : List δ) (f : δ → List ℝ) {m : ℕ}
    (h : ∀ i, (f i).length = m) {i j : ℕ} (hi : i < l.length) (hj : j < m) :
    (l.flatMap f)[i*m+j]? = (f l[i])[j]? := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases i with
    | zero =>
      simp only [Nat.zero_mul,zero_add,List.flatMap_cons,List.getElem_cons_zero]
      rw [List.getElem?_append_left (by rw [h];exact hj)]
    | succ i =>
      rw [List.flatMap_cons,Nat.succ_mul,List.getElem?_append_right (by rw [h];omega)]
      rw [h,show i*m+m+j-m=i*m+j by omega,ih (by simp at hi;omega)]
      rfl

structure Seq (C : Ctx α) (l : α → List ℝ) : Prop where
  len : N C (fun a => (l a).length)
  get : ∀ ⦃β : Type⦄ ⦃D : Ctx β⦄ ⦃p : β → α⦄, Ext D C p → ∀ i : β → ℕ,
    N D i → ∀ h : ∀ b, i b < (l (p b)).length, R D (fun b => (l (p b))[i b]'(h b))

variable {l r : α → List ℝ}
lemma Seq.ext (h : Seq C l) (e : Ext D C p) : Seq D (fun b => l (p b)) :=
  ⟨h.len.ext e,by intro γ E q g;exact h.get (e.comp g)⟩
lemma Seq.congr (h : Seq C l) (e : ∀ a, l a = r a) : Seq C r := by
  rw [← funext e];exact h
lemma Seq.each (h : Seq C l) : Each C (fun a => (l a).length) (fun a => (l a).get) :=
  fun e i hi => h.get e _ hi (fun b => (i b).isLt)
lemma Seq.append (h : Seq C l) (g : Seq C r) : Seq C (fun a => l a ++ r a) := by
  refine ⟨(h.len.add g.len).congr (fun _ => (List.length_append).symm),?_⟩
  intro β D p e i hi hl
  apply (hi.lt (h.len.ext e)).cases
  · intro γ E q u hu
    apply (h.get (e.comp u) _ (hi.ext u) hu).congr
    intro c
    rw [List.getElem_append_left (hu c)]
  intro γ E q u hu
  apply (g.get (e.comp u) _ ((hi.ext u).sub (h.len.ext (e.comp u))) (fun c => by
    have := hu c;have h' := hl (q c);rw [List.length_append] at h';omega)).congr
  intro c;rw [List.getElem_append_right (le_of_not_gt (hu c))]

lemma Seq.left (h : Seq C (fun a => l a ++ r a)) (hl : N C (fun a => (l a).length)) :
    Seq C l := by
  refine ⟨hl,?_⟩
  intro β D p e i hi hh
  apply (h.get e i hi (fun b => by have := hh b;rw [List.length_append];omega)).congr
  intro b;rw [List.getElem_append_left (hh b)]
lemma Seq.right (h : Seq C (fun a => l a ++ r a)) (hl : N C (fun a => (l a).length)) :
    Seq C r := by
  refine ⟨(h.len.sub hl).congr (fun a => by simp),?_⟩
  intro β D p e i hi hh
  apply (h.get e _ ((hl.ext e).add hi) (fun b => by have := hh b;rw [List.length_append];omega)).congr
  intro b;rw [List.getElem_append_right (by omega)];simp

lemma Seq.single {f : α → ℝ} (h : R C f) : Seq C (fun a => [f a]) := by
  refine ⟨N.const C 1,?_⟩
  intro β D p e i hi hh
  apply (h.ext e).congr
  intro b;have ht := hh b;simp at ht;simp [ht]

lemma Seq.row {v : (a : α) → Fin (n a) → ℝ} (hn : N C n) (hv : Each C n v) :
    Seq C (fun a => (List.finRange (n a)).map (v a)) := by
  refine ⟨hn.congr (fun a => by simp),?_⟩
  intro β D p e i hi hh
  let j := fun b => (⟨i b,by simpa using hh b⟩ : Fin (n (p b)))
  apply (hv e j hi).congr
  intro b;simp [j]

lemma Seq.grid {v : (a : α) → Fin (n a) → List ℝ} (hn : Dim C n) (hm : Dim C m)
    (hv : ∀ a i, (v a i).length = m a)
    (g : ∀ ⦃β : Type⦄ ⦃D : Ctx β⦄ ⦃p : β → α⦄, Ext D C p → ∀ i : (b : β) → Fin (n (p b)),
       N D (fun b => (i b).val) → Seq D (fun b => v (p b) (i b))) :
    Seq C (fun a => (List.finRange (n a)).flatMap (v a)) := by
  have len : ∀ a, ((List.finRange (n a)).flatMap (v a)).length = n a*m a := by
    intro a;rw [flat_len _ _ (hv a),List.length_finRange]
  refine ⟨(hn.val.mul hm.val).congr (fun a => (len a).symm),?_⟩
  intro β D p e k hk hl
  let l := fun b => (⟨k b,by rw [←len];exact hl b⟩ : Fin (n (p b)*m (p b)))
  let i := fun b => (finProdFinEquiv.symm (l b)).1
  let j := fun b => (finProdFinEquiv.symm (l b)).2
  obtain ⟨hi,hj⟩ := N.unpair (hn.ext e) (hm.ext e) (k := l) hk
  apply ((g e i hi).get Ext.id _ hj (fun b => by rw [hv];exact (j b).isLt)).congr
  intro b
  have ha := flat_at (List.finRange (n (p b))) (v (p b)) (hv _) (i := (i b).val)
    (by simp) (j b).isLt
  have he : (i b).val*m (p b)+(j b).val = k b := by
    rw [←pair_val];unfold i j;simp only [Prod.mk.eta,Equiv.apply_symm_apply];rfl
  rw [he,List.getElem?_eq_getElem (hl b),List.getElem?_eq_getElem (by rw [hv];exact (j b).isLt)] at ha
  exact (by simpa [j] using ha.symm)
end
end DM
end
section
namespace DM
noncomputable section
open DynStochMatching.Reward
open scoped Classical

variable {α β : Type} {C : Ctx α} {D : Ctx β} {n m : α → ℕ} {p : β → α}

-- Accessors are stable under arbitrary loop and conditional environments.
def Vec (C : Ctx α) (n : α → ℕ) (f : (a : α) → Fin (n a) → ℝ) : Prop :=
  ∀ ⦃β : Type⦄ ⦃D : Ctx β⦄ ⦃p : β → α⦄, Ext D C p → ∀ i : (b : β) → Fin (n (p b)),
    N D (fun b => (i b).val) → R D (fun b => f (p b) (i b))
def Mat (C : Ctx α) (n m : α → ℕ) (f : (a : α) → Fin (n a) → Fin (m a) → ℝ) : Prop :=
  ∀ ⦃β : Type⦄ ⦃D : Ctx β⦄ ⦃p : β → α⦄, Ext D C p → ∀ i : (b : β) → Fin (n (p b)),
    ∀ j : (b : β) → Fin (m (p b)), N D (fun b => (i b).val) → N D (fun b => (j b).val) →
      R D (fun b => f (p b) (i b) (j b))

variable {f : (a : α) → Fin (n a) → ℝ} {g : (a : α) → Fin (n a) → Fin (m a) → ℝ}
lemma Vec.ext (h : Vec C n f) (e : Ext D C p) : Vec D (fun b => n (p b)) (fun b => f (p b)) := by
  intro γ E q u;exact h (e.comp u)
lemma Mat.ext (h : Mat C n m g) (e : Ext D C p) :
    Mat D (fun b => n (p b)) (fun b => m (p b)) (fun b => g (p b)) := by
  intro γ E q u;exact h (e.comp u)
lemma Vec.row (h : Vec C n f) (hn : N C n) : Seq C (fun a => (List.finRange (n a)).map (f a)) :=
  Seq.row hn (by intro β D p e;exact h e)
lemma Mat.write (h : Mat C n m g) (hn : Dim C n) (hm : Dim C m) :
    Seq C (fun a => (List.finRange (n a)).flatMap (fun i => (List.finRange (m a)).map (g a i))) := by
  apply Seq.grid hn hm (by simp)
  intro β D p e i hi
  apply Seq.row (hm.val.ext e)
  intro γ E q u j hj
  exact h (e.comp u) _ _ (hi.ext u) hj

def grid (n m : ℕ) (g : Fin n → Fin m → ℝ) :=
  (List.finRange n).flatMap (fun i => (List.finRange m).map (g i))
@[simp] lemma grid_len (n m : ℕ) (g : Fin n → Fin m → ℝ) : (grid n m g).length = n*m := by
  unfold grid
  rw [flat_len _ _ (m := m) (by simp),List.length_finRange]

lemma Vec.read (h : Seq C (fun a => (List.finRange (n a)).map (f a))) : Vec C n f := by
  intro β D p e i hi
  apply (h.get e _ hi (fun b => by simp)).congr
  intro b;simp
lemma Mat.read (hm : N C m) (h : Seq C (fun a => grid (n a) (m a) (g a))) : Mat C n m g := by
  intro β D p e i j hi hj
  apply (h.get e _ ((hi.mul (hm.ext e)).add hj) (fun b => by
    rw [grid_len,← pair_val];exact Fin.isLt _)).congr
  intro b
  have ha := flat_at (List.finRange (n (p b))) (fun l => (List.finRange (m (p b))).map (g (p b) l))
    (m := m (p b)) (by simp) (i := (i b).val) (by simp) (j b).isLt
  have he : (i b).val * m (p b)+(j b).val < (grid (n (p b)) (m (p b)) (g (p b))).length :=
    by rw [grid_len,← pair_val];exact Fin.isLt _
  unfold grid at he ⊢
  rw [List.getElem?_eq_getElem he,List.getElem?_eq_getElem (by simp)] at ha
  simpa using ha

variable {d : (a : α) → Instance (n a)} {x : (a : α) → Flow (n a)}
def flag : Lifetime → ℝ
  | .immediate => 1
  | _ => 0

structure Info (C : Ctx α) (n : α → ℕ) (d : (a : α) → Instance (n a)) : Prop where
  dim : Dim C n
  rate : Vec C n (fun a => (d a).arrivalRate)
  fast : Vec C n (fun a i => flag ((d a).lifetime i))
  death : Vec C n (fun a i => finiteDeathRate ((d a).lifetime i))
  reward : Mat C n n (fun a => (d a).reward)
structure Flows (C : Ctx α) (n : α → ℕ) (x : (a : α) → Flow (n a)) : Prop where
  edge : Mat C n n (fun a => (x a).edge)
  abandon : Vec C n (fun a => (x a).abandon)
  unused : Vec C n (fun a => (x a).unused)

lemma Info.ext (h : Info C n d) (e : Ext D C p) : Info D (fun b => n (p b)) (fun b => d (p b)) :=
  ⟨h.dim.ext e,h.rate.ext e,h.fast.ext e,h.death.ext e,h.reward.ext e⟩
lemma Flows.ext (h : Flows C n x) (e : Ext D C p) : Flows D (fun b => n (p b)) (fun b => x (p b)) :=
  ⟨h.edge.ext e,h.abandon.ext e,h.unused.ext e⟩

lemma Info.read (hn : Dim C n) (h : Seq C (fun a => instanceInput (d a))) : Info C n d := by
  let l := fun a => (List.finRange (n a)).map (d a).arrivalRate
  let r := fun a => (List.finRange (n a)).map (fun i => flag ((d a).lifetime i))
  let t := fun a => (List.finRange (n a)).map (fun i => finiteDeathRate ((d a).lifetime i))
  have g : Seq C (fun a => l a ++ r a ++ t a ++ grid (n a) (n a) (d a).reward) := by
    apply h.congr;intro a
    simp only [instanceInput,l,r,t,grid]
    congr 4
  have h0 : N C (fun a => (l a).length) := hn.val.congr (fun _ => by simp [l])
  have h1 : N C (fun a => (l a ++ r a).length) := (hn.val.add hn.val).congr (fun _ => by simp [l,r])
  have h2 : N C (fun a => (l a ++ r a ++ t a).length) :=
    ((hn.val.add hn.val).add hn.val).congr (fun _ => by simp [l,r,t,Nat.add_assoc])
  exact ⟨hn,Vec.read (((g.left h2).left h1).left h0),Vec.read (((g.left h2).left h1).right h0),
    Vec.read ((g.left h2).right h1),Mat.read hn.val (g.right h2)⟩

lemma Flows.read (hn : Dim C n) (h : Seq C (fun a => flowOutput (x a))) : Flows C n x := by
  let l := fun a => grid (n a) (n a) (x a).edge
  let r := fun a => (List.finRange (n a)).map (x a).abandon
  have g : Seq C (fun a => l a ++ r a ++ (List.finRange (n a)).map (x a).unused) := h
  have h0 : N C (fun a => (l a).length) := (hn.val.mul hn.val).congr (fun _ => by simp [l])
  have h1 : N C (fun a => (l a ++ r a).length) :=
    ((hn.val.mul hn.val).add hn.val).congr (fun _ => by simp [l,r])
  exact ⟨Mat.read hn.val ((g.left h1).left h0),Vec.read ((g.left h1).right h0),Vec.read (g.right h1)⟩

lemma Flows.write (hn : Dim C n) (h : Flows C n x) : Seq C (fun a => flowOutput (x a)) :=
  ((h.edge.write hn hn).append (h.abandon.row hn.val)).append (h.unused.row hn.val)

lemma Flows.passive (hn : Dim C n) (h : Flows C n x) {i : (a : α) → Fin (n a)} (hi : Idx C i) :
    R C (fun a => passiveRate (x a) (i a)) := by
  apply R.add (h.unused Ext.id i hi)
  apply R.sumD hn
  intro β D p e j hj
  exact h.edge e j _ hj (hi.ext e)

end
end DM
end
section
open DynStochMatching.Reward
open scoped Classical

namespace DM
noncomputable section
variable {n : ℕ} (d : Instance n) {s : Fin n → Bool} {i j : Fin n}

def near : ℕ → Fin n → Fin n → Prop
  | 0,i,j => i=j
  | k+1,i,j => near k i j ∨ ∃ u, d.reward i u ≠ 0 ∧ near k u j

def odd : ℕ → Fin n → Fin n → Prop
  | 0,_,_ => False
  | k+1,i,j => odd k i j ∨ ∃ u, d.reward i u ≠ 0 ∧ near d k u j ∧ ¬odd k u j

lemma odd_near (k : ℕ) (i j : Fin n) : odd d k i j → near d k i j := by
  induction k generalizing i with
  | zero => simp [odd]
  | succ k ih =>
    rw [odd,near]
    rintro (h|⟨u,h,g,_⟩)
    · exact Or.inl (ih _ h)
    exact Or.inr ⟨u,h,g⟩

lemma odd_eq (hs : IsBipartition d s) (k : ℕ) (i j : Fin n) :
    odd d k i j ↔ near d k i j ∧ s i ≠ s j := by
  induction k generalizing i with
  | zero => simp [odd,near];grind
  | succ k ih =>
    rw [odd,near]
    constructor
    · rintro (h|⟨u,h,g,r⟩)
      · exact ⟨Or.inl ((ih i).mp h).1,((ih i).mp h).2⟩
      have he : s u = s j := by by_contra e;exact r ((ih u).mpr ⟨g,e⟩)
      exact ⟨Or.inr ⟨u,h,g⟩,he ▸ hs i u h⟩
    rintro ⟨h,ne⟩
    rcases h with h|⟨u,h,g⟩
    · exact Or.inl ((ih i).mpr ⟨h,ne⟩)
    refine Or.inr ⟨u,h,g,fun r => ?_⟩
    have hu := hs i u h
    have hr := ((ih u).mp r).2
    cases hi : s i <;> cases hj : s j <;> cases he : s u <;> simp_all

lemma near_self (k : ℕ) (i : Fin n) : near d k i i := by
  induction k with
  | zero => exact rfl
  | succ k ih => exact Or.inl ih
lemma near_fix (j : Fin n) : ∀ i, near d (n+1) i j → near d n i j := by
  let S := fun k => Finset.univ.filter (fun i => near d k i j)
  have h : ∀ k, (∀ i, near d (k+1) i j → near d k i j) ∨ k+1 ≤ (S k).card := by
    intro k
    induction k with
    | zero => exact Or.inr (Finset.card_pos.mpr ⟨j,by simp [S,near_self]⟩)
    | succ k ih =>
      rcases ih with ih|ih
      · left
        intro i hi
        rw [near] at hi
        rcases hi with h|⟨u,h,g⟩
        · exact h
        exact Or.inr ⟨u,h,ih u g⟩
      by_cases e : S k = S (k+1)
      · left
        have gh : ∀ i, near d (k+1) i j → near d k i j := by
          intro i hi
          have : i ∈ S (k+1) := by simp [S,hi]
          rw [← e] at this
          exact (Finset.mem_filter.mp this).2
        intro i hi
        rw [near] at hi
        rcases hi with h|⟨u,h,g⟩
        · exact h
        exact Or.inr ⟨u,h,gh u g⟩
      right
      have e' : S k ⊆ S (k+1) := by
        intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl (Finset.mem_filter.mp hi).2⟩
      have he := Finset.card_lt_card (Finset.ssubset_iff_of_subset e' |>.mpr (by
        by_contra! eq
        exact e (Finset.Subset.antisymm e' (fun i hi => eq i hi))))
      omega
  rcases h n with h|h
  · exact h
  have := Finset.card_le_univ (S n)
  rw [Fintype.card_fin] at this
  omega

def component (i : Fin n) := Finset.univ.filter (fun j => near d n i j)
lemma mem_component : j ∈ component d i ↔ near d n i j := by simp [component]
lemma nonempty_component (i : Fin n) : (component d i).Nonempty :=
  ⟨i,(mem_component d).mpr (near_self d _ i)⟩
def root (i : Fin n) := (component d i).max' (nonempty_component d i)
lemma root_near (i : Fin n) : near d n i (root d i) :=
  (mem_component d).mp (Finset.max'_mem _ _)
lemma root_le (i : Fin n) : i ≤ root d i :=
  Finset.le_max' _ _ ((mem_component d).mpr (near_self d _ i))
lemma root_edge (h : d.reward i j ≠ 0) : root d i = root d j := by
  have he : component d i = component d j := by
    ext z;rw [mem_component,mem_component]
    exact ⟨fun r => near_fix d z j (Or.inr ⟨i,by rwa [d.symmetric],r⟩),
      fun r => near_fix d z i (Or.inr ⟨j,h,r⟩)⟩
  unfold root
  simp [he]
def colour (i : Fin n) := decide (∃ j, odd d n i j ∧ ∀ k, j < k → ¬near d n i k)
lemma colour_eq (i : Fin n) : colour d i = true ↔ odd d n i (root d i) := by
  rw [colour,decide_eq_true_eq]
  constructor
  · rintro ⟨j,h,hj⟩
    have hle : j ≤ root d i := Finset.le_max' _ _ ((mem_component d).mpr (odd_near d _ _ _ h))
    have hge : root d i ≤ j := le_of_not_gt (fun g => hj _ g (root_near d i))
    rwa [← le_antisymm hle hge]
  intro h
  exact ⟨_,h,fun k hk hg => hk.not_ge (Finset.le_max' _ _ ((mem_component d).mpr hg))⟩
lemma colour_val (hs : IsBipartition d s) (i : Fin n) :
    colour d i = true ↔ s i ≠ s (root d i) := by
  rw [colour_eq,odd_eq d hs,and_iff_right (root_near d i)]
lemma colour_good (hs : IsBipartition d s) : IsBipartition d (colour d) := by
  intro i j hij h
  have hi := colour_val d hs i
  have hj := colour_val d hs j
  rw [root_edge d hij,h] at hi
  have hn := hs i j hij
  cases ha : s i <;> cases hb : s j <;> cases hc : s (root d j) <;> simp_all

lemma encode_bits (n : ℕ) (x : Fin n → Bool) : ∃ w < 2^n, ∀ i : Fin n, w.testBit i.val = x i := by
  induction n with
  | zero => exact ⟨0,by decide,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨w,h,g⟩ := ih (fun i => x i.succ)
    refine ⟨Nat.bit (x 0) w,?_,?_⟩
    · rw [Nat.bit_val,pow_succ];cases (x 0) <;> simp <;> omega
    intro i
    induction i using Fin.cases with
    | zero => exact Nat.testBit_bit_zero _ _
    | succ i => exact (Nat.testBit_bit_succ _ _ _).trans (g i)

lemma minimal (hc : IsBipartition d (colour d)) (w z : ℕ) (hw : w < 2^n)
    (g : ∀ i : Fin n, w.testBit i.val = colour d i)
    (hz : IsBipartition d (fun i => z.testBit i.val)) : w ≤ z := by
  classical
  let t := Finset.univ.filter (fun i : Fin n => colour d i ≠ z.testBit i.val)
  by_cases ht : t.Nonempty
  · let i := t.max' ht
    have hi : colour d i ≠ z.testBit i.val := (Finset.mem_filter.mp (t.max'_mem ht)).2
    have upper : ∀ j : Fin n, i < j → colour d j = z.testBit j.val := by
      intro j hj
      by_contra hn
      exact hj.not_ge (Finset.le_max' t _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩))
    have hh := colour_val d hc i
    have hr : colour d (root d i) = false := by
      cases h1 : colour d i <;> cases h2 : colour d (root d i) <;> simp_all
    have hv := colour_val d hz i
    have hm : i = root d i := by
      rcases (root_le d i).eq_or_lt with h|h
      · exact h
      have he := (upper _ h).symm.trans hr
      simp [he] at hv
      exact False.elim (hi hv)
    have h0 : colour d i = false := by exact (congrArg (colour d) hm).trans hr
    have h1 : z.testBit i.val = true := by rw [h0] at hi;cases e : z.testBit i.val;exact False.elim (hi e.symm);rfl
    apply le_of_lt
    by_cases hzn : z < 2^n
    · apply Nat.lt_of_testBit i.val ((g i).trans h0) h1
      intro k hk
      by_cases hkn : k < n
      · exact (g ⟨k,hkn⟩).trans (upper _ hk)
      have hle : 2^n ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow (hw.trans_le hle),Nat.testBit_lt_two_pow (hzn.trans_le hle)]
    omega
  by_contra! h
  have he : w = z := by
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < n
    · rw [show w.testBit j = _ from g ⟨j,hj⟩]
      by_contra hn
      exact ht ⟨⟨j,hj⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩⟩
    have hle : 2^n ≤ 2^j := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (hw.trans_le hle),Nat.testBit_lt_two_pow (h.trans (hw.trans_le hle))]
  omega

lemma canonical : canonicalPartition d =
    if IsBipartition d (colour d) then some (colour d) else none := by
  unfold canonicalPartition
  split
  · rename_i hc
    obtain ⟨w,hw,g⟩ := encode_bits n (colour d)
    have he : (fun i : Fin n => w.testBit i.val) = colour d := funext g
    have hf : (List.range (2^n)).find? (fun k => IsBipartition d (fun i => k.testBit i.val)) = some w := by
      rw [List.find?_eq_some_iff_getElem]
      refine ⟨by simpa only [decide_eq_true_eq,he] using hc,w,by simpa,by simp,?_⟩
      intro j hj
      have hh : ¬IsBipartition d (fun i => j.testBit i.val) := fun h => hj.not_ge (minimal d hc w j hw g h)
      simp [hh]
    rw [hf]
    exact congrArg some he
  rename_i hn
  have hf : (List.range (2^n)).find? (fun k => IsBipartition d (fun i => k.testBit i.val)) = none := by
    rw [List.find?_eq_none]
    intro j _ h
    exact hn (colour_good d (of_decide_eq_true h))
  rw [hf];rfl
end
end DM
end
section
namespace DM
noncomputable section
open DynStochMatching.Reward
open scoped Classical
variable {n : ℕ}

def mark (d : Instance n) (k : ℕ) (j i : Fin n) : ℝ :=
  tag (near d k i j) + tag (odd d k i j)

lemma mark_near (d : Instance n) (k : ℕ) (j i : Fin n) : 0 < mark d k j i ↔ near d k i j := by
  have h := odd_near d k i j
  unfold mark tag
  split_ifs <;> first | contradiction | simp_all
lemma mark_odd (d : Instance n) (k : ℕ) (j i : Fin n) : 1 < mark d k j i ↔ odd d k i j := by
  have h := odd_near d k i j
  unfold mark tag
  split_ifs <;> first | contradiction | simp_all

section
variable {α β : Type} {C : Ctx α} {D : Ctx β} {N' : α → ℕ}
variable {d : (a : α) → Instance (N' a)} {p : β → α} {i j : (a : α) → Fin (N' a)}

set_option maxHeartbeats 900000 in
lemma Info.markPT (h : Info C N' d) (hj : Idx C j) :
    Each C N' (fun a => mark (d a) (N' a) (j a)) := by
  apply Each.iter (v := fun a k => mark (d a) k (j a)) h.dim.val h.dim.sml h.dim.val h.dim.sml
  · intro β D p e i hi
    have he := hi.eq (hj.ext e)
    apply Can.congr (R.add he (R.zero D))
    intro b;simp [mark,odd,near,tag,Fin.ext_iff]
  intro β D p e k hk old γ E q u i hi
  have val := old u i hi
  have near0 : B E (fun a => near (d (p (q a))) (k (q a)).val (i a) (j (p (q a)))) :=
    ((R.zero E).lt val).iff (fun _ => mark_near _ _ _ _)
  have odd0 : B E (fun a => odd (d (p (q a))) (k (q a)).val (i a) (j (p (q a)))) :=
    ((R.one E).lt val).iff (fun _ => mark_odd _ _ _ _)
  unfold mark
  apply R.add
  · change B E (fun a => near _ _ _ _)
    simp only [near]
    apply near0.or
    apply B.ex (h.dim.ext (e.comp u))
    intro δ F r w t ht
    have edge := h.reward ((e.comp u).comp w) _ _ (hi.ext w) ht
    have val' := old (u.comp w) t ht
    exact (edge.eq (R.zero F)).not.and (((R.zero F).lt val').iff (fun _ => mark_near _ _ _ _))
  · change B E (fun a => odd _ _ _ _)
    simp only [odd]
    apply odd0.or
    apply B.ex (h.dim.ext (e.comp u))
    intro δ F r w t ht
    have edge := h.reward ((e.comp u).comp w) _ _ (hi.ext w) ht
    have val' := old (u.comp w) t ht
    have a1 := ((R.zero F).lt val').iff (g := fun z => near (d (p (q (r z))))
      (k (q (r z))).val (t z) (j (p (q (r z))))) (fun _ => mark_near _ _ _ _)
    have a2 := ((R.one F).lt val').iff (g := fun z => odd (d (p (q (r z))))
      (k (q (r z))).val (t z) (j (p (q (r z))))) (fun _ => mark_odd _ _ _ _)
    exact (edge.eq (R.zero F)).not.and (a1.and a2.not)

lemma Info.colourPT (h : Info C N' d) (hi : Idx C i) :
    B C (fun a => colour (d a) (i a) = true) := by
  simp only [colour,decide_eq_true_eq]
  apply B.ex h.dim
  intro β D p e j hj
  have a2 := (h.ext e).markPT (j := j) hj Ext.id _ (hi.ext e)
  apply B.and
  · exact ((R.one D).lt a2).iff (fun _ => mark_odd _ _ _ _)
  apply B.all (h.dim.ext e)
  intro γ E q u t ht
  have v := (h.ext (e.comp u)).markPT (j := t) ht Ext.id _ (hi.ext (e.comp u))
  apply B.imp
  · exact (hj.ext u).lt ht
  apply B.not
  exact ((R.zero E).lt v).iff (fun _ => mark_near _ _ _ _)

lemma Info.bipartitePT (h : Info C N' d) :
    B C (fun a => IsBipartition (d a) (colour (d a))) := by
  apply B.all h.dim
  intro β D p e i hi
  apply B.all (h.dim.ext e)
  intro γ E q u j hj
  have a := h.reward (e.comp u) _ _ (hi.ext u) hj
  have b := (h.ext (e.comp u)).colourPT (i := fun z => i (q z)) (hi.ext u)
  have c := (h.ext (e.comp u)).colourPT (i := j) hj
  exact (a.eq (R.zero E)).not.imp ((b.same c).not.iff (fun _ => not_congr Bool.eq_iff_iff.symm))

end
end
end DM
end
section
namespace DM
noncomputable section
open scoped Classical
open DynStochMatching.Reward
variable {α β : Type} {C : Ctx α} {D : Ctx β} {n : α → ℕ} {d : (a : α) → Instance (n a)}

lemma R.rowCase (hn : Dim C n) (f : (a : α) → FlowRow (n a) → ℝ)
    {k : (a : α) → Fin (n a+n a*n a)} (hk : Idx C k)
    (l : Vec C n (fun a i => f a (.inl i)))
    (r : Mat C n n (fun a i j => f a (.inr (i,j)))) :
    R C (fun a => f a ((rowEquiv (n a)).symm (k a))) := by
  apply R.copair (k := k) (v := fun a b => f a ((rowEquiv (n a)).symm b)) hn.val hk
  · intro β D p e i hi
    apply (l e i hi).congr
    intro b
    dsimp only
    rw [show Fin.castAdd (n (p b)*n (p b)) (i b) = rowEquiv _ (.inl (i b)) by rfl,
      Equiv.symm_apply_apply]
  intro β D p e z hz
  apply R.pair (hn.ext e) (hn.ext e) (k := z)
    (v := fun b y => f (p b) ((rowEquiv _).symm (Fin.natAdd (n (p b)) y))) hz
  intro i j hi hj
  apply (r e i j hi hj).congr
  intro b
  rw [show Fin.natAdd (n (p b)) (finProdFinEquiv (i b,j b)) = rowEquiv _ (.inr (i b,j b)) by rfl,
    Equiv.symm_apply_apply]

lemma R.colCase (hn : Dim C n) (f : (a : α) → FlowColumn (n a) → ℝ)
    {k : (a : α) → Fin (n a*n a+(n a+n a*n a))} (hk : Idx C k)
    (l : Mat C n n (fun a i j => f a (.inl (i,j))))
    (r : Vec C n (fun a i => f a (.inr (.inl i))))
    (s : Mat C n n (fun a i j => f a (.inr (.inr (i,j))))) :
    R C (fun a => f a ((columnEquiv (n a)).symm (k a))) := by
  apply R.copair (k := k) (v := fun a b => f a ((columnEquiv (n a)).symm b)) (hn.val.mul hn.val) hk
  · intro β D p e z hz
    apply R.pair (hn.ext e) (hn.ext e) (k := z)
      (v := fun b y => f (p b) ((columnEquiv _).symm (Fin.castAdd _ y))) hz
    intro i j hi hj
    apply (l e i j hi hj).congr
    intro b
    change _ = f (p b) ((columnEquiv _).symm (columnEquiv _ (.inl (i b,j b))))
    rw [Equiv.symm_apply_apply]
  intro β D p e z hz
  refine (R.rowCase (hn.ext e) (fun b u => f (p b) (.inr u)) (k := z) hz ?_ ?_).congr ?_
  · intro γ E q u;exact r (e.comp u)
  · intro γ E q u;exact s (e.comp u)
  intro b;dsimp only
  have he : Fin.natAdd (n (p b)*n (p b)) (z b) =
      columnEquiv _ (.inr ((rowEquiv _).symm (z b))) := by
    change _ = Fin.natAdd _ (rowEquiv _ ((rowEquiv _).symm (z b)))
    rw [Equiv.apply_symm_apply]
  rw [he,Equiv.symm_apply_apply]

lemma Info.weight (h : Info C n d) {i : (a : α) → Fin (n a)} (hi : Idx C i) :
    R C (fun a => match (d a).lifetime (i a) with
      | .exponential μ _ => μ | .immediate => 1) := by
  apply ((h.fast Ext.id _ hi).add (h.death Ext.id _ hi)).congr
  intro a;dsimp;cases (d a).lifetime (i a) <;> simp [flag,finiteDeathRate]

lemma Info.penalty (h : Info C n d) {i j : (a : α) → Fin (n a)} (hi : Idx C i) (hj : Idx C j) :
    R C (fun a => match (d a).lifetime (i a) with
      | .exponential _ _ => -(d a).arrivalRate (j a) | .immediate => 0) := by
  apply (((h.fast Ext.id _ hi).sub (R.one C)).mul (h.rate Ext.id _ hj)).congr
  intro a;dsimp;cases (d a).lifetime (i a) <;> simp [flag]

lemma Info.coef (h : Info C n d) {k : (a : α) → Fin (n a+n a*n a)}
    {z : (a : α) → Fin (n a*n a+(n a+n a*n a))}
    (hk : Idx C k) (hz : Idx C z) :
    R C (fun a => rbCoefficient (d a) ((rowEquiv _).symm (k a)) ((columnEquiv _).symm (z a))) := by
  apply R.rowCase h.dim (fun a i => rbCoefficient (d a) i ((columnEquiv _).symm (z a))) hk
  · intro β D p e i hi
    apply R.colCase (h.dim.ext e) (fun b => rbCoefficient (d (p b)) (.inl (i b)))
      (k := fun b => z (p b)) (hz.ext e)
    · intro γ E q u j l hj hl
      have a := Idx.eqI (i := fun a => i (q a)) (j := j) (hi.ext u) hj
      have b := Idx.eqI (i := fun a => i (q a)) (j := l) (hi.ext u) hl
      exact R.add (a.ite (R.one E) (R.zero E)) (b.ite (R.one E) (R.zero E))
    · intro γ E q u j hj
      exact (Idx.eqI (i := fun a => i (q a)) (j := j) (hi.ext u) hj).ite (R.one E) (R.zero E)
    intro γ E q u j l hj hl;exact R.zero E
  intro β D p e i j hi hj
  apply R.colCase (h.dim.ext e) (fun b => rbCoefficient (d (p b)) (.inr (i b,j b)))
    (k := fun b => z (p b)) (hz.ext e)
  · intro γ E q u a b ha hb
    have hx := Idx.eqI (i := fun c => i (q c)) (j := a) (hi.ext u) ha
    have hy := Idx.eqI (i := fun c => j (q c)) (j := b) (hj.ext u) hb
    exact (hx.and hy).ite ((h.ext (e.comp u)).weight (i := fun c => i (q c)) (hi.ext u)) (R.zero E)
  · intro γ E q u a ha
    have hx := Idx.eqI (i := fun c => i (q c)) (j := a) (hi.ext u) ha
    exact hx.ite ((h.ext (e.comp u)).penalty (i := fun c => i (q c)) (j := fun c => j (q c))
      (hi.ext u) (hj.ext u)) (R.zero E)
  intro γ E q u a b ha hb
  have hx := Idx.eqI (i := fun c => i (q c)) (j := a) (hi.ext u) ha
  have hy := Idx.eqI (i := fun c => j (q c)) (j := b) (hj.ext u) hb
  exact (hx.and hy).ite (R.one E) (R.zero E)

lemma room (n x : ℕ) (h : n ≤ x) :
    n ≤ pitch x ∧ n+n*n ≤ pitch x ∧ n*n+(n+n*n) ≤ pitch x ∧
    (n+n*n)*(n*n+(n+n*n)) ≤ pitch x ∧ n+n+n+n*n+(n*n+n+n+n*n+n*n)+3+2*x ≤ pitch x := by
  have hv : (x+1)^4 ≤ (x+1)^8 := Nat.pow_le_pow_right (by omega) (by decide)
  have hn : n^2 ≤ x^2 := Nat.pow_le_pow_left h 2
  have hn' : n^3 ≤ x^3 := Nat.pow_le_pow_left h 3
  have hn'' : n^4 ≤ x^4 := Nat.pow_le_pow_left h 4
  unfold pitch
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor <;> nlinarith

lemma Info.ready (h : Info C n d) (hsize : ∀ a, n a ≤ C.sz a) :
    Ready C (fun a => rbProgram (d a)) := by
  have hn := h.dim.val
  have hr : Dim C (fun a => n a+n a*n a) :=
    ⟨hn.add (hn.mul hn),fun a => (room _ _ (hsize a)).2.1⟩
  have hc : Dim C (fun a => n a*n a+(n a+n a*n a)) :=
    ⟨(hn.mul hn).add hr.val,fun a => (room _ _ (hsize a)).2.2.1⟩
  refine ⟨hr.val,hc.val,hr.sml,hc.sml,fun a => (room _ _ (hsize a)).2.2.2.1,?_,?_,?_⟩
  · intro β D p e k hk
    obtain ⟨hi,hj⟩ := N.unpair (hr.ext e) (hc.ext e) (k := k) hk
    exact (h.ext e).coef (k := fun b => (finProdFinEquiv.symm (k b)).1)
      (z := fun b => (finProdFinEquiv.symm (k b)).2) hi hj
  · intro β D p e k hk
    refine (R.rowCase (h.dim.ext e) (fun b r => match r with
      | .inl i => (d (p b)).arrivalRate i | .inr _ => 0) (k := k) hk ?_ ?_).congr ?_
    · intro γ E q u;exact h.rate (e.comp u)
    · intro γ E q u i j hi hj;exact R.zero E
    intro b;dsimp only [rbProgram];cases (rowEquiv _).symm (k b) <;> rfl
  intro β D p e k hk
  refine (R.colCase (h.dim.ext e) (fun b c => match c with
    | .inl (i,j) => (d (p b)).reward i j | .inr _ => 0) (k := k) hk ?_ ?_ ?_).congr ?_
  · intro γ E q u;exact h.reward (e.comp u)
  · intro γ E q u i hi;exact R.zero E
  · intro γ E q u i j hi hj;exact R.zero E
  intro b;dsimp only [rbProgram];cases (columnEquiv _).symm (k b) <;> rfl
end
end DM
end
section
namespace DM
noncomputable section
open DynStochMatching.Reward
open scoped Classical
variable {α β : Type} {C : Ctx α} {D : Ctx β} {n : α → ℕ} {d : (a : α) → Instance (n a)}
variable {x y : (a : α) → Flow (n a)} {i j : (a : α) → Fin (n a)}
variable {s : (a : α) → Fin (n a) → Bool}

def Side (C : Ctx α) (n : α → ℕ) (s : (a : α) → Fin (n a) → Bool) : Prop :=
  Vec C n (fun a i => tag (s a i = true))
lemma Side.atI (h : Side C n s) (hi : Idx C i) : B C (fun a => s a (i a) = true) :=
  h Ext.id i hi
lemma Side.ext {p : β → α} (h : Side C n s) (e : Ext D C p) :
    Side D (fun b => n (p b)) (fun b => s (p b)) := Vec.ext h e
lemma Side.neg (h : Side C n s) : Side C n (fun a i => !(s a i)) := by
  intro β D p e i hi
  exact ((h.ext e).atI (i := i) hi).not.iff (g := fun b => (!(s (p b) (i b))) = true)
    (fun _ => by simp)

lemma Info.finite (h : Info C n d) : Side C n (fun a => finiteSide (d a)) := by
  intro β D p e i hi
  apply ((h.fast e i hi).eq (R.zero D)).iff (g := fun b => finiteSide (d (p b)) (i b) = true)
  intro b;dsimp [finiteSide];cases (d (p b)).lifetime (i b) <;> simp [flag]
lemma Info.ordinary (h : Info C n d) : B C (fun a => IsOrdinary (d a)) := by
  unfold IsOrdinary
  apply B.all h.dim
  intro β D p e i hi
  apply ((h.fast e i hi).eq (R.zero D)).iff
    (g := fun b => ∃ μ hμ, (d (p b)).lifetime (i b) = Lifetime.exponential μ hμ)
  intro b;cases h' : (d (p b)).lifetime (i b) <;> simp [h',flag] <;> assumption

lemma Flows.ite {p : α → Prop} [∀ a, Decidable (p a)] (hp : B C p)
    (hx : Flows C n x) (hy : Flows C n y) :
    Flows C n (fun a => if p a then x a else y a) := by
  constructor
  · intro β D f e i j hi hj
    apply ((hp.ext e).ite (hx.edge e i j hi hj) (hy.edge e i j hi hj)).congr
    intro b;dsimp;split <;> rfl
  · intro β D f e i hi
    apply ((hp.ext e).ite (hx.abandon e i hi) (hy.abandon e i hi)).congr
    intro b;dsimp;split <;> rfl
  intro β D f e i hi
  apply ((hp.ext e).ite (hx.unused e i hi) (hy.unused e i hi)).congr
  intro b;dsimp;split <;> rfl

lemma Info.directed (h : Info C n d) (hx : Flows C n x) (hs : Side C n s) :
    R C (fun a => directedReward (d a) (x a) (s a)) := by
  unfold directedReward
  apply R.sumD h.dim
  intro β D p e i hi
  apply R.sumD (h.dim.ext e)
  intro γ E q u j hj
  have ha := (hs.ext e).atI (i := i) hi
  have hb := (hs.ext (e.comp u)).atI (i := j) hj
  have g := (ha.ext u).and (hb.not.iff (g := fun c => s (p (q c)) (j c) = false) (fun _ => by simp))
  exact g.ite ((h.reward (e.comp u) _ _ (hi.ext u) hj).mul
    (hx.edge (e.comp u) _ _ (hi.ext u) hj)) (R.zero E)

lemma Info.orient (h : Info C n d) (hx : Flows C n x) (hs : Side C n s) :
    Side C n (fun a => orientSide (d a) (x a) (s a)) := by
  have c := (h.directed hx hs.neg).le (h.directed hx hs)
  intro β D p e i hi
  apply ((c.ext e).ite (hs e i hi) (hs.neg e i hi)).congr
  intro b;dsimp [orientSide];split <;> rfl

lemma Info.quarter (h : Info C n d) (hx : Flows C n x) :
    Flows C n (fun a => quarterFlow (d a) (x a)) := by
  have two : ∀ {β} (D : Ctx β), R D (fun _ => 2) := by intros; simpa using R.rat ‹_› 2
  have four : ∀ {β} (D : Ctx β), R D (fun _ => 4) := by intros; simpa using R.rat ‹_› 4
  constructor
  · intro β D p e i j hi hj
    exact (hx.edge e i j hi hj).div (four D)
  · intro β D p e i hi
    have hv : R D (fun b => outgoing (x (p b)) (i b)) := by
      unfold outgoing;apply R.sumD (h.dim.ext e)
      intro γ E q u j hj;exact hx.edge (e.comp u) _ _ (hi.ext u) hj
    exact ((h.rate e i hi).div (two D)).sub (hv.div (four D))
  intro β D p e i hi
  have hv : R D (fun b => incoming (x (p b)) (i b)) := by
    unfold incoming;apply R.sumD (h.dim.ext e)
    intro γ E q u j hj;exact hx.edge (e.comp u) _ _ hj (hi.ext u)
  exact ((h.rate e i hi).div (two D)).sub (hv.div (four D))

lemma Info.bip (h : Info C n d) (hx : Flows C n x) (hs : Side C n s) :
    Flows C n (fun a => bipartiteFlow (d a) (x a) (s a)) := by
  have he : Mat C n n (fun a => (bipartiteFlow (d a) (x a) (s a)).edge) := by
    intro β D p e i j hi hj
    have b := (hs.ext e).atI (i := j) hj
    have g := ((hs.ext e).atI (i := i) hi).and
      (b.not.iff (g := fun c => s (p c) (j c) = false) (fun _ => by simp))
    exact g.ite (hx.edge e i j hi hj) (R.zero D)
  have ha : Vec C n (fun a => (bipartiteFlow (d a) (x a) (s a)).abandon) := by
    intro β D p e i hi
    exact ((hs.ext e).atI (i := i) hi).ite (hx.abandon e i hi) (R.zero D)
  refine ⟨he,ha,?_⟩
  intro β D p e i hi
  have h1 : R D (fun b => ∑ j, (bipartiteFlow (d (p b)) (x (p b)) (s (p b))).edge j (i b)) := by
    apply R.sumD (h.dim.ext e)
    intro γ E q u j hj;exact he (e.comp u) _ _ hj (hi.ext u)
  have h2 : R D (fun b => ∑ j, (bipartiteFlow (d (p b)) (x (p b)) (s (p b))).edge (i b) j) := by
    apply R.sumD (h.dim.ext e)
    intro γ E q u j hj;exact he (e.comp u) _ _ (hi.ext u) hj
  exact (((h.rate e i hi).sub (ha e i hi)).sub h1).sub h2

lemma Info.choose (h : Info C n d) {o : α → LinearOracle}
    (hx : Flows C n (fun a => solveRB (o a) (d a))) :
    Flows C n (fun a => chosenFlow (o a) (d a)) := by
  have hs : Side C n (fun a => colour (d a)) := by
    intro β D p e i hi;exact (h.ext e).colourPT (i := i) hi
  have hc := h.orient hx hs
  let r := fun a => solveRB (o a) (d a)
  have he : (fun a => chosenFlow (o a) (d a)) = (fun a =>
      if IsOrdinary (d a) then
        if IsBipartition (d a) (colour (d a)) then
          bipartiteFlow (d a) (r a) (orientSide (d a) (r a) (colour (d a)))
        else quarterFlow (d a) (r a)
      else bipartiteFlow (d a) (r a) (finiteSide (d a))) := by
    funext a;unfold chosenFlow
    rw [canonical];dsimp [r];split_ifs <;> rfl
  rw [he]
  exact Flows.ite h.ordinary
    (Flows.ite h.bipartitePT (h.bip hx hc) (h.quarter hx)) (h.bip hx h.finite)

end
end DM
end
section
open DynStochMatching.Reward
open scoped Classical

namespace DM
noncomputable section
variable {n : ℕ} {x : Flow n} {i j : Fin n}

def earlier (f : Fin n → ℝ) (a b : Fin n) := f b < f a ∨ f b = f a ∧ a < b
def priority (x : Flow n) (i j : Fin n) := x.edge i j / passiveRate x j
def posOf (x : Flow n) (i j : Fin n) : ℕ :=
  (Finset.univ.filter (fun u => 0 < x.edge i u ∧ earlier (priority x i) u j)).card

lemma earlier_asymm {f : Fin n → ℝ} {a b : Fin n} (h : earlier f a b) : ¬earlier f b a := by
  unfold earlier at *
  grind

lemma priority_sorted (f : Fin n → ℝ) (l : List (Fin n)) (hl : l.Pairwise (· < ·)) :
    (l.mergeSort (fun a b => f a ≥ f b)).Pairwise (earlier f) := by
  let r := fun a b => decide (f a ≥ f b)
  have tr : ∀ a b c, r a b → r b c → r a c := by simp [r];intro a b c h g;exact g.trans h
  have tt : ∀ a b, r a b || r b a := by simp [r];exact fun a b => le_total _ _
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨u,v,h,h',g⟩ := List.mergeSort_cons tr tt a l
    have ha := List.pairwise_cons.mp hl
    have hv : (u++a::v).Pairwise (fun a b => r a b = true) := h ▸ List.pairwise_mergeSort tr tt _
    have hu : (u++v).Pairwise (earlier f) := h' ▸ ih ha.2
    change ((a::l).mergeSort r).Pairwise _
    rw [h]
    obtain ⟨h1,h2,h3⟩ := List.pairwise_append.mp hu
    have hy := (List.pairwise_cons.mp (List.pairwise_append.mp hv).2.1).1
    refine List.pairwise_append.mpr ⟨h1,List.pairwise_cons.mpr ⟨?_,h2⟩,?_⟩
    · intro b hb
      have hbl : b ∈ l := List.mem_mergeSort.mp (by rw [h'];simp [hb])
      have hab : f b ≤ f a := of_decide_eq_true (hy b hb)
      exact hab.lt_or_eq.imp_right (fun he => ⟨he,ha.1 b hbl⟩)
    intro b hb c hc
    rcases List.mem_cons.mp hc with rfl|hc
    · exact Or.inl (lt_of_not_ge (by simpa [r] using g b hb))
    exact h3 b hb c hc

lemma supp_pair (x : Flow n) (i : Fin n) : (support x i).Pairwise (earlier (priority x i)) :=
  priority_sorted _ _ ((List.pairwise_lt_finRange _).filter _)
lemma supp_nd (x : Flow n) (i : Fin n) : (support x i).Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.mpr ((List.nodup_finRange n).filter _)
lemma supp_mem : j ∈ support x i ↔ 0 < x.edge i j := by simp [support]
lemma supp_count (x : Flow n) (i : Fin n) :
    (support x i).length = (Finset.univ.filter (fun j => 0 < x.edge i j)).card := by
  rw [← List.toFinset_card_of_nodup (supp_nd x i)]
  congr 1;ext j;simp [supp_mem]

lemma supp_le (x : Flow n) (i : Fin n) : (support x i).length ≤ n := by
  rw [supp_count]
  exact (Finset.card_le_univ _).trans (by simp)

lemma pos_at (x : Flow n) (i : Fin n) (l : ℕ) (hl : l < (support x i).length) :
    posOf x i (support x i)[l] = l := by
  let L := support x i
  have hp := List.pairwise_iff_getElem.mp (supp_pair x i)
  have he : Finset.univ.filter (fun u => 0 < x.edge i u ∧ earlier (priority x i) u L[l]) =
      (L.take l).toFinset := by
    ext a
    rw [Finset.mem_filter,List.mem_toFinset,List.mem_take_iff_getElem]
    simp only [Finset.mem_univ,true_and,←supp_mem]
    constructor
    · rintro ⟨ha,he⟩
      obtain ⟨m,hm,rfl⟩ := List.mem_iff_getElem.mp ha
      rcases lt_trichotomy m l with h|h|h
      · exact ⟨m,lt_min h hm,rfl⟩
      · subst m;exact False.elim (earlier_asymm he he)
      exact False.elim (earlier_asymm he (hp l m hl hm h))
    rintro ⟨m,hm,rfl⟩
    exact ⟨List.getElem_mem _,hp m l (lt_min_iff.mp hm).2 hl (lt_min_iff.mp hm).1⟩
  have hd : (L.take l).Nodup := (supp_nd x i).sublist (List.take_sublist _ _)
  unfold posOf
  rw [he,List.toFinset_card_of_nodup hd,List.length_take,min_eq_left hl.le]

lemma supp_rank (hj : 0 < x.edge i j) :
    (support x i)[posOf x i j]? = some j := by
  obtain ⟨l,hl,rfl⟩ := List.mem_iff_getElem.mp (supp_mem.mpr hj)
  rw [pos_at x i l hl,List.getElem?_eq_getElem hl]
lemma compat_iff {l : ℕ} :
    j ∈ compatibility x i l ↔ 0 < x.edge i j ∧ posOf x i j ≤ l := by
  rw [compatibility,List.mem_toFinset,List.mem_take_iff_getElem]
  constructor
  · rintro ⟨m,hm,rfl⟩
    exact ⟨supp_mem.mp (List.getElem_mem _),by rw [pos_at _ _ _ (lt_min_iff.mp hm).2];omega⟩
  rintro ⟨he,hl⟩
  obtain ⟨m,hm,rfl⟩ := List.mem_iff_getElem.mp (supp_mem.mpr he)
  rw [pos_at _ _ _ hm] at hl
  exact ⟨m,lt_min (by omega) hm,rfl⟩
end
end DM
end
section
namespace DM
noncomputable section
open DynStochMatching.Reward
open scoped Classical
variable {n : ℕ}

def updateD (d : Instance n) (x : Flow n) (i : Fin n) (l : ℕ) (acc : ℕ → ℝ) :=
  match (support x i)[l]? with
  | none => acc
  | some j => Function.update acc l
      (decompositionDenominator d x i l / passiveRate x j *
        (x.edge i j - ∑ q ∈ (Finset.range (support x i).length).filter (fun q => l < q),
          passiveRate x j / decompositionDenominator d x i q * acc q))
def building (d : Instance n) (x : Flow n) (i : Fin n) (t : ℕ) :=
  ((List.range (support x i).length).drop ((support x i).length-t)).foldr (updateD d x i) (fun _ => 0)
lemma build_zero (d : Instance n) (x : Flow n) (i : Fin n) :
    building d x i 0 = fun _ => 0 := by rw [building,List.drop_eq_nil_of_le (by rw [List.length_range];omega),List.foldr_nil]

lemma build_end (d : Instance n) (x : Flow n) (i : Fin n) :
    building d x i (support x i).length = decomposition d x i := by
  simp only [building,Nat.sub_self,List.drop_zero]
  rfl

lemma build_step (d : Instance n) (x : Flow n) (i : Fin n) (t : ℕ)
    (ht : t < (support x i).length) :
    building d x i (t+1) = updateD d x i ((support x i).length-(t+1)) (building d x i t) := by
  rw [building,building,List.drop_eq_getElem_cons (by rw [List.length_range];omega)]
  rw [List.getElem_range,List.foldr_cons,show (support x i).length-(t+1)+1=(support x i).length-t by omega]

lemma decomp_zero (d : Instance n) (x : Flow n) (i : Fin n) (l : ℕ)
    (hl : (support x i).length ≤ l) : decomposition d x i l = 0 := by
  rw [← build_end]
  suffices h : ∀ t ≤ (support x i).length, building d x i t l = 0 from h _ le_rfl
  intro t ht
  induction t with
  | zero => rw [build_zero]
  | succ t ih =>
    rw [build_step d x i t ht,updateD,List.getElem?_eq_getElem (by omega)]
    exact (Function.update_of_ne (by omega : l ≠ (support x i).length-(t+1)) _ _).trans (ih (by omega))

lemma sum_range {α : Type} {C : Ctx α} {n : α → ℕ} {f : α → ℕ → ℝ} (hn : Dim C n)
    (h : Each C n (fun a i => f a i.val)) :
    R C (fun a => ∑ j ∈ Finset.range (n a), f a j) := by
  have g := R.sumD hn (f := fun a i => f a i.val) h
  apply g.congr
  intro a
  rw [Finset.sum_fin_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i hi
  simp [Finset.mem_range.mp hi]

end
end DM
end
section
namespace DM
noncomputable section
open scoped Classical
open DynStochMatching.Reward
variable {α β : Type} {C : Ctx α} {D : Ctx β} {n : α → ℕ} {d : (a : α) → Instance (n a)}
variable {x : (a : α) → Flow (n a)} {i j : (a : α) → Fin (n a)} {l : α → ℕ}

lemma N.count (hn : Dim C n) {p : (a : α) → Fin (n a) → Prop} [∀ a, DecidablePred (p a)]
    (h : All C n p) : N C (fun a => (Finset.univ.filter (p a)).card) := by
  simp only [Finset.card_filter]
  apply N.sum hn.val hn.sml
  intro β D q e i hi
  exact B.ite (p := fun b => p (q b) (i b)) (h e i hi) (N.const D 1) (N.const D 0)

lemma Flows.S (hn : Dim C n) (h : Flows C n x) (hi : Idx C i) :
    Dim C (fun a => (support (x a) (i a)).length) := by
  refine ⟨?_,fun a => (supp_le _ _).trans (hn.sml a)⟩
  simp only [supp_count]
  apply N.count hn
  intro β D p e j hj
  exact (R.zero D).lt (h.edge e _ _ (hi.ext e) hj)

lemma Flows.priorityPT (hn : Dim C n) (h : Flows C n x) (hi : Idx C i) (hj : Idx C j) :
    R C (fun a => priority (x a) (i a) (j a)) :=
  (h.edge Ext.id i j hi hj).div (h.passive hn (i := j) hj)

lemma Flows.rankPT (hn : Dim C n) (h : Flows C n x) (hi : Idx C i) (hj : Idx C j) :
    N C (fun a => posOf (x a) (i a) (j a)) := by
  unfold posOf
  apply N.count hn
  intro β D p e u hu
  have g := h.edge e _ _ (hi.ext e) hu
  have a := (h.priorityPT hn (i := i) (j := j) hi hj).ext e
  have b := (h.ext e).priorityPT (hn.ext e) (i := fun z => i (p z)) (j := u) (hi.ext e) hu
  exact ((R.zero D).lt g).and ((a.lt b).or ((a.eq b).and (hu.lt (hj.ext e))))

lemma Flows.compatPT (hn : Dim C n) (h : Flows C n x) (hi : Idx C i) (hj : Idx C j) (hl : N C l) :
    B C (fun a => j a ∈ compatibility (x a) (i a) (l a)) := by
  have g := h.rankPT hn (i := i) (j := j) hi hj
  exact (((R.zero C).lt (h.edge Ext.id i j hi hj)).and (g.le hl)).iff (fun _ => compat_iff.symm)

lemma Flows.indexPT (hn : Dim C n) (h : Flows C n x) (hi : Idx C i) (hl : N C l)
    (hs : ∀ a, l a < (support (x a) (i a)).length) :
    N C (fun a => ((support (x a) (i a))[l a]'(hs a)).val) := by
  let e := fun a (j : Fin (n a)) => if 0 < (x a).edge (i a) j ∧ posOf (x a) (i a) j = l a
    then j.val else 0
  have g : N C (fun a => ∑ j, e a j) := by
    apply N.sum hn.val hn.sml
    intro β D p u j hj
    have b := (h.ext u).rankPT (hn.ext u) (i := fun z => i (p z)) (j := j) (hi.ext u) hj
    have c := (R.zero D).lt (h.edge u _ _ (hi.ext u) hj)
    exact (c.and (b.eq (hl.ext u))).ite hj (N.const D 0)
  apply g.congr
  intro a
  let y := x a
  let z := i a
  let k := (support y z)[l a]'(hs a)
  rw [Finset.sum_eq_single k]
  · exact if_pos ⟨supp_mem.mp (List.getElem_mem _),pos_at _ _ _ _⟩
  · intro b _ hb
    apply if_neg
    rintro ⟨hp,he⟩
    have hh := supp_rank hp
    rw [he,List.getElem?_eq_getElem (hs a)] at hh
    exact hb (Option.some.inj hh).symm
  simp

lemma Flows.supportPT (hn : Dim C n) (h : Flows C n x) (hi : Idx C i) (hl : N C l) :
    R C (fun a => match (support (x a) (i a))[l a]? with
      | some j => ((j.val+1 : ℕ) : ℝ) | none => 0) := by
  apply (hl.lt (h.S hn (i := i) hi).val).cases
  · intro β D p e hp
    have g := (h.ext e).indexPT (hn.ext e) (i := fun b => i (p b)) (hi.ext e) (hl.ext e) hp
    apply g.succ.cast.congr
    intro b;rw [List.getElem?_eq_getElem (hp b)]
  intro β D p e hp
  apply (R.zero D).congr
  intro b;rw [List.getElem?_eq_none (le_of_not_gt (hp b))]

lemma Info.denomPT (h : Info C n d) (hx : Flows C n x) (hi : Idx C i) (hl : N C l) :
    R C (fun a => decompositionDenominator (d a) (x a) (i a) (l a)) := by
  unfold decompositionDenominator
  apply R.add (h.death Ext.id i hi)
  have he : R C (fun a => ∑ j : Fin (n a),
      if j ∈ compatibility (x a) (i a) (l a) then passiveRate (x a) j else 0) := by
    apply R.sumD h.dim
    intro β D p e j hj
    have g := (hx.ext e).compatPT (h.dim.ext e) (i := fun b => i (p b)) (j := j) (hi.ext e) hj (hl.ext e)
    exact g.ite ((hx.ext e).passive (h.dim.ext e) (i := j) hj) (R.zero D)
  apply he.congr
  intro a;rw [←Finset.sum_filter];simp
end
end DM
end
section
namespace DM
noncomputable section
open scoped Classical
open DynStochMatching.Reward
variable {α β : Type} {C : Ctx α} {D : Ctx β} {n : α → ℕ} {d : (a : α) → Instance (n a)}
variable {x : (a : α) → Flow (n a)} {i j : (a : α) → Fin (n a)} {l : α → ℕ}

lemma Info.buildNext (h : Info C n d) (hx : Flows C n x) (hi : Idx C i) (hl : N C l)
    (hs : ∀ a, l a < (support (x a) (i a)).length) {v : α → ℕ → ℝ}
    (hv : Each C (fun a => (support (x a) (i a)).length) (fun a j => v a j.val))
    {z : (a : α) → Fin (support (x a) (i a)).length} (hz : N C (fun a => (z a).val)) :
    R C (fun a => updateD (d a) (x a) (i a) (l a) (v a) (z a).val) := by
  let j := fun a => (support (x a) (i a))[l a]'(hs a)
  have hj : Idx C j := hx.indexPT h.dim (i := i) hi hl hs
  have hp := hx.passive h.dim (i := j) hj
  have hd := h.denomPT hx (i := i) hi hl
  have he := hx.edge Ext.id i j hi hj
  have hS := hx.S h.dim (i := i) hi
  have hg : R C (fun a => ∑ q ∈ (Finset.range (support (x a) (i a)).length).filter (fun q => l a < q),
      passiveRate (x a) (j a) / decompositionDenominator (d a) (x a) (i a) q * v a q) := by
    simp only [Finset.sum_filter]
    apply sum_range hS
    intro β D p e q hq
    have g := (h.ext e).denomPT (hx.ext e) (i := fun b => i (p b)) (hi.ext e) hq
    exact ((hl.ext e).lt hq).ite (((hp.ext e).div g).mul (hv e q hq)) (R.zero D)
  have hm := (hd.div hp).mul (he.sub hg)
  apply ((hz.eq hl).ite hm (hv Ext.id z hz)).congr
  intro a;dsimp only [updateD]
  rw [List.getElem?_eq_getElem (hs a)]
  by_cases e : (z a).val = l a
  · rw [if_pos e,e];simp [j]
  rw [if_neg e]
  exact (Function.update_of_ne e _ _).symm

lemma Info.decompVec (h : Info C n d) (hx : Flows C n x) (hi : Idx C i) :
    Each C (fun a => (support (x a) (i a)).length)
      (fun a q => decomposition (d a) (x a) (i a) q.val) := by
  let S := fun a => (support (x a) (i a)).length
  let v := fun a t (q : Fin (S a)) => building (d a) (x a) (i a) t q.val
  have hS := hx.S h.dim (i := i) hi
  have g : Each C S (fun a => v a (S a)) := by
    apply Each.iter (v := v) hS.val hS.sml hS.val hS.sml
    · intro β D p e q hq
      exact (R.zero D).congr (fun _ => by simp [v,build_zero])
    intro β D p e t ht old γ E r u z hz
    have l := (hS.val.ext (e.comp u)).sub (ht.ext u).succ
    have he := (h.ext (e.comp u)).buildNext (hx.ext (e.comp u))
      (i := fun b => i (p (r b))) (hi.ext (e.comp u)) l
      (fun b => Nat.sub_lt (Nat.zero_lt_of_lt (t (r b)).isLt) (Nat.succ_pos _))
      (v := fun b => building (d (p (r b))) (x (p (r b))) (i (p (r b))) (t (r b)).val)
      (by intro δ F m w;exact old (u.comp w)) (z := z) hz
    apply he.congr
    intro b;dsimp only [v]
    rw [build_step _ _ _ _ (t (r b)).isLt]
  intro β D p e q hq
  exact (g e q hq).congr (fun _ => by simp [v,S,build_end])

lemma Info.decompPT (h : Info C n d) (hx : Flows C n x) (hi : Idx C i) (hl : N C l) :
    R C (fun a => decomposition (d a) (x a) (i a) (l a)) := by
  have hs := hx.S h.dim (i := i) hi
  apply (hl.lt hs.val).cases
  · intro β D p e hp
    exact h.decompVec hx (i := i) hi e (fun b => ⟨l (p b),hp b⟩) (hl.ext e)
  intro β D p e hp
  exact (R.zero D).congr (fun b => (decomp_zero _ _ _ _ (le_of_not_gt (hp b))).symm)

lemma Info.massPT (h : Info C n d) (hx : Flows C n x) (hi : Idx C i) :
    R C (fun a => activeMass (d a) (x a) (i a)) := by
  unfold activeMass
  apply sum_range (hx.S h.dim (i := i) hi)
  intro β D p e q hq;exact h.decompVec hx (i := i) hi e q hq

lemma Seq.rangeRow {v : α → ℕ → ℝ} (hn : N C n) (hv : Each C n (fun a i => v a i.val)) :
    Seq C (fun a => (List.range (n a)).map (v a)) := by
  refine ⟨hn.congr (fun _ => by simp),?_⟩
  intro β D p e i hi hh
  apply (hv e (fun b => ⟨i b,by simpa using hh b⟩) hi).congr
  intro b;simp

lemma Info.setupPT (h : Info C n d) (hx : Flows C n x) :
    Seq C (fun a => setupOutput (d a) (x a)) := by
  unfold setupOutput
  apply Seq.append
  · apply Seq.append (hx.write h.dim)
    apply Seq.grid h.dim h.dim (by simp)
    intro β D p e i hi
    apply Seq.rangeRow (h.dim.val.ext e)
    intro γ E r u l hl
    apply ((hx.ext (e.comp u)).supportPT (h.dim.ext (e.comp u)) (i := fun c => i (r c)) (hi.ext u) hl).congr
    intro c;dsimp only;cases (support (x (p (r c))) (i (r c)))[(l c).val]? <;> rfl
  apply Seq.grid h.dim h.dim (by simp)
  intro β D p e i hi
  apply Seq.rangeRow (h.dim.val.ext e)
  intro γ E r u l hl
  exact (h.ext (e.comp u)).decompPT (hx.ext (e.comp u)) (i := fun c => i (r c)) (hi.ext u) hl
end
end DM
end
section
namespace DM
noncomputable section
open DynStochMatching.Reward
open scoped Classical

variable {α : Type} {n : ℕ}

lemma instance_len (d : Instance n) : (instanceInput d).length = n+n+n+n*n := by
  simp only [instanceInput,List.length_append,List.length_map,List.length_finRange]
  rw [flat_len _ _ (m := n) (by simp),List.length_finRange]

lemma flow_len (x : Flow n) : (flowOutput x).length = n*n+n+n := by
  simp only [flowOutput,List.length_append,List.length_map,List.length_finRange]
  rw [flat_len _ _ (m := n) (by simp),List.length_finRange]

lemma setup_len (d : Instance n) (x : Flow n) : (setupOutput d x).length = n*n+n+n+n*n+n*n := by
  simp only [setupOutput,List.length_append,flow_len]
  rw [flat_len _ _ (m := n) (by simp),flat_len _ _ (m := n) (by simp),List.length_finRange]

lemma Task.inputs (A : Task α) (h : N A.start (fun a => (A.input a).length))
    (hs : Small A.start (fun a => (A.input a).length)) : Seq A.start A.input := by
  refine ⟨h,?_⟩
  intro β D p e i hi hl
  apply R.bank 0 hi
  intro b h s g
  rw [e.sz];exact ((e.ok g).2 _ ((hl b).trans_le (hs _))).trans (by rw [List.getElem?_eq_getElem (hl b)];rfl)

lemma Task.dim (A : Task α) : Dim A.start A.n := by
  refine ⟨A.Nn,fun a => (room (A.n a) (A.sz a) (by unfold Task.sz;omega)).1⟩
lemma Task.mdim (A : Task α) : Dim A.start A.m := by
  refine ⟨A.Nm,fun a => (room (A.m a) (A.sz a) (by unfold Task.sz;omega)).1⟩

lemma Task.solvePT (A : Task α) (d : (a : α) → Instance (A.n a))
    (r : Ready A.start (fun a => rbProgram (d a))) :
    Flows (A.after (fun a => rbProgram (d a)) r.sc) A.n (fun a => solveRB (A.O a) (d a)) := by
  have u := A.ext _ r.sc
  constructor
  · intro β D p e i j hi hj
    apply R.bank 1 ((hi.mul (A.Nn.ext (u.comp e))).add hj)
    intro b h s g
    have ht := (e.ok g).2 (columnEquiv _ (.inl (i b,j b)))
    rw [e.sz]
    change s.r (addr (A.sz _) h 1 _) = _
    change s.r (addr _ _ _ (finProdFinEquiv (i b,j b)).val) = _ at ht
    rw [pair_val] at ht
    exact ht
  · intro β D p e i hi
    have hn := A.Nn.ext (u.comp e)
    apply R.bank 1 ((hn.mul hn).add hi)
    intro b h s g
    rw [e.sz]
    exact (e.ok g).2 (columnEquiv _ (.inr (.inl (i b))))
  intro β D p e i hi
  exact R.zero D

structure Off where
  n : ℕ
  d : Instance n
  o : LinearOracle

def offline : Task Off where
  n := Off.n
  m _ := 0
  input a := instanceInput a.d
  output a := setupOutput a.d (chosenFlow a.o a.d)
  O := Off.o

lemma offline_ok : ∃ code T, Poly T ∧ ∀ a : Off, ∀ t, T a.n ≤ t →
    computesWithin a.o code [a.n] (instanceInput a.d) (setupOutput a.d (chosenFlow a.o a.d)) t 1 t := by
  have hn := offline.Nn
  have g : Seq offline.start offline.input := by
    apply offline.inputs
    · exact (((hn.add hn).add hn).add (hn.mul hn)).congr (fun a => (instance_len a.d).symm)
    intro a
    change (instanceInput a.d).length ≤ pitch a.n
    rw [instance_len]
    have := (room _ _ (le_refl a.n)).2.2.2.2
    omega
  have h := Info.read (d := Off.d) offline.dim g
  have r := h.ready (fun _ => le_rfl)
  have u := offline.ext _ r.sc
  have out := (h.ext u).setupPT ((h.ext u).choose (o := Off.o) (offline.solvePT _ r))
  apply offline.oneLP (ns := fun a => [a.n]) (fun _ => ⟨rfl,rfl⟩) r
  refine ⟨out.len,?_,out.each⟩
  intro a
  change (setupOutput a.d _).length ≤ pitch a.n
  rw [setup_len]
  have := (room _ _ (le_refl a.n)).2.2.2.2
  omega
end
end DM
end
section
namespace DM
noncomputable section
open DynStochMatching.Reward
open scoped Classical

def codeOpt : Option ℕ → ℝ
  | none => 0
  | some i => ((i+1:ℕ):ℝ)

variable {α : Type} {C : Ctx α} {n : α → ℕ} {d : (a : α) → Instance (n a)}
variable {x : (a : α) → Flow (n a)} {i : (a : α) → Fin (n a)} {u v : α → ℝ}

lemma R.opt (hn : Dim C n) {f : α → Option ℕ}
    (bound : ∀ a k, f a = some k → k < n a)
    (h : All C n (fun a i => f a = some i.val)) : R C (fun a => codeOpt (f a)) := by
  have g : R C (fun a => ∑ i : Fin (n a), if f a = some i.val then ((i.val+1:ℕ):ℝ) else 0) := by
    apply R.sumD hn
    intro β D p e j hj
    exact B.ite (p := fun b => f (p b) = some (j b).val) (h e j hj) hj.succ.cast (R.zero D)
  apply g.congr
  intro a
  cases he : f a with
  | none => simp [codeOpt]
  | some k =>
    rw [Finset.sum_eq_single (⟨k,bound a k he⟩ : Fin (n a))]
    · simp [codeOpt]
    · intro b _ hb;exact if_neg (fun h => hb (Fin.ext (Option.some.inj h).symm))
    simp

lemma cat_iff {m : ℕ} (p : Fin m → ℝ) (v : ℝ) (i : Fin m) :
    (categorical m p v).map Fin.val = some i.val ↔
      (v < ∑ j ∈ Finset.univ.filter (fun j : Fin m => j ≤ i), p j) ∧
      ∀ k : Fin m, k < i → ¬v < ∑ j ∈ Finset.univ.filter (fun j : Fin m => j ≤ k), p j := by
  have h : (categorical m p v).map Fin.val = some i.val ↔ categorical m p v = some i := by
    cases categorical m p v <;> simp [Fin.ext_iff]
  rw [h,categorical,List.find?_eq_some_iff_getElem]
  simp only [decide_eq_true_eq,List.getElem_finRange,List.length_finRange,Bool.not_eq_true',decide_eq_false_iff_not]
  refine and_congr_right (fun _ => ?_)
  constructor
  · rintro ⟨k,hk,he,g⟩
    subst i
    exact fun j hj => g _ hj
  intro h'
  exact ⟨i.val,i.isLt,rfl,fun j hj => h' ⟨j,by omega⟩ hj⟩

variable {n₀ : ℕ}
def prob (d : Instance n₀) (x : Flow n₀) (i : Fin n₀) (j : Fin (support x i).length) :=
  decomposition d x i j.val / activeMass d x i
def cat (d : Instance n₀) (x : Flow n₀) (i : Fin n₀) (v : ℝ) :=
  (categorical _ (prob d x i) v).map Fin.val

lemma Info.cumul (h : Info C n d) (hx : Flows C n x) (hi : Idx C i)
    {l : (a : α) → Fin (support (x a) (i a)).length} (hl : N C (fun a => (l a).val)) :
    R C (fun a => ∑ j ∈ Finset.univ.filter (fun j => j ≤ l a), prob (d a) (x a) (i a) j) := by
  simp only [Finset.sum_filter]
  apply R.sumD (hx.S h.dim (i := i) hi)
  intro β D p e j hj
  have g := h.decompVec hx (i := i) hi e j hj
  exact (hj.le (hl.ext e)).ite (g.div ((h.massPT hx (i := i) hi).ext e)) (R.zero D)

lemma Info.catPT (h : Info C n d) (hx : Flows C n x) (hi : Idx C i) (hv : R C v) :
    R C (fun a => codeOpt (cat (d a) (x a) (i a) (v a))) := by
  have hs := hx.S h.dim (i := i) hi
  apply R.opt hs
  · intro a k g
    obtain ⟨j,_,rfl⟩ := Option.map_eq_some_iff.mp g
    exact j.isLt
  intro β D p e l hl
  have a := (h.ext e).cumul (hx.ext e) (i := fun b => i (p b)) (hi.ext e) (l := l) hl
  refine B.iff (f := fun b => (v (p b) < ∑ j ∈ Finset.univ.filter (fun j => j ≤ l b), prob (d (p b)) (x (p b)) (i (p b)) j) ∧ ∀ k : Fin (support (x (p b)) (i (p b))).length,
    k < l b → ¬ v (p b) < ∑ j ∈ Finset.univ.filter (fun j => j ≤ k), prob (d (p b)) (x (p b)) (i (p b)) j)
    ?_ (fun b => (cat_iff _ _ _).symm)
  apply ((hv.ext e).lt a).and
  apply B.all (hs.ext e)
  intro γ E q u j hj
  have b := (h.ext (e.comp u)).cumul (hx.ext (e.comp u)) (i := fun z => i (p (q z))) (hi.ext (e.comp u))
    (l := j) hj
  exact (hj.lt (hl.ext u)).imp (((hv.ext (e.comp u)).lt b).not)

lemma Info.passivePT (h : Info C n d) (hx : Flows C n x) (hi : Idx C i) (hu : R C u) (v : α → ℝ) :
    B C (fun a => labelVertex (d a) (x a) (i a) (u a) (v a) = .passive) := by
  apply (hu.lt ((hx.passive h.dim (i := i) hi).div (h.rate Ext.id _ hi))).iff
  intro a
  dsimp only [labelVertex,id]
  split_ifs <;> first | (simp_all;done) | (split <;> simp_all)

lemma Info.labelPT (h : Info C n d) (hx : Flows C n x) (hi : Idx C i) (hu : R C u) (hv : R C v) :
    R C (fun a => labelCode (n a) (labelVertex (d a) (x a) (i a) (u a) (v a))) := by
  have a := hu.lt ((hx.passive h.dim (i := i) hi).div (h.rate Ext.id _ hi))
  have b := (hx.S h.dim (i := i) hi).val.eq (N.const C 0)
  have c := (h.massPT hx (i := i) hi).eq (R.zero C)
  have e := h.catPT hx (i := i) hi hv
  have g := h.dim.val.succ.cast
  apply (a.ite (R.zero C) (((b.or c).or (e.eq (R.zero C))).ite g e)).congr
  intro z
  simp only [labelVertex,id,List.isEmpty_iff_length_eq_zero]
  by_cases a1 : u z < passiveRate (x z) (i z)/(d z).arrivalRate (i z)
  · rw [if_pos a1,if_pos a1];rfl
  rw [if_neg a1,if_neg a1]
  by_cases a2 : (support (x z) (i z)).length=0 ∨ activeMass (d z) (x z) (i z)=0
  · rw [if_pos (Or.inl a2),if_pos a2];rfl
  rw [if_neg a2]
  cases he : categorical (support (x z) (i z)).length
      (fun l => decomposition (d z) (x z) (i z) l.val / activeMass (d z) (x z) (i z)) (v z) with
  | none =>
    have hn : cat (d z) (x z) (i z) (v z) = none := congrArg (Option.map Fin.val) he
    rw [if_pos (Or.inr (show codeOpt _ = _ by rw [hn];rfl))];rfl
  | some l =>
    have hn : cat (d z) (x z) (i z) (v z) = some l.val := congrArg (Option.map Fin.val) he
    have hg : codeOpt (cat (d z) (x z) (i z) (v z)) ≠ 0 := by
      rw [hn,codeOpt];positivity
    rw [if_neg (not_or.mpr ⟨a2,hg⟩),hn];rfl

end
end DM
end
section
namespace DM
noncomputable section
open scoped Classical
open DynStochMatching.Reward
variable {n : ℕ} (d : Instance n) (x : Flow n) (L : List (AvailableAgent n)) (j : Fin n)

abbrev Candidate (n : ℕ) := AvailableAgent n × ℕ
def agent (L : List (AvailableAgent n)) (i : Fin L.length) : Candidate n := (L.get i,i.val)
def accept (a : Candidate n) : Bool :=
  match a.1.2 with
  | .active l => j ∈ compatibility x a.1.1 l
  | _ => False

def cmp (a b : Candidate n) : Bool :=
  if d.reward a.1.1 j = d.reward b.1.1 j then
    if a.1.1 = b.1.1 then
      if labelCode n a.1.2 = labelCode n b.1.2 then a.2 ≤ b.2
      else labelCode n a.1.2 < labelCode n b.1.2
    else a.1.1.val < b.1.1.val
  else d.reward a.1.1 j > d.reward b.1.1 j

def key (a : Candidate n) :=
  toLex (-d.reward a.1.1 j,toLex (a.1.1.val,toLex (labelCode n a.1.2,a.2)))

lemma cmp_iff (a b : Candidate n) : cmp d j a b = true ↔ key d j a ≤ key d j b := by
  simp only [key,Prod.Lex.toLex_le_toLex,neg_lt_neg_iff,neg_inj,cmp,Fin.ext_iff]
  split_ifs <;> simp only [decide_eq_true_eq] <;> grind

lemma accept_iff (a : Candidate n) (ha : validAvailable x a.1) :
    accept x j a = true ↔ 0 < x.edge a.1.1 j ∧ labelCode n a.1.2 ≤ n ∧
      ((posOf x a.1.1 j + 1 : ℕ) : ℝ) ≤ labelCode n a.1.2 := by
  rcases a with ⟨⟨i,t⟩,k⟩
  cases t with
  | passive => simp [accept,labelCode];intro;positivity
  | isolated => simp [accept,labelCode]
  | active l =>
    have h : l+1 ≤ n := le_trans (show l+1 ≤ (support x i).length from ha) (supp_le _ _)
    simp only [accept,decide_eq_true_eq,labelCode,compat_iff]
    rw [Nat.cast_le,Nat.cast_le]; simp [h]

def pool := (L.zipIdx.filter (accept x j)).mergeSort (cmp d j)
lemma partner_eq (lab : VertexLabel) :
    onlinePartner d x L j lab = if lab ≠ .passive then none else (pool d x L j).head?.map Prod.snd := by
  unfold onlinePartner pool
  congr 5

lemma mem_pool (a : Candidate n) :
    a ∈ pool d x L j ↔ (∃ i : Fin L.length, agent L i = a) ∧ accept x j a = true := by
  rw [pool,List.mem_mergeSort,List.mem_filter,List.mem_zipIdx_iff_getElem?,List.getElem?_eq_some_iff]
  refine and_congr_left (fun _ => ?_)
  rcases a with ⟨a,k⟩
  constructor
  · rintro ⟨h,he⟩;exact ⟨⟨k,h⟩,Prod.ext he rfl⟩
  rintro ⟨i,he⟩
  cases he
  exact ⟨i.isLt,rfl⟩

lemma head_opt {a : Candidate n} (h : (pool d x L j).head? = some a) :
    a ∈ pool d x L j ∧ ∀ b ∈ pool d x L j, key d j a ≤ key d j b := by
  have ht : ∀ a b c, cmp d j a b → cmp d j b c → cmp d j a c := by
    simp only [cmp_iff];exact fun _ _ _ => le_trans
  have hl : ∀ a b, cmp d j a b || cmp d j b a := by
    simp only [Bool.or_eq_true,cmp_iff];exact fun _ _ => le_total _ _
  have g : (pool d x L j).Pairwise (fun a b => cmp d j a b) := List.pairwise_mergeSort ht hl _
  obtain ⟨t,he⟩ := List.head?_eq_some_iff.mp h
  rw [he] at g ⊢
  refine ⟨by simp,?_⟩
  intro b hb
  rcases List.mem_cons.mp hb with rfl|hb
  · exact le_rfl
  exact (cmp_iff d j _ _).mp ((List.pairwise_cons.mp g).1 b hb)

lemma partner_bound (lab : VertexLabel) (k : ℕ) (h : onlinePartner d x L j lab = some k) :
    k < L.length := by
  rw [partner_eq] at h
  split at h
  · contradiction
  obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨i,rfl⟩ := ((mem_pool d x L j a).mp (head_opt d x L j ha).1).1
  exact i.isLt

lemma partner_iff (lab : VertexLabel) (i : Fin L.length) :
    onlinePartner d x L j lab = some i.val ↔ lab = .passive ∧ accept x j (agent L i) = true ∧
      ∀ l : Fin L.length, accept x j (agent L l) = true → key d j (agent L i) ≤ key d j (agent L l) := by
  rw [partner_eq]
  by_cases he : lab = .passive
  · rw [if_neg (not_not.mpr he),and_iff_right he]
    constructor
    · intro h
      obtain ⟨a,ha,hk⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨hm,hg⟩ := head_opt d x L j ha
      obtain ⟨⟨v,rfl⟩,hv⟩ := (mem_pool d x L j _).mp hm
      have : v = i := Fin.ext hk
      subst v
      exact ⟨hv,fun l hl => hg _ ((mem_pool d x L j _).mpr ⟨⟨l,rfl⟩,hl⟩)⟩
    rintro ⟨hi,h⟩
    have hm := (mem_pool d x L j _).mpr ⟨⟨i,rfl⟩,hi⟩
    cases hg : (pool d x L j).head? with
    | none => simp [List.head?_eq_none_iff.mp hg] at hm
    | some a =>
      obtain ⟨ha,he⟩ := head_opt d x L j hg
      obtain ⟨⟨l,rfl⟩,hl⟩ := (mem_pool d x L j _).mp ha
      have hh := le_antisymm (he _ hm) (h l hl)
      exact congrArg some (congrArg (fun b => (ofLex (ofLex (ofLex b).2).2).2) hh)
  simp [he]
end
end DM
end
section
namespace DM
noncomputable section
open scoped Classical
open DynStochMatching.Reward

structure On where
  n : ℕ
  d : Instance n
  o : LinearOracle
  x : Flow n
  j : Fin n
  L : List (AvailableAgent n)
  u : ℝ
  v : ℝ
  valid : ∀ a ∈ L, validAvailable x a

def online : Task On where
  n := On.n
  m z := z.L.length
  input z := onlineInput z.d z.x z.L z.j z.u z.v
  output z := onlineOutput z.d z.x z.L z.j z.u z.v
  O := On.o
abbrev onC := online.start
def extra (z : On) := [(z.j.val : ℝ),z.u,z.v]
def pairs (z : On) := z.L.flatMap (fun a => [(a.1.val : ℝ),labelCode z.n a.2])
def initial (z : On) := instanceInput z.d ++ setupOutput z.d z.x

lemma allInput (z : On) : online.input z = initial z ++ extra z ++ pairs z := rfl
lemma sizes (z : On) :
    online.n z + online.n z + online.n z + online.n z * online.n z +
      (online.n z * online.n z + online.n z + online.n z + online.n z * online.n z + online.n z * online.n z) +
      3 + 2 * online.m z ≤ pitch (onC.sz z) := by
  have h := (room z.n (z.n+z.L.length) (by omega)).2.2.2.2
  change z.n+z.n+z.n+z.n*z.n+(z.n*z.n+z.n+z.n+z.n*z.n+z.n*z.n)+3+2*z.L.length ≤
    pitch (z.n+z.L.length)
  omega

lemma first_size : N onC (fun z => (initial z).length) := by
  have h := online.Nn
  have g := h.mul h
  apply ((((h.add h).add h).add g).add ((((g.add h).add h).add g).add g)).congr
  intro a;rw [initial,List.length_append,instance_len,setup_len];rfl

lemma all_seq : Seq onC (fun z => initial z ++ extra z ++ pairs z) := by
  change Seq online.start online.input
  have ht (z : On) : (online.input z).length = (initial z).length + 3 + z.L.length*2 := by
    rw [allInput,List.length_append,List.length_append,pairs,flat_len _ _ (m := 2) (by simp)]
    rfl
  apply online.inputs
  · exact ((first_size.add (N.const _ 3)).add (online.Nm.mul (N.const _ 2))).congr (fun z => (ht z).symm)
  intro a;dsimp only;rw [ht,initial,List.length_append,instance_len,setup_len,Nat.mul_comm _ 2];exact sizes a

lemma initial_seq : Seq onC initial :=
  (all_seq.left (first_size.add (N.const _ 3) |>.congr (fun a => by rw [List.length_append];rfl))).left first_size
lemma extra_seq : Seq onC extra :=
  (all_seq.left (first_size.add (N.const _ 3) |>.congr (fun a => by rw [List.length_append];rfl))).right first_size
lemma pairs_seq : Seq onC pairs :=
  all_seq.right (first_size.add (N.const _ 3) |>.congr (fun a => by rw [List.length_append];rfl))

lemma instance_size : N onC (fun z => (instanceInput z.d).length) := by
  have h := online.Nn
  exact (((h.add h).add h).add (h.mul h)).congr (fun z => (instance_len z.d).symm)
lemma onInfo : Info onC On.n On.d :=
  Info.read online.dim (Seq.left (l := fun z : On => instanceInput z.d)
    (r := fun z : On => setupOutput z.d z.x) initial_seq instance_size)

lemma onFlows : Flows onC On.n On.x := by
  have h := online.Nn
  have hs := Seq.right (l := fun z : On => instanceInput z.d)
    (r := fun z : On => setupOutput z.d z.x) initial_seq instance_size
  have g : N onC (fun z => (flowOutput z.x).length) :=
    (((h.mul h).add h).add h).congr (fun z => (flow_len z.x).symm)
  unfold setupOutput at hs
  apply Flows.read online.dim
  refine Seq.left (Seq.left hs ?_) g
  apply (g.add (h.mul h)).congr
  intro z
  rw [List.length_append,flat_len _ _ (m := z.n) (by simp),List.length_finRange];rfl

lemma onJ : Idx onC On.j := by
  apply N.of_cast
  · exact extra_seq.get Ext.id _ (N.const _ 0) (fun _ => by exact Nat.zero_lt_succ _)
  intro z;exact z.j.isLt.trans_le (online.dim.sml z)
lemma onU : R onC On.u :=
  extra_seq.get Ext.id _ (N.const _ 1) (fun _ => by exact Nat.succ_lt_succ (Nat.zero_lt_succ _))
lemma onV : R onC On.v :=
  extra_seq.get Ext.id _ (N.const _ 2) (fun _ => by exact Nat.lt_succ_self _)

variable {β : Type} {D : Ctx β} {p : β → On} {k : (b : β) → Fin (online.m (p b))}
lemma pair_ix (e : Ext D onC p) (hk : Idx D k) :
    N D (fun b => ((p b).L.get (k b)).1.val) := by
  apply N.of_cast
  · apply (pairs_seq.get e _ (hk.mul (N.const D 2)) (fun b => by
      rw [pairs,flat_len _ _ (m := 2) (by simp)];exact Nat.mul_lt_mul_of_pos_right (k b).isLt (by decide))).congr
    intro b
    let z := p b
    have ht := flat_at z.L (fun a => [(a.1.val : ℝ),labelCode z.n a.2]) (m := 2) (by simp)
      (i := (k b).val) (k b).isLt (by decide : 0 < 2)
    have hv : (k b).val*2 < (pairs z).length := by
      rw [pairs,flat_len _ _ (m := 2) (by simp)]
      exact Nat.mul_lt_mul_of_pos_right (k b).isLt (by decide)
    unfold pairs at hv
    rw [Nat.add_zero,List.getElem?_eq_getElem hv] at ht
    exact Option.some.inj ht
  intro b
  rw [e.sz]
  exact (Fin.isLt _).trans_le (online.dim.sml (p b))

lemma pair_code (e : Ext D onC p) (hk : Idx D k) :
    R D (fun b => labelCode (p b).n ((p b).L.get (k b)).2) := by
  have hv (b : β) : (k b).val*2+1 < (pairs (p b)).length := by
    rw [pairs,flat_len _ _ (m := 2) (by simp)]
    have hh : (k b).val < (p b).L.length := (k b).isLt
    omega
  apply (pairs_seq.get e _ (hk.mul (N.const D 2)).succ hv).congr
  intro b
  let z := p b
  have ht := flat_at z.L (fun a => [(a.1.val : ℝ),labelCode z.n a.2]) (m := 2) (by simp)
    (i := (k b).val) (k b).isLt (by decide : 1 < 2)
  have hh : (k b).val*2+1 < (pairs z).length := hv b
  unfold pairs at hh;rw [List.getElem?_eq_getElem hh] at ht
  exact Option.some.inj ht
end
end DM
end
section
namespace DM
noncomputable section
open scoped Classical
open DynStochMatching.Reward

variable {β : Type} {D : Ctx β} {p : β → On} {k l : (b : β) → Fin (online.m (p b))}

lemma eligiblePT (e : Ext D onC p) (hk : Idx D k) :
    B D (fun b => accept (p b).x (p b).j (agent (p b).L (k b)) = true) := by
  have hi := pair_ix e (k := k) hk
  have hj := onJ.ext e
  have he := onFlows.edge e _ _ hi hj
  have hn := pair_code e (k := k) hk
  have hq := (onFlows.ext e).rankPT (onInfo.dim.ext e)
    (i := fun b => ((p b).L.get (k b)).1) (j := fun b => (p b).j) hi hj
  apply (((R.zero D).lt he).and ((hn.le (online.Nn.ext e).cast).and (hq.succ.cast.le hn))).iff
  intro b
  exact (accept_iff _ _ (agent (p b).L (k b)) ((p b).valid _ (List.get_mem _ _))).symm

lemma cmpPT (e : Ext D onC p) (hk : Idx D k) (hl : Idx D l) :
    B D (fun b => key (p b).d (p b).j (agent (p b).L (k b)) ≤
        key (p b).d (p b).j (agent (p b).L (l b))) := by
  have hi := pair_ix e (k := k) hk
  have hj := pair_ix e (k := l) hl
  have ht := onJ.ext e
  have a := (onInfo.reward e _ _ hi ht).neg
  have b := (onInfo.reward e _ _ hj ht).neg
  have u := pair_code e (k := k) hk
  have v := pair_code e (k := l) hl
  have c := (u.lt v).or ((u.eq v).and (hk.le hl))
  have d := (hi.lt hj).or ((hi.eq hj).and c)
  apply ((a.lt b).or ((a.eq b).and d)).iff
  intro w
  simp only [key,Prod.Lex.toLex_le_toLex,agent]

end
end DM
end
section
namespace DM
noncomputable section
open scoped Classical
open DynStochMatching.Reward

def draw (z : On) := labelVertex z.d z.x z.j z.u z.v
def pick (z : On) := onlinePartner z.d z.x z.L z.j (draw z)

lemma pickPT : R onC (fun z => codeOpt (pick z)) := by
  apply R.opt online.mdim
  · intro a k h
    exact partner_bound a.d a.x a.L a.j _ _ h
  intro β D p e i hi
  have he (b : β) := partner_iff (p b).d (p b).x (p b).L (p b).j (draw (p b)) (i b)
  change B D (fun b => onlinePartner (p b).d (p b).x (p b).L (p b).j (draw (p b)) = some (i b).val)
  simp only [he]
  have hp : B onC (fun a => draw a = .passive) := onInfo.passivePT onFlows (i := On.j) onJ onU On.v
  apply (hp.ext e).and
  apply (eligiblePT e (k := i) hi).and
  apply B.all (online.mdim.ext e)
  intro γ E q u l hl
  exact (eligiblePT (e.comp u) (k := l) hl).imp
    (cmpPT (e.comp u) (k := fun c => i (q c)) (l := l) (hi.ext u) hl)

lemma online_seq : Seq onC online.output := by
  have h : R onC (fun a => labelCode a.n (draw a)) :=
    onInfo.labelPT onFlows (i := On.j) onJ onU onV
  apply ((Seq.single h).append (Seq.single pickPT)).congr
  intro a
  dsimp only [online,onlineOutput,pick,draw]
  cases onlinePartner a.d a.x a.L a.j (labelVertex a.d a.x a.j a.u a.v) <;> rfl

lemma online_ok : ∃ code T, Poly T ∧ ∀ a : On, ∀ t, T (a.n+a.L.length) ≤ t →
    computesWithin a.o code [a.n,a.L.length] (onlineInput a.d a.x a.L a.j a.u a.v)
      (onlineOutput a.d a.x a.L a.j a.u a.v) t 0 0 := by
  apply online.noLP (ns := fun a => [a.n,a.L.length]) (fun _ => ⟨rfl,rfl⟩)
  refine ⟨online_seq.len,?_,online_seq.each⟩
  intro a
  change 2 ≤ pitch (a.n+a.L.length)
  unfold pitch
  have h := Nat.one_le_pow 8 (a.n+a.L.length+1) (by omega)
  omega

theorem machine : polynomialPolicyImplementation := by
  obtain ⟨p,T,hT,h⟩ := offline_ok
  obtain ⟨q,S,hS,g⟩ := online_ok
  obtain ⟨c,d,hc⟩ := ((hT.add hS).add (.num 1)).bound
  refine ⟨p,q,c+1,d,by omega,?_⟩
  have hcost (x : ℕ) : T x ≤ (c+1)*(x+1)^d ∧ S x ≤ (c+1)*(x+1)^d := by
    have h1 : T x+S x+1 ≤ (c+1)*(x+1)^d :=
      (hc x).trans (Nat.mul_le_mul_right _ (by omega))
    omega
  intro n D O _
  refine ⟨h ⟨n,D,O⟩ _ (hcost n).1,?_⟩
  intro L j u v hL _ _ _ _
  exact g ⟨n,D,O,chosenFlow O D,j,L,u,v,hL⟩ _ (hcost (n+L.length)).2
end
end DM
end


open DynStochMatching.Reward DynCore in
theorem solution : polynomialPolicyImplementation ∧
    ∀ (n : ℕ) (D : Instance n) (O : LinearOracle), sourceDomain D →
      (∃ π : MatchingPolicy, admissible D π ∧ stationary D π ∧ averageReward D π = optimalReward D) ∧
      admissible D (algorithmPolicy O D) ∧
      averageReward D (algorithmPolicy O D) ≥
        ((Real.exp 1 - 1) / (4 * Real.exp 1) : ℝ) * optimalReward D ∧
      ((∃ side, IsBipartition D side) → averageReward D (algorithmPolicy O D) ≥
        ((Real.exp 1 - 1) / (2 * Real.exp 1) : ℝ) * optimalReward D) ∧
      ((∃ side, IsAsymmetric D side) → averageReward D (algorithmPolicy O D) ≥
        (1 - 1 / Real.exp 1 : ℝ) * optimalReward D) := by
  refine ⟨DM.machine, combine dynAdm ?_⟩
  intro n D x hn hq ha
  exact algorithm_lower hn hq ha (offerGain hn hq ha) (offerBound hn hq ha)
