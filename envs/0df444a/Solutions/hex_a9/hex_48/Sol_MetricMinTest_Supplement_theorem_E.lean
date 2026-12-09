-- Prove2me | solution 1 for MetricMinTest.Supplement.theorem_E
-- status  : ACCEPTED   (prove)
-- author  : @pets
-- created : 2026-12-09T01:02:40.346867+00:00
-- url     : https://prove2.me/submissions/5859be9c-07dd-4647-bca6-ff99e15fb6e5

import Definitions.hex_dc.hex_a7.Def_MetricMinTest_IsPseudometric
import Definitions.hex_04.hex_d1.Def_MetricMinTest_dm
import Definitions.hex_bc.hex_1c.Def_MetricMinTest_infoWorkload
import Definitions.hex_94.hex_cf.Def_MetricMinTest_certWorkload
import Definitions.hex_9d.hex_36.Def_MetricMinTest_Bstar
import Definitions.hex_f2.hex_9d.Def_MetricMinTest_Supplement_mixedWorkload
import Definitions.hex_9e.hex_de.Def_MetricMinTest_Supplement_singleCoverInf
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic
import Mathlib.Data.List.Sort
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.BigOperators
import Definitions.hex_33.hex_5d.Def_MetricMinTest_Supplement_IsBallCover
import Definitions.hex_e4.hex_fa.Def_MetricMinTest_Supplement_ballCoverCost
import Mathlib.Logic.Equiv.Sum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Theorems.hex_5b.hex_c0.Thm_MetricMinTest_theorem_4_2
import Mathlib.Logic.Equiv.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.Floor.Semiring
import Theorems.hex_d8.hex_8c.Thm_MetricMinTest_Supplement_theorem_7_3


/- CoverCompact -/
section
open Set
open scoped BigOperators
namespace MetricMinTest.Supplement
theorem compact_cover_minimum_rows {ι κ : Type} [Fintype ι] (a : κ → ι → ℝ)
    (w0 : ι → ℝ) (h0 : ∀ j, 0≤w0 j) (hf : ∀ i, 1≤∑ j,w0 j*a i j) :
    ∃ w : ι → ℝ, (∀ j, 0≤w j) ∧ (∀ i, 1≤∑ j,w j*a i j) ∧
      ∑ j,w j = sInf {y : ℝ | ∃ u : ι → ℝ, (∀ j, 0≤u j) ∧ (∑ j,u j)=y ∧
        ∀ i, 1≤∑ j,u j*a i j} := by
  classical
  let X := ι → ℝ
  let cost (w : X) := ∑ j,w j
  let feasible (w : X) : Prop := (∀ j, 0≤w j) ∧ ∀ i, 1≤∑ j,w j*a i j
  let F : Set X := {w | feasible w}
  let K : Set X := Icc (fun _ => 0) (fun _ => cost w0) ∩ F
  have B (w : X) (hw : ∀ j, 0≤w j) (j : ι) : w j ≤ cost w :=
    Finset.single_le_sum (fun k _ => hw k) (Finset.mem_univ j)
  have K0 : w0 ∈ K := ⟨⟨h0,B w0 h0⟩,h0,hf⟩
  have closedF : IsClosed F := by
    have E : F = (⋂ j : ι, {w : X | 0 ≤ w j}) ∩ (⋂ i : κ, {w : X | 1 ≤ ∑ j,w j*a i j}) := by
      ext w
      simp [F,feasible]
    rw [E]
    refine (isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)).inter
      (isClosed_iInter fun i => isClosed_le continuous_const ?_)
    exact continuous_finset_sum _ fun j _ => (continuous_apply j).mul continuous_const
  have compactK : IsCompact K := isCompact_Icc.inter_right closedF
  have C : Continuous cost := continuous_finset_sum _ fun j _ => continuous_apply j
  obtain ⟨v,hv,hmin⟩ := compactK.exists_isMinOn ⟨w0,K0⟩ C.continuousOn
  have v0 : ∀ j, 0≤v j := hv.2.1
  have vf : ∀ i, 1≤∑ j,v j*a i j := hv.2.2
  have LB (w : X) (hw : feasible w) : cost v ≤ cost w := by
    by_cases H : cost w ≤ cost w0
    · exact hmin ⟨⟨hw.1,fun j => (B w hw.1 j).trans H⟩,hw⟩
    · exact (hmin K0).trans (le_of_not_ge H)
  let A : Set ℝ := {y | ∃ u : X, (∀ j, 0≤u j) ∧ cost u=y ∧ ∀ i, 1≤∑ j,u j*a i j}
  have vA : cost v ∈ A := ⟨v,v0,rfl,vf⟩
  have bdd : BddBelow A := ⟨cost v, by
    rintro y ⟨u,hu,rfl,hfu⟩
    exact LB u ⟨hu,hfu⟩⟩
  refine ⟨v,v0,vf,?_⟩
  change cost v = sInf A
  exact le_antisymm (le_csInf ⟨_,vA⟩ (by rintro _ ⟨u,hu,rfl,hfu⟩; exact LB u ⟨hu,hfu⟩)) (csInf_le bdd vA)


end MetricMinTest.Supplement

end

/- CoverSteps -/
section
namespace CoverSteps
noncomputable def increments (a : ℝ) : List ℝ → List (ℝ × ℝ)
  | [] => []
  | b :: bs => (b,b-a) :: increments b bs
noncomputable def covered (t : ℝ) : List (ℝ × ℝ) → ℝ
  | [] => 0
  | q :: qs => (if q.1 ≤ t then q.2 else 0) + covered t qs
noncomputable def cost : List (ℝ × ℝ) → ℝ
  | [] => 0
  | q :: qs => q.2 / q.1 + cost qs

theorem increments_nonneg (a : ℝ) (l : List ℝ) (hs : l.Pairwise (· < ·))
    (ha : ∀ b ∈ l, a ≤ b) :
    ∀ q ∈ increments a l, 0 ≤ q.2 := by
  induction l generalizing a with
  | nil => simp [increments]
  | cons b bs ih =>
    rw [List.pairwise_cons] at hs
    intro q hq
    simp only [increments, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact sub_nonneg.mpr (ha b (by simp))
    · exact ih b hs.2 (fun t ht => (hs.1 t ht).le) q hq

theorem covered_before (a t : ℝ) (l : List ℝ) (ht : ∀ b ∈ l, t < b) :
    covered t (increments a l) = 0 := by
  induction l generalizing a with
  | nil => rfl
  | cons b bs ih =>
    have hbt : ¬ b ≤ t := not_le_of_gt (ht b (by simp))
    simp [increments, covered, hbt, ih b (fun c hc => ht c (by simp [hc]))]

theorem covered_exact (a t : ℝ) (l : List ℝ) (hs : l.Pairwise (· < ·))
    (ht : t ∈ l) : covered t (increments a l) = t-a := by
  induction l generalizing a with
  | nil => simp at ht
  | cons b bs ih =>
    rw [List.pairwise_cons] at hs
    rcases List.mem_cons.mp ht with rfl | ht
    · simp [increments, covered, covered_before t t bs (hs.1)]
    · have hbt := (hs.1 t ht).le
      simp only [increments, covered, hbt, if_true, ih b hs.2 ht]
      ring

theorem cost_tail (a G : ℝ) (l : List ℝ) (ha : 0 < a) (haG : a ≤ G)
    (hs : l.Pairwise (· < ·)) (hab : ∀ b ∈ l, a ≤ b)
    (hG : ∀ b ∈ l, b ≤ G) :
    cost (increments a l) ≤ Real.log G - Real.log a := by
  induction l generalizing a with
  | nil =>
    simp only [increments, cost]
    exact sub_nonneg.mpr (Real.log_le_log ha haG)
  | cons b bs ih =>
    rw [List.pairwise_cons] at hs
    have hbp : 0 < b := ha.trans_le (hab b (by simp))
    have hbG := hG b (by simp)
    have htail := ih b hbp hbG hs.2 (fun c hc => (hs.1 c hc).le)
      (fun c hc => hG c (by simp [hc]))
    have hstep := Real.log_le_sub_one_of_pos (div_pos ha hbp)
    rw [Real.log_div ha.ne' hbp.ne'] at hstep
    simp only [increments, cost, sub_div, div_self hbp.ne']
    linarith

theorem cost_first (b G : ℝ) (bs : List ℝ) (hb : 0 < b)
    (hs : (b :: bs).Pairwise (· < ·)) (hG : ∀ c ∈ b :: bs, c ≤ G) :
    cost (increments 0 (b :: bs)) ≤ 1 + Real.log G - Real.log b := by
  rw [List.pairwise_cons] at hs
  have hh := cost_tail b G bs hb (hG b (by simp)) hs.2 (fun c hc => (hs.1 c hc).le)
    (fun c hc => hG c (by simp [hc]))
  simp only [increments, cost, sub_zero, div_self hb.ne']
  linarith
end CoverSteps

end

/- CoverDiscrete -/
section
open scoped BigOperators
namespace CoverSteps
noncomputable def eval (f : ℝ → ℝ) : List (ℝ × ℝ) → ℝ
  | [] => 0
  | q :: qs => q.2 * f q.1 + eval f qs

theorem eval_congr {f g : ℝ → ℝ} (l : List (ℝ × ℝ))
    (h : ∀ q ∈ l, f q.1 = g q.1) : eval f l = eval g l := by
  induction l with
  | nil => rfl
  | cons q qs ih =>
    simp [eval, h q (by simp), ih (fun r hr => h r (List.mem_cons_of_mem q hr))]

theorem eval_mono (l : List (ℝ × ℝ)) {f g : ℝ → ℝ}
    (h0 : ∀ q ∈ l, 0 ≤ q.2) (h : ∀ q ∈ l, f q.1 ≤ g q.1) :
    eval f l ≤ eval g l := by
  induction l with
  | nil => exact le_rfl
  | cons q qs ih =>
    exact add_le_add (mul_le_mul_of_nonneg_left (h q (by simp)) (h0 q (by simp)))
      (ih (fun r hr => h0 r (List.mem_cons_of_mem q hr))
        (fun r hr => h r (List.mem_cons_of_mem q hr)))

theorem eval_nonneg (l : List (ℝ × ℝ)) {f : ℝ → ℝ}
    (h0 : ∀ q ∈ l, 0 ≤ q.2) (hf : ∀ q ∈ l, 0 ≤ f q.1) : 0 ≤ eval f l := by
  induction l with
  | nil => exact le_rfl
  | cons q qs ih =>
    exact add_nonneg (mul_nonneg (h0 q (by simp)) (hf q (by simp)))
      (ih (fun r hr => h0 r (List.mem_cons_of_mem q hr))
        (fun r hr => hf r (List.mem_cons_of_mem q hr)))

theorem eval_covered (t : ℝ) (l : List (ℝ × ℝ)) :
    eval (fun a => if a ≤ t then 1 else 0) l = covered t l := by
  induction l with
  | nil => rfl
  | cons q qs ih =>
    simp only [eval, covered, ih]
    split <;> simp_all

theorem eval_cost (l : List (ℝ × ℝ)) :
    eval (fun a => a⁻¹) l = cost l := by
  induction l with
  | nil => rfl
  | cons q qs ih => simp [eval, cost, ih, div_eq_mul_inv]

theorem increment_mem {a : ℝ} {l : List ℝ} {q : ℝ × ℝ}
    (h : q ∈ increments a l) : q.1 ∈ l := by
  induction l generalizing a with
  | nil => simp [increments] at h
  | cons b bs ih =>
    simp only [increments, List.mem_cons] at h
    rcases h with rfl | h
    · simp
    · exact List.mem_cons_of_mem _ (ih h)

noncomputable def aggregate {ι : Type} [DecidableEq ι] (choose : ℝ → ι)
    (l : List (ℝ × ℝ)) (i : ι) : ℝ := eval (fun x => if choose x = i then 1 else 0) l

theorem sum_aggregate {ι : Type} [DecidableEq ι] [Fintype ι] (choose : ℝ → ι)
    (l : List (ℝ × ℝ)) (v : ι → ℝ) :
    ∑ i, aggregate choose l i * v i = eval (v ∘ choose) l := by
  induction l with
  | nil => simp [aggregate,eval]
  | cons q qs ih =>
    simp only [aggregate,eval, add_mul,Finset.sum_add_distrib, Function.comp_apply] at *
    rw [ih]
    simp only [mul_assoc, ← Finset.mul_sum]
    congr 1
    simp [ite_mul, Finset.sum_ite_eq']

/-- For a centre, allocate one increment to a representative at each distinct
squared gap above the cutoff. The normalized price grows only logarithmically. -/
theorem one_center {ι : Type} [Fintype ι] [DecidableEq ι] (a : ι → ℝ)
    {b G : ℝ} (hb : 0 < b) (hG : ∀ i, a i ≤ G) (hsrc : ∃ i, b ≤ a i) :
    ∃ v : ι → ℝ, (∀ i, 0 ≤ v i) ∧ (∀ i, a i < b → v i = 0) ∧
    (∀ i, b ≤ a i → ∑ k, v k * (if a k ≤ a i then 1 else 0) = a i) ∧
    ∑ k, v k * (a k)⁻¹ ≤ 1 + Real.log G - Real.log b := by
  classical
  let S := (Finset.univ.filter (fun i => b ≤ a i)).image a
  let l := S.sort (· ≤ ·)
  have hl (x : ℝ) : x ∈ l ↔ ∃ i, b ≤ a i ∧ a i = x := by simp [l,S]
  have hls : l.Pairwise (· < ·) := (Finset.sortedLT_sort S).pairwise
  have hn : l ≠ [] := by
    obtain ⟨i,hi⟩ := hsrc
    have := (hl (a i)).2 ⟨i,hi,rfl⟩
    exact fun e => by simp [e] at this
  let choose (x : ℝ) : ι := if h : x ∈ l then Classical.choose ((hl x).1 h)
    else Classical.choose hsrc
  have hc {x : ℝ} (h : x ∈ l) : b ≤ a (choose x) ∧ a (choose x) = x := by
    dsimp [choose]
    rw [dif_pos h]
    exact Classical.choose_spec ((hl x).1 h)
  let L := increments 0 l
  have h0 : ∀ q ∈ L, 0 ≤ q.2 :=
    increments_nonneg 0 l hls (fun x hx => hb.le.trans (by
      obtain ⟨i,hi,rfl⟩ := (hl x).1 hx
      exact hi))
  have hk (q : ℝ × ℝ) (hq : q ∈ L) := hc (increment_mem hq)
  refine ⟨aggregate choose L, fun i => eval_nonneg L h0 (fun q hq => by split <;> norm_num),
    ?_,?_,?_⟩
  · intro i hi
    have E : aggregate choose L i = eval (fun _ => 0) L := by
      apply eval_congr
      intro q hq
      have hh := (hk q hq).1
      have H : choose q.1 ≠ i := fun e => (not_le_of_gt hi) (e ▸ hh)
      simp [H]
    rw [E]
    generalize L = ll
    induction ll with
    | nil => rfl
    | cons q qs ih => simp [eval, ih]
  · intro i hi
    rw [sum_aggregate]
    calc
      _ = eval (fun x => if x ≤ a i then 1 else 0) L := by
        apply eval_congr
        intro q hq
        simp [(hk q hq).2]
      _ = a i := by
        rw [eval_covered]
        simpa [L] using covered_exact 0 (a i) l hls ((hl (a i)).2 ⟨i,hi,rfl⟩)
  · rw [sum_aggregate]
    calc
      _ = cost L := by
        rw [← eval_cost]
        apply eval_congr
        intro q hq
        simp [(hk q hq).2]
      _ ≤ 1 + Real.log G - Real.log b := by
        generalize he : l = ll
        cases ll with
        | nil => exact (hn he).elim
        | cons x xs =>
          have hx : x ∈ l := by simp [he]
          obtain ⟨i,hi,hei⟩ := (hl x).1 hx
          have hbx : b ≤ x := hei ▸ hi
          have hG' (y : ℝ) (hy : y ∈ x :: xs) : y ≤ G := by
            obtain ⟨j,_,rfl⟩ := (hl y).1 (he ▸ hy)
            exact hG j
          have H := cost_first x G xs (hb.trans_le hbx) (he ▸ hls) hG'
          change cost (increments 0 l) ≤ _
          rw [he]
          exact H.trans (sub_le_sub_left (Real.log_le_log hb hbx) _)

end CoverSteps

end

/- CoverConversion -/
section
open scoped BigOperators
namespace MetricMinTest.Supplement
noncomputable def gap {ι : Type} (d : ι → ι → ℝ) (γ : ℝ) (j i : ι) :=
  (max (γ - d j i) 0)^2

theorem info_attains {ι : Type} [Fintype ι] (d : ι → ι → ℝ) (γ : ℝ)
    (hγ : 0 < γ) (hd : IsPseudometric d) :
    ∃ w : ι → ℝ, (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = infoWorkload d γ ∧
      ∀ i, 1 ≤ ∑ j, w j * gap d γ j i := by
  classical
  have H (i : ι) : 1 ≤ ∑ j, (γ^2)⁻¹ * gap d γ j i := by
    have X : (γ^2)⁻¹ * gap d γ i i = 1 := by
      simp [gap,hd.1,hγ.le,hγ.ne']
    rw [← X]
    exact Finset.single_le_sum (f := fun j => (γ^2)⁻¹ * gap d γ j i)
      (fun j _ => by unfold gap; positivity) (Finset.mem_univ _)
  have E (w : ι → ℝ) (i : ι) :
      ∑ j,w j * gap d γ j i = ∑ j, w j*(max (γ-d i j) 0)^2 := by
    simp only [gap]
    exact Finset.sum_congr rfl fun j _ => by rw [hd.2.1 j i]
  obtain ⟨w, hw, hf, he⟩ := compact_cover_minimum_rows (fun i j => gap d γ j i)
    (fun _ => (γ^2)⁻¹) (fun _ => by positivity) H
  refine ⟨w,hw,?_,hf⟩
  rw [he]
  unfold infoWorkload
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq,E]

theorem gap_le_gamma_sq {ι : Type} {d : ι → ι → ℝ} (hd : IsPseudometric d)
    {γ : ℝ} (hγ : 0 ≤ γ) (i j : ι) : gap d γ i j ≤ γ^2 := by
  have hn := hd.2.2 i j i
  rw [hd.1 i,hd.2.1 j i] at hn
  unfold gap
  have H : max (γ - d i j) 0 ≤ γ := max_le (by linarith) hγ
  exact pow_le_pow_left₀ (le_max_right _ _) H _

theorem cert_cost_bddBelow {ι : Type} [Fintype ι] (d : ι → ι → ℝ) (γ : ℝ) :
    BddBelow {C : ℝ | ∃ y : ι × ι → ℝ, (∀ p, 0 ≤ y p) ∧
    (∑ p ∈ Finset.univ.filter (fun p : ι × ι => d p.1 p.2 < γ),
      y p * ((γ - d p.1 p.2) ^ 2)⁻¹) = C ∧
    ∀ i, 1 ≤ ∑ p ∈ Finset.univ.filter (fun p : ι × ι =>
      d p.1 p.2 < γ ∧ d i p.1 ≤ d p.1 p.2), y p} := by
  classical
  refine ⟨0, ?_⟩
  rintro C ⟨y,hy,rfl,_⟩
  exact Finset.sum_nonneg fun p _ => mul_nonneg (hy p) (by positivity)

theorem cert_le_candidate {ι : Type} [Fintype ι] {d : ι → ι → ℝ} {γ : ℝ}
    (y : ι × ι → ℝ) (hy : ∀ p, 0 ≤ y p)
    (hc : ∀ i, 1 ≤ ∑ p ∈ Finset.univ.filter (fun p : ι × ι =>
      d p.1 p.2 < γ ∧ d i p.1 ≤ d p.1 p.2), y p) :
    certWorkload d γ ≤ ∑ p ∈ Finset.univ.filter (fun p : ι × ι => d p.1 p.2 < γ),
      y p * ((γ - d p.1 p.2) ^ 2)⁻¹ := by
  classical
  exact csInf_le (cert_cost_bddBelow d γ) ⟨y,hy,rfl,hc⟩

theorem cutoff_retains {ι : Type} [Fintype ι] (w a : ι → ℝ) {H b : ℝ}
    (hw : ∀ j, 0 ≤ w j) (hH : ∑ j, w j = H) (hba : b*H = 1/2)
    (hf : 1 ≤ ∑ j, w j * a j) :
    1 ≤ ∑ j, if b ≤ a j then 2 * w j * a j else 0 := by
  classical
  have hb (j : ι) : w j * a j ≤
      (if b ≤ a j then 2*w j*a j else 0)/2 + w j*b := by
    by_cases h : b ≤ a j
    · have hp : 0 ≤ w j*b := by
        by_cases H0 : 0 ≤ b
        · exact mul_nonneg (hw j) H0
        · have hs : 0 ≤ H := hH ▸ Finset.sum_nonneg fun k _ => hw k
          have hd : b*H ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge H0) hs
          linarith
      simp only [h,if_true]
      linarith
    · have hd := mul_le_mul_of_nonneg_left (le_of_not_ge h) (hw j)
      simpa [h] using hd
  have Hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hb j)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div, hH, mul_comm H b, hba] at Hs
  linarith

theorem log_conversion {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (hd : IsPseudometric d) {γ : ℝ} (hγ : 0 < γ) :
    certWorkload d γ ≤
      (2 + 2 * Real.log (2 * γ^2 * infoWorkload d γ)) * infoWorkload d γ := by
  classical
  let H := infoWorkload d γ
  let G := γ^2
  obtain ⟨w, hw, hs, hf⟩ := info_attains d γ hγ hd
  have hG : 0 < G := by dsimp [G]; positivity
  have hsq (j i : ι) : gap d γ j i ≤ G := gap_le_gamma_sq hd hγ.le j i
  have Ho : 1 ≤ G*H := by
    calc
      1 ≤ ∑ j, w j*gap d γ j (Classical.arbitrary ι) := hf _
      _ ≤ ∑ j, w j*G := Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hsq j _) (hw j)
      _ = G*H := by rw [← Finset.sum_mul,hs,mul_comm]
  have hHp : 0 < H := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos hG.le h
    linarith
  let b := (2*H)⁻¹
  have hb : 0 < b := by dsimp [b]; positivity
  have hbG : b ≤ G := by
    apply (inv_le_iff_one_le_mul₀ (show 0 < 2*H by positivity)).2
    nlinarith
  have hbH : b*H = 1/2 := by
    dsimp [b]
    field_simp [hHp.ne']
  have diag (j : ι) : gap d γ j j = G := by simp [gap,G,hd.1,hγ.le]
  choose v hv hv0 hvc hcost using fun j : ι =>
    CoverSteps.one_center (gap d γ j) hb (hsq j) ⟨j,by rw [diag]; exact hbG⟩
  let y (p : ι × ι) := 2*w p.1*v p.1 p.2
  have gap_cost (j k : ι) (h : d j k < γ) :
      gap d γ j k = (γ-d j k)^2 := by simp [gap, (sub_pos.mpr h).le]
  have zero_out (j k : ι) (h : ¬ d j k < γ) : v j k = 0 := by
    apply hv0
    simpa [gap,max_eq_right (sub_nonpos.mpr (le_of_not_gt h))] using hb
  have visible (i j k : ι) (hk : d j k < γ) :
      d i j ≤ d j k ↔ gap d γ j k ≤ gap d γ j i := by
    rw [gap_cost j k hk]
    by_cases hi : d j i < γ
    · rw [gap_cost j i hi, hd.2.1 i j]
      constructor
      · intro hh
        exact pow_le_pow_left₀ (sub_pos.mpr hk).le (by linarith) _
      · intro hh
        by_contra! h
        have K := pow_lt_pow_left₀ (show γ - d j i < γ - d j k by linarith)
          (sub_pos.mpr hi).le (by decide : 2 ≠ 0)
        exact (not_lt_of_ge hh) K
    · simp [gap,max_eq_right (sub_nonpos.mpr (le_of_not_gt hi))]
      constructor
      · intro hh
        rw [hd.2.1 i j] at hh
        exact (hi (hh.trans_lt hk)).elim
      · intro hh
        have pp : 0 < (γ - d j k)^2 := pow_pos (sub_pos.mpr hk) _
        exact ((sub_pos.mpr hk).ne' hh).elim
  have cover (i : ι) : 1 ≤ ∑ p ∈ Finset.univ.filter (fun p : ι × ι =>
        d p.1 p.2 < γ ∧ d i p.1 ≤ d p.1 p.2), y p := by
    rw [Finset.sum_filter,Fintype.sum_prod_type]
    have eq (j : ι) : (∑ k, if d j k < γ ∧ d i j ≤ d j k then y (j,k) else 0) =
        2*w j*(∑ k, v j k * (if gap d γ j k ≤ gap d γ j i then 1 else 0)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : d j k < γ
      · by_cases hi : d i j ≤ d j k <;> simp [y,hk,hi, ←visible i j k hk]
      · simp [y,hk,zero_out j k hk]
    simp_rw [eq]
    refine (cutoff_retains w (fun j => gap d γ j i) hw hs hbH (hf i)).trans ?_
    apply Finset.sum_le_sum
    intro j _
    by_cases hi : b ≤ gap d γ j i
    · rw [if_pos hi,hvc j i hi]
    · rw [if_neg hi]
      exact mul_nonneg (mul_nonneg (by norm_num) (hw j)) (Finset.sum_nonneg (fun k _ =>
        mul_nonneg (hv j k) (by split <;> norm_num)))
  have eqcost :
      (∑ p ∈ Finset.univ.filter (fun p : ι × ι => d p.1 p.2 < γ),
        y p * ((γ-d p.1 p.2)^2)⁻¹) =
      ∑ j, (2*w j) * ∑ k, v j k*(gap d γ j k)⁻¹ := by
    rw [Finset.sum_filter,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : d j k < γ
    · simp [hk,y,gap_cost j k hk,mul_assoc]
    · simp [hk,zero_out j k hk]
  calc
    certWorkload d γ ≤ _ := cert_le_candidate y (fun p => mul_nonneg (mul_nonneg (by norm_num) (hw p.1)) (hv p.1 p.2)) cover
    _ = _ := eqcost
    _ ≤ ∑ j, 2*w j*(1+Real.log G-Real.log b) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hcost j) (mul_nonneg (by norm_num) (hw j))
    _ = (2+2*Real.log (2*γ^2*infoWorkload d γ))*infoWorkload d γ := by
      rw [show (∑ j, 2*w j*(1+Real.log G-Real.log b)) =
        2*(∑ j,w j)*(1+Real.log G-Real.log b) by rw [← Finset.sum_mul, ← Finset.mul_sum],hs]
      have hB : 0 < 2*H := by positivity
      have eqarg : 2*γ^2*infoWorkload d γ = G*(2*H) := by dsimp [G,H]; ring
      rw [eqarg, Real.log_mul hG.ne' hB.ne']
      simp only [b, Real.log_inv]
      ring
end MetricMinTest.Supplement

end

/- CoverAttained -/
section
open Set
open scoped BigOperators
namespace MetricMinTest.Supplement
noncomputable def coverCoeff {ι : Type} (d : ι → ι → ℝ) (γ : ℝ) (i : ι) (q : ι × ι) : ℝ :=
  if d q.1 q.2 < γ ∧ d i q.1 ≤ d q.1 q.2 then (γ - d q.1 q.2)^2 else 0
noncomputable def coverMass {ι : Type} (d : ι → ι → ℝ) (γ : ℝ) (z : ι × ι → ℝ) (q : ι × ι) : ℝ :=
  if d q.1 q.2 < γ then z q * (γ - d q.1 q.2)^2 else 0
noncomputable def coverPrice {ι : Type} (d : ι → ι → ℝ) (γ : ℝ) (y : ι × ι → ℝ) (q : ι × ι) : ℝ :=
  if d q.1 q.2 < γ then y q * ((γ - d q.1 q.2)^2)⁻¹ else 0

theorem coverMass_rows {ι : Type} [Fintype ι] (d : ι → ι → ℝ) (γ : ℝ)
    (z : ι × ι → ℝ) (i : ι) :
    (∑ q, z q * coverCoeff d γ i q) =
      ∑ q ∈ Finset.univ.filter (fun q : ι × ι => d q.1 q.2 < γ ∧ d i q.1 ≤ d q.1 q.2),
        coverMass d γ z q := by
  classical
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro q _
  by_cases h : d q.1 q.2 < γ ∧ d i q.1 ≤ d q.1 q.2
  · simp [coverCoeff,coverMass,h,h.1]
  · simp [coverCoeff,h]

theorem coverPrice_rows {ι : Type} [Fintype ι] (d : ι → ι → ℝ) (γ : ℝ)
    (y : ι × ι → ℝ) (i : ι) :
    (∑ q, coverPrice d γ y q * coverCoeff d γ i q) =
      ∑ q ∈ Finset.univ.filter (fun q : ι × ι => d q.1 q.2 < γ ∧ d i q.1 ≤ d q.1 q.2),
        y q := by
  classical
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro q _
  by_cases h : d q.1 q.2 < γ ∧ d i q.1 ≤ d q.1 q.2
  · simp [coverCoeff,coverPrice,h,h.1,mul_assoc,(sub_pos.mpr h.1).ne']
  · simp [coverCoeff,h]

theorem cover_attains {ι : Type} [Fintype ι] (d : ι → ι → ℝ)
    (hd : IsPseudometric d) {γ : ℝ} (hγ : 0 < γ) :
    ∃ y : ι × ι → ℝ, IsBallCover d γ y ∧
      ballCoverCost d γ y = certWorkload d γ := by
  classical
  let z₀ (_ : ι × ι) := (γ^2)⁻¹
  have hf (i : ι) : 1 ≤ ∑ q, z₀ q * coverCoeff d γ i q := by
    have H : z₀ (i,i) * coverCoeff d γ i (i,i) = 1 := by
      simp [coverCoeff,z₀,hd.1,hγ,hγ.ne']
    rw [← H]
    exact Finset.single_le_sum (f := fun q => z₀ q * coverCoeff d γ i q)
      (fun q _ => by unfold coverCoeff z₀; split <;> positivity) (Finset.mem_univ _)
  obtain ⟨z,hz,hf,hm⟩ := compact_cover_minimum_rows (coverCoeff d γ) z₀
    (by intro; dsimp [z₀]; positivity) hf
  let y := coverMass d γ z
  have hy : IsBallCover d γ y := by
    refine ⟨?_,?_⟩
    · intro q
      unfold y coverMass
      split
      · exact mul_nonneg (hz q) (sq_nonneg _)
      · exact le_rfl
    · intro i
      rw [← coverMass_rows d γ z i]
      exact hf i
  have zcost (u : ι × ι → ℝ) (hu : ∀ q, 0 ≤ u q) :
      ballCoverCost d γ (coverMass d γ u) ≤ ∑ q,u q := by
    unfold ballCoverCost
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum ?_
    intro q _
    by_cases h : d q.1 q.2 < γ
    · simp [coverMass,h,mul_assoc,(sub_pos.mpr h).ne']
    · simpa [h] using hu q
  let A : Set ℝ := {v | ∃ u : ι × ι → ℝ, (∀ q, 0 ≤ u q) ∧ (∑ q,u q)=v ∧
        ∀ i, 1 ≤ ∑ q,u q * coverCoeff d γ i q}
  have zA : (∑ q,z q) ∈ A := ⟨z,hz,rfl,hf⟩
  have hB : BddBelow A := by
    refine ⟨0,?_⟩
    intro x hx
    obtain ⟨u,hu,rfl,_⟩ := hx
    exact Finset.sum_nonneg fun q _ => hu q
  have FLB : ∑ q,z q ≤ certWorkload d γ := by
    unfold certWorkload
    apply le_csInf
    · exact ⟨ballCoverCost d γ y, y,hy.1,rfl,hy.2⟩
    · rintro C ⟨u,hu,rfl,hcov⟩
      change ∑ q,z q ≤ ballCoverCost d γ u
      rw [show ballCoverCost d γ u = ∑ q, coverPrice d γ u q by
        unfold ballCoverCost coverPrice; exact Finset.sum_filter _ _]
      rw [hm]
      exact csInf_le hB ⟨coverPrice d γ u, (fun q => by
        unfold coverPrice
        split
        · exact mul_nonneg (hu q) (by positivity)
        · exact le_rfl),rfl,fun i => (coverPrice_rows d γ u i).symm ▸ hcov i⟩
  exact ⟨y,hy,le_antisymm ((zcost z hz).trans FLB) (cert_le_candidate y hy.1 hy.2)⟩

theorem information_le_certificate {ι : Type} [Fintype ι] (d : ι → ι → ℝ)
    (hd : IsPseudometric d) {γ : ℝ} (hγ : 0 < γ) :
    infoWorkload d γ ≤ certWorkload d γ := by
  classical
  obtain ⟨y,hy,he⟩ := cover_attains d hd hγ
  let w (j : ι) := ∑ k, coverPrice d γ y (j,k)
  have w0 (j : ι) : 0 ≤ w j := by
    apply Finset.sum_nonneg
    intro k _
    unfold coverPrice
    split
    · exact mul_nonneg (hy.1 _) (by positivity)
    · exact le_rfl
  have hcost : ∑ j,w j = certWorkload d γ := by
    rw [← he]
    unfold ballCoverCost
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    rfl
  have hrows (i : ι) : 1 ≤ ∑ j,w j*(max (γ-d i j) 0)^2 := by
    have H := hy.2 i
    rw [← coverPrice_rows d γ y i, Fintype.sum_prod_type] at H
    refine H.trans ?_
    apply Finset.sum_le_sum
    intro j _
    unfold w
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro k _
    apply mul_le_mul_of_nonneg_left
    · unfold coverCoeff
      split
      next h =>
        refine pow_le_pow_left₀ (sub_pos.mpr h.1).le ?_ _
        exact le_trans (by linarith [h.2]) (le_max_left _ _)
      · positivity
    · unfold coverPrice
      split
      · exact mul_nonneg (hy.1 _) (by positivity)
      · exact le_rfl
  unfold infoWorkload
  refine csInf_le ⟨0,?_⟩ ⟨w,w0,hcost,hrows⟩
  rintro a ⟨x,hx,rfl,_⟩
  exact Finset.sum_nonneg fun j _ => hx j
end MetricMinTest.Supplement

end

/- RegionalCosts -/
section
open Set
open scoped BigOperators
namespace MetricMinTest.Supplement
open Classical in
/-- The diagonal allocation is feasible, and any feasible allocation must
afford at least one centre. These are the workload inequalities used by the
cost calculation. -/
theorem regionWorkload_cost_conditions {ι : Type} [Fintype ι]
    (d : ι → ι → ℝ) (γ r : ℝ) (Z : Finset ι) (hZ : Z.Nonempty) (hη : r < γ)
    (hdiag : ∀ i, d i i = 0) (hnonneg : ∀ i j, 0 ≤ d i j) :
    0 < regionWorkload d γ Z r ∧ 1 ≤ regionWorkload d γ Z r * (γ-r)^2 ∧
      1 ≤ regionRatio d γ Z r := by
  let η := γ-r
  have he : 0 < η := sub_pos.mpr hη
  have hs : 0 < η^2 := by positivity
  let R : Set ℝ := {W : ℝ | ∃ w : ι → ℝ, (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = W ∧
    ∀ z ∈ Z, 1 ≤ ∑ j, w j * (max (η-d z j) 0)^2}
  let H := sInf R
  let v (j : ι) := if j ∈ Z then (η^2)⁻¹ else 0
  have hv (j) : 0 ≤ v j := by unfold v; split <;> positivity
  have hvs : ∑ j, v j = (Z.card : ℝ)*(η^2)⁻¹ := by
    unfold v
    rw [← Finset.sum_filter, Finset.filter_univ_mem, Finset.sum_const, nsmul_eq_mul]
  have hfeas : (Z.card : ℝ)*(η^2)⁻¹ ∈ R := by
    refine ⟨v,hv,hvs,fun z hz => ?_⟩
    have hterm : v z * (max (η-d z z) 0)^2 = 1 := by
      rw [hdiag, sub_zero, max_eq_left he.le]
      dsimp [v]
      rw [if_pos hz]
      exact inv_mul_cancel₀ hs.ne'
    rw [← hterm]
    exact Finset.single_le_sum (f := fun j => v j * (max (η-d z j) 0)^2)
      (fun j _ => mul_nonneg (hv j) (sq_nonneg _)) (Finset.mem_univ z)
  have hlo : ∀ W ∈ R, (η^2)⁻¹ ≤ W := by
    rintro W ⟨w,hw,hwW,hf⟩
    obtain ⟨z,hz⟩ := hZ
    have hsum : (∑ j, w j * (max (η-d z j) 0)^2) ≤ W*η^2 := by
      rw [← hwW, Finset.sum_mul]
      apply Finset.sum_le_sum
      intro j _
      apply mul_le_mul_of_nonneg_left _ (hw j)
      have hh : max (η-d z j) 0 ≤ η := max_le (by linarith [hnonneg z j]) he.le
      exact pow_le_pow_left₀ (le_max_right _ _) hh 2
    simpa only [one_div] using (div_le_iff₀ hs).mpr ((hf z hz).trans hsum)
  have Hmin : (η^2)⁻¹ ≤ H := le_csInf ⟨_,hfeas⟩ hlo
  have Hmax : H ≤ (Z.card : ℝ)*(η^2)⁻¹ := csInf_le ⟨_,hlo⟩ hfeas
  have Hpos : 0 < H := (inv_pos.mpr hs).trans_le Hmin
  change 0 < H ∧ 1 ≤ H*η^2 ∧ 1 ≤ (Z.card : ℝ)*(η^2)⁻¹/H
  refine ⟨Hpos,(div_le_iff₀ hs).mp (by simpa only [one_div] using Hmin), (le_div_iff₀ Hpos).mpr ?_⟩
  simpa only [one_mul] using Hmax


/-- The infimum of regional screening allocations is always attained at a
nonnegative feasible vector when the gap is positive. -/
theorem regionWorkload_attained {ι : Type} [Fintype ι] (d : ι → ι → ℝ) (γ r : ℝ)
    (Z : Finset ι) (hdiag : ∀ i, d i i = 0) (hη : r < γ) :
    ∃ w : ι → ℝ, (∀ j, 0 ≤ w j) ∧ (∑ j,w j) = regionWorkload d γ Z r ∧
      ∀ z ∈ Z, 1 ≤ ∑ j,w j*(max (γ-r-d z j) 0)^2 := by
  classical
  let η := γ-r
  have he : 0 < η := sub_pos.mpr hη
  let A (z : Z) (j : ι) := (max (η-d z.1 j) 0)^2
  let w₀ (_ : ι) := (η^2)⁻¹
  have hw (j) : 0 ≤ w₀ j := by unfold w₀; positivity
  have hfeas (z : Z) : 1 ≤ ∑ j, w₀ j * A z j := by
    have hz : w₀ z.1 * A z z.1 = 1 := by
      unfold w₀ A
      rw [hdiag, sub_zero, max_eq_left he.le, inv_mul_cancel₀ (pow_ne_zero _ he.ne')]
    rw [← hz]
    exact Finset.single_le_sum (f := fun j => w₀ j * A z j)
      (fun j _ => mul_nonneg (hw j) (sq_nonneg _)) (Finset.mem_univ _)
  obtain ⟨w,hw,hf,hm⟩ := compact_cover_minimum_rows A w₀ hw hfeas
  refine ⟨w,hw,?_,fun z hz => hf ⟨z,hz⟩⟩
  rw [hm]
  unfold regionWorkload
  congr 1
  ext W
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨v,h0,hs,h⟩
    exact ⟨v,h0,hs,fun z hz => h ⟨z,hz⟩⟩
  · rintro ⟨v,h0,hs,h⟩
    exact ⟨v,h0,hs,fun z => h z.1 z.2⟩

theorem pseudo_nonnegative {ι : Type} {d : ι → ι → ℝ} (hd : IsPseudometric d) (i j : ι) :
    0 ≤ d i j := by
  have H := hd.2.2 i j i
  rw [hd.1 i,hd.2.1 j i] at H
  linarith

theorem regionWorkload_radius_mono {ι : Type} [Fintype ι] (d : ι → ι → ℝ)
    (hd : IsPseudometric d) (γ : ℝ) (Z : Finset ι) {r s : ℝ} (hrs : r ≤ s) (hs : s < γ) :
    regionWorkload d γ Z r ≤ regionWorkload d γ Z s := by
  classical
  obtain ⟨w,hw,hws,hf⟩ := regionWorkload_attained d γ s Z hd.1 hs
  unfold regionWorkload
  refine csInf_le ⟨0,?_⟩ ⟨w,hw,hws,?_⟩
  · rintro B ⟨v,hv,rfl,_⟩; exact Finset.sum_nonneg fun j _ => hv j
  · intro z hz
    refine (hf z hz).trans (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hw j))
    refine pow_le_pow_left₀ (le_max_right _ _) ?_ _
    exact max_le_max (by linarith) le_rfl

theorem log_cost_mono {h₁ h₂ M₁ M₂ : ℝ} (h₁p : 0 < h₁) (h12 : h₁ ≤ h₂)
    (M12 : M₁ ≤ M₂) (h1M : h₁ ≤ M₁) (h2M : h₂ ≤ M₂) :
    h₁ * (1 + Real.log (M₁/h₁)) ≤ h₂ * (1 + Real.log (M₂/h₂)) := by
  have h₂p := h₁p.trans_le h12
  have M₁p := h₁p.trans_le h1M
  have M₂p := h₂p.trans_le h2M
  have P : 0 ≤ Real.log (M₂/h₂) := Real.log_nonneg ((one_le_div h₂p).2 h2M)
  calc
    _ ≤ h₁ * (1 + Real.log (M₂/h₁)) := by
      apply mul_le_mul_of_nonneg_left _ h₁p.le
      have H := Real.log_le_log (div_pos M₁p h₁p) ((div_le_div_iff_of_pos_right h₁p).2 M12)
      linarith
    _ ≤ _ := by
      have L := Real.log_le_sub_one_of_pos (div_pos h₂p h₁p)
      have I := mul_le_mul_of_nonneg_left L h₁p.le
      rw [mul_sub, mul_one, show h₁*(h₂/h₁)=h₂ by field_simp [h₁p.ne']] at I
      rw [Real.log_div h₂p.ne' h₁p.ne'] at I
      rw [Real.log_div M₂p.ne' h₂p.ne'] at P
      rw [Real.log_div M₂p.ne' h₁p.ne',Real.log_div M₂p.ne' h₂p.ne']
      have A := mul_nonneg (sub_nonneg.mpr h12) P
      nlinarith only [I,A]

theorem regionCost_ge_workload {ι : Type} [Fintype ι] (d : ι → ι → ℝ)
    (hd : IsPseudometric d) (γ : ℝ) (Z : Finset ι) (hZ : Z.Nonempty) {r : ℝ} (hr : r < γ) :
    0 < regionWorkload d γ Z r ∧ regionWorkload d γ Z r ≤ regionCost d γ Z r := by
  obtain ⟨hpos, _, hρ⟩ := regionWorkload_cost_conditions d γ r Z hZ hr hd.1 (pseudo_nonnegative hd)
  refine ⟨hpos,?_⟩
  unfold regionCost
  have H := mul_nonneg hpos.le (Real.log_nonneg hρ)
  nlinarith only [H]

theorem regionCost_radius_mono {ι : Type} [Fintype ι] (d : ι → ι → ℝ)
    (hd : IsPseudometric d) (γ : ℝ) (Z : Finset ι) (hZ : Z.Nonempty)
    {r s : ℝ} (hrs : r ≤ s) (hs : s < γ) :
    regionCost d γ Z r ≤ regionCost d γ Z s := by
  have hr := hrs.trans_lt hs
  have hp := regionWorkload_cost_conditions d γ r Z hZ hr hd.1 (pseudo_nonnegative hd)
  have hq := regionWorkload_cost_conditions d γ s Z hZ hs hd.1 (pseudo_nonnegative hd)
  unfold regionCost regionRatio
  refine log_cost_mono hp.1 (regionWorkload_radius_mono d hd γ Z hrs hs) ?_ ?_ ?_
  · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have hpow : (γ-s)^2 ≤ (γ-r)^2 :=
      pow_le_pow_left₀ (sub_pos.mpr hs).le (sub_le_sub_left hrs γ) _
    exact (inv_le_inv₀ (pow_pos (sub_pos.mpr hr) _) (pow_pos (sub_pos.mpr hs) _)).2 hpow
  · simpa only [one_mul] using (le_div_iff₀ hp.1).1 hp.2.2
  · simpa only [one_mul] using (le_div_iff₀ hq.1).1 hq.2.2

theorem singleton_region_workload {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → ι → ℝ)
    (hd : IsPseudometric d) (γ : ℝ) (i : ι) {r : ℝ} (hr : r < γ) :
    regionWorkload d γ {i} r = ((γ-r)^2)⁻¹ := by
  obtain ⟨hpos, hlo, hhi⟩ := regionWorkload_cost_conditions d γ r {i} (by simp) hr hd.1
    (pseudo_nonnegative hd)
  have H : 0 < (γ-r)^2 := pow_pos (sub_pos.mpr hr) _
  apply le_antisymm
  · have K : 1 ≤ ((γ-r)^2)⁻¹ / regionWorkload d γ {i} r := by simpa [regionRatio] using hhi
    simpa only [one_mul] using (le_div_iff₀ hpos).1 K
  · simpa only [one_div] using (div_le_iff₀ H).2 hlo

theorem singleton_region_cost {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → ι → ℝ)
    (hd : IsPseudometric d) (γ : ℝ) (i : ι) {r : ℝ} (hr : r < γ) :
    regionCost d γ {i} r = ((γ-r)^2)⁻¹ := by
  simp [regionCost,regionRatio,singleton_region_workload d hd γ i hr, (sub_pos.mpr hr).ne']

end MetricMinTest.Supplement

end

/- MixedBounds -/
section
open Set
open scoped BigOperators
namespace MetricMinTest.Supplement
abbrev RegionIndex (ι : Type) := Finset ι × (ι × ι)
def regionalEligible {ι : Type} (d : ι → ι → ℝ) (γ : ℝ) (q : RegionIndex ι) : Prop :=
  q.1.Nonempty ∧ d q.2.1 q.2.2 < γ
def regionalCovers {ι : Type} (d : ι → ι → ℝ) (γ : ℝ) (i : ι) (q : RegionIndex ι) : Prop :=
  q.1.Nonempty ∧ d q.2.1 q.2.2 < γ ∧ ∃ z ∈ q.1, d i z ≤ d q.2.1 q.2.2

theorem regionalCost_bddBelow {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (hd : IsPseudometric d) (γ : ℝ) :
    BddBelow {C : ℝ | ∃ y, IsRegionalCover d γ y ∧ regionalCoverCost d γ y = C} := by
  classical
  refine ⟨0,?_⟩
  rintro C ⟨y,hy,rfl⟩
  apply Finset.sum_nonneg
  intro q hq
  have H := (Finset.mem_filter.1 hq).2
  obtain ⟨hpos,hcost⟩ := regionCost_ge_workload d hd γ q.1 H.1 H.2
  exact mul_nonneg (hy.1 q) (hpos.le.trans hcost)

theorem mixed_le_cost {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → ι → ℝ)
    (hd : IsPseudometric d) (γ : ℝ) (y : RegionIndex ι → ℝ) (hy : IsRegionalCover d γ y) :
    mixedWorkload d γ ≤ regionalCoverCost d γ y :=
  csInf_le (regionalCost_bddBelow d hd γ) ⟨y,hy,rfl⟩

theorem snap_cover_radius {ι : Type} [Fintype ι] [Nonempty ι]
    (d : ι → ι → ℝ) {Z : Finset ι} {r : ℝ} (h : IsRCover d Z r) :
    ∃ i j, d i j ≤ r ∧ IsRCover d Z (d i j) := by
  classical
  choose z hz hc using h.2
  let l : Finset ι := Finset.univ
  have hl : l.Nonempty := Finset.univ_nonempty
  let a (i : ι) := d i (z i)
  obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_sup' hl a
  refine ⟨i,z i,hc i, h.1, fun k => ⟨z k,hz k, ?_⟩⟩
  change a k ≤ a i
  rw [← he]
  exact Finset.le_sup' _ (Finset.mem_univ _)

theorem use_one_region {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (γ : ℝ) (Z : Finset ι) (i j : ι)
    (hr : d i j < γ) (h : IsRCover d Z (d i j)) :
    ∃ y, IsRegionalCover d γ y ∧ regionalCoverCost d γ y = regionCost d γ Z (d i j) := by
  classical
  let q : RegionIndex ι := (Z,i,j)
  let y (p : RegionIndex ι) : ℝ := if p=q then 1 else 0
  refine ⟨y,⟨fun p => by simp [y]; split <;> norm_num,?_⟩,?_⟩
  · intro k
    rw [Finset.sum_eq_single q]
    · simp [y]
    · intro p _ hp
      simp [y,hp]
    · intro hn
      simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hn
      exact (hn ⟨h.1,hr,h.2 k⟩).elim
  · unfold regionalCoverCost
    rw [Finset.sum_eq_single q]
    · simp [y,q]
    · intro p _ hp; simp [y,hp]
    · intro hn
      simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hn
      exact (hn ⟨h.1,hr⟩).elim

theorem mixed_le_single_cover {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (hd : IsPseudometric d) {γ : ℝ} (hγ : 0 < γ) :
    mixedWorkload d γ ≤ singleCoverInf d γ 1 := by
  classical
  unfold singleCoverInf
  apply le_csInf
  · let Z : Finset ι := Finset.univ
    have HZ : IsRCover d Z 0 := ⟨Finset.univ_nonempty,fun i => ⟨i,Finset.mem_univ _, by rw [hd.1]⟩⟩
    exact ⟨regionCost d γ Z 0,Z,0,le_rfl,hγ,HZ,rfl⟩
  · rintro C ⟨Z,r,hr,hγr,hrcov,rfl⟩
    obtain ⟨i,j,hij,H⟩ := snap_cover_radius d hrcov
    obtain ⟨y,hy,he⟩ := use_one_region d γ Z i j (hij.trans_lt hγr) H
    exact ((mixed_le_cost d hd γ y hy).trans_eq he).trans
      (regionCost_radius_mono d hd γ Z H.1 hij hγr)

theorem ball_cover_regional {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (hd : IsPseudometric d) (γ : ℝ)
    (y : ι × ι → ℝ) (hy : IsBallCover d γ y) :
    ∃ Y, IsRegionalCover d γ Y ∧ regionalCoverCost d γ Y = ballCoverCost d γ y := by
  classical
  let Y (q : RegionIndex ι) := if q.1 = {q.2.1} then y q.2 else 0
  refine ⟨Y,⟨?_,?_⟩,?_⟩
  · intro q; unfold Y; split <;> first | exact hy.1 _ | exact le_rfl
  · intro i
    rw [Finset.sum_filter,Fintype.sum_prod_type,Finset.sum_comm]
    have E (p : ι × ι) :
        (∑ Z : Finset ι, if Z.Nonempty ∧ d p.1 p.2 < γ ∧ ∃ z ∈ Z, d i z ≤ d p.1 p.2
          then Y (Z,p) else 0) = if d p.1 p.2 < γ ∧ d i p.1 ≤ d p.1 p.2 then y p else 0 := by
      rw [Finset.sum_eq_single ({p.1} : Finset ι)]
      · simp [Y]
      · intro Z _ h; simp [Y,h]
      · simp
    rw [show (∑ p : ι × ι, ∑ Z : Finset ι, if Z.Nonempty ∧ d p.1 p.2 < γ ∧ ∃ z ∈ Z, d i z ≤ d p.1 p.2
          then Y (Z,p) else 0) = ∑ p, if d p.1 p.2 < γ ∧ d i p.1 ≤ d p.1 p.2 then y p else 0
      by exact Finset.sum_congr rfl fun p _ => E p,← Finset.sum_filter]
    exact hy.2 i
  · unfold regionalCoverCost ballCoverCost
    rw [Finset.sum_filter,Finset.sum_filter,Fintype.sum_prod_type,Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.sum_eq_single ({p.1} : Finset ι)]
    · by_cases hp : d p.1 p.2 < γ
      · simp [Y,hp,singleton_region_cost d hd γ p.1 hp]
      · simp [Y,hp]
    · intro Z _ h; simp [Y,h]
    · simp

theorem mixed_le_ball_cost {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (hd : IsPseudometric d) {γ : ℝ} (hγ : 0 < γ) :
    mixedWorkload d γ ≤ certWorkload d γ := by
  obtain ⟨y,hy,hC⟩ := cover_attains d hd hγ
  obtain ⟨Y,hY,he⟩ := ball_cover_regional d hd γ y hy
  exact ((mixed_le_cost d hd γ Y hY).trans_eq he).trans_eq hC

end MetricMinTest.Supplement

end

/- MixedLower -/
section
open Set
open scoped BigOperators
namespace MetricMinTest.Supplement
theorem regional_cover_to_information {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (hd : IsPseudometric d) (γ : ℝ)
    (y : RegionIndex ι → ℝ) (hy : IsRegionalCover d γ y) :
    ∃ w : ι → ℝ, (∀ j, 0 ≤ w j) ∧ (∀ i, 1 ≤ ∑ j,w j*(max (γ-d i j) 0)^2) ∧
      ∑ j,w j ≤ regionalCoverCost d γ y := by
  classical
  have K (q : RegionIndex ι) :
      ∃ v : ι → ℝ, (∀ j, 0 ≤ v j) ∧
      ∑ j,v j ≤ (if regionalEligible d γ q then regionCost d γ q.1 (d q.2.1 q.2.2) else 0) ∧
      ∀ i, regionalCovers d γ i q → 1 ≤ ∑ j,v j*(max (γ-d i j) 0)^2 := by
    by_cases hq : regionalEligible d γ q
    · obtain ⟨v,h0,hv,hrows⟩ := regionWorkload_attained d γ (d q.2.1 q.2.2) q.1 hd.1 hq.2
      have K' := regionCost_ge_workload d hd γ q.1 hq.1 hq.2
      refine ⟨v,h0,by rw [if_pos hq,hv]; exact K'.2,?_⟩
      intro i hi
      obtain ⟨_,_,z,hz,hiz⟩ := hi
      refine (hrows z hz).trans (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (h0 j))
      refine pow_le_pow_left₀ (le_max_right _ _) (max_le_max ?_ le_rfl) _
      have H := hd.2.2 i z j
      linarith
    · refine ⟨fun _ => 0,fun _ => le_rfl,by simp [hq],?_⟩
      intro i hi
      exact False.elim (hq ⟨hi.1,hi.2.1⟩)
  choose v hv hcost hcover using K
  let w (j : ι) : ℝ := ∑ q : RegionIndex ι, y q * v q j
  refine ⟨w,fun j => Finset.sum_nonneg fun q _ => mul_nonneg (hy.1 q) (hv q j),?_,?_⟩
  · intro i
    have H := hy.2 i
    rw [Finset.sum_filter] at H
    refine H.trans ?_
    simp only [w,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro q _
    rw [show (∑ j, y q * v q j * (max (γ-d i j) 0)^2) =
       y q*(∑ j,v q j*(max (γ-d i j) 0)^2) by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring]
    by_cases hq : q.1.Nonempty ∧ d q.2.1 q.2.2 < γ ∧ ∃ z ∈ q.1, d i z ≤ d q.2.1 q.2.2
    · rw [if_pos hq]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hcover q i hq) (hy.1 q)
    · rw [if_neg hq]
      exact mul_nonneg (hy.1 q) (Finset.sum_nonneg fun j _ => mul_nonneg (hv q j) (sq_nonneg _))
  · unfold w regionalCoverCost
    rw [Finset.sum_comm,Finset.sum_filter]
    refine Finset.sum_le_sum fun q _ => ?_
    rw [← Finset.mul_sum]
    have H := mul_le_mul_of_nonneg_left (hcost q) (hy.1 q)
    by_cases hq : q.1.Nonempty ∧ d q.2.1 q.2.2 < γ
    · simpa [regionalEligible,hq] using H
    · simpa [regionalEligible,hq] using H

theorem information_le_mixed {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (hd : IsPseudometric d) {γ : ℝ} (hγ : 0 < γ) :
    infoWorkload d γ ≤ mixedWorkload d γ := by
  classical
  unfold mixedWorkload
  apply le_csInf
  · let i : ι := Classical.arbitrary ι
    have H : IsRCover d Finset.univ (d i i) := ⟨Finset.univ_nonempty,
      fun k => ⟨k,Finset.mem_univ _,by rw [hd.1 k,hd.1 i]⟩⟩
    obtain ⟨y,hy,_⟩ := use_one_region d γ Finset.univ i i (by rwa [hd.1]) H
    exact ⟨regionalCoverCost d γ y,y,hy,rfl⟩
  · rintro C ⟨y,hy,rfl⟩
    obtain ⟨w,hw,hrows,hm⟩ := regional_cover_to_information d hd γ y hy
    refine (csInf_le (show BddBelow {W : ℝ | ∃ w : ι → ℝ, (∀ j, 0 ≤ w j) ∧
      (∑ j,w j)=W ∧ ∀ i, 1 ≤ ∑ j,w j*(max (γ-d i j) 0)^2} from ⟨0,?_⟩)
      ⟨w,hw,rfl,hrows⟩).trans hm
    rintro W ⟨u,hu,rfl,_⟩
    exact Finset.sum_nonneg fun j _ => hu j

end MetricMinTest.Supplement

end

/- MixedSymmetric -/
section
open Set
open scoped BigOperators
namespace MetricMinTest.Supplement
def HasTransitiveIsometries {ι : Type} (d : ι → ι → ℝ) : Prop :=
  ∀ i i' : ι, ∃ σ : ι ≃ ι, (∀ x y, d (σ x) (σ y) = d x y) ∧ σ i = i'

theorem isometry_row {ι : Type} [Fintype ι] (d : ι → ι → ℝ)
    (ht : HasTransitiveIsometries d) (f : ℝ → ℝ) (i i' : ι) :
    (∑ j,f (d i j)) = ∑ j,f (d i' j) := by
  obtain ⟨σ,hσ,hii'⟩ := ht i i'
  calc
    _ = ∑ j,f (d i' (σ j)) := by
      exact Finset.sum_congr rfl fun j _ => by rw [← hii',hσ]
    _ = _ := Equiv.sum_comp σ (fun j => f (d i' j))

theorem symmetric_allocation_optimum {ι : Type} [Fintype ι] (A : ι → ι → ℝ) (s : ℝ) (hs : 0 < s)
    (hSym : ∀ i j, A i j=A j i) (hRow : ∀ i, ∑ j, A i j=s) :
    sInf {W : ℝ | ∃ w : ι → ℝ, (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = W ∧
      ∀ i, 1 ≤ ∑ j, w j * A i j} = (Fintype.card ι:ℝ)/s := by
  let S : Set ℝ := {W : ℝ | ∃ w : ι → ℝ, (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = W ∧
      ∀ i, 1 ≤ ∑ j, w j * A i j}
  let K := (Fintype.card ι:ℝ)/s
  have Hup : K ∈ S := by
    refine ⟨fun _ => 1/s,fun _ => by positivity,?_,?_⟩
    · simp [K,div_eq_mul_inv,nsmul_eq_mul]
    · intro i
      rw [←Finset.mul_sum,hRow i,div_mul_cancel₀ _ hs.ne']
  have Hlo : ∀ W ∈ S, K ≤ W := by
    rintro W ⟨w,_,hW,hcover⟩
    have Hcol (j : ι) : ∑ i, A i j=s := by
      rw [show (∑ i, A i j) = ∑ i, A j i from
        Finset.sum_congr rfl (fun i _ => hSym i j)]
      exact hRow j
    have B : (Fintype.card ι:ℝ) ≤ s*W := by
      calc
        _ = ∑ _i : ι, (1:ℝ) := by simp
        _ ≤ ∑ i, ∑ j, w j * A i j := Finset.sum_le_sum (fun i _ => hcover i)
        _ = ∑ j, w j * s := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun j _ => by rw [←Finset.mul_sum,Hcol j])
        _ = s*W := by rw [←Finset.sum_mul,hW,mul_comm]
    exact (div_le_iff₀ hs).2 (by simpa only [mul_comm] using B)
  have HB : BddBelow S := ⟨K,Hlo⟩
  exact le_antisymm (csInf_le HB Hup) (le_csInf ⟨K,Hup⟩ Hlo)


theorem radial_row_pos {ι : Type} [Fintype ι] (d : ι → ι → ℝ)
    (hd : IsPseudometric d) {γ : ℝ} (hγ : 0 < γ) (i : ι) : 0 < ∑ j,gap d γ i j := by
  have H := Finset.single_le_sum (f := fun j => gap d γ i j)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have h : gap d γ i i = γ^2 := by simp [gap,hd.1,hγ.le]
  exact (show 0 < γ^2 by positivity).trans_le (h ▸ H)

theorem symmetric_info_exact {ι : Type} [Fintype ι] (d : ι → ι → ℝ)
    (hd : IsPseudometric d) (ht : HasTransitiveIsometries d) {γ : ℝ} (hγ : 0 < γ)
    (i : ι) : infoWorkload d γ = (Fintype.card ι : ℝ)/(∑ j,gap d γ i j) :=
  symmetric_allocation_optimum (gap d γ) _ (radial_row_pos d hd hγ i)
    (fun x y => by simp [gap,hd.2.1 x y])
    (fun j => isometry_row d ht (fun r => (max (γ-r) 0)^2) j i)

noncomputable def radialCount {ι : Type} [Fintype ι] (d : ι → ι → ℝ) (j : ι) (r : ℝ) : ℝ :=
  ∑ i, if d j i ≤ r then 1 else 0

theorem radial_count_pos {ι : Type} [Fintype ι] (d : ι → ι → ℝ)
    (hd : IsPseudometric d) {r : ℝ} (hr : 0 ≤ r) (j : ι) : 0 < radialCount d j r := by
  have H := Finset.single_le_sum (f := fun i => (if d j i ≤ r then 1 else 0 : ℝ))
    (fun i _ => by split <;> norm_num) (Finset.mem_univ j)
  exact zero_lt_one.trans_le (by simpa [radialCount,hd.1,hr] using H)

theorem symmetric_ball_density {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → ι → ℝ)
    (hd : IsPseudometric d) (ht : HasTransitiveIsometries d) {γ : ℝ} (j k : ι)
    (hjk : d j k < γ) :
    certWorkload d γ ≤ (Fintype.card ι : ℝ)*((γ-d j k)^2)⁻¹/radialCount d j (d j k) := by
  classical
  let r := d j k
  let B := radialCount d j r
  have Bp : 0 < B := radial_count_pos d hd (pseudo_nonnegative hd j k) j
  have near (x : ι) : ∃ o : ι, d x o = r := by
    obtain ⟨σ,hσ,hj⟩ := ht j x
    refine ⟨σ k,?_⟩
    rw [←hj,hσ]
  choose o ho using near
  let y (q : ι × ι) : ℝ := if q.2=o q.1 then B⁻¹ else 0
  have hy (q : ι × ι) : 0 ≤ y q := by unfold y; split <;> positivity
  have hrow (i : ι) : (∑ x, if d i x ≤ r then 1 else 0 : ℝ) = B :=
    isometry_row d ht (fun a => if a ≤ r then 1 else 0) i j
  have hc (i : ι) :
      1 ≤ ∑ q ∈ Finset.univ.filter (fun q : ι × ι =>
        d q.1 q.2 < γ ∧ d i q.1 ≤ d q.1 q.2), y q := by
    rw [Finset.sum_filter,Fintype.sum_prod_type]
    have K (x : ι) :
        (∑ z, if d x z < γ ∧ d i x ≤ d x z then y (x,z) else 0) =
        B⁻¹ * (if d i x ≤ r then 1 else 0) := by
      rw [Finset.sum_eq_single (o x)]
      · simp [y,ho x,show r < γ from hjk, mul_ite]
      · intro z _ hz; simp [y,hz]
      · simp
    simp_rw [K]
    rw [← Finset.mul_sum,hrow,inv_mul_cancel₀ Bp.ne']
  refine (cert_le_candidate y hy hc).trans_eq ?_
  rw [Finset.sum_filter,Fintype.sum_prod_type]
  have K (x : ι) :
      (∑ z, if d x z < γ then y (x,z)*((γ-d x z)^2)⁻¹ else 0) =
      B⁻¹*((γ-r)^2)⁻¹ := by
    rw [Finset.sum_eq_single (o x)]
    · simp [y,ho x,show r < γ from hjk]
    · intro z _ hz; simp [y,hz]
    · simp
  simp_rw [K]
  simp [B,r,nsmul_eq_mul,div_eq_mul_inv]
  ring

end MetricMinTest.Supplement

end

/- SymmetricRegions -/
section
open Set
open scoped BigOperators
namespace MetricMinTest.Supplement
noncomputable def regionCard {ι : Type} [Fintype ι]
    (d : ι → ι → ℝ) (Z : Finset ι) (r : ℝ) : ℝ :=
  ∑ i, if ∃ z ∈ Z, d i z ≤ r then 1 else 0

theorem row_upper_subregion {ι : Type} [Fintype ι] (d : ι → ι → ℝ)
    (hd : IsPseudometric d) (ht : HasTransitiveIsometries d) {γ r : ℝ}
    (hγ : 0 < γ) (hr : 0 ≤ r) (hrγ : r < γ) (Z : Finset ι) (i : ι) :
    (Z.card : ℝ)/(∑ j,gap d γ i j) ≤ regionWorkload d γ Z r := by
  classical
  obtain ⟨w,hw,hs,hf⟩ := regionWorkload_attained d γ r Z hd.1 hrγ
  rw [← hs]
  apply (div_le_iff₀ (radial_row_pos d hd hγ i)).2
  calc
    _ = ∑ _z ∈ Z, (1:ℝ) := by simp
    _ ≤ ∑ z ∈ Z, ∑ j,w j*(max (γ-r-d z j) 0)^2 :=
      Finset.sum_le_sum fun z hz => hf z hz
    _ = ∑ j,w j*(∑ z ∈ Z,(max (γ-r-d z j) 0)^2) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ j,w j*(∑ k,gap d γ i k) := by
      apply Finset.sum_le_sum
      intro j _
      apply mul_le_mul_of_nonneg_left _ (hw j)
      calc
        _ ≤ ∑ z ∈ Z, gap d γ j z := by
          apply Finset.sum_le_sum
          intro z _
          unfold gap
          rw [hd.2.1 z j]
          apply pow_le_pow_left₀ (le_max_right _ _)
          exact max_le_max (by linarith) le_rfl
        _ ≤ ∑ z, gap d γ j z :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Z) fun z _ _ => sq_nonneg _
        _ = _ := isometry_row d ht (fun x => (max (γ-x) 0)^2) j i
    _ = _ := (Finset.sum_mul ..).symm

theorem small_radius_card {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (hd : IsPseudometric d) {γ r : ℝ}
    (hr : 0 ≤ r) (hrsmall : r < γ/2)
    (hsep : ∀ i j, i ≠ j → γ/2 ≤ d i j) (Z : Finset ι) :
    regionCard d Z r = Z.card := by
  classical
  have E (i : ι) : (∃ z ∈ Z, d i z ≤ r) ↔ i ∈ Z := by
    constructor
    · rintro ⟨z,hz,hiz⟩
      by_cases h : i=z
      · exact h ▸ hz
      · exact (not_le_of_gt hrsmall ((hsep i z h).trans hiz)).elim
    · intro hi
      exact ⟨i,hi,by simpa [hd.1] using hr⟩
  simp [regionCard,E,← Finset.sum_filter]

theorem large_radius_regional_workload {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (hd : IsPseudometric d) {γ r : ℝ}
    (hrbig : γ/2 ≤ r) (hr : r < γ)
    (hsep : ∀ i j, i ≠ j → γ/2 ≤ d i j) (Z : Finset ι) (hZ : Z.Nonempty) :
    regionWorkload d γ Z r = (Z.card : ℝ)*((γ-r)^2)⁻¹ := by
  classical
  have hη : 0 < γ-r := sub_pos.mpr hr
  have hP : 0 < (γ-r)^2 := pow_pos hη _
  obtain ⟨h0,_,hρ⟩ := regionWorkload_cost_conditions d γ r Z hZ hr hd.1 (pseudo_nonnegative hd)
  apply le_antisymm
  · simpa only [one_mul,regionRatio] using (le_div_iff₀ h0).1 hρ
  · obtain ⟨w,hw,hs,hf⟩ := regionWorkload_attained d γ r Z hd.1 hr
    rw [← hs]
    have L (z : ι) (hz : z ∈ Z) : ((γ-r)^2)⁻¹ ≤ w z := by
      have E :
          (∑ j,w j*(max (γ-r-d z j) 0)^2) = w z*(γ-r)^2 := by
        rw [Finset.sum_eq_single z]
        · simp [hd.1,hη.le]
        · intro j _ hj
          have K := hsep z j (Ne.symm hj)
          have N : γ-r-d z j ≤ 0 := by linarith
          simp [max_eq_right N]
        · simp
      have H := hf z hz
      rw [E,mul_comm] at H
      rw [← one_div]
      exact (div_le_iff₀ hP).2 (by simpa only [mul_comm] using H)
    calc
      _ = ∑ _z ∈ Z, ((γ-r)^2)⁻¹ := by simp [nsmul_eq_mul]
      _ ≤ ∑ z ∈ Z,w z := Finset.sum_le_sum L
      _ ≤ ∑ j,w j := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => hw j

theorem large_radius_region_cost {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (hd : IsPseudometric d) {γ r : ℝ}
    (hrbig : γ/2 ≤ r) (hr : r < γ)
    (hsep : ∀ i j, i ≠ j → γ/2 ≤ d i j) (Z : Finset ι) (hZ : Z.Nonempty) :
    regionCost d γ Z r = (Z.card : ℝ)*((γ-r)^2)⁻¹ := by
  have E := large_radius_regional_workload d hd hrbig hr hsep Z hZ
  have P := (regionWorkload_cost_conditions d γ r Z hZ hr hd.1 (pseudo_nonnegative hd)).1
  unfold regionCost regionRatio
  rw [← E,div_self P.ne',Real.log_one,add_zero,mul_one]

theorem region_card_le_sum_balls {ι : Type} [Fintype ι] (d : ι → ι → ℝ)
    (hd : IsPseudometric d) (ht : HasTransitiveIsometries d) (Z : Finset ι) (r : ℝ) (j : ι) :
    regionCard d Z r ≤ (Z.card : ℝ)*radialCount d j r := by
  classical
  have K (i : ι) : (if ∃ z ∈ Z,d i z ≤ r then 1 else 0 : ℝ) ≤
      ∑ z ∈ Z, if d i z ≤ r then 1 else 0 := by
    by_cases h : ∃ z ∈ Z,d i z ≤ r
    · obtain ⟨z,hz,hi⟩ := h
      have E : ∃ z ∈ Z,d i z ≤ r := ⟨z,hz,hi⟩
      rw [if_pos E]
      have K := Finset.single_le_sum (f := fun z => if d i z ≤ r then (1:ℝ) else 0)
        (fun z _ => by split <;> norm_num) hz
      simpa only [if_pos hi] using K
    · rw [if_neg h]
      exact Finset.sum_nonneg fun z _ => by split <;> norm_num
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => K i)).trans_eq ?_
  rw [Finset.sum_comm]
  calc
    _ = ∑ z ∈ Z, radialCount d j r := by
      apply Finset.sum_congr rfl
      intro z _
      have E := isometry_row d ht (fun x => if x ≤ r then 1 else 0) z j
      simpa [radialCount,hd.2.1 z] using E
    _ = _ := by simp [nsmul_eq_mul]

end MetricMinTest.Supplement

end

/- RegionalSeparationLower -/
section

open Set
open scoped BigOperators

namespace MetricMinTest.Supplement

theorem cert_le_uniform_radius_cover {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (hd : IsPseudometric d) {γ r : ℝ} (hr : 0 ≤ r) (hrγ : r < γ)
    (Z : Finset ι) (hZ : IsRCover d Z r) :
    certWorkload d γ ≤ (Z.card : ℝ)*((γ-r)^2)⁻¹ := by
  classical
  let S (z : ι) := Finset.univ.filter (fun j => d z j ≤ r)
  have H (z : ι) : (S z).Nonempty := ⟨z,by simp [S,hd.1,hr]⟩
  have E (z : ι) := Finset.exists_mem_eq_sup' (H z) (d z)
  choose far hfar hmax using E
  have hrad (z : ι) : d z (far z) ≤ r := (Finset.mem_filter.1 (hfar z)).2
  have hcover (i z : ι) (hi : d i z ≤ r) : d i z ≤ d z (far z) := by
    rw [hd.2.1 i z] at hi ⊢
    rw [← hmax z]
    have hm : i ∈ S z := by simp [S,hi]
    exact Finset.le_sup' (d z) hm
  let pick (z : ι) : ι × ι := (z,far z)
  let y (p : ι × ι) : ℝ := if p.1 ∈ Z ∧ p.2 = far p.1 then 1 else 0
  have h0 (p : ι × ι) : 0 ≤ y p := by unfold y; split <;> norm_num
  have hf : IsBallCover d γ y := by
    refine ⟨h0,?_⟩
    intro i
    obtain ⟨z,hz,hi⟩ := hZ.2 i
    have mem : pick z ∈ Finset.univ.filter (fun p : ι × ι =>
        d p.1 p.2 < γ ∧ d i p.1 ≤ d p.1 p.2) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _,(hrad z).trans_lt hrγ,hcover i z hi⟩
    have hy : y (pick z) = 1 := by simp [pick,y,hz]
    rw [← hy]
    exact Finset.single_le_sum (fun p _ => h0 p) mem
  have hmass (p : ι × ι) : y p =
      ∑ z ∈ Z, if p=pick z then 1 else 0 := by
    by_cases hp : p.1 ∈ Z
    · rw [Finset.sum_eq_single p.1]
      · rcases p with ⟨a,b⟩
        simp [y,pick,hp]
      · intro z _ hz
        have HE : p ≠ pick z := fun H => hz ((congrArg Prod.fst H).symm)
        simp [HE]
      · exact fun hn => (hn hp).elim
    · rw [Finset.sum_eq_zero]
      · simp [y,hp]
      · intro z hz
        have E : p ≠ pick z := fun HE => hp ((congrArg Prod.fst HE).symm ▸ hz)
        simp [E]
  have hPrice : ballCoverCost d γ y ≤ (Z.card : ℝ)*((γ-r)^2)⁻¹ := by
    unfold ballCoverCost
    simp_rw [hmass, Finset.sum_mul]
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _z ∈ Z, ((γ-r)^2)⁻¹ := by
        apply Finset.sum_le_sum
        intro z hz
        rw [Finset.sum_eq_single (pick z)]
        · simp only [eq_self,if_true,one_mul]
          change ((γ-d z (far z))^2)⁻¹ ≤ ((γ-r)^2)⁻¹
          have H1 : 0 < γ-r := sub_pos.mpr hrγ
          have H2 : 0 < γ-d z (far z) := sub_pos.mpr ((hrad z).trans_lt hrγ)
          apply (inv_le_inv₀ (pow_pos H2 _) (pow_pos H1 _)).2
          exact pow_le_pow_left₀ H1.le (sub_le_sub_left (hrad z) γ) _
        · intro p _ hp
          simp [hp]
        · intro hp
          exact (hp (Finset.mem_filter.2 ⟨Finset.mem_univ _,(hrad z).trans_lt hrγ⟩)).elim
      _ = _ := by simp [nsmul_eq_mul]
  exact (cert_le_candidate y hf.1 hf.2).trans hPrice

theorem separated_single_cover_floor {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (hd : IsPseudometric d) {γ lam : ℝ} (hγ : 0 < γ) (hlam : 1 ≤ lam)
    (hsep : ∀ i j, i ≠ j → γ/2 ≤ d i j) :
    min (certWorkload d γ)
      (infoWorkload d γ * (1 + Real.log ((Fintype.card ι : ℝ)*(γ^2)⁻¹ / infoWorkload d γ))) ≤
      singleCoverInf d γ lam := by
  classical
  unfold singleCoverInf
  apply le_csInf
  · have hs : IsRCover d Finset.univ 0 :=
      ⟨Finset.univ_nonempty,fun i => ⟨i,Finset.mem_univ _,by rw [hd.1]⟩⟩
    exact ⟨_,Finset.univ,0,le_rfl,hγ,hs,rfl⟩
  · rintro b ⟨Z,r,hr,hrγ,hZ,rfl⟩
    have H := regionWorkload_cost_conditions d γ r Z hZ.1 hrγ hd.1 (pseudo_nonnegative hd)
    have hLam : regionCost d γ Z r ≤
        regionWorkload d γ Z r * (lam + Real.log (regionRatio d γ Z r)) := by
      unfold regionCost
      gcongr
      exact H.1.le
    refine le_trans ?_ hLam
    by_cases hrsmall : r < γ/2
    · have hAll : Z = Finset.univ := by
        apply Finset.eq_univ_of_forall
        intro i
        obtain ⟨z,hz,hi⟩ := hZ.2 i
        have E : i=z := by by_contra h; linarith [hsep i z h]
        rwa [E]
      subst Z
      refine (min_le_right _ _).trans ?_
      have he : regionWorkload d γ Finset.univ 0 = infoWorkload d γ := by
        unfold regionWorkload infoWorkload
        congr 1
        ext t
        simp
      have hm := regionCost_radius_mono d hd γ (Finset.univ : Finset ι)
        Finset.univ_nonempty hr hrγ
      unfold regionCost regionRatio at hm ⊢
      simpa only [he,sub_zero,Finset.card_univ] using hm
    · refine (min_le_left _ _).trans ?_
      rw [large_radius_region_cost d hd (le_of_not_gt hrsmall) hrγ hsep Z hZ.1]
      exact cert_le_uniform_radius_cover d hd hr hrγ Z hZ

end MetricMinTest.Supplement

end

/- RegionalClique -/
section
open scoped BigOperators
namespace MetricMinTest.Supplement
noncomputable def cliqueMetric {ι : Type} [DecidableEq ι] (g : ℝ) (i j : ι) : ℝ :=
  if i=j then 0 else g/2

theorem clique_metric {ι : Type} [DecidableEq ι] {g : ℝ} (hg : 0 < g) :
    IsPseudometric (cliqueMetric (ι := ι) g) ∧
      (∀ i j : ι, cliqueMetric g i j = 0 → i=j) := by
  refine ⟨⟨fun i => by simp [cliqueMetric], fun i j => by simp [cliqueMetric,eq_comm],
    ?_⟩,?_⟩
  · intro i j k
    by_cases h : i=k
    · subst k
      by_cases h' : i=j
      · simp [cliqueMetric,h']
      · simp [cliqueMetric,h',Ne.symm h']
        linarith
    · by_cases hi : i=j
      · subst j; simp [cliqueMetric,h]
      · by_cases hj : j=k
        · subst k; simp [cliqueMetric,hi]
        · simp [cliqueMetric,h,hi,hj]
          linarith
  · intro i j h
    by_contra! hne
    simp [cliqueMetric,hne] at h
    linarith

theorem clique_ball_cost_le {ι : Type} [Fintype ι] [DecidableEq ι] (a b : ι) (hab : a ≠ b)
    {g : ℝ} (hg : 0 < g) : certWorkload (cliqueMetric (ι := ι) g) g ≤ 4/g^2 := by
  let d := cliqueMetric (ι := ι) g
  let q : ι × ι := (a,b)
  let y (p : ι × ι) : ℝ := if p=q then 1 else 0
  have Hq : d a b = g/2 := by simp [d,cliqueMetric,hab]
  have hel : d a b < g := by rw [Hq]; linarith
  have H (i : ι) : d i a ≤ d a b := by
    rw [Hq]
    by_cases hi : i=a
    · simp [d,cliqueMetric,hi]; positivity
    · simp [d,cliqueMetric,hi]
  have hc : IsBallCover d g y := by
    refine ⟨fun p => by unfold y; split <;> norm_num,?_⟩
    intro i
    rw [Finset.sum_eq_single q]
    · simp [y]
    · intro p _ hp; simp [y,hp]
    · intro hp
      exact (hp (Finset.mem_filter.2 ⟨Finset.mem_univ _,hel,H i⟩)).elim
  have E : ballCoverCost d g y = 4/g^2 := by
    unfold ballCoverCost
    rw [Finset.sum_eq_single q]
    · simp [y,q,Hq]
      field_simp [hg.ne']
      <;> ring
    · intro p _ hp; simp [y,hp]
    · intro hp
      exact (hp (Finset.mem_filter.2 ⟨Finset.mem_univ _,hel⟩)).elim
  exact (cert_le_candidate y hc.1 hc.2).trans_eq E
end MetricMinTest.Supplement

end

/- RegionalGlue -/
section

open Set
open scoped BigOperators

namespace MetricMinTest.Supplement

def joinedMetric {α β : Type} (a : α → α → ℝ) (b : β → β → ℝ) (γ : ℝ) :
    α ⊕ β → α ⊕ β → ℝ
  | .inl x,.inl y => a x y
  | .inr x,.inr y => b x y
  | _,_ => γ

theorem joined_pseudo {α β : Type} (a : α → α → ℝ) (b : β → β → ℝ) {γ : ℝ}
    (hγ : 0 ≤ γ) (ha : IsPseudometric a) (hb : IsPseudometric b)
    (ua : ∀ i j, a i j ≤ 2*γ) (ub : ∀ i j, b i j ≤ 2*γ) :
    IsPseudometric (joinedMetric a b γ) := by
  refine ⟨?_,?_,?_⟩
  · intro x
    cases x <;> simp [joinedMetric,ha.1,hb.1]
  · intro x y
    cases x <;> cases y <;> simp [joinedMetric,ha.2.1,hb.2.1]
  · rintro (x|x) (y|y) (z|z) <;> simp only [joinedMetric]
    · apply ha.2.2
    · linarith [pseudo_nonnegative ha x y]
    · linarith [ua x z]
    · linarith [pseudo_nonnegative hb y z]
    · linarith [pseudo_nonnegative ha y z]
    · linarith [ub x z]
    · linarith [pseudo_nonnegative hb x y]
    · apply hb.2.2

theorem joined_strict {α β : Type} (a : α → α → ℝ) (b : β → β → ℝ) {γ : ℝ}
    (hγ : 0 < γ) (ha : ∀ i j, a i j = 0 → i = j) (hb : ∀ i j, b i j = 0 → i = j) :
    ∀ x y, joinedMetric a b γ x y = 0 → x = y := by
  rintro (x|x) (y|y) h
  · exact congrArg Sum.inl (ha _ _ h)
  · exact (hγ.ne' h).elim
  · exact (hγ.ne' h).elim
  · exact congrArg Sum.inr (hb _ _ h)

theorem joined_separated {α β : Type} (a : α → α → ℝ) (b : β → β → ℝ) {γ : ℝ}
    (hγ : 0 ≤ γ) (ha : ∀ i j, i ≠ j → γ/2 ≤ a i j) (hb : ∀ i j, i ≠ j → γ/2 ≤ b i j) :
    ∀ x y, x ≠ y → γ/2 ≤ joinedMetric a b γ x y := by
  rintro (x|x) (y|y) h
  · exact ha _ _ (fun h' => h (congrArg Sum.inl h'))
  · change γ/2 ≤ γ; linarith
  · change γ/2 ≤ γ; linarith
  · exact hb _ _ (fun h' => h (congrArg Sum.inr h'))

/-- Restrict or concatenate fractional ball covers without paying for cross
balls (which cannot be eligible at exactly the joining distance). -/
theorem joined_ball_cover_iff {α β : Type} [Fintype α] [Fintype β]
    (a : α → α → ℝ) (b : β → β → ℝ) {γ : ℝ}
    (ha : ∀ i j, 0 ≤ a i j) (hb : ∀ i j, 0 ≤ b i j)
    (y : (α ⊕ β) × (α ⊕ β) → ℝ) (hy : ∀ p, 0 ≤ y p) :
    IsBallCover (joinedMetric a b γ) γ y ↔
      IsBallCover a γ (fun p => y (.inl p.1,.inl p.2)) ∧
      IsBallCover b γ (fun p => y (.inr p.1,.inr p.2)) := by
  classical
  have HL (i : α) : (∑ p with joinedMetric a b γ p.1 p.2 < γ ∧
      joinedMetric a b γ (.inl i) p.1 ≤ joinedMetric a b γ p.1 p.2, y p) =
      ∑ p : α × α with a p.1 p.2 < γ ∧ a i p.1 ≤ a p.1 p.2, y (.inl p.1,.inl p.2) := by
    rw [Finset.sum_filter,Finset.sum_filter,Fintype.sum_prod_type,Fintype.sum_prod_type,Fintype.sum_sum_type]
    simp only [Fintype.sum_sum_type,joinedMetric,lt_self_iff_false,false_and,if_false,Finset.sum_const_zero,
      add_zero,zero_add]
    have J (x p : β) : ¬ (b x p < γ ∧ γ ≤ b x p) := fun h => (not_lt_of_ge h.2) h.1
    simp only [J,if_false,Finset.sum_const_zero,add_zero,zero_add]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun p _ => ?_
    by_cases H : a x p < γ ∧ a i x ≤ a x p <;> simp [H]
  have HR (i : β) : (∑ p with joinedMetric a b γ p.1 p.2 < γ ∧
      joinedMetric a b γ (.inr i) p.1 ≤ joinedMetric a b γ p.1 p.2, y p) =
      ∑ p : β × β with b p.1 p.2 < γ ∧ b i p.1 ≤ b p.1 p.2, y (.inr p.1,.inr p.2) := by
    rw [Finset.sum_filter,Finset.sum_filter,Fintype.sum_prod_type,Fintype.sum_prod_type,Fintype.sum_sum_type]
    simp only [Fintype.sum_sum_type,joinedMetric,lt_self_iff_false,false_and,if_false,Finset.sum_const_zero,
      add_zero,zero_add]
    have J (x p : α) : ¬ (a x p < γ ∧ γ ≤ a x p) := fun h => (not_lt_of_ge h.2) h.1
    simp only [J,if_false,Finset.sum_const_zero,add_zero,zero_add]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun p _ => ?_
    by_cases H : b x p < γ ∧ b i x ≤ b x p <;> simp [H]
  constructor
  · intro h
    exact ⟨⟨fun _ => hy _,fun i => (h.2 (.inl i)).trans_eq (HL i)⟩,
      ⟨fun _ => hy _,fun i => (h.2 (.inr i)).trans_eq (HR i)⟩⟩
  · rintro ⟨hA,hB⟩
    refine ⟨hy,?_⟩
    rintro (i|i)
    · exact (hA.2 i).trans_eq (HL i).symm
    · exact (hB.2 i).trans_eq (HR i).symm

theorem joined_ball_cost {α β : Type} [Fintype α] [Fintype β]
    (a : α → α → ℝ) (b : β → β → ℝ) {γ : ℝ}
    (y : (α ⊕ β) × (α ⊕ β) → ℝ) :
    ballCoverCost (joinedMetric a b γ) γ y =
      ballCoverCost a γ (fun p => y (.inl p.1,.inl p.2)) +
      ballCoverCost b γ (fun p => y (.inr p.1,.inr p.2)) := by
  classical
  unfold ballCoverCost
  rw [Finset.sum_filter,Finset.sum_filter,Finset.sum_filter,
    Fintype.sum_prod_type,Fintype.sum_prod_type,Fintype.sum_prod_type,Fintype.sum_sum_type]
  simp only [Fintype.sum_sum_type,joinedMetric,lt_self_iff_false,if_false,Finset.sum_const_zero,
    add_zero,zero_add]
  apply congrArg₂ (·+·)
  · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun p _ => ?_
    by_cases H : a x p < γ <;> simp [H]
  · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun p _ => ?_
    by_cases H : b x p < γ <;> simp [H]

theorem joined_certificate_exact {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (a : α → α → ℝ) (b : β → β → ℝ) {γ : ℝ} (hγ : 0 < γ)
    (ha : IsPseudometric a) (hb : IsPseudometric b)
    (ua : ∀ i j, a i j ≤ 2*γ) (ub : ∀ i j, b i j ≤ 2*γ) :
    certWorkload (joinedMetric a b γ) γ = certWorkload a γ + certWorkload b γ := by
  classical
  let d := joinedMetric a b γ
  have hd := joined_pseudo a b hγ.le ha hb ua ub
  have H := joined_ball_cover_iff a b (γ:=γ) (pseudo_nonnegative ha) (pseudo_nonnegative hb)
  obtain ⟨u,hu,HU⟩ := cover_attains a ha hγ
  obtain ⟨v,hv,HV⟩ := cover_attains b hb hγ
  obtain ⟨y,hy,HY⟩ := cover_attains d hd hγ
  apply le_antisymm
  · let w : (α ⊕ β) × (α ⊕ β) → ℝ
      | (.inl i,.inl j) => u (i,j)
      | (.inr i,.inr j) => v (i,j)
      | _ => 0
    have hW0 (q : (α ⊕ β) × (α ⊕ β)) : 0 ≤ w q := by
      rcases q with ⟨i|i,j|j⟩
      · exact hu.1 _
      · rfl
      · rfl
      · exact hv.1 _
    have hw : IsBallCover d γ w := (H w hW0).2 ⟨hu,hv⟩
    apply (cert_le_candidate w hw.1 hw.2).trans_eq
    change ballCoverCost (joinedMetric a b γ) γ w = _
    rw [joined_ball_cost]
    exact congrArg₂ (·+·) HU HV
  · obtain ⟨hU,hV⟩ := (H y hy.1).1 hy
    rw [← HY,joined_ball_cost]
    exact add_le_add (cert_le_candidate _ hU.1 hU.2) (cert_le_candidate _ hV.1 hV.2)

theorem info_as_zero_region {ι : Type} [Fintype ι] (d : ι → ι → ℝ) (γ : ℝ) :
    infoWorkload d γ = regionWorkload d γ Finset.univ 0 := by
  unfold infoWorkload regionWorkload
  congr 1
  ext t
  simp

theorem info_optimum_allocation {ι : Type} [Fintype ι]
    (d : ι → ι → ℝ) (hd : IsPseudometric d) {γ : ℝ} (hγ : 0 < γ) :
    ∃ x : ι → ℝ, (∀ i, 0 ≤ x i) ∧ (∑ j,x j) = infoWorkload d γ ∧
      ∀ i, 1 ≤ ∑ j,x j*(max (γ-d i j) 0)^2 := by
  obtain ⟨x,hx,hs,hf⟩ := regionWorkload_attained d γ 0 Finset.univ hd.1 hγ
  exact ⟨x,hx,hs.trans (info_as_zero_region d γ).symm,fun i => by simpa using hf i (Finset.mem_univ _)⟩

theorem info_le_feasible_sum {ι : Type} [Fintype ι] (d : ι → ι → ℝ) (γ : ℝ)
    (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (hf : ∀ i, 1 ≤ ∑ j,x j*(max (γ-d i j) 0)^2) :
    infoWorkload d γ ≤ ∑ j,x j := by
  unfold infoWorkload
  exact csInf_le ⟨0,by rintro _ ⟨z,hz,rfl,_⟩; exact Finset.sum_nonneg fun j _ => hz j⟩
    ⟨x,hx,rfl,hf⟩

theorem joined_info_exact {α β : Type} [Fintype α] [Fintype β]
    (a : α → α → ℝ) (b : β → β → ℝ) {γ : ℝ} (hγ : 0 < γ)
    (ha : IsPseudometric a) (hb : IsPseudometric b)
    (ua : ∀ i j, a i j ≤ 2*γ) (ub : ∀ i j, b i j ≤ 2*γ) :
    infoWorkload (joinedMetric a b γ) γ = infoWorkload a γ + infoWorkload b γ := by
  classical
  let d := joinedMetric a b γ
  have hd := joined_pseudo a b hγ.le ha hb ua ub
  obtain ⟨u,hu,HU,huF⟩ := info_optimum_allocation a ha hγ
  obtain ⟨v,hv,HV,hvF⟩ := info_optimum_allocation b hb hγ
  obtain ⟨y,hy,HY,hyF⟩ := info_optimum_allocation d hd hγ
  have hL (w : α ⊕ β → ℝ) (i : α) : (∑ j,w j*(max (γ-d (.inl i) j) 0)^2) =
      ∑ j,w (.inl j)*(max (γ-a i j) 0)^2 := by simp [Fintype.sum_sum_type,d,joinedMetric]
  have hR (w : α ⊕ β → ℝ) (i : β) : (∑ j,w j*(max (γ-d (.inr i) j) 0)^2) =
      ∑ j,w (.inr j)*(max (γ-b i j) 0)^2 := by simp [Fintype.sum_sum_type,d,joinedMetric]
  apply le_antisymm
  · let w : α ⊕ β → ℝ := Sum.elim u v
    have hw0 : ∀ i, 0 ≤ w i := by rintro (i|i); exact hu _; exact hv _
    have hw : ∀ i, 1 ≤ ∑ j,w j*(max (γ-d i j) 0)^2 := by
      rintro (i|i)
      · rw [hL]; exact huF i
      · rw [hR]; exact hvF i
    refine (info_le_feasible_sum d γ w hw0 hw).trans_eq ?_
    rw [Fintype.sum_sum_type]
    exact congrArg₂ (·+·) HU HV
  · rw [← HY,Fintype.sum_sum_type]
    exact add_le_add
      (info_le_feasible_sum a γ (fun i => y (.inl i)) (fun i => hy _) (fun i => (hyF (.inl i)).trans_eq (hL y i)))
      (info_le_feasible_sum b γ (fun i => y (.inr i)) (fun i => hy _) (fun i => (hyF (.inr i)).trans_eq (hR y i)))

end MetricMinTest.Supplement

end

/- RegionalDecompose -/
section
open Set
open scoped BigOperators
namespace MetricMinTest.Supplement
abbrev RegionFiber {ι β : Type} (blk : ι → β) (t : β) := {i : ι // blk i=t}
noncomputable def blockRegion {ι β : Type} [Fintype ι] [DecidableEq ι] [DecidableEq β]
    (blk : ι → β) (Z : Finset ι) (t : β) : Finset (RegionFiber blk t) :=
  Finset.univ.filter (fun i => (i : ι) ∈ Z)

theorem sum_over_blocks {ι β M : Type} [Fintype ι] [Fintype β] [DecidableEq β] [AddCommMonoid M]
    (blk : ι → β) (f : ι → M) :
    (∑ i,f i) = ∑ t : β, ∑ i : RegionFiber blk t, f i := by
  classical
  rw [← Fintype.sum_sigma']
  exact (Equiv.sum_comp (Equiv.sigmaFiberEquiv blk) f).symm

theorem block_card_partition {ι β : Type} [Fintype ι] [Fintype β] [DecidableEq ι] [DecidableEq β]
    (blk : ι → β) (Z : Finset ι) : Z.card = ∑ t : β,(blockRegion blk Z t).card := by
  have E := sum_over_blocks blk (fun i => (if i ∈ Z then 1 else 0 : ℕ))
  simpa [blockRegion, ← Finset.sum_filter] using E

theorem region_row_on_block {ι β : Type} [Fintype ι] [Fintype β] [DecidableEq β]
    (d : ι → ι → ℝ) (γ r : ℝ) (hr : 0 ≤ r) (blk : ι → β)
    (hsep : ∀ i j, blk i ≠ blk j → γ ≤ d i j) (w : ι → ℝ) (t : β) (z : RegionFiber blk t) :
    (∑ j,w j*(max (γ-r-d z j) 0)^2) =
      ∑ j : RegionFiber blk t,w j*(max (γ-r-d z j) 0)^2 := by
  classical
  rw [sum_over_blocks blk]
  rw [Finset.sum_eq_single t]
  · intro s _ hst
    apply Finset.sum_eq_zero
    intro j _
    have H := hsep z j (by rw [z.2,j.2]; exact Ne.symm hst)
    have h : γ-r-d z j ≤ 0 := by linarith
    simp [max_eq_right h]
  · simp

theorem regional_workload_split {ι β : Type} [Fintype ι] [Fintype β]
    [DecidableEq ι] [DecidableEq β]
    (d : ι → ι → ℝ) (hd : IsPseudometric d) {γ r : ℝ} (hr : 0 ≤ r) (hγ : r < γ)
    (blk : ι → β) (hsep : ∀ i j, blk i ≠ blk j → γ ≤ d i j) (Z : Finset ι) :
    regionWorkload d γ Z r =
      ∑ t : β, regionWorkload (fun i j : RegionFiber blk t => d i j) γ (blockRegion blk Z t) r := by
  classical
  obtain ⟨w,hw,hwm,hrows⟩ := regionWorkload_attained d γ r Z hd.1 hγ
  apply le_antisymm
  · have K (t : β) := regionWorkload_attained (fun i j : RegionFiber blk t => d i j) γ r
      (blockRegion blk Z t) (fun i => hd.1 i) hγ
    choose v hv hvm hf using K
    let u (i : ι) := v (blk i) ⟨i,rfl⟩
    have hu (t : β) (i : RegionFiber blk t) : u i = v t i := by
      obtain ⟨i,hi⟩ := i
      subst t
      rfl
    have Hmass : (∑ i,u i) = ∑ t : β,
        regionWorkload (fun i j : RegionFiber blk t => d i j) γ (blockRegion blk Z t) r := by
      rw [sum_over_blocks blk]
      simpa only [hu,hvm]
    unfold regionWorkload
    refine csInf_le ⟨0, by
      rintro x ⟨p,hp,rfl,_⟩
      exact Finset.sum_nonneg fun j _ => hp j⟩ ⟨u,fun j => hv _ _,Hmass,?_⟩
    intro z hz
    have zB : (⟨z,rfl⟩ : RegionFiber blk (blk z)) ∈ blockRegion blk Z (blk z) := by
      simpa [blockRegion] using hz
    rw [region_row_on_block d γ r hr blk hsep u (blk z) ⟨z,rfl⟩]
    simpa only [hu] using hf (blk z) ⟨z,rfl⟩ zB
  · rw [← hwm, sum_over_blocks blk]
    apply Finset.sum_le_sum
    intro t _
    unfold regionWorkload
    refine csInf_le ⟨0, by
      rintro x ⟨p,hp,rfl,_⟩
      exact Finset.sum_nonneg fun j _ => hp j⟩ ⟨fun j => w j,fun j => hw j,rfl,?_⟩
    intro z hz
    have hz0 : (z : ι) ∈ Z := by simpa [blockRegion] using hz
    rw [← region_row_on_block d γ r hr blk hsep w t z]
    exact hrows z hz0
end MetricMinTest.Supplement

end

/- RegionalLogSum -/
section
open scoped BigOperators
namespace MetricMinTest.Supplement
/-- Joining disjoint regional optimizations never lowers their total cost: a
direct weighted log-sum inequality. -/
theorem regional_log_sum {ι : Type} (s : Finset ι) (h m : ι → ℝ)
    (hs : s.Nonempty) (hh : ∀ i ∈ s, 0 < h i) (hm : ∀ i ∈ s, 0 < m i) :
    (∑ i ∈ s, h i * (1 + Real.log (m i / h i))) ≤
      (∑ i ∈ s, h i) * (1 + Real.log ((∑ i ∈ s, m i)/(∑ i ∈ s, h i))) := by
  let H := ∑ i ∈ s,h i
  let M := ∑ i ∈ s,m i
  have H0 : 0 < H := Finset.sum_pos hh hs
  have M0 : 0 < M := Finset.sum_pos hm hs
  have L (i : ι) (hi : i ∈ s) :
      h i*(1+Real.log (m i/h i)) ≤ h i*(1+Real.log (M/H)) + (m i*(H/M)-h i) := by
    have Hratio : 0 < M/H := div_pos M0 H0
    have hi0 := hh i hi
    have R : 0 < m i/h i := div_pos (hm i hi) hi0
    have W := Real.log_le_sub_one_of_pos (div_pos R Hratio)
    rw [Real.log_div R.ne' Hratio.ne'] at W
    have M1 := mul_le_mul_of_nonneg_left W hi0.le
    simp only [mul_sub,mul_one] at M1
    rw [show h i*(m i/h i/(M/H)) = m i*(H/M) by
      field_simp [hi0.ne',M0.ne',H0.ne']] at M1
    nlinarith only [M1]
  refine (Finset.sum_le_sum L).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul,Finset.sum_sub_distrib, ← Finset.sum_mul]
  change H*(1+Real.log (M/H)) + (M*(H/M) - H) = _
  rw [show M*(H/M)=H by field_simp [M0.ne'], sub_self,add_zero]
end MetricMinTest.Supplement

end

/- RegionalSplitCost -/
section
open Set
open scoped BigOperators
namespace MetricMinTest.Supplement
theorem empty_regional_workload {ι : Type} [Fintype ι] (d : ι → ι → ℝ) (γ r : ℝ) :
    regionWorkload d γ ∅ r = 0 := by
  classical
  unfold regionWorkload
  let R : Set ℝ := {W : ℝ | ∃ w : ι → ℝ, (∀ j, 0 ≤ w j) ∧ (∑ j,w j)=W ∧
    ∀ z ∈ (∅ : Finset ι), 1 ≤ ∑ j,w j*(max (γ-r-d z j) 0)^2}
  change sInf R = 0
  have P : 0 ∈ R := ⟨fun _ => 0,fun _ => le_rfl,by simp, by simp⟩
  have H (s : ℝ) (hs : s ∈ R) : 0 ≤ s := by
    obtain ⟨w,hw,rfl,_⟩ := hs
    exact Finset.sum_nonneg fun j _ => hw j
  exact le_antisymm (csInf_le ⟨0,H⟩ P) (le_csInf ⟨0,P⟩ H)

theorem regional_cost_split_lower {ι β : Type} [Fintype ι] [Fintype β]
    [DecidableEq ι] [DecidableEq β]
    (d : ι → ι → ℝ) (hd : IsPseudometric d) {γ r : ℝ} (hr : 0 ≤ r) (hγ : r < γ)
    (blk : ι → β) (hsep : ∀ i j, blk i ≠ blk j → γ ≤ d i j) (Z : Finset ι) (hZ : Z.Nonempty) :
    (∑ t ∈ Finset.univ.filter (fun t => (blockRegion blk Z t).Nonempty),
      regionCost (fun i j : RegionFiber blk t => d i j) γ (blockRegion blk Z t) r) ≤
      regionCost d γ Z r := by
  classical
  let W (t : β) := regionWorkload (fun i j : RegionFiber blk t => d i j) γ (blockRegion blk Z t) r
  let N (t : β) := ((blockRegion blk Z t).card : ℝ)*((γ-r)^2)⁻¹
  let S := Finset.univ.filter (fun t => (blockRegion blk Z t).Nonempty)
  have hS : S.Nonempty := by
    obtain ⟨z,hz⟩ := hZ
    refine ⟨blk z,Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨⟨z,rfl⟩, ?_⟩⟩⟩
    simpa [blockRegion] using hz
  have hW (t : β) (ht : t ∈ S) : 0 < W t :=
    (regionWorkload_cost_conditions _ γ r _ (Finset.mem_filter.1 ht).2 hγ
      (fun z => hd.1 z) (fun z x => pseudo_nonnegative hd z x)).1
  have hN (t : β) (ht : t ∈ S) : 0 < N t := by
    have H : 0 < ((blockRegion blk Z t).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr (Finset.mem_filter.1 ht).2
    exact mul_pos H (inv_pos.mpr (pow_pos (sub_pos.mpr hγ) _))
  have Hw : (∑ t ∈ S,W t) = regionWorkload d γ Z r := by
    rw [regional_workload_split d hd hr hγ blk hsep Z]
    rw [show (∑ t ∈ S,W t) = ∑ t, if (blockRegion blk Z t).Nonempty then W t else 0 by
      unfold S; rw [Finset.sum_filter]]
    apply Finset.sum_congr rfl
    intro t _
    by_cases h : (blockRegion blk Z t).Nonempty
    · simp [W,h]
    · have h' : blockRegion blk Z t = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
      simp [h',empty_regional_workload]
  have Hn : (∑ t ∈ S,N t) = (Z.card : ℝ)*((γ-r)^2)⁻¹ := by
    rw [show (∑ t ∈ S,N t) = ∑ t, if (blockRegion blk Z t).Nonempty then N t else 0 by
      unfold S; rw [Finset.sum_filter]]
    have E (t : β) : (if (blockRegion blk Z t).Nonempty then N t else 0) = N t := by
      by_cases h : (blockRegion blk Z t).Nonempty
      · simp [h]
      · have h' : blockRegion blk Z t = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
        simp [h,N,h']
    simp_rw [E,N,← Finset.sum_mul]
    rw [← Nat.cast_sum, ← block_card_partition blk Z]
  have E := regional_log_sum S W N hS hW hN
  rw [Hw,Hn] at E
  exact E

end MetricMinTest.Supplement

end

/- RegionTransport -/
section
open scoped BigOperators
namespace MetricMinTest.Supplement
noncomputable def pushRegionWeights {α β : Type} [Fintype α] [DecidableEq β]
    (map : α → Option β) (w : α → ℝ) (b : β) : ℝ :=
  ∑ a, if map a = some b then w a else 0

theorem pushRegionWeights_nonneg {α β : Type} [Fintype α] [DecidableEq β]
    (map : α → Option β) (w : α → ℝ) (hw : ∀ a, 0 ≤ w a) (b : β) :
    0 ≤ pushRegionWeights map w b := by
  apply Finset.sum_nonneg
  intro a _
  split
  · exact hw a
  · exact le_rfl

theorem pushRegionWeights_sum {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (map : α → Option β) (w : α → ℝ) (h : β → ℝ) :
    (∑ b, pushRegionWeights map w b * h b) =
      ∑ a, (map a).elim 0 (fun b => w a*h b) := by
  unfold pushRegionWeights
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  cases E : map a with
  | none => simp [E]
  | some b =>
    rw [Finset.sum_eq_single b]
    · simp [E]
    · intro k _ hne
      simp [E,Ne.symm hne]
    · simp

theorem regional_push_covers {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
    (map : α → Option (RegionIndex ι)) (w : α → ℝ) (d : ι → ι → ℝ) (γ : ℝ) (i : ι) :
    (∑ q ∈ Finset.univ.filter (fun q : RegionIndex ι =>
      q.1.Nonempty ∧ d q.2.1 q.2.2 < γ ∧ ∃ x ∈ q.1,d i x ≤ d q.2.1 q.2.2),
      pushRegionWeights map w q) =
    ∑ a, (map a).elim 0 (fun q =>
      if q.1.Nonempty ∧ d q.2.1 q.2.2 < γ ∧ ∃ x ∈ q.1,d i x ≤ d q.2.1 q.2.2 then w a else 0) := by
  classical
  rw [Finset.sum_filter]
  calc
    _ = ∑ q, pushRegionWeights map w q *
      (if q.1.Nonempty ∧ d q.2.1 q.2.2 < γ ∧ ∃ x ∈ q.1,d i x ≤ d q.2.1 q.2.2 then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro q _
      split <;> simp
    _ = _ := by
      rw [pushRegionWeights_sum]
      apply Finset.sum_congr rfl
      intro a _
      cases map a <;> simp [mul_ite]

theorem regional_push_cost {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
    (map : α → Option (RegionIndex ι)) (w : α → ℝ) (d : ι → ι → ℝ) (γ : ℝ) :
    regionalCoverCost d γ (pushRegionWeights map w) =
    ∑ a, (map a).elim 0 (fun q =>
      if q.1.Nonempty ∧ d q.2.1 q.2.2 < γ then w a * regionCost d γ q.1 (d q.2.1 q.2.2) else 0) := by
  classical
  unfold regionalCoverCost
  rw [Finset.sum_filter]
  calc
    _ = ∑ q, pushRegionWeights map w q *
      (if q.1.Nonempty ∧ d q.2.1 q.2.2 < γ then regionCost d γ q.1 (d q.2.1 q.2.2) else 0) := by
      apply Finset.sum_congr rfl
      intro q _
      split <;> simp
    _ = _ := by
      rw [pushRegionWeights_sum]
      apply Finset.sum_congr rfl
      intro a _
      cases map a <;> simp [mul_ite]

end MetricMinTest.Supplement

end

/- RegionProjection -/
section
open scoped BigOperators
namespace MetricMinTest.Supplement
theorem snap_partial_region {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (hd : IsPseudometric d) {Z : Finset ι} (hZ : Z.Nonempty) {r : ℝ} (hr : 0 ≤ r) :
    ∃ i j, d i j ≤ r ∧ ∀ x, (∃ z ∈ Z,d x z ≤ r) ↔ (∃ z ∈ Z,d x z ≤ d i j) := by
  classical
  let S := Finset.univ.filter (fun x => ∃ z ∈ Z,d x z ≤ r)
  have hS (x : ι) : x ∈ S ↔ ∃ z ∈ Z,d x z ≤ r := by simp [S]
  obtain ⟨z0,hz0⟩ := hZ
  have H0 : S.Nonempty := ⟨z0,(hS z0).2 ⟨z0,hz0,by simpa [hd.1] using hr⟩⟩
  let z (x : ι) : ι := if h : x ∈ S then Classical.choose ((hS x).1 h) else z0
  have Hz (x : ι) (hx : x ∈ S) : z x ∈ Z ∧ d x (z x) ≤ r := by
    unfold z
    rw [dif_pos hx]
    exact Classical.choose_spec ((hS x).1 hx)
  let a (x : ι) := d x (z x)
  obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_sup' H0 a
  refine ⟨i,z i,(Hz i hi).2,?_⟩
  intro x
  constructor
  · intro hx
    have H := (hS x).2 hx
    refine ⟨z x,(Hz x H).1,?_⟩
    change a x ≤ a i
    rw [← he]
    exact Finset.le_sup' _ H
  · rintro ⟨k,hk,h⟩
    exact ⟨k,hk,h.trans (Hz i hi).2⟩

theorem fiber_metric {ι β : Type} {d : ι → ι → ℝ} (hd : IsPseudometric d) (blk : ι → β) (t : β) :
    IsPseudometric (fun i j : RegionFiber blk t => d i j) :=
  ⟨fun i => hd.1 i, fun i j => hd.2.1 i j, fun i j k => hd.2.2 i j k⟩

theorem region_block_visibility {ι β : Type} [Fintype ι] [DecidableEq ι] [DecidableEq β]
    (d : ι → ι → ℝ) {γ r : ℝ} (hr : r < γ) (blk : ι → β)
    (hsep : ∀ i j, blk i ≠ blk j → γ ≤ d i j) (Z : Finset ι) (t : β) (x : RegionFiber blk t) :
    (∃ z ∈ Z,d x z ≤ r) ↔ ∃ z ∈ blockRegion blk Z t,d x z ≤ r := by
  classical
  constructor
  · rintro ⟨z,hz,hxz⟩
    have hz' : blk z=t := by
      by_contra! h
      have H := hsep x z (by rw [x.2]; exact Ne.symm h)
      linarith
    refine ⟨⟨z,hz'⟩, ?_, hxz⟩
    simpa [blockRegion] using hz
  · rintro ⟨z,hz,hxz⟩
    exact ⟨z,by simpa [blockRegion] using hz,hxz⟩

theorem project_region_exists {ι β : Type} [Fintype ι] [DecidableEq ι] [DecidableEq β]
    (d : ι → ι → ℝ) (hd : IsPseudometric d) {γ : ℝ} (blk : ι → β)
    (hsep : ∀ i j, blk i ≠ blk j → γ ≤ d i j)
    (q : RegionIndex ι) (hq : regionalEligible d γ q) (t : β)
    (ht : (blockRegion blk q.1 t).Nonempty) :
    ∃ p : RegionIndex (RegionFiber blk t),
      p.1 = blockRegion blk q.1 t ∧
      regionalEligible (fun i j : RegionFiber blk t => d i j) γ p ∧
      (∀ x : RegionFiber blk t, regionalCovers d γ x q ↔
        regionalCovers (fun i j : RegionFiber blk t => d i j) γ x p) ∧
      regionCost (fun i j : RegionFiber blk t => d i j) γ p.1 (d p.2.1 p.2.2) ≤
      regionCost (fun i j : RegionFiber blk t => d i j) γ (blockRegion blk q.1 t) (d q.2.1 q.2.2) := by
  classical
  let D (i j : RegionFiber blk t) := d i j
  let r := d q.2.1 q.2.2
  obtain ⟨i,j,hij,H⟩ := snap_partial_region D (fiber_metric hd blk t) ht
    (pseudo_nonnegative hd q.2.1 q.2.2)
  change D i j ≤ r at hij
  have hr : r < γ := hq.2
  refine ⟨(blockRegion blk q.1 t,i,j),rfl,⟨ht,hij.trans_lt hr⟩,?_,?_⟩
  · intro x
    have E := region_block_visibility d hr blk hsep q.1 t x
    have HH := E.trans (H x)
    exact ⟨fun hx => ⟨ht,hij.trans_lt hr,HH.1 hx.2.2⟩,
      fun hx => ⟨hq.1,hq.2,HH.2 hx.2.2⟩⟩
  · exact regionCost_radius_mono D (fiber_metric hd blk t) γ _ ht hij hr

end MetricMinTest.Supplement

end

/- RegionEmbed -/
section
open Set
open scoped BigOperators
namespace MetricMinTest.Supplement
noncomputable def embedRegion {ι β : Type} [DecidableEq ι] (blk : ι → β) (t : β)
    (p : RegionIndex (RegionFiber blk t)) : RegionIndex ι :=
  (p.1.map ⟨Subtype.val,Subtype.val_injective⟩,p.2.1.val,p.2.2.val)

theorem embedRegion_eligible {ι β : Type} [DecidableEq ι] (d : ι → ι → ℝ) (γ : ℝ)
    (blk : ι → β) (t : β) (p : RegionIndex (RegionFiber blk t)) :
    regionalEligible d γ (embedRegion blk t p) ↔
      regionalEligible (fun i j : RegionFiber blk t => d i j) γ p := by
  simp [embedRegion,regionalEligible]

theorem embedRegion_cover {ι β : Type} [DecidableEq ι] (d : ι → ι → ℝ) (γ : ℝ)
    (blk : ι → β) (t : β) (hsep : ∀ i j, blk i ≠ blk j → γ ≤ d i j)
    (p : RegionIndex (RegionFiber blk t)) (x : ι) :
    regionalCovers d γ x (embedRegion blk t p) ↔
      ∃ h : blk x=t, regionalCovers (fun i j : RegionFiber blk t => d i j) γ ⟨x,h⟩ p := by
  constructor
  · rintro ⟨hZ,hr,z,hz,hxz⟩
    obtain ⟨z',hz',rfl⟩ := Finset.mem_map.1 hz
    have H : blk x=t := by
      by_contra! h
      have hh := hsep x z' (by simpa only [z'.2] using h)
      change d x (z' : ι) ≤ d (embedRegion blk t p).2.1 (embedRegion blk t p).2.2 at hxz
      linarith
    have K := (embedRegion_eligible d γ blk t p).1 ⟨hZ,hr⟩
    exact ⟨H,K.1,K.2,z',hz',hxz⟩
  · rintro ⟨hx,hZ,hr,z,hz,hxz⟩
    have K := (embedRegion_eligible d γ blk t p).2 ⟨hZ,hr⟩
    exact ⟨K.1,K.2,z,Finset.mem_map.2 ⟨z,hz,rfl⟩,hxz⟩

theorem blockRegion_embed_self {ι β : Type} [Fintype ι] [DecidableEq ι] [DecidableEq β]
    (blk : ι → β) (t : β) (p : RegionIndex (RegionFiber blk t)) :
    blockRegion blk (embedRegion blk t p).1 t = p.1 := by
  ext j
  simp [embedRegion,blockRegion,Subtype.ext_iff]

theorem blockRegion_embed_other {ι β : Type} [Fintype ι] [DecidableEq ι] [DecidableEq β]
    (blk : ι → β) {t s : β} (hs : s ≠ t) (p : RegionIndex (RegionFiber blk t)) :
    blockRegion blk (embedRegion blk t p).1 s = ∅ := by
  ext j
  simp only [blockRegion,embedRegion,Finset.mem_filter,Finset.mem_univ,true_and,
    Finset.mem_map,Finset.notMem_empty,iff_false]
  rintro ⟨k,hk,h⟩
  change (k : ι) = j at h
  exact hs (j.2.symm.trans (h ▸ k.2))

theorem embedRegion_cost {ι β : Type} [Fintype ι] [Fintype β] [DecidableEq ι] [DecidableEq β]
    (d : ι → ι → ℝ) (hd : IsPseudometric d) (γ : ℝ)
    (blk : ι → β) (t : β) (hsep : ∀ i j, blk i ≠ blk j → γ ≤ d i j)
    (p : RegionIndex (RegionFiber blk t))
    (h : regionalEligible (fun i j : RegionFiber blk t => d i j) γ p) :
    regionCost d γ (embedRegion blk t p).1 (d p.2.1 p.2.2) =
      regionCost (fun i j : RegionFiber blk t => d i j) γ p.1 (d p.2.1 p.2.2) := by
  classical
  let r := d p.2.1 p.2.2
  let Z := (embedRegion blk t p).1
  have E : regionWorkload d γ Z r =
      regionWorkload (fun i j : RegionFiber blk t => d i j) γ p.1 r := by
    rw [regional_workload_split d hd (pseudo_nonnegative hd p.2.1 p.2.2) h.2 blk hsep Z]
    rw [Finset.sum_eq_single t]
    · rw [blockRegion_embed_self]
    · intro s _ hst
      rw [blockRegion_embed_other blk hst p,empty_regional_workload]
    · simp
  unfold regionCost regionRatio
  change regionWorkload d γ Z r * (1+Real.log ((Z.card : ℝ)*((γ-r)^2)⁻¹/regionWorkload d γ Z r)) = _
  rw [E]
  simp [Z,embedRegion,r]
end MetricMinTest.Supplement

end

/- MixedAttained -/
section
open Set
open scoped BigOperators
namespace MetricMinTest.Supplement
noncomputable def regionalUnit {ι : Type} [Fintype ι]
    (d : ι → ι → ℝ) (γ : ℝ) (q : RegionIndex ι) : ℝ :=
  regionCost d γ q.1 (d q.2.1 q.2.2)

theorem regional_unit_pos {ι : Type} [Fintype ι]
    (d : ι → ι → ℝ) (hd : IsPseudometric d) (γ : ℝ) (q : RegionIndex ι)
    (hq : regionalEligible d γ q) : 0 < regionalUnit d γ q := by
  obtain ⟨hp,hl⟩ := regionCost_ge_workload d hd γ q.1 hq.1 hq.2
  exact hp.trans_le hl

theorem regional_cover_exists {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (hd : IsPseudometric d) {γ : ℝ} (hγ : 0 < γ) :
    ∃ y : RegionIndex ι → ℝ, IsRegionalCover d γ y := by
  classical
  by_cases h : Nonempty ι
  · let i : ι := Classical.choice h
    have H : IsRCover d Finset.univ (d i i) := ⟨Finset.univ_nonempty,
      fun k => ⟨k,Finset.mem_univ _,by rw [hd.1 k,hd.1 i]⟩⟩
    obtain ⟨y,hy,_⟩ := use_one_region d γ Finset.univ i i (by rwa [hd.1]) H
    exact ⟨y,hy⟩
  · letI : IsEmpty ι := not_nonempty_iff.mp h
    exact ⟨fun _ => 0,fun _ => le_rfl,fun i => isEmptyElim i⟩

theorem mixed_attains {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (hd : IsPseudometric d) {γ : ℝ} (hγ : 0 < γ) :
    ∃ y : RegionIndex ι → ℝ, IsRegionalCover d γ y ∧
      regionalCoverCost d γ y = mixedWorkload d γ := by
  classical
  let c := regionalUnit d γ
  let w (y : RegionIndex ι → ℝ) (q : RegionIndex ι) :=
    if q.1.Nonempty ∧ d q.2.1 q.2.2 < γ then y q*c q else 0
  let v (z : RegionIndex ι → ℝ) (q : RegionIndex ι) :=
    if q.1.Nonempty ∧ d q.2.1 q.2.2 < γ then z q*(c q)⁻¹ else 0
  let A (i : ι) (q : RegionIndex ι) :=
    if q.1.Nonempty ∧ d q.2.1 q.2.2 < γ ∧ ∃ x ∈ q.1,d i x ≤ d q.2.1 q.2.2 then (c q)⁻¹ else 0
  have E1 (y : RegionIndex ι → ℝ) (i : ι) : (∑ q,w y q*A i q) =
      ∑ q ∈ Finset.univ.filter (fun q : RegionIndex ι =>
        q.1.Nonempty ∧ d q.2.1 q.2.2 < γ ∧ ∃ x ∈ q.1,d i x ≤ d q.2.1 q.2.2), y q := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hq : q.1.Nonempty ∧ d q.2.1 q.2.2 < γ ∧ ∃ x ∈ q.1,d i x ≤ d q.2.1 q.2.2
    · have hp : c q ≠ 0 := (regional_unit_pos d hd γ q ⟨hq.1,hq.2.1⟩).ne'
      simp only [A,w,hq.1,hq.2.1,hq.2.2,true_and,if_true,mul_assoc,mul_inv_cancel₀ hp,mul_one]
    · simp [A,hq]
  have E2 (z : RegionIndex ι → ℝ) (i : ι) : (∑ q,z q*A i q) =
      ∑ q ∈ Finset.univ.filter (fun q : RegionIndex ι =>
        q.1.Nonempty ∧ d q.2.1 q.2.2 < γ ∧ ∃ x ∈ q.1,d i x ≤ d q.2.1 q.2.2), v z q := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hq : q.1.Nonempty ∧ d q.2.1 q.2.2 < γ ∧ ∃ x ∈ q.1,d i x ≤ d q.2.1 q.2.2
    · simp [A,v,hq.1,hq.2.1,hq.2.2]
    · simp [A,hq]
  have w_nonneg (y : RegionIndex ι → ℝ) (hy : ∀ q, 0 ≤ y q) (q : RegionIndex ι) :
      0 ≤ w y q := by
    unfold w
    split
    next H => exact mul_nonneg (hy q) (regional_unit_pos d hd γ q H).le
    · exact le_rfl
  have v_nonneg (z : RegionIndex ι → ℝ) (hz : ∀ q, 0 ≤ z q) (q : RegionIndex ι) :
      0 ≤ v z q := by
    unfold v
    split
    next H => exact mul_nonneg (hz q) (inv_nonneg.mpr (regional_unit_pos d hd γ q H).le)
    · exact le_rfl
  have vw_cost (z : RegionIndex ι → ℝ) (hz : ∀ q, 0 ≤ z q) :
      regionalCoverCost d γ (v z) ≤ ∑ q,z q := by
    unfold regionalCoverCost
    rw [Finset.sum_filter]
    apply Finset.sum_le_sum
    intro q _
    by_cases H : q.1.Nonempty ∧ d q.2.1 q.2.2 < γ
    · have hp : c q ≠ 0 := (regional_unit_pos d hd γ q H).ne'
      change (if _ then v z q*c q else 0) ≤ _
      simp [v,H,mul_assoc,hp]
    · simpa [H] using hz q
  obtain ⟨y,hy⟩ := regional_cover_exists d hd hγ
  have hfeas (i : ι) : 1 ≤ ∑ q,w y q*A i q := (E1 y i).symm ▸ hy.2 i
  obtain ⟨z,hz,hfeas,hopt⟩ := compact_cover_minimum_rows A (w y) (w_nonneg y hy.1) hfeas
  have hvc : IsRegionalCover d γ (v z) := ⟨v_nonneg z hz,fun i => (E2 z i) ▸ hfeas i⟩
  have hLB : ∑ q,z q ≤ mixedWorkload d γ := by
    unfold mixedWorkload
    refine le_csInf ⟨regionalCoverCost d γ y,y,hy,rfl⟩ ?_
    rintro C ⟨u,hu,rfl⟩
    rw [show regionalCoverCost d γ u = ∑ q,w u q from Finset.sum_filter _ _]
    rw [hopt]
    refine csInf_le ⟨0,?_⟩ ⟨w u,w_nonneg u hu.1,rfl,fun i => (E1 u i).symm ▸ hu.2 i⟩
    rintro x ⟨a,ha,rfl,_⟩
    exact Finset.sum_nonneg fun q _ => ha q
  exact ⟨v z,hvc,le_antisymm ((vw_cost z hz).trans hLB) (mixed_le_cost d hd γ _ hvc)⟩
end MetricMinTest.Supplement

end

/- MixedSplitUpper -/
section
open scoped BigOperators
namespace MetricMinTest.Supplement
theorem mixed_split_le {ι β : Type} [Fintype ι] [Fintype β] [DecidableEq ι] [DecidableEq β]
    (d : ι → ι → ℝ) (hd : IsPseudometric d) {γ : ℝ} (hγ : 0 < γ)
    (blk : ι → β) (hsep : ∀ i j, blk i ≠ blk j → γ ≤ d i j) :
    mixedWorkload d γ ≤ ∑ t : β, mixedWorkload (fun i j : RegionFiber blk t => d i j) γ := by
  classical
  let D (t : β) (i j : RegionFiber blk t) := d i j
  have K (t : β) := mixed_attains (D t) (fiber_metric hd blk t) hγ
  choose y hy hcost using K
  let S := Σ t : β, RegionIndex (RegionFiber blk t)
  let w (a : S) := y a.1 a.2
  let π (a : S) : Option (RegionIndex ι) :=
    if regionalEligible (D a.1) γ a.2 then some (embedRegion blk a.1 a.2) else none
  let Y := pushRegionWeights π w
  have hY : IsRegionalCover d γ Y := by
    refine ⟨pushRegionWeights_nonneg _ _ (fun a => (hy a.1).1 a.2),?_⟩
    intro x
    unfold Y
    rw [regional_push_covers]
    let t := blk x
    have H := (hy t).2 ⟨x,rfl⟩
    rw [Finset.sum_filter] at H
    refine H.trans_eq ?_
    rw [Fintype.sum_sigma]
    rw [Finset.sum_eq_single t]
    · apply Finset.sum_congr rfl
      intro p _
      have E :
          (p.1.Nonempty ∧ d p.2.1 p.2.2 < γ ∧ ∃ z ∈ p.1,d x z ≤ d p.2.1 p.2.2) ↔
            regionalCovers d γ x (embedRegion blk t p) := by
        rw [embedRegion_cover d γ blk t hsep p x]
        constructor
        · intro H
          exact ⟨rfl,H⟩
        · rintro ⟨h,H⟩
          exact H
      by_cases h : regionalEligible (D t) γ p
      · have π' : π ⟨t,p⟩ = some (embedRegion blk t p) := by simp [π,h]
        rw [π']
        have F := E
        change (if p.1.Nonempty ∧ d p.2.1 p.2.2 < γ ∧ ∃ z ∈ p.1,d x z ≤ d p.2.1 p.2.2
            then y t p else 0) = (if _ then y t p else 0)
        by_cases H : p.1.Nonempty ∧ d p.2.1 p.2.2 < γ ∧ ∃ z ∈ p.1,d x z ≤ d p.2.1 p.2.2
        · have HP := F.1 H
          simp only [regionalCovers] at HP
          simp only [if_pos H,if_pos HP]
        · have HP : ¬ regionalCovers d γ x (embedRegion blk t p) := fun H' => H (F.2 H')
          simp only [regionalCovers] at HP
          simp only [if_neg H,if_neg HP]
      · have π' : π ⟨t,p⟩ = none := by simp [π,h]
        rw [π']
        have H : ¬(p.1.Nonempty ∧ D t p.2.1 p.2.2 < γ ∧ ∃ z ∈ p.1,D t ⟨x,rfl⟩ z ≤ D t p.2.1 p.2.2) :=
          fun H => h ⟨H.1,H.2.1⟩
        rw [if_neg H,Option.elim_none]
    · intro s _ hst
      apply Finset.sum_eq_zero
      intro p _
      by_cases h : regionalEligible (D s) γ p
      · have π' : π ⟨s,p⟩ = some (embedRegion blk s p) := by simp [π,h]
        rw [π']
        have H : ¬ regionalCovers d γ x (embedRegion blk s p) := by
          intro H
          obtain ⟨hh,_⟩ := (embedRegion_cover d γ blk s hsep p x).1 H
          exact hst hh.symm
        simp only [regionalCovers] at H
        rw [Option.elim_some,if_neg H]
      · have π' : π ⟨s,p⟩ = none := by simp [π,h]
        simp [π']
    · simp
  refine (mixed_le_cost d hd γ Y hY).trans_eq ?_
  unfold Y
  rw [regional_push_cost,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro t _
  rw [← hcost t]
  unfold regionalCoverCost
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : regionalEligible (D t) γ p
  · have H : p.1.Nonempty ∧ d p.2.1 p.2.2 < γ := h
    have π' : π ⟨t,p⟩ = some (embedRegion blk t p) := by simp [π,h]
    have HE := (embedRegion_eligible d γ blk t p).2 h
    simp only [regionalEligible] at HE
    rw [π',Option.elim_some,if_pos HE,if_pos H]
    change y t p * regionCost d γ (embedRegion blk t p).1 (d p.2.1 p.2.2) =
      y t p * regionCost (D t) γ p.1 (d p.2.1 p.2.2)
    rw [embedRegion_cost d hd γ blk t hsep p h]
  · have H : ¬ (p.1.Nonempty ∧ D t p.2.1 p.2.2 < γ) := h
    have π' : π ⟨t,p⟩ = none := by simp [π,h]
    rw [π',Option.elim_none,if_neg H]
end MetricMinTest.Supplement

end

/- MixedSplitLower -/
section
open scoped BigOperators
namespace MetricMinTest.Supplement
theorem mixed_split_ge {ι β : Type} [Fintype ι] [Fintype β] [DecidableEq ι] [DecidableEq β]
    (d : ι → ι → ℝ) (hd : IsPseudometric d) {γ : ℝ} (hγ : 0 < γ)
    (blk : ι → β) (hsep : ∀ i j, blk i ≠ blk j → γ ≤ d i j) :
    (∑ t : β, mixedWorkload (fun i j : RegionFiber blk t => d i j) γ) ≤ mixedWorkload d γ := by
  classical
  let D (t : β) (i j : RegionFiber blk t) := d i j
  obtain ⟨y,hy,hyc⟩ := mixed_attains d hd hγ
  rw [← hyc]
  let π (t : β) (q : RegionIndex ι) : Option (RegionIndex (RegionFiber blk t)) :=
    if h : regionalEligible d γ q ∧ (blockRegion blk q.1 t).Nonempty then
      some (Classical.choose (project_region_exists d hd blk hsep q h.1 t h.2))
    else none
  let Y (t : β) := pushRegionWeights (π t) y
  have E (t : β) (q : RegionIndex ι)
      (h : regionalEligible d γ q ∧ (blockRegion blk q.1 t).Nonempty) :
      ∃ p, π t q = some p ∧
        regionalEligible (D t) γ p ∧
        (∀ x : RegionFiber blk t, regionalCovers d γ x q ↔ regionalCovers (D t) γ x p) ∧
        regionCost (D t) γ p.1 (d p.2.1 p.2.2) ≤
          regionCost (D t) γ (blockRegion blk q.1 t) (d q.2.1 q.2.2) := by
    obtain ⟨_,he,hc,hcost⟩ := Classical.choose_spec (project_region_exists d hd blk hsep q h.1 t h.2)
    exact ⟨_,by simp [π,h],he,hc,hcost⟩
  have hY (t : β) : IsRegionalCover (D t) γ (Y t) := by
    refine ⟨pushRegionWeights_nonneg _ _ hy.1,?_⟩
    intro x
    unfold Y
    rw [regional_push_covers]
    refine (hy.2 x).trans_eq ?_
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro q _
    by_cases h : regionalEligible d γ q ∧ (blockRegion blk q.1 t).Nonempty
    · obtain ⟨p,hp,he,hc,_⟩ := E t q h
      rw [hp]
      have HH := hc x
      by_cases hg : regionalCovers d γ x q
      · have hb := HH.1 hg
        simp only [regionalCovers] at hg hb
        simp only [Option.elim_some, if_pos hg, if_pos hb]
      · have hb : ¬ regionalCovers (D t) γ x p := fun H => hg (HH.2 H)
        simp only [regionalCovers] at hg hb
        simp only [Option.elim_some, if_neg hg, if_neg hb]
    · have hp : π t q = none := by simp [π,h]
      have ng : ¬ regionalCovers d γ x q := by
        intro hg
        have HH := (region_block_visibility d hg.2.1 blk hsep q.1 t x).1 hg.2.2
        obtain ⟨z,hz,_⟩ := HH
        exact h ⟨⟨hg.1,hg.2.1⟩,⟨z,hz⟩⟩
      simp only [regionalCovers] at ng
      simp [hp,ng]
  have hcost (q : RegionIndex ι) :
      (∑ t : β, (π t q).elim 0 (fun p =>
        if p.1.Nonempty ∧ d p.2.1 p.2.2 < γ then y q*regionCost (D t) γ p.1 (d p.2.1 p.2.2) else 0)) ≤
      if q.1.Nonempty ∧ d q.2.1 q.2.2 < γ then y q * regionCost d γ q.1 (d q.2.1 q.2.2) else 0 := by
    by_cases hq : regionalEligible d γ q
    · have HQ : q.1.Nonempty ∧ d q.2.1 q.2.2 < γ := hq
      rw [if_pos HQ]
      have B := regional_cost_split_lower d hd (pseudo_nonnegative hd q.2.1 q.2.2) hq.2 blk hsep q.1 hq.1
      refine le_trans ?_ (mul_le_mul_of_nonneg_left B (hy.1 q))
      rw [Finset.mul_sum,Finset.sum_filter]
      apply Finset.sum_le_sum
      intro t _
      by_cases ht : (blockRegion blk q.1 t).Nonempty
      · obtain ⟨p,hp,he,_,hc⟩ := E t q ⟨hq,ht⟩
        have H' : p.1.Nonempty ∧ d p.2.1 p.2.2 < γ := he
        simp only [hp,Option.elim_some,ht,H',if_true]
        exact mul_le_mul_of_nonneg_left hc (hy.1 q)
      · simp [π,ht]
    · have HQ : ¬ (q.1.Nonempty ∧ d q.2.1 q.2.2 < γ) := hq
      simp [π,hq,HQ]
  calc
    _ ≤ ∑ t : β, regionalCoverCost (D t) γ (Y t) :=
      Finset.sum_le_sum fun t _ => mixed_le_cost (D t) (fiber_metric hd blk t) γ (Y t) (hY t)
    _ = ∑ q : RegionIndex ι, ∑ t : β, (π t q).elim 0 (fun p =>
        if p.1.Nonempty ∧ d p.2.1 p.2.2 < γ then y q*regionCost (D t) γ p.1 (d p.2.1 p.2.2) else 0) := by
      simp_rw [Y,regional_push_cost]
      rw [Finset.sum_comm]
    _ ≤ _ := by
      unfold regionalCoverCost
      rw [Finset.sum_filter]
      exact Finset.sum_le_sum fun q _ => hcost q
end MetricMinTest.Supplement

end

/- RegionalRelabel -/
section

open Set
open scoped BigOperators

namespace MetricMinTest.Supplement

def pullMetric {α β : Type} (e : α ≃ β) (d : β → β → ℝ) (i j : α) := d (e i) (e j)

theorem pull_metric_pseudo {α β : Type} (e : α ≃ β) (d : β → β → ℝ) (h : IsPseudometric d) :
    IsPseudometric (pullMetric e d) :=
  ⟨fun i => h.1 _,fun i j => h.2.1 _ _,fun i j k => h.2.2 _ _ _⟩

theorem pull_regionWorkload {α β : Type} [Fintype α] [Fintype β]
    (e : α ≃ β) (d : β → β → ℝ) (γ r : ℝ) (Z : Finset α) :
    regionWorkload (pullMetric e d) γ Z r = regionWorkload d γ (e.finsetCongr Z) r := by
  classical
  unfold regionWorkload
  congr 1
  ext W
  constructor
  · rintro ⟨w,hw,hM,hF⟩
    refine ⟨fun j => w (e.symm j),fun j => hw _,?_,?_⟩
    · exact (e.symm.sum_comp w).trans hM
    · intro z hz
      have hz' : e.symm z ∈ Z := by
        simpa [Equiv.finsetCongr_apply,Finset.mem_map,Equiv.apply_eq_iff_eq_symm_apply] using hz
      have H := hF (e.symm z) hz'
      have J := e.sum_comp (fun j => w (e.symm j) * (max (γ-r-d z j) 0)^2)
      change 1 ≤ _
      rw [← J]
      simpa only [e.symm_apply_apply,e.apply_symm_apply,pullMetric] using H
  · rintro ⟨w,hw,hM,hF⟩
    refine ⟨fun j => w (e j),fun j => hw _,(e.sum_comp w).trans hM,?_⟩
    intro z hz
    have H := hF (e z) (by simp [hz])
    have J := e.sum_comp (fun j => w j*(max (γ-r-d (e z) j) 0)^2)
    exact H.trans_eq J.symm

theorem pull_info {α β : Type} [Fintype α] [Fintype β]
    (e : α ≃ β) (d : β → β → ℝ) (γ : ℝ) :
    infoWorkload (pullMetric e d) γ = infoWorkload d γ := by
  rw [info_as_zero_region,info_as_zero_region,pull_regionWorkload]
  simp

theorem pull_regionRatio {α β : Type} [Fintype α] [Fintype β]
    (e : α ≃ β) (d : β → β → ℝ) (γ r : ℝ) (Z : Finset α) :
    regionRatio (pullMetric e d) γ Z r = regionRatio d γ (e.finsetCongr Z) r := by
  unfold regionRatio
  rw [pull_regionWorkload]
  simp

theorem pull_regionCost {α β : Type} [Fintype α] [Fintype β]
    (e : α ≃ β) (d : β → β → ℝ) (γ r : ℝ) (Z : Finset α) :
    regionCost (pullMetric e d) γ Z r = regionCost d γ (e.finsetCongr Z) r := by
  unfold regionCost
  rw [pull_regionWorkload,pull_regionRatio]

theorem pull_IsRCover {α β : Type}
    (e : α ≃ β) (d : β → β → ℝ) (Z : Finset α) (r : ℝ) :
    IsRCover (pullMetric e d) Z r ↔ IsRCover d (e.finsetCongr Z) r := by
  classical
  constructor
  · intro H
    refine ⟨by simpa using H.1,?_⟩
    intro i
    obtain ⟨z,hz,hD⟩ := H.2 (e.symm i)
    exact ⟨e z,by simp [hz],by simpa only [pullMetric,e.apply_symm_apply] using hD⟩
  · intro H
    refine ⟨by simpa using H.1,?_⟩
    intro i
    obtain ⟨z,hz,hD⟩ := H.2 (e i)
    refine ⟨e.symm z,?_,by simpa only [pullMetric,e.apply_symm_apply] using hD⟩
    simpa [Equiv.finsetCongr_apply,Finset.mem_map,Equiv.apply_eq_iff_eq_symm_apply] using hz

theorem pull_single {α β : Type} [Fintype α] [Fintype β]
    (e : α ≃ β) (d : β → β → ℝ) (γ lam : ℝ) :
    singleCoverInf (pullMetric e d) γ lam = singleCoverInf d γ lam := by
  unfold singleCoverInf
  congr 1
  ext W
  constructor
  · rintro ⟨Z,r,hr,hrγ,hC,hW⟩
    exact ⟨e.finsetCongr Z,r,hr,hrγ,(pull_IsRCover e d Z r).1 hC,
      by simpa only [pull_regionWorkload,pull_regionRatio] using hW⟩
  · rintro ⟨Z,r,hr,hrγ,hC,hW⟩
    let U := e.finsetCongr.symm Z
    have E : e.finsetCongr U = Z := e.finsetCongr.apply_symm_apply Z
    refine ⟨U,r,hr,hrγ,(pull_IsRCover e d U r).2 (E.symm ▸ hC),?_⟩
    rwa [pull_regionWorkload,pull_regionRatio,E]

theorem pull_cert {α β : Type} [Fintype α] [Fintype β]
    (e : α ≃ β) (d : β → β → ℝ) (γ : ℝ) :
    certWorkload (pullMetric e d) γ = certWorkload d γ := by
  classical
  let f := e.prodCongr e
  have HC (u : β × β → ℝ) (i : α) :
      (∑ p with pullMetric e d p.1 p.2 < γ ∧ pullMetric e d i p.1 ≤ pullMetric e d p.1 p.2,u (f p)) =
        ∑ p with d p.1 p.2 < γ ∧ d (e i) p.1 ≤ d p.1 p.2,u p := by
    rw [Finset.sum_filter,Finset.sum_filter]
    exact f.sum_comp (fun p => if d p.1 p.2 < γ ∧ d (e i) p.1 ≤ d p.1 p.2 then u p else 0)
  have HI (u : β × β → ℝ) :
      (∑ p with pullMetric e d p.1 p.2 < γ, u (f p)*((γ-pullMetric e d p.1 p.2)^2)⁻¹) =
        ∑ p with d p.1 p.2 < γ, u p*((γ-d p.1 p.2)^2)⁻¹ := by
    rw [Finset.sum_filter,Finset.sum_filter]
    exact f.sum_comp (fun p => if d p.1 p.2 < γ then u p*((γ-d p.1 p.2)^2)⁻¹ else 0)
  have E (u : β × β → ℝ) :
      IsBallCover (pullMetric e d) γ (u ∘ f) ↔ IsBallCover d γ u := by
    constructor
    · intro H
      refine ⟨fun p => by simpa [Function.comp_def] using H.1 (f.symm p),?_⟩
      intro i
      have U := H.2 (e.symm i)
      change 1 ≤ ∑ p with _,u (f p) at U
      rw [HC,e.apply_symm_apply] at U
      exact U
    · intro H
      refine ⟨fun p => H.1 (f p),?_⟩
      intro i
      exact (H.2 (e i)).trans_eq (HC u i).symm
  unfold certWorkload
  congr 1
  ext W
  constructor
  · rintro ⟨y,h0,hW,h1⟩
    let u := y ∘ f.symm
    have P : u ∘ f = y := by funext p; simp [u,Function.comp_def]
    have K := (E u).1 (P.symm ▸ (show IsBallCover (pullMetric e d) γ y from ⟨h0,h1⟩))
    refine ⟨u,K.1,?_,K.2⟩
    have H := HI u
    change (∑ p with pullMetric e d p.1 p.2 < γ, (u ∘ f) p*((γ-pullMetric e d p.1 p.2)^2)⁻¹) = _ at H
    rw [P] at H
    exact H.symm.trans hW
  · rintro ⟨u,h0,hW,h1⟩
    have K := (E u).2 ⟨h0,h1⟩
    exact ⟨u ∘ f,K.1,(HI u).trans hW,K.2⟩

theorem pull_mixed {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (d : β → β → ℝ) (γ : ℝ) :
    mixedWorkload (pullMetric e d) γ = mixedWorkload d γ := by
  classical
  let f := e.finsetCongr.prodCongr (e.prodCongr e)
  have C (i : α) (q : RegionIndex α) :
      regionalCovers (pullMetric e d) γ i q ↔ regionalCovers d γ (e i) (f q) := by
    change (q.1.Nonempty ∧ d (e q.2.1) (e q.2.2) < γ ∧ ∃ z ∈ q.1,d (e i) (e z) ≤ d (e q.2.1) (e q.2.2)) ↔
      (e.finsetCongr q.1).Nonempty ∧ d (e q.2.1) (e q.2.2) < γ ∧
        ∃ z ∈ e.finsetCongr q.1,d (e i) z ≤ d (e q.2.1) (e q.2.2)
    simp only [Equiv.finsetCongr_apply,Finset.map_nonempty,Finset.mem_map,Equiv.toEmbedding_apply]
    apply and_congr_right
    intro _
    apply and_congr_right
    intro _
    constructor
    · rintro ⟨z,hz,hD⟩
      exact ⟨e z,⟨z,hz,rfl⟩,hD⟩
    · rintro ⟨z,⟨t,ht,rfl⟩,hz⟩
      exact ⟨t,ht,hz⟩
  have E (u : RegionIndex β → ℝ) :
      IsRegionalCover (pullMetric e d) γ (u ∘ f) ↔ IsRegionalCover d γ u := by
    have D (i : α) :
        (∑ q : RegionIndex α with q.1.Nonempty ∧ pullMetric e d q.2.1 q.2.2 < γ ∧
          ∃ z ∈ q.1,pullMetric e d i z ≤ pullMetric e d q.2.1 q.2.2, u (f q)) =
          ∑ q : RegionIndex β with q.1.Nonempty ∧ d q.2.1 q.2.2 < γ ∧
            ∃ z ∈ q.1,d (e i) z ≤ d q.2.1 q.2.2,u q := by
      rw [Finset.sum_filter,Finset.sum_filter]
      have E (q : RegionIndex α) : (q.1.Nonempty ∧ pullMetric e d q.2.1 q.2.2 < γ ∧
          ∃ z ∈ q.1,pullMetric e d i z ≤ pullMetric e d q.2.1 q.2.2) ↔
          ((f q).1.Nonempty ∧ d (f q).2.1 (f q).2.2 < γ ∧
            ∃ z ∈ (f q).1,d (e i) z ≤ d (f q).2.1 (f q).2.2) := C i q
      simp_rw [E]
      exact f.sum_comp (fun q => if q.1.Nonempty ∧ d q.2.1 q.2.2 < γ ∧
        ∃ z ∈ q.1,d (e i) z ≤ d q.2.1 q.2.2 then u q else 0)
    constructor
    · intro H
      refine ⟨fun q => by simpa [Function.comp_def] using H.1 (f.symm q),?_⟩
      intro i
      have U := H.2 (e.symm i)
      simp only [Function.comp_def] at U
      rw [D,e.apply_symm_apply] at U
      exact U
    · intro H
      exact ⟨fun q => H.1 (f q),fun i => (H.2 (e i)).trans_eq (D i).symm⟩
  have M (u : RegionIndex β → ℝ) :
      regionalCoverCost (pullMetric e d) γ (u ∘ f) = regionalCoverCost d γ u := by
    unfold regionalCoverCost
    rw [Finset.sum_filter,Finset.sum_filter]
    have J (q : RegionIndex α) :
        (q.1.Nonempty ∧ (pullMetric e d) q.2.1 q.2.2 < γ) ↔
        ((f q).1.Nonempty ∧ d (f q).2.1 (f q).2.2 < γ) := by
      change (q.1.Nonempty ∧ d (e q.2.1) (e q.2.2) < γ) ↔
        ((e.finsetCongr q.1).Nonempty ∧ d (e q.2.1) (e q.2.2) < γ)
      simp
    have H (q : RegionIndex α) :
        regionCost (pullMetric e d) γ q.1 ((pullMetric e d) q.2.1 q.2.2) =
          regionCost d γ (f q).1 (d (f q).2.1 (f q).2.2) := pull_regionCost e d γ _ _
    simp only [Function.comp_def,H]
    simp_rw [J]
    exact f.sum_comp (fun q => if q.1.Nonempty ∧ d q.2.1 q.2.2 < γ then
      u q * regionCost d γ q.1 (d q.2.1 q.2.2) else 0)
  unfold mixedWorkload
  congr 1
  ext W
  constructor
  · rintro ⟨y,hy,rfl⟩
    let u := y ∘ f.symm
    have P : u ∘ f = y := by funext p; simp [u,Function.comp_def]
    exact ⟨u,(E u).1 (P.symm ▸ hy), (M u).symm.trans (congrArg (regionalCoverCost (pullMetric e d) γ) P)⟩
  · rintro ⟨u,hu,rfl⟩
    exact ⟨u ∘ f,(E u).2 hu,M u⟩

end MetricMinTest.Supplement

end

/- SymmetricMixedOptimum -/
section
open Set
open scoped BigOperators
namespace MetricMinTest.Supplement
theorem regional_density_lower {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (γ c : ℝ) (hc : 0 ≤ c)
    (hγ : 0 < γ) (hd : IsPseudometric d)
    (hcost : ∀ q : RegionIndex ι, regionalEligible d γ q →
      c * regionCard d q.1 (d q.2.1 q.2.2) ≤ regionCost d γ q.1 (d q.2.1 q.2.2)) :
    c * (Fintype.card ι : ℝ) ≤ mixedWorkload d γ := by
  classical
  unfold mixedWorkload
  apply le_csInf
  · let i : ι := Classical.arbitrary ι
    have H : IsRCover d Finset.univ (d i i) := ⟨Finset.univ_nonempty,
      fun k => ⟨k,Finset.mem_univ _,by rw [hd.1 k,hd.1 i]⟩⟩
    obtain ⟨y,hy,_⟩ := use_one_region d γ Finset.univ i i (by rwa [hd.1]) H
    exact ⟨regionalCoverCost d γ y,y,hy,rfl⟩
  · rintro C ⟨y,hy,rfl⟩
    have T : (Fintype.card ι : ℝ) ≤
        ∑ q : RegionIndex ι, if q.1.Nonempty ∧ d q.2.1 q.2.2 < γ
          then y q * regionCard d q.1 (d q.2.1 q.2.2) else 0 := by
      calc
        _ = ∑ _i : ι, (1:ℝ) := by simp
        _ ≤ ∑ i : ι, ∑ q : RegionIndex ι,
          if q.1.Nonempty ∧ d q.2.1 q.2.2 < γ ∧ ∃ z ∈ q.1, d i z ≤ d q.2.1 q.2.2
          then y q else 0 := by
          apply Finset.sum_le_sum
          intro i _
          simpa only [← Finset.sum_filter] using hy.2 i
        _ = _ := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro q _
          by_cases hq : q.1.Nonempty ∧ d q.2.1 q.2.2 < γ
          · simp only [hq.1,hq.2,true_and,if_true,regionCard,Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            split <;> simp
          · have K (i : ι) :
              ¬(q.1.Nonempty ∧ d q.2.1 q.2.2 < γ ∧ ∃ z ∈ q.1, d i z ≤ d q.2.1 q.2.2) :=
              fun H => hq ⟨H.1,H.2.1⟩
            simp [hq,K]
    refine (mul_le_mul_of_nonneg_left T hc).trans ?_
    unfold regionalCoverCost
    rw [Finset.mul_sum,Finset.sum_filter]
    apply Finset.sum_le_sum
    intro q _
    by_cases hq : q.1.Nonempty ∧ d q.2.1 q.2.2 < γ
    · simp only [hq.1,hq.2,true_and,if_true]
      calc
        _ = y q * (c*regionCard d q.1 (d q.2.1 q.2.2)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hcost q hq) (hy.1 q)
    · simp [hq]

theorem symmetric_regional_floor {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (hd : IsPseudometric d) (ht : HasTransitiveIsometries d)
    {γ : ℝ} (hγ : 0 < γ) (hsep : ∀ i j, i ≠ j → γ/2 ≤ d i j) (i : ι) :
    min (certWorkload d γ)
      (infoWorkload d γ * (1+Real.log ((∑ j,gap d γ i j)/γ^2))) ≤ mixedWorkload d γ := by
  classical
  let S := ∑ j, gap d γ i j
  let n : ℝ := Fintype.card ι
  let A := (1+Real.log (S/γ^2))/S
  let c := min (certWorkload d γ/n) A
  have n0 : 0 < n := by dsimp [n]; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card ι)
  have S0 : 0 < S := radial_row_pos d hd hγ i
  have hg : 0 < γ^2 := pow_pos hγ _
  have gS : γ^2 ≤ S := by
    have H := Finset.single_le_sum (f := fun j => gap d γ i j)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    simpa [S,gap,hd.1,hγ.le] using H
  have Alog : 0 ≤ Real.log (S/γ^2) := Real.log_nonneg ((one_le_div hg).2 gS)
  have hc : 0 ≤ c := le_min (div_nonneg (by
    obtain ⟨y,hy,he⟩ := cover_attains d hd hγ
    rw [← he]
    exact Finset.sum_nonneg fun q _ => mul_nonneg (hy.1 q) (by positivity)) n0.le)
    (div_nonneg (by linarith) S0.le)
  have E : c*n = min (certWorkload d γ) (infoWorkload d γ*(1+Real.log (S/γ^2))) := by
    have EX : A*n = infoWorkload d γ*(1+Real.log (S/γ^2)) := by
      rw [symmetric_info_exact d hd ht hγ i]
      change (1+Real.log (S/γ^2))/S*n = n/S*(1+Real.log (S/γ^2))
      ring
    let F := certWorkload d γ
    have EY : (F/n)*n=F := div_mul_cancel₀ _ n0.ne'
    change min (F/n) A*n = min F _
    rcases le_total (F/n) A with h | h
    · rw [min_eq_left h,EY,min_eq_left]
      exact EY ▸ EX ▸ mul_le_mul_of_nonneg_right h n0.le
    · rw [min_eq_right h,EX,min_eq_right]
      exact EY ▸ EX ▸ mul_le_mul_of_nonneg_right h n0.le
  rw [← E]
  apply regional_density_lower d γ c hc hγ hd
  intro q hq
  let r := d q.2.1 q.2.2
  have hr0 : 0 ≤ r := pseudo_nonnegative hd q.2.1 q.2.2
  have hr : r < γ := hq.2
  have hz : q.1.Nonempty := hq.1
  have Z0 : 0 < (q.1.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hz
  change c * regionCard d q.1 r ≤ regionCost d γ q.1 r
  by_cases small : r < γ/2
  · rw [small_radius_card d hd hr0 small hsep]
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) Z0.le).trans ?_
    let h₁ := (q.1.card : ℝ)/S
    let M₁ := (q.1.card : ℝ)/γ^2
    let M₂ := (q.1.card : ℝ)*((γ-r)^2)⁻¹
    have h₁p : 0 < h₁ := div_pos Z0 S0
    have h12 : h₁ ≤ regionWorkload d γ q.1 r := row_upper_subregion d hd ht hγ hr0 hr q.1 i
    have h1M : h₁ ≤ M₁ := div_le_div_of_nonneg_left Z0.le hg gS
    have M12 : M₁ ≤ M₂ := by
      unfold M₁ M₂
      rw [div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_left _ Z0.le
      have hh : (γ-r)^2 ≤ γ^2 := pow_le_pow_left₀ (sub_pos.mpr hr).le (by linarith) _
      exact (inv_le_inv₀ hg (pow_pos (sub_pos.mpr hr) _)).2 hh
    have P := regionWorkload_cost_conditions d γ r q.1 hz hr hd.1 (pseudo_nonnegative hd)
    have h2M : regionWorkload d γ q.1 r ≤ M₂ := by
      simpa only [one_mul, M₂, regionRatio] using (le_div_iff₀ P.1).1 P.2.2
    have K := log_cost_mono h₁p h12 M12 h1M h2M
    unfold h₁ M₁ at K
    have E' : ((q.1.card : ℝ)/γ^2)/((q.1.card : ℝ)/S)=S/γ^2 := by
      field_simp [Z0.ne',S0.ne',hγ.ne']
    rw [E'] at K
    unfold regionCost regionRatio
    calc
      A*(q.1.card : ℝ) = ((q.1.card : ℝ)/S)*(1+Real.log (S/γ^2)) := by unfold A; ring
      _ ≤ _ := K
  · rw [large_radius_region_cost d hd (le_of_not_gt small) hr hsep q.1 hz]
    have Hp : 0 < radialCount d q.2.1 r := radial_count_pos d hd hr0 _
    have HH : certWorkload d γ/n ≤ ((γ-r)^2)⁻¹/radialCount d q.2.1 r := by
      apply (div_le_iff₀ n0).2
      have B := symmetric_ball_density d hd ht q.2.1 q.2.2 hr
      simpa only [n,r,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using B
    calc
      _ ≤ c*((q.1.card : ℝ)*radialCount d q.2.1 r) :=
        mul_le_mul_of_nonneg_left (region_card_le_sum_balls d hd ht q.1 r q.2.1) hc
      _ ≤ (((γ-r)^2)⁻¹/radialCount d q.2.1 r)*((q.1.card : ℝ)*radialCount d q.2.1 r) :=
        mul_le_mul_of_nonneg_right ((min_le_left _ _).trans HH) (mul_nonneg Z0.le Hp.le)
      _ = _ := by field_simp [Hp.ne']

theorem symmetric_regional_upper {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (hd : IsPseudometric d) (ht : HasTransitiveIsometries d)
    {γ : ℝ} (hγ : 0 < γ) (i : ι) :
    mixedWorkload d γ ≤ min (certWorkload d γ)
      (infoWorkload d γ * (1+Real.log ((∑ j,gap d γ i j)/γ^2))) := by
  classical
  apply le_min (mixed_le_ball_cost d hd hγ)
  have H : IsRCover d Finset.univ (d i i) := ⟨Finset.univ_nonempty,
      fun k => ⟨k,Finset.mem_univ _,by rw [hd.1 k,hd.1 i]⟩⟩
  obtain ⟨y,hy,he⟩ := use_one_region d γ Finset.univ i i (by rwa [hd.1]) H
  refine ((mixed_le_cost d hd γ y hy).trans_eq he).trans_eq ?_
  have hW : regionWorkload d γ Finset.univ 0 = infoWorkload d γ := by
    unfold regionWorkload infoWorkload
    simp
  rw [hd.1,regionCost,regionRatio,hW]
  congr 2
  rw [symmetric_info_exact d hd ht hγ i]
  simp only [Finset.card_univ,sub_zero]
  have n0 : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have S0 := radial_row_pos d hd hγ i
  field_simp [n0.ne',S0.ne',hγ.ne']

end MetricMinTest.Supplement

end

/- CriticalRegional -/
section
open scoped BigOperators
namespace MetricMinTest
namespace RegionalGeometry
private theorem lev_le_iff_agree {m b : ℕ} (x y : Fin m → Fin b) (t : ℕ) :
    lev x y ≤ t ↔ ∀ i : Fin m, t ≤ (i:ℕ) → x i = y i := by
  constructor
  · intro H i hi
    by_contra e
    unfold lev at H
    have B : (i:ℕ)+1 ≤ (Finset.univ.filter (fun j => x j ≠ y j)).sup (fun j => (j:ℕ)+1) :=
      Finset.le_sup (f := fun j : Fin m => (j:ℕ)+1) (by simp [e])
    omega
  · intro H
    unfold lev
    apply Finset.sup_le
    intro i hi
    have e := (Finset.mem_filter.mp hi).2
    exact Nat.succ_le_iff.mpr (lt_of_not_ge (fun h => e (H i h)))

private theorem lev_symm_exact {m b : ℕ} (x y : Fin m → Fin b) : lev x y = lev y x := by
  unfold lev
  congr 1
  ext i
  simp [ne_comm]

private theorem lev_self_exact {m b : ℕ} (x : Fin m → Fin b) : lev x x = 0 := by
  simp [lev]

private theorem lev_eq_zero_iff {m b : ℕ} {x y : Fin m → Fin b} : lev x y = 0 ↔ x = y := by
  constructor
  · intro H
    funext i
    exact (lev_le_iff_agree x y 0).1 H.le i (Nat.zero_le _)
  · rintro rfl
    exact lev_self_exact _

private theorem lev_triangle_exact {m b : ℕ} (x y z : Fin m → Fin b) :
    lev x z ≤ max (lev x y) (lev y z) := by
  apply (lev_le_iff_agree _ _ _).2
  intro i hi
  exact ((lev_le_iff_agree x y _).1 le_rfl i ((le_max_left _ _).trans hi)).trans
    ((lev_le_iff_agree y z _).1 le_rfl i ((le_max_right _ _).trans hi))

private theorem lev_le_depth {m b : ℕ} (x y : Fin m → Fin b) : lev x y ≤ m :=
  (lev_le_iff_agree _ _ _).2 fun i hi => (not_le_of_gt i.isLt hi).elim

private noncomputable def criticalDistance (γ : ℝ) (t : ℕ) : ℝ :=
  γ - geomProfile 4 (1/2) γ t

private theorem criticalDistance_strictMono {γ : ℝ} (hγ : 0 < γ) : StrictMono (criticalDistance γ) := by
  intro s t H
  have E : (s:ℝ) < t := by exact_mod_cast H
  have H' : -((1/2:ℝ)*(t:ℝ)) < -((1/2:ℝ)*(s:ℝ)) := by linarith
  have B := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : 1<(4:ℝ)) H'
  have A := mul_lt_mul_of_pos_left B hγ
  change γ - γ * (4:ℝ) ^ (-((1/2:ℝ)*(s:ℝ))) <
      γ - γ * (4:ℝ) ^ (-((1/2:ℝ)*(t:ℝ)))
  linarith

private theorem criticalDistance_zero (γ : ℝ) : criticalDistance γ 0 = 0 := by
  norm_num [criticalDistance,geomProfile,Real.rpow_zero]

private theorem dm_criticalDistance (m : ℕ) (γ : ℝ) (x y : Fin m → Fin 4) :
    dm m γ x y = criticalDistance γ (lev x y) := by
  simp [dm,geomMetric,gapMetric,criticalDistance,geomProfile]


private theorem dm_below_margin {m : ℕ} {γ : ℝ} (hγ : 0 < γ) (x y : Fin m → Fin 4) :
    dm m γ x y < γ := by
  rw [dm_criticalDistance]
  unfold criticalDistance geomProfile
  have P : 0 < γ * (4:ℝ) ^ (-((1/2:ℝ)*(lev x y:ℝ))) :=
    mul_pos hγ (Real.rpow_pos_of_pos (by norm_num) _)
  linarith

private theorem critical_gap_sq {m : ℕ} {γ : ℝ} (hγ : 0 < γ) (x y : Fin m → Fin 4) :
    (max (γ-dm m γ x y) 0)^2 = γ^2 / (4:ℝ)^lev x y := by
  rw [max_eq_left (sub_nonneg.mpr (dm_below_margin hγ x y).le),dm_criticalDistance]
  unfold criticalDistance geomProfile
  rw [sub_sub_cancel,mul_pow]
  congr 1
  let s : ℝ := -((1/2:ℝ)*(lev x y:ℝ))
  change ((4:ℝ)^s)^2 = ((4:ℝ)^lev x y)⁻¹
  rw [pow_two,←Real.rpow_add (by norm_num : 0 < (4:ℝ))]
  have E : s+s = -(lev x y:ℝ) := by dsimp [s]; ring
  rw [E,Real.rpow_neg (by norm_num : 0 ≤ (4:ℝ)),Real.rpow_natCast]


theorem critical_isometry_transitive (m : ℕ) (γ : ℝ) :
    Supplement.HasTransitiveIsometries (dm m γ) := by
  classical
  intro x y
  let e (i : Fin m) : Fin 4 ≃ Fin 4 := Equiv.swap (x i) (y i)
  let σ : (Fin m → Fin 4) ≃ (Fin m → Fin 4) := Equiv.piCongrRight e
  refine ⟨σ,?_,?_⟩
  · intro a b
    have H : lev (σ a) (σ b) = lev a b := by
      unfold lev
      congr 1
      ext i
      simp only [Finset.mem_filter]
      change (_ ∧ e i (a i) ≠ e i (b i)) ↔ _
      simp
    rw [dm_criticalDistance,dm_criticalDistance,H]
  · funext i
    change e i (x i) = y i
    exact Equiv.swap_apply_left _ _

theorem critical_sep_half {m : ℕ} {γ : ℝ} (hγ : 0 < γ) (x y : Fin m → Fin 4) (h : x ≠ y) :
    γ/2 ≤ dm m γ x y := by
  have HL : 1 ≤ lev x y := Nat.one_le_iff_ne_zero.mpr (fun z => h (lev_eq_zero_iff.1 z))
  have hk : (4:ℝ) ≤ (4:ℝ)^lev x y := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ)≤4) HL
  have hh : (max (γ-dm m γ x y) 0)^2 ≤ γ^2/4 := by
    rw [critical_gap_sq hγ]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) hk
  by_contra! h'
  have pp : γ/2 < max (γ-dm m γ x y) 0 :=
    (show γ/2 < γ-dm m γ x y by linarith).trans_le (le_max_left _ _)
  have nn : 0 ≤ γ/2 := by positivity
  have hp := pow_lt_pow_left₀ pp nn (by decide : 2 ≠ 0)
  nlinarith only [hp,hh]
end RegionalGeometry
end MetricMinTest

namespace MetricMinTest.Supplement
open MetricMinTest.RegionalGeometry
theorem critical_mixed_exact {m : ℕ} (hm : 1 ≤ m) {γ : ℝ} (hγ : 0 < γ) :
    mixedWorkload (dm m γ) γ = infoWorkload (dm m γ) γ * (1+Real.log (1+3*(m:ℝ)/4)) := by
  obtain ⟨_,_,_,_,HH⟩ := theorem_4_2
  obtain ⟨hd,hF,hH,_⟩ := HH m hm γ hγ
  let x : Fin m → Fin 4 := fun _ => 0
  let S := ∑ j,gap (dm m γ) γ x j
  let D := 1+3*(m:ℝ)/4
  have S0 : 0 < S := radial_row_pos _ hd.1 hγ x
  have D0 : 0 < D := by dsimp [D]; positivity
  have HT := critical_isometry_transitive m γ
  have H := symmetric_info_exact (dm m γ) hd.1 HT hγ x
  simp only [Fintype.card_pi,Finset.prod_const, Finset.card_univ,Fintype.card_fin,Nat.cast_pow,
    Nat.cast_ofNat] at H
  rw [hH] at H
  change (4:ℝ)^m/(γ^2*D) = (4:ℝ)^m/S at H
  have Hcross := (div_eq_div_iff (mul_pos (pow_pos hγ _) D0).ne' S0.ne').1 H
  have K : S=γ^2*D := mul_left_cancel₀ (pow_ne_zero _ (by norm_num : (4:ℝ) ≠ 0)) Hcross
  have hmin := le_antisymm (symmetric_regional_upper (dm m γ) hd.1 HT hγ x)
    (symmetric_regional_floor (dm m γ) hd.1 HT hγ (critical_sep_half hγ) x)
  change mixedWorkload (dm m γ) γ =
    min (certWorkload (dm m γ) γ) (infoWorkload (dm m γ) γ*(1+Real.log (S/γ^2))) at hmin
  rw [K,show γ^2*D/γ^2=D by field_simp [hγ.ne']] at hmin
  rw [hmin, min_eq_right]
  rw [hF,hH]
  have L := Real.log_le_sub_one_of_pos D0
  change (4:ℝ)^m/(γ^2*D)*(1+Real.log D) ≤ (4:ℝ)^m/γ^2
  calc
    _ ≤ (4:ℝ)^m/(γ^2*D)*D :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by field_simp [hγ.ne',D0.ne']
end MetricMinTest.Supplement

end

/- RegionalSeparationFamily -/
section

open MetricMinTest.RegionalGeometry
open scoped BigOperators

namespace MetricMinTest.Supplement

def joinedBlock {α β : Type} : α ⊕ β → Bool
  | .inl _ => false
  | .inr _ => true

noncomputable def joinedLeftEquiv (α β : Type) : α ≃ RegionFiber (joinedBlock (α:=α) (β:=β)) false where
  toFun i := ⟨Sum.inl i,rfl⟩
  invFun x := by
    rcases x with ⟨i|j,h⟩
    · exact i
    · cases h
  left_inv i := rfl
  right_inv := by
    rintro ⟨i|j,h⟩
    · rfl
    · cases h

noncomputable def joinedRightEquiv (α β : Type) : β ≃ RegionFiber (joinedBlock (α:=α) (β:=β)) true where
  toFun i := ⟨Sum.inr i,rfl⟩
  invFun x := by
    rcases x with ⟨i|j,h⟩
    · cases h
    · exact j
  left_inv i := rfl
  right_inv := by
    rintro ⟨i|j,h⟩
    · cases h
    · rfl

set_option maxHeartbeats 400000 in
theorem joined_mixed_exact {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (a : α → α → ℝ) (b : β → β → ℝ) {γ : ℝ} (hγ : 0 < γ)
    (ha : IsPseudometric a) (hb : IsPseudometric b)
    (ua : ∀ i j, a i j ≤ 2*γ) (ub : ∀ i j, b i j ≤ 2*γ) :
    mixedWorkload (joinedMetric a b γ) γ = mixedWorkload a γ + mixedWorkload b γ := by
  classical
  let d : α ⊕ β → α ⊕ β → ℝ := joinedMetric a b γ
  let blk : α ⊕ β → Bool := joinedBlock
  have hd : IsPseudometric d := joined_pseudo a b hγ.le ha hb ua ub
  have hsep (x y : α ⊕ β) : blk x ≠ blk y → γ ≤ d x y := by
    cases x <;> cases y <;> simp [blk,joinedBlock,d,joinedMetric]
  let P (t : Bool) : ℝ := mixedWorkload (fun i j : RegionFiber blk t => d i j) γ
  have E : mixedWorkload d γ = ∑ t : Bool,P t :=
    le_antisymm (mixed_split_le d hd hγ blk hsep) (mixed_split_ge d hd hγ blk hsep)
  have L : mixedWorkload a γ = P false := by
    let l : α ≃ RegionFiber blk false := joinedLeftEquiv α β
    let dL := fun i j : RegionFiber blk false => d i j
    have H := pull_mixed l dL γ
    exact H
  have R : mixedWorkload b γ = P true := by
    let r : β ≃ RegionFiber blk true := joinedRightEquiv α β
    let dR := fun i j : RegionFiber blk true => d i j
    have H := pull_mixed r dR γ
    exact H
  have B : (∑ t : Bool,P t) = P false + P true := (Fintype.sum_bool P).trans (add_comm _ _)
  exact E.trans (B.trans (congrArg₂ (·+·) L.symm R.symm))

abbrev SepSpace (m : ℕ) := (Fin m → Fin 4) ⊕ Fin (16^m)

noncomputable abbrev sepCount (m : ℕ) := Fintype.card (SepSpace m)

theorem sepCount_exact (m : ℕ) : sepCount m = 4^m+16^m := by
  change Fintype.card ((Fin m → Fin 4) ⊕ Fin (16^m)) = _
  simp [Fintype.card_sum,Fintype.card_pi]

noncomputable def sepNative (m : ℕ) (g : ℝ) : SepSpace m → SepSpace m → ℝ :=
  joinedMetric (dm m g) (cliqueMetric g) g

noncomputable def sepDist (m : ℕ) (g : ℝ) : Fin (sepCount m) → Fin (sepCount m) → ℝ :=
  pullMetric (Fintype.equivFin (SepSpace m)).symm (sepNative m g)

theorem sepNative_critical_upper (m : ℕ) {g : ℝ} (hg : 0 < g) (i j : Fin m → Fin 4) :
    dm m g i j ≤ 2*g := by
  unfold dm geomMetric gapMetric geomProfile
  simp only [Nat.cast_zero,mul_zero,neg_zero,Real.rpow_zero,mul_one,Nat.cast_ofNat]
  change g - g*(4:ℝ)^(-((1/2:ℝ)*(lev i j:ℝ))) ≤ 2*g
  have H := mul_nonneg hg.le (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 4) (-((1/2:ℝ)*(lev i j:ℝ))))
  linarith

theorem clique_upper {β : Type} [DecidableEq β] {g : ℝ} (hg : 0 < g) (i j : β) :
    cliqueMetric g i j ≤ 2*g := by
  unfold cliqueMetric
  split <;> linarith

theorem sepDist_metrics {m : ℕ} (hm : 1 ≤ m) {g : ℝ} (hg : 0 < g) :
    IsPseudometric (sepDist m g) ∧ (∀ i j, sepDist m g i j = 0 → i = j) ∧
      (∀ i j, i ≠ j → g/2 ≤ sepDist m g i j) := by
  obtain ⟨_,_,_,_,H⟩ := theorem_4_2
  obtain ⟨ha,_,_,_⟩ := H m hm g hg
  have hb : IsPseudometric (cliqueMetric (ι:=Fin (16^m)) g) :=
    (clique_metric hg).1
  have hb' : ∀ i j : Fin (16^m), cliqueMetric g i j = 0 → i = j := (clique_metric hg).2
  let e := (Fintype.equivFin (SepSpace m)).symm
  have hA := joined_pseudo (dm m g) (cliqueMetric (ι:=Fin (16^m)) g) hg.le ha.1 hb
    (sepNative_critical_upper m hg) (clique_upper hg)
  have hB := joined_strict (dm m g) (cliqueMetric (ι:=Fin (16^m)) g) hg
    (fun i j h => by by_contra H; linarith [critical_sep_half hg i j H]) hb'
  have hC := joined_separated (dm m g) (cliqueMetric (ι:=Fin (16^m)) g) hg.le
    (critical_sep_half hg) (fun i j h => by simp [cliqueMetric,h])
  exact ⟨pull_metric_pseudo e _ hA,fun i j h => e.injective (hB _ _ h),
    fun i j h => hC _ _ (fun h' => h (e.injective h'))⟩

theorem sepDist_raw_workloads {m : ℕ} (hm : 1 ≤ m) {g : ℝ} (hg : 0 < g) :
    let D := 1+3*(m:ℝ)/4
    let X := (4:ℝ)^m/(g^2*D)
    let W := (4:ℝ)^m/(g^2)
    (X ≤ infoWorkload (sepDist m g) g ∧ infoWorkload (sepDist m g) g ≤ X+4/g^2) ∧
    (X*(1+Real.log D) ≤ mixedWorkload (sepDist m g) g ∧
        mixedWorkload (sepDist m g) g ≤ X*(1+Real.log D)+4/g^2) ∧
    (W ≤ certWorkload (sepDist m g) g ∧ certWorkload (sepDist m g) g ≤ W+4/g^2) := by
  intro D X W
  obtain ⟨_,_,_,_,H⟩ := theorem_4_2
  obtain ⟨ha,hFa,hHa,_⟩ := H m hm g hg
  let a := dm m g
  let b := cliqueMetric (ι := Fin (16^m)) g
  have hb : IsPseudometric b := (clique_metric hg).1
  have ua : ∀ i j, a i j ≤ 2*g := sepNative_critical_upper m hg
  have ub : ∀ i j, b i j ≤ 2*g := clique_upper hg
  have hn : 1 < 16^m := one_lt_pow₀ (by norm_num : 1 < (16:ℕ)) (by omega : m ≠ 0)
  let i : Fin (16^m) := ⟨0,by omega⟩
  let j : Fin (16^m) := ⟨1,hn⟩
  have hne : i ≠ j := by intro hf; have E := congrArg Fin.val hf; simp [i,j] at E
  have hF : certWorkload b g ≤ 4/g^2 := clique_ball_cost_le i j hne hg
  have hH : infoWorkload b g ≤ 4/g^2 := (information_le_certificate b hb hg).trans hF
  have hJ : mixedWorkload b g ≤ 4/g^2 := (mixed_le_ball_cost b hb hg).trans hF
  obtain ⟨u,hu,Hu,_⟩ := info_optimum_allocation b hb hg
  have H0 : 0 ≤ infoWorkload b g := Hu ▸ Finset.sum_nonneg (fun k _ => hu k)
  have J0 : 0 ≤ mixedWorkload b g := H0.trans (information_le_mixed b hb hg)
  have F0 : 0 ≤ certWorkload b g := H0.trans (information_le_certificate b hb hg)
  have Ja : mixedWorkload a g = X*(1+Real.log D) := (critical_mixed_exact hm hg).trans (by rw [hHa])
  unfold sepDist sepNative
  rw [pull_info,pull_mixed,pull_cert,joined_info_exact a b hg ha.1 hb ua ub,
    joined_mixed_exact a b hg ha.1 hb ua ub,joined_certificate_exact a b hg ha.1 hb ua ub]
  change (X ≤ infoWorkload a g + infoWorkload b g ∧ infoWorkload a g + infoWorkload b g ≤ X + 4/g^2) ∧
    (X*(1+Real.log D) ≤ mixedWorkload a g + mixedWorkload b g ∧
      mixedWorkload a g + mixedWorkload b g ≤ X*(1+Real.log D)+4/g^2) ∧
    (W ≤ certWorkload a g + certWorkload b g ∧ certWorkload a g + certWorkload b g ≤ W + 4/g^2)
  have hX : infoWorkload a g = X := hHa
  have hW : certWorkload a g = W := hFa
  rw [hX,hW,Ja]
  exact ⟨⟨by linarith only [H0],by linarith only [hH]⟩,
    ⟨by linarith only [J0],by linarith only [hJ]⟩,
    ⟨by linarith only [F0],by linarith only [hF]⟩⟩

end MetricMinTest.Supplement

end

/- RegionalAmplifyNumbers -/
section
open scoped BigOperators
namespace MetricMinTest.Supplement
noncomputable def regionalRetryError (i : ℕ) : ℝ := (1/32)*(1/2)^i

theorem regional_retry_error_total (m : ℕ) :
    ∑ i ∈ Finset.range m, regionalRetryError i ≤ 1 / 16 := by
  unfold regionalRetryError
  rw [← Finset.mul_sum, geom_sum_eq (by norm_num : (1/2:ℝ) ≠ 1)]
  norm_num
  have H : 0 ≤ (1/2:ℝ)^m := by positivity
  linarith

theorem regional_retry_error_mem (i : ℕ) :
    regionalRetryError i ∈ Set.Ioc (0:ℝ) (1/4) := by
  have p := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) ≤ 1) (n:=i)
  refine ⟨by unfold regionalRetryError; positivity,?_⟩
  unfold regionalRetryError
  linarith

theorem regional_retry_cost_bound {H ρ : ℝ} (hH : 0 ≤ H) (hρ : 1 ≤ ρ) (i : ℕ) :
    H*(16*Real.log ρ + 15*Real.log (1/regionalRetryError i) + 1) ≤
      (54+11*(i:ℝ))*(H*(1+Real.log ρ)) := by
  have h2u : Real.log 2 ≤ 7/10 := by linarith [Real.log_two_lt_d9]
  have hlog : Real.log (1/regionalRetryError i) = (5+(i:ℝ))*Real.log 2 := by
    unfold regionalRetryError
    rw [show (1:ℝ)/((1/32)*(1/2)^i) = 2^(5+i) by
      rw [pow_add]
      norm_num
      rw [one_div_pow]
      field_simp, Real.log_pow]
    push_cast
    ring
  have hL : Real.log (1/regionalRetryError i) ≤ (5+(i:ℝ))*(7/10) := by
    rw [hlog]
    exact mul_le_mul_of_nonneg_left h2u (by positivity)
  have hhρ : 0 ≤ Real.log ρ := Real.log_nonneg hρ
  have I : 0 ≤ (i:ℝ) := by positivity
  have A : 0 ≤ (54+11*(i:ℝ)-16)*Real.log ρ := mul_nonneg (by linarith) hhρ
  calc
    _ ≤ H*((54+11*(i:ℝ))*(1+Real.log ρ)) := by
      apply mul_le_mul_of_nonneg_left _ hH
      nlinarith only [A,hL,I]
    _ = _ := by ring

theorem regional_retry_expected_factor (m : ℕ) :
    ∑ i ∈ Finset.range m, (1/32:ℝ)^i*(54+11*(i:ℝ)) ≤ 58 := by
  have P (i : ℕ) : 54+11*(i:ℝ) ≤ 54*(2:ℝ)^i := by
    induction i with
    | zero => norm_num
    | succ i ih =>
      rw [pow_succ]
      push_cast
      have I : 0 ≤ (i:ℝ) := by positivity
      linarith
  calc
    _ ≤ ∑ i ∈ Finset.range m,(1/32:ℝ)^i*(54*(2:ℝ)^i) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (P i) (by positivity)
    _ = 54*(∑ i ∈ Finset.range m,(1/16:ℝ)^i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [show (1/16:ℝ) = (1/32)*2 by norm_num,mul_pow]
      ring
    _ ≤ _ := by
      rw [geom_sum_eq (by norm_num : (1/16:ℝ) ≠ 1)]
      norm_num
      have H : 0 ≤ (1/16:ℝ)^m := by positivity
      linarith

theorem regional_base_errors {C : ℝ} (hC : 0 < C) :
    Real.exp (-3) + 1/16 ≤ (3/20:ℝ) ∧
    174*C/(1300*C) + 1/128 ≤ (3/20:ℝ) := by
  have E : (8/3:ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have EE : (16:ℝ) ≤ Real.exp 3 := by
    rw [show (3:ℝ) = (3:ℕ)*1 by norm_num,Real.exp_nat_mul]
    exact (by norm_num : (16:ℝ) ≤ (8/3)^3).trans
      (pow_le_pow_left₀ (by norm_num) E.le _)
  have H : Real.exp (-3) ≤ (1/16:ℝ) := by
    rw [Real.exp_neg,one_div]
    exact (inv_le_inv₀ (Real.exp_pos _) (by norm_num)).2 EE
  refine ⟨by linarith,?_⟩
  rw [show 174*C/(1300*C) = (174:ℝ)/1300 by field_simp [hC.ne']]
  norm_num

theorem regional_cap_totals {C L : ℝ} (hC : 1 ≤ C) (hL : (4/3:ℝ) ≤ L) :
    ((⌈1300*C⌉₊ : ℕ) : ℝ)*((⌈3*L⌉₊ : ℕ) : ℝ) ≤ 8500*C*L ∧
    174*C*((⌈3*L⌉₊ : ℕ) : ℝ) ≤ 1100*C*L := by
  have h0 : 0 ≤ C := zero_le_one.trans hC
  have hL0 : 0 ≤ L := by linarith
  have A : ((⌈1300*C⌉₊ : ℕ) : ℝ) ≤ 1301*C := by
    have H := Nat.ceil_lt_add_one (show 0 ≤ 1300*C by positivity)
    linarith
  have B : ((⌈3*L⌉₊ : ℕ) : ℝ) ≤ (15/4:ℝ)*L := by
    have H := Nat.ceil_lt_add_one (show 0 ≤ 3*L by positivity)
    linarith
  constructor
  · have H := mul_le_mul A B (Nat.cast_nonneg _) (show 0 ≤ 1301*C by positivity)
    refine H.trans ?_
    have K := mul_nonneg h0 hL0
    nlinarith only [K]
  · have H := mul_le_mul_of_nonneg_left B (show 0 ≤ 174*C by positivity)
    refine H.trans ?_
    have K := mul_nonneg h0 hL0
    nlinarith only [K]

end MetricMinTest.Supplement

end

/- RegionalSeparationEstimates -/
section

open scoped BigOperators ENNReal

namespace MetricMinTest.Supplement

theorem sep_exponential_constants {m : ℕ} (hm : 1 ≤ m) :
    let k := (4:ℝ)^m
    let n := (sepCount m : ℝ)
    let D := 1+3*(m:ℝ)/4
    4 ≤ k ∧ 2*D ≤ k ∧ (16:ℝ)^m ≤ n ∧ n ≤ 2*(16:ℝ)^m ∧
      1 ≤ D ∧ (3/4:ℝ)*(m:ℝ) ≤ D ∧ D ≤ 2*(m:ℝ) ∧
      2*(m:ℝ) ≤ Real.log n ∧ Real.log n ≤ 8*(m:ℝ) ∧
      (1/2:ℝ) ≤ Real.log (Real.log n) ∧ Real.log D ≤ Real.log (Real.log n) ∧
      Real.log (Real.log n) ≤ 4*(1+Real.log D) := by
  intro k n D
  have hmR : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have h4 : 4 ≤ k := by
    simpa [k] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) hm
  have hK : 2*D ≤ k := by
    change 2*(1+3*(m:ℝ)/4) ≤ (4:ℝ)^m
    clear h4 k n D hmR
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases h : m=0
      · subst m; norm_num
      · have I := ih (by omega)
        have hN : 0 ≤ (m:ℝ) := by positivity
        rw [pow_succ]
        push_cast
        linarith
  have hn : n = (4:ℝ)^m+(16:ℝ)^m := by
    unfold n
    rw [sepCount_exact]
    push_cast
    rfl
  have hkn : (4:ℝ)^m ≤ (16:ℝ)^m :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hnL : (16:ℝ)^m ≤ n := by rw [hn]; linarith [show 0 ≤ (4:ℝ)^m by positivity]
  have hnU : n ≤ 2*(16:ℝ)^m := by rw [hn]; linarith
  have hD1 : 1 ≤ D := by dsimp [D]; linarith
  have hD2 : (3/4:ℝ)*(m:ℝ) ≤ D := by dsimp [D]; linarith
  have hD3 : D ≤ 2*(m:ℝ) := by dsimp [D]; linarith
  have hlog2L : (1/2:ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2U : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hlog16 : Real.log (16:ℝ) = 4*Real.log 2 := by
    rw [show (16:ℝ)=(2:ℝ)^4 by norm_num,Real.log_pow]
    norm_num
  have hlogN1 : 2*(m:ℝ) ≤ Real.log n := by
    have H := Real.log_le_log (by positivity : 0 < (16:ℝ)^m) hnL
    rw [Real.log_pow,hlog16] at H
    exact (by nlinarith only [hlog2L,show 0 ≤ (m:ℝ) by positivity,
      mul_nonneg (sub_nonneg.mpr hlog2L) (show 0 ≤ (m:ℝ) by positivity)] :
        2*(m:ℝ) ≤ (m:ℝ)*(4*Real.log 2)).trans H
  have hn0 : 0 < n := (by positivity : 0 < (16:ℝ)^m).trans_le hnL
  have hlogN2 : Real.log n ≤ 8*(m:ℝ) := by
    have H := Real.log_le_log hn0 hnU
    rw [Real.log_mul (by norm_num) (by positivity : (16:ℝ)^m ≠ 0), Real.log_pow,hlog16] at H
    refine H.trans ?_
    have J := mul_le_mul_of_nonneg_left hlog2U (show 0 ≤ (m:ℝ) by positivity)
    linarith only [J,hlog2U,hmR]
  have hlogNpos : 0 < Real.log n := by linarith
  have hloglogL : (1/2:ℝ) ≤ Real.log (Real.log n) :=
    hlog2L.trans (Real.log_le_log (by norm_num) (by linarith))
  have hlogD := Real.log_le_log (zero_lt_one.trans_le hD1) (hD3.trans hlogN1)
  have hloglogU : Real.log (Real.log n) ≤ 4*(1+Real.log D) := by
    have H := Real.log_le_log hlogNpos (show Real.log n ≤ 16*D by linarith)
    rw [Real.log_mul (by norm_num) (by linarith : D ≠ 0),hlog16] at H
    linarith [Real.log_nonneg hD1]
  exact ⟨h4,hK,hnL,hnU,hD1,hD2,hD3,hlogN1,hlogN2,hloglogL,hlogD,hloglogU⟩

theorem nonnegative_single_cost {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (hd : IsPseudometric d) {g r : ℝ} (hr : r < g)
    (Z : Finset ι) (hZ : Z.Nonempty) : 0 ≤ regionCost d g Z r :=
  (regionCost_ge_workload d hd g Z hZ hr).1.le.trans (regionCost_ge_workload d hd g Z hZ hr).2

theorem sep_single_upper_candidate {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (hd : IsPseudometric d) {g : ℝ} (hg : 0 < g) :
    singleCoverInf d g 1 ≤ infoWorkload d g *
      (1+Real.log ((Fintype.card ι : ℝ)*(g^2)⁻¹/infoWorkload d g)) := by
  classical
  have H : IsRCover d Finset.univ 0 := ⟨Finset.univ_nonempty,fun i => ⟨i,Finset.mem_univ _,by rw [hd.1]⟩⟩
  have h := show singleCoverInf d g 1 ≤ regionCost d g Finset.univ 0 from
    csInf_le ⟨0,by rintro _ ⟨Z,r,hr,hrg,hC,rfl⟩; exact nonnegative_single_cost d hd hrg Z hC.1⟩
      ⟨Finset.univ,0,le_rfl,hg,H,rfl⟩
  simpa only [regionCost,regionRatio,← info_as_zero_region,sub_zero,Finset.card_univ] using h

theorem sep_uniform_estimates {m : ℕ} (hm : 1 ≤ m) {g : ℝ} (hg : 0 < g) :
    let n := (sepCount m : ℝ)
    let D := 1+3*(m:ℝ)/4
    let X := (4:ℝ)^m/(g^2*D)
    let W := (4:ℝ)^m/(g^2)
    let H := infoWorkload (sepDist m g) g
    let J := mixedWorkload (sepDist m g) g
    let F := certWorkload (sepDist m g) g
    (X ≤ H ∧ H ≤ 3*X) ∧
    (X*(1+Real.log D) ≤ J ∧ J ≤ 3*X*(1+Real.log D)) ∧
    (W ≤ F ∧ F ≤ 2*W) ∧
    (∀ lam, 1 ≤ lam → W/4 ≤ singleCoverInf (sepDist m g) g lam) ∧
    singleCoverInf (sepDist m g) g 1 ≤ 36*W ∧
    (Real.log n/Real.log (Real.log n))*J ≤ 96*W := by
  intro n D X W H J F
  let k := (4:ℝ)^m
  have hg2 : 0 < g^2 := by positivity
  have hmR : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  obtain ⟨hk,hkd,hnL,hnU,hD1,hD2,hD3,hLnL,hLnU,hLnlnL,hDlog,_⟩ := sep_exponential_constants hm
  obtain ⟨⟨hHL,hHU⟩,⟨hJL,hJU⟩,⟨hFL,hFU⟩⟩ := sepDist_raw_workloads hm hg
  change 1 ≤ D at hD1
  change (3/4:ℝ)*(m:ℝ) ≤ D at hD2
  change D ≤ 2*(m:ℝ) at hD3
  change 2*(m:ℝ) ≤ Real.log n at hLnL
  change Real.log n ≤ 8*(m:ℝ) at hLnU
  change Real.log D ≤ Real.log (Real.log n) at hDlog
  change X ≤ H at hHL
  change H ≤ X+4/g^2 at hHU
  change X*(1+Real.log D) ≤ J at hJL
  change J ≤ X*(1+Real.log D)+4/g^2 at hJU
  change W ≤ F at hFL
  change F ≤ W+4/g^2 at hFU
  have hD : 0 < D := zero_lt_one.trans_le hD1
  have hXW : X = W/D := by dsimp [X,W]; rw [div_div]
  have hW0 : 0 < W := by dsimp [W]; positivity
  have hk0 : 0 < k := by dsimp [k]; positivity
  have hX0 : 0 < X := by rw [hXW]; positivity
  have hH0 : 0 < H := hX0.trans_le hHL
  have A : 2/g^2 ≤ X := by
    rw [hXW,le_div_iff₀ hD]
    have K := (div_le_div_iff_of_pos_right hg2).2 hkd
    exact (show 2/g^2*D = (2*D)/g^2 by ring).trans_le K
  have B : 4/g^2 ≤ W := (div_le_div_iff_of_pos_right hg2).2 hk
  have hXleW : X ≤ W := by
    rw [hXW,div_le_iff₀ hD]
    exact (mul_one W).symm.trans_le (mul_le_mul_of_nonneg_left hD1 hW0.le)
  have hLogD : 0 ≤ Real.log D := Real.log_nonneg hD1
  have AA : 4/g^2 ≤ 2*X := by
    rw [show (4:ℝ)/g^2 = 2*(2/g^2) by ring]
    exact mul_le_mul_of_nonneg_left A (by norm_num)
  have hHx : H ≤ 3*X := by linarith only [hHU,AA]
  have hHw : H ≤ 2*W := by linarith
  have hJx : J ≤ 3*X*(1+Real.log D) := by
    have K := mul_nonneg hX0.le hLogD
    nlinarith only [K,AA,hJU]
  have hFw : F ≤ 2*W := by linarith
  have hLnln0 : 0 < Real.log (Real.log n) := (by norm_num : 0 < (1/2:ℝ)).trans_le hLnlnL
  have hLn0 : 0 < Real.log n := by linarith
  have hk2 : k^2 = (16:ℝ)^m := by
    dsimp [k]
    rw [show (16:ℝ)=(4:ℝ)^2 by norm_num,← pow_mul,← pow_mul,Nat.mul_comm]
  let R := n * (g^2)⁻¹ / H
  have hRlower : k/4 ≤ R := by
    dsimp [R]
    rw [le_div_iff₀ hH0]
    calc
      _ ≤ (k/4)*(2*W) := mul_le_mul_of_nonneg_left hHw (by positivity)
      _ ≤ n*(g^2)⁻¹ := by
        have U : k^2 ≤ n := hk2.trans_le hnL
        have B : k^2*(g^2)⁻¹ ≤ n*(g^2)⁻¹ := mul_le_mul_of_nonneg_right U (by positivity)
        have K : (k/4)*(2*W) = (k^2*(g^2)⁻¹)/2 := by
          change (k/4)*(2*(k/g^2)) = _
          ring
        rw [K]
        linarith [show 0 ≤ k^2*(g^2)⁻¹ by positivity]
  have hR0 : 0 < R := (by positivity : 0 < k/4).trans_le hRlower
  have hRupper : R ≤ n := by
    dsimp [R]
    rw [div_le_iff₀ hH0]
    have Q : (g^2)⁻¹ ≤ H := by
      have K : (g^2)⁻¹ ≤ 2/g^2 := by rw [← one_div]; exact (div_le_div_iff_of_pos_right hg2).2 (by norm_num)
      exact K.trans (A.trans hHL)
    exact mul_le_mul_of_nonneg_left Q (by dsimp [n]; positivity)
  have hlog4 : 1 ≤ Real.log (4:ℝ) ∧ Real.log (4:ℝ) ≤ 2 := by
    rw [show (4:ℝ)=(2:ℝ)^2 by norm_num,Real.log_pow]
    constructor <;> push_cast <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]
  have hfloor : W/4 ≤ H*(1+Real.log R) := by
    have Q := Real.log_le_log (by positivity : 0 < k/4) hRlower
    rw [Real.log_div hk0.ne' (by norm_num),show Real.log k = (m:ℝ)*Real.log 4 from Real.log_pow _ _] at Q
    have J0 : 0 ≤ ((m:ℝ)-1)*(Real.log (4:ℝ)-1) :=
      mul_nonneg (sub_nonneg.mpr hmR) (sub_nonneg.mpr hlog4.1)
    have DQ : D/4 ≤ 1+Real.log R := by nlinarith only [Q,J0,hD3,hmR]
    have Kw : X*(D/4) = W/4 := by rw [hXW]; field_simp [hD.ne']
    rw [← Kw]
    exact mul_le_mul hHL DQ (by positivity) hH0.le
  have hsingle (lam : ℝ) (hlam : 1 ≤ lam) : W/4 ≤ singleCoverInf (sepDist m g) g lam := by
    have hmT := sepDist_metrics hm hg
    have K := separated_single_cover_floor _ hmT.1 hg hlam hmT.2.2
    have hn' : (Fintype.card (Fin (sepCount m)):ℝ) = n := by simp [n]
    rw [hn'] at K
    exact (le_min (by linarith only [hFL,hW0.le]) hfloor).trans K
  have hsingleU : singleCoverInf (sepDist m g) g 1 ≤ 36*W := by
    have K := sep_single_upper_candidate _ (sepDist_metrics hm hg).1 hg
    rw [Fintype.card_fin] at K
    refine K.trans ?_
    change H*(1+Real.log R) ≤ 36*W
    have U : 1+Real.log R ≤ 9*(m:ℝ) := by linarith [Real.log_le_log hR0 hRupper]
    have hp : 0 ≤ 1+Real.log R := by
      by_contra! h
      have NN := mul_neg_of_pos_of_neg hH0 h
      linarith only [NN,hfloor,hW0]
    have HM := mul_le_mul hHx U hp (by positivity : 0 ≤ 3*X)
    have Q : 3*X*(9*(m:ℝ)) ≤ 36*W := by
      rw [hXW]
      have V := mul_le_mul_of_nonneg_right hD2 hW0.le
      have G : 3*(W/D)*(9*(m:ℝ)) = (27*(m:ℝ)*W)/D := by ring
      rw [G,div_le_iff₀ hD]
      nlinarith only [V]
    exact HM.trans Q
  have hratio : (Real.log n/Real.log (Real.log n))*J ≤ 96*W := by
    have Q : 1+Real.log D ≤ 3*Real.log (Real.log n) := by linarith
    have K : J ≤ 9*X*Real.log (Real.log n) := by
      refine hJx.trans ?_
      have U := mul_le_mul_of_nonneg_left Q (by positivity : 0 ≤ 3*X)
      linarith only [U]
    have NN : 0 ≤ Real.log n/Real.log (Real.log n) := by positivity
    have U := mul_le_mul_of_nonneg_left K NN
    have EE : (Real.log n/Real.log (Real.log n))*(9*X*Real.log (Real.log n)) = 9*X*Real.log n := by
      field_simp [hLnln0.ne']
    rw [EE] at U
    refine U.trans ?_
    have B := mul_le_mul_of_nonneg_left hLnU (by positivity : 0 ≤ 9*X)
    refine B.trans ?_
    rw [hXW]
    have G : 9*(W/D)*(8*(m:ℝ)) = (72*(m:ℝ)*W)/D := by ring
    rw [G,div_le_iff₀ hD]
    have V := mul_le_mul_of_nonneg_right hD2 hW0.le
    nlinarith only [V]
  exact ⟨⟨hHL,hHx⟩,⟨hJL,hJx⟩,⟨hFL,hFw⟩,hsingle,hsingleU,hratio⟩

end MetricMinTest.Supplement

end

/- RegionalSeparationFinish -/
section

open scoped ENNReal BigOperators

namespace MetricMinTest.Supplement

theorem sep_ln_linear_decay (q : ℝ) (hq : 0 < q) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → 1 ≤ m →
      (1+Real.log (1+3*(m:ℝ)/4))/(1+3*(m:ℝ)/4) ≤ q := by
  obtain ⟨M,hM⟩ := exists_nat_gt (2*(3/q)^2)
  refine ⟨M,?_⟩
  intro m hm hm1
  let D := 1+3*(m:ℝ)/4
  let z := Real.sqrt D
  have hmR : (M:ℝ) ≤ m := by exact_mod_cast hm
  have hD1 : 1 ≤ D := by dsimp [D]; linarith [show (0:ℝ) ≤ m by positivity]
  have hD0 := zero_lt_one.trans_le hD1
  have hz0 : 0 < z := Real.sqrt_pos.2 hD0
  have hz1 : 1 ≤ z := by
    simpa [z] using Real.sqrt_le_sqrt hD1
  have hzsq : z^2=D := Real.sq_sqrt hD0.le
  have hzlog : Real.log D=2*Real.log z := by rw [← hzsq,Real.log_pow]; norm_num
  have hZ : 3/q ≤ z := by
    have H : (3/q)^2 ≤ D := by
      have hh : 0 ≤ (3/q)^2 := sq_nonneg _
      dsimp [D]
      linarith only [hmR,hM,hh]
    have K := Real.sqrt_le_sqrt H
    simpa [z,Real.sqrt_sq (by positivity : 0 ≤ 3/q)] using K
  change (1+Real.log D)/D ≤ q
  apply (div_le_iff₀ hD0).2
  have H := Real.log_le_sub_one_of_pos hz0
  have U : 1+Real.log D ≤ 3*z := by rw [hzlog]; linarith
  refine U.trans ?_
  have Q : 3 ≤ z*q := (div_le_iff₀ hq).1 hZ
  calc
    _ ≤ (z*q)*z := mul_le_mul_of_nonneg_right Q hz0.le
    _ = _ := by rw [← hzsq]; ring

theorem sep_bounds_vanish (δ : ℝ) (hδ : δ ∈ Set.Ioc (0:ℝ) (1/4)) (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → 1 ≤ m → ∀ g : ℝ, g ∈ Set.Ioc (0:ℝ) (1/4) →
      Cstar (sepDist m g) g δ ≤ ENNReal.ofReal (ε*singleCoverInf (sepDist m g) g (Real.log (1/δ))) ∧
      Bstar (sepDist m g) g δ ≤ ENNReal.ofReal (ε*singleCoverInf (sepDist m g) g (Real.log (1/δ))) := by
  let L := Real.log (1/δ)
  have hyLog : (4:ℝ) ≤ 1/δ := (le_div_iff₀ hδ.1).2 (by linarith [hδ.2])
  have hLog4 : (1:ℝ) ≤ Real.log 4 := by
    rw [show (4:ℝ)=(2:ℝ)^2 by norm_num,Real.log_pow]
    push_cast
    linarith [Real.log_two_gt_d9]
  have hL : 1 ≤ L := hLog4.trans (Real.log_le_log (by norm_num) hyLog)
  have hL0 := zero_lt_one.trans_le hL
  let q := ε/(102000*L)
  have hq : 0 < q := by dsimp [q]; positivity
  obtain ⟨M,hM⟩ := sep_ln_linear_decay q hq
  refine ⟨M,?_⟩
  intro m hm hm1 g hg
  have hd := (sepDist_metrics hm1 hg.1).1
  obtain ⟨_,_,hC,hB,_,_⟩ := theorem_7_3 (sepDist m g) hd g δ hg hδ
  let D := 1+3*(m:ℝ)/4
  let X := (4:ℝ)^m/(g^2*D)
  let W := (4:ℝ)^m/(g^2)
  let J := mixedWorkload (sepDist m g) g
  let S := singleCoverInf (sepDist m g) g L
  have hD : 0 < D := by dsimp [D]; positivity
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hXW : X = W/D := by dsimp only [X,W]; rw [div_div]
  obtain ⟨_,⟨hJ0,hJ1⟩,_,hS,_,_⟩ := sep_uniform_estimates hm1 hg.1
  change X*(1+Real.log D) ≤ J at hJ0
  change J ≤ 3*X*(1+Real.log D) at hJ1
  have hJL : J ≤ 3*W*q := by
    have H : J ≤ (3*W)*((1+Real.log D)/D) := by
      refine hJ1.trans_eq ?_
      rw [hXW]
      ring
    exact H.trans (mul_le_mul_of_nonneg_left (hM m hm hm1) (by positivity))
  have hJp : 0 ≤ J := by
    have D1 : 1 ≤ D := by dsimp [D]; linarith [show (0:ℝ) ≤ m by positivity]
    have L0 := Real.log_nonneg D1
    exact (mul_nonneg (by dsimp [X]; positivity) (by linarith)).trans hJ0
  have hA : 8500*J*L ≤ ε*S := by
    calc
      _ ≤ 8500*(3*W*q)*L := by gcongr
      _ = ε*(W/4) := by dsimp [q]; field_simp [hL0.ne']; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hS L hL) hε.le
  exact ⟨hC.trans (ENNReal.ofReal_le_ofReal (by nlinarith only [hA,mul_nonneg hJp hL0.le])),
    hB.trans (ENNReal.ofReal_le_ofReal hA)⟩

theorem sep_77_finite {m : ℕ} (hm : 1 ≤ m) {g : ℝ} (hg : 0 < g) :
    let n := (sepCount m : ℝ)
    let D := 1+3*(m:ℝ)/4
    let X := (4:ℝ)^m/(g^2*D)
    let W := (4:ℝ)^m/(g^2)
    let H := infoWorkload (sepDist m g) g
    let J := mixedWorkload (sepDist m g) g
    let F := certWorkload (sepDist m g) g
    let S := singleCoverInf (sepDist m g) g 1
    (1/512:ℝ)*(16:ℝ)^m ≤ n ∧ n ≤ 64*(16:ℝ)^m ∧
    (1/512:ℝ)*X ≤ H ∧ H ≤ 64*X ∧
    (1/512:ℝ)*(X*(1+Real.log D)) ≤ J ∧ J ≤ 64*(X*(1+Real.log D)) ∧
    (1/512:ℝ)*W ≤ min F S ∧ min F S ≤ 64*W ∧
    (1/512:ℝ)*(Real.log n/Real.log (Real.log n))*J ≤ min F S := by
  intro n D X W H J F S
  obtain ⟨_,_,hn1,hn2,hD,_,_,_,_,_,_,_⟩ := sep_exponential_constants hm
  obtain ⟨⟨hH1,hH2⟩,⟨hJ1,hJ2⟩,⟨hF1,hF2⟩,hS1,_,hQ⟩ := sep_uniform_estimates hm hg
  have hn0 : 0 ≤ (16:ℝ)^m := by positivity
  have hX0 : 0 ≤ X := by dsimp [X]; positivity
  have hW0 : 0 ≤ W := by dsimp [W]; positivity
  have hXD : 0 ≤ X*(1+Real.log D) := by positivity [Real.log_nonneg hD]
  have hFS : W/4 ≤ min F S := le_min (by linarith) (hS1 1 le_rfl)
  have hFmax : min F S ≤ 2*W := (min_le_left _ _).trans hF2
  exact ⟨by linarith only [hn1,hn0],by linarith only [hn2,hn0],
    by linarith only [hH1,hX0],by linarith only [hH2,hX0],
    by linarith only [hJ1,hXD],by linarith only [hJ2,hXD],
    by linarith only [hFS,hW0],by linarith only [hFmax,hW0],
    by linarith only [hQ,hFS,hW0]⟩

theorem sep_E_finite {m : ℕ} (hm : 1 ≤ m) {g : ℝ} (hg : 0 < g) :
    let n := (sepCount m : ℝ)
    let H := infoWorkload (sepDist m g) g
    let J := mixedWorkload (sepDist m g) g
    let F := certWorkload (sepDist m g) g
    let S := singleCoverInf (sepDist m g) g 1
    (1/512:ℝ)*(H*Real.log (Real.log n)) ≤ J ∧ J ≤ 64*(H*Real.log (Real.log n)) ∧
    (1/512:ℝ)*(H*Real.log n) ≤ F ∧ F ≤ 64*(H*Real.log n) ∧
    (1/512:ℝ)*(H*Real.log n) ≤ S ∧ S ≤ 64*(H*Real.log n) := by
  intro n H J F S
  let D := 1+3*(m:ℝ)/4
  let X := (4:ℝ)^m/(g^2*D)
  let W := (4:ℝ)^m/(g^2)
  have hX0 : 0 ≤ X := by dsimp [X]; positivity
  have hW0 : 0 ≤ W := by dsimp [W]; positivity
  have hXD : X*D = W := by
    have E : X = W/D := by dsimp only [X,W]; rw [div_div]
    rw [E,div_mul_cancel₀ _ (show D ≠ 0 by dsimp [D]; positivity)]
  obtain ⟨_,_,_,_,hD,hDlow,hDhi,hLnlo,hLnhi,hLnLnlo,hLnlnd,hLnLnhi⟩ := sep_exponential_constants hm
  obtain ⟨⟨hH1,hH2⟩,⟨hJ1,hJ2⟩,⟨hF1,hF2⟩,hS1,hS2,_⟩ := sep_uniform_estimates hm hg
  have HR : 0 ≤ H := hX0.trans hH1
  have hLog0 : 0 ≤ Real.log n := by linarith [show (0:ℝ) ≤ m by positivity]
  have hLogLog0 : 0 ≤ Real.log (Real.log n) := by linarith
  have A : H*Real.log (Real.log n) ≤ 12*J := by
    have K := mul_le_mul hH2 hLnLnhi hLogLog0 (by positivity : 0 ≤ 3*X)
    linarith only [K,hJ1]
  have B : J ≤ 9*(H*Real.log (Real.log n)) := by
    have K : 1+Real.log D ≤ 3*Real.log (Real.log n) := by linarith
    have H := mul_le_mul hH1 K (by positivity [Real.log_nonneg hD] : 0 ≤ 1+Real.log D)
      (by assumption : 0 ≤ H)
    linarith only [H,hJ2]
  have C : W ≤ H*Real.log n := by
    rw [← hXD]
    exact mul_le_mul hH1 (hDhi.trans hLnlo) (zero_le_one.trans hD) HR
  have E : H*Real.log n ≤ 32*W := by
    have H := mul_le_mul hH2 hLnhi hLog0 (by positivity : 0 ≤ 3*X)
    have Q := mul_le_mul_of_nonneg_left hDlow hX0
    rw [hXD] at Q
    linarith only [H,Q]
  have hS0 : W/4 ≤ S := hS1 1 le_rfl
  have N : 0 ≤ H*Real.log n := mul_nonneg HR hLog0
  have NN : 0 ≤ H*Real.log (Real.log n) := mul_nonneg HR hLogLog0
  exact ⟨by linarith only [A,NN],by linarith only [B,NN],
    by linarith only [E,hF1,hW0],by linarith only [C,hF2,N],
    by linarith only [E,hS0,hW0],by linarith only [C,hS2,N]⟩

end MetricMinTest.Supplement

end

/- RegionalExactE -/
section

open scoped ENNReal BigOperators

open MetricMinTest MetricMinTest.Supplement

/-- **Theorem E (Structure of the regional workload).** Chen–Fang, *Minimum-Mean Testing under Metric Constraints*, STOC 2027 submission (manuscript sha256 dcece193…ad32bb), Theorem E, p.3: "For every finite
metric or pseudometric and γ, δ ∈ (0, 1/4], H ≤ J ≤ F and B⋆_d(γ, δ) = O(JL). The workload J is
additive over components at mutual distance at least γ. If d is a vertex-transitive metric whose
distinct points are at distance at least γ/2, then J = min{F, H(1 + ln D)},
D = γ⁻² ∑_j (γ − d(i, j))₊². In particular, J_{d_m} = H_{d_m}(1 + ln(1 + 3m/4)). There are metrics
with J = Θ(H log log k) for which both F and the best single-cover screening expression have order
H log k."

**Formalization Note.** `J = mixedWorkload`; the `O` and the `Θ`/order statements use absolute
constants chosen before the metric and `γ`. Additivity is Theorem 7.5's statement (partition into
nonempty parts given by a surjective label, cross distances `≥ γ`, `J` of each part of the
restricted metric). Vertex-transitive: transitive isometry group (as in Theorem 7.4); the formula
holds with `D` computed at any point `i`. The last sentence is a family statement: for every
`γ ∈ (0, 1/4]` and every `N` there is a metric on `k ≥ N` points with `J` between `cH ln ln k`
and `CH ln ln k`, and `F` and the best single-cover expression `singleCoverInf d γ 1` both between
`cH ln k` and `CH ln k`. -/
theorem solution :
    ∃ C₁ c C : ℝ, 0 < C₁ ∧ 0 < c ∧ 0 < C ∧
      (∀ {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι] (d : ι → ι → ℝ), IsPseudometric d →
        ∀ γ δ : ℝ, γ ∈ Set.Ioc (0 : ℝ) (1 / 4) → δ ∈ Set.Ioc (0 : ℝ) (1 / 4) →
          infoWorkload d γ ≤ mixedWorkload d γ ∧ mixedWorkload d γ ≤ certWorkload d γ ∧
          Bstar d γ δ ≤ ENNReal.ofReal (C₁ * mixedWorkload d γ * Real.log (1 / δ))) ∧
      (∀ {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β] (d : ι → ι → ℝ),
        IsPseudometric d → ∀ γ : ℝ, γ ∈ Set.Ioc (0 : ℝ) (1 / 4) →
        ∀ blk : ι → β, Function.Surjective blk → (∀ i j, blk i ≠ blk j → γ ≤ d i j) →
          mixedWorkload d γ =
            ∑ t : β, mixedWorkload (fun i j : {x : ι // blk x = t} => d i j) γ) ∧
      (∀ {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι] (d : ι → ι → ℝ), IsPseudometric d →
        (∀ i j, d i j = 0 → i = j) →
        (∀ i i' : ι, ∃ σ : ι ≃ ι, (∀ x y, d (σ x) (σ y) = d x y) ∧ σ i = i') →
        ∀ γ : ℝ, γ ∈ Set.Ioc (0 : ℝ) (1 / 4) → (∀ i j, i ≠ j → γ / 2 ≤ d i j) →
        ∀ i, mixedWorkload d γ = min (certWorkload d γ)
          (infoWorkload d γ * (1 + Real.log ((γ ^ 2)⁻¹ * ∑ j, (max (γ - d i j) 0) ^ 2)))) ∧
      (∀ m : ℕ, 1 ≤ m → ∀ γ : ℝ, γ ∈ Set.Ioc (0 : ℝ) (1 / 4) →
        mixedWorkload (dm m γ) γ = infoWorkload (dm m γ) γ * (1 + Real.log (1 + 3 * (m : ℝ) / 4))) ∧
      (∀ γ : ℝ, γ ∈ Set.Ioc (0 : ℝ) (1 / 4) → ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧
        ∃ d : Fin k → Fin k → ℝ, IsPseudometric d ∧ (∀ i j, d i j = 0 → i = j) ∧
          c * (infoWorkload d γ * Real.log (Real.log k)) ≤ mixedWorkload d γ ∧
          mixedWorkload d γ ≤ C * (infoWorkload d γ * Real.log (Real.log k)) ∧
          c * (infoWorkload d γ * Real.log k) ≤ certWorkload d γ ∧
          certWorkload d γ ≤ C * (infoWorkload d γ * Real.log k) ∧
          c * (infoWorkload d γ * Real.log k) ≤ singleCoverInf d γ 1 ∧
          singleCoverInf d γ 1 ≤ C * (infoWorkload d γ * Real.log k)) := by
  refine ⟨8500,1/512,64,by norm_num,by norm_num,by norm_num,?_,?_,?_,?_,?_⟩
  · intro ι _ _ _ d hd γ δ hγ hδ
    obtain ⟨hH,hJ,_,hB,_,_⟩ := theorem_7_3 d hd γ δ hγ hδ
    exact ⟨hH,(le_min_iff.mp hJ).1,hB⟩
  · intro ι β _ _ _ _ d hd γ hγ blk _ hsep
    exact le_antisymm (mixed_split_le d hd hγ.1 blk hsep) (mixed_split_ge d hd hγ.1 blk hsep)
  · intro ι _ _ _ d hd _ ht γ hγ hsep i
    have H := le_antisymm (symmetric_regional_upper d hd ht hγ.1 i)
      (symmetric_regional_floor d hd ht hγ.1 hsep i)
    unfold gap at H
    simpa only [div_eq_mul_inv,mul_comm] using H
  · intro m hm γ hγ
    exact critical_mixed_exact hm hγ.1
  · intro γ hγ N
    let m := max N 1
    have hm : 1 ≤ m := le_max_right _ _
    have hN : N ≤ m := le_max_left _ _
    have hb (j : ℕ) : j ≤ 16^j := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ]
        have H : 0 < (16:ℕ)^j := by positivity
        omega
    have hk : N ≤ sepCount m := by rw [sepCount_exact]; exact hN.trans ((hb m).trans (Nat.le_add_left _ _))
    obtain ⟨hd,hstrict,_⟩ := sepDist_metrics hm hγ.1
    exact ⟨sepCount m,hk,sepDist m γ,hd,hstrict,sep_E_finite hm hγ.1⟩



end

#print axioms solution
