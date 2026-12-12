-- Prove2me | solution 1 for P06SimultaneousTheorem
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-12T19:13:40.347383+00:00
-- url     : https://prove2.me/submissions/d7589762-26a7-4e32-b85d-d389dfe04828

import Definitions.hex_90.hex_25.Def_P06Simultaneous
import Mathlib.Tactic.Ring

noncomputable section
namespace P06Simultaneous
open MvPolynomial
variable {k n : ℕ} (A : Fin k → Base)

private theorem correct_gate (a : Fin n → Poly k) (b : Fin n → Wire k)
    (h : ∀ j, Correct A (a j) (b j)) (gate : Gate k n) :
    Correct A (ordinary a gate) (liftGate A b gate) := by
  constructor
  · intro j
    cases gate with
    | lit c => simp [ordinary,liftGate]
    | input v => simp [ordinary,liftGate]
    | add u v => simp [ordinary,liftGate,(h u).1,(h v).1]
    | mul u v => simp [ordinary,liftGate,(h u).1,(h v).1]
  · intro i
    cases gate with
    | lit c => simp [liftGate,CharTwo.add_self_eq_zero]
    | input v =>
      cases v with
      | inl x => simp [liftGate,substAt, CharTwo.add_self_eq_zero]
      | inr j =>
        by_cases he : j = i
        · subst j; simp [liftGate,substAt,pivot]
        · have hh : (j.val < i.val+1) ↔ j.val < i.val := by omega
          simp [liftGate,substAt,he,hh,CharTwo.add_self_eq_zero]
    | add u v =>
      simp only [liftGate,mul_add,← (h u).2,← (h v).2]
      ring
    | mul u v =>
      simp only [liftGate]
      rw [mul_add,← mul_assoc,← (h u).2,mul_left_comm (pivot A i) ((b u).mixed _),← (h v).2]
      let z := (b u).mixed (i.val+1) * (b v).mixed i.val
      calc
        _ = (b u).mixed i.val * (b v).mixed i.val +
            (b u).mixed (i.val+1) * (b v).mixed (i.val+1) + (z+z) := by
          rw [CharTwo.add_self_eq_zero,add_zero]
        _ = _ := by unfold z; ring

private theorem run_ok (d : Dag k n) :
    cost d ≤ n*(4*k+1) ∧ ∀ v, Correct A (run ordinary d v) (run (liftGate A) d v) := by
  induction d with
  | empty => exact ⟨by simp [cost], fun v => Fin.elim0 v⟩
  | @push r d g ih =>
    constructor
    · rw [cost,Nat.succ_mul]
      refine Nat.add_le_add ih.1 ?_
      cases g <;> simp only [newGates] <;> omega
    · intro v
      cases v using Fin.cases with
      | zero => simp only [run,Fin.cons_zero]; exact correct_gate A _ _ ih.2 g
      | succ j => simp only [run,Fin.cons_succ]; exact ih.2 j

private theorem positive (v : Label k) : 0 < wt A v := by
  cases v <;> simp [wt]

private def dilation (e : Label k →₀ ℕ) : Label k →₀ ℕ :=
  Finsupp.onFinset e.support (fun i => wt A i * e i) fun i hi =>
    Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hi)

private theorem dilation_support (e : Label k →₀ ℕ) : (dilation A e).support = e.support := by
  ext i
  simp [Finsupp.mem_support_iff,dilation,(positive A i).ne']

private theorem dilation_inj : Function.Injective (dilation A) := by
  intro b c he
  ext i
  exact Nat.eq_of_mul_eq_mul_left (positive A i) (DFunLike.congr_fun he i)

private def stretch := bind₁ (fun v : Label k => (X v : Poly k) ^ wt A v)

private theorem stretch_monomial (d : Label k →₀ ℕ) (c : ZMod 2) :
    stretch A (monomial d c) = monomial (dilation A d) c := by
  rw [stretch,bind₁_monomial,monomial_eq,Finsupp.prod,dilation_support]
  simp [dilation,pow_mul]

private theorem stretch_coeff (p : Poly k) (e : Label k →₀ ℕ) :
    coeff (dilation A e) (stretch A p) = coeff e p := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial d c => simp [stretch_monomial,coeff_monomial,(dilation_inj A).eq_iff]
  | add p r ih ir => rw [map_add,coeff_add,ih,ir,coeff_add]

private theorem upper (f : Label k → Poly k) (hf : ∀ v, (f v).totalDegree ≤ wt A v)
    (p : Poly k) : (bind₁ f p).totalDegree ≤ degree A p := by
  conv_lhs => rw [p.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro e he
  rw [bind₁_monomial]
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,zero_add]
  apply (totalDegree_finsetProd _ _).trans
  refine le_trans ?_ (Finset.le_sup (f:=fun d : Label k →₀ ℕ => d.sum fun v a => wt A v * a) he)
  apply Finset.sum_le_sum
  intro i _
  exact (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _ (hf i)).trans_eq (Nat.mul_comm _ _))

private theorem degree_eq (p : Poly k) : degree A p = (stretch A p).totalDegree := by
  refine le_antisymm (Finset.sup_le ?_) (upper A _ (fun v => (totalDegree_X_pow _ _).le) p)
  intro d hd
  have hd' : dilation A d ∈ (stretch A p).support := by
    rwa [mem_support_iff,stretch_coeff,← mem_support_iff]
  have := le_totalDegree hd'
  rw [Finsupp.sum,dilation_support] at this
  exact this

private theorem fixed (a : Base) : stretch A (rename Sum.inl a) = rename Sum.inl a := by
  induction a using MvPolynomial.induction_on with
  | C c => simp [stretch]
  | add a b ha hb => rw [map_add,map_add,ha,hb]
  | mul_X p i hp => rw [map_mul,map_mul,hp]; simp [stretch,wt]

private theorem mixed_le (p : Poly k) (j : ℕ) :
    degree A (bind₁ (substAt A j) p) ≤ degree A p := by
  rw [degree_eq,stretch,bind₁_bind₁]
  apply upper
  intro i
  change (stretch A (substAt A j i)).totalDegree ≤ wt A i
  cases i with
  | inl x => simp [substAt,stretch]
  | inr i =>
    simp only [substAt]
    split
    · rw [fixed]; exact (totalDegree_rename_le _ _).trans (le_max_right _ _)
    · simp [stretch]

private theorem pivot_degree (i : Fin k) : (stretch A (pivot A i)).totalDegree = wt A (.inr i) := by
  rw [pivot,map_add,fixed,stretch,bind₁_X_right]
  let a : Poly k := rename Sum.inl (A i)
  let w := wt A (.inr i)
  change ((X (.inr i) : Poly k)^w + a).totalDegree = w
  have ha : a.degreeOf (.inr i) = 0 := by
    by_contra he
    obtain ⟨x,_,hx⟩ := mem_vars_rename _ _ (mem_vars_iff_degreeOf_ne_zero.mpr he)
    cases hx
  have hw : a.degreeOf (.inr i) < ((X (.inr i) : Poly k)^w).degreeOf (.inr i) := by
    rw [ha,degreeOf_X_self_pow]; exact positive A _
  apply le_antisymm
  · exact (totalDegree_add _ _).trans (max_le (totalDegree_X_pow _ _).le
      ((totalDegree_rename_le _ _).trans (le_max_right _ _)))
  · have h := degreeOf_le_totalDegree ((X (.inr i) : Poly k)^w + a) (.inr i)
    rwa [degreeOf_add_eq_of_degreeOf_lt hw,degreeOf_X_self_pow] at h

private theorem telescope {p : Poly k} {w : Wire k} (h : Correct A p w) :
    p + w.mixed k = ∑ i, pivot A i * w.quotient i := by
  have h0 : w.mixed 0 = p := by
    have he : substAt A 0 = X := by funext i; cases i <;> simp [substAt]
    rw [h.1,he,bind₁_X_left]; rfl
  have hs := Finset.sum_range_sub' w.mixed k
  rw [← Fin.sum_univ_eq_sum_range] at hs
  simpa only [CharTwo.sub_eq_add,h.2,h0] using hs.symm

end P06Simultaneous
open P06Simultaneous MvPolynomial

theorem solution : ∀ (k n : ℕ) (A : Fin k → P06Simultaneous.Base) (d : P06Simultaneous.Dag k n), P06Simultaneous.Result A d := by
  intro k n A d
  obtain ⟨hc,hv⟩ := run_ok A d
  refine ⟨hc,?_⟩
  intro v
  let w := run (liftGate A) d v
  let p := run ordinary d v
  have h : Correct A p w := hv v
  have mix (j : ℕ) : degree A (w.mixed j) ≤ degree A p := by
    rw [h.1]; exact mixed_le A p j
  refine ⟨h,mix,telescope A h,?_⟩
  intro i hq
  have hf : stretch A (pivot A i) ≠ 0 := by
    intro e
    have := pivot_degree A i
    rw [e,totalDegree_zero] at this
    exact (positive A (.inr i)).ne this
  have hsq : stretch A (w.quotient i) ≠ 0 := by
    intro e
    apply hq
    ext m
    rw [← stretch_coeff A,e,coeff_zero,coeff_zero]
  have add : (stretch A (w.mixed i.val + w.mixed (i.val+1))).totalDegree ≤ degree A p := by
    rw [map_add]
    exact (totalDegree_add _ _).trans (max_le (by rw [← degree_eq]; exact mix _)
      (by rw [← degree_eq]; exact mix _))
  rw [h.2,map_mul,totalDegree_mul_of_isDomain hf hsq,pivot_degree,← degree_eq,add_comm] at add
  exact add
