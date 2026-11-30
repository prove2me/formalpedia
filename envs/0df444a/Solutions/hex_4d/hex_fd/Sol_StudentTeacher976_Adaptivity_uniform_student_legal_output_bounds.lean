-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.uniform_student_legal_output_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T08:56:41.902863+00:00
-- url     : https://prove2.me/submissions/e6eb9a7d-2f84-476f-82ca-560957d1fca2

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
import Theorems.hex_51.hex_a6.Thm_StudentTeacher976_Adaptivity_uniform_word_output_polynomial_bound

set_option autoImplicit false

section

set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.UniformLegalBounds
open QAdvFew.PoQOracle

private theorem eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  simp only [Polynomial.eval_eq_sum, Polynomial.sum]
  apply Finset.sum_le_sum
  intro j hj
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h j)

private theorem resource_bound (r : ℕ → ℕ) (hr : PolyTimeLength r) :
    ∃ A : Polynomial ℕ, ∀ n, resource r n ≤ A.eval n := by
  obtain ⟨p,hp⟩ := uniform_word_output_polynomial_bound
    (F := fun x : Word => List.replicate (r x.length) true) hr
  refine ⟨p.comp (Polynomial.X+1), ?_⟩
  intro n
  have hh := hp (List.replicate (max 1 n) true)
  simp only [List.length_replicate] at hh
  exact hh.trans (by simpa only [Polynomial.eval_comp,Polynomial.eval_add,
    Polynomial.eval_X,Polynomial.eval_one] using eval_mono p (show max 1 n ≤ n+1 by omega))

private theorem tuple_cons_length (a : Word) (l : List Word) :
    (tup (a::l)).length = 2*a.length+2+(tup l).length := by
  have he : tup (a::l)=a.flatMap (fun b => [true,b]) ++ [false,false] ++ tup l := rfl
  rw [he]
  simp only [List.length_append,List.length_cons,List.length_nil]
  have hh : (a.flatMap fun b => [true,b]).length=2*a.length := by simp [Nat.mul_comm]
  rw [hh]

private theorem tuple_bound (l : List Word) (B : ℕ) (h : ∀ w ∈ l, w.length ≤ B) :
    (tup l).length ≤ 2*l.length*(B+1) := by
  induction l with
  | nil => simp [tup]
  | cons a l ih =>
    have ha := h a List.mem_cons_self
    have hl := ih (fun w hw => h w (List.mem_cons_of_mem a hw))
    rw [tuple_cons_length,List.length_cons]
    nlinarith

private theorem member_length {l : List Word} {w : Word} (hw : w ∈ l) :
    w.length ≤ (tup l).length := by
  induction l with
  | nil => simp at hw
  | cons a l ih =>
    rw [tuple_cons_length]
    rcases List.mem_cons.mp hw with rfl | hw
    · omega
    · have hh := ih hw
      omega

/-- Polynomial bounds follow from the actual uniform computation on every legal
history. No batch-arity, winning or teacher-honesty premise is used. -/
theorem bounds (i : ℕ) (f : Student) (hf : UniformStudent i f)
    (r q : ℕ → ℕ) (hr : PolyTimeLength r) (hq : PolyTimeLength q)
    (c : Polynomial ℕ) :
    ∃ d : Polynomial ℕ, ∀ x t H, t < resource r x.length →
      HistoryShape t (resource q x.length) (c.eval x.length) H →
      (tup (f x t H)).length ≤ d.eval x.length ∧
        ∀ y ∈ f x t H, y.length ≤ d.eval x.length := by
  obtain ⟨F,hF,hFs⟩ := hf
  obtain ⟨p,hp⟩ := uniform_word_output_polynomial_bound hF
  obtain ⟨A,hA⟩ := resource_bound r hr
  obtain ⟨B,hB⟩ := resource_bound q hq
  let E : Polynomial ℕ := 2*Polynomial.X+2*(A+1)+4*A*(2*B*(c+1)+1)+6
  refine ⟨p.comp E, ?_⟩
  intro x t H ht hH
  have htA : t ≤ A.eval x.length := ht.le.trans (hA _)
  have hrows : ∀ w ∈ H.map tup, w.length ≤ 2*(B.eval x.length)*(c.eval x.length+1) := by
    intro w hw
    obtain ⟨C,hC,rfl⟩ := List.mem_map.mp hw
    obtain ⟨hlen,hwidth⟩ := hH.2 C hC
    have hh := tuple_bound C (c.eval x.length) (fun z hz => (hwidth z hz).le)
    rw [hlen] at hh
    exact hh.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (hB _)))
  have hhist := tuple_bound (H.map tup) (2*(B.eval x.length)*(c.eval x.length+1)) hrows
  simp only [List.length_map,hH.1] at hhist
  have hhist' : (tup (H.map tup)).length ≤
      2*(A.eval x.length)*(2*(B.eval x.length)*(c.eval x.length+1)+1) :=
    hhist.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 htA))
  have hin : (tup [x,List.replicate (t+1) true,tup (H.map tup)]).length ≤ E.eval x.length := by
    rw [tuple_cons_length,tuple_cons_length,tuple_cons_length]
    simp only [List.length_replicate]
    change 2*x.length+2+(2*(t+1)+2+(2*(tup (H.map tup)).length+2+0)) ≤ _
    simp only [E,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,
      Polynomial.eval_ofNat,Polynomial.eval_one]
    nlinarith only [hhist',htA]
  have hh := (hp (tup [x,List.replicate (t+1) true,tup (H.map tup)])).trans (eval_mono p hin)
  rw [hFs] at hh
  have hout : (tup (f x t H)).length ≤ (p.comp E).eval x.length := by
    simpa only [Polynomial.eval_comp] using hh
  exact ⟨hout,fun y hy => (member_length hy).trans hout⟩

end StudentTeacher976.Adaptivity.UniformLegalBounds
end

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
theorem solution (i : ℕ) (f : Student) (hf : UniformStudent i f)
    (r q : ℕ → ℕ) (hr : PolyTimeLength r) (hq : PolyTimeLength q)
    (c : Polynomial ℕ) :
    ∃ d : Polynomial ℕ, ∀ x t H, t < resource r x.length →
      HistoryShape t (resource q x.length) (c.eval x.length) H →
      (tup (f x t H)).length ≤ d.eval x.length ∧
        ∀ y ∈ f x t H, y.length ≤ d.eval x.length := UniformLegalBounds.bounds i f hf r q hr hq c
end
