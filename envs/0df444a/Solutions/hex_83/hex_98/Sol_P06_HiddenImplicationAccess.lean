-- Prove2me | solution 1 for P06_HiddenImplicationAccess
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T21:56:30.97784+00:00
-- url     : https://prove2.me/submissions/2cd07852-0d53-4208-9fc8-858402a023ea

import Definitions.hex_91.hex_5d.Def_P06_HiddenImplicationModel
import Mathlib.Tactic.Ring

noncomputable section
namespace HiddenIPS.Formula
open MvPolynomial
open scoped Classical
variable {n : ℕ} (G : Formula n)

abbrev coeffs : Subalgebra K (Poly (Fin n)) :=
  (rename (Subtype.val : G.visible → Fin n)).range

def moduleSpan : Submodule G.coeffs (Poly (Fin n)) :=
  Submodule.span G.coeffs (Set.range G.generator)

theorem cert_iff : G.certifies ↔ 1 ∈ G.moduleSpan := by
  rw [moduleSpan, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨fun i => ⟨_, c i, rfl⟩, hc⟩
  · rintro ⟨c, hc⟩
    choose a ha using fun i => (AlgHom.mem_range _).mp (c i).property
    refine ⟨a, ?_⟩
    simp_rw [ha]
    exact hc

theorem slot {c : Clause n} (hc : c ∈ G.clauses) : c.violation ∈ G.moduleSpan := by
  obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hc
  exact Submodule.subset_span ⟨.inl j, rfl⟩

theorem scale {a p : Poly (Fin n)} (ha : a ∈ G.coeffs) (hp : p ∈ G.moduleSpan) :
    a * p ∈ G.moduleSpan := G.moduleSpan.smul_mem ⟨a, ha⟩ hp

theorem visibleX {x : Fin n} (h : x ∈ G.visible) : (X x : Poly (Fin n)) ∈ G.coeffs :=
  ⟨X ⟨x, h⟩, rename_X _ _⟩

/-- A visible anchor A with derivations of 1-A and A(1-X_y). -/
theorem anchor {y : Fin n} (hy : G.reached y) :
    ∃ a ∈ G.coeffs, 1 - a ∈ G.moduleSpan ∧ a * (1 - X y) ∈ G.moduleSpan := by
  obtain ⟨x, hx, path⟩ := hy
  induction path with
  | refl =>
    refine ⟨1, G.coeffs.one_mem, by rw [sub_self]; exact G.moduleSpan.zero_mem, ?_⟩
    rw [one_mul]
    exact G.slot hx
  | @tail i j _ e ih =>
    obtain ⟨a, ha, h₁, h₂⟩ := ih
    have step : X i * (1 - X j) ∈ G.moduleSpan := G.slot e.1
    rcases e.2 with vi | vj | back
    · have hv := G.coeffs.sub_mem G.coeffs.one_mem (G.visibleX vi)
      refine ⟨X i, G.visibleX vi, ?_, step⟩
      have h := G.moduleSpan.add_mem (G.scale hv h₁) h₂
      convert h using 1
      ring
    · have hv := G.coeffs.sub_mem G.coeffs.one_mem (G.visibleX vj)
      refine ⟨a, ha, h₁, ?_⟩
      have h := G.moduleSpan.add_mem (G.scale hv h₂) (G.scale ha step)
      convert h using 1
      ring
    · have rev : X j * (1 - X i) ∈ G.moduleSpan := G.slot back
      refine ⟨a, ha, h₁, ?_⟩
      have h := G.moduleSpan.add_mem h₂ (G.scale ha (G.moduleSpan.sub_mem step rev))
      convert h using 1
      ring

theorem sufficient (h : G.conflict) : G.certifies := by
  apply G.cert_iff.mpr
  rcases h with he | ⟨y, hy, hn⟩
  · exact G.slot he
  obtain ⟨a, ha, h₁, h₂⟩ := G.anchor hy
  have last : X y ∈ G.moduleSpan := G.slot hn
  have h := G.moduleSpan.add_mem h₁ (G.moduleSpan.add_mem h₂ (G.scale ha last))
  convert h using 1
  ring

/-- Translation of two distinct hidden variables extracts the mixed term on a generator. -/
def pulse (i x : Fin n) : Poly (Fin n) := if i = x then 1 else 0

def delta (i j : Fin n) (p : Poly (Fin n)) : Poly (Fin n) :=
  aeval (fun x => X x + pulse i x + pulse j x) p -
  aeval (fun x => X x + pulse i x) p - aeval (fun x => X x + pulse j x) p + p

theorem delta_edge (i j x y : Fin n) :
    delta i j (edge x y) = -(pulse i x * pulse j y) - pulse i y * pulse j x := by
  simp only [edge, delta, map_mul, map_sub, map_one, aeval_X]
  ring

theorem fix_coeff (f : Fin n → Poly (Fin n)) (hf : ∀ x ∈ G.visible, f x = X x)
    {a : Poly (Fin n)} (ha : a ∈ G.coeffs) : aeval f a = a := by
  obtain ⟨p, rfl⟩ := (AlgHom.mem_range _).mp ha
  have h : (aeval f).comp (rename (Subtype.val : G.visible → Fin n)) =
      (rename (R := K) (Subtype.val : G.visible → Fin n)) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, rename_X, aeval_X]
    exact hf i.val i.property
  exact DFunLike.congr_fun h p

theorem delta_scale {i j : Fin n} (hi : i ∉ G.visible) (hj : j ∉ G.visible)
    {a : Poly (Fin n)} (ha : a ∈ G.coeffs) (p : Poly (Fin n)) :
    delta i j (a * p) = a * delta i j p := by
  have h₁ (x) (hx : x ∈ G.visible) : pulse i x = 0 :=
    if_neg (fun e : i = x => hi (e.symm ▸ hx))
  have h₂ (x) (hx : x ∈ G.visible) : pulse j x = 0 :=
    if_neg (fun e : j = x => hj (e.symm ▸ hx))
  simp only [delta, map_mul]
  rw [G.fix_coeff (fun x => X x + pulse i x + pulse j x)
        (fun x hx => by rw [h₁ x hx, h₂ x hx, add_zero, add_zero]) ha,
      G.fix_coeff (fun x => X x + pulse i x) (fun x hx => by rw [h₁ x hx, add_zero]) ha,
      G.fix_coeff (fun x => X x + pulse j x) (fun x hx => by rw [h₂ x hx, add_zero]) ha]
  ring

def dropped : Finset (Fin n × Fin n) := Finset.univ.filter fun e =>
  Clause.arc e.1 e.2 ∈ G.clauses ∧ e.1 ∉ G.visible ∧ e.2 ∉ G.visible ∧
    Clause.arc e.2 e.1 ∉ G.clauses

theorem mem_dropped (e : Fin n × Fin n) : e ∈ G.dropped ↔
    Clause.arc e.1 e.2 ∈ G.clauses ∧ e.1 ∉ G.visible ∧ e.2 ∉ G.visible ∧
    Clause.arc e.2 e.1 ∉ G.clauses := by simp [dropped]

/-- Sum over distinct ordered pairs, not over repeated occurrences. -/
def project (p : Poly (Fin n)) : Poly (Fin n) :=
  p + ∑ e ∈ G.dropped, delta e.1 e.2 p * edge e.1 e.2

theorem project_add (p q : Poly (Fin n)) : G.project (p + q) = G.project p + G.project q := by
  have hd (i j : Fin n) : delta i j (p + q) = delta i j p + delta i j q := by
    simp only [delta, map_add]; ring
  simp only [project, hd, add_mul, Finset.sum_add_distrib]
  ring

theorem project_scale {a : Poly (Fin n)} (ha : a ∈ G.coeffs) (p : Poly (Fin n)) :
    G.project (a * p) = a * G.project p := by
  rw [project, project, mul_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro e he
  obtain ⟨_, hi, hj, _⟩ := (G.mem_dropped e).mp he
  rw [G.delta_scale hi hj ha, mul_assoc]

theorem project_one : G.project 1 = 1 := by simp [project, delta]

theorem project_edge {x y : Fin n} (h : Clause.arc x y ∈ G.clauses) :
    G.project (edge x y) = if G.keep x y then edge x y else 0 := by
  have aux (e : Fin n × Fin n) (he : e ∈ G.dropped) :
      delta e.1 e.2 (edge x y) * edge e.1 e.2 =
        if e = (x, y) then -edge x y else 0 := by
    have nr : e ≠ (y, x) := by
      rintro rfl
      exact ((G.mem_dropped _).mp he).2.2.2 h
    rw [delta_edge]
    have hr : pulse e.1 y * pulse e.2 x = 0 := by
      by_cases hy : e.1 = y
      · have hx : e.2 ≠ x := fun hx => nr (Prod.ext hy hx)
        simp [pulse, hx]
      · simp [pulse, hy]
    rw [hr, sub_zero]
    by_cases eq : e = (x, y)
    · subst e; simp [pulse]
    · rw [if_neg eq]
      by_cases hx : e.1 = x
      · have hy : e.2 ≠ y := fun hy => eq (Prod.ext hx hy)
        simp [pulse, hy]
      · simp [pulse, hx]
  rw [project, Finset.sum_congr rfl aux, Finset.sum_ite_eq']
  have hd : (x, y) ∈ G.dropped ↔ ¬ G.keep x y := by
    simp [mem_dropped, keep, h, not_or]
  by_cases hk : G.keep x y <;> simp [hd, hk]

theorem project_bool (x : Fin n) :
    G.project (X x ^ 2 - X x) = X x ^ 2 - X x := by
  have aux (e : Fin n × Fin n) (he : e ∈ G.dropped) :
      delta e.1 e.2 (X x ^ 2 - X x) * edge e.1 e.2 = 0 := by
    have ne : e.1 ≠ e.2 := by
      obtain ⟨h, _, _, hn⟩ := (G.mem_dropped e).mp he
      intro eq; rw [eq] at h hn; exact hn h
    have hp : pulse e.1 x = 0 ∨ pulse e.2 x = 0 := by
      by_cases hx : e.1 = x
      · exact .inr (if_neg (fun hy => ne (hx.trans hy.symm)))
      · exact .inl (if_neg hx)
    apply mul_eq_zero_of_left
    simp only [delta, map_sub, map_pow, aeval_X]
    rcases hp with h | h <;> rw [h] <;> ring
  rw [project, Finset.sum_eq_zero aux, add_zero]

def assignment (x : Fin n) : K := if G.reached x then 1 else 0

theorem kill (hn : ¬ G.conflict) (s : G.Slot) :
    eval G.assignment (G.project (G.generator s)) = 0 := by
  cases s with
  | inr x =>
    rw [generator, project_bool, map_sub, map_pow, eval_X]
    unfold assignment
    split <;> simp
  | inl j =>
    have hc := G.clauses.get_mem j
    rw [generator]
    generalize G.clauses.get j = c at hc ⊢
    cases c with
    | empty => exact (hn (.inl hc)).elim
    | pos x =>
      have hr : G.reached x := ⟨x, hc, .refl⟩
      have hp : G.project (1 - X x) = 1 - X x := by
        simp [project, delta, sub_eq_add_neg, add_assoc, add_comm, add_left_comm]
      rw [Clause.violation, hp, map_sub, map_one, eval_X, assignment, if_pos hr, sub_self]
    | neg x =>
      have hr : ¬ G.reached x := fun h => hn (.inr ⟨x, h, hc⟩)
      have hp : G.project (X x) = X x := by simp [project, delta]
      rw [Clause.violation, hp, eval_X, assignment, if_neg hr]
    | arc x y =>
      rw [Clause.violation, G.project_edge hc]
      split
      · rename_i hk
        by_cases hr : G.reached x
        · obtain ⟨u, hu, path⟩ := hr
          have hy : G.reached y := ⟨u, hu, path.tail hk⟩
          simp [edge, assignment, hy]
        · simp [edge, assignment, hr]
      · exact map_zero _

theorem necessary (h : G.certifies) : G.conflict := by
  by_contra hn
  have vanish (p : Poly (Fin n)) (hp : p ∈ G.moduleSpan) : eval G.assignment (G.project p) = 0 := by
    induction hp using Submodule.span_induction with
    | mem q hq => obtain ⟨s, rfl⟩ := hq; exact G.kill hn s
    | zero => simp [project, delta]
    | add p q _ _ hp hq => rw [project_add, map_add, hp, hq, add_zero]
    | smul a p _ hp =>
      change eval G.assignment (G.project (a.val * p)) = 0
      rw [G.project_scale a.property, map_mul, hp, mul_zero]
  have bad := vanish 1 (G.cert_iff.mp h)
  rw [project_one, map_one] at bad
  exact one_ne_zero bad

end HiddenIPS.Formula

theorem solution : HiddenIPS.Statement := fun G => ⟨G.necessary, G.sufficient⟩
