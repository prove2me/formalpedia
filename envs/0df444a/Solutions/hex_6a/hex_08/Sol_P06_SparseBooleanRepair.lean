-- Prove2me | solution 1 for P06_SparseBooleanRepair
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T21:54:26.254455+00:00
-- url     : https://prove2.me/submissions/b7cf339d-322e-4539-a7ec-ab7a32c73f9e

import Definitions.hex_18.hex_ce.Def_P06_SparseBooleanRepairModel

noncomputable section
namespace SparseRepair
open MvPolynomial
variable {n m : Nat} {k : Nat} {s : Set (Cert n m)}

theorem Built.free (h : Built k s) :
    (0 : Cert n m) ∈ s ∧ (1 : Cert n m) ∈ s ∧ ∀ i, X i ∈ s := by
  induction h with
  | inputs => exact ⟨Or.inl rfl, Or.inr (Or.inl rfl), fun i => Or.inr (Or.inr ⟨i,rfl⟩)⟩
  | add _ _ _ ih | mul _ _ _ ih =>
    exact ⟨Set.mem_insert_of_mem _ ih.1, Set.mem_insert_of_mem _ ih.2.1,
      fun i => Set.mem_insert_of_mem _ (ih.2.2 i)⟩
  | join _ _ ih _ => exact ⟨Or.inl ih.1, Or.inl ih.2.1, fun i => Or.inl (ih.2.2 i)⟩
  | weaken _ _ ih => exact ih

theorem Built.lit (h : Built k s) (l : Lit n) :
    ∃ t, Built (k+1) t ∧ s ⊆ t ∧ factor xx l ∈ t := by
  rcases l with ⟨i,b⟩
  have hi : xx i ∈ s := h.free.2.2 _
  cases b
  · exact ⟨s, h.weaken (by omega), Set.Subset.rfl, hi⟩
  · exact ⟨_, h.add h.free.2.1 hi, Set.subset_insert _ _, Set.mem_insert _ _⟩

theorem litDegree (l : Lit n) : (factor xx l : Cert n m).totalDegree ≤ 1 := by
  unfold factor xx
  split
  · exact (totalDegree_add _ _).trans (by simp)
  · simp

theorem litVar (l : Lit n) (i : Fin n) :
    (factor X l : Poly n).degreeOf i ≤ if i = l.1 then 1 else 0 := by
  unfold factor
  split
  · exact (degreeOf_add_le _ _ _).trans (by simp [degreeOf_X])
  · simp [degreeOf_X]

theorem subLit (y : Fin m → Poly n) (z : Fin n → Poly n) (l : Lit n) :
    substitute y z (factor xx l) = factor X l := by
  simp [factor, xx, substitute, apply_ite]

theorem subZ (y : Fin m → Poly n) (z : Fin n → Poly n) (i : Fin n) :
    substitute y z (zz i) = z i := by simp [substitute, zz]

theorem Linear.vanish {p : Cert n m} (hp : Linear p) : substitute 0 0 p = 0 := by
  induction hp with
  | zero => exact map_zero _
  | slot i => exact subZ _ _ _
  | times l _ ih => rw [map_mul, ih, mul_zero]
  | plus _ _ ih ig => rw [map_add, ih, ig, zero_add]

theorem Linear.cube {p : Cert n m} (hp : Linear p) (F : Native n m) (a : Fin n → K) :
    eval a (spec F p) = 0 := by
  induction hp with
  | zero => simp
  | slot i =>
    unfold spec
    rw [subZ]
    simp only [bit, map_add, map_mul, eval_X]
    exact (show ∀ b : K, b*b+b = 0 by decide) (a i)
  | times l _ ih => rw [map_mul, map_mul, ih, mul_zero]
  | plus _ _ ih ig => rw [map_add, map_add, ih, ig, zero_add]

theorem square (l : Lit n) :
    (factor X l : Poly n) * factor X l = factor X l + bit l.1 := by
  have h := CharTwo.add_self_eq_zero (X l.1 : Poly n)
  unfold factor bit
  split
  · ring
  · rw [add_left_comm, h, add_zero]

theorem opposite (i : Fin n) (b : Bool) :
    (factor X (i,b) : Poly n) * factor X (i,!b) = bit i := by
  cases b <;> simp [factor, bit] <;> ring

/-- The second wire carries a multilinear representative. The last condition lets
    a repeated factor reuse that wire as the coefficient of a Boolean slot. -/
structure Good (F : Native n m) (ls : List (Lit n)) (r q : Cert n m) : Prop where
  linear : Linear r
  small : r = 0 ∨ r.totalDegree < ls.length
  qdeg : q.totalDegree ≤ ls.length
  coeff : ∀ i, Linear (q * zz i)
  identity : product X ls + spec F r = spec F q
  multi : ∀ i, (spec F q).degreeOf i ≤ 1
  absent : ∀ i, (∀ l ∈ ls, i ≠ l.1) → (spec F q).degreeOf i = 0

def Repaired (F : Native n m) (ls : List (Lit n)) : Prop :=
  ∃ r q s, Good F ls r q ∧ Built (5 * ls.length) s ∧ r ∈ s ∧ q ∈ s

theorem empty (F : Native n m) : Repaired F [] := by
  refine ⟨0,1,_, ⟨.zero, Or.inl rfl, by simp, ?_, by simp [product],
    by simp, by simp⟩, .inputs, Or.inl rfl, Or.inr (Or.inl rfl)⟩
  intro i
  rw [one_mul]
  exact .slot i

theorem conflictWire (F : Native n m) (ls : List (Lit n)) (i : Fin n) :
    ∃ r s, Linear r ∧ r.totalDegree ≤ ls.length + 1 ∧
      spec F r = product X ls * bit i ∧ Built (2 * ls.length) s ∧ r ∈ s := by
  induction ls with
  | nil =>
    refine ⟨zz i, _, .slot i, by simp [zz], ?_, .inputs, Or.inr (Or.inr ⟨_,rfl⟩)⟩
    simp [product, spec, subZ]
  | cons l ls ih =>
    obtain ⟨r,s,hl,hd,he,hb,hr⟩ := ih
    obtain ⟨t,ht,hsub,hf⟩ := hb.lit l
    refine ⟨factor xx l * r, _, .times l hl, ?_, ?_,
      (ht.mul hf (hsub hr)).weaken (by simp; omega), Set.mem_insert _ _⟩
    · exact (totalDegree_mul _ _).trans (by have := litDegree (m:=m) l; simp; omega)
    · rw [map_mul, he, show spec F (factor xx l) = factor X l from subLit _ _ _]
      simp [product, mul_assoc]

theorem conflict (F : Native n m) (l : Lit n) (ls : List (Lit n)) :
    Repaired F (l :: (l.1,!l.2) :: ls) := by
  obtain ⟨r,s,hl,hd,he,hb,hr⟩ := conflictWire F ls l.1
  refine ⟨r,0,s, ⟨hl, Or.inr (by simp; omega), by simp, ?_, ?_, by simp, by simp⟩,
    hb.weaken (by simp; omega), hr, hb.free.1⟩
  · intro i; rw [zero_mul]; exact .zero
  · rw [he, map_zero]
    change factor X l * (factor X (l.1,!l.2) * product X ls) + _ = _
    rw [← mul_assoc, opposite l.1 l.2, mul_comm, CharTwo.add_self_eq_zero]

theorem startGroup {F : Native n m} {ls : List (Lit n)} {r q : Cert n m}
    (g : Good F ls r q) (l : Lit n) (h : ∀ a ∈ ls, l.1 ≠ a.1) :
    Good F (l :: ls) (factor xx l * r) (factor xx l * q) := by
  have hd := litDegree (m:=m) l
  have he : spec F (factor xx l) = factor X l := subLit _ _ _
  refine ⟨.times l g.linear, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases g.small with hr | hr
    · left; rw [hr, mul_zero]
    · right; have := totalDegree_mul (factor xx l) r; simp only [List.length_cons]; omega
  · exact (totalDegree_mul _ _).trans (by have := g.qdeg; simp only [List.length_cons]; omega)
  · intro i; rw [mul_assoc]; exact .times l (g.coeff i)
  · rw [map_mul, map_mul, he, ← g.identity, mul_add]
    rfl
  · intro i
    rw [map_mul, he]
    apply (degreeOf_mul_le _ _ _).trans
    have hf := litVar l i
    by_cases hi : i = l.1
    · subst i; rw [g.absent _ h]; simp at hf; omega
    · simp [hi] at hf; have := g.multi i; omega
  · intro i hi
    rw [map_mul, he]
    have hf := litVar l i
    have hn := hi l (by simp)
    simp [hn] at hf
    have ht := g.absent i (fun a ha => hi a (List.mem_cons_of_mem _ ha))
    have := degreeOf_mul_le i (factor X l) (spec F q)
    omega

theorem repeatGroup {F : Native n m} {ls : List (Lit n)} {r q : Cert n m} (l : Lit n)
    (g : Good F ls r (factor xx l * q))
    (hc : Linear (q * zz l.1)) (hd : q.totalDegree < ls.length) :
    Good F (l :: ls) (factor xx l * r + q * zz l.1) (factor xx l * q) := by
  refine ⟨.plus (.times l g.linear) hc, Or.inr ?_, by have := g.qdeg; simp only [List.length_cons]; omega,
    g.coeff, ?_, g.multi, fun i hi => g.absent i (fun a ha => hi a (List.mem_cons_of_mem _ ha))⟩
  · have hr : r.totalDegree < ls.length := by
      rcases g.small with h | h
      · rw [h, totalDegree_zero]; omega
      · exact h
    have h1 := totalDegree_mul (factor xx l) r
    have h2 := totalDegree_mul q (zz l.1)
    have h3 := litDegree (m:=m) l
    simp only [zz, totalDegree_X] at h2
    apply lt_of_le_of_lt (totalDegree_add _ _)
    simp only [List.length_cons, zz]; omega
  · have he : spec F (factor xx l) = factor X l := subLit _ _ _
    have hz : spec F (zz l.1) = bit l.1 := subZ _ _ _
    change factor X l * product X ls + _ = _
    rw [map_add, map_mul, map_mul, he, hz, ← add_assoc, ← mul_add, g.identity,
      map_mul, he, ← mul_assoc, square, add_mul, mul_comm (bit _), add_assoc,
      CharTwo.add_self_eq_zero, add_zero]

theorem group {F : Native n m} {ls : List (Lit n)} (l : Lit n)
    (h : ∀ a ∈ ls, l.1 ≠ a.1) (hr : Repaired F ls) (k : Nat) :
    Repaired F (l :: (List.replicate k l ++ ls)) := by
  obtain ⟨r,q,s,g,hb,hr,hq⟩ := hr
  suffices ∀ j : Nat, ∃ p t, Good F (l :: (List.replicate j l ++ ls)) p (factor xx l * q) ∧
      Built (5*(j+ls.length+1)) t ∧ p ∈ t ∧ factor xx l * q ∈ t ∧ q ∈ t by
    obtain ⟨p,t,gp,ht,hp,hf,_⟩ := this k
    exact ⟨p,factor xx l * q,t,gp,by simpa using ht,hp,hf⟩
  intro j
  induction j with
  | zero =>
    obtain ⟨t,ht,hs,hf⟩ := hb.lit l
    have h1 := ht.mul hf (hs hr)
    have h2 := h1.mul (Set.mem_insert_of_mem _ hf) (Set.mem_insert_of_mem _ (hs hq))
    exact ⟨_,_,startGroup g l h,h2.weaken (by omega),
      Set.mem_insert_of_mem _ (Set.mem_insert _ _),Set.mem_insert _ _,
      Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (hs hq))⟩
  | succ j ih =>
    obtain ⟨p,t,gp,ht,hp,hf,hq'⟩ := ih
    obtain ⟨u,hu,hs,hl⟩ := ht.lit l
    have h1 := hu.mul hl (hs hp)
    have hz : zz l.1 ∈ insert (factor xx l * p) u := h1.free.2.2 _
    have h2 := h1.mul (Set.mem_insert_of_mem _ (hs hq')) hz
    have h3 := h2.add (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) (Set.mem_insert _ _)
    rw [List.replicate_succ, List.cons_append]
    refine ⟨_,_,repeatGroup l gp (g.coeff _) ?_,h3.weaken (by omega),Set.mem_insert _ _,?_,?_⟩
    · have := g.qdeg; simp only [List.length_cons, List.length_append, List.length_replicate]; omega
    · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (hs hf)))
    · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (hs hq')))

theorem collect (l : Lit n) (ls : List (Lit n)) :
    ∃ k t, ls.Perm (List.replicate k l ++ t) ∧ l ∉ t := by
  induction ls with
  | nil => exact ⟨0,[],List.Perm.refl _,by simp⟩
  | cons a ls ih =>
    obtain ⟨k,t,h,hn⟩ := ih
    by_cases ha : a = l
    · subst a; exact ⟨k+1,t,by rw [List.replicate_succ]; exact h.cons _,hn⟩
    · refine ⟨k,a::t,?_,by simp [Ne.symm ha,hn]⟩
      exact (h.cons _).trans List.perm_middle.symm

theorem perm {F : Native n m} {ls t : List (Lit n)} (h : ls.Perm t)
    (hr : Repaired F t) : Repaired F ls := by
  obtain ⟨r,q,s,g,hb,hr,hq⟩ := hr
  have he : (product X ls : Poly n) = product X t := (h.map _).prod_eq
  refine ⟨r,q,s,⟨g.linear, by rw [h.length_eq]; exact g.small, by rw [h.length_eq]; exact g.qdeg,
    g.coeff, by rw [he]; exact g.identity, g.multi, ?_⟩,by rw [h.length_eq]; exact hb,hr,hq⟩
  exact fun i hi => g.absent i (fun a ha => hi a (h.mem_iff.mpr ha))

theorem repair (F : Native n m) (ls : List (Lit n)) : Repaired F ls := by
  match ls with
  | [] => exact empty F
  | l :: rest =>
    by_cases hc : (l.1,!l.2) ∈ rest
    · exact perm ((List.perm_cons_erase hc).cons l) (conflict F l _)
    obtain ⟨k,t,h,hn⟩ := collect l rest
    have ht : ∀ a ∈ t, l.1 ≠ a.1 := by
      rintro ⟨i,b⟩ ha he
      have hc' : (l.1,!l.2) ∉ t := fun hm => hc (h.mem_iff.mpr (List.mem_append_right _ hm))
      change l.1 = i at he
      subst i
      cases hb : l.2 <;> cases b <;> simp [hb] at hc' <;>
        first | exact hc' ha | exact hn (by simpa [← hb] using ha)
    exact perm (h.cons l) (group l ht (repair F t) k)
termination_by ls.length
decreasing_by rw [List.length_cons, h.length_eq, List.length_append]; omega

theorem mono (F : Native n m) (t : Term m) :
    spec F (monomialY t) = product X (t.flatMap F) ∧
    (monomialY t : Cert n m).totalDegree ≤ t.length ∧
    ∃ s, Built t.length s ∧ (monomialY t : Cert n m) ∈ s := by
  induction t with
  | nil => exact ⟨by simp [monomialY, product],by simp [monomialY],_,.inputs,Or.inr (Or.inl rfl)⟩
  | cons j t ih =>
    obtain ⟨he,hd,s,hb,hy⟩ := ih
    have hj : yy j ∈ s := hb.free.2.2 _
    have hm : (monomialY (j::t) : Cert n m) = yy j * monomialY t := rfl
    rw [hm, map_mul, he]
    refine ⟨?_,(totalDegree_mul _ _).trans ?_,_,hb.mul hj hy,Set.mem_insert _ _⟩
    · have h : spec F (yy j) = product X (F j) := by simp [spec, substitute, yy, native]
      rw [h]; simp [product]
    · rw [yy, totalDegree_X, List.length_cons, add_comm]; omega

theorem zeroOriginal (ts : List (Term m)) (hne : ∀ t ∈ ts, t ≠ []) :
    substitute 0 0 (original ts : Cert n m) = 0 := by
  induction ts with
  | nil => simp [original]
  | cons t ts ih =>
    have ht := ih (fun u hu => hne u (List.mem_cons_of_mem _ hu))
    change substitute 0 0 (monomialY t + original ts : Cert n m) = _
    rw [map_add, ht, add_zero]
    cases t with
    | nil => exact (hne [] (by simp) rfl).elim
    | cons j js => simp [monomialY, yy, substitute]

theorem combine (F : Native n m) (ts : List (Term m)) (d D : Nat)
    (hd : ∀ t ∈ ts, t.length ≤ d) (hD : ∀ t ∈ ts, (t.flatMap F).length ≤ D) :
    ∃ r : Cert n m, Linear r ∧ r.totalDegree ≤ D-1 ∧
      (original ts + r).totalDegree ≤ max d (D-1) ∧
      (∀ i, (spec F (original ts + r)).degreeOf i ≤ 1) ∧
      ∃ s, Built (weight F ts) s ∧ original ts + r ∈ s := by
  induction ts with
  | nil =>
    refine ⟨0,.zero,by simp,by simp [original],by simp [original],_,.inputs,?_⟩
    left; simp [original]
  | cons t ts ih =>
    obtain ⟨u,ul,ud,uc,um,s,hs,hu⟩ := ih (fun a ha => hd a (List.mem_cons_of_mem _ ha))
      (fun a ha => hD a (List.mem_cons_of_mem _ ha))
    obtain ⟨r,q,v,g,hv,hr,_⟩ := repair F (t.flatMap F)
    obtain ⟨he,hm,w,hw,hy⟩ := mono F t
    have rd : r.totalDegree ≤ D-1 := by
      have h := hD t (by simp)
      rcases g.small with e | e
      · simp [e]
      · omega
    have eq : (original (t::ts) + (r+u) : Cert n m) =
        (monomialY t + r) + (original ts + u) := by
      change monomialY t + original ts + (r+u) = _
      exact add_add_add_comm _ _ _ _
    refine ⟨r+u,.plus g.linear ul,(totalDegree_add _ _).trans (max_le rd ud),?_⟩
    rw [eq]
    refine ⟨(totalDegree_add _ _).trans (max_le ?_ uc),?_,?_⟩
    · exact (totalDegree_add _ _).trans (max_le (hm.trans ((hd _ (by simp)).trans (le_max_left _ _)))
        (rd.trans (le_max_right _ _)))
    · intro i
      rw [map_add, map_add, he, g.identity]
      exact (degreeOf_add_le _ _ _).trans (max_le (g.multi i) (um i))
    · have h1 := (hw.join hv).add (Or.inl hy) (Or.inr hr)
      have h2 := (h1.join hs).add (Or.inl (Set.mem_insert _ _)) (Or.inr hu)
      exact ⟨_,h2.weaken (by simp only [weight, List.map_cons, List.sum_cons] at *; omega),
        Set.mem_insert _ _⟩

theorem unique (p : Poly n) (hm : ∀ i, p.degreeOf i ≤ 1)
    (he : ∀ a : Fin n → K, eval a p = 1) : p = 1 := by
  have hz : p + 1 = 0 := by
    apply eq_zero_of_eval_zero_at_prod_finset _ (fun _ => Finset.univ)
    · intro i
      have hd := (degreeOf_add_le i p 1).trans (max_le (hm i) (by simp))
      simpa [K] using hd
    · intro a _
      rw [map_add, he, map_one, CharTwo.add_self_eq_zero]
  exact add_right_cancel (hz.trans (CharTwo.add_self_eq_zero 1).symm)

end SparseRepair

open SparseRepair MvPolynomial

theorem solution {n m : Nat} (F : Native n m) (ts : List (Term m)) (d D : Nat)
    (hne : ∀ t ∈ ts, t ≠ []) (hd : ∀ t ∈ ts, t.length ≤ d)
    (hD : ∀ t ∈ ts, (t.flatMap F).length ≤ D)
    (hcube : ∀ a : Fin n → K, eval a (spec F (original ts)) = 1) :
    SparseRepair.Statement F ts d D := by
  obtain ⟨r,hl,hr,hc,hm,hw⟩ := combine F ts d D hd hD
  refine ⟨r,hl,hr,hl.vanish,?_,SparseRepair.unique _ hm ?_,hc,hw⟩
  · rw [map_add, zeroOriginal ts hne, hl.vanish, zero_add]
  · intro a
    rw [map_add, map_add, hcube, hl.cube, add_zero]

#print axioms solution
