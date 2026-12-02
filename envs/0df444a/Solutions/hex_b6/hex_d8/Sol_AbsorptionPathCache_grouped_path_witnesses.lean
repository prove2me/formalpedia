-- Prove2me | solution 1 for AbsorptionPathCache.grouped_path_witnesses
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-01T09:13:19.642422+00:00
-- url     : https://prove2.me/submissions/3e862929-d1f7-40e0-8ffd-ebbbc306cbf9

import Definitions.hex_54.hex_4b.Def_Def_AbsorptionPathCache
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Data.List.Sort
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Max

-- Source module: PathFactor
noncomputable section

namespace AbsorptionPathCache

private theorem zero_placeholder_certificate {n : ℕ} (q : Poly n) :
    zeroPlaceholder (defectCertificate q) = 0 := by
  simp [zeroPlaceholder, defectCertificate, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]

private theorem substitute_defect_certificate {n : ℕ} (p q : Poly n) :
    substituteDefect p (defectCertificate q) = q * booleanDefect p := by
  simp [substituteDefect, defectCertificate, MvPolynomial.eval₂_mul,
    MvPolynomial.eval₂_rename, Function.comp_def, MvPolynomial.eval₂_eta]

private theorem degree_one_add_le {n : ℕ} (p : Poly n) (hp : p.totalDegree ≤ n) :
    (1 + p).totalDegree ≤ n := by
  exact le_trans (MvPolynomial.totalDegree_add _ _) (max_le (by simp) hp)

private theorem outer_and_violation_degree {n : ℕ} (p r : Poly n)
    (hp : p.totalDegree ≤ n) (hr : r.totalDegree ≤ n) :
    ∀ i, (outerAndViolation p r i).totalDegree ≤ 3 * n := by
  have h1p := degree_one_add_le p hp
  have h1r := degree_one_add_le r hr
  have h0 : (p * (1 + p)).totalDegree ≤ 3 * n := by
    apply le_trans (MvPolynomial.totalDegree_mul _ _)
    omega
  have h1 : ((1 + r) * p).totalDegree ≤ 3 * n := by
    apply le_trans (MvPolynomial.totalDegree_mul _ _)
    omega
  have h2 : (p * r * (1 + p)).totalDegree ≤ 3 * n := by
    apply le_trans (MvPolynomial.totalDegree_mul _ _)
    have hh := MvPolynomial.totalDegree_mul p r
    omega
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private theorem outer_or_violation_degree {n : ℕ} (p r : Poly n)
    (hp : p.totalDegree ≤ n) (hr : r.totalDegree ≤ n) :
    ∀ i, (outerOrViolation p r i).totalDegree ≤ 3 * n := by
  have h1p := degree_one_add_le p hp
  have h1r := degree_one_add_le r hr
  have h0 : (p * (1 + p)).totalDegree ≤ 3 * n := by
    apply le_trans (MvPolynomial.totalDegree_mul _ _)
    omega
  have h1 : (r * (1 + p)).totalDegree ≤ 3 * n := by
    apply le_trans (MvPolynomial.totalDegree_mul _ _)
    omega
  have h2 : ((1 + p) * (1 + r) * p).totalDegree ≤ 3 * n := by
    apply le_trans (MvPolynomial.totalDegree_mul _ _)
    have hh := MvPolynomial.totalDegree_mul (1 + p) (1 + r)
    omega
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

def pathFactor {n s : ℕ} (g : Graph n s) : Fin s → List (Fin s) → Poly n
  | _, [] => 1
  | v, w :: rest =>
      match g.node v with
      | .gate l r =>
          normalized g.isAnd (if w = l then g.value r else g.value l) *
            pathFactor g w rest
      | _ => 1

private theorem normalized_gate_product {n : ℕ} (isAnd : Bool) (p q : Poly n) :
    normalized isAnd (gateValue isAnd p q) =
      normalized isAnd p * normalized isAnd q := by
  cases isAnd with
  | true => simp [normalized, gateValue]
  | false =>
      have hchar : (1 : Poly n) + 1 = 0 := by
        change MvPolynomial.C (1 : F2) + MvPolynomial.C (1 : F2) = 0
        rw [← map_add]

        rw [show (1 : F2) + 1 = 0 by decide]
        exact map_zero _
      simp [normalized, gateValue, hchar, ← add_assoc]

private theorem graph_value_degree_support {n s : ℕ} (g : Graph n s) (v : Fin s) :
    (g.value v).totalDegree ≤ (g.support v).card := by
  have aux : ∀ k (v : Fin s), s - v.val = k →
      (g.value v).totalDegree ≤ (g.support v).card := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
        intro v hv
        cases hn : g.node v with
        | «variable» x =>
            have hc := g.correct v
            simp only [hn] at hc
            rcases hc with ⟨hvalue, hsupp⟩
            rw [hvalue, hsupp]
            simp
        | «constant» c =>
            have hc := g.correct v
            simp only [hn] at hc
            rcases hc with ⟨hvalue, hsupp⟩
            rw [hvalue, hsupp]
            simp
        | gate l r =>
            have hc := g.correct v
            simp only [hn] at hc
            rcases hc with ⟨hvl, hvr, hdisj, hsupp, hvalue⟩
            have hl := ih (s - l.val) (by omega) l rfl
            have hr := ih (s - r.val) (by omega) r rfl
            have hcard : (g.support l ∪ g.support r).card =
                (g.support l).card + (g.support r).card :=
              Finset.card_union_of_disjoint hdisj
            rw [hvalue, hsupp]
            cases g.isAnd with
            | true =>
                simpa [gateValue, hcard] using
                  (le_trans (MvPolynomial.totalDegree_mul _ _)
                    (Nat.add_le_add hl hr))
            | false =>
                have h1l : (1 + g.value l).totalDegree ≤ (g.support l).card :=
                  le_trans (MvPolynomial.totalDegree_add _ _)
                    (max_le (by simp) hl)
                have h1r : (1 + g.value r).totalDegree ≤ (g.support r).card :=
                  le_trans (MvPolynomial.totalDegree_add _ _)
                    (max_le (by simp) hr)
                have hmul := le_trans (MvPolynomial.totalDegree_mul _ _)
                  (Nat.add_le_add h1l h1r)
                have hsum : (1 + (1 + g.value l) * (1 + g.value r)).totalDegree ≤
                    (g.support l).card + (g.support r).card := by
                  apply le_trans (MvPolynomial.totalDegree_add _ _)
                  exact max_le (by simp) hmul
                simpa [gateValue, hcard] using hsum
  exact aux (s - v.val) v rfl
private theorem normalized_value_degree_support {n s : ℕ} (g : Graph n s) (v : Fin s) :
    (normalized g.isAnd (g.value v)).totalDegree ≤ (g.support v).card := by
  cases g.isAnd with
  | true => simpa [normalized] using graph_value_degree_support g v
  | false =>
      exact le_trans (MvPolynomial.totalDegree_add _ _)
        (max_le (by simp) (graph_value_degree_support g v))

theorem pathFactor_degree_support {n s : ℕ} (g : Graph n s) (root target : Fin s)
    (path : List (Fin s)) (hpath : validPath g root path target) :
    (pathFactor g root path).totalDegree + (g.support target).card ≤
      (g.support root).card := by
  induction path generalizing root with
  | nil =>
      simp only [validPath] at hpath
      subst target
      simp [pathFactor]
  | cons w rest ih =>
      simp only [validPath] at hpath
      rcases hpath.1 with ⟨l, r, heq, hchild⟩
      cases hn : g.node root with
      | «variable» x => simp [hn] at heq
      | «constant» c => simp [hn] at heq
      | gate a b =>
          have hab : a = l ∧ b = r := by simpa [hn] using heq
          rcases hab with ⟨rfl, rfl⟩
          have hc := g.correct root
          simp only [hn] at hc
          rcases hc with ⟨_, _, hdisj, hsupp, _⟩
          have hcard : (g.support a ∪ g.support b).card =
              (g.support a).card + (g.support b).card :=
            Finset.card_union_of_disjoint hdisj
          rcases hchild with hleft | hright
          · subst w
            simp [pathFactor, hn]
            have htail := ih a hpath.2
            have hsib := normalized_value_degree_support g b
            have hmul :
                (normalized g.isAnd (g.value b) * pathFactor g a rest).totalDegree ≤
                  (g.support b).card + (pathFactor g a rest).totalDegree :=
              le_trans (MvPolynomial.totalDegree_mul
                (normalized g.isAnd (g.value b)) (pathFactor g a rest))
                (Nat.add_le_add hsib (Nat.le_refl _))
            rw [hsupp, hcard]
            omega
          · subst w
            simp [pathFactor, hn]
            have hside :
                normalized g.isAnd (if b = a then g.value b else g.value a) =
                  normalized g.isAnd (g.value a) := by
              by_cases hba : b = a <;> simp [hba]
            rw [hside]
            have htail := ih b hpath.2
            have hsib := normalized_value_degree_support g a
            have hmul :
                (normalized g.isAnd (g.value a) * pathFactor g b rest).totalDegree ≤
                  (g.support a).card + (pathFactor g b rest).totalDegree :=
              le_trans (MvPolynomial.totalDegree_mul
                (normalized g.isAnd (g.value a)) (pathFactor g b rest))
                (Nat.add_le_add hsib (Nat.le_refl _))
            rw [hsupp, hcard]
            omega
theorem pathFactor_degree_le_n {n s : ℕ} (g : Graph n s) (root target : Fin s)
    (path : List (Fin s)) (hpath : validPath g root path target) :
    (pathFactor g root path).totalDegree ≤ n := by
  have h := pathFactor_degree_support g root target path hpath
  have hc : (g.support root).card ≤ n := by
    calc
      (g.support root).card ≤ (Finset.univ : Finset (Fin n)).card :=
        Finset.card_le_univ _
      _ = n := Fintype.card_fin n
  omega


theorem and_mode_local_certificates {n : ℕ} (p r h : Poly n)
    (hr : r = p * h) (hp : p.totalDegree ≤ n) (hroot : r.totalDegree ≤ n) :
    ∃ q : Fin 3 → Poly n, ∀ i,
      zeroPlaceholder (defectCertificate (q i)) = 0 ∧
      substituteDefect p (defectCertificate (q i)) = outerOrViolation p r i ∧
      (outerOrViolation p r i).totalDegree ≤ 3 * n := by
  let q : Fin 3 → Poly n := fun i => if i = 0 then 1 else if i = 1 then h else 1 + r
  refine ⟨q, ?_⟩
  intro i
  have hid : q i * booleanDefect p = outerOrViolation p r i := by
    fin_cases i
    · simp [q, booleanDefect, outerOrViolation]
    · simp [q, booleanDefect, outerOrViolation]
      rw [hr]
      ring
    · simp [q, booleanDefect, outerOrViolation]
      ring
  refine ⟨zero_placeholder_certificate _, ?_, outer_or_violation_degree p r hp hroot i⟩
  rw [substitute_defect_certificate]
  exact hid

theorem or_mode_local_certificates {n : ℕ} (p r h : Poly n)
    (hr : 1 + r = (1 + p) * h) (hp : p.totalDegree ≤ n)
    (hroot : r.totalDegree ≤ n) :
    ∃ q : Fin 3 → Poly n, ∀ i,
      zeroPlaceholder (defectCertificate (q i)) = 0 ∧
      substituteDefect p (defectCertificate (q i)) = outerAndViolation p r i ∧
      (outerAndViolation p r i).totalDegree ≤ 3 * n := by
  let q : Fin 3 → Poly n := fun i => if i = 0 then 1 else if i = 1 then h else r
  refine ⟨q, ?_⟩
  intro i
  have hid : q i * booleanDefect p = outerAndViolation p r i := by
    fin_cases i
    · simp [q, booleanDefect, outerAndViolation]
    · simp [q, booleanDefect, outerAndViolation]
      rw [hr]
      ring
    · simp [q, booleanDefect, outerAndViolation]
      ring
  refine ⟨zero_placeholder_certificate _, ?_, outer_and_violation_degree p r hp hroot i⟩
  rw [substitute_defect_certificate]
  exact hid

theorem pathFactor_identity {n s : ℕ} (g : Graph n s) (root target : Fin s)
    (path : List (Fin s)) (hpath : validPath g root path target) :
    normalized g.isAnd (g.value root) =
      normalized g.isAnd (g.value target) * pathFactor g root path := by
  induction path generalizing root with
  | nil =>
      simp only [validPath] at hpath
      subst target
      simp [pathFactor]
  | cons w rest ih =>
      simp only [validPath] at hpath
      rcases hpath.1 with ⟨l, r, heq, hchild⟩
      cases hn : g.node root with
      | «variable» x => simp [hn] at heq
      | «constant» c => simp [hn] at heq
      | gate a b =>
          have hab : a = l ∧ b = r := by simpa [hn] using heq
          rcases hab with ⟨rfl, rfl⟩
          have hc := g.correct root
          simp only [hn] at hc
          rcases hc with ⟨_, _, _, _, hvalue⟩
          rcases hchild with hleft | hright
          · subst w
            rw [hvalue]
            simp [pathFactor, hn]
            rw [normalized_gate_product]
            have htail := ih a hpath.2
            rw [htail]
            ring
          · subst w
            rw [hvalue]
            simp [pathFactor, hn]
            have hside :
                normalized g.isAnd (if b = a then g.value b else g.value a) =
                  normalized g.isAnd (g.value a) := by
              by_cases hba : b = a
              · simp [hba]
              · simp [hba]
            rw [hside, normalized_gate_product]
            have htail := ih b hpath.2
            rw [htail]
            ring
private theorem child_index_lt {n s : ℕ} (g : Graph n s) (a b : Fin s)
    (hchild : child g a b) : a.val < b.val := by
  rcases hchild with ⟨l, r, hnode, hside⟩
  cases hn : g.node a with
  | «variable» x => simp [hn] at hnode
  | «constant» c => simp [hn] at hnode
  | gate l' r' =>
      have hlr : l' = l ∧ r' = r := by simpa [hn] using hnode
      rcases hlr with ⟨rfl, rfl⟩
      have hc := g.correct a
      simp only [hn] at hc
      rcases hc with ⟨hl, hr, _, _, _⟩
      rcases hside with hleft | hright
      · subst b
        exact hl
      · subst b
        exact hr

private theorem child_support_subset {n s : ℕ} (g : Graph n s) (a b : Fin s)
    (hchild : child g a b) : g.support b ⊆ g.support a := by
  rcases hchild with ⟨l, r, hnode, hside⟩
  cases hn : g.node a with
  | «variable» x => simp [hn] at hnode
  | «constant» c => simp [hn] at hnode
  | gate l' r' =>
      have hlr : l' = l ∧ r' = r := by simpa [hn] using hnode
      rcases hlr with ⟨rfl, rfl⟩
      have hc := g.correct a
      simp only [hn] at hc
      rcases hc with ⟨_, _, _, hsupp, _⟩
      rcases hside with hleft | hright
      · subst b
        intro x hx
        rw [hsupp]
        simp [hx]
      · subst b
        intro x hx
        rw [hsupp]
        simp [hx]

private theorem validPath_support_subset {n s : ℕ} (g : Graph n s)
    (root target : Fin s) (path : List (Fin s))
    (hpath : validPath g root path target) :
    g.support target ⊆ g.support root := by
  induction path generalizing root with
  | nil =>
      simp only [validPath] at hpath
      subst target
      intro x hx
      exact hx
  | cons w rest ih =>
      simp only [validPath] at hpath
      exact (ih w hpath.2).trans (child_support_subset g root w hpath.1)
private theorem validPath_cons_index_lt {n s : ℕ} (g : Graph n s)
    (root first target : Fin s) (rest : List (Fin s))
    (hpath : validPath g root (first :: rest) target) :
    root.val < target.val := by
  rcases hpath with ⟨hfirst, htail⟩
  have hfirst := child_index_lt g root first hfirst
  cases rest with
  | nil =>
      change first = target at htail
      subst target
      exact hfirst
  | cons next tail =>
      have htail := validPath_cons_index_lt g first next target tail htail
      omega
private theorem child_same_or_support_disjoint {n s : ℕ} (g : Graph n s)
    (root a b : Fin s) (ha : child g root a) (hb : child g root b) :
    a = b ∨ Disjoint (g.support a) (g.support b) := by
  rcases ha with ⟨l₁, r₁, hnode₁, hside₁⟩
  rcases hb with ⟨l₂, r₂, hnode₂, hside₂⟩
  cases hn : g.node root with
  | «variable» x => simp [hn] at hnode₁
  | «constant» c => simp [hn] at hnode₁
  | gate l r =>
      have h₁ : l = l₁ ∧ r = r₁ := by simpa [hn] using hnode₁
      have h₂ : l = l₂ ∧ r = r₂ := by simpa [hn] using hnode₂
      rcases h₁ with ⟨rfl, rfl⟩
      rcases h₂ with ⟨rfl, rfl⟩
      have hc := g.correct root
      simp only [hn] at hc
      rcases hc with ⟨_, _, hdisj, _, _⟩
      rcases hside₁ with hleft₁ | hright₁ <;>
        rcases hside₂ with hleft₂ | hright₂
      · subst a
        subst b
        exact Or.inl rfl
      · subst a
        subst b
        exact Or.inr hdisj
      · subst a
        subst b
        exact Or.inr hdisj.symm
      · subst a
        subst b
        exact Or.inl rfl

theorem validPath_unique_to_nonempty_support {n s : ℕ} (g : Graph n s)
    (root target : Fin s) (path₁ path₂ : List (Fin s))
    (hpath₁ : validPath g root path₁ target)
    (hpath₂ : validPath g root path₂ target)
    (htarget : (g.support target).Nonempty) : path₁ = path₂ := by
  induction path₁ generalizing root path₂ with
  | nil =>
      cases path₂ with
      | nil => rfl
      | cons first rest =>
          simp only [validPath] at hpath₁ hpath₂
          subst target
          have hlt := validPath_cons_index_lt g root first root rest hpath₂
          omega
  | cons first rest ih =>
      cases path₂ with
      | nil =>
          simp only [validPath] at hpath₁ hpath₂
          subst target
          have hlt := validPath_cons_index_lt g root first root rest hpath₁
          omega
      | cons second tail =>
          simp only [validPath] at hpath₁ hpath₂
          rcases child_same_or_support_disjoint g root first second
              hpath₁.1 hpath₂.1 with heq | hdisj
          · subst second
            congr 1
            exact ih first tail hpath₁.2 hpath₂.2
          · have hleft := validPath_support_subset g first target rest hpath₁.2
            have hright := validPath_support_subset g second target tail hpath₂.2
            rcases htarget with ⟨x, hx⟩
            have hxa : x ∈ g.support first := hleft hx
            have hxb : x ∈ g.support second := hright hx
            exact (Finset.disjoint_left.mp hdisj hxa hxb).elim

theorem path_local_certificates {n s : ℕ} (g : Graph n s) (root target : Fin s)
    (path : List (Fin s)) (hpath : validPath g root path target) :
    ∃ q : Fin 3 → Poly n, ∀ j,
      zeroPlaceholder (defectCertificate (q j)) = 0 ∧
      substituteDefect (g.value target) (defectCertificate (q j)) =
        (if g.isAnd then outerOrViolation (g.value target) (g.value root) j
          else outerAndViolation (g.value target) (g.value root) j) ∧
      (if g.isAnd then outerOrViolation (g.value target) (g.value root) j
        else outerAndViolation (g.value target) (g.value root) j).totalDegree ≤ 3 * n := by
  let p := g.value target
  let r := g.value root
  have hp : p.totalDegree ≤ n := by
    have h := graph_value_degree_support g target
    have hc : (g.support target).card ≤ n := by
      calc
        (g.support target).card ≤ (Finset.univ : Finset (Fin n)).card :=
          Finset.card_le_univ _
        _ = n := Fintype.card_fin n
    exact le_trans h hc
  have hrdegree : r.totalDegree ≤ n := by
    have h := graph_value_degree_support g root
    have hc : (g.support root).card ≤ n := by
      calc
        (g.support root).card ≤ (Finset.univ : Finset (Fin n)).card :=
          Finset.card_le_univ _
        _ = n := Fintype.card_fin n
    exact le_trans h hc
  have hid := pathFactor_identity g root target path hpath
  cases hmode : g.isAnd
  · have hfactor : 1 + r = (1 + p) * pathFactor g root path := by
      simpa [normalized, hmode, p, r] using hid
    obtain ⟨q, hq⟩ :=
      or_mode_local_certificates p r (pathFactor g root path) hfactor hp hrdegree
    refine ⟨q, ?_⟩
    intro j
    simpa [p, r, hmode] using hq j
  · have hfactor : r = p * pathFactor g root path := by
      simpa [normalized, hmode, p, r] using hid
    obtain ⟨q, hq⟩ :=
      and_mode_local_certificates p r (pathFactor g root path) hfactor hp hrdegree
    refine ⟨q, ?_⟩
    intro j
    simpa [p, r, hmode] using hq j
end AbsorptionPathCache

-- Source module: EndpointGeometry
noncomputable section

namespace AbsorptionPathCache

abbrev Endpoint (s : ℕ) := Sum (Fin s) (Fin s)
abbrev DirectedEdge (s : ℕ) := Fin s × Fin s

def endpointNode {s : ℕ} : Endpoint s → Fin s := Sum.elim id id

def cacheParent {s : ℕ} : Endpoint s → DirectedEdge s → Fin s
  | .inl _, e => e.1
  | .inr _, e => e.2

def cacheChild {s : ℕ} : Endpoint s → DirectedEdge s → Fin s
  | .inl _, e => e.2
  | .inr _, e => e.1

def cacheRank {s : ℕ} : Endpoint s → Fin s → ℕ
  | .inl _, v => v.val
  | .inr _, v => s - 1 - v.val

def cacheSibling {n s : ℕ} (g : Graph n s) (e : DirectedEdge s) : Fin s :=
  match g.node e.1 with
  | .gate l r => if e.2 = l then r else l
  | _ => e.1

private theorem child_lt {n s : ℕ} {g : Graph n s} {a b : Fin s} (h : child g a b) :
    a.val < b.val := by
  obtain ⟨l, r, he, hl | hr⟩ := h
  · subst b
    have hc := g.correct a
    rw [he] at hc
    exact hc.1
  · subst b
    have hc := g.correct a
    rw [he] at hc
    exact hc.2.1

private theorem child_support_le {n s : ℕ} {g : Graph n s} {a b : Fin s}
    (h : child g a b) : g.support b ⊆ g.support a := by
  obtain ⟨l, r, he, hl | hr⟩ := h
  · subst b
    have hc := g.correct a
    rw [he] at hc
    rw [hc.2.2.2.1]
    exact Finset.subset_union_left
  · subst b
    have hc := g.correct a
    rw [he] at hc
    rw [hc.2.2.2.1]
    exact Finset.subset_union_right

private theorem path_bounds {n s : ℕ} {g : Graph n s} {a b : Fin s} {p : List (Fin s)}
    (hp : validPath g a p b) : a.val ≤ b.val ∧ g.support b ⊆ g.support a := by
  induction p generalizing a with
  | nil =>
    have h : a = b := hp
    subst b
    exact ⟨le_rfl, Finset.Subset.refl _⟩
  | cons v p ih =>
    obtain ⟨h₁, h₂⟩ := hp
    obtain ⟨h₃, h₄⟩ := ih h₂
    exact ⟨(child_lt h₁).le.trans h₃, h₄.trans (child_support_le h₁)⟩

private theorem path_end_unique {n s : ℕ} {g : Graph n s} {a b c : Fin s}
    {p : List (Fin s)} (hb : validPath g a p b) (hc : validPath g a p c) : b = c := by
  induction p generalizing a with
  | nil => exact (show a = b from hb).symm.trans (show a = c from hc)
  | cons v p ih =>
    exact ih (show child g a v ∧ validPath g v p b from hb).2
      (show child g a v ∧ validPath g v p c from hc).2

private theorem path_append_valid {n s : ℕ} {g : Graph n s} {a b c : Fin s}
    {p q : List (Fin s)} (hp : validPath g a p b) (hq : validPath g b q c) :
    validPath g a (p ++ q) c := by
  induction p generalizing a with
  | nil =>
    have h : a = b := hp
    subst a
    exact hq
  | cons v p ih =>
    obtain ⟨h₁, h₂⟩ := hp
    exact ⟨h₁, ih h₂⟩

private theorem path_append_edges {n s : ℕ} {g : Graph n s} {a b : Fin s}
    {p : List (Fin s)} (q : List (Fin s)) (hp : validPath g a p b) :
    pathEdges a (p ++ q) = pathEdges a p ++ pathEdges b q := by
  induction p generalizing a with
  | nil =>
    have h : a = b := hp
    subst a
    rfl
  | cons v p ih =>
    obtain ⟨_, h₂⟩ := hp
    simp only [List.cons_append, pathEdges]
    rw [ih h₂]

private theorem path_append_factor {n s : ℕ} {g : Graph n s} {a b : Fin s}
    {p : List (Fin s)} (q : List (Fin s)) (hp : validPath g a p b) :
    pathFactor g a (p ++ q) = pathFactor g a p * pathFactor g b q := by
  induction p generalizing a with
  | nil =>
    have h : a = b := hp
    subst a
    simp [pathFactor]
  | cons v p ih =>
    obtain ⟨⟨l, r, he, _⟩, h₂⟩ := hp
    simp only [List.cons_append, pathFactor, he, ih h₂, mul_assoc]

private theorem path_split_edge {n s : ℕ} {g : Graph n s} {r t : Fin s}
    {p : List (Fin s)} {e : DirectedEdge s} (hv : validPath g r p t)
    (hm : e ∈ pathEdges r p) :
    ∃ pre post, p = pre ++ e.2 :: post ∧ validPath g r pre e.1 ∧
      child g e.1 e.2 ∧ validPath g e.2 post t := by
  induction p generalizing r with
  | nil => simp [pathEdges] at hm
  | cons v p ih =>
    obtain ⟨h₁, h₂⟩ := hv
    rcases List.mem_cons.mp hm with he | he
    · subst e
      exact ⟨[], p, rfl, rfl, h₁, h₂⟩
    · obtain ⟨pre, post, heq, ha, hb, hc⟩ := ih h₂ he
      exact ⟨v :: pre, post, congrArg (List.cons v) heq, ⟨h₁, ha⟩, hb, hc⟩

private theorem path_last_edge {n s : ℕ} {g : Graph n s} {a b : Fin s}
    {p : List (Fin s)} (hp : validPath g a p b) (hne : p ≠ []) :
    ∃ x, (x, b) ∈ pathEdges a p := by
  induction p generalizing a with
  | nil => exact (hne rfl).elim
  | cons v p ih =>
    obtain ⟨_, ht⟩ := hp
    by_cases hn : p = []
    · subst p
      have h : v = b := ht
      subst b
      exact ⟨a, List.mem_cons_self⟩
    · obtain ⟨x, hx⟩ := ih ht hn
      exact ⟨x, List.mem_cons_of_mem _ hx⟩

private theorem loop_path_nil {n s : ℕ} {g : Graph n s} {a : Fin s} {p : List (Fin s)}
    (hp : validPath g a p a) : p = [] := by
  cases p with
  | nil => rfl
  | cons v p =>
    obtain ⟨h₁, h₂⟩ := hp
    exact (Nat.not_lt_of_ge (path_bounds h₂).1 (child_lt h₁)).elim

theorem mem_grouped_edge {s q : ℕ} {requests : Fin q → Request s} {ep : Endpoint s}
    {e : DirectedEdge s} : e ∈ endpointEdges requests ep ↔
    ∃ i, (requests i).endpoint = ep ∧ e ∈ pathEdges (requests i).root (requests i).path := by
  simp [endpointEdges]

private theorem group_path_split {n s q : ℕ} {g : Graph n s} {requests : Fin q → Request s}
    (hr : ∀ i, requestValid g (requests i)) {ep : Endpoint s} {e : DirectedEdge s}
    (hm : e ∈ endpointEdges requests ep) :
    ∃ i, (requests i).endpoint = ep ∧ ∃ pre post,
      (requests i).path = pre ++ e.2 :: post ∧
      validPath g (requests i).root pre e.1 ∧ child g e.1 e.2 ∧
      validPath g e.2 post (requests i).target ∧ (g.support (requests i).target).Nonempty := by
  obtain ⟨i, hi, hmem⟩ := mem_grouped_edge.mp hm
  obtain ⟨pre, post, hp, h₁, h₂, h₃⟩ := path_split_edge (hr i).1 hmem
  exact ⟨i, hi, pre, post, hp, h₁, h₂, h₃, (hr i).2.1⟩

private theorem left_is_root {n s : ℕ} {g : Graph n s} {r : Request s} {v : Fin s}
    (hr : requestValid g r) (h : r.endpoint = Sum.inl v) : r.root = v := by
  rcases hr.2.2 with hl | hr
  · exact (Sum.inl.inj (hl.symm.trans h))
  · have hf : (Sum.inr r.target : Endpoint s) = Sum.inl v := hr.symm.trans h
    cases hf

private theorem right_is_target {n s : ℕ} {g : Graph n s} {r : Request s} {v : Fin s}
    (hr : requestValid g r) (h : r.endpoint = Sum.inr v) : r.target = v := by
  rcases hr.2.2 with hl | hr
  · have hf : (Sum.inl r.root : Endpoint s) = Sum.inr v := hl.symm.trans h
    cases hf
  · exact (Sum.inr.inj (hr.symm.trans h))

/-- In each endpoint group the oriented dependencies form one rooted tree:
non-root cached nodes have a single incoming edge, whose predecessor has a
strictly smaller rank. -/
theorem group_edge_order {n s q : ℕ} {g : Graph n s} {requests : Fin q → Request s}
    (hr : ∀ i, requestValid g (requests i)) {ep : Endpoint s} {e : DirectedEdge s}
    (hm : e ∈ endpointEdges requests ep) :
    cacheRank ep (cacheParent ep e) < cacheRank ep (cacheChild ep e) ∧
    cacheChild ep e ≠ endpointNode ep := by
  obtain ⟨i, he, pre, post, _, hp, hEdge, ht, _⟩ := group_path_split hr hm
  have hlt := child_lt hEdge
  cases ep with
  | inl v =>
    have hv := left_is_root (hr i) he
    have hb := (path_bounds hp).1
    rw [hv] at hb
    refine ⟨hlt, fun h => ?_⟩
    change e.2 = v at h
    rw [← h] at hb
    omega
  | inr v =>
    have hv := right_is_target (hr i) he
    have hb := (path_bounds ht).1
    rw [hv] at hb
    refine ⟨?_, fun h => ?_⟩
    · change s - 1 - e.2.val < s - 1 - e.1.val
      have := e.2.isLt
      omega
    · change e.1 = v at h
      rw [← h] at hb
      omega

theorem group_child_unique {n s q : ℕ} {g : Graph n s} {requests : Fin q → Request s}
    (hr : ∀ i, requestValid g (requests i)) {ep : Endpoint s} {e f : DirectedEdge s}
    (he : e ∈ endpointEdges requests ep) (hf : f ∈ endpointEdges requests ep)
    (hc : cacheChild ep e = cacheChild ep f) : e = f := by
  obtain ⟨i, hi, pre, post, _, hp, hEdge, ht, hNT⟩ := group_path_split hr he
  obtain ⟨j, hj, bef, aft, _, hb, hEdge', ha, hNU⟩ := group_path_split hr hf
  cases ep with
  | inl v =>
    change e.2 = f.2 at hc
    rw [left_is_root (hr i) hi] at hp
    rw [left_is_root (hr j) hj] at hb
    have h₁ := path_append_valid hp (show validPath g e.1 [e.2] e.2 from ⟨hEdge, rfl⟩)
    have h₂ := path_append_valid hb (show validPath g f.1 [f.2] f.2 from ⟨hEdge', rfl⟩)
    rw [← hc] at h₂
    obtain ⟨x, hx⟩ := hNT
    have hpos : (g.support e.2).Nonempty := ⟨x, (path_bounds ht).2 hx⟩
    have hpaths := validPath_unique_to_nonempty_support g v e.2 (pre ++ [e.2])
      (bef ++ [e.2]) h₁ h₂ hpos
    have hpre := List.append_cancel_right hpaths
    rw [← hpre] at hb
    exact Prod.ext (path_end_unique hp hb) hc
  | inr v =>
    change e.1 = f.1 at hc
    rw [right_is_target (hr i) hi] at ht hNT
    rw [right_is_target (hr j) hj] at ha
    have h₁ : validPath g e.1 (e.2 :: post) v := ⟨hEdge, ht⟩
    have h₂ : validPath g f.1 (f.2 :: aft) v := ⟨hEdge', ha⟩
    rw [← hc] at h₂
    have heq := validPath_unique_to_nonempty_support g e.1 v _ _ h₁ h₂ hNT
    exact Prod.ext hc (List.cons.inj heq).1

theorem group_parent_present {n s q : ℕ} {g : Graph n s} {requests : Fin q → Request s}
    (hr : ∀ i, requestValid g (requests i)) {ep : Endpoint s} {e : DirectedEdge s}
    (hm : e ∈ endpointEdges requests ep)
    (hn : cacheParent ep e ≠ endpointNode ep) :
    ∃ f ∈ endpointEdges requests ep, cacheChild ep f = cacheParent ep e := by
  obtain ⟨i, he, pre, post, hpath, hp, _, ht, _⟩ := group_path_split hr hm
  cases ep with
  | inl v =>
    have hne : pre ≠ [] := by
      intro hpre
      subst pre
      have heq : (requests i).root = e.1 := hp
      exact hn (heq.symm.trans (left_is_root (hr i) he))
    obtain ⟨x, hx⟩ := path_last_edge hp hne
    refine ⟨(x, e.1), mem_grouped_edge.mpr ⟨i, he, ?_⟩, rfl⟩
    rw [hpath, path_append_edges _ hp]
    exact List.mem_append_left _ hx
  | inr v =>
    have hne : post ≠ [] := by
      intro hs
      subst post
      have heq : e.2 = (requests i).target := ht
      exact hn (heq.trans (right_is_target (hr i) he))
    rcases post with _ | ⟨x, tail⟩
    · exact (hne rfl).elim
    · refine ⟨(e.2, x), mem_grouped_edge.mpr ⟨i, he, ?_⟩, rfl⟩
      rw [hpath, path_append_edges _ hp]
      exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)

private def labelPath {n s : ℕ} (g : Graph n s) (ep : Endpoint s) (v : Fin s)
    (p : List (Fin s)) : Prop :=
  match ep with
  | .inl r => validPath g r p v
  | .inr t => validPath g v p t

def endpointFactor {n s : ℕ} (g : Graph n s) (ep : Endpoint s) (v : Fin s) : Poly n := by
  classical
  exact if he : ∃ p, labelPath g ep v p then
    pathFactor g (match ep with | .inl r => r | .inr _ => v) (Classical.choose he)
  else 0

@[simp] theorem endpointFactor_root {n s : ℕ} (g : Graph n s) (ep : Endpoint s) :
    endpointFactor g ep (endpointNode ep) = 1 := by
  unfold endpointFactor
  have h : ∃ p, labelPath g ep (endpointNode ep) p := ⟨[], by cases ep <;> rfl⟩
  rw [dif_pos h]
  have hnil : Classical.choose h = [] := by
    have hvalid := Classical.choose_spec h
    cases ep with
    | inl r => exact loop_path_nil (show validPath g r (Classical.choose h) r from hvalid)
    | inr t => exact loop_path_nil (show validPath g t (Classical.choose h) t from hvalid)
  rw [hnil]
  rfl

private theorem factor_left_eq {n s : ℕ} {g : Graph n s} {r v : Fin s} {p : List (Fin s)}
    (hp : validPath g r p v) (hn : (g.support v).Nonempty) :
    endpointFactor g (.inl r) v = pathFactor g r p := by
  unfold endpointFactor
  have h : ∃ q, labelPath g (.inl r) v q := ⟨p, hp⟩
  rw [dif_pos h]
  congr 1
  exact validPath_unique_to_nonempty_support g r v _ _ (Classical.choose_spec h) hp hn

private theorem factor_right_eq {n s : ℕ} {g : Graph n s} {v t : Fin s} {p : List (Fin s)}
    (hp : validPath g v p t) (hn : (g.support t).Nonempty) :
    endpointFactor g (.inr t) v = pathFactor g v p := by
  unfold endpointFactor
  have h : ∃ q, labelPath g (.inr t) v q := ⟨p, hp⟩
  rw [dif_pos h]
  congr 1
  exact validPath_unique_to_nonempty_support g v t _ _ (Classical.choose_spec h) hp hn

private theorem factor_cons {n s : ℕ} {g : Graph n s} {e : DirectedEdge s}
    (he : child g e.1 e.2) (p : List (Fin s)) :
    pathFactor g e.1 (e.2 :: p) = normalized g.isAnd (g.value (cacheSibling g e)) *
      pathFactor g e.2 p := by
  obtain ⟨l, r, hnode, _⟩ := he
  simp only [pathFactor, cacheSibling, hnode]
  split <;> rfl

theorem endpointFactor_edge {n s q : ℕ} {g : Graph n s} {requests : Fin q → Request s}
    (hr : ∀ i, requestValid g (requests i)) {ep : Endpoint s} {e : DirectedEdge s}
    (hm : e ∈ endpointEdges requests ep) :
    endpointFactor g ep (cacheChild ep e) = endpointFactor g ep (cacheParent ep e) *
      normalized g.isAnd (g.value (cacheSibling g e)) := by
  obtain ⟨i, hi, pre, post, _, hp, hEdge, ht, ⟨x, hx⟩⟩ := group_path_split hr hm
  cases ep with
  | inl r =>
    rw [left_is_root (hr i) hi] at hp
    have hxB := (path_bounds ht).2 hx
    have hxA := child_support_le hEdge hxB
    have hpre := path_append_valid hp (show validPath g e.1 [e.2] e.2 from ⟨hEdge, rfl⟩)
    change endpointFactor g (.inl r) e.2 = endpointFactor g (.inl r) e.1 * _
    rw [factor_left_eq hpre ⟨x, hxB⟩, factor_left_eq hp ⟨x, hxA⟩,
      path_append_factor _ hp, factor_cons hEdge [], pathFactor, mul_one]
  | inr t =>
    rw [right_is_target (hr i) hi] at ht hx
    change endpointFactor g (.inr t) e.1 = endpointFactor g (.inr t) e.2 * _
    rw [factor_right_eq (show validPath g e.1 (e.2 :: post) t from ⟨hEdge, ht⟩) ⟨x, hx⟩,
      factor_right_eq ht ⟨x, hx⟩, factor_cons hEdge post, mul_comm]

def requestedNode {s : ℕ} (r : Request s) : Fin s := match r.endpoint with
  | .inl _ => r.target
  | .inr _ => r.root

theorem endpointFactor_request {n s : ℕ} {g : Graph n s} {r : Request s}
    (hr : requestValid g r) :
    endpointFactor g r.endpoint (requestedNode r) = pathFactor g r.root r.path := by
  cases he : r.endpoint with
  | inl v =>
    rw [requestedNode, he]
    rw [← left_is_root hr he]
    exact factor_left_eq hr.1 hr.2.1
  | inr v =>
    rw [requestedNode, he]
    rw [← right_is_target hr he]
    exact factor_right_eq hr.1 hr.2.1

theorem requestedNode_present {n s q : ℕ} {g : Graph n s} {requests : Fin q → Request s}
    (hr : ∀ i, requestValid g (requests i)) (i : Fin q)
    (hn : requestedNode (requests i) ≠ endpointNode (requests i).endpoint) :
    ∃ e ∈ endpointEdges requests (requests i).endpoint,
      cacheChild (requests i).endpoint e = requestedNode (requests i) := by
  let r := requests i
  have hne : r.path ≠ [] := by
    intro hp
    have hv : validPath g r.root r.path r.target := (hr i).1
    rw [hp, validPath] at hv
    apply hn
    change requestedNode r = endpointNode r.endpoint
    cases he : r.endpoint with
    | inl v =>
      rw [requestedNode, he]
      exact hv.symm.trans (left_is_root (hr i) he)
    | inr v =>
      rw [requestedNode, he]
      exact hv.trans (right_is_target (hr i) he)
  change ∃ e ∈ endpointEdges requests r.endpoint, cacheChild r.endpoint e = requestedNode r
  cases he : r.endpoint with
  | inl v =>
    obtain ⟨x, hx⟩ := path_last_edge (hr i).1 hne
    exact ⟨(x, r.target), mem_grouped_edge.mpr ⟨i, he, hx⟩, by rw [requestedNode, he]; rfl⟩
  | inr v =>
    rcases hp : r.path with _ | ⟨x, rest⟩
    · exact (hne hp).elim
    · have hm : (r.root, x) ∈ pathEdges r.root r.path := by
        rw [hp]; exact List.mem_cons_self
      exact ⟨(r.root, x), mem_grouped_edge.mpr ⟨i, he, hm⟩, by rw [requestedNode, he]; rfl⟩

end AbsorptionPathCache

-- Source module: IntervalCache
noncomputable section
namespace AbsorptionPathCache

/-- Run a gate list from an existing value stack. -/
def emitGates {n s : ℕ} (g : Graph n s) (values : List (Poly n))
    (gates : List (Gate s)) : List (Poly n) :=
  gates.foldl (fun values gate => values ++ [evalGate g values gate]) values

/-- Appending an emission segment preserves the values emitted by its prefix. -/
theorem evalCircuit_append_prefix {n s : ℕ} (g : Graph n s)
    (pre gates₁ : List (Gate s)) :
    evalCircuit g (pre ++ gates₁) =
      emitGates g (evalCircuit g pre) gates₁ := by
  simp [evalCircuit, emitGates, List.foldl_append]


theorem emitGates_append {n s : ℕ} (g : Graph n s)
    (values : List (Poly n)) (gates : List (Gate s)) :
    ∃ rest, emitGates g values gates = values ++ rest := by
  induction gates generalizing values with
  | nil => exact ⟨[], by simp [emitGates]⟩
  | cons gate gates ih =>
      simp only [emitGates, List.foldl_cons]
      obtain ⟨rest, hrest⟩ := ih (values ++ [evalGate g values gate])
      change gates.foldl
        (fun values gate => values ++ [evalGate g values gate])
        (values ++ [evalGate g values gate]) =
        (values ++ [evalGate g values gate]) ++ rest at hrest
      refine ⟨[evalGate g values gate] ++ rest, ?_⟩
      rw [hrest]
      simp [List.append_assoc]

theorem emitGates_getD_lt {n s : ℕ} (g : Graph n s)
    (values : List (Poly n)) (gates : List (Gate s)) (i : ℕ)
    (hi : i < values.length) :
    (emitGates g values gates).getD i 0 = values.getD i 0 := by
  obtain ⟨rest, hrest⟩ := emitGates_append g values gates
  rw [hrest]
  simp [List.getD, List.getElem?_append_left, hi]

theorem evalCircuit_append_getD_lt {n s : ℕ} (g : Graph n s)
    (pre suffix : List (Gate s)) (i : ℕ)
    (hi : i < (evalCircuit g pre).length) :
    (evalCircuit g (pre ++ suffix)).getD i 0 =
      (evalCircuit g pre).getD i 0 := by
  rw [evalCircuit_append_prefix]
  exact emitGates_getD_lt g (evalCircuit g pre) suffix i hi

theorem circuitWellFormed_append_of_local {s : ℕ}
    (pre suffix : List (Gate s)) (base : ℕ)
    (hpre : circuitWellFormed pre) (hlen : pre.length = base)
    (hlocal : ∀ i gate, suffix[i]? = some gate →
      gateWellFormed (base + i) gate) :
    circuitWellFormed (pre ++ suffix) := by
  intro i gate hget
  by_cases hi : i < base
  · have hpreget : pre[i]? = some gate := by
      have h := List.getElem?_append_left
        (l₁ := pre) (l₂ := suffix) (by simpa [hlen] using hi)
      rw [h] at hget
      exact hget
    exact hpre i gate hpreget
  · have hbase : base ≤ i := Nat.le_of_not_gt hi
    have hseg : suffix[i - base]? = some gate := by
      have h := List.getElem?_append_right
        (l₁ := pre) (l₂ := suffix) (i := i) (by simpa [hlen] using hbase)
      rw [h] at hget
      simpa [hlen] using hget
    have h := hlocal (i - base) gate hseg
    simpa [Nat.add_sub_of_le hbase] using h

theorem arithmeticCost_append {s : ℕ} (left right : List (Gate s)) :
    arithmeticCost (left ++ right) =
      arithmeticCost left + arithmeticCost right := by
  simp [arithmeticCost, List.filter_append, List.length_append]


theorem emitGates_length {n s : ℕ} (g : Graph n s)
    (values : List (Poly n)) (gates : List (Gate s)) :
    (emitGates g values gates).length = values.length + gates.length := by
  induction gates generalizing values with
  | nil => simp [emitGates]
  | cons gate gates ih =>
      change (emitGates g (values ++ [evalGate g values gate]) gates).length =
        values.length + (gates.length + 1)
      rw [ih]
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
theorem evalCircuit_length {n s : ℕ} (g : Graph n s)
    (gates : List (Gate s)) :
    (evalCircuit g gates).length = gates.length := by
  change (emitGates g ([] : List (Poly n)) gates).length = gates.length
  simpa using emitGates_length g ([] : List (Poly n)) gates

/-- Initialize the node-value stack and a shared constant-one gate. -/
def initGates (s : ℕ) : List (Gate s) :=
  List.ofFn (fun v : Fin s => Gate.input v) ++ [.one]

theorem initGates_length (s : ℕ) :
    (initGates s).length = s + 1 := by
  simp [initGates]

theorem initGates_arithmeticCost (s : ℕ) :
    arithmeticCost (initGates s) = 1 := by
  simp [initGates, arithmeticCost]

theorem initGates_wellFormed (s : ℕ) :
    circuitWellFormed (initGates s) := by
  refine circuitWellFormed_append_of_local
    (pre := List.ofFn (fun v : Fin s => Gate.input v))
    (suffix := [.one]) (base := s) ?_ ?_ ?_
  · intro i gate hget
    simp only [List.getElem?_ofFn] at hget
    cases gate <;> simp_all [gateWellFormed]
  · simp
  · intro i gate hget
    cases i with
    | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
        subst gate
        simp [gateWellFormed]
    | succ i => simp at hget

theorem evalCircuit_initGates_one {n : ℕ} (g : Graph n 1) :
    (evalCircuit g (initGates 1)).getD 1 0 = 1 := by
  simp [initGates, evalCircuit, evalGate]
/- A product factor can be emitted by the canonical one-multiplication
segment; the resulting gate is topologically valid when both operands are
already present. -/
def emitMul {s : ℕ} (left right : ℕ) : List (Gate s) := [.mul left right]

theorem emitMul_at_base_wellFormed {s : ℕ} {base left right : ℕ}
    (hl : left < base) (hr : right < base) :
    gateWellFormed base (.mul left right : Gate s) := by
  exact ⟨hl, hr⟩

/-- Gates for one cached child factor.  The single `one` gate is emitted
once by the caller and shared by all edges; an OR edge adds its sibling value
to that constant before multiplying by the parent's cached factor. -/
def cacheEdgeGates {s : ℕ} (isAnd : Bool) (oneIndex parentIndex siblingIndex
    base : ℕ) : List (Gate s) :=
  if isAnd then
    [.mul parentIndex siblingIndex]
  else
    [.add oneIndex siblingIndex, .mul parentIndex base]

theorem cacheEdge_output_lt {s : ℕ} (isAnd : Bool)
    (oneIndex parentIndex siblingIndex base : ℕ) :
    base + (if isAnd then 0 else 1) <
      base + (cacheEdgeGates (s := s) isAnd oneIndex parentIndex
        siblingIndex base).length := by
  cases isAnd <;> simp [cacheEdgeGates]

theorem cacheEdgeGates_length {s : ℕ} (isAnd : Bool)
    (oneIndex parentIndex siblingIndex base : ℕ) :
    (cacheEdgeGates (s := s) isAnd oneIndex parentIndex siblingIndex base).length
      ≤ 2 := by
  cases isAnd <;> simp [cacheEdgeGates]

/-- Evaluation of a single emitted edge: the new output is the parent's
cached factor times the normalized value of its sibling. -/
theorem cacheEdge_eval {n s : ℕ} (g : Graph n s) (values : List (Poly n))
    (isAnd : Bool) (oneIndex parentIndex : ℕ) (sibling : Fin s) (base : ℕ)
    (hbase : values.length = base)
    (honeIndex : oneIndex < base)
    (hone : values.getD oneIndex 0 = 1)
    (hparentIndex : parentIndex < base)
    (hsiblingIndex : sibling.val < base)
    (hsibling : values.getD sibling.val 0 = g.value sibling) :
    (emitGates g values
      (cacheEdgeGates isAnd oneIndex parentIndex sibling.val base)).getD
        (base + (if isAnd then 0 else 1)) 0 =
      values.getD parentIndex 0 * normalized isAnd (g.value sibling) := by
  cases isAnd <;>
    simp [emitGates, cacheEdgeGates, evalGate, hbase, honeIndex, hone,
      hparentIndex, hsiblingIndex, hsibling, normalized, List.getD,
      List.getElem?_append_left] <;>
    simp_all [List.getD, honeIndex, hparentIndex, hsiblingIndex]
/-- Each gate of a cached edge is valid at its actual append position. -/
theorem cacheEdgeGates_wellFormed {s : ℕ} {isAnd : Bool}
    {oneIndex parentIndex siblingIndex base : ℕ}
    (hone : oneIndex < base) (hparent : parentIndex < base)
    (hsibling : siblingIndex < base) :
    ∀ i gate, (cacheEdgeGates (s := s) isAnd oneIndex parentIndex
      siblingIndex base)[i]? = some gate →
      gateWellFormed (base + i) gate := by
  intro i gate hget
  cases isAnd with
  | true =>
      cases i with
      | zero =>
          simp [cacheEdgeGates, gateWellFormed] at hget ⊢
          rcases hget with ⟨rfl, rfl⟩
          exact ⟨hparent, hsibling⟩
      | succ i => simp [cacheEdgeGates] at hget
  | false =>
      cases i with
      | zero =>
          simp [cacheEdgeGates, gateWellFormed] at hget ⊢
          rcases hget with ⟨rfl, rfl⟩
          exact ⟨hone, hsibling⟩
      | succ i =>
          cases i with
          | zero =>
              simp [cacheEdgeGates] at hget
              cases gate with
              | input v => simp at hget
              | one => simp at hget
              | add a b => simp at hget
              | mul a b =>
                  rcases hget with ⟨rfl, rfl⟩
                  simp [gateWellFormed]
                  omega
          | succ i => simp [cacheEdgeGates] at hget

/-- Recursively emit a cache for an ordered list of tree edges.  Each pair
contains the index of the cached parent factor and the graph node whose value
is the edge's sibling factor.  The result contains the emitted gates and,
in matching order, the index of each newly cached child factor. -/
def cacheTreeEmit {s : ℕ} (isAnd : Bool) (oneIndex base : ℕ) :
    List (ℕ × Fin s) → List (Gate s) × List ℕ
  | [] => ([], [])
  | (parent, sibling) :: edges =>
      let step := cacheEdgeGates isAnd oneIndex parent sibling.val base
      let output := base + (if isAnd then 0 else 1)
      let (tailGates, tailOutputs) :=
        cacheTreeEmit isAnd oneIndex (base + step.length) edges
      (step ++ tailGates, output :: tailOutputs)

theorem cacheTreeEmit_output_length {s : ℕ} (isAnd : Bool)
    (oneIndex base : ℕ) (edges : List (ℕ × Fin s)) :
    (cacheTreeEmit (s := s) isAnd oneIndex base edges).2.length =
      edges.length := by
  induction edges generalizing base with
  | nil => rfl
  | cons edge edges ih =>
      simp [cacheTreeEmit, ih]

theorem cacheTreeEmit_gate_count {s : ℕ} (isAnd : Bool)
    (oneIndex base : ℕ) (edges : List (ℕ × Fin s)) :
    (cacheTreeEmit (s := s) isAnd oneIndex base edges).1.length ≤
      2 * edges.length := by
  induction edges generalizing base with
  | nil => simp [cacheTreeEmit]
  | cons edge edges ih =>
      simp only [cacheTreeEmit, Prod.fst]
      rw [List.length_append]
      calc
        (cacheEdgeGates isAnd oneIndex edge.1 edge.2.val base).length +
            (cacheTreeEmit isAnd oneIndex
              (base + (cacheEdgeGates isAnd oneIndex edge.1 edge.2.val base).length)
              edges).1.length
            ≤ 2 + 2 * edges.length :=
          Nat.add_le_add
            (cacheEdgeGates_length isAnd oneIndex edge.1 edge.2.val base)
            (ih (base + (cacheEdgeGates isAnd oneIndex edge.1 edge.2.val base).length))
        _ = 2 * (edges.length + 1) := by omega


end AbsorptionPathCache

-- Source module: EndpointBase
noncomputable section
namespace AbsorptionPathCache

private theorem emit_inputs {n s : ℕ} (g : Graph n s)
    (vs : List (Fin s)) (stack : List (Poly n)) :
    emitGates g stack (vs.map Gate.input) = stack ++ vs.map g.value := by
  induction vs generalizing stack with
  | nil => simp [emitGates]
  | cons v vs ih =>
    change emitGates g (stack ++ [g.value v]) (vs.map Gate.input) = stack ++ g.value v :: vs.map g.value
    rw [ih, List.append_assoc]
    rfl

private theorem initGates_eval {n s : ℕ} (g : Graph n s) :
    evalCircuit g (initGates s) = List.ofFn g.value ++ [1] := by
  have hgates : initGates s = (List.finRange s).map Gate.input ++ [.one] := by
    simp [initGates, List.finRange, Function.comp_def]
  rw [hgates, evalCircuit_append_prefix]
  change emitGates g (emitGates g [] ((List.finRange s).map Gate.input)) [.one] = _
  rw [emit_inputs]
  simp [emitGates, evalGate, List.finRange, Function.comp_def]

theorem initGates_eval_one {n s : ℕ} (g : Graph n s) :
    (evalCircuit g (initGates s)).getD s 0 = 1 := by
  rw [initGates_eval]
  unfold List.getD
  rw [List.getElem?_append_right (by simp : (List.ofFn g.value).length ≤ s),
    List.length_ofFn, Nat.sub_self]
  rfl

theorem initGates_eval_input {n s : ℕ} (g : Graph n s) (v : Fin s) :
    (evalCircuit g (initGates s)).getD v.val 0 = g.value v := by
  rw [initGates_eval]
  unfold List.getD
  rw [List.getElem?_append_left (by simpa using v.isLt : v.val < (List.ofFn g.value).length)]
  simp [List.getElem?_ofFn, v.isLt]

end AbsorptionPathCache

-- Source module: EndpointAssembly
noncomputable section

namespace AbsorptionPathCache

abbrev GroupedEdge (s : ℕ) := Σ _ : Endpoint s, DirectedEdge s

private def allEdges {s q : ℕ} (requests : Fin q → Request s) : Finset (GroupedEdge s) :=
  (Finset.univ : Finset (Endpoint s)).sigma (endpointEdges requests)

@[simp] private theorem mem_allEdges {s q : ℕ} {requests : Fin q → Request s} {e : GroupedEdge s} :
    e ∈ allEdges requests ↔ e.2 ∈ endpointEdges requests e.1 := by
  simp [allEdges]

@[simp] private theorem allEdges_card {s q : ℕ} (requests : Fin q → Request s) :
    (allEdges requests).card = totalGroupedEdges requests := by
  simp [allEdges, Finset.card_sigma, totalGroupedEdges]

private def edgeRank {s : ℕ} (e : GroupedEdge s) : ℕ :=
  cacheRank e.1 (cacheChild e.1 e.2)

private def Precedes {s : ℕ} (f e : GroupedEdge s) : Prop :=
  f.1 = e.1 ∧ cacheChild f.1 f.2 = cacheParent e.1 e.2

private theorem edgeRank_lt {n s q : ℕ} {g : Graph n s} {requests : Fin q → Request s}
    (hr : ∀ i, requestValid g (requests i)) {f e : GroupedEdge s}
    (h : Precedes f e) (he : e ∈ allEdges requests) : edgeRank f < edgeRank e := by
  unfold edgeRank
  rw [h.1, show cacheChild e.1 f.2 = cacheParent e.1 e.2 from h.1 ▸ h.2]
  exact (group_edge_order hr (mem_allEdges.mp he)).1

private theorem grouped_edge_eq {n s q : ℕ} {g : Graph n s} {requests : Fin q → Request s}
    (hr : ∀ i, requestValid g (requests i)) {f e : GroupedEdge s}
    (hf : f ∈ allEdges requests) (he : e ∈ allEdges requests)
    (h : f.1 = e.1 ∧ cacheChild f.1 f.2 = cacheChild e.1 e.2) : f = e := by
  rcases f with ⟨ep, f⟩
  rcases e with ⟨ep', e⟩
  obtain ⟨hEq, hChild⟩ := h
  dsimp at hEq hChild
  subst ep'
  have hfe := group_child_unique hr (ep := ep) (e := f) (f := e)
    ((mem_allEdges (e := ⟨ep, f⟩)).mp hf) ((mem_allEdges (e := ⟨ep, e⟩)).mp he) hChild
  exact congrArg (fun t : DirectedEdge s => (⟨ep, t⟩ : GroupedEdge s)) hfe

private def Closed {s q : ℕ} (requests : Fin q → Request s) (es : Finset (GroupedEdge s)) : Prop :=
  es ⊆ allEdges requests ∧ ∀ e ∈ es, ∀ f ∈ allEdges requests, Precedes f e → f ∈ es

structure CacheState {n s : ℕ} (g : Graph n s) (es : Finset (GroupedEdge s)) where
  gates : List (Gate s)
  pins : Endpoint s → Fin s → ℕ
  topology : circuitWellFormed gates
  base_present : s < gates.length
  base_one : (evalCircuit g gates).getD s 0 = 1
  base_input : ∀ v : Fin s, (evalCircuit g gates).getD v.val 0 = g.value v
  cost : arithmeticCost gates ≤ 2 * es.card + 1
  root : ∀ ep, pins ep (endpointNode ep) = s
  wired : ∀ e ∈ es, let k := pins e.1 (cacheChild e.1 e.2)
    k < gates.length ∧ (evalCircuit g gates).getD k 0 = endpointFactor g e.1 (cacheChild e.1 e.2)

private theorem cache_pin_root {n s : ℕ} {g : Graph n s} {es : Finset (GroupedEdge s)}
    (old : CacheState g es) (ep : Endpoint s) :
    let k := old.pins ep (endpointNode ep)
    k < old.gates.length ∧ (evalCircuit g old.gates).getD k 0 = endpointFactor g ep (endpointNode ep) := by
  dsimp only
  rw [old.root, endpointFactor_root]
  exact ⟨old.base_present, old.base_one⟩

/-- A downward-closed set of grouped dependencies has one cache node for
 each non-root target, with a single shared constant across all groups. -/
private theorem assemble_closed {n s q : ℕ} {g : Graph n s} {requests : Fin q → Request s}
    (hr : ∀ i, requestValid g (requests i)) (es : Finset (GroupedEdge s))
    (hClosed : Closed requests es) : Nonempty (CacheState g es) := by
  classical
  induction es using Finset.strongInductionOn with
  | _ es ih =>
    by_cases hne : es.Nonempty
    · let ranks := es.image edgeRank
      have hRanks : ranks.Nonempty := hne.image edgeRank
      obtain ⟨e, hem, hRank⟩ := Finset.mem_image.mp (Finset.max'_mem ranks hRanks)
      have hmax : ∀ f ∈ es, edgeRank f ≤ edgeRank e := by
        intro f hf
        rw [hRank]
        exact Finset.le_max' ranks _ (Finset.mem_image_of_mem edgeRank hf)
      let prior := es.erase e
      have hPrior : Closed requests prior := by
        refine ⟨(Finset.erase_subset _ _).trans hClosed.1, ?_⟩
        intro t ht f hf hde
        have ht' := (Finset.mem_erase.mp ht).2
        have hf' := hClosed.2 t ht' f hf hde
        apply Finset.mem_erase.mpr
        refine ⟨?_, hf'⟩
        intro hbad
        have hlt := edgeRank_lt hr hde (hClosed.1 ht')
        rw [hbad] at hlt
        exact (Nat.not_lt_of_ge (hmax t ht')) hlt
      obtain ⟨old⟩ := ih prior (Finset.erase_ssubset hem) hPrior
      let parent := old.pins e.1 (cacheParent e.1 e.2)
      let sibling := cacheSibling g e.2
      have heAll := hClosed.1 hem
      have hE := mem_allEdges.mp heAll
      have ha : parent < old.gates.length ∧
          (evalCircuit g old.gates).getD parent 0 = endpointFactor g e.1 (cacheParent e.1 e.2) := by
        dsimp [parent]
        by_cases heq : cacheParent e.1 e.2 = endpointNode e.1
        · rw [heq]
          exact cache_pin_root old e.1
        · obtain ⟨f, hf, hdep⟩ := group_parent_present hr hE heq
          let t : GroupedEdge s := ⟨e.1, f⟩
          have htAll : t ∈ allEdges requests := mem_allEdges.mpr hf
          have hprec : Precedes t e := ⟨rfl, hdep⟩
          have hlt := edgeRank_lt hr hprec heAll
          have ht : t ∈ prior := Finset.mem_erase.mpr
            ⟨(fun h => (Nat.lt_irrefl _ (h ▸ hlt))), hClosed.2 e hem t htAll hprec⟩
          have hw := old.wired t ht
          dsimp only [t] at hw
          rw [hdep] at hw
          exact hw
      let extra : List (Gate s) := cacheEdgeGates g.isAnd s parent sibling.val old.gates.length
      let output := old.gates.length + (if g.isAnd then 0 else 1)
      let gates := old.gates ++ extra
      let pins (ep : Endpoint s) (v : Fin s) :=
        if ep = e.1 ∧ v = cacheChild e.1 e.2 then output else old.pins ep v
      have hlen : gates.length = old.gates.length + extra.length := List.length_append
      have hx : sibling.val < old.gates.length := sibling.isLt.trans old.base_present
      have hpre : ∀ i, i < old.gates.length →
          (evalCircuit g gates).getD i 0 = (evalCircuit g old.gates).getD i 0 :=
        fun i hi => evalCircuit_append_getD_lt g old.gates extra i (by
          rw [evalCircuit_length]; exact hi)
      have hOut : output < gates.length := by
        rw [hlen]
        exact cacheEdge_output_lt (s := s) g.isAnd s parent sibling.val old.gates.length
      have hEval : (evalCircuit g gates).getD output 0 = endpointFactor g e.1 (cacheChild e.1 e.2) := by
        have hh := cacheEdge_eval g (evalCircuit g old.gates) g.isAnd s parent sibling
          old.gates.length (evalCircuit_length g old.gates) old.base_present old.base_one
          ha.1 hx (old.base_input sibling)
        rw [endpointFactor_edge hr hE, ← ha.2]
        rw [show evalCircuit g gates = emitGates g (evalCircuit g old.gates) extra from
          evalCircuit_append_prefix g old.gates extra]
        exact hh
      have htop : circuitWellFormed gates := circuitWellFormed_append_of_local
        old.gates extra old.gates.length old.topology rfl
        (cacheEdgeGates_wellFormed old.base_present ha.1 hx)
      have hcost : arithmeticCost gates ≤ 2 * es.card + 1 := by
        have hExtra : arithmeticCost extra ≤ 2 := by
          cases hg : g.isAnd <;> simp [extra, cacheEdgeGates, arithmeticCost, hg]
        have hOld := old.cost
        change arithmeticCost old.gates ≤ 2 * (es.erase e).card + 1 at hOld
        rw [Finset.card_erase_of_mem hem] at hOld
        have hp := Finset.card_pos.mpr ⟨e, hem⟩
        change arithmeticCost (old.gates ++ extra) ≤ _
        rw [arithmeticCost_append]
        omega
      refine ⟨{
        gates := gates
        pins := pins
        topology := htop
        base_present := old.base_present.trans_le (by omega)
        base_one := (hpre s old.base_present).trans old.base_one
        base_input := fun v => (hpre v.val (v.isLt.trans old.base_present)).trans (old.base_input v)
        cost := hcost
        root := ?_
        wired := ?_ }⟩
      · intro ep
        unfold pins
        rw [if_neg, old.root]
        rintro ⟨rfl, hh⟩
        exact (group_edge_order hr hE).2 hh.symm
      · intro f hf
        by_cases hfe : f = e
        · subst f
          simpa [pins] using And.intro hOut hEval
        · have hneq : ¬(f.1 = e.1 ∧ cacheChild f.1 f.2 = cacheChild e.1 e.2) :=
            fun hh => hfe (grouped_edge_eq hr (hClosed.1 hf) heAll hh)
          have hOld := old.wired f (Finset.mem_erase.mpr ⟨hfe, hf⟩)
          simp only [pins, if_neg hneq]
          exact ⟨by omega, (hpre _ hOld.1).trans hOld.2⟩
    · have hem := Finset.not_nonempty_iff_eq_empty.mp hne
      subst es
      refine ⟨{
        gates := initGates s
        pins := fun _ _ => s
        topology := initGates_wellFormed s
        base_present := by rw [initGates_length]; omega
        base_one := initGates_eval_one g
        base_input := initGates_eval_input g
        cost := by rw [initGates_arithmeticCost]; simp
        root := fun _ => rfl
        wired := fun _ h => (Finset.notMem_empty _ h).elim }⟩

/-- For every request, provide a valid wire evaluating to its path factor,
in the gate list that shares the endpoint groups' cached edges. -/
theorem assemble_requested_factors {n s q : ℕ} (g : Graph n s) (requests : Fin q → Request s)
    (hr : ∀ i, requestValid g (requests i)) :
    ∃ gates : List (Gate s), ∃ output : Fin q → ℕ,
      circuitWellFormed gates ∧ s < gates.length ∧ (evalCircuit g gates).getD s 0 = 1 ∧
      (∀ v : Fin s, (evalCircuit g gates).getD v.val 0 = g.value v) ∧
      arithmeticCost gates ≤ 2 * totalGroupedEdges requests + 1 ∧
      ∀ i, output i < gates.length ∧ (evalCircuit g gates).getD (output i) 0 =
        pathFactor g (requests i).root (requests i).path := by
  obtain ⟨state⟩ := assemble_closed hr (allEdges requests)
    ⟨Finset.Subset.refl _, fun _ _ _ hf _ => hf⟩
  let output (i : Fin q) := state.pins (requests i).endpoint (requestedNode (requests i))
  refine ⟨state.gates, output, state.topology, state.base_present, state.base_one, state.base_input,
    by simpa using state.cost, ?_⟩
  intro i
  rw [← endpointFactor_request (hr i)]
  dsimp only [output]
  by_cases h : requestedNode (requests i) = endpointNode (requests i).endpoint
  · rw [h]
    exact cache_pin_root state (requests i).endpoint
  · obtain ⟨e, hE, hChild⟩ := requestedNode_present hr i h
    rw [← hChild]
    exact state.wired ⟨(requests i).endpoint, e⟩ (mem_allEdges.mpr hE)

end AbsorptionPathCache

-- Source module: EndpointFinish
noncomputable section

namespace AbsorptionPathCache

private theorem getD_old {A : Type*} (pre post : List A) (i : ℕ) (fallback : A)
    (hi : i < pre.length) : (pre ++ post).getD i fallback = pre.getD i fallback := by
  simp only [List.getD, List.getElem?_append_left hi]

private theorem emit_root_adds {n s : ℕ} (g : Graph n s) (xs : List (Fin s))
    (values : List (Poly n)) (hs : s < values.length) (h₁ : values.getD s 0 = 1)
    (hV : ∀ v : Fin s, values.getD v.val 0 = g.value v) :
    emitGates g values (xs.map (fun v => Gate.add s v.val)) =
      values ++ xs.map (fun v => 1 + g.value v) := by
  induction xs generalizing values with
  | nil => simp [emitGates]
  | cons v xs ih =>
    change emitGates g (values ++ [values.getD s 0 + values.getD v.val 0])
      (xs.map (fun v => Gate.add s v.val)) =
        values ++ ((1 + g.value v) :: xs.map (fun w => 1 + g.value w))
    rw [h₁, hV v]
    have hlen : s < (values ++ [1 + g.value v]).length := by simp; omega
    have hOne := (getD_old values [1 + g.value v] s 0 hs).trans h₁
    have hVars : ∀ w : Fin s, (values ++ [1 + g.value v]).getD w.val 0 = g.value w :=
      fun w => (getD_old values _ w.val 0 (w.isLt.trans hs)).trans (hV w)
    rw [ih _ hlen hOne hVars]
    simp [List.append_assoc]

private def coeffValue {n : ℕ} (isAnd : Bool) (p₀ r : Poly n) (j : Fin 3) : Poly n :=
  if j = 0 then 1 else if j = 1 then p₀ else if isAnd then 1 + r else r

private theorem canonical_coeff_certificate {n : ℕ} (b : Bool) (p r h : Poly n)
    (he : normalized b r = normalized b p * h) (j : Fin 3) :
    zeroPlaceholder (defectCertificate (coeffValue b h r j)) = 0 ∧
      substituteDefect p (defectCertificate (coeffValue b h r j)) =
        if b then outerOrViolation p r j else outerAndViolation p r j := by
  constructor
  · simp [zeroPlaceholder, defectCertificate, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
  have hh (a : Poly n) : substituteDefect p (defectCertificate a) = a * booleanDefect p := by
    simp [substituteDefect, defectCertificate, MvPolynomial.eval₂_mul,
      MvPolynomial.eval₂_rename, Function.comp_def, MvPolynomial.eval₂_eta]
  rw [hh]
  cases b with
  | false =>
    have hR : 1 + r = (1 + p) * h := by simpa [normalized] using he
    fin_cases j
    · simp [coeffValue, outerAndViolation, booleanDefect]
    · simp [coeffValue, outerAndViolation, booleanDefect]
      rw [hR]
      ring
    · simp [coeffValue, outerAndViolation, booleanDefect]
      ring
  | true =>
    have hR : r = p * h := by simpa [normalized] using he
    fin_cases j
    · simp [coeffValue, outerOrViolation, booleanDefect]
    · simp [coeffValue, outerOrViolation, booleanDefect]
      rw [hR]
      ring
    · simp [coeffValue, outerOrViolation, booleanDefect]
      ring

/-- Use one extra addition per request for its exceptional coefficient.
The path factors are the shared outputs already supplied by the cache. -/
theorem full_cached_absorption : FullStatement := by
  intro n s q g requests hr
  obtain ⟨pre, out, hTopo, hbase, h1, hInputs, hCost, hOut⟩ :=
    assemble_requested_factors g requests hr
  let roots := List.ofFn (fun i : Fin q => (requests i).root)
  let extra : List (Gate s) := roots.map (fun v => .add s v.val)
  let gates := pre ++ extra
  let ptr (i : Fin q) (j : Fin 3) :=
    if j = 0 then s else if j = 1 then out i
    else if g.isAnd then pre.length + i.val else (requests i).root.val
  have hextra : extra.length = q := by simp [extra, roots]
  have hgates : gates.length = pre.length + q := by simp [gates, hextra]
  have hNewTopo : circuitWellFormed gates := by
    apply circuitWellFormed_append_of_local pre extra pre.length hTopo rfl
    intro k gate hk
    simp only [extra, List.getElem?_map] at hk
    cases hK : roots[k]? with
    | none => simp [hK] at hk
    | some v =>
      simp only [hK, Option.map_some, Option.some.injEq] at hk
      subst gate
      refine ⟨by omega, ?_⟩
      have := v.isLt
      omega
  have hNewEval : evalCircuit g gates =
      evalCircuit g pre ++ roots.map (fun v => 1 + g.value v) := by
    rw [show evalCircuit g gates = emitGates g (evalCircuit g pre) extra from
      evalCircuit_append_prefix g pre extra]
    exact emit_root_adds g roots (evalCircuit g pre) (by rw [evalCircuit_length]; exact hbase) h1 hInputs
  have hKeep (i : ℕ) (hi : i < pre.length) :
      (evalCircuit g gates).getD i 0 = (evalCircuit g pre).getD i 0 :=
    evalCircuit_append_getD_lt g pre extra i (by rw [evalCircuit_length]; exact hi)
  have hAdd (i : Fin q) : (evalCircuit g gates).getD (pre.length + i.val) 0 =
      1 + g.value (requests i).root := by
    rw [hNewEval]
    have hL : (evalCircuit g pre).length = pre.length := evalCircuit_length g pre
    unfold List.getD
    rw [List.getElem?_append_right (by omega), hL, Nat.add_sub_cancel_left]
    simp [roots, List.getElem?_map, List.getElem?_ofFn, i.isLt]
  have hExtraCost : arithmeticCost extra ≤ q := by
    rw [← hextra]
    exact List.length_filter_le _ _
  refine ⟨gates, out, ptr, hNewTopo, ?_, ?_⟩
  · change arithmeticCost (pre ++ extra) ≤ _
    rw [arithmeticCost_append]
    omega
  · intro i
    let r := g.value (requests i).root
    let p := g.value (requests i).target
    let path := (requests i).path
    let h := pathFactor g (requests i).root path
    have hPath := pathFactor_identity g (requests i).root (requests i).target path (hr i).1
    have hDeg := pathFactor_degree_le_n g (requests i).root (requests i).target path (hr i).1
    have hOutEval : (evalCircuit g gates).getD (out i) 0 = h :=
      (hKeep _ (hOut i).1).trans (hOut i).2
    have hPtr j : ptr i j < gates.length := by
      have hPathOut := (hOut i).1
      have hRoot := (requests i).root.isLt
      have hi := i.isLt
      dsimp [ptr]
      split <;> try omega
      split <;> try omega
      split <;> omega
    have hValues (j : Fin 3) : (evalCircuit g gates).getD (ptr i j) 0 = coeffValue g.isAnd h r j := by
      have hOne := (hKeep s hbase).trans h1
      have hRoot := (hKeep (requests i).root.val ((requests i).root.isLt.trans hbase)).trans
        (hInputs (requests i).root)
      fin_cases j
      · simpa [ptr, coeffValue] using hOne
      · simpa [ptr, coeffValue] using hOutEval
      · cases hmode : g.isAnd with
        | false => simpa [ptr, coeffValue, hmode, r, List.getD] using hRoot
        | true => simpa [ptr, coeffValue, hmode, r, List.getD] using hAdd i
    refine ⟨by have := (hOut i).1; omega, hPtr, ?_⟩
    dsimp only
    rw [hOutEval]
    refine ⟨hPath, hDeg, ?_⟩
    intro j
    obtain ⟨c, hC⟩ := path_local_certificates g (requests i).root (requests i).target path (hr i).1
    rw [hValues]
    exact ⟨(canonical_coeff_certificate g.isAnd p r h hPath j).1,
      (canonical_coeff_certificate g.isAnd p r h hPath j).2, (hC j).2.2⟩

end AbsorptionPathCache

theorem solution : AbsorptionPathCache.FullStatement :=
  AbsorptionPathCache.full_cached_absorption

#print axioms solution
